import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchDefs

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchRoots.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/FiniteFieldModel.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork.Birch
section CyclotomicTraceBridge

private lemma exists_end_eigenvalues_trace_pow {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (_hdim : Module.finrank K V = n) (f : Module.End K V),
      ∃ β : Fin n → K, ∀ m : ℕ, 1 ≤ m →
        LinearMap.trace K V (f ^ m) = ∑ r : Fin n, (β r) ^ m := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hdim f
    refine ⟨Fin.elim0, fun m _ => ?_⟩
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
    have h0 : f ^ m = 0 := LinearMap.ext fun v => Subsingleton.elim _ _
    simp [h0]
  | succ k ih =>
    intro V _ _ _ hdim f
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.succ_pos k)
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ₀
    have hfv : f v = μ₀ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    let L : Submodule K V := K ∙ v
    obtain ⟨W, hLW⟩ := Submodule.exists_isCompl L
    let e : (L × W) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl L W hLW
    let T : Module.End K (L × W) := e.symm.conj f
    let inl : L →ₗ[K] L × W := LinearMap.inl K L W
    let inr : W →ₗ[K] L × W := LinearMap.inr K L W
    let fst : L × W →ₗ[K] L := LinearMap.fst K L W
    let snd : L × W →ₗ[K] W := LinearMap.snd K L W
    have hT_inl : ∀ x : L, T (inl x) = inl (μ₀ • x) := by
      intro x
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.2
      have hfx : f x.1 = μ₀ • x.1 := by rw [← ha, map_smul, hfv, smul_comm]
      have h1 : f (e (inl x)) = e (inl (μ₀ • x)) := by
        have he_inl : ∀ y : L, e (inl y) = y.1 := fun y => by
          change (L.subtype.coprod W.subtype) (y, 0) = y.1
          simp
        rw [he_inl, he_inl, hfx, SetLike.val_smul]
      simpa [T, LinearEquiv.conj_apply] using congr_arg e.symm h1
    have hbot : ∀ x : L, snd (T (inl x)) = 0 := fun x => by
      rw [hT_inl]; simp [snd, inl]
    let T₁ : Module.End K L := fst.comp (T.comp inl)
    let T₂ : Module.End K W := snd.comp (T.comp inr)
    have hT₁_eq : T₁ = μ₀ • (1 : Module.End K L) := by
      ext x
      change (fst (T (inl x)) : V) = (μ₀ • x : L).1
      rw [hT_inl]; simp [fst, inl]
    have hdecomp : ∀ g : Module.End K (L × W),
        g = inl.comp (fst.comp g) + inr.comp (snd.comp g) := fun g => by
      ext ⟨x, y⟩ <;> simp [inl, inr, fst, snd]
    have hxy_decomp : ∀ z : L × W, z = inl (fst z) + inr (snd z) := fun ⟨x, y⟩ => by
      simp [inl, inr, fst, snd]
    have hpow_blocks : ∀ m : ℕ,
        (∀ x : L, snd ((T ^ m) (inl x)) = 0) ∧
        fst.comp ((T ^ m).comp inl) = T₁ ^ m ∧
        snd.comp ((T ^ m).comp inr) = T₂ ^ m := by
      intro m
      induction m with
      | zero =>
        exact ⟨fun x => by simp [snd, inl],
          by ext x; simp [fst, inl], by ext y; simp [snd, inr]⟩
      | succ s ihs =>
        have hstep : ∀ z : L × W, (T ^ (s + 1)) z = T ((T ^ s) z) := fun z => by
          rw [pow_succ', mul_apply_eq_comp]
        have hT_z : ∀ z : L × W, T z = T (inl (fst z)) + T (inr (snd z)) := fun z => by
          conv_lhs => rw [hxy_decomp z, map_add]
        refine ⟨fun x => ?_, ?_, ?_⟩
        · rw [hstep, hT_z, map_add, ihs.1 x, map_zero, map_zero, map_zero, add_zero, hbot]
        · ext x
          change (fst ((T ^ (s + 1)) (inl x)) : V) = ((T₁ ^ (s + 1)) x : L).1
          rw [hstep, hT_z, map_add, ihs.1 x, map_zero, map_zero, map_zero, add_zero, pow_succ',
            mul_apply_eq_comp, ← ihs.2.1]
          rfl
        · ext y
          change (snd ((T ^ (s + 1)) (inr y)) : V) = ((T₂ ^ (s + 1)) y : W).1
          rw [hstep, hT_z, map_add, hbot, zero_add, pow_succ', mul_apply_eq_comp, ← ihs.2.2]
          rfl
    have hdimL : Module.finrank K L = 1 := finrank_span_singleton hv0
    have hdimW : Module.finrank K W = k := by
      have := Submodule.finrank_add_eq_of_isCompl hLW; omega
    obtain ⟨β', hβ'⟩ := ih W hdimW T₂
    refine ⟨Fin.cons μ₀ β', fun m hm => ?_⟩
    have hconj : ∀ m : ℕ, T ^ m = e.symm.conj (f ^ m) := by
      intro m
      induction m with
      | zero =>
        change (1 : Module.End K (L × W)) = e.symm.conj 1
        ext ⟨x, y⟩ <;> simp [LinearEquiv.conj_apply]
      | succ s ihs =>
        rw [pow_succ', pow_succ', ihs, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
        exact (LinearEquiv.conj_comp e.symm (f ^ s) f).symm
    have htr_conj : LinearMap.trace K V (f ^ m) = LinearMap.trace K (L × W) (T ^ m) := by
      rw [hconj m, LinearMap.trace_conj']
    have htr_split : LinearMap.trace K (L × W) (T ^ m) =
        LinearMap.trace K L (fst.comp ((T ^ m).comp inl)) +
        LinearMap.trace K W (snd.comp ((T ^ m).comp inr)) := by
      conv_lhs => rw [hdecomp (T ^ m)]
      rw [map_add, LinearMap.trace_comp_comm' (fst.comp (T ^ m)) inl,
        LinearMap.trace_comp_comm' (snd.comp (T ^ m)) inr, LinearMap.comp_assoc,
        LinearMap.comp_assoc]
    rw [htr_conj, htr_split, (hpow_blocks m).2.1, (hpow_blocks m).2.2, hβ' m hm, hT₁_eq,
      smul_pow, one_pow, map_smul, Module.End.one_eq_id, LinearMap.trace_id, hdimL, smul_eq_mul,
      Nat.cast_one, mul_one, Fin.sum_univ_succ]
    simp

private lemma exists_matrix_eigenvalues_trace_pow {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (M₀ : Matrix (Fin n) (Fin n) K) :
    ∃ β : Fin n → K, ∀ m : ℕ, 1 ≤ m → Matrix.trace (M₀ ^ m) = ∑ r : Fin n, (β r) ^ m := by
  obtain ⟨β, hβ⟩ := exists_end_eigenvalues_trace_pow n (Fin n → K)
    (Module.finrank_fin_fun K) (Matrix.toLin' M₀)
  refine ⟨β, fun m hm => by rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_pow]; exact hβ m hm⟩

private lemma coeff_X_mul_derivative_eq {R : Type*} [CommSemiring R] (F : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative F) =
      (k : R) * PowerSeries.coeff k F := by
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_X, zero_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm, Nat.cast_succ]

private lemma X_mul_derivative_one_sub_C_mul_X {R : Type*} [CommRing R] (β : R) :
    PowerSeries.X * PowerSeries.derivative (1 - PowerSeries.C β * PowerSeries.X) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else β ^ m) *
        (1 - PowerSeries.C β * PowerSeries.X) := by
  ext k
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [coeff_X_mul_derivative_eq, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    conv_rhs =>
      rw [neg_mul, map_neg, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
        mul_comm (PowerSeries.mk _) (PowerSeries.C β * PowerSeries.X), mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ r => simp only [Nat.succ_ne_zero, ↓reduceIte, pow_succ', sub_self, neg_zero, mul_zero,
        Nat.succ_inj]

private lemma powerSeries_eq_of_X_mul_derivative {K : Type*} [Field K] [CharZero K]
    (L F₁ F₂ : PowerSeries K) (h1 : PowerSeries.constantCoeff F₁ = 1)
    (h2 : PowerSeries.constantCoeff F₂ = 1) (hL0 : PowerSeries.constantCoeff L = 0)
    (hd1 : PowerSeries.X * PowerSeries.derivative F₁ = L * F₁)
    (hd2 : PowerSeries.X * PowerSeries.derivative F₂ = L * F₂) :
    F₁ = F₂ := by
  ext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h1, h2]
    | succ n =>
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : K) ≠ 0)
      rw [← coeff_X_mul_derivative_eq, ← coeff_X_mul_derivative_eq, hd1, hd2,
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp1 : p.1 = 0
      · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff_apply, hL0, zero_mul, zero_mul]
      · have hp2 : p.2 < n + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
        rw [ih p.2 hp2]

private lemma map_X_mul_derivative {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (F : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.X * PowerSeries.derivative F) =
      PowerSeries.X * PowerSeries.derivative (PowerSeries.map φ F) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_X_mul_derivative_eq, coeff_X_mul_derivative_eq,
    map_mul, map_natCast, PowerSeries.coeff_map]

private def expNegCoeffField {K : Type*} [Field K] (s : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 =>
    -(((n + 1 : ℕ) : K)⁻¹ * ∑ j : Fin (n + 1), s (j.1 + 1) * expNegCoeffField s (n - j.1))
termination_by n => n

private lemma expNegCoeffField_series {K : Type*} [Field K] [CharZero K] (s : ℕ → K) :
    PowerSeries.constantCoeff (PowerSeries.mk (expNegCoeffField s)) = 1 ∧
    PowerSeries.X * PowerSeries.derivative (PowerSeries.mk (expNegCoeffField s)) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else s m) *
        PowerSeries.mk (expNegCoeffField s) := by
  constructor
  · simp [expNegCoeffField]
  · ext m
    cases m with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ r =>
      rw [coeff_X_mul_derivative_eq, PowerSeries.coeff_mk, expNegCoeffField, mul_neg,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
        neg_mul, map_neg, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
      simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j => s (j + 1) * expNegCoeffField s (r - j)) (r + 1)]
      exact Finset.sum_congr rfl fun j _ => by congr 2; omega

private lemma eval_cyclotomic_prime_eq_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] {ω : K} (hω : ω ^ p = 1) (hω1 : ω ≠ 1) :
    (Polynomial.cyclotomic p ℚ).eval₂ (algebraMap ℚ K) ω = 0 := by
  have hmul : (Polynomial.cyclotomic p ℚ * (Polynomial.X - 1)).eval₂ (algebraMap ℚ K) ω = 0 := by
    rw [Polynomial.cyclotomic_prime_mul_X_sub_one, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_one, hω, sub_self]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω1)

/-- Transfers a sequence of traces to complex power sums, assuming the trace
formula is functorial in the choice of a characteristic-zero coefficient field
with a chosen root of unity. This does not require an embedding of the full
p-adic coefficient field. -/
theorem cyclotomic_matrix_trace
    {p n : ℕ} [Fact p.Prime]
    (S : ∀ {F : Type} [Field F], ℕ → (ω : F) → ω ^ p = 1 → F)
    (hmap : ∀ {K F : Type} [Field K] [Field F] (ι : K →+* F)
      {ζ : K} (hζ : ζ ^ p = 1) {ω : F} (hω : ω ^ p = 1) (_ : ι ζ = ω)
      (m : ℕ), ι (S m ζ hζ) = S m ω hω)
    {ω_p : ℂ_[p]} (hω_p : ω_p ^ p = 1) (hω_p1 : ω_p ≠ 1)
    {ω_c : ℂ} (hω_c : ω_c ^ p = 1) (hω_c1 : ω_c ≠ 1)
    (M₀ : Matrix (Fin n) (Fin n) ℂ_[p])
    (htrace : ∀ m : ℕ, 1 ≤ m → Matrix.trace (M₀ ^ m) = S m ω_p hω_p) :
    ∃ α : Fin n → ℂ, ∀ m : ℕ, 1 ≤ m →
      ∑ i : Fin n, (α i) ^ m = S m ω_c hω_c := by
  have hirr : Fact (Irreducible (Polynomial.cyclotomic p ℚ)) :=
    ⟨Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos⟩
  let Kp := AdjoinRoot (Polynomial.cyclotomic p ℚ)
  have hcharKp : CharZero Kp :=
    charZero_of_injective_algebraMap (algebraMap ℚ Kp).injective
  let ζ : Kp := AdjoinRoot.root (Polynomial.cyclotomic p ℚ)
  have hζ_pow : ζ ^ p = 1 := by
    have h0 : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ) = 0 :=
      AdjoinRoot.eval₂_root (Polynomial.cyclotomic p ℚ)
    have hmul : Polynomial.aeval ζ (Polynomial.cyclotomic p ℚ * (Polynomial.X - 1)) = 0 := by
      rw [map_mul, h0, zero_mul]
    rw [Polynomial.cyclotomic_prime_mul_X_sub_one, map_sub, map_pow, map_one,
      Polynomial.aeval_X] at hmul
    exact sub_eq_zero.mp hmul
  let ι_p : Kp →+* ℂ_[p] :=
    AdjoinRoot.lift (algebraMap ℚ ℂ_[p]) ω_p (eval_cyclotomic_prime_eq_zero hω_p hω_p1)
  let ι_c : Kp →+* ℂ :=
    AdjoinRoot.lift (algebraMap ℚ ℂ) ω_c (eval_cyclotomic_prime_eq_zero hω_c hω_c1)
  have hι_p_ζ : ι_p ζ = ω_p := AdjoinRoot.lift_root _
  have hι_c_ζ : ι_c ζ = ω_c := AdjoinRoot.lift_root _
  let s : ℕ → Kp := fun m => S m ζ hζ_pow
  have hs_map : ∀ {F : Type} [Field F] (ι : Kp →+* F) {ω : F} (hω : ω ^ p = 1)
      (hιω : ι ζ = ω) (m : ℕ), ι (s m) = S m ω hω :=
    fun {_} _ ι {_} hω hιω m => hmap ι hζ_pow hω hιω m
  obtain ⟨β, hβ⟩ := exists_matrix_eigenvalues_trace_pow M₀
  let P_p : Polynomial ℂ_[p] := ∏ r : Fin n, (1 - Polynomial.C (β r) * Polynomial.X)
  have hPp_deg : P_p.natDegree ≤ n := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hle : ∀ r ∈ (Finset.univ : Finset (Fin n)),
        (1 - Polynomial.C (β r) * Polynomial.X).natDegree ≤ 1 := fun r _ =>
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    exact (Finset.sum_le_sum hle).trans (by simp)
  have hPp_coe : (P_p : PowerSeries ℂ_[p]) =
      ∏ r : Fin n, (1 - PowerSeries.C (β r) * PowerSeries.X) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    exact Finset.prod_congr rfl fun _ _ => by simp [Polynomial.coeToPowerSeries.ringHom_apply]
  have hPp_deriv : PowerSeries.X * PowerSeries.derivative (P_p : PowerSeries ℂ_[p]) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else ι_p (s m)) * (P_p : PowerSeries ℂ_[p]) := by
    rw [hPp_coe, X_mul_derivative_prod_eq Finset.univ
      (fun r : Fin n => 1 - PowerSeries.C (β r) * PowerSeries.X)
      (fun r : Fin n => -(PowerSeries.mk fun m => if m = 0 then 0 else (β r) ^ m))
      (fun r _ => X_mul_derivative_one_sub_C_mul_X (β r))]
    congr 1; ext m
    simp only [map_sum, map_neg, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_neg_distrib]
      rw [neg_inj, ← hβ (r + 1) (Nat.succ_pos r), htrace (r + 1) (Nat.succ_pos r),
        hs_map ι_p hω_p hι_p_ζ (r + 1)]
  let F₀ : PowerSeries Kp := PowerSeries.mk (expNegCoeffField s)
  have ⟨hF₀_0, hF₀_deriv⟩ := expNegCoeffField_series s
  have hmap_eq : PowerSeries.map ι_p F₀ = (P_p : PowerSeries ℂ_[p]) := by
    refine powerSeries_eq_of_X_mul_derivative
      (-(PowerSeries.mk fun m => if m = 0 then 0 else ι_p (s m))) _ _
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hF₀_0, map_one])
      (by rw [hPp_coe, map_prod]; exact Finset.prod_eq_one fun _ _ => by simp)
      (by simp) ?_ hPp_deriv
    have hm := congr_arg (PowerSeries.map ι_p) hF₀_deriv
    rw [map_X_mul_derivative, map_mul, map_neg] at hm
    rw [hm]; congr 2; ext m
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]; split_ifs <;> simp
  have hF₀_zero : ∀ k > n, PowerSeries.coeff k F₀ = 0 := fun k hk =>
    ι_p.injective (by
      rw [map_zero, ← PowerSeries.coeff_map, hmap_eq, Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPp_deg hk)])
  let P₀ : Polynomial Kp := PowerSeries.trunc (n + 1) F₀
  let P_c : Polynomial ℂ := P₀.map ι_c
  have hPc_coe : (P_c : PowerSeries ℂ) = PowerSeries.map ι_c F₀ := by
    ext k
    rw [Polynomial.coeff_coe, Polynomial.coeff_map, PowerSeries.coeff_trunc, PowerSeries.coeff_map]
    split_ifs with hlt
    · rfl
    · rw [hF₀_zero k (by omega), map_zero]
  have hPc_0 : P_c.coeff 0 = 1 := by
    have h := congr_arg (PowerSeries.coeff 0) hPc_coe
    rw [Polynomial.coeff_coe, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hF₀_0, map_one] at h
    exact h
  have hPc_deg : P_c.natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun k hk => by
        rw [PowerSeries.coeff_trunc, ite_eq_right]
        intro h; omega)
  have hPc_ne : P_c ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hPc_0; exact zero_ne_one hPc_0
  have hsplit := IsAlgClosed.splits P_c
  have hroot_ne : ∀ r ∈ P_c.roots, r ≠ 0 := fun r hr hr0 => by
    subst hr0
    have hev := (Polynomial.mem_roots hPc_ne).mp hr
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hPc_0] at hev
    exact one_ne_zero hev
  have hPc_factor : P_c = (P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
    have hprod_eq : (P_c.roots.map fun r => Polynomial.X - Polynomial.C r).prod =
        (P_c.roots.map fun r => Polynomial.C (-r)).prod *
          (P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
      rw [← Multiset.prod_map_mul]
      refine congr_arg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
      simp only [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul,
        mul_inv_cancel₀ (hroot_ne r hr), map_neg, map_one]; ring
    have hC_prod : Polynomial.C (P_c.roots.map fun r => -r).prod =
        (P_c.roots.map fun r => Polynomial.C (-r)).prod := by
      rw [map_multiset_prod, Multiset.map_map]; rfl
    have hQ_eq : P_c = Polynomial.C (P_c.leadingCoeff * (P_c.roots.map fun r => -r).prod) *
        (P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).prod := by
      rw [map_mul, hC_prod, mul_assoc, ← hprod_eq, ← hsplit.eq_prod_roots]
    have hev0 := congr_arg (Polynomial.eval 0) hQ_eq
    have hprod_one : ((P_c.roots.map fun r => 1 - Polynomial.C r⁻¹ * Polynomial.X).map
        (Polynomial.eval 0)).prod = 1 :=
      Multiset.prod_eq_one fun x hx => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq
        simp
    rw [← Polynomial.coeff_zero_eq_eval_zero, hPc_0, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, hprod_one, mul_one] at hev0
    conv_lhs => rw [hQ_eq, ← hev0, map_one, one_mul]
  let l : List ℂ := (P_c.roots.map Inv.inv).toList
  have hl_len : l.length ≤ n := by
    rw [Multiset.length_toList, Multiset.card_map, ← hsplit.natDegree_eq_card_roots]; exact hPc_deg
  let α : Fin n → ℂ := fun i => if h : i.1 < l.length then l.get ⟨i.1, h⟩ else 0
  have hPc_prod_ps : (P_c : PowerSeries ℂ) =
      ∏ r : Fin n, (1 - PowerSeries.C (α r) * PowerSeries.X) := by
    have hfin_prod : (∏ r : Fin n, (1 - PowerSeries.C (α r) * PowerSeries.X)) =
        ∏ r : Fin l.length, (1 - PowerSeries.C (l.get r) * PowerSeries.X) := by
      let g : ℕ → PowerSeries ℂ := fun j =>
        if h : j < l.length then 1 - PowerSeries.C (l.get ⟨j, h⟩) * PowerSeries.X else 1
      have hα_g : ∀ r : Fin n, 1 - PowerSeries.C (α r) * PowerSeries.X = g r.1 := fun r => by
        dsimp [α, g]; split_ifs <;> simp
      have hl_g : ∀ r : Fin l.length, 1 - PowerSeries.C (l.get r) * PowerSeries.X = g r.1 :=
        fun r => by simp [g, r.2]
      simp_rw [hα_g, hl_g, Fin.prod_univ_eq_prod_range g]
      symm
      refine Finset.prod_subset (Finset.range_mono hl_len) fun j _ hj => ?_
      have hnot : ¬ j < l.length := by simpa [Finset.mem_range] using hj
      simp [g, hnot]
    rw [hfin_prod]
    conv_lhs => rw [hPc_factor]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    have hms : (Multiset.map (Polynomial.coeToPowerSeries.ringHom ∘
        fun r : ℂ => 1 - Polynomial.C r⁻¹ * Polynomial.X) P_c.roots).prod =
        (l.map fun z : ℂ => (1 - PowerSeries.C z * PowerSeries.X : PowerSeries ℂ)).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe]
      congr 1
      simp only [l, Multiset.coe_toList, Multiset.map_map]
      exact Multiset.map_congr rfl fun _ _ => by simp [Polynomial.coeToPowerSeries.ringHom_apply]
    rw [hms, ← List.prod_ofFn]
    congr 1; exact List.ext_get (by simp) fun i _ _ => by simp
  have hPc_deriv_1 : PowerSeries.X * PowerSeries.derivative (P_c : PowerSeries ℂ) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else ι_c (s m)) * (P_c : PowerSeries ℂ) := by
    rw [hPc_coe]
    have hm := congr_arg (PowerSeries.map ι_c) hF₀_deriv
    rw [map_X_mul_derivative, map_mul, map_neg] at hm
    rw [hm]
    congr 2
    ext m
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  have hPc_deriv_2 : PowerSeries.X * PowerSeries.derivative (P_c : PowerSeries ℂ) =
      -(PowerSeries.mk fun m => if m = 0 then 0 else ∑ r : Fin n, (α r) ^ m) *
        (P_c : PowerSeries ℂ) := by
    rw [hPc_prod_ps, X_mul_derivative_prod_eq Finset.univ
      (fun r : Fin n => 1 - PowerSeries.C (α r) * PowerSeries.X)
      (fun r : Fin n => -(PowerSeries.mk fun m => if m = 0 then 0 else (α r) ^ m))
      (fun r _ => X_mul_derivative_one_sub_C_mul_X (α r))]
    congr 1; ext m
    simp only [map_sum, map_neg, PowerSeries.coeff_mk]
    cases m with
    | zero => simp
    | succ r => simp [Finset.sum_neg_distrib]
  have hPc_unit : IsUnit (P_c : PowerSeries ℂ) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hPc_0]
      exact isUnit_one)
  have hL_eq : (PowerSeries.mk fun m => if m = 0 then 0 else ∑ r : Fin n, (α r) ^ m) =
      (PowerSeries.mk fun m => if m = 0 then 0 else ι_c (s m)) :=
    neg_inj.mp (hPc_unit.mul_right_cancel (hPc_deriv_2.symm.trans hPc_deriv_1))
  refine ⟨α, fun m hm => ?_⟩
  have hcoeff := congr_arg (PowerSeries.coeff m) hL_eq
  simp only [PowerSeries.coeff_mk, Nat.ne_of_gt hm, ↓reduceIte] at hcoeff
  rw [hcoeff, hs_map ι_c hω_c hι_c_ζ m]

end CyclotomicTraceBridge

theorem exists_complex_roots_of_padic_matrix_trace
    {p n : ℕ} [Fact p.Prime] (a b : (ZMod p)ˣ)
    {ω_p : ℂ_[p]} (hω_p : ω_p ^ p = 1) (hω_p1 : ω_p ≠ 1)
    {ω_c : ℂ} (hω_c : ω_c ^ p = 1) (hω_c1 : ω_c ≠ 1)
    (M₀ : Matrix (Fin n) (Fin n) ℂ_[p])
    (htrace : ∀ m : ℕ, 1 ≤ m →
      Matrix.trace (M₀ ^ m) = - CAt p m a b 1 ω_p hω_p) :
    ∃ α : Fin n → ℂ, ∀ m : ℕ, 1 ≤ m →
      ∑ i : Fin n, (α i) ^ m = - CAt p m a b 1 ω_c hω_c := by
  refine cyclotomic_matrix_trace
    (fun {_} _ m ω hω => - CAt p m a b 1 ω hω) ?_
    hω_p hω_p1 hω_c hω_c1 M₀ htrace
  intro K F _ _ ι ζ hζ ω hω hιω m
  have hchar : ι.toMonoidHom.compAddChar (canonicalAddChar p 1 m ζ hζ) =
      canonicalAddChar p 1 m ω hω := by ext x; simp [canonicalAddChar_apply, hιω]
  simp only [CAt, C, B, map_neg, map_add, map_one, map_natCast, map_pow, map_sum,
    map_mul, RingHom.map_hyperKloostermanSum, hchar, canonicalAddChar_apply, hιω]

end Dwork.Birch
