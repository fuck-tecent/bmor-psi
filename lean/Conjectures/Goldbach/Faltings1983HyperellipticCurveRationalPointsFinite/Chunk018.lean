import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk017

-- RothWitness.Roth.WronskianHeight
section
open MvPolynomial Height Height.AdmissibleAbsValues
namespace Faltings
section IntegerTuples
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
private lemma finprod_le_one_of_le_one {α : Type*} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a)
    (h1 : ∀ a, f a ≤ 1) : ∏ᶠ a, f a ≤ 1 := by
  classical
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · exact le_rfl
omit [Finite ι] in
private lemma mulHeight_intCast_le (z : ι → ℤ) {M : ℝ} (hM : 1 ≤ M)
    (hz : ∀ i, |(z i : ℝ)| ≤ M) :
    mulHeight (fun i => (z i : K)) ≤ M ^ totalWeight K := by
  by_cases h : (fun i => (z i : K)) = 0
  · rw [h, mulHeight_zero]
    exact one_le_pow₀ hM
  rw [mulHeight_eq h, ← mul_one (M ^ totalWeight K)]
  have : Nonempty ι := (Function.ne_iff.mp h).nonempty
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
    (le_trans zero_le_one (one_le_pow₀ hM))
  · rw [← Multiset.prod_replicate, totalWeight, ← Multiset.map_const']
    refine Multiset.prod_map_le_prod_map₀ _ _
      (fun v _ => Real.iSup_nonneg_of_nonnegHomClass v _) fun v _ => ciSup_le fun i => ?_
    calc v (z i : K) = v ((z i).natAbs : K) := by
            rcases Int.natAbs_eq (z i) with h | h
            · conv_lhs => rw [h]
              simp
            · conv_lhs => rw [h]
              simp
      _ ≤ (z i).natAbs := v.apply_nat_le_self _
      _ ≤ M := by rw [Nat.cast_natAbs]; push_cast; exact hz i
  · refine finprod_le_one_of_le_one (fun v => Real.iSup_nonneg_of_nonnegHomClass v.val _)
      fun v => ciSup_le fun i => ?_
    exact IsNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
      (isNonarchimedean _ v.prop)
private lemma logHeight_intCast_le (z : ι → ℤ) {M : ℝ} (hM : 1 ≤ M)
    (hz : ∀ i, |(z i : ℝ)| ≤ M) :
    logHeight (fun i => (z i : K)) ≤ totalWeight K * Real.log M := by
  rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
  exact Real.log_le_log (mulHeight_pos _) (mulHeight_intCast_le z hM hz)
private lemma mulHeight_finsupp_eq_comp {α β : Type*} [Finite β] (x : α →₀ K) {e : β → α}
    (he : Function.Injective e) (hsupp : ∀ a ∈ x.support, a ∈ Set.range e) :
    mulHeight (⇑x) = mulHeight (fun i => x (e i)) := by
  rw [mulHeight_finsupp_eq, Finsupp.mulHeight,
    mulHeight_eq_mulHeight_restrict_support (fun i => x (e i))]
  let f : Function.support (fun i => x (e i)) → x.support :=
    fun i => ⟨e i, Finsupp.mem_support_iff.mpr i.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => Subtype.ext (he (congrArg Subtype.val h)), fun a => ?_⟩
    obtain ⟨i, hi⟩ := hsupp a a.2
    refine ⟨⟨i, ?_⟩, Subtype.ext hi⟩
    simpa [Function.mem_support, hi] using Finsupp.mem_support_iff.mp a.2
  rw [← mulHeight_comp_equiv (Equiv.ofBijective f hf)]
  rfl
omit [Finite ι] in
private lemma logHeight_coeff_eq (P : MvPolynomial ι K) :
    Finsupp.logHeight (AddMonoidAlgebra.coeff P) =
      logHeight (fun b : P.support => P.coeff (b : ι →₀ ℕ)) := by
  unfold Finsupp.logHeight
  rw [mulHeight_finsupp_eq, Finsupp.mulHeight, logHeight_eq_log_mulHeight]
  rfl
omit [AdmissibleAbsValues K] [Finite ι] in
private lemma coeff_support_ne_zero {P : MvPolynomial ι K} (hP : P ≠ 0) :
    (fun b : P.support => P.coeff (b : ι →₀ ℕ)) ≠ 0 := by
  obtain ⟨b, hb⟩ := support_nonempty.mpr hP
  exact Function.ne_iff.mpr ⟨⟨b, hb⟩, mem_support_iff.mp hb⟩
end IntegerTuples
section DividedDerivatives
variable {K : Type*} [Field K] {m : ℕ}
private lemma hasseDeriv_equivFunOnFinite_monomial (J : Fin m → ℕ) (b : Fin m →₀ ℕ) :
    Faltings.MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm J) (monomial b (1 : K)) =
      monomial (b - Finsupp.equivFunOnFinite.symm J) ((∏ k, (b k).choose (J k) : ℕ) : K) := by
  rw [Faltings.MvPolynomial.hasseDeriv_monomial, smul_monomial, smul_eq_mul, mul_one]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [Finset.prod_subset (f := fun k => (b k).choose (J k)) (Finset.subset_univ _)
    fun k _ hk => by
      have hk0 : J k = 0 := by simpa using Finsupp.notMem_support_iff.mp hk
      simp [hk0]]
end DividedDerivatives
section WronskianHeight
variable {K : Type*} [Field K] {N s : ℕ}
private noncomputable def zcoef (J : Fin (s + 1) → Fin (s + 1) → Fin N → ℕ) (c : Fin N →₀ ℕ)
    (t : Fin (s + 1) → Fin N →₀ ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin (s + 1)), (Equiv.Perm.sign σ : ℤ) *
    (if ∑ ν, (t ν - Finsupp.equivFunOnFinite.symm (J (σ ν) ν)) = c then
      ((∏ ν, ∏ k, (t ν k).choose (J (σ ν) ν k) : ℕ) : ℤ) else 0)
private lemma coeff_sum_sign_prod_dd_monomial (J : Fin (s + 1) → Fin (s + 1) → Fin N → ℕ)
    (t : Fin (s + 1) → Fin N →₀ ℕ) (c : Fin N →₀ ℕ) :
    (∑ σ : Equiv.Perm (Fin (s + 1)),
      Equiv.Perm.sign σ • ∏ ν,
        MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm (J (σ ν) ν))
          (monomial (t ν) (1 : K))).coeff c =
      (zcoef J c t : K) := by
  simp only [hasseDeriv_equivFunOnFinite_monomial, ← monomial_sum_prod, coeff_sum, zcoef]
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul,
    ← map_intCast (C : K →+* MvPolynomial (Fin N) K), coeff_C_mul, coeff_monomial]
private lemma det_dd_eq_sum (J : Fin (s + 1) → Fin (s + 1) → Fin N → ℕ)
    (P : MvPolynomial (Fin N) K) :
    Matrix.det (Matrix.of fun μ ν =>
        MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm (J μ ν)) P) =
      ∑ t : Fin (s + 1) → P.support, (∏ ν, P.coeff (t ν : Fin N →₀ ℕ)) •
        ∑ σ : Equiv.Perm (Fin (s + 1)), Equiv.Perm.sign σ •
          ∏ ν, MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm (J (σ ν) ν))
            (monomial (t ν : Fin N →₀ ℕ) 1) := by
  have hexp : ∀ J' : Fin N → ℕ, MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm J') P =
      ∑ b : P.support, P.coeff (b : Fin N →₀ ℕ) •
        MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm J')
          (monomial (b : Fin N →₀ ℕ) (1 : K)) := by
    intro J'
    conv_lhs => rw [as_sum P]
    rw [← Finset.sum_coe_sort, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply, hexp, Finset.prod_univ_sum, Finset.prod_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_comm]
private lemma prod_choose_le (J : Fin (s + 1) → Fin N → ℕ) (r : Fin N → ℕ)
    (t : Fin (s + 1) → Fin N →₀ ℕ) (ht : ∀ ν k, t ν k ≤ r k) :
    ∏ ν, ∏ k, (t ν k).choose (J ν k) ≤ 2 ^ ((s + 1) * ∑ k, r k) := by
  calc ∏ ν, ∏ k, (t ν k).choose (J ν k) ≤ ∏ _ν : Fin (s + 1), ∏ k, 2 ^ r k := by
        refine Finset.prod_le_prod fun ν _ => Finset.prod_le_prod fun k _ => ?_
        exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (ht ν k))
    _ = 2 ^ ((s + 1) * ∑ k, r k) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul, mul_comm]
private lemma abs_zcoef_le (J : Fin (s + 1) → Fin (s + 1) → Fin N → ℕ) (r : Fin N → ℕ)
    (c : Fin N →₀ ℕ) (t : Fin (s + 1) → Fin N →₀ ℕ) (ht : ∀ ν k, t ν k ≤ r k) :
    |(zcoef J c t : ℝ)| ≤ (s + 1).factorial * 2 ^ ((s + 1) * ∑ k, r k) := by
  rw [zcoef, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcard : ((s + 1).factorial : ℝ) =
      (Finset.univ : Finset (Equiv.Perm (Fin (s + 1)))).card := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [Int.cast_mul, abs_mul]
  have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, one_mul]
  split_ifs
  · push_cast
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast prod_choose_le (fun ν => J (σ ν) ν) r t ht
  · simp
private lemma card_support_le (P : MvPolynomial (Fin N) K) (r : Fin N → ℕ)
    (hr : ∀ b ∈ P.support, ∀ k, b k ≤ r k) :
    Fintype.card P.support ≤ 2 ^ ∑ k, r k := by
  let f : P.support → ((k : Fin N) → Fin (r k + 1)) :=
    fun b k => ⟨(b : Fin N →₀ ℕ) k, Nat.lt_succ_of_le (hr b b.2 k)⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext <| Finsupp.ext fun k => congrArg Fin.val (congrFun h k)
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun k _ => ?_
  rw [Fintype.card_fin]
  exact Nat.lt_two_pow_self
private lemma log_card_fun_support_le (P : MvPolynomial (Fin N) K) (r : Fin N → ℕ)
    (hr : ∀ b ∈ P.support, ∀ k, b k ≤ r k) :
    Real.log (Nat.card (Fin (s + 1) → P.support)) ≤ (s + 1) * (∑ k, r k) * Real.log 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    mul_assoc]
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases Nat.eq_zero_or_pos (Fintype.card P.support) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · have := Real.log_le_log (x := (Fintype.card P.support : ℝ)) (y := (2 : ℝ) ^ ∑ k, r k)
      (by exact_mod_cast hpos) (by exact_mod_cast card_support_le P r hr)
    rwa [Real.log_pow, Nat.cast_sum] at this
private theorem logHeight_det_dd_le [AdmissibleAbsValues K]
    (J : Fin (s + 1) → Fin (s + 1) → Fin N → ℕ) {P : MvPolynomial (Fin N) K} (hP : P ≠ 0)
    (r : Fin N → ℕ) (hr : ∀ b ∈ P.support, ∀ k, b k ≤ r k) :
    Finsupp.logHeight (AddMonoidAlgebra.coeff (Matrix.det (Matrix.of fun μ ν =>
        MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm (J μ ν)) P))) ≤
      (s + 1) * Finsupp.logHeight (AddMonoidAlgebra.coeff P) +
        totalWeight K * (2 * (s + 1) * (∑ k, r k) * Real.log 2 +
          Real.log (s + 1).factorial) := by
  set W := Matrix.det (Matrix.of fun μ ν =>
    MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm (J μ ν)) P) with hWdef
  let x : P.support → K := fun b => P.coeff (b : Fin N →₀ ℕ)
  let X : (Fin (s + 1) → P.support) → K := fun t => ∏ ν, x (t ν)
  let A : W.support × (Fin (s + 1) → P.support) → K :=
    fun jt => (zcoef J jt.1 (fun ν => (jt.2 ν : Fin N →₀ ℕ)) : K)
  have hW : (fun j : W.support => W.coeff (j : Fin N →₀ ℕ)) =
      fun j => ∑ t, A (j, t) * X t := by
    ext j
    refine (MvPolynomial.ext_iff.1 (det_dd_eq_sum J P) (j : Fin N →₀ ℕ)).trans ?_
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, coeff_sum_sign_prod_dd_monomial, smul_eq_mul,
      mul_comm]
  have hX : logHeight X = (s + 1) * logHeight x := by
    simpa [X] using logHeight_fun_prod_eq (ι := fun _ : Fin (s + 1) => P.support)
      (x := fun _ => x) fun _ => coeff_support_ne_zero hP
  have hA : logHeight A ≤ totalWeight K *
      Real.log ((s + 1).factorial * 2 ^ ((s + 1) * ∑ k, r k)) :=
    logHeight_intCast_le (fun jt : W.support × (Fin (s + 1) → P.support) =>
      zcoef J jt.1 (fun ν => (jt.2 ν : Fin N →₀ ℕ)))
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast (s + 1).factorial_pos)
        (one_le_pow₀ (by norm_num)))
      fun jt => by exact_mod_cast abs_zcoef_le J r jt.1 _ fun ν k => hr _ (jt.2 ν).2 k
  have key := logHeight_linearMap_apply_le A X
  rw [← hW, ← logHeight_coeff_eq] at key
  rw [logHeight_coeff_eq P, Real.log_mul (by positivity) (by positivity), Real.log_pow] at *
  have := mul_le_mul_of_nonneg_left (log_card_fun_support_le (s := s) P r hr)
    (Nat.cast_nonneg (totalWeight K) : (0 : ℝ) ≤ _)
  push_cast at hA this ⊢
  nlinarith
end WronskianHeight
section DisjointVariables
variable {K : Type*} [Field K] {n : ℕ}
private noncomputable def joinExp (a : Fin (n + 1) →₀ ℕ) (b : Fin 1 →₀ ℕ) : Fin (n + 2) →₀ ℕ :=
  a.mapDomain Fin.castSucc + b.mapDomain (fun _ => Fin.last (n + 1))
private lemma joinExp_apply_castSucc (a : Fin (n + 1) →₀ ℕ) (b : Fin 1 →₀ ℕ) (i : Fin (n + 1)) :
    joinExp a b i.castSucc = a i := by
  have h1 : i.castSucc ∉ Set.range (fun _ : Fin 1 => Fin.last (n + 1)) := by
    rintro ⟨_, h⟩
    exact (Fin.castSucc_lt_last i).ne' h
  rw [joinExp, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective _),
    Finsupp.mapDomain_of_notMem_range _ _ h1, add_zero]
private lemma joinExp_apply_last (a : Fin (n + 1) →₀ ℕ) (b : Fin 1 →₀ ℕ) :
    joinExp a b (Fin.last (n + 1)) = b 0 := by
  have h1 : Fin.last (n + 1) ∉ Set.range Fin.castSucc := by
    rintro ⟨i, h⟩
    exact (Fin.castSucc_lt_last i).ne h
  have h2 := Finsupp.mapDomain_apply_of_injective (f := fun _ : Fin 1 => Fin.last (n + 1))
    (fun x y _ => Subsingleton.elim x y) b 0
  rw [joinExp, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ h1, zero_add]
  exact h2
private lemma joinExp_injective :
    Function.Injective (fun ab : (Fin (n + 1) →₀ ℕ) × (Fin 1 →₀ ℕ) => joinExp ab.1 ab.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only at h
  refine Prod.ext (Finsupp.ext fun i => ?_) (Finsupp.ext fun i => ?_)
  · simpa [joinExp_apply_castSucc] using congrArg (fun c => c i.castSucc) h
  · rw [Subsingleton.elim i 0]
    simpa [joinExp_apply_last] using congrArg (fun c => c (Fin.last (n + 1))) h
private lemma rename_mul_rename_eq_sum (U : MvPolynomial (Fin (n + 1)) K)
    (V : MvPolynomial (Fin 1) K) :
    rename Fin.castSucc U * rename (fun _ => Fin.last (n + 1)) V =
      ∑ a ∈ U.support, ∑ b ∈ V.support, monomial (joinExp a b) (U.coeff a * V.coeff b) := by
  conv_lhs => rw [as_sum U, as_sum V]
  simp only [map_sum, rename_monomial, Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial,
    joinExp]
  exact Finset.sum_comm
private lemma coeff_rename_mul_rename (U : MvPolynomial (Fin (n + 1)) K)
    (V : MvPolynomial (Fin 1) K) (a : Fin (n + 1) →₀ ℕ) (b : Fin 1 →₀ ℕ) :
    (rename Fin.castSucc U * rename (fun _ => Fin.last (n + 1)) V).coeff (joinExp a b) =
      U.coeff a * V.coeff b := by
  classical
  rw [rename_mul_rename_eq_sum, coeff_sum]
  simp only [coeff_sum, coeff_monomial]
  have hinj := @joinExp_injective n
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'
      rw [ite_eq_right]
      intro h
      exact hb' (congrArg Prod.snd (hinj (a₁ := (a, b')) (a₂ := (a, b)) h))
    · intro hb
      rw [ite_eq_left rfl, notMem_support_iff.mp hb, mul_zero]
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [ite_eq_right]
    intro h
    exact ha' (congrArg Prod.fst (hinj (a₁ := (a', b')) (a₂ := (a, b)) h))
  · intro ha
    refine Finset.sum_eq_zero fun b' _ => ?_
    split_ifs
    · rw [notMem_support_iff.mp ha, zero_mul]
    · rfl
private lemma logHeight_rename_mul_rename [AdmissibleAbsValues K]
    {U : MvPolynomial (Fin (n + 1)) K} (hU : U ≠ 0) {V : MvPolynomial (Fin 1) K} (hV : V ≠ 0) :
    Finsupp.logHeight (AddMonoidAlgebra.coeff
        (rename Fin.castSucc U * rename (fun _ => Fin.last (n + 1)) V)) =
      Finsupp.logHeight (AddMonoidAlgebra.coeff U) +
        Finsupp.logHeight (AddMonoidAlgebra.coeff V) := by
  set W := rename Fin.castSucc U * rename (fun _ => Fin.last (n + 1)) V with hWdef
  let e : U.support × V.support → (Fin (n + 2) →₀ ℕ) := fun ab => joinExp ab.1 ab.2
  have he : Function.Injective e := fun x y h => by
    have := joinExp_injective (n := n) (a₁ := ((x.1 : _), (x.2 : _)))
      (a₂ := ((y.1 : _), (y.2 : _))) h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))
  have hsupp : ∀ c ∈ (AddMonoidAlgebra.coeff W).support, c ∈ Set.range e := by
    intro c hc
    have hc' : W.coeff c ≠ 0 := Finsupp.mem_support_iff.mp hc
    rw [hWdef, rename_mul_rename_eq_sum, coeff_sum] at hc'
    obtain ⟨a, ha, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc'
    rw [coeff_sum] at hc'
    obtain ⟨b, hb, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc'
    rw [coeff_monomial] at hc'
    split_ifs at hc' with h
    · exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), h⟩
    · exact absurd rfl hc'
  unfold Finsupp.logHeight
  rw [mulHeight_finsupp_eq_comp _ he hsupp, mulHeight_finsupp_eq, mulHeight_finsupp_eq,
    Finsupp.mulHeight, Finsupp.mulHeight,
    ← Real.log_mul (mulHeight_ne_zero _) (mulHeight_ne_zero _)]
  congr 1
  have h1 : (fun i => (AddMonoidAlgebra.coeff W) (e i)) =
      fun ab : U.support × V.support => U.coeff (ab.1 : Fin (n + 1) →₀ ℕ) *
        V.coeff (ab.2 : Fin 1 →₀ ℕ) :=
    funext fun ab => coeff_rename_mul_rename U V ab.1 ab.2
  rw [h1, mulHeight_fun_mul_eq (coeff_support_ne_zero hU) (coeff_support_ne_zero hV)]
  rfl
end DisjointVariables
section Numerics
private lemma two_mul_sum_add_last_mul_log_two_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < 1 / 2) (r : Fin (n + 1) → ℕ) (hr : ∀ μ, 0 < r μ)
    (hratio : ∀ μ : Fin n, (r μ.succ : ℝ) / r μ.castSucc ≤ ε ^ (2 ^ n)) :
    (2 * ∑ k, (r k : ℝ) + r (Fin.last n)) * Real.log 2 ≤ 2 * r 0 := by
  set q := ε ^ (2 ^ n) with hq
  have hq0 : 0 ≤ q := by positivity
  have hstep : ∀ μ : Fin n, (r μ.succ : ℝ) ≤ q * r μ.castSucc := fun μ =>
    (div_le_iff₀ (by exact_mod_cast hr μ.castSucc)).mp (hratio μ)
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hr0 : (0 : ℝ) ≤ r 0 := Nat.cast_nonneg _
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by omega
    have hq4 : q ≤ 1 / 4 := by
      rw [hq]
      have : ε ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hε.le hε'.le 2
      norm_num at this ⊢
      linarith
    have h1 := hstep 0
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at h1
    rw [Fin.sum_univ_two, show Fin.last 1 = 1 from rfl]
    have h1' : (r 1 : ℝ) ≤ r 0 / 4 := by nlinarith
    nlinarith
  · have hq16 : q ≤ 1 / 16 := by
      have h4 : 4 ≤ 2 ^ n :=
        (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos hn2)
      have : ε ^ (2 ^ n) ≤ ε ^ 4 := pow_le_pow_of_le_one hε.le (by linarith) h4
      have h' : ε ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ hε.le hε'.le 4
      rw [hq]; norm_num at h' ⊢; linarith
    have hgeom : ∀ k (hk : k < n + 1), (r ⟨k, hk⟩ : ℝ) ≤ q ^ k * r 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        have h := hstep ⟨k, by omega⟩
        have e1 : (Fin.succ ⟨k, by omega⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩ := rfl
        have e2 : (Fin.castSucc ⟨k, by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ := rfl
        rw [e1, e2] at h
        calc (r ⟨k + 1, hk⟩ : ℝ) ≤ q * r ⟨k, by omega⟩ := h
          _ ≤ q * (q ^ k * r 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hq0
          _ = q ^ (k + 1) * r 0 := by ring
    have hsum : ∑ k, (r k : ℝ) ≤ 16 / 15 * r 0 := by
      calc ∑ k, (r k : ℝ) ≤ ∑ k : Fin (n + 1), q ^ (k : ℕ) * r 0 :=
            Finset.sum_le_sum fun k _ => hgeom k k.2
        _ = (∑ i ∈ Finset.range (n + 1), q ^ i) * r 0 := by
            rw [Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => q ^ i * (r 0 : ℝ))]
        _ ≤ (1 - q)⁻¹ * r 0 := by
            refine mul_le_mul_of_nonneg_right ?_ hr0
            have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n + 1) hq0 (by linarith)
            rw [← Finset.range_eq_Ico, pow_zero] at this
            simpa [one_div] using this
        _ ≤ 16 / 15 * r 0 := by
            refine mul_le_mul_of_nonneg_right ?_ hr0
            rw [inv_le_iff_one_le_mul₀ (by linarith)]
            linarith
    have hlast : (r (Fin.last n) : ℝ) ≤ r 0 / 16 := by
      have hqn : q ^ n ≤ q := pow_le_of_le_one hq0 (by linarith) (by omega)
      calc (r (Fin.last n) : ℝ) ≤ q ^ n * r 0 := hgeom n (by omega)
        _ ≤ (1 / 16) * r 0 := mul_le_mul_of_nonneg_right (hqn.trans hq16) hr0
        _ = r 0 / 16 := by ring
    nlinarith
private lemma log_factorial_succ_le (s : ℕ) :
    Real.log (s + 1).factorial ≤ (s + 1) * s * Real.log 2 := by
  have h : (s + 1).factorial ≤ 2 ^ (s * (s + 1)) := by
    calc (s + 1).factorial ≤ (s + 1) ^ (s + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ s) ^ (s + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = 2 ^ (s * (s + 1)) := by rw [← pow_mul]
  calc Real.log (s + 1).factorial ≤ Real.log ((2 : ℝ) ^ (s * (s + 1))) :=
        Real.log_le_log (by exact_mod_cast (s + 1).factorial_pos) (by exact_mod_cast h)
    _ = (s + 1) * s * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
private lemma const_le {n s : ℕ} (r : Fin (n + 1) → ℕ) (hs : s ≤ r (Fin.last n))
    (hnum : (2 * ∑ k, (r k : ℝ) + r (Fin.last n)) * Real.log 2 ≤ 2 * r 0) :
    2 * (s + 1) * (∑ k, (r k : ℝ)) * Real.log 2 + Real.log (s + 1).factorial ≤
      (s + 1) * (2 * r 0) := by
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have : (s + 1) * ((2 * ∑ k, (r k : ℝ) + s) * Real.log 2) ≤ (s + 1) * (2 * r 0) :=
    mul_le_mul_of_nonneg_left (le_trans (by gcongr) hnum) (by positivity)
  nlinarith [log_factorial_succ_le s]
end Numerics
theorem logHeight_generalizedWronskian_add_le {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (r : Fin (n + 1) → ℕ)
    (hr : ∀ μ, 0 < r μ)
    (hratio : ∀ μ : Fin n, (r μ.succ : ℝ) / r μ.castSucc ≤ ε ^ (2 ^ n))
    {P : MvPolynomial (Fin (n + 1)) K} (hP : P ≠ 0) (hP_deg : ∀ i, P.degreeOf i ≤ r i)
    {s : ℕ} (hs : s ≤ r (Fin.last n)) (φ : Fin (s + 1) → MvPolynomial (Fin n) K)
    (ψ : Fin (s + 1) → Polynomial K)
    (hPeq : P = ∑ j, rename Fin.castSucc (φ j) * Polynomial.aeval (X (Fin.last n)) (ψ j))
    (I' : Fin (s + 1) → Fin n → ℕ) (hI : ∀ μ, ∑ k, I' μ k ≤ s)
    (hU : generalizedWronskian I' φ ≠ 0)
    (hV : generalizedWronskian (fun ν _ => (ν : ℕ))
      (fun j => Polynomial.aeval (X 0 : MvPolynomial (Fin 1) K) (ψ j)) ≠ 0) :
    Finsupp.logHeight (AddMonoidAlgebra.coeff (generalizedWronskian I' φ)) /
        Module.finrank ℚ K +
      Finsupp.logHeight (AddMonoidAlgebra.coeff (generalizedWronskian (fun ν _ => (ν : ℕ))
        (fun j => Polynomial.aeval (X 0 : MvPolynomial (Fin 1) K) (ψ j)))) /
        Module.finrank ℚ K ≤
      (s + 1) * (Finsupp.logHeight (AddMonoidAlgebra.coeff P) / Module.finrank ℚ K +
        2 * r 0) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set ψ' : Fin (s + 1) → MvPolynomial (Fin 1) K :=
    fun j => Polynomial.aeval (X 0 : MvPolynomial (Fin 1) K) (ψ j)
  have hPeq' : P = ∑ j, rename Fin.castSucc (φ j) * rename (fun _ => Fin.last (n + 1)) (ψ' j) := by
    rw [hPeq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.aeval_algHom_apply, rename_X]
  have hsum := logHeight_rename_mul_rename hU hV
  rw [← rothWronskian_sum_mul_eq I' φ ψ', ← hPeq'] at hsum
  have hdet : rothWronskian I' P = Matrix.det (Matrix.of fun μ ν =>
      MvPolynomial.hasseDeriv
        (Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ => ℕ) (I' μ) (ν : ℕ))) P) := by
    simp only [Faltings.MvPolynomial.hasseDeriv_eq_inv_prod_factorial_smul,
      Finsupp.equivFunOnFinite_symm_apply_apply, LinearMap.smul_apply]
    rfl
  have hbound := logHeight_det_dd_le (fun μ ν => Fin.snoc (α := fun _ => ℕ) (I' μ) (ν : ℕ)) hP r
    (fun b hb k => (monomial_le_degreeOf k hb).trans (hP_deg k))
  rw [← hdet, hsum, NumberField.totalWeight_eq_finrank] at hbound
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have := mul_le_mul_of_nonneg_left
    (const_le r hs (two_mul_sum_add_last_mul_log_two_le hn hε hε' r hr hratio)) hd.le
  push_cast at hbound
  rw [← add_div, div_le_iff₀ hd, mul_add, add_mul, mul_div_assoc', div_mul_cancel₀ _ hd.ne']
  linarith
end Faltings
end

-- RothWitness.Roth.OneVariable
section
namespace Faltings
open Polynomial Height NumberField
section Helpers
variable {K : Type*} [Field K]
private lemma gaussNorm_one_eq_iSup (v : AbsoluteValue K ℝ) (p : K[X]) :
    p.gaussNorm v 1 = ⨆ n : ℕ, v (p.coeff n) := by
  have hle : ∀ n, v (p.coeff n) ≤ p.gaussNorm v 1 := fun n => by
    simpa using p.le_gaussNorm v zero_le_one n
  obtain ⟨i, hi⟩ := p.exists_eq_gaussNorm v 1
  refine le_antisymm ?_ (ciSup_le hle)
  rw [hi, one_pow, mul_one]
  exact le_ciSup ⟨_, Set.forall_mem_range.2 hle⟩ i
private lemma iSup_support_eq_gaussNorm (v : AbsoluteValue K ℝ) {p : K[X]} (hp : p ≠ 0) :
    ⨆ j : p.support, v (p.coeff j) = p.gaussNorm v 1 := by
  have : Nonempty p.support := ⟨⟨p.natDegree, natDegree_mem_support_of_ne_zero hp⟩⟩
  refine le_antisymm (ciSup_le fun j => by simpa using p.le_gaussNorm v zero_le_one j) ?_
  obtain ⟨i, hi⟩ := p.exists_eq_gaussNorm v 1
  rw [hi, one_pow, mul_one]
  by_cases h : p.coeff i = 0
  · rw [h, map_zero]
    exact Real.iSup_nonneg fun _ => v.nonneg _
  · exact le_ciSup (f := fun j : p.support => v (p.coeff j)) (Set.finite_range _).bddAbove
      ⟨i, mem_support_iff.2 h⟩
private lemma gaussNorm_X_sub_C_pow {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (x : K)
    (i : ℕ) : ((X - C x) ^ i).gaussNorm v 1 = max (v x) 1 ^ i := by
  have h1 : (X - C x).gaussNorm v 1 = max (v x) 1 := by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · have hX : (X : K[X]).gaussNorm v 1 = 1 := by
        rw [← monomial_one_one_eq_X, gaussNorm_monomial, map_one, one_pow, mul_one]
      have hC : (-C x).gaussNorm v 1 = v x := by rw [← C_neg, gaussNorm_C, map_neg_eq_map]
      have := isNonarchimedean_gaussNorm v hv zero_le_one X (-C x)
      rw [hX, hC, ← sub_eq_add_neg] at this
      rwa [max_comm]
    · have := (X - C x).le_gaussNorm v zero_le_one 0
      rwa [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_neg_eq_map, pow_zero,
        mul_one] at this
    · have := (X - C x).le_gaussNorm v zero_le_one 1
      rwa [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero, map_one, one_pow,
        mul_one] at this
  induction i with
  | zero => rw [pow_zero, pow_zero, ← C_1, gaussNorm_C, map_one]
  | succ n ih => rw [pow_succ, gaussNorm_mul hv one_pos, ih, h1, pow_succ]
private lemma X_sub_C_pow_dvd_of_hasseDeriv_eval_eq_zero {P : K[X]} {x : K} {i : ℕ}
    (hzero : ∀ j < i, (hasseDeriv j P).eval x = 0) : (X - C x) ^ i ∣ P := by
  have h := map_dvd (taylorAlgHom (-x)) <|
    X_pow_dvd_iff.2 fun j hj => (taylor_coeff (r := x) (f := P) (n := j)).trans (hzero j hj)
  rw [map_pow, taylorAlgHom_apply, taylorAlgHom_apply, taylor_X, taylor_taylor] at h
  simpa [sub_eq_add_neg] using h
private lemma iSup_vecCons (v : AbsoluteValue K ℝ) (a b : K) :
    ⨆ j : Fin 2, v (![a, b] j) = max (v a) (v b) := by
  refine le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩))
    (max_le ?_ ?_)
  · exact le_ciSup (f := fun j : Fin 2 => v (![a, b] j)) (Set.finite_range _).bddAbove 0
  · exact le_ciSup (f := fun j : Fin 2 => v (![a, b] j)) (Set.finite_range _).bddAbove 1
private lemma arch_bound (w : InfinitePlace K) (x : K) (i : ℕ) (Q : K[X]) :
    max (w x) 1 ^ i * Q.gaussNorm w.1 1 ≤
      2 ^ Q.natDegree * √(((X - C x) ^ i * Q).natDegree + 1) *
        ((X - C x) ^ i * Q).gaussNorm w.1 1 := by
  set φ := w.embedding
  have hG (p : K[X]) : p.gaussNorm w.1 1 = (p.map φ).supNorm := by
    rw [gaussNorm_one_eq_iSup, supNorm_eq_iSup]
    congr 1
    ext n
    rw [coeff_map, InfinitePlace.norm_embedding_eq]
    rfl
  have hx : max (w x) 1 ^ i = ((X - C (φ x)) ^ i).mahlerMeasure := by
    induction i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mahlerMeasure_mul, ← ih, mahlerMeasure_X_sub_C,
        InfinitePlace.norm_embedding_eq, max_comm]
  have hmap : ((X - C x) ^ i * Q).map φ = (X - C (φ x)) ^ i * Q.map φ := by
    simp [Polynomial.map_mul, Polynomial.map_pow]
  have hQ : (Q.map φ).supNorm ≤ 2 ^ Q.natDegree * (Q.map φ).mahlerMeasure := by
    refine (supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure _).trans ?_
    rw [natDegree_map]
    gcongr
    · exact mahlerMeasure_nonneg _
    · exact_mod_cast Nat.choose_le_two_pow _ _
  calc max (w x) 1 ^ i * Q.gaussNorm w.1 1
      = ((X - C (φ x)) ^ i).mahlerMeasure * (Q.map φ).supNorm := by rw [hx, hG]
    _ ≤ ((X - C (φ x)) ^ i).mahlerMeasure * (2 ^ Q.natDegree * (Q.map φ).mahlerMeasure) := by
        gcongr
        exact mahlerMeasure_nonneg _
    _ = 2 ^ Q.natDegree * (((X - C x) ^ i * Q).map φ).mahlerMeasure := by
        rw [hmap, mahlerMeasure_mul]; ring
    _ ≤ 2 ^ Q.natDegree * (√((((X - C x) ^ i * Q).map φ).natDegree + 1) *
          (((X - C x) ^ i * Q).map φ).supNorm) := by
        gcongr
        exact mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _
    _ = _ := by rw [natDegree_map, ← hG]; ring
variable [NumberField K]
private lemma mulHeight_coeff_eq {p : K[X]} (hp : p ≠ 0) :
    Finsupp.mulHeight p.toFinsupp.coeff =
      (∏ w : InfinitePlace K, p.gaussNorm w.1 1 ^ w.mult) *
        ∏ᶠ v : FinitePlace K, p.gaussNorm v.1 1 := by
  have hne : (fun j : p.support => p.coeff j) ≠ 0 := fun h =>
    (mem_support_iff.1 (natDegree_mem_support_of_ne_zero hp))
      (congrFun h ⟨_, natDegree_mem_support_of_ne_zero hp⟩)
  change mulHeight (fun j : p.support => p.coeff j) = _
  rw [NumberField.mulHeight_eq hne]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => by rw [← iSup_support_eq_gaussNorm w.1 hp]; rfl
  · exact finprod_congr fun v => by rw [← iSup_support_eq_gaussNorm v.1 hp]; rfl
private lemma four_pow_mul_le (r : ℕ) : 4 ^ r * (r + 2) ≤ 7 ^ (r + 1) := by
  induction r with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, pow_succ]
    nlinarith [Nat.zero_le (4 ^ n * n), Nat.zero_le (4 ^ n)]
private lemma const_le_exp (r : ℕ) (hr : 1 ≤ r) :
    (2 : ℝ) ^ (r - 1) * √(r + 1) ≤ Real.exp r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero,
    mul_pow, ← pow_mul, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have h7 : (7 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
  calc (2 : ℝ) ^ (s * 2) * ((s + 1 : ℕ) + 1) = 4 ^ s * (s + 2) := by
        rw [mul_comm s, pow_mul]; push_cast; ring
    _ ≤ 7 ^ (s + 1) := by exact_mod_cast four_pow_mul_le s
    _ ≤ (Real.exp 1 ^ 2) ^ (s + 1) := by gcongr
    _ = Real.exp (2 * (s + 1 : ℕ)) := by
        rw [← pow_mul, ← Real.exp_nat_mul]; push_cast; ring_nf
private lemma mulHeight₁_pow_mul_le {x : K} {i : ℕ} {Q : K[X]} (hQ : Q ≠ 0) {c : ℝ}
    (hc : 2 ^ Q.natDegree * √(((X - C x) ^ i * Q).natDegree + 1) ≤ c) :
    mulHeight₁ x ^ i * Finsupp.mulHeight Q.toFinsupp.coeff ≤
      c ^ Module.finrank ℚ K * Finsupp.mulHeight ((X - C x) ^ i * Q).toFinsupp.coeff := by
  have hP : (X - C x) ^ i * Q ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x)) hQ
  have h1 : ![x ^ i, (1 : K)] ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have hq : (fun j : Q.support => Q.coeff j) ≠ 0 := fun h =>
    (mem_support_iff.1 (natDegree_mem_support_of_ne_zero hQ))
      (congrFun h ⟨_, natDegree_mem_support_of_ne_zero hQ⟩)
  have hz : (fun a : Fin 2 × Q.support => ![x ^ i, (1 : K)] a.1 * Q.coeff a.2) ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hq
    exact mul_ne_zero one_ne_zero hj (congrFun h (1, j))
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  change _ * mulHeight (fun j : Q.support => Q.coeff j) ≤ _
  rw [← mulHeight₁_pow, mulHeight₁_eq_mulHeight, ← mulHeight_fun_mul_eq h1 hq,
    NumberField.mulHeight_eq hz, mulHeight_coeff_eq hP]
  have hpl (v : AbsoluteValue K ℝ) :
      ⨆ a : Fin 2 × Q.support, v (![x ^ i, (1 : K)] a.1 * Q.coeff a.2) =
        max (v x) 1 ^ i * Q.gaussNorm v 1 := by
    rw [Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v ![x ^ i, (1 : K)]
      (fun j : Q.support => Q.coeff j), iSup_vecCons, iSup_support_eq_gaussNorm v hQ, map_pow,
      map_one]
    rcases le_total (v x) 1 with h | h
    · rw [max_eq_right (pow_le_one₀ (v.nonneg x) h), max_eq_right h, one_pow]
    · rw [max_eq_left (one_le_pow₀ h), max_eq_left h]
  have hfin : (∏ᶠ v : FinitePlace K,
      ⨆ a : Fin 2 × Q.support, v (![x ^ i, (1 : K)] a.1 * Q.coeff a.2)) =
        ∏ᶠ v : FinitePlace K, ((X - C x) ^ i * Q).gaussNorm v.1 1 := by
    refine finprod_congr fun v => ?_
    have hv : IsNonarchimedean v.1 := fun a b => FinitePlace.add_le v a b
    refine (hpl v.1).trans ?_
    rw [gaussNorm_mul hv one_pos, gaussNorm_X_sub_C_pow hv]
  rw [hfin, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (finprod_nonneg fun v => gaussNorm_nonneg _ _ zero_le_one)
  have hd : ∑ w : InfinitePlace K, w.mult = Module.finrank ℚ K := by
    rw [← totalWeight_eq_sum_mult, totalWeight_eq_finrank]
  rw [← hd, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (Real.iSup_nonneg fun _ => w.val.nonneg _) _)
    fun w _ => ?_
  refine ((congrArg (· ^ w.mult) (hpl w.1)).trans_le ?_)
  rw [← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (pow_nonneg (le_max_of_le_right zero_le_one) _)
    (gaussNorm_nonneg _ _ zero_le_one)) ?_ _
  refine (arch_bound w x i Q).trans ?_
  exact mul_le_mul_of_nonneg_right hc (gaussNorm_nonneg _ _ zero_le_one)
private lemma mulHeight₁_pow_le_exp_pow_mul {P : K[X]} (hP : P ≠ 0) {r : ℕ}
    (hdeg : P.natDegree ≤ r) {x : K} {i : ℕ} (hzero : ∀ j < i, (hasseDeriv j P).eval x = 0) :
    mulHeight₁ x ^ i ≤ Real.exp r ^ Module.finrank ℚ K * Finsupp.mulHeight P.toFinsupp.coeff := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [pow_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Real.one_le_exp (by positivity)))
      (one_le_finsuppMulHeight _)
  obtain ⟨Q, rfl⟩ := X_sub_C_pow_dvd_of_hasseDeriv_eval_eq_zero hzero
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
  have hdegP : ((X - C x) ^ i * Q).natDegree = i + Q.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero x)) hQ, natDegree_pow, natDegree_X_sub_C,
      mul_one]
  have hc : 2 ^ Q.natDegree * √(((X - C x) ^ i * Q).natDegree + 1) ≤ Real.exp r :=
    (mul_le_mul (pow_le_pow_right₀ one_le_two (by omega))
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hdeg 1)) (by positivity)
      (by positivity)).trans (const_le_exp r (by omega))
  exact (le_mul_of_one_le_right (by positivity) (one_le_finsuppMulHeight _)).trans
    (mulHeight₁_pow_mul_le hQ hc)
end Helpers
theorem mul_logHeight₁_le_logHeight_add_of_hasseDeriv
    {K : Type*} [Field K] [NumberField K] {P : K[X]} (hP : P ≠ 0) {r : ℕ}
    (hdeg : P.natDegree ≤ r) {x : K} {i : ℕ}
    (hzero : ∀ j < i, (hasseDeriv j P).eval x = 0) (_hne : (hasseDeriv i P).eval x ≠ 0) :
    i * (Height.logHeight₁ x / Module.finrank ℚ K) ≤
      Finsupp.logHeight P.toFinsupp.coeff / Module.finrank ℚ K + r := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h := Real.log_le_log (pow_pos (mulHeight₁_pos x) i)
    (mulHeight₁_pow_le_exp_pow_mul hP hdeg hzero)
  rw [Real.log_mul (by positivity) (zero_lt_one.trans_le (one_le_finsuppMulHeight _)).ne',
    Real.log_pow, Real.log_pow, Real.log_exp, ← logHeight₁_eq_log_mulHeight₁,
    ← mulHeight_finsupp_eq, ← Finsupp.logHeight] at h
  rw [mul_div_assoc', div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith
end Faltings
open Polynomial
namespace Faltings
theorem le_mul_of_hasseDeriv_eval_ne_zero {K : Type*} [Field K] [NumberField K]
    {P : K[X]} (hP : P ≠ 0) {r : ℕ} (hdeg : P.natDegree ≤ r) {ξ : K} {i : ℕ}
    (hzero : ∀ j < i, (hasseDeriv j P).eval ξ = 0) (hne : (hasseDeriv i P).eval ξ ≠ 0)
    {ε : ℝ} (hε : 0 < ε)
    (hheight : ε⁻¹ * (Finsupp.logHeight P.toFinsupp.coeff / Module.finrank ℚ K + r) ≤
      r * (Height.logHeight₁ ξ / Module.finrank ℚ K)) :
    (i : ℝ) ≤ ε * r := by
  have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hmain := mul_logHeight₁_le_logHeight_add_of_hasseDeriv hP hdeg hzero hne
  have hp0 := div_nonneg (zero_le_finsuppLogHeight P.toFinsupp.coeff) hd
  have hx0 := div_nonneg (Height.zero_le_logHeight₁ ξ) hd
  set hx := Height.logHeight₁ ξ / Module.finrank ℚ K
  set hp := Finsupp.logHeight P.toFinsupp.coeff / Module.finrank ℚ K
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : i = 0 := by
      by_contra h
      exact hne (by rw [hasseDeriv_eq_zero_of_lt_natDegree P i (by omega)]; simp)
    simp [this]
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [inv_mul_le_iff₀ hε] at hheight
  have hxpos : 0 < hx := by
    refine hx0.lt_of_ne fun h => ?_
    rw [← h, mul_zero, mul_zero] at hheight
    linarith
  exact le_of_mul_le_mul_right (by nlinarith) hxpos
end Faltings
end

-- RothWitness.Roth.Wronskian.Degree
section
open MvPolynomial
namespace Faltings
section Helpers
variable {K : Type*} [Field K] {l : ℕ}
private lemma degreeOf_pderiv_le (μ k : Fin l) (p : MvPolynomial (Fin l) K) :
    degreeOf μ (pderiv k p) ≤ degreeOf μ p := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  calc m μ ≤ (m + Finsupp.single k 1 : Fin l →₀ ℕ) μ := by simp
    _ ≤ degreeOf μ p := monomial_le_degreeOf μ (mem_support_iff.2 (left_ne_zero_of_mul hm))
private def degreeOfNonincreasing (μ : Fin l) :
    Submonoid (Module.End K (MvPolynomial (Fin l) K)) where
  carrier := {E | ∀ p, degreeOf μ (E p) ≤ degreeOf μ p}
  one_mem' _ := le_rfl
  mul_mem' hE hF p := (hE _).trans (hF p)
private lemma degreeOf_dividedDeriv_le (μ : Fin l) (I : Fin l → ℕ) (p : MvPolynomial (Fin l) K) :
    degreeOf μ ((∏ k, ((I k).factorial : K))⁻¹ •
      (List.ofFn fun k : Fin l => (pderiv k).toLinearMap ^ I k).prod p) ≤ degreeOf μ p := by
  rw [smul_eq_C_mul]
  refine (degreeOf_C_mul_le _ _ _).trans <|
    (degreeOfNonincreasing μ).list_prod_mem (l := List.ofFn _) (fun E hE => ?_) p
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hE
  exact pow_mem (show _ ∈ degreeOfNonincreasing μ from degreeOf_pderiv_le μ k) _
private lemma degreeOf_det_le {n : Type*} [Fintype n] [DecidableEq n] (μ : Fin l)
    (M : Matrix n n (MvPolynomial (Fin l) K)) {r : ℕ} (hM : ∀ i j, degreeOf μ (M i j) ≤ r) :
    degreeOf μ M.det ≤ Fintype.card n * r := by
  rw [Matrix.det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => (degreeOf_mul_le _ _ _).trans ?_)
  rw [← map_intCast (C : K →+* MvPolynomial (Fin l) K), degreeOf_C, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hM (σ i) i
end Helpers
theorem degreeOf_generalizedWronskian_le {K : Type*} [Field K] [CharZero K] {l s : ℕ}
    (I : Fin (s + 1) → Fin l → ℕ) (f : Fin (s + 1) → MvPolynomial (Fin l) K) (μ : Fin l)
    {r : ℕ} (hf : ∀ j, degreeOf μ (f j) ≤ r) :
    degreeOf μ (generalizedWronskian I f) ≤ (s + 1) * r := by
  rw [generalizedWronskian]
  exact (degreeOf_det_le μ (Matrix.of _) fun ν j =>
    (degreeOf_dividedDeriv_le μ (I ν) (f j)).trans (hf j)).trans_eq (by simp)
end Faltings
end
