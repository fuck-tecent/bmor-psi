import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk018

-- RothWitness.Roth.Main
section
open MvPolynomial
open scoped ENNReal
namespace Faltings
section OneVariable
variable {K : Type*} [Field K]
private lemma logHeight_uniqueAlgEquiv [Height.AdmissibleAbsValues K]
    (Q : MvPolynomial (Fin 1) K) :
    Finsupp.logHeight (uniqueAlgEquiv K (Fin 1) Q).toFinsupp.coeff =
      Finsupp.logHeight (AddMonoidAlgebra.coeff Q) := by
  let e : ℕ ≃ (Fin 1 →₀ ℕ) := (Finsupp.equivFunOnFinite.trans (Equiv.funUnique (Fin 1) ℕ)).symm
  have he (n : ℕ) : e n = Finsupp.single 0 n :=
    Finsupp.ext fun i => by simp [e, Fin.fin_one_eq_zero i]
  have h : ⇑(uniqueAlgEquiv K (Fin 1) Q).toFinsupp.coeff = ⇑(AddMonoidAlgebra.coeff Q) ∘ e := by
    funext n
    simp only [Function.comp_apply, he]
    exact coeff_uniqueAlgEquiv (R := K) (σ := Fin 1) (P := Q) (n := n)
  unfold Finsupp.logHeight
  rw [h, Height.mulHeight_comp_equiv]
private lemma eval_uniqueAlgEquiv (ξ : K) (q : MvPolynomial (Fin 1) K) :
    Polynomial.eval ξ (uniqueAlgEquiv K (Fin 1) q) = eval (fun _ => ξ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p n hp => rw [map_mul, Polynomial.eval_mul, hp]; simp
private lemma natDegree_uniqueAlgEquiv_le {Q : MvPolynomial (Fin 1) K} {R : ℕ}
    (h : Q.degreeOf 0 ≤ R) : (uniqueAlgEquiv K (Fin 1) Q).natDegree ≤ R := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [coeff_uniqueAlgEquiv (R := K) (σ := Fin 1)]
  by_contra hc
  have := monomial_le_degreeOf 0 (mem_support_iff.2 hc)
  simp at this
  omega
private lemma exists_dividedDeriv_ne_zero_one_var [NumberField K] {Q : MvPolynomial (Fin 1) K}
    (hQ : Q ≠ 0) {R : ℕ} (hdeg : Q.degreeOf 0 ≤ R) (ξ : K) {ε : ℝ} (hε : 0 < ε)
    (hheight : ε⁻¹ * (Finsupp.logHeight (AddMonoidAlgebra.coeff Q) / Module.finrank ℚ K + R) ≤
      R * (Height.logHeight₁ ξ / Module.finrank ℚ K)) :
    ∃ i : ℕ, eval (fun _ => ξ) (((i.factorial : K))⁻¹ • ((pderiv (0 : Fin 1)).toLinearMap ^ i) Q)
      ≠ 0 ∧ (i : ℝ) ≤ ε * R := by
  set p := uniqueAlgEquiv K (Fin 1) Q
  have hp : p ≠ 0 := fun h => hQ ((uniqueAlgEquiv K (Fin 1)).injective (h.trans (map_zero _).symm))
  have hex : ∃ i, (Polynomial.hasseDeriv i p).eval ξ ≠ 0 := by
    by_contra! h
    apply hp
    apply Polynomial.taylor_injective ξ
    ext n
    simp [Polynomial.taylor_coeff, h]
  classical
  refine ⟨Nat.find hex, ?_, ?_⟩
  · rw [← eval_uniqueAlgEquiv, uniqueAlgEquiv_divided_pderiv]
    exact Nat.find_spec hex
  · refine le_mul_of_hasseDeriv_eval_ne_zero hp (natDegree_uniqueAlgEquiv_le hdeg)
      (fun j hj => ?_) (Nat.find_spec hex) hε ?_
    · simpa using Nat.find_min hex hj
    · rwa [logHeight_uniqueAlgEquiv]
end OneVariable
section Index
variable {K : Type*} [Field K] [CharZero K] {m : ℕ} (r : Fin m → ℕ+) (ς₀ : Fin m → K)
private lemma sum_div_eq_div (I : Fin m → ℕ) :
    ∑ μ, ((I μ : ℝ≥0∞) / (r μ : ℝ≥0∞)) =
      ((∑ μ, I μ * ((∏ ν, (r ν : ℕ)) / r μ) : ℕ) : ℝ≥0∞) / ((∏ ν, (r ν : ℕ) : ℕ) : ℝ≥0∞) := by
  set L : ℕ := ∏ ν, (r ν : ℕ)
  have hL : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ => (r ν).ne_zero
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hdvd : (r μ : ℕ) ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ μ)
  have hw : ((r μ : ℕ) : ℝ≥0∞) * ((L / r μ : ℕ) : ℝ≥0∞) = (L : ℝ≥0∞) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hw0 : L / r μ ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hdvd) (r μ).pos).ne'
  rw [← hw, Nat.cast_mul, ← div_eq_mul_inv,
    ENNReal.mul_div_mul_right _ _ (by exact_mod_cast hw0) (ENNReal.natCast_ne_top _)]
private lemma exists_eval_ne_zero_sum_eq_index {Q : MvPolynomial (Fin m) K}
    (hQ : MvPolynomial.index r ς₀ Q < ⊤) :
    ∃ I : Fin m →₀ ℕ, eval ς₀ ((∏ μ, ((I μ).factorial : K))⁻¹ •
        (List.ofFn fun μ : Fin m => (pderiv μ).toLinearMap ^ I μ :
          List (Module.End K (MvPolynomial (Fin m) K))).prod Q) ≠ 0 ∧
      ∑ μ, ((I μ : ℝ≥0∞) / (r μ : ℝ≥0∞)) = MvPolynomial.index r ς₀ Q := by
  classical
  set key : (Fin m →₀ ℕ) → ℕ := fun I => ∑ μ, I μ * ((∏ ν, (r ν : ℕ)) / r μ)
  have hex : ∃ k, ∃ I : Fin m →₀ ℕ, eval ς₀ ((∏ μ, ((I μ).factorial : K))⁻¹ •
        (List.ofFn fun μ : Fin m => (pderiv μ).toLinearMap ^ I μ :
          List (Module.End K (MvPolynomial (Fin m) K))).prod Q) ≠ 0 ∧ key I = k := by
    by_contra! h
    refine hQ.ne (iInf₂_eq_top.2 fun I hI => absurd rfl (h _ I hI))
  obtain ⟨I, hI, hk⟩ := Nat.find_spec hex
  refine ⟨I, hI, le_antisymm ?_ (iInf₂_le I hI)⟩
  refine le_iInf₂ fun J hJ => ?_
  rw [sum_div_eq_div, sum_div_eq_div]
  refine ENNReal.div_le_div_right ?_ _
  exact Nat.cast_le.2 (show key I ≤ key J from hk.trans_le (Nat.find_min' hex ⟨J, hJ, rfl⟩))
end Index
section Rename
variable {K : Type*} [Field K]
private lemma pderiv_pow_rename {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f) (x : σ)
    (e : ℕ) (p : MvPolynomial σ K) :
    ((pderiv (f x)).toLinearMap ^ e : Module.End K (MvPolynomial τ K)) (rename f p) =
      rename f (((pderiv x).toLinearMap ^ e : Module.End K (MvPolynomial σ K)) p) := by
  induction e generalizing p with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
    exact congrArg _ (pderiv_rename hf x p)
private lemma ofFn_prod_pderiv_rename {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {N : ℕ} (g : Fin N → σ) (e : Fin N → ℕ) (p : MvPolynomial σ K) :
    (List.ofFn fun k => (pderiv (f (g k))).toLinearMap ^ e k :
        List (Module.End K (MvPolynomial τ K))).prod (rename f p) =
      rename f ((List.ofFn fun k => (pderiv (g k)).toLinearMap ^ e k :
        List (Module.End K (MvPolynomial σ K))).prod p) := by
  induction N generalizing p with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, ih (fun k => g k.succ)
      (fun k => e k.succ), pderiv_pow_rename hf, List.ofFn_succ, List.prod_cons,
      Module.End.mul_apply]
private lemma dividedDeriv_snoc_zero_rename_castSucc {n : ℕ} (J : Fin (n + 1) → ℕ)
    (U : MvPolynomial (Fin (n + 1)) K) :
    (∏ k, ((Fin.snoc (α := fun _ => ℕ) J 0 k).factorial : K))⁻¹ •
        (List.ofFn fun k => (pderiv k).toLinearMap ^ Fin.snoc (α := fun _ => ℕ) J 0 k :
          List (Module.End K (MvPolynomial (Fin (n + 2)) K))).prod (rename Fin.castSucc U) =
      rename Fin.castSucc ((∏ k, ((J k).factorial : K))⁻¹ •
        (List.ofFn fun k => (pderiv k).toLinearMap ^ J k :
          List (Module.End K (MvPolynomial (Fin (n + 1)) K))).prod U) := by
  rw [List.ofFn_succ', List.prod_concat, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one]
  rw [map_smul]
  congr 1
  exact ofFn_prod_pderiv_rename (Fin.castSucc_injective _) id J U
private lemma dividedDeriv_snoc_rename_last {n : ℕ} (i : ℕ) (V : MvPolynomial (Fin 1) K) :
    (∏ k, ((Fin.snoc (α := fun _ => ℕ) (0 : Fin (n + 1) → ℕ) i k).factorial : K))⁻¹ •
        (List.ofFn fun k => (pderiv k).toLinearMap ^ Fin.snoc (α := fun _ => ℕ)
          (0 : Fin (n + 1) → ℕ) i k :
          List (Module.End K (MvPolynomial (Fin (n + 2)) K))).prod
          (rename (fun _ => Fin.last (n + 1)) V) =
      rename (fun _ => Fin.last (n + 1)) (((i.factorial : K))⁻¹ •
        ((pderiv (0 : Fin 1)).toLinearMap ^ i : Module.End K (MvPolynomial (Fin 1) K)) V) := by
  rw [List.ofFn_succ', List.prod_concat, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply, pow_zero, Nat.factorial_zero,
    Nat.cast_one, List.ofFn_const, List.prod_replicate, one_pow, Finset.prod_const_one, one_mul]
  rw [map_smul]
  congr 1
  exact pderiv_pow_rename (f := fun _ : Fin 1 => Fin.last (n + 1))
    (fun a b _ => Subsingleton.elim a b) 0 i V
end Rename
section Main
variable {K : Type*} [Field K]
private lemma sum_div_eq_ofReal {m : ℕ} (r : Fin m → ℕ+) (I : Fin m → ℕ) :
    ∑ μ, ((I μ : ℝ≥0∞) / (r μ : ℝ≥0∞)) =
      ENNReal.ofReal (∑ μ, (I μ : ℝ) / ((r μ : ℕ) : ℝ)) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun μ _ => by positivity]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (r μ).pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]
private lemma index_le_of_eval_ne_zero [CharZero K] {m : ℕ} (r : Fin m → ℕ+)
    (ς₀ : Fin m → K) {Q : MvPolynomial (Fin m) K} (I : Fin m → ℕ)
    (h : eval ς₀ ((∏ μ, ((I μ).factorial : K))⁻¹ •
        (List.ofFn fun μ : Fin m => (pderiv μ).toLinearMap ^ I μ :
          List (Module.End K (MvPolynomial (Fin m) K))).prod Q) ≠ 0) :
    MvPolynomial.index r ς₀ Q ≤ ∑ μ, ((I μ : ℝ≥0∞) / (r μ : ℝ≥0∞)) :=
  iInf₂_le (Finsupp.equivFunOnFinite.symm I) h
private lemma index_le_index_dividedDeriv_add [CharZero K] {m : ℕ} (r : Fin m → ℕ+)
    (ς₀ : Fin m → K) (Q : MvPolynomial (Fin m) K) (I : Fin m → ℕ) :
    MvPolynomial.index r ς₀ Q ≤ MvPolynomial.index r ς₀
        ((∏ μ, ((I μ).factorial : K))⁻¹ •
        (List.ofFn fun μ : Fin m => (pderiv μ).toLinearMap ^ I μ :
          List (Module.End K (MvPolynomial (Fin m) K))).prod Q) +
      ∑ μ, ((I μ : ℝ≥0∞) / (r μ : ℝ≥0∞)) :=
  MvPolynomial.index_le_index_hasseDeriv_add r ς₀ Q (Finsupp.equivFunOnFinite.symm I)
private lemma uniqueAlgEquiv_aeval_X (p : Polynomial K) :
    uniqueAlgEquiv K (Fin 1) (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) K) p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial]
private lemma aeval_X_zero_injective :
    Function.Injective (Polynomial.aeval (R := K) (X 0 : MvPolynomial (Fin 1) K)) :=
  Function.LeftInverse.injective (uniqueAlgEquiv_aeval_X (K := K))
private lemma degreeOf_aeval_X_le (p : Polynomial K) :
    (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) K) p).degreeOf 0 ≤ p.natDegree := by
  rw [degreeOf_le_iff]
  intro d hd
  have h := coeff_uniqueAlgEquiv (R := K) (σ := Fin 1)
    (P := Polynomial.aeval (X 0 : MvPolynomial (Fin 1) K) p) (d 0)
  rw [uniqueAlgEquiv_aeval_X, show (Finsupp.single default (d 0) : Fin 1 →₀ ℕ) = d from
    (Finsupp.unique_single d).symm] at h
  exact Polynomial.le_natDegree_of_ne_zero (h ▸ mem_support_iff.1 hd)
private lemma le_two_mul_of_min_le {t M ε : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (h : min (t / 2) (t ^ 2 / 2) ≤ 2 * M * ε ^ 2) : t ≤ 2 * M * ε := by
  refine (pow_le_pow_iff_left₀ ht (by positivity) two_ne_zero).1 ?_
  rcases min_choice (t / 2) (t ^ 2 / 2) with h' | h' <;> rw [h'] at h <;>
    nlinarith [mul_le_mul_of_nonneg_left htM ht,
      mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ M * ε ^ 2)]
private lemma mul_sub_le_sum_max_sub {s : ℕ} {a δ : ℝ} (hδ : 0 ≤ δ) {b : Fin (s + 1) → ℝ}
    (h : ((s : ℝ) + 1) * a ≤ ∑ ν, max (b ν) 0) :
    ((s : ℝ) + 1) * (a - δ) ≤ ∑ ν, max (b ν - δ) 0 := by
  have h2 (ν : Fin (s + 1)) : max (b ν) 0 - δ ≤ max (b ν - δ) 0 := by
    rcases le_total 0 (b ν) with hb | hb
    · rw [max_eq_left hb]
      exact le_max_left _ _
    · rw [max_eq_right hb]
      linarith [le_max_right (b ν - δ) 0]
  calc ((s : ℝ) + 1) * (a - δ) = (s + 1) * a - ∑ _ν : Fin (s + 1), δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ ν, max (b ν) 0 - ∑ _ν : Fin (s + 1), δ := by gcongr
    _ = ∑ ν, (max (b ν) 0 - δ) := by rw [Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum fun ν _ => h2 ν
private def RothStatement (K : Type*) [Field K] [NumberField K] (n : ℕ) : Prop :=
  ∀ (P : MvPolynomial (Fin (n + 1)) K), P ≠ 0 → ∀ (r : Fin (n + 1) → ℕ), (∀ μ, 0 < r μ) →
    (∀ μ, P.degreeOf μ ≤ r μ) → ∀ (ς₀ : Fin (n + 1) → K) {ε : ℝ}, 0 < ε →
    (∀ (μ : Fin (n + 1)) (hμ : μ.val + 1 < n + 1),
      (r ⟨μ.val + 1, hμ⟩ : ℝ) / r μ ≤ ε ^ (2 ^ (n + 1 - 1))) →
    (∀ μ, (ε ^ (2 ^ (n + 1 - 1)))⁻¹ *
        (Finsupp.logHeight (AddMonoidAlgebra.coeff P) / Module.finrank ℚ K +
          2 * ((n + 1 : ℕ) : ℝ) * r 0) ≤
      r μ * (Height.logHeight₁ (ς₀ μ) / Module.finrank ℚ K)) →
    ∃ I : Fin (n + 1) → ℕ,
      eval ς₀ ((∏ μ, ((I μ).factorial : K))⁻¹ •
          (List.ofFn fun μ => (pderiv μ).toLinearMap ^ I μ :
            List (Module.End K (MvPolynomial (Fin (n + 1)) K))).prod P) ≠ 0 ∧
        ∑ μ, (I μ : ℝ) / r μ ≤ 2 * ((n + 1 : ℕ) : ℝ) * ε
private lemma roth_base [NumberField K] : RothStatement K 0 := by
  intro P hP r hr hdeg ς₀ ε hε _ hZ
  have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  have hP0 := div_nonneg (zero_le_finsuppLogHeight (AddMonoidAlgebra.coeff P)) hd
  have hr0 : (0 : ℝ) < r 0 := by exact_mod_cast hr 0
  obtain ⟨i, hi, hiε⟩ := exists_dividedDeriv_ne_zero_one_var hP (hdeg 0) (ς₀ 0) hε (by
    have := hZ 0
    simp only [Nat.zero_add, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, mul_one] at this
    refine le_trans ?_ this
    gcongr
    linarith)
  have hς : ς₀ = fun _ => ς₀ 0 := funext fun μ => by rw [Fin.fin_one_eq_zero μ]
  refine ⟨fun _ => i, ?_, ?_⟩
  · rw [hς]
    simpa [List.ofFn_succ, Fin.prod_univ_one] using hi
  · rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, div_le_iff₀ hr0]
    push_cast
    nlinarith
private lemma roth_step [NumberField K] (n : ℕ) (ih : RothStatement K n) :
    RothStatement K (n + 1) := by
  intro P hP r hr hdeg ς₀ ε hε hratio hZ
  simp only [Nat.add_sub_cancel] at hratio hZ
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  set hPh := Finsupp.logHeight (AddMonoidAlgebra.coeff P) / Module.finrank ℚ K with hPh_def
  have hPh0 : 0 ≤ hPh := div_nonneg (zero_le_finsuppLogHeight _) hd.le
  set r' : Fin (n + 1 + 1) → ℕ+ := fun μ => ⟨r μ, hr μ⟩ with hr'_def
  have hind : MvPolynomial.index r' ς₀ P ≤ ((n + 1 + 1 : ℕ) : ℝ≥0∞) :=
    MvPolynomial.index_le_of_degreeOf_le r' ς₀ hP hdeg
  obtain ⟨I₀, hI₀, hw⟩ := exists_eval_ne_zero_sum_eq_index r' ς₀
    (hind.trans_lt (ENNReal.natCast_lt_top _))
  refine ⟨⇑I₀, hI₀, ?_⟩
  set t := ∑ μ, (I₀ μ : ℝ) / r μ with ht_def
  have ht0 : 0 ≤ t := by positivity
  have htE : MvPolynomial.index r' ς₀ P = ENNReal.ofReal t := by
    rw [← hw, sum_div_eq_ofReal]
    rfl
  have htm : t ≤ n + 2 := by
    have := htE ▸ hind
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    push_cast at this
    linarith
  push_cast
  rcases le_or_gt (1 / 2) ε with hε2 | hε2
  · nlinarith
  set N := 2 ^ (n + 1) with hN
  have hN2 : 2 ≤ N := by
    rw [hN, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega
  have hεN : ε ^ N ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le (by linarith) hN2
  have hεN0 : 0 < ε ^ N := by positivity
  have hεN1 : ε ^ N ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have hrpos : ∀ μ, (0 : ℝ) < r μ := fun μ => by exact_mod_cast hr μ
  have hratio' : ∀ μ : Fin (n + 1), (r μ.succ : ℝ) / r μ.castSucc ≤ ε ^ N := fun μ =>
    hratio μ.castSucc (by simp only [Fin.val_castSucc]; omega)
  have hanti : Antitone r := Fin.antitone_iff_succ_le.2 fun μ => by
    have h1 := hratio' μ
    rw [div_le_iff₀ (hrpos _)] at h1
    exact_mod_cast (show (r μ.succ : ℝ) ≤ r μ.castSucc by nlinarith [hrpos μ.castSucc])
  obtain ⟨s, φ, ψ, hs, hφ, hψ, hφdeg, hψdeg, hPeq⟩ :=
    exists_sum_rename_mul_aeval_eq (n := n + 1) (by omega) r hP hdeg
  obtain ⟨I', hI'sum, hU⟩ := exists_generalizedWronskian_ne_zero hφ
  set ψ' : Fin (s + 1) → MvPolynomial (Fin 1) K :=
    fun j => Polynomial.aeval (X 0 : MvPolynomial (Fin 1) K) (ψ j) with hψ'_def
  have hψ' : LinearIndependent K ψ' :=
    hψ.map' (Polynomial.aeval (R := K) (X 0 : MvPolynomial (Fin 1) K)).toLinearMap
      (LinearMap.ker_eq_bot.2 aeval_X_zero_injective)
  have hV := (generalizedWronskian_ne_zero_iff_linearIndependent ψ').2 hψ'
  have hI : ∀ μ, ∑ k, I' μ k ≤ s := fun μ => (hI'sum μ).trans (Nat.lt_succ_iff.1 μ.isLt)
  have hheights := logHeight_generalizedWronskian_add_le (n := n + 1) (by omega) hε
    (by linarith) r hr hratio' hP hdeg hs φ ψ hPeq I' hI hU hV
  set U := generalizedWronskian I' φ with hU_def
  set V := generalizedWronskian (fun ν _ => (ν : ℕ)) ψ' with hV_def
  set hU' := Finsupp.logHeight (AddMonoidAlgebra.coeff U) / Module.finrank ℚ K with hU'_def
  set hV' := Finsupp.logHeight (AddMonoidAlgebra.coeff V) / Module.finrank ℚ K with hV'_def
  have hU0 : 0 ≤ hU' := div_nonneg (zero_le_finsuppLogHeight _) hd.le
  have hV0 : 0 ≤ hV' := div_nonneg (zero_le_finsuppLogHeight _) hd.le
  have hW : rothWronskian I' P =
      rename Fin.castSucc U * rename (fun _ => Fin.last (n + 1)) V := by
    have hPeq' : P = ∑ j, rename Fin.castSucc (φ j) *
        rename (fun _ => Fin.last (n + 1)) (ψ' j) := by
      rw [hPeq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hψ'_def, ← Polynomial.aeval_algHom_apply, rename_X]
    rw [hPeq']
    exact rothWronskian_sum_mul_eq I' φ ψ'
  set r0 : ℝ := ((r 0 : ℕ) : ℝ) with hr0_def
  set rl : ℝ := ((r (Fin.last (n + 1)) : ℕ) : ℝ) with hrl_def
  set rn : ℝ := ((r (Fin.last n).castSucc : ℕ) : ℝ) with hrn_def
  have hr0pos : 0 < r0 := hrpos 0
  have hrlpos : 0 < rl := hrpos _
  have hrnpos : 0 < rn := hrpos _
  have hrl_le : rl ≤ r0 := by
    rw [hrl_def, hr0_def]; exact_mod_cast hanti (Fin.zero_le _)
  have hratioU : ∀ (μ : Fin (n + 1)) (hμ : μ.val + 1 < n + 1),
      (((fun μ : Fin (n + 1) => (s + 1) * r μ.castSucc) ⟨μ.val + 1, hμ⟩ : ℕ) : ℝ) /
        (((fun μ : Fin (n + 1) => (s + 1) * r μ.castSucc) μ : ℕ) : ℝ) ≤
        (ε ^ 2) ^ (2 ^ (n + 1 - 1)) := by
    intro μ hμ
    have h1 := hratio μ.castSucc (by simp; omega)
    rw [Nat.add_sub_cancel, ← pow_mul, show 2 * 2 ^ n = 2 ^ (n + 1) by ring]
    push_cast
    rw [mul_div_mul_left _ _ (by positivity)]
    exact h1
  have hZU : ∀ μ : Fin (n + 1), ((ε ^ 2) ^ (2 ^ (n + 1 - 1)))⁻¹ *
      (Finsupp.logHeight (AddMonoidAlgebra.coeff U) / Module.finrank ℚ K +
        2 * ((n + 1 : ℕ) : ℝ) *
          (((fun μ : Fin (n + 1) => (s + 1) * r μ.castSucc) 0 : ℕ) : ℝ)) ≤
      (((fun μ : Fin (n + 1) => (s + 1) * r μ.castSucc) μ : ℕ) : ℝ) *
        (Height.logHeight₁ ((ς₀ ∘ Fin.castSucc) μ) / Module.finrank ℚ K) := by
    intro μ
    have h1 := hZ μ.castSucc
    rw [Nat.add_sub_cancel, ← pow_mul, show 2 * 2 ^ n = 2 ^ (n + 1) by ring]
    simp only [Fin.castSucc_zero, Function.comp_apply]
    push_cast
    push_cast at h1
    have hUle : hU' ≤ (s + 1) * (hPh + 2 * r0) := by linarith
    have hεinv : 0 ≤ (ε ^ N)⁻¹ := by positivity
    calc (ε ^ N)⁻¹ * (hU' + 2 * (n + 1) * ((s + 1) * r0))
        ≤ (ε ^ N)⁻¹ * ((s + 1) * (hPh + 2 * (n + 1 + 1) * r0)) := by
          gcongr
          nlinarith
      _ = (s + 1) * ((ε ^ N)⁻¹ * (hPh + 2 * (n + 1 + 1) * r0)) := by ring
      _ ≤ (s + 1) * (r μ.castSucc * (Height.logHeight₁ (ς₀ μ.castSucc) /
            Module.finrank ℚ K)) := by gcongr
      _ = _ := by ring
  obtain ⟨IU, hIU, hIUw⟩ := ih U hU (fun μ => (s + 1) * r μ.castSucc)
    (fun μ => Nat.mul_pos (Nat.succ_pos s) (hr _))
    (fun μ => degreeOf_generalizedWronskian_le I' φ μ (fun j => hφdeg j μ))
    (ς₀ ∘ Fin.castSucc) (ε := ε ^ 2) (by positivity) hratioU hZU
  have hVdeg : V.degreeOf 0 ≤ (s + 1) * r (Fin.last (n + 1)) :=
    degreeOf_generalizedWronskian_le _ ψ' 0
      (fun j => (degreeOf_aeval_X_le (ψ j)).trans (hψdeg j))
  have hZV : (ε ^ N)⁻¹ * (Finsupp.logHeight (AddMonoidAlgebra.coeff V) / Module.finrank ℚ K +
      (((s + 1) * r (Fin.last (n + 1)) : ℕ) : ℝ)) ≤
      (((s + 1) * r (Fin.last (n + 1)) : ℕ) : ℝ) *
        (Height.logHeight₁ (ς₀ (Fin.last (n + 1))) / Module.finrank ℚ K) := by
    have h1 := hZ (Fin.last (n + 1))
    push_cast
    push_cast at h1
    have hVle : hV' ≤ (s + 1) * (hPh + 2 * r0) := by linarith
    have hεinv : 0 ≤ (ε ^ N)⁻¹ := by positivity
    calc (ε ^ N)⁻¹ * (hV' + (s + 1) * rl)
        ≤ (ε ^ N)⁻¹ * ((s + 1) * (hPh + 2 * (n + 1 + 1) * r0)) := by
          gcongr
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [mul_le_mul_of_nonneg_left hrl_le (by positivity : (0 : ℝ) ≤ s + 1),
            mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ s + 1) this) hr0pos.le]
      _ = (s + 1) * ((ε ^ N)⁻¹ * (hPh + 2 * (n + 1 + 1) * r0)) := by ring
      _ ≤ (s + 1) * (rl * (Height.logHeight₁ (ς₀ (Fin.last (n + 1))) /
            Module.finrank ℚ K)) := by gcongr
      _ = _ := by ring
  obtain ⟨iV, hiV, hiVε⟩ := exists_dividedDeriv_ne_zero_one_var hV hVdeg
    (ς₀ (Fin.last (n + 1))) hεN0 hZV
  have hupper : MvPolynomial.index r' ς₀ (rothWronskian I' P) ≤
      ENNReal.ofReal (∑ μ : Fin (n + 1), (IU μ : ℝ) / r μ.castSucc + iV / rl) := by
    rw [hW, MvPolynomial.index_mul]
    have h1 := index_le_of_eval_ne_zero r' ς₀ (Q := rename Fin.castSucc U)
      (Fin.snoc (α := fun _ => ℕ) IU 0) (by
        rw [dividedDeriv_snoc_zero_rename_castSucc, eval_rename]
        exact hIU)
    have h2 := index_le_of_eval_ne_zero r' ς₀ (Q := rename (fun _ => Fin.last (n + 1)) V)
      (Fin.snoc (α := fun _ => ℕ) (0 : Fin (n + 1) → ℕ) iV) (by
        rw [dividedDeriv_snoc_rename_last, eval_rename]
        exact hiV)
    rw [sum_div_eq_ofReal] at h1 h2
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (add_le_add h1 h2).trans_eq ?_
    congr 2
    · rw [Fin.sum_univ_castSucc]
      simp [r']
    · rw [Fin.sum_univ_castSucc]
      simp [r', rl]
  set δ := rl / rn with hδ_def
  have hδ0 : 0 ≤ δ := by positivity
  have hentry : ∀ μ ν : Fin (s + 1), ENNReal.ofReal (t - (ν : ℕ) / rl - δ) ≤
      MvPolynomial.index r' ς₀
        ((∏ k, (((Fin.snoc (α := fun _ => ℕ) (I' μ) (ν : ℕ)) k).factorial : K))⁻¹ •
          (List.ofFn fun k => (pderiv k).toLinearMap ^
            (Fin.snoc (α := fun _ => ℕ) (I' μ) (ν : ℕ)) k :
            List (Module.End K (MvPolynomial (Fin (n + 1 + 1)) K))).prod P) := by
    intro μ ν
    have h := index_le_index_dividedDeriv_add r' ς₀ P (Fin.snoc (α := fun _ => ℕ) (I' μ) (ν : ℕ))
    rw [htE, sum_div_eq_ofReal] at h
    have hw : ∑ k, ((Fin.snoc (α := fun _ => ℕ) (I' μ) (ν : ℕ) k : ℕ) : ℝ) /
        ((r' k : ℕ) : ℝ) ≤ δ + (ν : ℕ) / rl := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      refine add_le_add ?_ le_rfl
      have hrn_le : ∀ k : Fin (n + 1), rn ≤ r k.castSucc := fun k => by
        rw [hrn_def]
        exact_mod_cast hanti (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last k))
      calc ∑ k : Fin (n + 1), (I' μ k : ℝ) / ((r' k.castSucc : ℕ) : ℝ)
          ≤ ∑ k : Fin (n + 1), (I' μ k : ℝ) / rn :=
            Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_left (by positivity) hrnpos
              (hrn_le k)
        _ = ((∑ k, I' μ k : ℕ) : ℝ) / rn := by rw [← Finset.sum_div]; push_cast; rfl
        _ ≤ δ := by
          rw [hδ_def]
          gcongr
          rw [hrl_def]
          exact_mod_cast (hI μ).trans hs
    calc ENNReal.ofReal (t - (ν : ℕ) / rl - δ) = ENNReal.ofReal (t - (δ + (ν : ℕ) / rl)) := by
          ring_nf
      _ = ENNReal.ofReal t - ENNReal.ofReal (δ + (ν : ℕ) / rl) :=
          ENNReal.ofReal_sub _ (by positivity)
      _ ≤ _ := by
        rw [tsub_le_iff_right]
        exact h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hw))
  have hlower : ENNReal.ofReal ((s + 1) * (min (t / 2) (t ^ 2 / 2) - δ)) ≤
      MvPolynomial.index r' ς₀ (rothWronskian I' P) := by
    have hsum : ((s : ℝ) + 1) * (min (t / 2) (t ^ 2 / 2) - δ) ≤
        ∑ ν : Fin (s + 1), max (t - (ν : ℕ) / rl - δ) 0 := by
      have h0 := mul_min_le_sum_range_max_sub_div (r := r (Fin.last (n + 1)))
        (hr _) hs ht0
      rw [← Fin.sum_univ_eq_sum_range] at h0
      exact mul_sub_le_sum_max_sub hδ0 h0
    refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
    refine MvPolynomial.le_index_det r' ς₀ _ _ fun μ ν => ?_
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
    exact max_le (hentry μ ν) zero_le
  have hA : ∑ μ : Fin (n + 1), (IU μ : ℝ) / r μ.castSucc + iV / rl ≤
      (s + 1) * (2 * (n + 1) * ε ^ 2 + ε ^ N) := by
    have e1 : ∑ μ : Fin (n + 1), (IU μ : ℝ) / r μ.castSucc =
        (s + 1) * ∑ μ, (IU μ : ℝ) / (((s + 1) * r μ.castSucc : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have := hrpos μ.castSucc
      push_cast
      field_simp
    have e2 : (iV : ℝ) / rl ≤ (s + 1) * ε ^ N := by
      rw [div_le_iff₀ hrlpos]
      push_cast at hiVε
      linarith
    have h3 := mul_le_mul_of_nonneg_left hIUw (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1)
    rw [e1]
    push_cast at h3 ⊢
    linarith
  have hfinal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    (hlower.trans (hupper.trans (ENNReal.ofReal_le_ofReal hA)))
  have hδ : δ ≤ ε ^ N := hratio (Fin.last n).castSucc (by simp)
  have hmin : min (t / 2) (t ^ 2 / 2) ≤ 2 * (n + 1 + 1) * ε ^ 2 := by
    have := le_of_mul_le_mul_left hfinal (by positivity)
    linarith
  exact le_two_mul_of_min_le ht0 (by linarith) (by linarith) hε.le hmin
end Main
theorem exists_eval_dividedDeriv_ne_zero_of_roth {K : Type*} [Field K] [NumberField K]
    {m : ℕ} [NeZero m] (P : MvPolynomial (Fin m) K) (hP : P ≠ 0) (r : Fin m → ℕ)
    (hr : ∀ μ, 0 < r μ) (hdeg : ∀ μ, P.degreeOf μ ≤ r μ) (ς₀ : Fin m → K) {ε : ℝ}
    (hε : 0 < ε)
    (hratio : ∀ (μ : Fin m) (hμ : μ.val + 1 < m),
      (r ⟨μ.val + 1, hμ⟩ : ℝ) / r μ ≤ ε ^ (2 ^ (m - 1)))
    (hZ : ∀ μ, (ε ^ (2 ^ (m - 1)))⁻¹ *
        (Finsupp.logHeight (AddMonoidAlgebra.coeff P) / Module.finrank ℚ K + 2 * m * r 0) ≤
      r μ * (Height.logHeight₁ (ς₀ μ) / Module.finrank ℚ K)) :
    ∃ I : Fin m → ℕ,
      eval ς₀ ((∏ μ, ((I μ).factorial : K))⁻¹ •
          (List.ofFn fun μ => (pderiv μ).toLinearMap ^ I μ : List (Module.End K _)).prod P) ≠ 0 ∧
        ∑ μ, (I μ : ℝ) / r μ ≤ 2 * m * ε := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne m)).symm⟩
  have key : ∀ n, RothStatement K n := fun n => by
    induction n with
    | zero => exact roth_base
    | succ n ih => exact roth_step n ih
  exact key n P hP r hr hdeg ς₀ hε hratio hZ
end Faltings
end

-- FaltActualReducedRoth
section
namespace DotFaltActualReducedRoth
open MvPolynomial DotFaltNormDegree DotFaltReducedNorm DotFaltRothOrientation
private theorem taylor_index_of_roth
    (P : MvPolynomial (Fin 2) ℚ) (hP : P ≠ 0)
    (a : Fin 2 → ℚ) (r : Fin 2 → ℕ) (hr : ∀ i, 0 < r i)
    (hdeg : ∀ i, P.degreeOf i ≤ r i)
    (ε : ℝ) (hε : 0 < ε) (hratio : (r 1 : ℝ) / r 0 ≤ ε^2)
    (hZ : ∀ i, (ε^2)⁻¹ *
      (Finsupp.logHeight (AddMonoidAlgebra.coeff P) + 4 * r 0) ≤
      r i * Height.logHeight₁ (a i)) :
    ∃ I : Fin 2 →₀ ℕ, (translate a P).coeff I ≠ 0 ∧
      (I 0 : ℝ)/(r 0 : ℝ) + (I 1 : ℝ)/(r 1 : ℝ) ≤ 4*ε := by
  obtain ⟨I,hI,hb⟩ := Faltings.exists_eval_dividedDeriv_ne_zero_of_roth P hP r hr hdeg a hε
    (by
      intro i hi
      fin_cases i
      · exact hratio
      · change (1 : ℕ) + 1 < 2 at hi
        omega)
    (by
      intro i
      have H := hZ i
      norm_num at H ⊢
      exact H)
  let J : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm I
  have hJ (i : Fin 2) : J i = I i := by simp [J]
  refine ⟨J,?_,?_⟩
  · change (aeval (fun i : Fin 2 => C (a i) + X i) P).coeff J ≠ 0
    rw [DotFaltRothTaylorBridge.taylor_coeff]
    rw [Algebra.smul_def, map_mul] at hI
    simpa only [DotFaltRothTaylorBridge.iterated,hJ,MvPolynomial.algebraMap_eq,eval_C] using hI
  · rw [Fin.sum_univ_two] at hb
    norm_num at hb
    simpa only [hJ] using hb
theorem reduced_norm_matrix_branch
    (a : Fin 2 → ℚ) (hsep : a 0 ≠ a 1)
    (A B C E f h T : MvPolynomial (Fin 2) ℚ)
    (b₁ b₂ : ℚ) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hf : eval a f = b₁^2) (hh : eval a h = b₂^2)
    (m : ℕ) (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i)
    (hp : quartic f h A B C E ≠ 0)
    (hfactor : quartic f h A B C E = diag^(2*m)*T)
    (hdeg : ∀ i, (quartic f h A B C E).degreeOf i ≤ 2*(d i + m))
    (ε : ℝ) (hε : 0 < ε)
    (hratio : ((2*d 0 : ℕ) : ℝ) / (2*d 1 : ℕ) ≤ ε^2)
    (hZ : ∀ i, (ε^2)⁻¹ *
      (Finsupp.logHeight (AddMonoidAlgebra.coeff (swapPoly T)) + 4 * ((2*d 1 : ℕ) : ℝ)) ≤
      ((2*d i : ℕ) : ℝ) * Height.logHeight₁ (a i)) :
    let φ := MvPolynomial.coeToMvPowerSeries.ringHom.comp (translate a).toRingHom
    ∃ u v : MvPowerSeries (Fin 2) ℚ,
      u^2 = φ f ∧ v^2 = φ h ∧
      MvPowerSeries.constantCoeff u = b₁ ∧ MvPowerSeries.constantCoeff v = b₂ ∧
      ∃ J : Fin 2 →₀ ℕ,
        MvPowerSeries.coeff J (φ A+φ B*u+φ C*v+φ E*u*v) ≠ 0 ∧
        (J 0 : ℝ)/((2*d 0 : ℕ) : ℝ)+(J 1 : ℝ)/((2*d 1 : ℕ) : ℝ) ≤ 4*ε := by
  intro φ
  obtain ⟨hT,hTd⟩ := degree_budget _ T m d hp hfactor hdeg
  let r : Fin 2 → ℕ := fun i => 2*d (swapVar i)
  have hr (i : Fin 2) : 0 < r i := Nat.mul_pos (by decide) (hd (swapVar i))
  have hs : Function.Injective (swapPoly (K := ℚ)) :=
    MvPolynomial.rename_injective swapVar swapVar.injective
  have hTs : swapPoly T ≠ 0 := by
    intro H
    apply hT
    apply hs
    simpa only [map_zero] using H
  have hTds (i : Fin 2) : (swapPoly T).degreeOf i ≤ r i := by
    have H := degree_swap T (swapVar i)
    rw [swapVar_twice] at H
    rw [H]
    exact hTd (swapVar i)
  obtain ⟨I,hI,hIb⟩ := taylor_index_of_roth (swapPoly T) hTs
    (a ∘ swapVar) r hr hTds ε hε
    (by simpa only [r,swapVar_zero,swapVar_one] using hratio)
    (by
      intro i
      simpa only [r,Function.comp_apply,swapVar_zero] using hZ (swapVar i))
  let I' := swapIndex I
  have hI' : MvPowerSeries.coeff I' (φ T) ≠ 0 := by
    change (translate a T).coeff (swapIndex I) ≠ 0
    have H := taylor_coeff_swap a T (swapIndex I)
    rw [swapIndex_twice] at H
    exact H ▸ hI
  have hI'b : (I' 0 : ℝ)/((2*d 0 : ℕ) : ℝ) +
      (I' 1 : ℝ)/((2*d 1 : ℕ) : ℝ) ≤ 4*ε := by
    change (swapIndex I 0 : ℝ)/((2*d 0 : ℕ) : ℝ) +
      (swapIndex I 1 : ℝ)/((2*d 1 : ℕ) : ℝ) ≤ 4*ε
    rw [budget_swap]
    simpa only [r,swapVar_zero,swapVar_one] using hIb
  have hpoint (D : MvPolynomial (Fin 2) ℚ) : MvPowerSeries.constantCoeff (φ D) = eval a D :=
    DotFaltRothActualRoot.constantCoeff_translate a D
  obtain ⟨u,hu,huc⟩ := DotFaltRothActualRoot.exists_local_sqrt (φ f) b₁ hb₁ ((hpoint f).trans hf)
  obtain ⟨v,hv,hvc⟩ := DotFaltRothActualRoot.exists_local_sqrt (φ h) b₂ hb₂ ((hpoint h).trans hh)
  obtain ⟨J,hJI,hJ⟩ := branch_of_reduced_norm a hsep m A B C E f h T hfactor
    φ (hpoint diag) u v hu hv I' hI'
  have hD (i : Fin 2) : (0 : ℝ) < ((2*d i : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) (hd i))
  exact ⟨u,v,hu,hv,huc,hvc,J,hJ,
    DotFaltRothBranchTransfer.normalized_index hJI (hD 0) (hD 1) hI'b⟩
end DotFaltActualReducedRoth
end

-- FaltChosenRothBranch
section
namespace DotFaltChosenRoth
open Matrix MvPolynomial DotFaltAuxiliarySection DotFaltNormDegree DotFaltReducedNormScalar
  DotFaltRothOrientation DotFaltRothNormInputs
open scoped BigOperators
open scoped Matrix.Norms.Elementwise
theorem chosen_weighted_vector_has_roth_branch
    (g u v q t n : ℕ) (c : ℤ) (hc : c ≠ 0)
    (hg : 1 ≤ g) (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : 1 ≤ t) (htq : t < q)
    (hn : g ≤ n) (hsmall : v*q ≤ t*u) (hlarge : t*v ≤ g*u*q)
    (x : Fin 2 → ℚ) (hx : x 0 ≠ x 1)
    (bL bS : ℚ) (hbL : bL ≠ 0) (hbS : bS ≠ 0)
    (hf : x 1 ^ (2*g+1) + (c:ℚ) = bL^2)
    (hh : x 0 ^ (2*g+1) + (c:ℚ) = bS^2)
    (a b ε : ℝ) (ha : 0 < a) (hb : 0 < b) (he : 0 < ε)
    (hxL : a^2/(2*g) ≤ Height.logHeight₁ (x 1))
    (hxS : b^2/(2*g) ≤ Height.logHeight₁ (x 0))
    (hsep : a^2 ≤ ε^2*b^2) :
    let dL := chosenJetFirst g u q n
    let dS := chosenJetSecond g v q n
    let m := chosenJetMultiplicity u v t n
    let Cv := chosenJetVectorLogConstant g q t c
    let f : MvPolynomial (Fin 2) ℤ := X 1^(2*g+1)+C c
    let h : MvPolynomial (Fin 2) ℤ := X 0^(2*g+1)+C c
    let H := reducedRothHeightConstant f h Cv
    0 < dS → dS ≤ dL → m ≤ dL →
    2*g+1 ≤ dL+m → 2*g+1 ≤ dS+m →
    (dL:ℝ)*a^2 ≤ 3*dS*b^2 → (dS:ℝ)*b^2 ≤ dL*a^2 →
    6*(g:ℝ)*(H+8) ≤ ε^2*2*a^2 →
    ∃ w : NumeratorColumn g (dL+m) (dS+m) → ℤ,
      w ≠ 0 ∧ weightedNumeratorMatrix g (dL+m) (dS+m) m c *ᵥ w = 0 ∧
      Real.log ‖w‖ ≤ Cv*dL ∧
      ∃ Q : MvPolynomial (Fin 2) ℤ,
        MvPolynomial.map (Int.castRingHom ℚ) Q ≠ 0 ∧
        matrixIntegerQuartic c w = (X 0-X 1)^(2*m)*Q ∧
        let φ := MvPolynomial.coeToMvPowerSeries.ringHom.comp (translate x).toRingHom
        let ψ := φ.comp (MvPolynomial.map (Int.castRingHom ℚ))
        ∃ U V : MvPowerSeries (Fin 2) ℚ,
          U^2 = ψ f ∧ V^2 = ψ h ∧
          MvPowerSeries.constantCoeff U = bL ∧ MvPowerSeries.constantCoeff V = bS ∧
          ∃ J : Fin 2 →₀ ℕ,
            MvPowerSeries.coeff J (ψ (intNumeratorComponent w 0 0) +
              ψ (intNumeratorComponent w 1 0)*U + ψ (intNumeratorComponent w 0 1)*V +
              ψ (intNumeratorComponent w 1 1)*U*V) ≠ 0 ∧
            (J 0 : ℝ)/((2*dS : ℕ) : ℝ)+(J 1 : ℝ)/((2*dL : ℕ) : ℝ) ≤ 4*ε := by
  intro dL dS m Cv f h H hdS hSL hm hA hB hbal₁ hbal₂ hthreshold
  obtain ⟨w,hw,hwM,hwlog⟩ := chosenJet_small_weighted_vector_log
    g u v q t n c hc hg hu hv ht htq hn hsmall hlarge
  obtain ⟨Q,hQ,hF⟩ := weighted_solution_reduced_quartic g (dL+m) (dS+m) m c w hw hwM
  refine ⟨w,hw,hwM,hwlog,Q,hQ,hF,?_⟩
  let ψ0 : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  let T := ψ0 Q
  let P := quartic f h (intNumeratorComponent w 0 0) (intNumeratorComponent w 1 0)
    (intNumeratorComponent w 0 1) (intNumeratorComponent w 1 1)
  have hPF : P = (X 0-X 1)^(2*m)*Q := hF
  have hp' : quartic (ψ0 f) (ψ0 h) (ψ0 (intNumeratorComponent w 0 0))
     (ψ0 (intNumeratorComponent w 1 0)) (ψ0 (intNumeratorComponent w 0 1))
     (ψ0 (intNumeratorComponent w 1 1)) = DotFaltReducedNorm.diag^(2*m)*T := by
    rw [← map_quartic ψ0]
    change ψ0 P = _
    rw [hPF]
    simp only [ψ0, map_mul, map_pow, map_sub, MvPolynomial.map_X, DotFaltReducedNorm.diag, T]
  have hdn : DotFaltReducedNorm.diag ≠ 0 := by
    intro hd
    have H0 := DotFaltReducedNorm.degree_diag 0
    simp [hd] at H0
  have hp := fun hz => (mul_ne_zero (pow_ne_zero _ hdn) hQ) (hp'.symm.trans hz)
  let d : Fin 2 → ℕ := ![dS,dL]
  have hdL : 0 < dL := hdS.trans_le hSL
  have hd (i : Fin 2) : 0 < d i := by
    fin_cases i
    · exact hdS
    · exact hdL
  have hbox := intNumeratorComponent_rothBox c w hA hB
  have hweights := rationalNorm_degree hbox
  have hdeg (i : Fin 2) :
      (quartic (ψ0 f) (ψ0 h) (ψ0 (intNumeratorComponent w 0 0))
        (ψ0 (intNumeratorComponent w 1 0)) (ψ0 (intNumeratorComponent w 0 1))
        (ψ0 (intNumeratorComponent w 1 1))).degreeOf i ≤ 2*(d i+m) := by
    rw [← map_quartic ψ0]
    fin_cases i
    · exact hweights 0
    · exact hweights 1
  have hTH := int_numerator_reduced_roth_height g dL dS m c Cv hdL hSL hm hA hB
    w hw hwlog Q hQ hPF
  have ⟨hR,hR0,hR1⟩ := reduced_roth_scalar_preconditions
    a b g (Height.logHeight₁ (x 1)) (Height.logHeight₁ (x 0)) dL dS H
    (Finsupp.logHeight (AddMonoidAlgebra.coeff (swapPoly T))) ε
    ha hb (by have hg0 : 0 < g := hg; exact_mod_cast hg0) (by exact_mod_cast hdL) (by exact_mod_cast hdS) he
    hxL hxS hbal₁ hbal₂ hTH hsep hthreshold
  have hevalF : eval x (ψ0 f) = bL^2 := by
    simpa [ψ0,f,map_add,map_pow] using hf
  have hevalH : eval x (ψ0 h) = bS^2 := by
    simpa [ψ0,h,map_add,map_pow] using hh
  exact DotFaltActualReducedRoth.reduced_norm_matrix_branch x hx
    (ψ0 (intNumeratorComponent w 0 0)) (ψ0 (intNumeratorComponent w 1 0))
    (ψ0 (intNumeratorComponent w 0 1)) (ψ0 (intNumeratorComponent w 1 1))
    (ψ0 f) (ψ0 h) T bL bS hbL hbS hevalF hevalH m d hd hp hp' hdeg ε he
    (by simpa [d, Nat.cast_mul, Matrix.cons_val_zero, Matrix.cons_val_one] using hR)
    (by
      intro i
      fin_cases i
      · simpa [d, Nat.cast_mul, Matrix.cons_val_zero, Matrix.cons_val_one] using hR0
      · simpa [d, Nat.cast_mul, Matrix.cons_val_zero, Matrix.cons_val_one] using hR1)
end DotFaltChosenRoth
end

-- FaltRothNormalizedActualRoot
section
namespace DotFaltRothNormalizedActualRoot
open MvPowerSeries DotFaltRothOrientation DotFaltRothActualChart
theorem rescale_C (r : Fin 2 → ℚ) (a : ℚ) :
    rescale r (C a) = C a := by
  ext I
  by_cases h : I = 0
  · subst I
    simp [coeff_rescale]
  · rw [coeff_rescale,coeff_C_of_ne_zero h,mul_zero]
theorem rescale_X (r : Fin 2 → ℚ) (k : Fin 2) :
    rescale r (X k) = C (r k) * X k := by
  ext I
  rw [coeff_rescale,coeff_C_mul,coeff_X]
  by_cases h : I = Finsupp.single k 1
  · subst I
    simp [Finsupp.prod_single_index]
  · simp [h]
noncomputable def translated (a : Fin 2 → ℚ) :
    MvPolynomial (Fin 2) ℚ →+* MvPowerSeries (Fin 2) ℚ :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp (translate a).toRingHom
theorem translated_X (a : Fin 2 → ℚ) (i : Fin 2) :
    translated a (MvPolynomial.X i) = C (a i)+X i := by
  change ((translate a (MvPolynomial.X i) : MvPolynomial (Fin 2) ℚ) :
    MvPowerSeries (Fin 2) ℚ) = _
  simp [translate]
theorem translated_C (a : Fin 2 → ℚ) (c : ℚ) :
    translated a (MvPolynomial.C c) = C c := by
  change ((translate a (MvPolynomial.C c) : MvPolynomial (Fin 2) ℚ) :
    MvPowerSeries (Fin 2) ℚ) = _
  simp [translate]
theorem rescale_root_eq_point_chart (d : ℕ) (c : ℚ) (a : Fin 2 → ℚ)
    (i : Fin 2) (b : ℚ) (hb : b ≠ 0) (hab : b^2 = a i ^ d + c)
    (r : Fin 2 → ℚ) (hr : r i = 4*b^2) (U : MvPowerSeries (Fin 2) ℚ)
    (hU : U^2 = translated a (MvPolynomial.X i^d+MvPolynomial.C c))
    (hUb : constantCoeff U = b) :
    rescale r U = pointJetMap hab i (DotFaltAffineCatalan.yJet d c) := by
  apply normalized_root_eq_point_chart hab hb i
  · rw [← map_pow,hU]
    simp only [map_add,map_pow,translated_X,translated_C,rescale_C,rescale_X,hr]
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale]
    simpa only [Finsupp.prod_zero_index,one_mul,coeff_zero_eq_constantCoeff_apply] using hUb
end DotFaltRothNormalizedActualRoot
end

-- FaltActualTensorNumeratorMap
section
namespace DotFaltActualTensorJet
open MvPolynomial DotFaltAuxiliarySection DotFaltAffineCatalan DotFaltOverlap
  DotFaltActualAntidiagonal
open scoped TensorProduct
noncomputable def affineColumnNumerator {g A B : ℕ} (c : ℚ)
    (w : NumeratorColumn g A B → ℤ) : AffineProduct g c :=
  let P := equation (2*g+1) c
  let l := affinePairLeft g c
  let r := affinePairRight g c
  ∑ j : NumeratorColumn g A B, l (k P (w j : ℚ)) *
    (l (x P))^(monoXPow j.1) * (l (y P))^(monoYPow j.1) *
    (r (x P))^(monoXPow j.2) * (r (y P))^(monoYPow j.2)
private theorem four_components_eq_sum {K : Type*} [CommRing K] {g A B : ℕ}
    (w : NumeratorColumn g A B → ℤ) (v : Fin 2 → K) (uL uS : K) :
    let E := eval₂Hom (Int.castRingHom K) v
    E (intNumeratorComponent w 0 0) + E (intNumeratorComponent w 1 0)*uL +
      E (intNumeratorComponent w 0 1)*uS + E (intNumeratorComponent w 1 1)*uL*uS =
    ∑ j : NumeratorColumn g A B,
      (w j : K) * v 1^(monoXPow j.1) * uL^(monoYPow j.1) *
        v 0^(monoXPow j.2) * uS^(monoYPow j.2) := by
  classical
  intro E
  simp only [intNumeratorComponent, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he : monoYPow j.1 = 0 ∨ monoYPow j.1 = 1 := by
    have := monoYPow_le_one j.1
    omega
  have hf : monoYPow j.2 = 0 ∨ monoYPow j.2 = 1 := by
    have := monoYPow_le_one j.2
    omega
  rcases he with h₀|h₁ <;> rcases hf with h₂|h₃ <;>
    simp [*, E, columnXPowers, MvPolynomial.monomial_single_add, eval₂Hom_monomial] <;> ring <;> simp
theorem affineColumnNumerator_map {K : Type*} [CommRing K]
    {g A B : ℕ} (c : ℚ) (w : NumeratorColumn g A B → ℤ)
    (E : AffineProduct g c →+* K) :
    let P := equation (2*g+1) c
    let l := affinePairLeft g c
    let r := affinePairRight g c
    let v : Fin 2 → K := ![E (r (x P)), E (l (x P))]
    let uL := E (l (y P))
    let uS := E (r (y P))
    let F := eval₂Hom (Int.castRingHom K) v
    E (affineColumnNumerator c w) =
      F (intNumeratorComponent w 0 0) + F (intNumeratorComponent w 1 0)*uL +
      F (intNumeratorComponent w 0 1)*uS + F (intNumeratorComponent w 1 1)*uL*uS := by
  intro P l r v uL uS F
  have hsum := four_components_eq_sum w v uL uS
  change F (intNumeratorComponent w 0 0) + F (intNumeratorComponent w 1 0)*uL +
      F (intNumeratorComponent w 0 1)*uS + F (intNumeratorComponent w 1 1)*uL*uS = _ at hsum
  rw [hsum]
  simp only [affineColumnNumerator,map_sum,map_mul,map_pow]
  apply Finset.sum_congr rfl
  intro j _
  have hc : E (l (k P (w j : ℚ))) = (w j : K) := by
    change (E.comp (l.comp (k P))) (w j : ℚ) = _
    rw [map_intCast]
  simp only [v,uL,uS,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrArg (fun z : K => z * (E (l (x P)))^(monoXPow j.1) *
    (E (l (y P)))^(monoYPow j.1) * (E (r (x P)))^(monoXPow j.2) *
    (E (r (y P)))^(monoYPow j.2)) hc
end DotFaltActualTensorJet
end

-- FaltIntegralActualRothJet
section
namespace DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAffineCatalan DotFaltOverlap
open DotFaltAuxiliarySection
open scoped TensorProduct
noncomputable def actualVariables (g : ℕ) (c : ℚ) : Fin 4 → AffineProduct g c :=
  let P := equation (2*g+1) c
  ![affinePairLeft g c (x P), affinePairLeft g c (y P),
    affinePairRight g c (x P), affinePairRight g c (y P)]
private noncomputable def leftIncl (g : ℕ) (c : ℚ) : Chart g c →ₐ[ℚ] AffineProduct g c where
  toRingHom := Algebra.TensorProduct.includeLeftRingHom
  commutes' r := rfl
private theorem leftJet_left (g : ℕ) (c : ℚ) (z : Chart g c) :
    leftJet g c (affinePairLeft g c z) =
      PowerSeries.map (affinePairLeft g c) (chartHom (2*g+1) c z) := by
  change leftJet g c (z ⊗ₜ[ℚ] (1 : Chart g c)) = _
  have H := liftQ_tmul (A := Chart g c) (B := Chart g c)
    (S := PowerSeries (AffineProduct g c))
    (jetFactor g c (leftIncl g c))
    (constantFactor g c (Algebra.TensorProduct.includeRight (R := ℚ))) z 1
  exact H.trans (by rw [map_one,mul_one]; rfl)
private theorem leftJet_right (g : ℕ) (c : ℚ) (z : Chart g c) :
    leftJet g c (affinePairRight g c z) = PowerSeries.C (affinePairRight g c z) := by
  change leftJet g c ((1 : Chart g c) ⊗ₜ[ℚ] z) = _
  have H := liftQ_tmul (A := Chart g c) (B := Chart g c)
    (S := PowerSeries (AffineProduct g c))
    (jetFactor g c (leftIncl g c))
    (constantFactor g c (Algebra.TensorProduct.includeRight (R := ℚ))) 1 z
  exact H.trans (by rw [map_one,one_mul]; rfl)
private theorem rightJet_left (g : ℕ) (c : ℚ) (z : Chart g c) :
    rightJet g c (affinePairLeft g c z) = PowerSeries.C (affinePairLeft g c z) := by
  change rightJet g c (z ⊗ₜ[ℚ] (1 : Chart g c)) = _
  have H := liftQ_tmul (A := Chart g c) (B := Chart g c)
    (S := PowerSeries (AffineProduct g c))
    (constantFactor g c (leftIncl g c))
    (jetFactor g c (Algebra.TensorProduct.includeRight (R := ℚ))) z 1
  exact H.trans (by rw [map_one,mul_one]; rfl)
private theorem rightJet_right (g : ℕ) (c : ℚ) (z : Chart g c) :
    rightJet g c (affinePairRight g c z) =
      PowerSeries.map (affinePairRight g c) (chartHom (2*g+1) c z) := by
  change rightJet g c ((1 : Chart g c) ⊗ₜ[ℚ] z) = _
  have H := liftQ_tmul (A := Chart g c) (B := Chart g c)
    (S := PowerSeries (AffineProduct g c))
    (constantFactor g c (leftIncl g c))
    (jetFactor g c (Algebra.TensorProduct.includeRight (R := ℚ))) 1 z
  exact H.trans (by rw [map_one,one_mul]; rfl)
theorem leftJet_actualVariables (g : ℕ) (c : ℚ) (i : Fin 4) :
    leftJet g c (actualVariables g c i) = leftVariables (2*g+1) (actualVariables g c) i := by
  fin_cases i <;>
    simp [actualVariables,leftVariables,leftJet_left,leftJet_right,chartHom_x_uniform,
      chartHom_y_uniform] <;> first | apply map_jetX | apply map_jetY
theorem rightJet_actualVariables (g : ℕ) (c : ℚ) (i : Fin 4) :
    rightJet g c (actualVariables g c i) = rightVariables (2*g+1) (actualVariables g c) i := by
  fin_cases i <;>
    simp [actualVariables,rightVariables,rightJet_left,rightJet_right,chartHom_x_uniform,
      chartHom_y_uniform] <;> first | apply map_jetX | apply map_jetY
noncomputable def freeColumnNumerator {g A B : ℕ}
    (w : NumeratorColumn g A B → ℤ) : FourPoly :=
  ∑ j : NumeratorColumn g A B, MvPolynomial.C (w j) *
    MvPolynomial.X 0^(monoXPow j.1) * MvPolynomial.X 1^(monoYPow j.1) *
    MvPolynomial.X 2^(monoXPow j.2) * MvPolynomial.X 3^(monoYPow j.2)
theorem eval_freeColumnNumerator {g A B : ℕ} (c : ℚ)
    (w : NumeratorColumn g A B → ℤ) :
    evalFour (actualVariables g c) (freeColumnNumerator w) = affineColumnNumerator c w := by
  simp only [freeColumnNumerator,affineColumnNumerator,evalFour,map_sum,map_pow,map_mul,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
  apply Finset.sum_congr rfl
  intro j _
  let P := equation (2*g+1) c
  let L := affinePairLeft g c
  let R := affinePairRight g c
  have hc : L (k P (w j : ℚ)) = (w j : AffineProduct g c) := by
    change (L.comp (k P)) (w j : ℚ) = _
    rw [map_intCast]
  exact congrArg (fun a : AffineProduct g c => a *
    (L (x P))^(monoXPow j.1) * (L (y P))^(monoYPow j.1) *
    (R (x P))^(monoXPow j.2) * (R (y P))^(monoYPow j.2)) hc.symm
theorem eval_freeColumnMixed {g A B : ℕ} (c : ℚ)
    (w : NumeratorColumn g A B → ℤ) (i j : ℕ) :
    evalFour (actualVariables g c) (freeMixed (2*g+1) i j (freeColumnNumerator w)) =
      PowerSeries.coeff j (rightJet g c
        (PowerSeries.coeff i (leftJet g c (affineColumnNumerator c w)))) := by
  have he := map_freeMixed (2*g+1) i j (freeColumnNumerator w) (actualVariables g c)
    (leftJet g c).toRingHom (rightJet g c).toRingHom
    (leftJet_actualVariables g c) (rightJet_actualVariables g c)
  rw [eval_freeColumnNumerator] at he
  exact he
end DotFaltActualTensorJet
end

-- FaltActualMixedWeights
section
namespace DotFaltIntegralJet
open DotFaltAuxiliarySection DotFaltActualTensorJet
def leftWeight (d : ℕ) : Fin 4 → ℕ := ![2,d,0,0]
def rightWeight (d : ℕ) : Fin 4 → ℕ := ![0,0,2,d]
theorem SupportBound.pow {w : Fin 4 → ℕ} {n : ℕ} {P : FourPoly}
    (h : SupportBound w n P) (k : ℕ) : SupportBound w (n*k) (P^k) := by
  induction k with
  | zero => simpa using supportBound_C w 1
  | succ k ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h
theorem freeColumnNumerator_support {g A B : ℕ}
    (w : NumeratorColumn g A B → ℤ) :
    SupportBound (leftWeight (2*g+1)) A (freeColumnNumerator w) ∧
    SupportBound (rightWeight (2*g+1)) B (freeColumnNumerator w) := by
  constructor <;> unfold freeColumnNumerator <;> apply SupportBound.sum <;> intro j _
  · let v := leftWeight (2*g+1)
    have h := ((((supportBound_C v (w j)).mul ((supportBound_X v 0).pow (monoXPow j.1))).mul
      ((supportBound_X v 1).pow (monoYPow j.1))).mul
      ((supportBound_X v 2).pow (monoXPow j.2))).mul ((supportBound_X v 3).pow (monoYPow j.2))
    refine h.mono ?_
    change 0 + 2*monoXPow j.1 + (2*g+1)*monoYPow j.1 + 0*monoXPow j.2 + 0*monoYPow j.2 ≤ A
    simpa only [zero_add, zero_mul, add_zero] using mono_weight j.1
  · let v := rightWeight (2*g+1)
    have h := ((((supportBound_C v (w j)).mul ((supportBound_X v 0).pow (monoXPow j.1))).mul
      ((supportBound_X v 1).pow (monoYPow j.1))).mul
      ((supportBound_X v 2).pow (monoXPow j.2))).mul ((supportBound_X v 3).pow (monoYPow j.2))
    refine h.mono ?_
    change 0 + 0*monoXPow j.1 + 0*monoYPow j.1 + 2*monoXPow j.2 + (2*g+1)*monoYPow j.2 ≤ B
    simpa only [zero_add, zero_mul] using mono_weight j.2
theorem freeMixed_support {d A B : ℕ} (hd : 1 ≤ d) (i j : ℕ) (P : FourPoly)
    (hA : SupportBound (leftWeight d) A P) (hB : SupportBound (rightWeight d) B P) :
    SupportBound (leftWeight d) (A+2*(d-1)*i) (freeMixed d i j P) ∧
    SupportBound (rightWeight d) (B+2*(d-1)*j) (freeMixed d i j P) := by
  have hL : SeriesSupportBound (leftWeight d) A (2*(d-1)) (freeLeft d P) := by
    apply seriesSupportBound_evalFour (leftWeight d) (leftWeight d)
    · intro k
      fin_cases k
      · exact jetX_supportBound _ d hd _ _ (supportBound_X _ 0) (supportBound_X _ 1)
      · exact jetY_supportBound _ d hd _ _ (supportBound_X _ 0) (supportBound_X _ 1)
      · exact seriesSupportBound_const _ _ _ _ (supportBound_X _ 2)
      · exact seriesSupportBound_const _ _ _ _ (supportBound_X _ 3)
    · exact hA
  have hL' : SeriesSupportBound (rightWeight d) B 0 (freeLeft d P) := by
    apply seriesSupportBound_evalFour (rightWeight d) (rightWeight d)
    · intro k
      fin_cases k
      · exact jetX_inactive _ _ _ (supportBound_X _ 0) (supportBound_X _ 1)
      · exact jetY_inactive _ d _ _ (supportBound_X _ 0) (supportBound_X _ 1)
      · exact seriesSupportBound_const _ _ _ _ (supportBound_X _ 2)
      · exact seriesSupportBound_const _ _ _ _ (supportBound_X _ 3)
    · exact hB
  let Q := (freeLeft d P).coeff i
  have hR : SeriesSupportBound (leftWeight d) (A+2*(d-1)*i) 0 (freeRight d Q) := by
    apply seriesSupportBound_evalFour (leftWeight d) (leftWeight d)
    · intro k
      fin_cases k
      · exact seriesSupportBound_const _ _ _ _ (supportBound_X _ 0)
      · exact seriesSupportBound_const _ _ _ _ (supportBound_X _ 1)
      · exact jetX_inactive _ _ _ (supportBound_X _ 2) (supportBound_X _ 3)
      · exact jetY_inactive _ d _ _ (supportBound_X _ 2) (supportBound_X _ 3)
    · exact hL i
  have hR' : SeriesSupportBound (rightWeight d) B (2*(d-1)) (freeRight d Q) := by
    apply seriesSupportBound_evalFour (rightWeight d) (rightWeight d)
    · intro k
      fin_cases k
      · exact seriesSupportBound_const _ _ _ _ (supportBound_X _ 0)
      · exact seriesSupportBound_const _ _ _ _ (supportBound_X _ 1)
      · exact jetX_supportBound _ d hd _ _ (supportBound_X _ 2) (supportBound_X _ 3)
      · exact jetY_supportBound _ d hd _ _ (supportBound_X _ 2) (supportBound_X _ 3)
    · simpa only [zero_mul,add_zero] using hL' i
  exact ⟨by simpa only [zero_mul,add_zero,Q,freeMixed] using hR j, hR' j⟩
end DotFaltIntegralJet
end

-- FaltIntegralRothJetEvaluation
section
namespace DotFaltIntegralJet
variable {R S : Type*} [CommRing R] [CommRing S]
theorem evalFour_comp (e : R →+* S) (z : Fin 4 → R) :
    e.comp (evalFour z) = evalFour (fun i => e (z i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [evalFour]
  · intro i
    simp only [RingHom.comp_apply,evalFour,MvPolynomial.eval₂Hom_X']
end DotFaltIntegralJet
end

-- FaltPrimitiveGammaSpecializationDraft
section
namespace DotFaltPrimitiveGamma
theorem ideal_power_specialization
    {R S : Type*} [CommRing R] [CommRing S] (ev : R →+* S)
    (x₁ y₁ x₂ y₂ N : R) (t : S) (m : ℕ)
    (hN : N ∈ (Ideal.span ({x₂-x₁,y₂+y₁} : Set R)) ^ m)
    (hx : t ∣ ev x₂ - ev x₁) (hy : t ∣ ev y₂ + ev y₁) :
    t^m ∣ ev N := by
  let J : Ideal S := Ideal.span {t}
  have hmap : Ideal.span ({x₂-x₁,y₂+y₁} : Set R) ≤ J.comap ev := by
    apply Ideal.span_le.mpr
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with h | h
    · subst r
      change ev (x₂-x₁) ∈ Ideal.span {t}
      exact Ideal.mem_span_singleton.mpr (by rwa [map_sub])
    · subst r
      change ev (y₂+y₁) ∈ Ideal.span {t}
      exact Ideal.mem_span_singleton.mpr (by rwa [map_add])
  have hpow : ∀ n : ℕ, (Ideal.span ({x₂-x₁,y₂+y₁} : Set R)) ^ n ≤ J.comap ev ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact Ideal.mul_mono ih hmap
  have ht : ev N ∈ J ^ m := (Ideal.le_comap_pow ev m) (hpow m hN)
  have ht' : ev N ∈ (Ideal.span {t} : Ideal S) ^ m := ht
  simpa only [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using ht'
theorem primitive_numerator_prime_power
    {R : Type*} [CommRing R] (p k m : ℕ)
    (ev : R →+* ZMod ((p^k)^m))
    (x₁ y₁ x₂ y₂ N : R) (H : ℤ) (U : ZMod ((p^k)^m))
    (hN : N ∈ (Ideal.span ({x₂-x₁,y₂+y₁} : Set R)) ^ m)
    (hx : (↑(p^k) : ZMod ((p^k)^m)) ∣ ev x₂ - ev x₁)
    (hy : (↑(p^k) : ZMod ((p^k)^m)) ∣ ev y₂ + ev y₁)
    (hclear : (H : ZMod ((p^k)^m)) = ev N * U) :
    (↑((p^k)^m) : ℤ) ∣ H := by
  obtain ⟨a,ha⟩ := ideal_power_specialization ev x₁ y₁ x₂ y₂ N _ m hN hx hy
  have hc : (↑(p^k) : ZMod ((p^k)^m))^m = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd H _).mp
  rw [hclear, ha, hc, zero_mul, zero_mul]
end DotFaltPrimitiveGamma
end
