import Mathlib
import Conjectures.PlanarJacobian.EscapeToInfinity

namespace AsymCurve

open MvPolynomial Filter Topology

abbrev A := MvPolynomial (Fin 2) ℂ
abbrev Plane := Fin 2 → ℂ

noncomputable def J (P Q : A) : A :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

def Inv (F : Fin 2 → A) : Prop :=
  ∃ G : Fin 2 → A,
    (fun i => bind₁ F (G i)) = X ∧
    (fun i => bind₁ G (F i)) = X

noncomputable def Ev (F : Fin 2 → A) (a : Plane) (i : Fin 2) : ℂ :=
  eval a (F i)

def escapes (F : Fin 2 → A) (w : Plane) : Prop :=
  ∃ z : ℕ → Plane,
    Tendsto (fun i => ‖z i‖) atTop atTop ∧
    Tendsto (fun i => Ev F (z i)) atTop (nhds w)

lemma totalDegree_pos_of_isUnit_J {P Q : A} (hJ : IsUnit (J P Q)) :
    0 < P.totalDegree ∧ 0 < Q.totalDegree := by
  constructor
  · by_contra h
    have h0 : P.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have hJz : J P Q = 0 := by rw [h0]; simp [J]
    rw [hJz] at hJ
    exact not_isUnit_zero hJ
  · by_contra h
    have h0 : Q.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have hJz : J P Q = 0 := by rw [h0]; simp [J]
    rw [hJz] at hJ
    exact not_isUnit_zero hJ

/-! ### Local homeomorphism and covering map for Keller maps -/

private noncomputable def rowDeriv (p : A) (z : Plane) : Plane →L[ℂ] ℂ :=
  eval z (pderiv 0 p) • ContinuousLinearMap.proj (R := ℂ) 0 +
  eval z (pderiv 1 p) • ContinuousLinearMap.proj (R := ℂ) 1

private lemma poly_hasStrictFDerivAt (p : A) (z : Plane) :
    HasStrictFDerivAt (fun t => eval t p) (rowDeriv p z) z := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have dz : rowDeriv (MvPolynomial.C a) z = 0 := by
      ext h; simp [rowDeriv]
    rw [dz]
    simpa only [MvPolynomial.eval_C] using (hasStrictFDerivAt_const (𝕜 := ℂ) a z)
  | add p q hp hq =>
    have hf : (fun t : Plane => eval t (p + q)) = (fun t => eval t p) + (fun t => eval t q) := by
      funext t; simp
    have hd : rowDeriv (p + q) z = rowDeriv p z + rowDeriv q z := by
      ext h; simp [rowDeriv, add_mul]; ring
    rw [hf, hd]
    exact hp.add hq
  | mul_X p j hp =>
    have hf : (fun t : Plane => eval t (p * X j)) = (fun t => eval t p) * (fun t => t j) := by
      funext t; simp
    have hd : rowDeriv (p * X j) z =
        eval z p • ContinuousLinearMap.proj (R := ℂ) j + z j • rowDeriv p z := by
      ext h; fin_cases j <;> simp [rowDeriv, add_mul] <;> ring
    rw [hf, hd]
    exact hp.mul (hasStrictFDerivAt_apply (𝕜 := ℂ) j z)

lemma continuous_eval_poly (p : A) : Continuous (fun z : Plane => eval z p) :=
  continuous_iff_continuousAt.mpr fun z => (poly_hasStrictFDerivAt p z).continuousAt

private noncomputable def jacMat (F : Fin 2 → A) (z : Plane) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => eval z (pderiv j (F i))

lemma isLocalHomeomorph_ev (F : Fin 2 → A) (hJ : IsUnit (J (F 0) (F 1))) :
    IsLocalHomeomorph (Ev F) := by
  apply PlanarEscapeToInfinity.EscapeIFT.local_of_matrix_strict (jacMat F)
  · intro z
    apply hasStrictFDerivAt_pi''
    intro i
    have hrow : (ContinuousLinearMap.proj (R := ℂ) i).comp
        ((Matrix.toLin' (jacMat F z)).toContinuousLinearMap) = rowDeriv (F i) z := by
      ext h
      change ((Matrix.toLin' (jacMat F z)) h) i = _
      rw [Matrix.toLin'_apply]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, jacMat, rowDeriv]
    rw [hrow]
    exact poly_hasStrictFDerivAt (F i) z
  · intro z
    simpa [Matrix.det_fin_two, jacMat, J] using (hJ.map (eval z)).ne_zero

lemma bijective_of_proper_keller (F : Fin 2 → A) (hJ : IsUnit (J (F 0) (F 1)))
    (hprop : IsProperMap (Ev F)) : Function.Bijective (Ev F) := by
  have hloc := isLocalHomeomorph_ev F hJ
  have hcov : IsCoveringMap (Ev F) :=
    PlanarEscapeToInfinity.EscapeCover.covering_of_proper_local hprop hloc
  refine ⟨PlanarEscapeToInfinity.EscapeCover.injective_of_covering hcov, ?_⟩
  have hopen : IsOpen (Set.range (Ev F)) := hloc.isOpenMap.isOpen_range
  have hclosed : IsClosed (Set.range (Ev F)) := hprop.isClosedMap.isClosed_range
  have hne : (Set.range (Ev F)).Nonempty := Set.range_nonempty _
  have huniv : Set.range (Ev F) = Set.univ :=
    (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left hne.ne_empty
  intro w
  have : w ∈ Set.range (Ev F) := by rw [huniv]; trivial
  exact this

/-! ### Helper for Polynomial coefficient of a Finset sum -/

private lemma poly_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  change Polynomial.lcoeff R k (∑ i ∈ s, f i) = _
  exact map_sum (Polynomial.lcoeff R k) f s

private lemma mvpoly_totalDegree_sum {ι : Type*} (s : Finset ι) (f : ι → A) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma exp_degree_eq (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  rw [Finsupp.degree_apply]
  change (Finsupp.sum e fun _ n => n) = e 0 + e 1
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private lemma exp_degree_le_totalDegree {P : A} {e : Fin 2 →₀ ℕ} (he : e ∈ P.support) :
    e.degree ≤ P.totalDegree := by
  rw [Finsupp.degree_apply]
  exact le_totalDegree he

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-! ### Linear coordinate normalization: monic up to unit in both x and y -/

def MonicBoth (P : A) : Prop :=
  0 < P.totalDegree ∧
  P.coeff (Finsupp.single 0 P.totalDegree) ≠ 0 ∧
  P.coeff (Finsupp.single 1 P.totalDegree) ≠ 0

lemma exists_nonzero_homog_eval (P Q : A) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ c₀ c₁ : ℂ, c₀ ≠ c₁ ∧
      eval ![c₀, 1] (homogeneousComponent P.totalDegree P) ≠ 0 ∧
      eval ![c₀, 1] (homogeneousComponent Q.totalDegree Q) ≠ 0 ∧
      eval ![c₁, 1] (homogeneousComponent P.totalDegree P) ≠ 0 ∧
      eval ![c₁, 1] (homogeneousComponent Q.totalDegree Q) ≠ 0 := by
  let φ : A →+* Polynomial ℂ := eval₂Hom Polynomial.C ![Polynomial.X, 1]
  have hne : ∀ R : A, R ≠ 0 → φ (homogeneousComponent R.totalDegree R) ≠ 0 := by
    intro R hR h0
    obtain ⟨e, he, hdeg⟩ := Finset.exists_mem_eq_sup R.support (MvPolynomial.support_nonempty.mpr hR)
      (fun s => s.sum fun _ m => m)
    have hde : e.degree = R.totalDegree := by
      rw [totalDegree, hdeg]; rfl
    have hc0 : (φ (homogeneousComponent R.totalDegree R)).coeff (e 0) = 0 := by
      rw [h0, Polynomial.coeff_zero]
    rw [homogeneousComponent_apply, map_sum, poly_sum_coeff] at hc0
    rw [Finset.sum_eq_single e] at hc0
    · have hm : φ (monomial e (R.coeff e)) = Polynomial.C (R.coeff e) * Polynomial.X ^ (e 0) := by
        simp only [φ, eval₂Hom_monomial]
        rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp
      rw [hm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hc0
      exact (mem_support_iff.mp he) hc0
    · intro e' he' hne'
      rw [Finset.mem_filter] at he'
      have hm : φ (monomial e' (R.coeff e')) = Polynomial.C (R.coeff e') * Polynomial.X ^ (e' 0) := by
        simp only [φ, eval₂Hom_monomial]
        rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp
      rw [hm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne0 : e' 0 ≠ e 0 := by
        intro h0eq
        have h1 : e' 0 + e' 1 = e 0 + e 1 := by
          rw [← exp_degree_eq, ← exp_degree_eq, he'.2, hde]
        apply hne'; ext i; fin_cases i
        · exact h0eq
        · change e' 1 = e 1; omega
      simp [Ne.symm hne0]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨he, hde⟩) hnot
  let g : Polynomial ℂ := φ (homogeneousComponent P.totalDegree P) * φ (homogeneousComponent Q.totalDegree Q)
  have hg : g ≠ 0 := mul_ne_zero (hne P hP) (hne Q hQ)
  have hfin : {c : ℂ | g.eval c = 0}.Finite := g.roots.toFinset.finite_toSet.subset (by
    intro c hc
    simp only [Set.mem_setOf_eq] at hc
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr hc))
  have hinf : ({c : ℂ | g.eval c ≠ 0}).Infinite := by
    have : {c : ℂ | g.eval c ≠ 0} = Set.univ \ {c : ℂ | g.eval c = 0} := by
      ext c; simp
    rw [this]
    exact Set.Infinite.diff Set.infinite_univ hfin
  obtain ⟨c₀, hc₀⟩ := hinf.nonempty
  obtain ⟨c₁, hc₁, hne01⟩ := (hinf.diff (Set.finite_singleton c₀)).nonempty
  have hev : ∀ (R : A) (c : ℂ), (φ R).eval c = eval ![c, 1] R := by
    intro R c
    change Polynomial.evalRingHom c (eval₂ Polynomial.C ![Polynomial.X, 1] R) = _
    rw [MvPolynomial.hom_eval₂]
    have hC : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id ℂ := by ext x; simp
    rw [hC]
    change eval _ R = eval _ R
    congr 2; funext i; fin_cases i <;> simp
  have hne_c : ∀ c, g.eval c ≠ 0 →
      eval ![c, 1] (homogeneousComponent P.totalDegree P) ≠ 0 ∧
      eval ![c, 1] (homogeneousComponent Q.totalDegree Q) ≠ 0 := by
    intro c hc
    rw [Polynomial.eval_mul, hev, hev] at hc
    exact ⟨left_ne_zero_of_mul hc, right_ne_zero_of_mul hc⟩
  exact ⟨c₀, c₁, Ne.symm hne01, (hne_c c₀ hc₀).1, (hne_c c₀ hc₀).2, (hne_c c₁ hc₁).1, (hne_c c₁ hc₁).2⟩

private lemma coeff_top_linear_subst (P : A) (a b c d : ℂ) :
    let L : Fin 2 → A := ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]
    (bind₁ L P).coeff (Finsupp.single 0 P.totalDegree) =
      eval ![a, c] (homogeneousComponent P.totalDegree P) ∧
    (bind₁ L P).coeff (Finsupp.single 1 P.totalDegree) =
      eval ![b, d] (homogeneousComponent P.totalDegree P) ∧
    (bind₁ L P).totalDegree ≤ P.totalDegree := by
  intro L
  have htd : ∀ e : Fin 2 →₀ ℕ, (bind₁ L (monomial e (P.coeff e))).totalDegree ≤ e.degree := by
    intro e
    rw [bind₁_monomial]
    have hL0 : (L 0).totalDegree ≤ 1 := by
      simp only [L, Matrix.cons_val_zero]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
    have hL1 : (L 1).totalDegree ≤ 1 := by
      simp only [L, Matrix.cons_val_one]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    have hprod : (∏ i ∈ e.support, L i ^ e i) = L 0 ^ (e 0) * L 1 ^ (e 1) := by
      change (Finsupp.prod e fun i k => L i ^ k) = _
      rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    rw [hprod]
    refine (totalDegree_mul _ _).trans ?_
    have h0 := (totalDegree_pow (L 0) (e 0)).trans (Nat.mul_le_mul_left (e 0) hL0)
    have h1 := (totalDegree_pow (L 1) (e 1)).trans (Nat.mul_le_mul_left (e 1) hL1)
    have hdeg : e.degree = e 0 + e 1 := exp_degree_eq e
    omega
  have hle : (bind₁ L P).totalDegree ≤ P.totalDegree := by
    conv_lhs => rw [P.as_sum, map_sum]
    exact mvpoly_totalDegree_sum P.support _ _ fun e he => (htd e).trans (exp_degree_le_totalDegree he)
  have hcoeff0 : (bind₁ L P).coeff (Finsupp.single 0 P.totalDegree) =
      eval ![a, c] (homogeneousComponent P.totalDegree P) := by
    let ψ : A →+* Polynomial ℂ := eval₂Hom Polynomial.C ![Polynomial.X, 0]
    have h1 : (ψ (bind₁ L P)).coeff P.totalDegree = (bind₁ L P).coeff (Finsupp.single 0 P.totalDegree) := by
      conv_lhs => rw [(bind₁ L P).as_sum, map_sum, poly_sum_coeff]
      rw [Finset.sum_eq_single (Finsupp.single 0 P.totalDegree)]
      · have : ψ (monomial (Finsupp.single 0 P.totalDegree) ((bind₁ L P).coeff (Finsupp.single 0 P.totalDegree))) =
            Polynomial.C ((bind₁ L P).coeff (Finsupp.single 0 P.totalDegree)) * Polynomial.X ^ P.totalDegree := by
          simp [ψ, eval₂Hom_monomial, Finsupp.prod_single_index]
        rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro e _ hne
        have : ψ (monomial e ((bind₁ L P).coeff e)) =
            Polynomial.C ((bind₁ L P).coeff e) * (Polynomial.X ^ (e 0) * (0 : Polynomial ℂ) ^ (e 1)) := by
          simp only [ψ, eval₂Hom_monomial]
          rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
          simp
        rw [this]
        by_cases h1e : e 1 = 0
        · rw [h1e, pow_zero, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have h0ne : e 0 ≠ P.totalDegree := by
            intro he0; apply hne; ext i; fin_cases i <;> simp [he0, h1e]
          simp [Ne.symm h0ne]
        · rw [zero_pow h1e, mul_zero, mul_zero, Polynomial.coeff_zero]
      · intro hnot
        simp [notMem_support_iff.mp hnot]
    rw [← h1]
    have hcomp : ∀ R : A, ψ (bind₁ L R) =
        eval₂Hom Polynomial.C ![Polynomial.C a * Polynomial.X, Polynomial.C c * Polynomial.X] R := by
      intro R
      change ψ (eval₂ C L R) = _
      rw [MvPolynomial.hom_eval₂]
      have hC : ψ.comp C = Polynomial.C := by ext r; simp [ψ]
      rw [hC]
      change eval₂ _ _ R = eval₂ _ _ R
      congr 1; funext i; fin_cases i <;> simp [ψ, L]
    rw [hcomp]
    have hsumP : (eval₂Hom Polynomial.C ![Polynomial.C a * Polynomial.X, Polynomial.C c * Polynomial.X] P).coeff
        P.totalDegree = ∑ e ∈ P.support,
          (eval₂Hom Polynomial.C ![Polynomial.C a * Polynomial.X, Polynomial.C c * Polynomial.X]
            (monomial e (P.coeff e))).coeff P.totalDegree := by
      conv_lhs => arg 1; rw [P.as_sum]
      rw [map_sum, poly_sum_coeff]
    rw [hsumP, homogeneousComponent_apply, map_sum]
    have hterm : ∀ e ∈ P.support,
        (eval₂Hom Polynomial.C ![Polynomial.C a * Polynomial.X, Polynomial.C c * Polynomial.X]
          (monomial e (P.coeff e))).coeff P.totalDegree =
        if e.degree = P.totalDegree then eval ![a, c] (monomial e (P.coeff e)) else 0 := by
      intro e _
      have hev : eval₂Hom Polynomial.C ![Polynomial.C a * Polynomial.X, Polynomial.C c * Polynomial.X]
          (monomial e (P.coeff e)) =
          Polynomial.C (P.coeff e * a ^ (e 0) * c ^ (e 1)) * Polynomial.X ^ (e 0 + e 1) := by
        simp only [eval₂Hom_monomial]
        rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_pow, map_mul, map_pow, pow_add]
        ring
      have hdeg : e.degree = e 0 + e 1 := exp_degree_eq e
      rw [hev, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ← hdeg]
      by_cases hd : e.degree = P.totalDegree
      · rw [if_pos hd.symm, if_pos hd, mul_one, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · rw [if_neg (Ne.symm hd), if_neg hd, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hcoeff1 : (bind₁ L P).coeff (Finsupp.single 1 P.totalDegree) =
      eval ![b, d] (homogeneousComponent P.totalDegree P) := by
    let ψ : A →+* Polynomial ℂ := eval₂Hom Polynomial.C ![0, Polynomial.X]
    have h1 : (ψ (bind₁ L P)).coeff P.totalDegree = (bind₁ L P).coeff (Finsupp.single 1 P.totalDegree) := by
      conv_lhs => rw [(bind₁ L P).as_sum, map_sum, poly_sum_coeff]
      rw [Finset.sum_eq_single (Finsupp.single 1 P.totalDegree)]
      · have : ψ (monomial (Finsupp.single 1 P.totalDegree) ((bind₁ L P).coeff (Finsupp.single 1 P.totalDegree))) =
            Polynomial.C ((bind₁ L P).coeff (Finsupp.single 1 P.totalDegree)) * Polynomial.X ^ P.totalDegree := by
          simp [ψ, eval₂Hom_monomial, Finsupp.prod_single_index]
        rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
      · intro e _ hne
        have : ψ (monomial e ((bind₁ L P).coeff e)) =
            Polynomial.C ((bind₁ L P).coeff e) * ((0 : Polynomial ℂ) ^ (e 0) * Polynomial.X ^ (e 1)) := by
          simp only [ψ, eval₂Hom_monomial]
          rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
          simp
        rw [this]
        by_cases h0e : e 0 = 0
        · rw [h0e, pow_zero, one_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          have h1ne : e 1 ≠ P.totalDegree := by
            intro he1; apply hne; ext i; fin_cases i <;> simp [h0e, he1]
          simp [Ne.symm h1ne]
        · rw [zero_pow h0e, zero_mul, mul_zero, Polynomial.coeff_zero]
      · intro hnot
        simp [notMem_support_iff.mp hnot]
    rw [← h1]
    have hcomp : ∀ R : A, ψ (bind₁ L R) =
        eval₂Hom Polynomial.C ![Polynomial.C b * Polynomial.X, Polynomial.C d * Polynomial.X] R := by
      intro R
      change ψ (eval₂ C L R) = _
      rw [MvPolynomial.hom_eval₂]
      have hC : ψ.comp C = Polynomial.C := by ext r; simp [ψ]
      rw [hC]
      change eval₂ _ _ R = eval₂ _ _ R
      congr 1; funext i; fin_cases i <;> simp [ψ, L]
    rw [hcomp]
    have hsumP : (eval₂Hom Polynomial.C ![Polynomial.C b * Polynomial.X, Polynomial.C d * Polynomial.X] P).coeff
        P.totalDegree = ∑ e ∈ P.support,
          (eval₂Hom Polynomial.C ![Polynomial.C b * Polynomial.X, Polynomial.C d * Polynomial.X]
            (monomial e (P.coeff e))).coeff P.totalDegree := by
      conv_lhs => arg 1; rw [P.as_sum]
      rw [map_sum, poly_sum_coeff]
    rw [hsumP, homogeneousComponent_apply, map_sum]
    have hterm : ∀ e ∈ P.support,
        (eval₂Hom Polynomial.C ![Polynomial.C b * Polynomial.X, Polynomial.C d * Polynomial.X]
          (monomial e (P.coeff e))).coeff P.totalDegree =
        if e.degree = P.totalDegree then eval ![b, d] (monomial e (P.coeff e)) else 0 := by
      intro e _
      have hev : eval₂Hom Polynomial.C ![Polynomial.C b * Polynomial.X, Polynomial.C d * Polynomial.X]
          (monomial e (P.coeff e)) =
          Polynomial.C (P.coeff e * b ^ (e 0) * d ^ (e 1)) * Polynomial.X ^ (e 0 + e 1) := by
        simp only [eval₂Hom_monomial]
        rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_pow, map_mul, map_pow, pow_add]
        ring
      have hdeg : e.degree = e 0 + e 1 := exp_degree_eq e
      rw [hev, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ← hdeg]
      by_cases hd : e.degree = P.totalDegree
      · rw [if_pos hd.symm, if_pos hd, mul_one, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · rw [if_neg (Ne.symm hd), if_neg hd, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  exact ⟨hcoeff0, hcoeff1, hle⟩

private lemma pderiv_bind₁_chain (L : Fin 2 → A) (P : A) (j : Fin 2) :
    pderiv j (bind₁ L P) =
      bind₁ L (pderiv 0 P) * pderiv j (L 0) + bind₁ L (pderiv 1 P) * pderiv j (L 1) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    simp only [map_mul, bind₁_X_right, pderiv_mul, pderiv_X, Pi.single_apply, hp]
    fin_cases i <;> simp <;> ring

lemma J_bind₁ (L : Fin 2 → A) (P Q : A) :
    J (bind₁ L P) (bind₁ L Q) = bind₁ L (J P Q) * J (L 0) (L 1) := by
  unfold J
  rw [pderiv_bind₁_chain, pderiv_bind₁_chain, pderiv_bind₁_chain, pderiv_bind₁_chain]
  simp only [map_sub, map_mul]
  ring

lemma eval_bind₁_eq (L : Fin 2 → A) (P : A) (z : Plane) :
    eval z (bind₁ L P) = eval (Ev L z) P := by
  change eval z (eval₂ C L P) = _
  rw [MvPolynomial.hom_eval₂]
  have hC : (eval z).comp C = RingHom.id ℂ := by ext c; simp
  rw [hC]
  rfl

lemma linear_change_monicBoth (F : Fin 2 → A) (hJ : IsUnit (J (F 0) (F 1))) (hninv : ¬ Inv F) :
    ∃ F' : Fin 2 → A,
      (F' 0).totalDegree = (F 0).totalDegree ∧
      (F' 1).totalDegree = (F 1).totalDegree ∧
      MonicBoth (F' 0) ∧ MonicBoth (F' 1) ∧
      IsUnit (J (F' 0) (F' 1)) ∧ ¬ Inv F' ∧
      (∀ w, escapes F' w ↔ escapes F w) := by
  have ⟨hPpos, hQpos⟩ := totalDegree_pos_of_isUnit_J hJ
  have hP0ne : F 0 ≠ 0 := fun h => by rw [h, totalDegree_zero] at hPpos; omega
  have hQ0ne : F 1 ≠ 0 := fun h => by rw [h, totalDegree_zero] at hQpos; omega
  obtain ⟨c₀, c₁, hne, hP0, hQ0, hP1, hQ1⟩ := exists_nonzero_homog_eval (F 0) (F 1) hP0ne hQ0ne
  let L : Fin 2 → A := ![C c₁ * X 0 + C c₀ * X 1, X 0 + X 1]
  have hdet : c₁ - c₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let Linv : Fin 2 → A :=
    ![C (c₁ - c₀)⁻¹ * (X 0 - C c₀ * X 1), C (c₁ - c₀)⁻¹ * (C c₁ * X 1 - X 0)]
  have hLLinv : (fun i => bind₁ L (Linv i)) = X := by
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, L, Linv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, map_sub, map_add, bind₁_C_right, bind₁_X_right]
      have hsub : ((C c₁ * X 0 + C c₀ * X 1) - C c₀ * (X 0 + X 1) : A) = C (c₁ - c₀) * X 0 := by
        rw [map_sub]; ring
      rw [hsub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet, map_one, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, L, Linv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, map_sub, map_add, bind₁_C_right, bind₁_X_right]
      have hsub : (C c₁ * (X 0 + X 1) - (C c₁ * X 0 + C c₀ * X 1) : A) = C (c₁ - c₀) * X 1 := by
        rw [map_sub]; ring
      rw [hsub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet, map_one, one_mul]
  have hLinvL : (fun i => bind₁ Linv (L i)) = X := by
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, L, Linv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, map_sub, map_add, bind₁_C_right, bind₁_X_right]
      have hsub : (C c₁ * (C (c₁ - c₀)⁻¹ * (X 0 - C c₀ * X 1)) +
          C c₀ * (C (c₁ - c₀)⁻¹ * (C c₁ * X 1 - X 0)) : A) =
          C ((c₁ - c₀)⁻¹ * (c₁ - c₀)) * X 0 := by
        simp only [map_mul, map_sub]; ring
      rw [hsub, inv_mul_cancel₀ hdet, map_one, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, L, Linv, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, map_sub, map_add, bind₁_C_right, bind₁_X_right]
      have hsub : (C (c₁ - c₀)⁻¹ * (X 0 - C c₀ * X 1) +
          C (c₁ - c₀)⁻¹ * (C c₁ * X 1 - X 0) : A) =
          C ((c₁ - c₀)⁻¹ * (c₁ - c₀)) * X 1 := by
        simp only [map_mul, map_sub]; ring
      rw [hsub, inv_mul_cancel₀ hdet, map_one, one_mul]
  let F' : Fin 2 → A := fun i => bind₁ L (F i)
  have hL_eq : L = ![C c₁ * X 0 + C c₀ * X 1, C 1 * X 0 + C 1 * X 1] := by
    funext i; fin_cases i <;> simp [L]
  have hP := coeff_top_linear_subst (F 0) c₁ c₀ 1 1
  have hQ := coeff_top_linear_subst (F 1) c₁ c₀ 1 1
  rw [← hL_eq] at hP hQ
  have hdeg0 : (F' 0).totalDegree = (F 0).totalDegree := by
    apply le_antisymm hP.2.2
    have hmem : Finsupp.single 0 (F 0).totalDegree ∈ (F' 0).support :=
      mem_support_iff.mpr (by rw [hP.1]; exact hP1)
    simpa using le_totalDegree hmem
  have hdeg1 : (F' 1).totalDegree = (F 1).totalDegree := by
    apply le_antisymm hQ.2.2
    have hmem : Finsupp.single 0 (F 1).totalDegree ∈ (F' 1).support :=
      mem_support_iff.mpr (by rw [hQ.1]; exact hQ1)
    simpa using le_totalDegree hmem
  have hJL : J (L 0) (L 1) = C (c₁ - c₀) := by
    unfold J
    simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, pderiv_C_mul, pderiv_X]
    simp [map_sub]
  have hJF' : IsUnit (J (F' 0) (F' 1)) := by
    change IsUnit (J (bind₁ L (F 0)) (bind₁ L (F 1)))
    rw [J_bind₁, hJL]
    exact (hJ.map (bind₁ L)).mul (hdet.isUnit.map MvPolynomial.C)
  have hninv' : ¬ Inv F' := by
    rintro ⟨G', h1, h2⟩
    apply hninv
    refine ⟨fun i => bind₁ G' (L i), ?_, ?_⟩
    · funext i
      have hFG' : (fun j => bind₁ F (G' j)) = Linv := by
        funext j
        have hj := congrArg (bind₁ Linv) (congrFun h1 j)
        change bind₁ Linv (bind₁ (fun k => bind₁ L (F k)) (G' j)) = bind₁ Linv (X j) at hj
        rw [bind₁_bind₁] at hj
        have hcomp2 : (fun k => bind₁ Linv (bind₁ L (F k))) = F := by
          funext k
          rw [bind₁_bind₁]
          change bind₁ (fun i => bind₁ Linv (L i)) (F k) = F k
          rw [hLinvL, bind₁_X_left]
          rfl
        rw [hcomp2] at hj
        simpa using hj
      change bind₁ F (bind₁ G' (L i)) = X i
      rw [bind₁_bind₁, hFG']
      exact congrFun hLinvL i
    · funext i
      change bind₁ (fun j => bind₁ G' (L j)) (F i) = X i
      rw [← bind₁_bind₁]
      exact congrFun h2 i
  have hEvL_bound : ∃ C₁ > 0, ∀ z : Plane, ‖Ev L z‖ ≤ C₁ * ‖z‖ := by
    refine ⟨‖c₁‖ + ‖c₀‖ + 2, by positivity, fun z => ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
    have h1 : ‖z 1‖ ≤ ‖z‖ := norm_le_pi_norm z 1
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Ev, L, Matrix.cons_val_zero, map_add, map_mul, eval_C, eval_X]
      calc ‖c₁ * z 0 + c₀ * z 1‖
          ≤ ‖c₁‖ * ‖z 0‖ + ‖c₀‖ * ‖z 1‖ := (norm_add_le _ _).trans (by simp)
        _ ≤ ‖c₁‖ * ‖z‖ + ‖c₀‖ * ‖z‖ := by gcongr
        _ ≤ (‖c₁‖ + ‖c₀‖ + 2) * ‖z‖ := by nlinarith [norm_nonneg z]
    · simp only [Fin.mk_one, Fin.isValue, Ev, L, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_add, eval_X]
      calc ‖z 0 + z 1‖ ≤ ‖z 0‖ + ‖z 1‖ := norm_add_le _ _
        _ ≤ ‖z‖ + ‖z‖ := by gcongr
        _ ≤ (‖c₁‖ + ‖c₀‖ + 2) * ‖z‖ := by nlinarith [norm_nonneg z, norm_nonneg c₁, norm_nonneg c₀]
  have hEvLinv_bound : ∃ C₂ > 0, ∀ z : Plane, ‖Ev Linv z‖ ≤ C₂ * ‖z‖ := by
    refine ⟨‖(c₁ - c₀)⁻¹‖ * (‖c₁‖ + ‖c₀‖ + 2) + 1, by positivity, fun z => ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
    have h1 : ‖z 1‖ ≤ ‖z‖ := norm_le_pi_norm z 1
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Ev, Linv, Matrix.cons_val_zero, map_mul, map_sub, eval_C, eval_X]
      calc ‖(c₁ - c₀)⁻¹ * (z 0 - c₀ * z 1)‖
          = ‖(c₁ - c₀)⁻¹‖ * ‖z 0 - c₀ * z 1‖ := norm_mul _ _
        _ ≤ ‖(c₁ - c₀)⁻¹‖ * (‖z 0‖ + ‖c₀‖ * ‖z 1‖) := by
            gcongr; exact (norm_sub_le _ _).trans (by simp)
        _ ≤ ‖(c₁ - c₀)⁻¹‖ * (‖z‖ + ‖c₀‖ * ‖z‖) := by gcongr
        _ = ‖(c₁ - c₀)⁻¹‖ * (1 + ‖c₀‖) * ‖z‖ := by ring
        _ ≤ (‖(c₁ - c₀)⁻¹‖ * (‖c₁‖ + ‖c₀‖ + 2) + 1) * ‖z‖ := by
            gcongr
            nlinarith [norm_nonneg c₁, norm_nonneg (c₁ - c₀)⁻¹]
    · simp only [Fin.mk_one, Fin.isValue, Ev, Linv, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_mul, map_sub, eval_C, eval_X]
      calc ‖(c₁ - c₀)⁻¹ * (c₁ * z 1 - z 0)‖
          = ‖(c₁ - c₀)⁻¹‖ * ‖c₁ * z 1 - z 0‖ := norm_mul _ _
        _ ≤ ‖(c₁ - c₀)⁻¹‖ * (‖c₁‖ * ‖z 1‖ + ‖z 0‖) := by
            gcongr; exact (norm_sub_le _ _).trans (by simp)
        _ ≤ ‖(c₁ - c₀)⁻¹‖ * (‖c₁‖ * ‖z‖ + ‖z‖) := by gcongr
        _ = ‖(c₁ - c₀)⁻¹‖ * (‖c₁‖ + 1) * ‖z‖ := by ring
        _ ≤ (‖(c₁ - c₀)⁻¹‖ * (‖c₁‖ + ‖c₀‖ + 2) + 1) * ‖z‖ := by
            gcongr
            nlinarith [norm_nonneg c₀, norm_nonneg (c₁ - c₀)⁻¹]
  have hEv_comp : ∀ z, Ev F' z = Ev F (Ev L z) := fun z => by
    funext i; exact eval_bind₁_eq L (F i) z
  have hEv_inv1 : ∀ z, Ev L (Ev Linv z) = z := fun z => by
    funext i
    have := eval_bind₁_eq Linv (L i) z
    rw [congrFun hLinvL i, eval_X] at this
    exact this.symm
  have hEv_inv2 : ∀ z, Ev Linv (Ev L z) = z := fun z => by
    funext i
    have := eval_bind₁_eq L (Linv i) z
    rw [congrFun hLLinv i, eval_X] at this
    exact this.symm
  have hesc : ∀ w, escapes F' w ↔ escapes F w := by
    intro w
    obtain ⟨C₁, hC₁, hB₁⟩ := hEvL_bound
    obtain ⟨C₂, hC₂, hB₂⟩ := hEvLinv_bound
    constructor
    · rintro ⟨z, hz, hw⟩
      refine ⟨fun n => Ev L (z n), ?_, by simpa [hEv_comp] using hw⟩
      rw [tendsto_atTop_atTop] at hz ⊢
      intro b
      obtain ⟨N, hN⟩ := hz (C₂ * max b 0)
      refine ⟨N, fun n hn => ?_⟩
      have h1 : ‖z n‖ = ‖Ev Linv (Ev L (z n))‖ := by rw [hEv_inv2]
      have h2 : ‖z n‖ ≤ C₂ * ‖Ev L (z n)‖ := by rw [h1]; exact hB₂ _
      have h3 : C₂ * max b 0 ≤ C₂ * ‖Ev L (z n)‖ := (hN n hn).trans h2
      have h4 : max b 0 ≤ ‖Ev L (z n)‖ := le_of_mul_le_mul_left h3 hC₂
      exact (le_max_left b 0).trans h4
    · rintro ⟨z, hz, hw⟩
      refine ⟨fun n => Ev Linv (z n), ?_, ?_⟩
      · rw [tendsto_atTop_atTop] at hz ⊢
        intro b
        obtain ⟨N, hN⟩ := hz (C₁ * max b 0)
        refine ⟨N, fun n hn => ?_⟩
        have h1 : ‖z n‖ = ‖Ev L (Ev Linv (z n))‖ := by rw [hEv_inv1]
        have h2 : ‖z n‖ ≤ C₁ * ‖Ev Linv (z n)‖ := by rw [h1]; exact hB₁ _
        have h3 : C₁ * max b 0 ≤ C₁ * ‖Ev Linv (z n)‖ := (hN n hn).trans h2
        have h4 : max b 0 ≤ ‖Ev Linv (z n)‖ := le_of_mul_le_mul_left h3 hC₁
        exact (le_max_left b 0).trans h4
      · simpa [hEv_comp, hEv_inv1] using hw
  refine ⟨F', hdeg0, hdeg1, ?_, ?_, hJF', hninv', hesc⟩
  · exact ⟨hdeg0 ▸ hPpos, by rw [hdeg0, hP.1]; exact hP1, by rw [hdeg0, hP.2.1]; exact hP0⟩
  · exact ⟨hdeg1 ▸ hQpos, by rw [hdeg1, hQ.1]; exact hQ1, by rw [hdeg1, hQ.2.1]; exact hQ0⟩

/-! ### Viewing A = ℂ[x, y] as polynomials in y over ℂ[x] and over ℂ[u, v][x] -/

noncomputable def toPolyY : A →+* Polynomial (Polynomial ℂ) :=
  eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]

noncomputable def fromPolyY : Polynomial (Polynomial ℂ) →+* A :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (X 0)) (X 1)

lemma fromPolyY_toPolyY (P : A) : fromPolyY (toPolyY P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [fromPolyY, toPolyY]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i <;> simp [fromPolyY, toPolyY]

lemma toPolyY_fromPolyY (p : Polynomial (Polynomial ℂ)) : toPolyY (fromPolyY p) = p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial n q =>
    have hq : toPolyY (Polynomial.eval₂RingHom MvPolynomial.C (X 0) q) = Polynomial.C q := by
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | monomial k c =>
        simp [Polynomial.eval₂_monomial, toPolyY, ← Polynomial.C_mul_X_pow_eq_monomial]
    have h1 : fromPolyY (Polynomial.monomial n q) =
        Polynomial.eval₂RingHom MvPolynomial.C (X 0) q * X 1 ^ n := by
      simp [fromPolyY, Polynomial.eval₂_monomial]
    rw [h1, map_mul, map_pow, hq]
    simp [toPolyY, ← Polynomial.C_mul_X_pow_eq_monomial]

noncomputable def liftY : A →+* Polynomial (Polynomial A) :=
  let cHom : ℂ →+* Polynomial (Polynomial A) :=
    (Polynomial.C (R := Polynomial A)).comp ((Polynomial.C (R := A)).comp MvPolynomial.C)
  let vars : Fin 2 → Polynomial (Polynomial A) := ![Polynomial.C Polynomial.X, Polynomial.X]
  eval₂Hom cHom vars

noncomputable def evalX (x : ℂ) : A →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C ![Polynomial.C x, Polynomial.X]

lemma evalX_eval (x y : ℂ) (P : A) : (evalX x P).eval y = eval ![x, y] P := by
  change Polynomial.evalRingHom y (eval₂ Polynomial.C ![Polynomial.C x, Polynomial.X] P) = _
  rw [MvPolynomial.hom_eval₂]
  have hC : (Polynomial.evalRingHom y).comp Polynomial.C = RingHom.id ℂ := by ext c; simp
  rw [hC]
  change eval _ P = eval _ P
  congr 2; funext i; fin_cases i <;> simp

lemma map_toPolyY_evalX (x : ℂ) (P : A) :
    (toPolyY P).map (Polynomial.evalRingHom x) = evalX x P := by
  change Polynomial.mapRingHom (Polynomial.evalRingHom x)
    (eval₂ (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X] P) = _
  rw [MvPolynomial.hom_eval₂]
  change eval₂ _ _ P = eval₂ _ _ P
  congr 1
  · ext c; simp
  · funext i; fin_cases i <;> simp

lemma map_liftY_eval (w : Plane) (P : A) :
    (liftY P).map (Polynomial.mapRingHom (eval w)) = toPolyY P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [liftY, toPolyY]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, map_mul, hp]
    fin_cases i <;> simp [liftY, toPolyY]

lemma toPolyY_coeff_eq (P : A) (k : ℕ) :
    ((toPolyY P).coeff k) = ∑ e ∈ P.support.filter (fun e => e 1 = k),
      Polynomial.C (P.coeff e) * Polynomial.X ^ (e 0) := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, poly_sum_coeff]
  have hterm : ∀ e ∈ P.support, (toPolyY (monomial e (P.coeff e))).coeff k =
      if e 1 = k then Polynomial.C (P.coeff e) * Polynomial.X ^ (e 0) else 0 := by
    intro e _
    have hm : toPolyY (monomial e (P.coeff e)) =
        Polynomial.C (Polynomial.C (P.coeff e) * Polynomial.X ^ (e 0)) * Polynomial.X ^ (e 1) := by
      simp only [toPolyY, eval₂Hom_monomial]
      rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        RingHom.comp_apply, map_mul, map_pow]
      ring
    rw [hm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : e 1 = k
    · rw [if_pos h.symm, if_pos h, mul_one]
    · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]

lemma toPolyY_natDegree_le (P : A) : (toPolyY P).natDegree ≤ P.totalDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [toPolyY_coeff_eq]
  apply Finset.sum_eq_zero
  intro e he
  rw [Finset.mem_filter] at he
  have hle := exp_degree_le_totalDegree he.1
  have hdeg : e.degree = e 0 + e 1 := exp_degree_eq e
  omega

lemma toPolyY_coeff_totalDegree (P : A) :
    (toPolyY P).coeff P.totalDegree = Polynomial.C (P.coeff (Finsupp.single 1 P.totalDegree)) := by
  classical
  rw [toPolyY_coeff_eq]
  by_cases hmem : Finsupp.single 1 P.totalDegree ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 P.totalDegree)]
    · simp
    · intro e he hne
      rw [Finset.mem_filter] at he
      have hle := exp_degree_le_totalDegree he.1
      have hdeg : e.degree = e 0 + e 1 := exp_degree_eq e
      have h0 : e 0 = 0 := by omega
      exfalso; apply hne; ext i; fin_cases i <;> simp [h0, he.2]
    · intro hnot
      exfalso; exact hnot (Finset.mem_filter.mpr ⟨hmem, by simp⟩)
  · rw [notMem_support_iff.mp hmem, map_zero]
    apply Finset.sum_eq_zero
    intro e he
    rw [Finset.mem_filter] at he
    have hle := exp_degree_le_totalDegree he.1
    have hdeg : e.degree = e 0 + e 1 := exp_degree_eq e
    have h0 : e 0 = 0 := by omega
    have heq : e = Finsupp.single 1 P.totalDegree := by
      ext i; fin_cases i <;> simp [h0, he.2]
    exact absurd (heq ▸ he.1) hmem

lemma evalX_natDegree_eq (P : A) (hP : MonicBoth P) (x : ℂ) (u : ℂ) :
    (evalX x P - Polynomial.C u).natDegree = P.totalDegree ∧
    (evalX x P - Polynomial.C u).leadingCoeff = P.coeff (Finsupp.single 1 P.totalDegree) := by
  have hle : (evalX x P - Polynomial.C u).natDegree ≤ P.totalDegree := by
    rw [← map_toPolyY_evalX]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_map_le.trans (toPolyY_natDegree_le P)
  have hcoeff : (evalX x P - Polynomial.C u).coeff P.totalDegree =
      P.coeff (Finsupp.single 1 P.totalDegree) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by have := hP.1; omega), sub_zero]
    rw [← map_toPolyY_evalX, Polynomial.coeff_map, toPolyY_coeff_totalDegree]
    simp
  have hne : (evalX x P - Polynomial.C u).coeff P.totalDegree ≠ 0 := by
    rw [hcoeff]; exact hP.2.2
  have hdeg : (evalX x P - Polynomial.C u).natDegree = P.totalDegree :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff]⟩

lemma toPolyY_sub_natDegree_eq (P : A) (hP : MonicBoth P) (u : ℂ) :
    (toPolyY P - Polynomial.C (Polynomial.C u)).natDegree = P.totalDegree ∧
    (toPolyY P - Polynomial.C (Polynomial.C u)).leadingCoeff =
      Polynomial.C (P.coeff (Finsupp.single 1 P.totalDegree)) := by
  have hle : (toPolyY P - Polynomial.C (Polynomial.C u)).natDegree ≤ P.totalDegree :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (toPolyY_natDegree_le P) (by simp))
  have hcoeff : (toPolyY P - Polynomial.C (Polynomial.C u)).coeff P.totalDegree =
      Polynomial.C (P.coeff (Finsupp.single 1 P.totalDegree)) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by have := hP.1; omega), sub_zero,
      toPolyY_coeff_totalDegree]
  have hne : (toPolyY P - Polynomial.C (Polynomial.C u)).coeff P.totalDegree ≠ 0 := by
    rw [hcoeff]; exact Polynomial.C_ne_zero.mpr hP.2.2
  have hdeg : (toPolyY P - Polynomial.C (Polynomial.C u)).natDegree = P.totalDegree :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff]⟩

/-! ### The y-resultant R(u, v, x) and its properties -/

noncomputable def resPoly (P Q : A) : Polynomial A :=
  (liftY P - Polynomial.C (Polynomial.C (X 0))).resultant
    (liftY Q - Polynomial.C (Polynomial.C (X 1))) P.totalDegree Q.totalDegree

lemma resPoly_map_eval (P Q : A) (w : Plane) :
    (resPoly P Q).map (eval w) =
      (toPolyY P - Polynomial.C (Polynomial.C (w 0))).resultant
        (toPolyY Q - Polynomial.C (Polynomial.C (w 1))) P.totalDegree Q.totalDegree := by
  unfold resPoly
  change Polynomial.mapRingHom (eval w) _ = _
  rw [← Polynomial.resultant_map_map]
  congr 1
  · simp [Polynomial.map_sub, map_liftY_eval]
  · simp [Polynomial.map_sub, map_liftY_eval]

lemma resPoly_eval_eval (P Q : A) (w : Plane) (x : ℂ) :
    ((resPoly P Q).map (eval w)).eval x =
      (evalX x P - Polynomial.C (w 0)).resultant
        (evalX x Q - Polynomial.C (w 1)) P.totalDegree Q.totalDegree := by
  rw [resPoly_map_eval]
  change Polynomial.evalRingHom x _ = _
  rw [← Polynomial.resultant_map_map]
  congr 1
  · simp [Polynomial.map_sub, map_toPolyY_evalX]
  · simp [Polynomial.map_sub, map_toPolyY_evalX]

lemma resPoly_eval_eq_zero_iff {P Q : A} (hP : MonicBoth P) (hQ : MonicBoth Q)
    (w : Plane) (x : ℂ) :
    ((resPoly P Q).map (eval w)).eval x = 0 ↔
      ∃ y : ℂ, eval ![x, y] P = w 0 ∧ eval ![x, y] Q = w 1 := by
  classical
  rw [resPoly_eval_eval]
  have hdP := (evalX_natDegree_eq P hP x (w 0)).1
  have hdQ := (evalX_natDegree_eq Q hQ x (w 1)).1
  rw [← hdP, ← hdQ, Polynomial.resultant_eq_zero_iff]
  have hneP : evalX x P - Polynomial.C (w 0) ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hdP; linarith [hP.1]
  constructor
  · rintro ⟨_, hncop⟩
    set g := EuclideanDomain.gcd (evalX x P - Polynomial.C (w 0)) (evalX x Q - Polynomial.C (w 1))
    have hgnz : g ≠ 0 := fun h => hneP (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
    have hgd : g.natDegree ≠ 0 := by
      intro hd0
      apply hncop
      have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : g.coeff 0 ≠ 0 := fun h => hgnz (by rw [hgC, h, map_zero])
      have hab := EuclideanDomain.gcd_eq_gcd_ab (evalX x P - Polynomial.C (w 0))
        (evalX x Q - Polynomial.C (w 1))
      let p1 := evalX x P - Polynomial.C (w 0)
      let p2 := evalX x Q - Polynomial.C (w 1)
      refine ⟨Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA p1 p2,
              Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB p1 p2, ?_⟩
      have h1 : Polynomial.C (g.coeff 0)⁻¹ * g = 1 := by
        conv_lhs => arg 2; rw [hgC]
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      calc Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA p1 p2 * p1 +
            Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB p1 p2 * p2
          = Polynomial.C (g.coeff 0)⁻¹ * (p1 * EuclideanDomain.gcdA p1 p2 +
              p2 * EuclideanDomain.gcdB p1 p2) := by ring
        _ = Polynomial.C (g.coeff 0)⁻¹ * g := by rw [← hab]
        _ = 1 := h1
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root g (by
      rw [Polynomial.degree_eq_natDegree hgnz]; exact_mod_cast hgd)
    have h1 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hy
    have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hy
    simp only [Polynomial.eval_sub, Polynomial.eval_C, evalX_eval, sub_eq_zero] at h1 h2
    exact ⟨y, h1, h2⟩
  · rintro ⟨y, h1, h2⟩
    refine ⟨Or.inl hneP, ?_⟩
    rintro ⟨a, b, hab⟩
    have hv := congrArg (Polynomial.eval y) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_one, evalX_eval, h1, h2, sub_self, mul_zero, add_zero] at hv
    exact zero_ne_one hv

private lemma dvd_J_of_dvd_sub {P Q h : A} {u v : ℂ}
    (h1 : h ∣ P - C u) (h2 : h ∣ Q - C v) : h ∣ J P Q := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  have hJeq : J P Q = J (P - C u) (Q - C v) := by
    simp [J, map_sub, pderiv_C]
  rw [hJeq, hp, hq]
  unfold J
  simp only [pderiv_mul]
  refine ⟨pderiv 0 h * p * pderiv 1 q + pderiv 0 p * (pderiv 1 h * q + h * pderiv 1 q) -
          pderiv 1 h * p * pderiv 0 q - pderiv 1 p * (pderiv 0 h * q + h * pderiv 0 q), ?_⟩
  ring

lemma resPoly_map_eval_ne_zero {P Q : A} (hP : MonicBoth P) (hQ : MonicBoth Q)
    (hJ : IsUnit (J P Q)) (w : Plane) :
    (resPoly P Q).map (eval w) ≠ 0 := by
  classical
  intro hz
  rw [resPoly_map_eval] at hz
  let ι : Polynomial ℂ →+* RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hmap0 : ι ((toPolyY P - Polynomial.C (Polynomial.C (w 0))).resultant
      (toPolyY Q - Polynomial.C (Polynomial.C (w 1))) P.totalDegree Q.totalDegree) = 0 := by
    rw [hz, map_zero]
  rw [← Polynomial.resultant_map_map] at hmap0
  set pK : Polynomial (RatFunc ℂ) := (toPolyY P - Polynomial.C (Polynomial.C (w 0))).map ι
  set qK : Polynomial (RatFunc ℂ) := (toPolyY Q - Polynomial.C (Polynomial.C (w 1))).map ι
  have hdpK : pK.natDegree = P.totalDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ)]
    exact (toPolyY_sub_natDegree_eq P hP (w 0)).1
  have hdqK : qK.natDegree = Q.totalDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ)]
    exact (toPolyY_sub_natDegree_eq Q hQ (w 1)).1
  rw [← hdpK, ← hdqK, Polynomial.resultant_eq_zero_iff] at hmap0
  have hneP : pK ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hdpK; linarith [hP.1]
  set g : Polynomial (RatFunc ℂ) := EuclideanDomain.gcd pK qK
  have hgnz : g ≠ 0 := fun h => hneP (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left pK qK))
  have hgd : 0 < g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    apply hmap0.2
    have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : g.coeff 0 ≠ 0 := fun h => hgnz (by rw [hgC, h, map_zero])
    have hab := EuclideanDomain.gcd_eq_gcd_ab pK qK
    refine ⟨Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA pK qK,
            Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB pK qK, ?_⟩
    have h1 : Polynomial.C (g.coeff 0)⁻¹ * g = 1 := by
      conv_lhs => arg 2; rw [hgC]
      rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    calc Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA pK qK * pK +
          Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB pK qK * qK
        = Polynomial.C (g.coeff 0)⁻¹ * (pK * EuclideanDomain.gcdA pK qK +
            qK * EuclideanDomain.gcdB pK qK) := by ring
      _ = Polynomial.C (g.coeff 0)⁻¹ * g := by rw [← hab]
      _ = 1 := h1
  let d : Polynomial ℂ := ∏ i ∈ g.support, (g.coeff i).denom
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (g.coeff i)
  let gInt : Polynomial (Polynomial ℂ) := ∑ i ∈ g.support,
    Polynomial.monomial i ((g.coeff i).num * (∏ j ∈ g.support.erase i, (g.coeff j).denom))
  have hgInt_map : gInt.map ι = Polynomial.C (ι d) * g := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [gInt, poly_sum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k ∈ g.support
    · rw [Finset.sum_eq_single k]
      · simp only [Finsupp.single_eq_same, map_mul]
        have hprod : d = (g.coeff k).denom * ∏ j ∈ g.support.erase k, (g.coeff j).denom :=
          (Finset.mul_prod_erase g.support (fun j => (g.coeff j).denom) hk).symm
        have hnum : ι (g.coeff k).num = ι (g.coeff k).denom * g.coeff k := by
          have := RatFunc.num_div_denom (g.coeff k)
          have hdn : ι (g.coeff k).denom ≠ 0 := by
            simpa only [map_zero] using (RatFunc.algebraMap_injective ℂ).ne (RatFunc.denom_ne_zero (g.coeff k))
          calc ι (g.coeff k).num = (ι (g.coeff k).num / ι (g.coeff k).denom) * ι (g.coeff k).denom := by
                field_simp
            _ = g.coeff k * ι (g.coeff k).denom := by rw [this]
            _ = ι (g.coeff k).denom * g.coeff k := mul_comm _ _
        rw [hprod, map_mul, hnum]; ring
      · intro i _ hik; simp [hik]
      · intro hnot; exact absurd hk hnot
    · rw [Finset.sum_eq_zero (fun i hi => by simp [show i ≠ k from fun h => hk (h ▸ hi)]),
        map_zero, Polynomial.notMem_support_iff.mp hk, mul_zero]
  let gPrim := gInt.primPart
  have hPrim : gPrim.IsPrimitive := Polynomial.isPrimitive_primPart gInt
  have hιd : ι d ≠ 0 := by
    simpa only [map_zero] using (RatFunc.algebraMap_injective ℂ).ne hd0
  have hPrim_deg : 0 < gPrim.natDegree := by
    have h1 : gPrim.natDegree = gInt.natDegree := Polynomial.natDegree_primPart gInt
    have h2 : gInt.natDegree = (gInt.map ι).natDegree :=
      (Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ) gInt).symm
    rw [h1, h2, hgInt_map, Polynomial.natDegree_C_mul hιd]
    exact hgd
  have hgPrim_dvd_g : gPrim.map ι ∣ g := by
    have h1 := Polynomial.eq_C_content_mul_primPart gInt
    have h2 := congrArg (Polynomial.map ι) h1
    rw [Polynomial.map_mul, Polynomial.map_C, hgInt_map] at h2
    refine ⟨Polynomial.C ((ι d)⁻¹ * ι gInt.content), ?_⟩
    have h3 : Polynomial.C (ι d)⁻¹ * (Polynomial.C (ι d) * g) =
        Polynomial.C (ι d)⁻¹ * (Polynomial.C (ι gInt.content) * gPrim.map ι) :=
      congrArg (Polynomial.C (ι d)⁻¹ * ·) h2
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hιd, map_one, one_mul] at h3
    rw [h3, map_mul]; ring
  have hdvdP : gPrim ∣ toPolyY P - Polynomial.C (Polynomial.C (w 0)) := by
    rw [hPrim.dvd_iff_fraction_map_dvd_fraction_map (K := RatFunc ℂ)]
    exact hgPrim_dvd_g.trans (EuclideanDomain.gcd_dvd_left pK qK)
  have hdvdQ : gPrim ∣ toPolyY Q - Polynomial.C (Polynomial.C (w 1)) := by
    rw [hPrim.dvd_iff_fraction_map_dvd_fraction_map (K := RatFunc ℂ)]
    exact hgPrim_dvd_g.trans (EuclideanDomain.gcd_dvd_right pK qK)
  let h₀ : A := fromPolyY gPrim
  have h0P : h₀ ∣ P - C (w 0) := by
    obtain ⟨u, hu⟩ := hdvdP
    refine ⟨fromPolyY u, ?_⟩
    have := congrArg fromPolyY hu
    simp only [map_sub, map_mul, fromPolyY_toPolyY] at this
    simpa [fromPolyY, h₀] using this
  have h0Q : h₀ ∣ Q - C (w 1) := by
    obtain ⟨u, hu⟩ := hdvdQ
    refine ⟨fromPolyY u, ?_⟩
    have := congrArg fromPolyY hu
    simp only [map_sub, map_mul, fromPolyY_toPolyY] at this
    simpa [fromPolyY, h₀] using this
  have h0J : IsUnit h₀ := isUnit_of_dvd_unit (dvd_J_of_dvd_sub h0P h0Q) hJ
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp h0J
  have hdeg0 : gPrim.natDegree = 0 := by
    have : gPrim = toPolyY h₀ := (toPolyY_fromPolyY gPrim).symm
    rw [this, hc]
    simp [toPolyY]
  omega

/-! ### Bound on coefficients of split polynomials and escape equivalence -/

lemma norm_coeff_le_of_splits_bound (p : Polynomial ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ B) (k : ℕ) :
    ‖p.coeff k‖ ≤ ‖p.leadingCoeff‖ * (1 + B) ^ p.natDegree := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hsp : p.Splits := IsAlgClosed.splits p
  have hprod : p = Polynomial.C p.leadingCoeff * (p.roots.map fun α => Polynomial.X - Polynomial.C α).prod :=
    hsp.eq_prod_roots
  have hind : ∀ (s : Multiset ℂ), (∀ α ∈ s, ‖α‖ ≤ B) →
      ∀ j : ℕ, ‖((s.map fun α => Polynomial.X - Polynomial.C α).prod).coeff j‖ ≤ (1 + B) ^ s.card := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _ j
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
      cases j <;> simp [Polynomial.coeff_one]
    | cons a s ih =>
      intro hs j
      have ha : ‖a‖ ≤ B := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ α ∈ s, ‖α‖ ≤ B := fun α hα => hs α (Multiset.mem_cons_of_mem hα)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      set q := (s.map fun α => Polynomial.X - Polynomial.C α).prod
      have hmul : ((Polynomial.X - Polynomial.C a) * q).coeff j =
          (if j = 0 then 0 else q.coeff (j - 1)) - a * q.coeff j := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases j <;> simp
      rw [hmul]
      have hq1 : ‖if j = 0 then (0 : ℂ) else q.coeff (j - 1)‖ ≤ (1 + B) ^ s.card := by
        split_ifs
        · simp; positivity
        · exact ih hs' (j - 1)
      have hq2 : ‖q.coeff j‖ ≤ (1 + B) ^ s.card := ih hs' j
      calc ‖(if j = 0 then 0 else q.coeff (j - 1)) - a * q.coeff j‖
          ≤ ‖if j = 0 then (0 : ℂ) else q.coeff (j - 1)‖ + ‖a‖ * ‖q.coeff j‖ :=
            (norm_sub_le _ _).trans (by simp)
        _ ≤ (1 + B) ^ s.card + B * (1 + B) ^ s.card := by gcongr
        _ = (1 + B) * (1 + B) ^ s.card := by ring
  conv_lhs => rw [hprod, Polynomial.coeff_C_mul, norm_mul]
  have hcard : p.roots.card = p.natDegree := hsp.natDegree_eq_card_roots.symm
  rw [← hcard]
  exact mul_le_mul_of_nonneg_left (hind p.roots hroots k) (norm_nonneg _)

private lemma x_tendsto_atTop_of_escape {P : A} (hP : MonicBoth P)
    {z : ℕ → Plane} (hz : Tendsto (fun n => ‖z n‖) atTop atTop)
    {u : ℂ} (hu : Tendsto (fun n => eval (z n) P) atTop (nhds u)) :
    Tendsto (fun n => ‖z n 0‖) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  by_contra hnot
  push Not at hnot
  have hex : ∀ N : ℕ, ∃ n ≥ N, ‖z n 0‖ < M := fun N => hnot N
  let seq : ℕ → ℕ := Nat.rec (Classical.choose (hex 0)) (fun _ prev => Classical.choose (hex (prev + 1)))
  have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun n => by
    have := (Classical.choose_spec (hex (seq n + 1))).1
    change seq n < Classical.choose (hex (seq n + 1))
    omega
  set M' := max M 0
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hseq_bd : ∀ n, ‖z (seq n) 0‖ ≤ M' := fun n => by
    cases n with
    | zero => exact (Classical.choose_spec (hex 0)).2.le.trans (le_max_left M 0)
    | succ k => exact (Classical.choose_spec (hex (seq k + 1))).2.le.trans (le_max_left M 0)
  set d := P.totalDegree
  have hd : 0 < d := hP.1
  set A₀ := P.coeff (Finsupp.single 1 d)
  have hA₀ : 0 < ‖A₀‖ := norm_pos_iff.mpr hP.2.2
  have hcoeff_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : ℂ), ‖x‖ ≤ M' → ∀ k < d,
      ‖(evalX x P).coeff k‖ ≤ B := by
    have hsingle : ∀ k : ℕ, ∃ B_k : ℝ, 0 ≤ B_k ∧ ∀ x : ℂ, ‖x‖ ≤ M' →
        ‖((toPolyY P).coeff k).eval x‖ ≤ B_k := by
      intro k
      set q := (toPolyY P).coeff k
      refine ⟨∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ * M' ^ j,
        Finset.sum_nonneg fun j _ => by positivity, fun x hx => ?_⟩
      rw [Polynomial.eval_eq_sum_range]
      calc ‖∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * x ^ j‖
          ≤ ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j * x ^ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ * ‖x‖ ^ j := by simp [norm_pow]
        _ ≤ ∑ j ∈ Finset.range (q.natDegree + 1), ‖q.coeff j‖ * M' ^ j := by gcongr with j _
    choose Bk hBk0 hBk using hsingle
    refine ⟨∑ k ∈ Finset.range d, Bk k, Finset.sum_nonneg fun k _ => hBk0 k, fun x hx k hk => ?_⟩
    rw [← map_toPolyY_evalX, Polynomial.coeff_map]
    exact (hBk k x hx).trans (Finset.single_le_sum (fun j _ => hBk0 j) (Finset.mem_range.mpr hk))
  obtain ⟨B, hB0, hB⟩ := hcoeff_bd
  have hy_inf : Tendsto (fun n => ‖z (seq n) 1‖) atTop atTop := by
    have hzs := hz.comp hseq_mono.tendsto_atTop
    rw [tendsto_atTop_atTop] at hzs ⊢
    intro R
    obtain ⟨N, hN⟩ := hzs (max (R + 1) (M' + 1))
    refine ⟨N, fun n hn => ?_⟩
    have hnorm : max (R + 1) (M' + 1) ≤ ‖z (seq n)‖ := hN n hn
    by_contra hlt
    push Not at hlt
    have hle_z : ‖z (seq n)‖ ≤ max M' R := by
      rw [pi_norm_le_iff_of_nonneg (le_trans hM0 (le_max_left _ _))]
      intro i; fin_cases i
      · exact (hseq_bd n).trans (le_max_left _ _)
      · exact hlt.le.trans (le_max_right _ _)
    have hbad : max (R + 1) (M' + 1) ≤ max M' R := hnorm.trans hle_z
    rcases le_total M' R with hMR | hRM
    · rw [max_eq_right hMR] at hbad
      have := (le_max_left (R + 1) (M' + 1)).trans hbad
      linarith
    · rw [max_eq_left hRM] at hbad
      have := (le_max_right (R + 1) (M' + 1)).trans hbad
      linarith
  have hu_sub : Tendsto (fun n => ‖eval (z (seq n)) P‖) atTop (nhds ‖u‖) :=
    (hu.comp hseq_mono.tendsto_atTop).norm
  have hP_inf : Tendsto (fun n => ‖eval (z (seq n)) P‖) atTop atTop := by
    rw [tendsto_atTop_atTop] at hy_inf ⊢
    intro R
    let Y₀ := max 1 (max (2 * (d : ℝ) * B / ‖A₀‖ + 1) (2 * max R 0 / ‖A₀‖ + 1))
    obtain ⟨N, hN⟩ := hy_inf Y₀
    refine ⟨N, fun n hn => ?_⟩
    set x := z (seq n) 0
    set y := z (seq n) 1
    have hy : Y₀ ≤ ‖y‖ := hN n hn
    have hy1 : 1 ≤ ‖y‖ := (le_max_left _ _).trans hy
    have hyB : 2 * (d : ℝ) * B / ‖A₀‖ + 1 ≤ ‖y‖ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hy
    have hyR : 2 * max R 0 / ‖A₀‖ + 1 ≤ ‖y‖ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hy
    have heval : eval (z (seq n)) P = (evalX x P).eval y := by
      rw [evalX_eval]
      have hz_eq : z (seq n) = ![x, y] := by funext i; fin_cases i <;> rfl
      rw [hz_eq]
    rw [heval]
    have hdeg_eq : (evalX x P).natDegree = d := by
      simpa using (evalX_natDegree_eq P hP x 0).1
    rw [Polynomial.eval_eq_sum_range, hdeg_eq, Finset.sum_range_succ]
    have hlead : (evalX x P).coeff d = A₀ := by
      have h := (evalX_natDegree_eq P hP x 0).2
      simp only [map_zero, sub_zero, Polynomial.leadingCoeff, hdeg_eq] at h
      exact h
    rw [hlead]
    have hlow : ‖∑ k ∈ Finset.range d, (evalX x P).coeff k * y ^ k‖ ≤ (d : ℝ) * B * ‖y‖ ^ (d - 1) := by
      calc ‖∑ k ∈ Finset.range d, (evalX x P).coeff k * y ^ k‖
          ≤ ∑ k ∈ Finset.range d, ‖(evalX x P).coeff k * y ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range d, ‖(evalX x P).coeff k‖ * ‖y‖ ^ k := by simp [norm_pow]
        _ ≤ ∑ k ∈ Finset.range d, B * ‖y‖ ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkd : k < d := Finset.mem_range.mp hk
            exact mul_le_mul (hB x (hseq_bd n) k hkd)
              (pow_le_pow_right₀ hy1 (by omega)) (by positivity) hB0
        _ = (d : ℝ) * B * ‖y‖ ^ (d - 1) := by simp [mul_assoc]
    have hpow : ‖y‖ ^ d = ‖y‖ ^ (d - 1) * ‖y‖ := by
      conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ]
    have h1 : ‖A₀‖ * ‖y‖ ^ d - (d : ℝ) * B * ‖y‖ ^ (d - 1) ≤
        ‖(∑ k ∈ Finset.range d, (evalX x P).coeff k * y ^ k) + A₀ * y ^ d‖ := by
      have htri := norm_sub_norm_le (A₀ * y ^ d) (-(∑ k ∈ Finset.range d, (evalX x P).coeff k * y ^ k))
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_mul, norm_pow] at htri
      linarith
    have h2 : (d : ℝ) * B ≤ (‖A₀‖ / 2) * ‖y‖ := by
      have hdiv := (div_le_iff₀ hA₀).mp (by linarith : 2 * (d : ℝ) * B / ‖A₀‖ ≤ ‖y‖)
      linarith
    have h3 : (‖A₀‖ / 2) * ‖y‖ ^ d ≤ ‖A₀‖ * ‖y‖ ^ d - (d : ℝ) * B * ‖y‖ ^ (d - 1) := by
      rw [hpow]
      have hyn : 0 ≤ ‖y‖ ^ (d - 1) := by positivity
      nlinarith
    have h4 : R ≤ (‖A₀‖ / 2) * ‖y‖ ^ d := by
      have hy_ge : ‖y‖ ≤ ‖y‖ ^ d := le_self_pow₀ hy1 (by omega)
      have hdiv := (div_le_iff₀ hA₀).mp (by linarith : 2 * max R 0 / ‖A₀‖ ≤ ‖y‖)
      have hRle : R ≤ max R 0 := le_max_left _ _
      nlinarith
    linarith
  exact not_tendsto_atTop_of_tendsto_nhds hu_sub hP_inf

lemma escapes_iff_leadingCoeff_eq_zero {P Q : A} (hP : MonicBoth P) (hQ : MonicBoth Q)
    (hJ : IsUnit (J P Q)) (w : Plane) :
    escapes ![P, Q] w ↔ eval w (resPoly P Q).leadingCoeff = 0 := by
  set R := resPoly P Q
  set N := R.natDegree
  have hRne : R ≠ 0 := by
    intro h0
    have := resPoly_map_eval_ne_zero hP hQ hJ w
    rw [show resPoly P Q = 0 from h0, Polynomial.map_zero] at this
    exact this rfl
  have hLCne : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hRne
  constructor
  · rintro ⟨z, hz, hw⟩
    have hx_inf : Tendsto (fun n => ‖z n 0‖) atTop atTop := by
      have hPu : Tendsto (fun n => eval (z n) P) atTop (nhds (w 0)) :=
        (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hw
      exact x_tendsto_atTop_of_escape hP hz hPu
    have hzero : ∀ n, ((R.map (eval (Ev ![P, Q] (z n)))).eval (z n 0)) = 0 := fun n =>
      (resPoly_eval_eq_zero_iff hP hQ (Ev ![P, Q] (z n)) (z n 0)).mpr
        ⟨z n 1, by simp [Ev, show ![z n 0, z n 1] = z n from by funext i; fin_cases i <;> rfl],
                by simp [Ev, show ![z n 0, z n 1] = z n from by funext i; fin_cases i <;> rfl]⟩
    have heq_ev : ∀ᶠ n in atTop,
        eval (Ev ![P, Q] (z n)) (R.coeff N) =
        - ∑ k ∈ Finset.range N, eval (Ev ![P, Q] (z n)) (R.coeff k) * ((z n 0)⁻¹) ^ (N - k) := by
      filter_upwards [hx_inf.eventually_gt_atTop 0] with n hn
      have hxn : z n 0 ≠ 0 := norm_pos_iff.mp hn
      have hsum : ∑ k ∈ Finset.range (N + 1),
          eval (Ev ![P, Q] (z n)) (R.coeff k) * (z n 0) ^ k = 0 := by
        have h1 := hzero n
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self N))] at h1
        simpa [Polynomial.coeff_map] using h1
      rw [Finset.sum_range_succ] at hsum
      have hdiv := congrArg (· * ((z n 0)⁻¹) ^ N) hsum
      simp only [zero_mul, add_mul, Finset.sum_mul] at hdiv
      have hlast : eval (Ev ![P, Q] (z n)) (R.coeff N) * (z n 0) ^ N * (z n 0)⁻¹ ^ N =
          eval (Ev ![P, Q] (z n)) (R.coeff N) := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hxn, one_pow, mul_one]
      rw [hlast] at hdiv
      have hterm : ∀ k ∈ Finset.range N,
          eval (Ev ![P, Q] (z n)) (R.coeff k) * (z n 0) ^ k * (z n 0)⁻¹ ^ N =
          eval (Ev ![P, Q] (z n)) (R.coeff k) * (z n 0)⁻¹ ^ (N - k) := by
        intro k hk
        have hlt : k < N := Finset.mem_range.mp hk
        have hpow : (z n 0) ^ k * (z n 0)⁻¹ ^ N = (z n 0)⁻¹ ^ (N - k) := by
          have hN : N = k + (N - k) := by omega
          conv_lhs => rw [hN]
          rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hxn, one_pow, one_mul]
        rw [mul_assoc, hpow]
      rw [Finset.sum_congr rfl hterm] at hdiv
      exact eq_neg_of_add_eq_zero_right hdiv
    have hinv0 : Tendsto (fun n => (z n 0)⁻¹) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hx_inf)
    have hrhs0 : Tendsto (fun n =>
        - ∑ k ∈ Finset.range N, eval (Ev ![P, Q] (z n)) (R.coeff k) * ((z n 0)⁻¹) ^ (N - k))
        atTop (nhds 0) := by
      have hsum0 : Tendsto (fun n =>
          ∑ k ∈ Finset.range N, eval (Ev ![P, Q] (z n)) (R.coeff k) * ((z n 0)⁻¹) ^ (N - k))
          atTop (nhds 0) := by
        refine tendsto_finset_sum_zero (Finset.range N) _ fun k hk => ?_
        have hlt : k < N := Finset.mem_range.mp hk
        have hc : Tendsto (fun n => eval (Ev ![P, Q] (z n)) (R.coeff k)) atTop (nhds (eval w (R.coeff k))) :=
          (continuous_eval_poly (R.coeff k)).continuousAt.tendsto.comp hw
        have hp : Tendsto (fun n => ((z n 0)⁻¹) ^ (N - k)) atTop (nhds 0) := by
          simpa [zero_pow (by omega : N - k ≠ 0)] using hinv0.pow (N - k)
        simpa using hc.mul hp
      simpa using hsum0.neg
    have hlhs : Tendsto (fun n => eval (Ev ![P, Q] (z n)) (R.coeff N)) atTop (nhds (eval w (R.coeff N))) :=
      (continuous_eval_poly (R.coeff N)).continuousAt.tendsto.comp hw
    exact tendsto_nhds_unique hlhs (hrhs0.congr' (heq_ev.mono fun n hn => hn.symm))
  · intro hLC0
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      have hRC : R = Polynomial.C R.leadingCoeff := by
        have hR0 : R.natDegree = 0 := hN0
        rw [Polynomial.leadingCoeff, hR0]
        exact Polynomial.eq_C_of_natDegree_eq_zero hR0
      have hmap0 : R.map (eval w) = 0 := by
        rw [hRC, Polynomial.map_C, hLC0, map_zero]
      exact resPoly_map_eval_ne_zero hP hQ hJ w hmap0
    have hv_ex : ∃ v : Plane, eval v R.leadingCoeff ≠ 0 := by
      by_contra h
      push Not at h
      exact hLCne (MvPolynomial.funext fun x => by simp [h x])
    obtain ⟨v, hv⟩ := hv_ex
    let seg : ℂ → Plane := fun t i => w i + t * (v i - w i)
    let g : Polynomial ℂ := eval₂Hom Polynomial.C (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (v i - w i)) R.leadingCoeff
    have hg_eval : ∀ t : ℂ, g.eval t = eval (seg t) R.leadingCoeff := by
      intro t
      change Polynomial.evalRingHom t (eval₂ Polynomial.C _ R.leadingCoeff) = _
      rw [MvPolynomial.hom_eval₂]
      have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext c; simp
      rw [hC]
      change eval _ _ = eval _ _
      congr 2; funext i; simp [seg]
    have hg_ne : g ≠ 0 := fun h0 => hv (by
      have := hg_eval 1
      rw [h0, Polynomial.eval_zero] at this
      simpa [seg] using this.symm)
    have hfin : {t : ℂ | g.eval t = 0}.Finite := g.roots.toFinset.finite_toSet.subset (fun t ht =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg_ne).mpr ht))
    have hM₀ : ∃ M₀ : ℕ, ∀ n : ℕ, g.eval ((n + M₀ + 1 : ℂ)⁻¹) ≠ 0 := by
      have hpre : {k : ℕ | g.eval ((k + 1 : ℂ)⁻¹) = 0}.Finite := by
        apply hfin.preimage
        intro a _ b _ hab
        have h1 : (a + 1 : ℂ) = (b + 1 : ℂ) := inv_injective hab
        exact_mod_cast add_right_cancel h1
      obtain ⟨M₀, hM₀⟩ := hpre.bddAbove
      refine ⟨M₀ + 1, fun n hn => ?_⟩
      have hmem : n + (M₀ + 1) ∈ {k : ℕ | g.eval ((k + 1 : ℂ)⁻¹) = 0} := by
        simpa [add_assoc] using hn
      have hle : n + (M₀ + 1) ≤ M₀ := hM₀ hmem
      omega
    obtain ⟨M₀, hM₀⟩ := hM₀
    let wn : ℕ → Plane := fun n => seg ((n + M₀ + 1 : ℂ)⁻¹)
    have hwn_tendsto : Tendsto wn atTop (nhds w) := by
      rw [tendsto_pi_nhds]
      intro i
      have hinv : Tendsto (fun n : ℕ => ((n : ℂ) + (M₀ : ℂ) + 1)⁻¹) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnat : Tendsto (fun n : ℕ => ‖(n : ℂ) + (M₀ : ℂ) + 1‖) atTop atTop := by
          have : ∀ n : ℕ, (n : ℝ) ≤ ‖(n : ℂ) + (M₀ : ℂ) + 1‖ := fun n => by
            have hre : ((n : ℂ) + (M₀ : ℂ) + 1).re = (n : ℝ) + (M₀ : ℝ) + 1 := by simp
            calc (n : ℝ) ≤ (n : ℝ) + (M₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M₀]
              _ = ((n : ℂ) + (M₀ : ℂ) + 1).re := hre.symm
              _ ≤ ‖(n : ℂ) + (M₀ : ℂ) + 1‖ := Complex.re_le_norm _
          exact tendsto_atTop_mono this tendsto_natCast_atTop_atTop
        simpa only [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hnat
      simpa [wn, seg] using tendsto_const_nhds.add (hinv.mul tendsto_const_nhds)
    have hwn_lc : ∀ n, eval (wn n) R.leadingCoeff ≠ 0 := fun n => by
      rw [← hg_eval]; exact hM₀ n
    have hroot_ex : ∀ n : ℕ, ∃ xn : ℂ,
        (R.map (eval (wn n))).eval xn = 0 ∧
        ∀ α ∈ (R.map (eval (wn n))).roots, ‖α‖ ≤ ‖xn‖ := by
      intro n
      set rn := R.map (eval (wn n))
      have hrn_deg : rn.natDegree = N := by
        apply le_antisymm Polynomial.natDegree_map_le
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map]
        exact hwn_lc n
      have hsp : rn.Splits := IsAlgClosed.splits rn
      have hcard : rn.roots.card = N := by rw [← hrn_deg, hsp.natDegree_eq_card_roots]
      have hne : rn.roots.toFinset.Nonempty := by
        rw [Multiset.toFinset_nonempty]
        intro hemp; rw [hemp, Multiset.card_zero] at hcard; omega
      obtain ⟨xn, hxn_mem, hxn_max⟩ := Finset.exists_max_image rn.roots.toFinset (fun α => ‖α‖) hne
      have hrn_ne : rn ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hrn_deg; omega
      refine ⟨xn, (Polynomial.mem_roots hrn_ne).mp (Multiset.mem_toFinset.mp hxn_mem), fun α hα => ?_⟩
      exact hxn_max α (Multiset.mem_toFinset.mpr hα)
    choose xn hxn_root hxn_max using hroot_ex
    choose yn hynP hynQ using fun n => (resPoly_eval_eq_zero_iff hP hQ (wn n) (xn n)).mp (hxn_root n)
    let zn : ℕ → Plane := fun n => ![xn n, yn n]
    have hzn_ev : ∀ n, Ev ![P, Q] (zn n) = wn n := fun n => by
      funext i; fin_cases i
      · exact hynP n
      · exact hynQ n
    have hxn_inf : Tendsto (fun n => ‖xn n‖) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      by_contra hnot
      push Not at hnot
      let seq : ℕ → ℕ := Nat.rec (Classical.choose (hnot 0)) (fun _ prev => Classical.choose (hnot (prev + 1)))
      have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun k => by
        have := (Classical.choose_spec (hnot (seq k + 1))).1
        change seq k < Classical.choose (hnot (seq k + 1))
        omega
      have hseq_bd : ∀ k, ‖xn (seq k)‖ ≤ max B 0 := fun k => by
        cases k with
        | zero => exact (Classical.choose_spec (hnot 0)).2.le.trans (le_max_left B 0)
        | succ m => exact (Classical.choose_spec (hnot (seq m + 1))).2.le.trans (le_max_left B 0)
      have hmap0 : R.map (eval w) = 0 := by
        ext j
        rw [Polynomial.coeff_map, Polynomial.coeff_zero]
        have hlhs : Tendsto (fun k => ‖eval (wn (seq k)) (R.coeff j)‖) atTop (nhds ‖eval w (R.coeff j)‖) :=
          ((continuous_eval_poly (R.coeff j)).continuousAt.tendsto.comp
            (hwn_tendsto.comp hseq_mono.tendsto_atTop)).norm
        have hlc0 : Tendsto (fun k => ‖eval (wn (seq k)) R.leadingCoeff‖ * (1 + max B 0) ^ N) atTop (nhds 0) := by
          have h1 : Tendsto (fun k => ‖eval (wn (seq k)) R.leadingCoeff‖) atTop (nhds ‖eval w R.leadingCoeff‖) :=
            ((continuous_eval_poly R.leadingCoeff).continuousAt.tendsto.comp
              (hwn_tendsto.comp hseq_mono.tendsto_atTop)).norm
          rw [hLC0, norm_zero] at h1
          simpa using h1.mul tendsto_const_nhds
        have hle : ∀ k, ‖eval (wn (seq k)) (R.coeff j)‖ ≤
            ‖eval (wn (seq k)) R.leadingCoeff‖ * (1 + max B 0) ^ N := by
          intro k
          set rk := R.map (eval (wn (seq k)))
          have hrk_deg : rk.natDegree = N := by
            apply le_antisymm Polynomial.natDegree_map_le
            apply Polynomial.le_natDegree_of_ne_zero
            rw [Polynomial.coeff_map]; exact hwn_lc (seq k)
          have hrk_lc : rk.leadingCoeff = eval (wn (seq k)) R.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hrk_deg, Polynomial.coeff_map]; rfl
          have hbd := norm_coeff_le_of_splits_bound rk (max B 0) (le_max_right _ _)
            (fun α hα => (hxn_max (seq k) α hα).trans (hseq_bd k)) j
          simpa [rk, Polynomial.coeff_map, hrk_deg, hrk_lc] using hbd
        have h0 : ‖eval w (R.coeff j)‖ ≤ 0 := le_of_tendsto_of_tendsto' hlhs hlc0 hle
        exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
      exact resPoly_map_eval_ne_zero hP hQ hJ w hmap0
    refine ⟨zn, ?_, by simpa [hzn_ev] using hwn_tendsto⟩
    exact tendsto_atTop_mono (fun n => by
      have : ‖xn n‖ = ‖zn n 0‖ := rfl
      rw [this]; exact norm_le_pi_norm (zn n) 0) hxn_inf

/-! ### Non-unit leading coefficient via proper bijection and Vieta polynomial inverse -/

private lemma poly_inv_coord_of_bijective {P Q : A} (hP : MonicBoth P) (hQ : MonicBoth Q)
    (hJ : IsUnit (J P Q)) (hbij : Function.Bijective (Ev ![P, Q]))
    (hunit : IsUnit (resPoly P Q).leadingCoeff) :
    ∃ G₀ : A, ∀ z : Plane, eval (Ev ![P, Q] z) G₀ = z 0 := by
  set R := resPoly P Q
  set N := R.natDegree
  obtain ⟨c, hc, hRC⟩ := isUnit_iff_eq_C_of_isReduced.mp hunit
  have hc0 : c ≠ 0 := hc.ne_zero
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    have hRconst : R = Polynomial.C (MvPolynomial.C c) := by
      have hR0 : R.natDegree = 0 := hN0
      rw [← hRC, Polynomial.leadingCoeff, hR0]
      exact Polynomial.eq_C_of_natDegree_eq_zero hR0
    have h00 : ![(0 : ℂ), 0] = (0 : Plane) := by funext i; fin_cases i <;> rfl
    have hzero := (resPoly_eval_eq_zero_iff hP hQ (Ev ![P, Q] 0) 0).mpr
      ⟨0, by simp [Ev, h00], by simp [Ev, h00]⟩
    change ((R.map (eval (Ev ![P, Q] 0))).eval 0) = 0 at hzero
    rw [hRconst, Polynomial.map_C, eval_C, Polynomial.eval_C] at hzero
    exact hc0 hzero
  let G₀ : A := MvPolynomial.C (-(N : ℂ)⁻¹ * c⁻¹) * R.coeff (N - 1)
  refine ⟨G₀, fun z => ?_⟩
  set w := Ev ![P, Q] z
  set rw_ := R.map (eval w)
  have hrw_deg : rw_.natDegree = N := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map, show R.coeff N = R.leadingCoeff from rfl, hRC, eval_C]
    exact hc0
  have hrw_lc : rw_.leadingCoeff = c := by
    rw [Polynomial.leadingCoeff, hrw_deg, Polynomial.coeff_map,
      show R.coeff N = R.leadingCoeff from rfl, hRC, eval_C]
  have hrw_ne : rw_ ≠ 0 := fun h => by rw [h, Polynomial.leadingCoeff_zero] at hrw_lc; exact hc0 hrw_lc.symm
  have hsp : rw_.Splits := IsAlgClosed.splits rw_
  have hroots_eq : ∀ α ∈ rw_.roots, α = z 0 := by
    intro α hα
    have h0 := (Polynomial.mem_roots hrw_ne).mp hα
    obtain ⟨y, hyP, hyQ⟩ := (resPoly_eval_eq_zero_iff hP hQ w α).mp h0
    have hev : Ev ![P, Q] ![α, y] = Ev ![P, Q] z := by
      funext i; fin_cases i
      · exact hyP
      · exact hyQ
    have heqz := hbij.1 hev
    exact congrFun heqz 0
  have hmult : rw_.roots = Multiset.replicate N (z 0) := by
    apply Multiset.eq_replicate.mpr
    exact ⟨by rw [← hrw_deg, hsp.natDegree_eq_card_roots], hroots_eq⟩
  have hrw_form : rw_ = Polynomial.C c * (Polynomial.X - Polynomial.C (z 0)) ^ N := by
    rw [hsp.eq_prod_roots, hrw_lc, hmult, Multiset.map_replicate, Multiset.prod_replicate]
  have hcoeff_sub1 : rw_.coeff (N - 1) = -(N : ℂ) * c * z 0 := by
    rw [hrw_form, Polynomial.coeff_C_mul]
    have hpow : ((Polynomial.X - Polynomial.C (z 0)) ^ N).coeff (N - 1) = -(N : ℂ) * z 0 := by
      clear hrw_form hrw_deg hrw_lc hrw_ne hsp hroots_eq hmult
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
      rw [hm, Nat.succ_sub_one]
      clear hm
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
        have hmon : ((Polynomial.X - Polynomial.C (z 0)) ^ (k + 1)).Monic :=
          (Polynomial.monic_X_sub_C _).pow _
        have hdeg : ((Polynomial.X - Polynomial.C (z 0)) ^ (k + 1)).natDegree = k + 1 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hlead : ((Polynomial.X - Polynomial.C (z 0)) ^ (k + 1)).coeff (k + 1) = 1 := by
          simpa [hdeg] using hmon.coeff_natDegree
        rw [ih, hlead]
        push_cast; ring
    rw [hpow]; ring
  have hRcoeff : eval w (R.coeff (N - 1)) = -(N : ℂ) * c * z 0 := by
    rw [← Polynomial.coeff_map]; exact hcoeff_sub1
  simp only [G₀, map_mul, eval_C, hRcoeff]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  field_simp

lemma exists_root_of_not_isUnit {L : A} (hne : L ≠ 0) (hnu : ¬ IsUnit L) :
    ∃ w : Plane, eval w L = 0 := by
  have hdeg_pos : 0 < L.totalDegree := by
    by_contra hd0
    have h0 : L.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hnu
    rw [h0]
    have hc0 : L.coeff 0 ≠ 0 := fun hc => hne (by rw [h0, hc, map_zero])
    exact hc0.isUnit.map MvPolynomial.C
  by_cases h1 : (toPolyY L).natDegree > 0
  · set lc := (toPolyY L).leadingCoeff
    have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at h1; omega)
    have hfin : {u : ℂ | lc.eval u = 0}.Finite := lc.roots.toFinset.finite_toSet.subset (fun u hu =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlc_ne).mpr hu))
    obtain ⟨u₀, hu₀⟩ := (Set.Infinite.sdiff Set.infinite_univ hfin).nonempty
    have hu₀' : lc.eval u₀ ≠ 0 := hu₀.2
    have hdeg_u : (evalX u₀ L).natDegree = (toPolyY L).natDegree := by
      rw [← map_toPolyY_evalX]
      apply le_antisymm Polynomial.natDegree_map_le
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map]; exact hu₀'
    obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_root (evalX u₀ L) (by
      rw [Polynomial.degree_eq_natDegree (fun h => by rw [h, Polynomial.natDegree_zero] at hdeg_u; omega)]
      exact_mod_cast (show (evalX u₀ L).natDegree ≠ 0 by omega))
    exact ⟨![u₀, v₀], by rw [← evalX_eval]; exact hv₀⟩
  · have h0 : (toPolyY L).natDegree = 0 := by omega
    set q := (toPolyY L).coeff 0
    have hL_eq : toPolyY L = Polynomial.C q := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hq_deg : 0 < q.natDegree := by
      by_contra hqd
      have hq0 : q.natDegree = 0 := by omega
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
      have hLC : L = C (q.coeff 0) := by
        have := congrArg fromPolyY hL_eq
        rw [fromPolyY_toPolyY, hqC] at this
        simpa [fromPolyY] using this
      rw [hLC, totalDegree_C] at hdeg_pos; omega
    obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root q (by
      rw [Polynomial.degree_eq_natDegree (fun h => by rw [h, Polynomial.natDegree_zero] at hq_deg; omega)]
      exact_mod_cast hq_deg.ne')
    refine ⟨![u₀, 0], ?_⟩
    rw [← evalX_eval, ← map_toPolyY_evalX, hL_eq, Polynomial.map_C, Polynomial.eval_C]
    exact hu₀

lemma not_isUnit_leadingCoeff {P Q : A} (hP : MonicBoth P) (hQ : MonicBoth Q)
    (hJ : IsUnit (J P Q)) (hninv : ¬ Inv ![P, Q]) :
    ¬ IsUnit (resPoly P Q).leadingCoeff := by
  intro hunit
  have hnoesc : ∀ w, ¬ escapes ![P, Q] w := by
    intro w hesc
    have h0 := (escapes_iff_leadingCoeff_eq_zero hP hQ hJ w).mp hesc
    exact (hunit.map (eval w)).ne_zero h0
  have hloc := isLocalHomeomorph_ev ![P, Q] hJ
  have hprop : IsProperMap (Ev ![P, Q]) := by
    by_contra hnp
    obtain ⟨w, z, hz, hw⟩ := PlanarEscapeToInfinity.EscapeProof.escape_of_not_proper
      (Ev ![P, Q]) hloc.continuous hnp
    exact hnoesc w ⟨z, hz, hw⟩
  have hbij := bijective_of_proper_keller ![P, Q] hJ hprop
  obtain ⟨G₀, hG₀⟩ := poly_inv_coord_of_bijective hP hQ hJ hbij hunit
  let S : Fin 2 → A := ![X 1, X 0]
  let P' := bind₁ S P
  let Q' := bind₁ S Q
  have hP'_top := coeff_top_linear_subst P 0 1 1 0
  have hQ'_top := coeff_top_linear_subst Q 0 1 1 0
  have hS_eq : S = ![C 0 * X 0 + C 1 * X 1, C 1 * X 0 + C 0 * X 1] := by
    funext i; fin_cases i <;> simp [S]
  rw [← hS_eq] at hP'_top hQ'_top
  have hev01 : ∀ R : A, R.coeff (Finsupp.single 1 R.totalDegree) ≠ 0 →
      eval ![0, 1] (homogeneousComponent R.totalDegree R) = R.coeff (Finsupp.single 1 R.totalDegree) := by
    intro R hR
    rw [homogeneousComponent_apply, map_sum]
    rw [Finset.sum_eq_single (Finsupp.single 1 R.totalDegree)]
    · simp [eval_monomial, Finsupp.prod_single_index]
    · intro e he hne
      rw [Finset.mem_filter] at he
      have hdeg : e 0 + e 1 = R.totalDegree := by
        rw [← exp_degree_eq]; exact he.2
      by_cases h0 : e 0 = 0
      · exfalso; apply hne; ext i; fin_cases i <;> simp [h0]; omega
      · simp [eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, zero_pow h0]
    · intro hnot
      exfalso; exact hnot (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hR, by simp⟩)
  have hev10 : ∀ R : A, R.coeff (Finsupp.single 0 R.totalDegree) ≠ 0 →
      eval ![1, 0] (homogeneousComponent R.totalDegree R) = R.coeff (Finsupp.single 0 R.totalDegree) := by
    intro R hR
    rw [homogeneousComponent_apply, map_sum]
    rw [Finset.sum_eq_single (Finsupp.single 0 R.totalDegree)]
    · simp [eval_monomial, Finsupp.prod_single_index]
    · intro e he hne
      rw [Finset.mem_filter] at he
      have hdeg : e 0 + e 1 = R.totalDegree := by
        rw [← exp_degree_eq]; exact he.2
      by_cases h1e : e 1 = 0
      · exfalso; apply hne; ext i; fin_cases i <;> simp [h1e]; omega
      · simp [eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, zero_pow h1e]
    · intro hnot
      exfalso; exact hnot (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hR, by simp⟩)
  have hP'deg : P'.totalDegree = P.totalDegree := by
    apply le_antisymm hP'_top.2.2
    have hmem : Finsupp.single 0 P.totalDegree ∈ P'.support := by
      rw [mem_support_iff, hP'_top.1, hev01 P hP.2.2]; exact hP.2.2
    simpa using le_totalDegree hmem
  have hQ'deg : Q'.totalDegree = Q.totalDegree := by
    apply le_antisymm hQ'_top.2.2
    have hmem : Finsupp.single 0 Q.totalDegree ∈ Q'.support := by
      rw [mem_support_iff, hQ'_top.1, hev01 Q hQ.2.2]; exact hQ.2.2
    simpa using le_totalDegree hmem
  have hP'_mb : MonicBoth P' :=
    ⟨hP'deg ▸ hP.1, by rw [hP'deg, hP'_top.1, hev01 P hP.2.2]; exact hP.2.2,
     by rw [hP'deg, hP'_top.2.1, hev10 P hP.2.1]; exact hP.2.1⟩
  have hQ'_mb : MonicBoth Q' :=
    ⟨hQ'deg ▸ hQ.1, by rw [hQ'deg, hQ'_top.1, hev01 Q hQ.2.2]; exact hQ.2.2,
     by rw [hQ'deg, hQ'_top.2.1, hev10 Q hQ.2.1]; exact hQ.2.1⟩
  have hJ' : IsUnit (J P' Q') := by
    rw [J_bind₁]
    have hJS : J (S 0) (S 1) = -1 := by simp [J, S]
    rw [hJS]
    exact (hJ.map (bind₁ S)).mul isUnit_one.neg
  have hEvS_inner : ∀ z : Plane, Ev S z = ![z 1, z 0] := fun z => by
    funext j; fin_cases j <;> simp [Ev, S]
  have hEvS_eq : ∀ z : Plane, Ev ![P', Q'] z = Ev ![P, Q] ![z 1, z 0] := fun z => by
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Ev, Matrix.cons_val_zero, P', eval_bind₁_eq, hEvS_inner]
    · simp only [Fin.mk_one, Fin.isValue, Ev, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Q', eval_bind₁_eq, hEvS_inner]
  have hbij' : Function.Bijective (Ev ![P', Q']) := by
    have hswap : Function.Bijective (fun z : Plane => ![z 1, z 0]) := by
      refine ⟨fun a b hab => ?_, fun b => ⟨![b 1, b 0], ?_⟩⟩
      · funext i; fin_cases i
        · exact congrFun hab 1
        · exact congrFun hab 0
      · funext i; fin_cases i <;> rfl
    have heq : Ev ![P', Q'] = Ev ![P, Q] ∘ (fun z : Plane => ![z 1, z 0]) := funext hEvS_eq
    rw [heq]; exact hbij.comp hswap
  have hnoesc' : ∀ w, ¬ escapes ![P', Q'] w := by
    intro w ⟨z, hz, hw⟩
    apply hnoesc w
    refine ⟨fun n => ![z n 1, z n 0], ?_, by simpa [hEvS_eq] using hw⟩
    have hnorm : ∀ z : Plane, ‖![z 1, z 0]‖ = ‖z‖ := fun z => by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
        intro i; fin_cases i
        · exact norm_le_pi_norm z 1
        · exact norm_le_pi_norm z 0
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i; fin_cases i
        · exact norm_le_pi_norm (![z 1, z 0] : Plane) 1
        · exact norm_le_pi_norm (![z 1, z 0] : Plane) 0
    simpa [hnorm] using hz
  have hunit' : IsUnit (resPoly P' Q').leadingCoeff := by
    by_contra hnu
    have hne' : (resPoly P' Q').leadingCoeff ≠ 0 := by
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro h0
      have := resPoly_map_eval_ne_zero hP'_mb hQ'_mb hJ' 0
      rw [h0, Polynomial.map_zero] at this; exact this rfl
    obtain ⟨w, hw⟩ := exists_root_of_not_isUnit hne' hnu
    exact hnoesc' w ((escapes_iff_leadingCoeff_eq_zero hP'_mb hQ'_mb hJ' w).mpr hw)
  obtain ⟨G₁, hG₁⟩ := poly_inv_coord_of_bijective hP'_mb hQ'_mb hJ' hbij' hunit'
  have hG₁' : ∀ z : Plane, eval (Ev ![P, Q] z) G₁ = z 1 := fun z => by
    have h := hG₁ ![z 1, z 0]
    rw [hEvS_eq] at h
    have hss : ![((![z 1, z 0] : Plane) 1), ((![z 1, z 0] : Plane) 0)] = z := by
      funext i; fin_cases i <;> rfl
    rw [hss] at h
    exact h
  apply hninv
  let G : Fin 2 → A := ![G₀, G₁]
  refine ⟨G, ?_, ?_⟩
  · funext i
    apply MvPolynomial.funext
    intro z
    rw [eval_bind₁_eq, eval_X]
    fin_cases i
    · exact hG₀ z
    · exact hG₁' z
  · funext i
    apply MvPolynomial.funext
    intro w
    rw [eval_bind₁_eq, eval_X]
    obtain ⟨z, rfl⟩ := hbij.2 w
    have hGz : Ev G (Ev ![P, Q] z) = z := by
      funext j; fin_cases j
      · exact hG₀ z
      · exact hG₁' z
    rw [hGz]; rfl

/-! ### Factorization into nonempty finite set of irreducibles -/

private lemma dedup_associated (s : Finset A) :
    ∃ t : Finset A, (∀ H ∈ t, H ∈ s) ∧
      (∀ H ∈ s, ∃ H' ∈ t, Associated H H') ∧
      (∀ H ∈ t, ∀ H' ∈ t, H ≠ H' → ¬ Associated H H') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨t, hsub, hcov, hpair⟩ := ih
    by_cases hex : ∃ H' ∈ t, Associated a H'
    · refine ⟨t, fun H hH => Finset.mem_insert_of_mem (hsub H hH), fun H hH => ?_, hpair⟩
      rcases Finset.mem_insert.mp hH with rfl | hs
      · exact hex
      · exact hcov H hs
    · refine ⟨insert a t, fun H hH => ?_, fun H hH => ?_, fun H hH H' hH' hne => ?_⟩
      · rcases Finset.mem_insert.mp hH with hHa | ht
        · rw [hHa]; exact Finset.mem_insert_self a s
        · exact Finset.mem_insert_of_mem (hsub H ht)
      · rcases Finset.mem_insert.mp hH with hHa | hs
        · rw [hHa]; exact ⟨a, Finset.mem_insert_self a t, Associated.refl a⟩
        · obtain ⟨H', hH't, hass⟩ := hcov H hs
          exact ⟨H', Finset.mem_insert_of_mem hH't, hass⟩
      · rcases Finset.mem_insert.mp hH with hHa | ht <;>
        rcases Finset.mem_insert.mp hH' with hH'a | ht'
        · exact absurd (hHa.trans hH'a.symm) hne
        · rw [hHa]; exact fun hass => hex ⟨H', ht', hass⟩
        · rw [hH'a]; exact fun hass => hex ⟨H, ht, hass.symm⟩
        · exact hpair H ht H' ht' hne

lemma escapes_eq_irreducible_finset {P Q : A} (hP : MonicBoth P) (hQ : MonicBoth Q)
    (hJ : IsUnit (J P Q)) (hninv : ¬ Inv ![P, Q]) :
    ∃ C : Finset A, C.Nonempty ∧
      (∀ w, escapes ![P, Q] w ↔ ∃ H ∈ C, eval w H = 0) ∧
      (∀ H ∈ C, Irreducible H) ∧
      (∀ H ∈ C, ∀ H' ∈ C, H ≠ H' → ¬ Associated H H') := by
  classical
  set R₀ := (resPoly P Q).leadingCoeff
  have hR₀_ne : R₀ ≠ 0 := by
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro h0
    have := resPoly_map_eval_ne_zero hP hQ hJ 0
    rw [h0, Polynomial.map_zero] at this; exact this rfl
  have hR₀_nu : ¬ IsUnit R₀ := not_isUnit_leadingCoeff hP hQ hJ hninv
  set facs := UniqueFactorizationMonoid.factors R₀
  have hfacs_irr : ∀ H ∈ facs, Irreducible H := fun H hH =>
    UniqueFactorizationMonoid.irreducible_of_factor H hH
  have hfacs_prod : Associated facs.prod R₀ :=
    UniqueFactorizationMonoid.factors_prod hR₀_ne
  obtain ⟨u, hu⟩ := hfacs_prod
  set C₀ := facs.toFinset
  have hC₀_ne : C₀.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro hemp
    rw [hemp, Multiset.prod_zero, one_mul] at hu
    exact hR₀_nu (hu ▸ u.isUnit)
  obtain ⟨C, hsub, hcov, hpair⟩ := dedup_associated C₀
  have hC_ne : C.Nonempty := by
    obtain ⟨H, hH⟩ := hC₀_ne
    obtain ⟨H', hH', _⟩ := hcov H hH
    exact ⟨H', hH'⟩
  have hev_C₀ : ∀ w, escapes ![P, Q] w ↔ ∃ H ∈ C₀, eval w H = 0 := by
    intro w
    rw [escapes_iff_leadingCoeff_eq_zero hP hQ hJ w]
    change eval w R₀ = 0 ↔ _
    rw [← hu, map_mul]
    have huw : eval w (u : A) ≠ 0 := (u.isUnit.map (eval w)).ne_zero
    rw [mul_eq_zero, or_iff_left huw, map_multiset_prod, Multiset.prod_eq_zero_iff]
    simp only [Multiset.mem_map, C₀, Multiset.mem_toFinset]
  refine ⟨C, hC_ne, fun w => ?_,
    fun H hH => hfacs_irr H (Multiset.mem_toFinset.mp (hsub H hH)), hpair⟩
  rw [hev_C₀ w]
  constructor
  · rintro ⟨H, hH, h0⟩
    obtain ⟨H', hH', ⟨v, hv⟩⟩ := hcov H hH
    refine ⟨H', hH', ?_⟩
    rw [← hv, map_mul, h0, zero_mul]
  · rintro ⟨H, hH, h0⟩
    exact ⟨H, hsub H hH, h0⟩

end AsymCurve
