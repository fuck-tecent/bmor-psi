import Conjectures.Erdos.P324.Divisors

-- Four-term estimates from OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1,
-- ported and specialized to 4.36.0 using the CRX sources and changes.
-- Apache License, Version 2.0. See P324 for versions, credits and modifications.

-- OAI.NumberTheory.Transcendence.Shared.EffectiveNull.Linear
noncomputable section
section
namespace OAI.NumberTheory.Transcendence.EffectiveNull
namespace LinearNormalization
theorem isIntegral_range {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hf : f.IsIntegral)
    (p : B) : IsIntegral f.range p :=
  RingHom.IsIntegralElem.of_comp
    (f := f.rangeRestrict.toRingHom) (g := algebraMap f.range B) (hf p)
theorem isIntegral_iff_range {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
    f.IsIntegral ↔ ∀ p : B, IsIntegral f.range p := by
  refine ⟨isIntegral_range f, fun h ↦ ?_⟩
  exact RingHom.IsIntegral.trans f.rangeRestrict.toRingHom (algebraMap f.range B)
    (RingHom.isIntegral_of_surjective _ f.rangeRestrict_surjective) h
theorem numVars_eq_of_integral_injective {K : Type*} [Field K] {s m : ℕ}
    (f : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin m) K)
    (hf : Function.Injective f) (hi : f.IsIntegral) : s = m := by
  let P := MvPolynomial (Fin s) K
  let Q := MvPolynomial (Fin m) K
  let : Algebra P Q := f.toRingHom.toAlgebra
  let : IsScalarTower K P Q := .of_algebraMap_eq fun k ↦ (f.commutes k).symm
  let : FaithfulSMul P Q := (faithfulSMul_iff_algebraMap_injective P Q).mpr hf
  let : Algebra.IsIntegral P Q := ⟨hi⟩
  have h := (IsTranscendenceBasis.mvPolynomial (Fin s) K).algebraMap_comp (A := Q)
  simpa using h.cardinalMk_eq (IsTranscendenceBasis.mvPolynomial (Fin m) K)
end LinearNormalization
namespace LinearNormalization
open MvPolynomial
theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h
theorem exists_direction {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p ≠ 0) :
    ∃ v : Fin (n + 1) → K, v 0 ≠ 0 ∧ eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  by_contra! h
  apply mul_ne_zero (X_ne_zero (R := K) (0 : Fin (n + 1))) (topComponent_ne_zero hp)
  apply MvPolynomial.funext
  intro v
  by_cases hv : v 0 = 0
  · simp [hv]
  · simp [h v hv]
end LinearNormalization
namespace LinearNormalization
variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]
noncomputable def line (p : MvPolynomial I E) (h : I → A) (v : I → E) : Polynomial A :=
  MvPolynomial.aeval (fun i => Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X) p
private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩
private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩
private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]
theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)
theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true] using (line_monomial e (p.coeff e) h v).2
  · rw [ite_eq_right hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))
end LinearNormalization
namespace LinearNormalization
variable {K B A I : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [CommRing A] [Algebra B A]
theorem isIntegral_of_line_root (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A)
    (ht : MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0)
    (hx : Polynomial.aeval x (line p h v) = 0) : IsIntegral B x := by
  have htop : IsUnit ((line p h v).coeff p.totalDegree) := by
    rw [coeff_line_totalDegree]
    exact ht.isUnit.map (algebraMap K B)
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_line_le p h v) htop.ne_zero
  have hu : IsUnit (line p h v).leadingCoeff := by simpa [Polynomial.leadingCoeff, hdegree] using htop
  refine ⟨hu.unit⁻¹.val • line p h v, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.aeval x (hu.unit⁻¹.val • line p h v) = 0
  rw [map_smul, hx, smul_zero]
end LinearNormalization
namespace LinearNormalization
open MvPolynomial
private theorem aeval_line {K B A I : Type*} [CommSemiring K] [CommSemiring B] [CommSemiring A]
    [Algebra K B] [Algebra K A] [Algebra B A] [IsScalarTower K B A]
    (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A) :
    Polynomial.aeval x (line p h v) =
      aeval (fun i => algebraMap B A (h i) + v i • x) p := by
  let f : Polynomial B →ₐ[K] A := (Polynomial.aeval x).restrictScalars K
  change f (aeval _ p) = _
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun z : I → A => aeval z p)
  funext i
  simp [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply K B A]
theorem exists_integral_shear {K A : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {n : ℕ} (g : Fin (n + 1) → A)
    (hg : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n + 1),
      IsIntegral (Algebra.adjoin K (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rcases subsingleton_or_nontrivial A with hs | hs
  · refine ⟨0, fun i => ?_⟩
    rw [Subsingleton.elim (g i) 0]
    exact isIntegral_zero
  rw [injective_iff_map_eq_zero] at hg
  push Not at hg
  obtain ⟨p, hp, hne⟩ := hg
  obtain ⟨v, hv, htop⟩ := exists_direction hne
  let w (j : Fin n) := v j.succ * (v 0)⁻¹
  let sh (j : Fin n) := g j.succ - w j • g 0
  let B := Algebra.adjoin K (Set.range sh)
  let h : Fin (n + 1) → B :=
    Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n + 1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = g 0
      simp [smul_smul, hv]
    · change sh j + v j.succ • ((v 0)⁻¹ • g 0) = g j.succ
      simp [sh, w, smul_smul]
  have hroot : Polynomial.aeval x (line p h v) = 0 := by
    rw [aeval_line, funext coords]
    exact hp
  have hx : IsIntegral B x := isIntegral_of_line_root p h v x htop hroot
  refine ⟨w, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))
end LinearNormalization
namespace LinearNormalization
variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]
theorem integral_over_new_generators (B : Subalgebra K A) (g : I → A)
    (hgen : ∀ i, IsIntegral B (g i)) (a : A)
    (ha : IsIntegral (Algebra.adjoin K (Set.range g)) a) : IsIntegral B a := by
  let T := integralClosure B A
  have hle : Algebra.adjoin K (Set.range g) ≤ T.restrictScalars K :=
    Algebra.adjoin_le (by rintro x ⟨i, rfl⟩; exact hgen i)
  let f := Subalgebra.inclusion hle
  have h : IsIntegral T a :=
    RingHom.IsIntegralElem.of_comp (f := f.toRingHom) (g := algebraMap T A) ha
  exact isIntegral_trans (A := T) a h
end LinearNormalization
namespace LinearNormalization
open MvPolynomial
variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [Nontrivial A] [Algebra K A]
theorem exists_of_integral_adjoin {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin K (Set.range g)) a) :
    ∃ (s : ℕ) (Q : Fin s → A),
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin s) K →ₐ[K] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin K (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, g, fun j => j.elim0, ?_, hg⟩
    intro p q he
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at he ⊢
    exact congrArg C ((algebraMap K A).injective (by simpa only [aeval_C] using he))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A)
    · exact ⟨n + 1, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := exists_integral_shear g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨s, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin K (Set.range g')) g hv a (hg a))
    refine ⟨s, Q, fun j => ?_, hinj, hint⟩
    have hle : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact hle (hQ j)
theorem exists_linear_normalization {m : ℕ} {I : Type*} [Fintype I]
    (g : I → MvPolynomial (Fin m) K) (hg : Algebra.adjoin K (Set.range g) = ⊤) :
    ∃ Q : Fin m → MvPolynomial (Fin m) K,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K) ∧
      ∀ p : MvPolynomial (Fin m) K, IsIntegral (aeval Q : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K).range p := by
  let g' := g ∘ (Fintype.equivFin I).symm
  have hr : Set.range g' = Set.range g := (Fintype.equivFin I).symm.surjective.range_comp g
  have hgi (p : MvPolynomial (Fin m) K) : IsIntegral (Algebra.adjoin K (Set.range g')) p := by
    let t : Algebra.adjoin K (Set.range g') := ⟨p, by rw [hr, hg]; trivial⟩
    exact isIntegral_algebraMap (x := t)
  obtain ⟨s, Q, hspan, hinj, hint⟩ := exists_of_integral_adjoin g' hgi
  let f : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin m) K := aeval Q
  have h : ∀ p : MvPolynomial (Fin m) K, IsIntegral f.range p := by
    have hrange : Algebra.adjoin K (Set.range Q) = f.range := Algebra.adjoin_range_eq_range_aeval K Q
    exact hrange ▸ hint
  have hsm := numVars_eq_of_integral_injective f hinj ((isIntegral_iff_range f).2 h)
  subst s
  exact ⟨Q, fun j => hr ▸ hspan j, hinj, h⟩
end LinearNormalization
namespace RadicalCertificate
abbrev Simplex (m d : ℕ) := {e : Fin m → Fin (d + 1) // ∑ i, (e i).val ≤ d}
def perronRadius (m D : ℕ) : ℕ := (2 * (D + 1)) ^ m
def perronSimplexBound (m D : ℕ) : ℕ := 2 * perronRadius m D
private def divideSimplex {m d B q : ℕ} (hq : 0 < q) (hd : d ≤ B * q) :
    Simplex m d ↪ Simplex m B × (Fin m → Fin q) where
  toFun e := by
    have hsum : (∑ i, (e.val i).val / q) ≤ B := by
      apply Nat.le_of_mul_le_mul_right _ hq
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun i _ ↦ Nat.div_mul_le_self (e.val i).val q).trans
        (e.prop.trans hd)
    let quotient (i : Fin m) : Fin (B + 1) := ⟨(e.val i).val / q, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((e.val j).val / q))
        (Finset.mem_univ i)).trans hsum)⟩
    exact (⟨quotient, hsum⟩, fun i ↦ ⟨(e.val i).val % q, Nat.mod_lt _ hq⟩)
  inj' := by
    intro e f h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hdiv : (e.val i).val / q = (f.val i).val / q :=
      congrArg (fun x : Simplex m B × (Fin m → Fin q) ↦ (x.1.val i).val) h
    have hmod : (e.val i).val % q = (f.val i).val % q :=
      congrArg (fun x : Simplex m B × (Fin m → Fin q) ↦ (x.2 i).val) h
    calc
      _ = (e.val i).val % q + q * ((e.val i).val / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hmod, hdiv, Nat.mod_add_div]
theorem perron_simplex_card_lt (m D : ℕ) :
    Fintype.card (Simplex m (perronSimplexBound m D * D)) <
      Fintype.card (Fin (perronRadius m D + 1) × Simplex m (perronRadius m D)) := by
  let B := perronRadius m D
  let q := 2 * (D + 1)
  have hq : 0 < q := Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos D)
  have hd : perronSimplexBound m D * D ≤ B * q := by
    change 2 * B * D ≤ B * (2 * (D + 1))
    rw [Nat.mul_comm 2 B, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hle := Fintype.card_le_of_embedding (divideSimplex (m := m) hq hd)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hle ⊢
  change _ ≤ Fintype.card (Simplex m B) * B at hle
  have : Nonempty (Simplex m B) := ⟨⟨fun _ ↦ 0, by simp⟩⟩
  exact hle.trans_lt (by rw [Nat.mul_comm]; exact
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) Fintype.card_pos)
end RadicalCertificate
namespace RadicalCertificate
open MvPolynomial
variable {E : Type*} [Field E]
private theorem relation_of_count {X Y I J : Type*}
    [Fintype X] [Fintype I] [Fintype J] (g : X → MvPolynomial Y E)
    {D b : ℕ} (hg : ∀ i, (g i).totalDegree ≤ D)
    (s : I → X →₀ ℕ) (hinj : Function.Injective s)
    (hdeg : ∀ i, ∑ x, s i x ≤ b) (t : J → Y →₀ ℕ)
    (hcovers : ∀ d : Y →₀ ℕ, d.sum (fun _ n => n) ≤ b * D → ∃ j, t j = d)
    (hcard : Fintype.card J < Fintype.card I) :
    ∃ W : MvPolynomial X E, W ≠ 0 ∧ W.totalDegree ≤ b ∧ aeval g W = 0 := by
  classical
  let image (i : I) : MvPolynomial Y E := ∏ x, g x ^ s i x
  have image_deg (i : I) : (image i).totalDegree ≤ b * D := calc
    _ ≤ ∑ x, (g x ^ s i x).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ x, s i x * D := Finset.sum_le_sum fun x _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg x))
    _ ≤ b * D := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (hdeg i)
  let vectors (i : I) (j : J) := (image i).coeff (t j)
  have hdep : ¬ LinearIndependent E vectors := by
    intro h
    exact hcard.not_ge (by simpa only [Module.finrank_pi] using h.fintype_card_le_finrank)
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let W : MvPolynomial X E := ∑ u, monomial (s u) (a u)
  have nonzero : W ≠ 0 := by
    intro hz
    have h := congrArg (fun p : MvPolynomial X E => p.coeff (s i)) hz
    exact hi (by simpa [W, coeff_sum, coeff_monomial, hinj.eq_iff] using h)
  refine ⟨W, nonzero, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro u _
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hdeg u
  · have him : aeval g W = ∑ u, a u • image u := by
      simp only [W, map_sum, aeval_monomial, smul_eq_C_mul, algebraMap_eq]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finsupp.prod_fintype _ _ (by simp)]
    rw [him]
    let p := ∑ u, a u • image u
    change p = 0
    have hp : p.totalDegree ≤ b * D := totalDegree_finsetSum_le fun u _ =>
      (totalDegree_smul_le (a u) (image u)).trans (image_deg u)
    apply MvPolynomial.ext
    intro d
    by_cases hmem : d ∈ p.support
    · obtain ⟨j, rfl⟩ := hcovers d ((le_totalDegree hmem).trans hp)
      simpa [p, vectors, coeff_sum, coeff_smul, Finset.sum_apply] using congrFun ha j
    · simpa using not_ne_iff.mp (mt mem_support_iff.mpr hmem)
private noncomputable def sourceDegree {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    Fin (m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons u.1.val fun i => (u.2.val i).val)
private theorem sourceDegree_injective {m b : ℕ} :
    Function.Injective (sourceDegree (m := m) (b := b)) := by
  intro u v h
  apply Prod.ext
  · exact Fin.ext (DFunLike.congr_fun h 0)
  · apply Subtype.ext
    funext i
    exact Fin.ext (DFunLike.congr_fun h i.succ)
private theorem sum_sourceDegree_le {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    ∑ x, sourceDegree u x ≤ 2 * b := by
  rw [Fin.sum_univ_succ, two_mul]
  exact Nat.add_le_add (Nat.le_of_lt_succ u.1.isLt) u.2.property
private noncomputable def targetDegree {m T : ℕ} (v : Simplex m T) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (v.val i).val
private theorem targetDegree_covers {m T : ℕ} (d : Fin m →₀ ℕ)
    (h : d.sum (fun _ n => n) ≤ T) : ∃ v : Simplex m T, targetDegree v = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have hb (i : Fin m) : d i ≤ T :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans h
  refine ⟨⟨fun i => ⟨d i, Nat.lt_succ_of_le (hb i)⟩, h⟩, ?_⟩
  ext i
  rfl
theorem perron_relation {m D : ℕ} (g : Fin (m + 1) → MvPolynomial (Fin m) E)
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    ∃ W : MvPolynomial (Fin (m + 1)) E,
      W ≠ 0 ∧ W.totalDegree ≤ perronSimplexBound m D ∧ aeval g W = 0 :=
  relation_of_count g hg (sourceDegree (b := perronRadius m D)) sourceDegree_injective
    sum_sourceDegree_le targetDegree targetDegree_covers (perron_simplex_card_lt m D)
end RadicalCertificate
end OAI.NumberTheory.Transcendence.EffectiveNull
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Shear
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve
open Polynomial hiding map_ne_zero
open Filter
def proj (a : K) {R : Type} [CommRing R] [Algebra K R] (r : Fin 2 → R) : R :=
  r 1 - algebraMap K R a * r 0
private def shearHom (a : K) : Poly →ₐ[K] K[X][X] :=
  MvPolynomial.aeval ![X, C X + algebraMap K _ a * X]
private lemma eval_shearHom (a : K) {R : Type} [CommRing R] [Algebra K R]
    (r : Fin 2 → R) :
    (aevalTower (aeval (proj a r)) (r 0)).comp (shearHom a) = MvPolynomial.aeval r := by
  ext i
  rw [AlgHom.comp_apply, shearHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  fin_cases i
  · exact aevalTower_X _ _
  · change aevalTower _ _ (C X + _) = _
    rw [map_add, aevalTower_C, aeval_X, map_mul, AlgHom.commutes, aevalTower_X]
    exact sub_add_cancel ..
def shear (a : K) : Poly ≃ₐ[K] K[X][X] :=
  AlgEquiv.ofAlgHom (shearHom a)
    (aevalTower (aeval (proj a MvPolynomial.X)) (MvPolynomial.X 0))
    (by
      apply algHom_ext'
      · apply algHom_ext
        change (shearHom a) (aevalTower (aeval (proj a MvPolynomial.X)) _ (C X)) = C X
        rw [aevalTower_C, aeval_X, proj, map_sub, map_mul, AlgHom.commutes, shearHom,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact add_sub_cancel_right ..
      · change (shearHom a) (aevalTower (aeval (proj a MvPolynomial.X)) _ X) = X
        rw [aevalTower_X, shearHom, MvPolynomial.aeval_X]
        rfl)
    (by rw [eval_shearHom]; ext1; apply MvPolynomial.aeval_X)
lemma eval_shear (a : K) {R : Type} [CommRing R] [Algebra K R]
    (r : Fin 2 → R) (p : Poly) :
    aevalTower (aeval (proj a r)) (r 0) (shear a p) = MvPolynomial.aeval r p :=
  DFunLike.congr_fun (eval_shearHom a r) p
open OAI.NumberTheory.Transcendence.EffectiveNull.LinearNormalization
private lemma generic_direction (s : Curve) :
    ∀ᶠ a : K in cofinite, MvPolynomial.eval ![1,a]
      (MvPolynomial.homogeneousComponent s.m s.poly) ≠ 0 := by
  let q := MvPolynomial.homogeneousComponent s.m s.poly
  let p : K[X] := MvPolynomial.aeval ![1,X] q
  have he (a : K) : p.eval a = MvPolynomial.eval ![1,a] q := by
    rw [← coe_aeval_eq_eval]
    unfold p
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext i
    fin_cases i <;> simp
  have hp : p ≠ 0 := by
    obtain ⟨v, hv, hv'⟩ := exists_direction s.valid.irr.ne_zero
    have hvscale : v 0 • ![1,v 1 / v 0] = v := by
      funext i
      fin_cases i <;> simp
      rw [mul_comm, div_mul_cancel₀ _ hv]
    intro h
    apply hv'
    rw [← hvscale, OAI.NumberTheory.ABC.Curve.eval_smul (MvPolynomial.homogeneousComponent_isHomogeneous ..)]
    change v 0 ^ s.m * MvPolynomial.eval ![1,v 1 / v 0] q = 0
    rw [← he, h, eval_zero, mul_zero]
  rw [eventually_cofinite]
  exact (finite_setOfPred_isRoot hp).subset (fun a ha => show p.eval a = 0 from
    (he a).trans (not_ne_iff.mp ha))
lemma generic_shear_degree (s : Curve) :
    ∀ᶠ a : K in cofinite, (shear a s.poly).natDegree = s.m := by
  filter_upwards [generic_direction s] with a ha
  have h : shear a s.poly = line s.poly ![0,X] ![1,a] := by
    change MvPolynomial.aeval ![X, C X + algebraMap K _ a * X] s.poly = _
    unfold line
    congr 2
    funext i
    fin_cases i <;> simp
  rw [h]
  refine le_antisymm (natDegree_line_le ..) (le_natDegree_of_ne_zero ?_)
  unfold m
  rw [coeff_line_totalDegree]
  exact (map_ne_zero _).mpr ha
end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Projection
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve
open Polynomial
open scoped IntermediateField
variable {s : Curve} {a : K}
private lemma finrank_iff {R S L M : Type} [Field R] [Field S] [Field L] [Field M]
    [Algebra R L] [Algebra S M] (e : R ≃+* S) (f : L →+* M)
    (h : ∀ r : R, f (algebraMap R L r) = algebraMap S M (e r))
    (hL : 0 < Module.finrank R L) :
    Module.finrank S M = Module.finrank R L ↔ Function.Bijective f := by
  let := Algebra.compHom M e.toRingHom
  have eq : Module.finrank R M = Module.finrank S M :=
    Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl _) rfl
  rw [← eq]
  let g : L →ₐ[R] M := ⟨f, h⟩
  constructor
  · intro he
    have := FiniteDimensional.of_finrank_pos hL
    have := FiniteDimensional.of_finrank_pos (he.symm ▸ hL : 0 < Module.finrank R M)
    exact ⟨g.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he.symm
      (f := g.toLinearMap)).mp g.injective⟩
  · intro hb
    exact (LinearEquiv.ofBijective g.toLinearMap hb).finrank_eq.symm
private def equation (s : Curve) (a : K) : (RatFunc K)[X] :=
  (shear a s.poly).map (algebraMap K[X] (RatFunc K))
private abbrev Root (s : Curve) (a : K) := AdjoinRoot (equation s a)
private def rootPair (s : Curve) (a : K) : Fin 2 → Root s a :=
  ![AdjoinRoot.root _, AdjoinRoot.of _ (algebraMap K[X] _ X) +
    algebraMap K _ a * AdjoinRoot.root _]
variable {F : Type} [Field F] [Algebra K F]
private lemma root_irr (hd : (shear a s.poly).natDegree = s.m) :
    Fact (Irreducible (equation s a)) := by
  have hi := s.valid.irr.map (shear a)
  have hp := hi.isPrimitive (hd.symm ▸ s.m_pos.ne')
  exact ⟨hp.irreducible_iff_irreducible_map_fraction_map.mp hi⟩
private lemma root_eval (hd : (shear a s.poly).natDegree = s.m)
    {r : Fin 2 → F} (ht : Transcendental K (proj a r)) (hr : MvPolynomial.aeval r s.poly = 0) :
    ∃ f : Root s a →ₐ[K] F, (∀ i, f (rootPair s a i) = r i) ∧
      (Module.finrank K⟮proj a r⟯ F = s.m ↔ Function.Bijective f) := by
  have := root_irr hd
  let e := RatFunc.algEquivOfTranscendental _ ht
  let φ := (K⟮proj a r⟯.val).comp e.toAlgHom
  have hφ (p) : φ (algebraMap K[X] _ p) = aeval (proj a r) p := by
    change K⟮proj a r⟯.val (RatFunc.algEquivOfTranscendental _ ht _) = _
    rw [RatFunc.algEquivOfTranscendental_algebraMap,
      ← AlgHom.comp_apply, ← aeval_algHom]
    rfl
  have he : (equation s a).eval₂ φ (r 0) = 0 := by
    rw [equation, eval₂_map, show (φ : RatFunc K →+* F).comp (algebraMap K[X] _) =
      (aeval (proj a r)).toRingHom from RingHom.ext hφ]
    exact (eval_shear ..).trans hr
  let f := AdjoinRoot.liftAlgHom _ _ _ he
  have hz : f (AdjoinRoot.root _) = r 0 := AdjoinRoot.liftAlgHom_root ..
  have hf (p) : f (AdjoinRoot.of _ p) = φ p := AdjoinRoot.liftAlgHom_of ..
  refine ⟨f, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hz
    · change f (AdjoinRoot.of _ _ + _) = _
      rw [map_add, hf, hφ, aeval_X, map_mul, hz, AlgHom.commutes]
      exact sub_add_cancel ..
  · have eq : Module.finrank (RatFunc K) (Root s a) = s.m :=
      finrank_quotient_span_eq_natDegree.trans ((natDegree_map_eq_of_injective
        (IsFractionRing.injective K[X] (RatFunc K)) _).trans hd)
    rw [← eq]
    exact finrank_iff e.toRingEquiv f.toRingHom hf (eq.symm ▸ s.m_pos)
lemma transcendental_proj (hd : (shear a s.poly).natDegree = s.m) :
    Transcendental K (proj a s.χ) := by
  rintro ⟨p, hp, h⟩
  have ha : s.poly ∣ (shear a).symm (C p) := by
    rw [← s.aeval_ker, ← eval_shear a, AlgEquiv.apply_symm_apply, aevalTower_C]
    exact h
  have hdvd := map_dvd (shear a) ha
  rw [AlgEquiv.apply_symm_apply] at hdvd
  have hn := natDegree_le_of_dvd hdvd (C_ne_zero.mpr hp)
  rw [hd, natDegree_C] at hn
  exact s.m_pos.not_ge hn
private lemma root_tautological (hd : (shear a s.poly).natDegree = s.m) :
    Module.finrank K⟮proj a s.χ⟯ s.Fn = s.m ∧
    ∃ e : Root s a ≃ₐ[K] s.Fn, ∀ i, e (rootPair s a i) = s.χ i := by
  have := root_irr hd
  obtain ⟨f, hf, h⟩ := root_eval hd (transcendental_proj hd) s.aeval_poly
  have surj := AlgHom.fieldRange_eq_top.mp
    (s.eq_top f.fieldRange (fun i => AlgHom.mem_fieldRange.mpr ⟨_, hf i⟩))
  have hb : Function.Bijective f := ⟨f.injective, surj⟩
  exact ⟨h.mpr hb, AlgEquiv.ofBijective f hb, hf⟩
lemma finrank_proj (hd : (shear a s.poly).natDegree = s.m) :
    Module.finrank K⟮proj a s.χ⟯ s.Fn = s.m :=
  (root_tautological hd).1
lemma equiv_proj (hd : (shear a s.poly).natDegree = s.m)
    {r : Fin 2 → F} (ht : Transcendental K (proj a r)) (hr : MvPolynomial.aeval r s.poly = 0)
    (hf : Module.finrank K⟮proj a r⟯ F = s.m) :
    ∃ e : s.Fn ≃ₐ[K] F, e ∘ s.χ = r := by
  obtain ⟨e, he⟩ := (root_tautological hd).2
  obtain ⟨f, h, hf'⟩ := root_eval hd ht hr
  refine ⟨e.symm.trans (AlgEquiv.ofBijective f (hf'.mp hf)), ?_⟩
  funext i
  rw [Function.comp_apply, AlgEquiv.trans_apply, ← he, AlgEquiv.symm_apply_apply]
  exact h i
end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Plane.CurveField
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve
open scoped IntermediateField
instance (s : Curve) : IsCurve s.Fn where
  exists_nonconstant_finite := by
    obtain ⟨a, hd⟩ := s.generic_shear_degree.exists
    have hp : 0 < Module.finrank K⟮proj a s.χ⟯ s.Fn := by
      rw [finrank_proj hd]
      exact s.m_pos
    have hfin := @FiniteDimensional.of_finrank_pos K⟮proj a s.χ⟯ s.Fn _ _
      (IntermediateField.toAlgebra K⟮proj a s.χ⟯).toModule hp
    refine ⟨proj a s.χ, ?_, hfin⟩
    rintro ⟨b, hb⟩
    exact (transcendental_proj hd) (hb ▸ isAlgebraic_algebraMap _)
end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.MarkCount
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
variable {F ι : Type} [Field F] [Algebra K F]
variable [Finite ι] [Nonempty ι] (x : ι → F) (P : Place F)
theorem lineDiv_le_iff {x : ι → F} {D : Divisor F} :
    lineDiv x ≤ D ↔ ∀ i, -divs (x i) ≤ D := by
  simp [lineDiv, Finset.sup'_le_iff]
theorem neg_divs_le_lineDiv (i : ι) : -divs (x i) ≤ lineDiv x :=
  lineDiv_le_iff.mp le_rfl i
theorem lineDiv_add_divs_nonneg (i : ι) : 0 ≤ lineDiv x + divs (x i) :=
  neg_le_iff_add_nonneg.mp (neg_divs_le_lineDiv x i)
variable [IsCurve F]
section Support
variable [FinitenessOfSupport]
theorem neg_ord_le_lineDiv (i : ι) : -P.ord (x i) ≤ lineDiv x P := by
  simpa using neg_divs_le_lineDiv x i P
theorem exists_neg_ord_eq_lineDiv : ∃ i, -P.ord (x i) = lineDiv x P := by
  let := Fintype.ofFinite ι
  let val := fun D : Divisor F ↦ D P
  let f := fun i ↦ -divs (x i)
  have he : lineDiv x P = Finset.univ.sup' Finset.univ_nonempty (val ∘ f) :=
    Finset.apply_sup'_eq_sup'_comp _ val fun _ _ ↦ Finsupp.sup_apply ..
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (val ∘ f)
  exact ⟨i, by rw [he, hi]; simp [val, f]⟩
theorem mem_marks_iff {x : ι → F} {P : Place F} :
    P ∈ marks x ↔ ∃ i, -P.ord (x i) < lineDiv x P := by
  constructor
  · rintro ⟨i, j, h⟩
    rcases h.lt_or_gt with hij|hji
    · exact ⟨j, (neg_lt_neg hij).trans_le (neg_ord_le_lineDiv ..)⟩
    · exact ⟨i, (neg_lt_neg hji).trans_le (neg_ord_le_lineDiv ..)⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := exists_neg_ord_eq_lineDiv x P
    exact ⟨i, j, by omega⟩
theorem marks_eq_support {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → F) :
    marks x = ((∑ i, (lineDiv x + divs (x i))).support : Set (Place F)) := by
  ext P
  have h (i) : 0 ≤ (lineDiv x + divs (x i)) P := lineDiv_add_divs_nonneg x i P
  rw [mem_marks_iff, Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.finsetSum_apply,
    ← (Finset.sum_nonneg fun i _ ↦ h i).lt_iff_ne',
    Finset.sum_pos_iff_of_nonneg (fun i _ ↦ h i)]
  simp [neg_lt_iff_pos_add]
theorem marks_finite : (marks x).Finite := by
  let := Fintype.ofFinite ι
  rw [marks_eq_support]
  exact Finset.finite_toSet _
end Support
variable [DivisorTheory]
theorem deg_lineDiv_nonneg : 0 ≤ deg (lineDiv x) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa using deg_nonneg (lineDiv_add_divs_nonneg x i)
theorem marks_ncard_le :
    ((marks x).ncard : ℤ) ≤ (Nat.card ι : ℤ) * deg (lineDiv x) := by
  let := Fintype.ofFinite ι
  rw [marks_eq_support, Set.ncard_coe_finset]
  exact (support_card_le_deg (Finset.sum_nonneg fun i _ ↦ lineDiv_add_divs_nonneg x i)).trans
    (by simp [Nat.card_eq_fintype_card])
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Degree
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve
open Filter
variable {F : Type} [Field F] [Algebra K F] [IsCurve F]
section Poles
variable [FinitenessOfSupport]
private lemma poles_sub (x y : F) : poles (x - y) ≤ poles x ⊔ poles y := by
  simpa only [sub_eq_add_neg, poles_neg] using poles_add_le x (-y)
private lemma poles_mul (a : K) (x : F) : poles (algebraMap K F a * x) ≤ poles x := by
  simpa using poles_mul_le (algebraMap K F a) x
variable (x : Fin 2 → F)
lemma lineDiv_coords : lineDiv (coords x) = poles (x 0) ⊔ poles (x 1) := by
  have hp : 0 ≤ poles (x 0) ⊔ poles (x 1) := (poles_nonneg _).trans le_sup_left
  have hl : 0 ≤ lineDiv (coords x) := by
    simpa [coords] using neg_divs_le_lineDiv (coords x) 0
  apply le_antisymm
  · refine lineDiv_le_iff.mpr fun i ↦ (poles_le_iff hp).mp ?_
    fin_cases i
    · simpa [coords]
    · exact le_sup_left
    · exact le_sup_right
    · exact (poles_sub (-1 - x 0) (x 1)).trans (sup_le
        ((poles_sub _ _).trans (sup_le (by simpa) le_sup_left)) le_sup_right)
  · exact sup_le ((poles_le_iff hl).mpr (neg_divs_le_lineDiv (coords x) 1))
      ((poles_le_iff hl).mpr (neg_divs_le_lineDiv (coords x) 2))
private lemma poles_proj_le (a : K) : poles (proj a x) ≤ lineDiv (coords x) := by
  rw [lineDiv_coords]
  exact (poles_sub _ _).trans (sup_le le_sup_right ((poles_mul _ _).trans le_sup_left))
private lemma le_poles_proj {a b : K} (h : a ≠ b) :
    lineDiv (coords x) ≤ poles (proj a x) ⊔ poles (proj b x) := by
  have h₀ : poles (x 0) ≤ poles (proj a x) ⊔ poles (proj b x) := by
    rw [← poles_C_mul (sub_ne_zero.mpr h.symm) (x 0),
      show algebraMap K F (b - a) * x 0 = proj a x - proj b x by
        rw [map_sub, proj, proj]; ring]
    exact poles_sub _ _
  rw [lineDiv_coords]
  refine sup_le h₀ ?_
  rw [show x 1 = proj a x + algebraMap K F a * x 0 from (sub_add_cancel ..).symm]
  exact (poles_add_le _ _).trans (sup_le le_sup_left ((poles_mul _ _).trans h₀))
lemma generic_poles : ∀ᶠ a in cofinite, poles (proj a x) = lineDiv (coords x) := by
  have h : ∀ᶠ a in cofinite, ∀ P ∈ (lineDiv (coords x)).support,
      lineDiv (coords x) P ≤ poles (proj a x) P := by
    rw [Finset.eventually_all]
    intro P _
    rw [eventually_cofinite]
    refine Set.Subsingleton.finite fun a ha b hb ↦ ?_
    by_contra hab
    have := le_poles_proj x hab P
    rw [Finsupp.sup_apply] at this
    exact (max_lt (not_le.mp ha) (not_le.mp hb)).not_ge this
  filter_upwards [h] with a ha
  refine le_antisymm (poles_proj_le x a) fun P ↦ ?_
  by_cases hP : P ∈ (lineDiv (coords x)).support
  · exact ha P hP
  rw [Finsupp.notMem_support_iff.mp hP]
  exact poles_nonneg _ P
end Poles
variable [DivisorTheory] (s : Curve)
lemma deg_lineDiv : deg (lineDiv s.f) = s.m := by
  obtain ⟨a, hp, hd⟩ := ((generic_poles s.χ).and s.generic_shear_degree).exists
  have hn := nonconstant_iff_transcendental.mpr (transcendental_proj hd)
  rw [f, ← hp, deg_poles, hn.fdeg_eq, finrank_proj hd]
lemma exists_equiv {x : Fin 2 → F} (he : MvPolynomial.aeval x s.poly = 0)
    (hd : deg (lineDiv (coords x)) = s.m) :
    ∃ e : s.Fn ≃ₐ[K] F, e ∘ s.χ = x := by
  obtain ⟨a, hp, ha⟩ := ((generic_poles x).and s.generic_shear_degree).exists
  rw [← hp, deg_poles, Nat.cast_inj] at hd
  have hn : Nonconstant (proj a x) := fdeg_pos_iff.mp (hd.symm ▸ s.m_pos)
  exact equiv_proj ha hn.transcendental he (hn.fdeg_eq.symm.trans hd)
end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
end
end

-- OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
noncomputable section
section
noncomputable section
open Topology TopologicalSpace Set Filter
namespace OAI.NumberTheory.Transcendence.Spectral
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
def IsLimit (u : Ultrafilter X) (x : X) : Prop :=
  ∀ ⦃s : Set X⦄, IsOpen s → IsCompact s → (x ∈ s ↔ s ∈ u)
theorem isLimit_iff {u : Ultrafilter X} {x : X} :
    IsLimit u x ↔ (u : Filter X) ≤ @nhds X (constructibleTopology X) x := by
  rw [constructibleTopology, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff, Ultrafilter.mem_coe]
  constructor
  · rintro h s ⟨hx, (⟨ho, hc⟩|⟨ho, hc⟩)⟩
    · exact (h ho hc).1 hx
    · simpa using Ultrafilter.compl_mem_iff_notMem.mpr ((h ho.isOpen_compl hc).not.mp (not_not.mpr hx))
  · intro h s ho hc
    refine ⟨fun hx => h s ⟨hx, .inl ⟨ho, hc⟩⟩, not_imp_not.mp fun hx => ?_⟩
    exact Ultrafilter.compl_mem_iff_notMem.mp
      (h _ ⟨hx, .inr ⟨ho.isClosed_compl, by rwa [compl_compl]⟩⟩)
theorem IsLimit.le_nhds [PrespectralSpace X] {u : Ultrafilter X} {x : X}
    (h : IsLimit u x) : (u : Filter X) ≤ 𝓝 x :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => (h ho hc).mp hx
theorem IsLimit.specializes [PrespectralSpace X] {u : Ultrafilter X} {x y : X}
    (h : IsLimit u x) (hy : (u : Filter X) ≤ 𝓝 y) : x ⤳ y :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => ho.mem_nhds ((h ho hc).mpr (hy (ho.mem_nhds hx)))
theorem IsLimit.unique [PrespectralSpace X] [T0Space X] {u : Ultrafilter X} {x y : X}
    (hx : IsLimit u x) (hy : IsLimit u y) : x = y :=
  ((hx.specializes hy.le_nhds).antisymm (hy.specializes hx.le_nhds)).eq
theorem IsLimit.map {u : Ultrafilter X} {x : X} (h : IsLimit u x) {f : X → Y}
    (hf : IsSpectralMap f) : IsLimit (u.map f) (f x) :=
  fun _ ho hc => h (ho.preimage hf.continuous) (hf.isCompact_preimage_of_isOpen ho hc)
theorem compactSpace_constructibleTopology [SpectralSpace X] :
    @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace _ _ _ (constructibleTopology X) _
    (WithTopology.continuous_ofTopology _) compactSpace_withConstructibleTopology
    (WithTopology.ofTopology_surjective _)
def lim (u : Ultrafilter X) : X :=
  @Ultrafilter.lim _ (constructibleTopology X) u
theorem isLimit_lim [SpectralSpace X] (u : Ultrafilter X) : IsLimit u (lim u) :=
  isLimit_iff.mpr (@Ultrafilter.le_nhds_lim _ (constructibleTopology X) compactSpace_constructibleTopology u)
theorem lim_map [SpectralSpace X] [SpectralSpace Y] {f : X → Y}
    (hf : IsSpectralMap f) (u : Ultrafilter X) : lim (u.map f) = f (lim u) :=
  (isLimit_lim _).unique ((isLimit_lim _).map hf)
theorem irreducible_ultrafilter {S : Set X} (h : IsIrreducible S) :
    ∃ u : Ultrafilter X, S ∈ u ∧ ∀ x ∈ S, (u : Filter X) ≤ 𝓝 x := by
  have hn : (S ∩ univ).Nonempty := by simpa using h.1
  let F : Filter X :=
    { sets := {s | ∃ V, IsOpen V ∧ (S ∩ V).Nonempty ∧ S ∩ V ⊆ s}
      univ_sets := ⟨_, isOpen_univ, hn, subset_univ _⟩
      sets_of_superset := fun ⟨_, ho, hV, hsub⟩ hh => ⟨_, ho, hV, hsub.trans hh⟩
      inter_sets := fun ⟨_, ho, hV, hs⟩ ⟨_, ho', hV', hs'⟩ =>
        ⟨_, ho.inter ho', h.2 _ _ ho ho' hV hV', fun _ ⟨hx, hx₁, hx₂⟩ =>
          ⟨hs ⟨hx, hx₁⟩, hs' ⟨hx, hx₂⟩⟩⟩ }
  have : F.NeBot := ⟨fun h => by
    obtain ⟨_, _, ⟨_, hx⟩, hsub⟩ := empty_mem_iff_bot.mpr h
    exact hsub hx⟩
  refine ⟨Ultrafilter.of F, Ultrafilter.of_le F ⟨_, isOpen_univ, hn, inter_subset_left⟩,
    fun x hx _ hs => ?_⟩
  obtain ⟨t, ht, ho, hxt⟩ := mem_nhds_iff.mp hs
  exact Ultrafilter.of_le F ⟨_, ho, ⟨_, hx, hxt⟩, inter_subset_right.trans ht⟩
theorem spectralSpace_of_prespectral [T0Space X] [PrespectralSpace X]
    (h : ∀ u : Ultrafilter X, ∃ x, IsLimit u x) : SpectralSpace X where
  isCompact_univ := isCompact_iff_ultrafilter_le_nhds.mpr fun u _ =>
    let ⟨x, hx⟩ := h u
    ⟨x, trivial, hx.le_nhds⟩
  inter_isCompact _ _ hU hc hV hc' :=
    isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
      let ⟨x, hx⟩ := h u
      let ⟨h₁, h₂⟩ := inter_mem_iff.mp (le_principal_iff.mp hu)
      ⟨x, ⟨(hx hU hc).mpr h₁, (hx hV hc').mpr h₂⟩, hx.le_nhds⟩
  sober hw hc := by
    obtain ⟨u, hu, hwu⟩ := irreducible_ultrafilter hw
    obtain ⟨x, hx⟩ := h u
    have hmem := isClosed_iff_ultrafilter.mp hc x u hx.le_nhds hu
    exact ⟨x, isGenericPoint_iff_specializes.mpr fun y =>
      ⟨fun hs => hs.mem_closed hc hmem, fun hy => hx.specializes (hwu _ hy)⟩⟩
theorem isLimit_of_generic {u : Ultrafilter X} {x : X}
    (h : (u : Filter X) ≤ 𝓝 x) (h' : ∀ y, (u : Filter X) ≤ 𝓝 y → x ⤳ y) :
    IsLimit u x := by
  intro s ho hc
  refine ⟨fun hx => h (ho.mem_nhds hx), fun hs => ?_⟩
  obtain ⟨y, hy, hh⟩ := isCompact_iff_ultrafilter_le_nhds.mp hc u (le_principal_iff.mpr hs)
  exact (h' y hh).mem_open ho hy
section subbasis
variable {B : Set (Set X)}
theorem le_nhds_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x : X} {F : Filter X} :
    F ≤ 𝓝 x ↔ ∀ s ∈ B, x ∈ s → s ∈ F := by
  rw [hB, nhds_generateFrom]
  simp only [le_iInf_iff, Set.mem_ofPred_eq, le_principal_iff]
  exact ⟨fun h s hs hx => h s ⟨hx, hs⟩, fun h s ⟨hx, hs⟩ => h s hs hx⟩
theorem specializes_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x y : X} :
    x ⤳ y ↔ ∀ s ∈ B, y ∈ s → x ∈ s :=
  ⟨fun h s hs => h.mem_open (by rw [hB]; exact isOpen_generateFrom_of_mem hs),
   fun h => (le_nhds_iff_subbasis hB).mpr fun s hs hy =>
    (le_nhds_iff_subbasis hB).mp le_rfl s hs (h s hs hy)⟩
theorem isLimit_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {u : Ultrafilter X} {x : X} (h : ∀ s ∈ B, x ∈ s ↔ s ∈ u) :
    IsLimit u x :=
  isLimit_of_generic ((le_nhds_iff_subbasis hB).mpr fun s hs => (h s hs).mp)
    fun _ hy => (specializes_iff_subbasis hB).mpr fun s hs hym =>
      (h s hs).mpr ((le_nhds_iff_subbasis hB).mp hy s hs hym)
theorem isCompact_sInter_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u)
    {f : Set (Set X)} (hf : f ⊆ B) : IsCompact (⋂₀ f) :=
  isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
    let ⟨x, hx⟩ := h u
    ⟨x, mem_sInter.mpr fun s hs => (hx s (hf hs)).mpr
      (mem_of_superset (le_principal_iff.mp hu) (sInter_subset_of_mem hs)),
      (le_nhds_iff_subbasis hB).mpr fun s hs => (hx s hs).mp⟩
theorem isCompact_of_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u)
    {s : Set X} (hs : s ∈ B) : IsCompact s := by
  simpa using isCompact_sInter_of_subbasis hB h (singleton_subset_iff.mpr hs)
theorem spectralSpace_of_subbasis [T0Space X]
    (hB : ‹TopologicalSpace X› = generateFrom B)
    (h : ∀ u : Ultrafilter X, ∃ x, ∀ s ∈ B, x ∈ s ↔ s ∈ u) :
    SpectralSpace X := by
  have : PrespectralSpace X :=
    .of_isTopologicalBasis (isTopologicalBasis_of_subbasis hB) (by
      rintro _ ⟨_, ⟨-, hf⟩, rfl⟩
      exact isCompact_sInter_of_subbasis hB h hf)
  exact spectralSpace_of_prespectral fun u =>
    let ⟨x, hx⟩ := h u
    ⟨x, isLimit_of_subbasis hB hx⟩
end subbasis
theorem isSpectralMap_of_basis {f : X → Y} {B : Set (Set Y)} (hB : IsTopologicalBasis B)
    (h : ∀ s ∈ B, IsOpen (f ⁻¹' s) ∧ IsCompact (f ⁻¹' s)) :
    IsSpectralMap f :=
  ⟨hB.continuous_iff.mpr fun s hs => (h s hs).1, fun t ho hc => by
    obtain ⟨F, hF, rfl⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
      (Subtype.val : B → Set Y) (by simpa) t hc ho
    rw [preimage_iUnion₂]
    exact hF.isCompact_biUnion fun s _ => (h _ s.2).2⟩
theorem isSpectralMap_of_subbasis [CompactSpace X] [QuasiSeparatedSpace X]
    {f : X → Y} {B : Set (Set Y)} (hB : ‹TopologicalSpace Y› = generateFrom B)
    (h : ∀ s ∈ B, IsOpen (f ⁻¹' s) ∧ IsCompact (f ⁻¹' s)) :
    IsSpectralMap f := by
  refine isSpectralMap_of_basis (isTopologicalBasis_of_subbasis hB) ?_
  rintro _ ⟨F, ⟨hf, hF⟩, rfl⟩
  change IsOpen (f ⁻¹' ⋂₀ F) ∧ _
  rw [preimage_sInter]
  refine ⟨hf.isOpen_biInter fun s hs => (h _ (hF hs)).1, ?_⟩
  rw [← sInter_image]
  apply QuasiSeparatedSpace.isCompact_sInter (hf.image _)
  · rintro _ ⟨_, hs, rfl⟩; exact .inl (h _ (hF hs)).1
  · rintro _ ⟨_, hs, rfl⟩; exact (h _ (hF hs)).2
theorem isSpectralMap_of_comp [PrespectralSpace Z] {f : X → Y} {g : Y → Z}
    (hg : IsInducing g) (h : IsSpectralMap (g ∘ f)) : IsSpectralMap f := by
  refine isSpectralMap_of_basis (hg.isTopologicalBasis PrespectralSpace.isTopologicalBasis) ?_
  rintro _ ⟨s, ⟨ho, hc⟩, rfl⟩
  exact ⟨ho.preimage h.continuous, h.isCompact_preimage_of_isOpen ho hc⟩
def IsPatchClosed (s : Set X) : Prop := IsClosed[constructibleTopology X] s
theorem isPatchClosed_iff {s : Set X} :
    IsPatchClosed s ↔ ∀ (x : X) (u : Ultrafilter X), IsLimit u x → s ∈ u → x ∈ s := by
  simp only [isLimit_iff]
  exact @isClosed_iff_ultrafilter _ _ (constructibleTopology X)
theorem isPatchClosed_iff_lim [SpectralSpace X] {s : Set X} :
    IsPatchClosed s ↔ ∀ u : Ultrafilter X, s ∈ u → lim u ∈ s := by
  rw [isPatchClosed_iff]
  exact ⟨fun h u => h _ _ (isLimit_lim u),
    fun h x u hx => hx.unique (isLimit_lim u) ▸ h u⟩
theorem isPatchClosed_of_isClosed [PrespectralSpace X] {s : Set X} (hs : IsClosed s) :
    IsPatchClosed s :=
  isPatchClosed_iff.mpr fun x u hx => isClosed_iff_ultrafilter.mp hs x u hx.le_nhds
theorem isPatchClosed_of_isOpen {s : Set X} (ho : IsOpen s) (hc : IsCompact s) :
    IsPatchClosed s := isPatchClosed_iff.mpr fun _ _ hx => (hx ho hc).mpr
theorem isPatchClosed_univ : IsPatchClosed (univ : Set X) :=
  @isClosed_univ _ (constructibleTopology X)
theorem isPatchClosed_empty : IsPatchClosed (∅ : Set X) :=
  @isClosed_empty _ (constructibleTopology X)
theorem isPatchClosed_iInter {ι : Sort*} {s : ι → Set X} (h : ∀ i, IsPatchClosed (s i)) :
    IsPatchClosed (⋂ i, s i) :=
  @isClosed_iInter _ _ (constructibleTopology X) _ h
theorem IsPatchClosed.inter {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∩ t) :=
  @IsClosed.inter _ _ _ (constructibleTopology X) hs ht
theorem IsPatchClosed.union {s t : Set X} (hs : IsPatchClosed s) (ht : IsPatchClosed t) :
    IsPatchClosed (s ∪ t) :=
  @IsClosed.union _ _ _ (constructibleTopology X) hs ht
theorem IsPatchClosed.preimage {s : Set Y} (hs : IsPatchClosed s) {f : X → Y}
    (hf : IsSpectralMap f) : IsPatchClosed (f ⁻¹' s) :=
  isPatchClosed_iff.mpr fun _ _ hx hu => isPatchClosed_iff.mp hs _ _ (hx.map hf) hu
theorem IsPatchClosed.isCompact [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    IsCompact s :=
  isCompact_iff_ultrafilter_le_nhds.mpr fun u hu =>
    ⟨lim u, isPatchClosed_iff_lim.mp hs u (le_principal_iff.mp hu), (isLimit_lim u).le_nhds⟩
theorem t2Space_constructibleTopology [PrespectralSpace X] [T0Space X] :
    @T2Space X (constructibleTopology X) := by
  apply (@t2Space_iff_disjoint_nhds X (constructibleTopology X)).mpr
  intro x y h F hx hy
  by_cases hb : F = ⊥
  · exact le_of_eq hb
  · have : F.NeBot := ⟨hb⟩
    have hu := Ultrafilter.of_le F
    exact (h ((isLimit_iff.mpr (hu.trans hx)).unique
      (isLimit_iff.mpr (hu.trans hy)))).elim
theorem continuous_patch {f : X → Y} (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f :=
  (@continuous_iff_isClosed _ _ (constructibleTopology X) (constructibleTopology Y) _).mpr
    fun _ h => IsPatchClosed.preimage h hf
theorem IsPatchClosed.isCompact_patch [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    @IsCompact X (constructibleTopology X) s :=
  @IsClosed.isCompact _ (constructibleTopology X) _ compactSpace_constructibleTopology hs
theorem IsPatchClosed.image [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {s : Set X} (hs : IsPatchClosed s) {f : X → Y} (hf : IsSpectralMap f) :
    IsPatchClosed (f '' s) :=
  @IsCompact.isClosed _ (constructibleTopology Y) t2Space_constructibleTopology _ <|
    @IsCompact.image _ _ (constructibleTopology X) (constructibleTopology Y) _ _
      hs.isCompact_patch (continuous_patch hf)
theorem isPatchClosed_range [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {f : X → Y} (hf : IsSpectralMap f) : IsPatchClosed (range f) :=
  image_univ ▸ isPatchClosed_univ.image hf
theorem isPatchClosed_eq [PrespectralSpace Y] [T0Space Y] {f g : X → Y}
    (hf : IsSpectralMap f) (hg : IsSpectralMap g) :
    IsPatchClosed {x | f x = g x} :=
  @isClosed_eq _ _ (constructibleTopology Y) (constructibleTopology X)
    t2Space_constructibleTopology _ _ (continuous_patch hf) (continuous_patch hg)
theorem isSpectralMap_of_isInducing [SpectralSpace Y] {f : X → Y}
    (hf : IsInducing f) (hr : IsPatchClosed (range f)) : IsSpectralMap f :=
  ⟨hf.continuous, fun _ ho hc => by
    rw [hf.isCompact_iff, image_preimage_eq_inter_range]
    exact ((isPatchClosed_of_isOpen ho hc).inter hr).isCompact⟩
theorem spectralSpace_of_isEmbedding [SpectralSpace Y] {f : X → Y}
    (hf : IsEmbedding f) (hr : IsPatchClosed (range f)) : SpectralSpace X := by
  have := hf.t0Space
  refine spectralSpace_of_subbasis
    (hf.isInducing.isTopologicalBasis PrespectralSpace.isTopologicalBasis).eq_generateFrom fun u => ?_
  obtain ⟨x, hx⟩ := isPatchClosed_iff_lim.mp hr (u.map f) range_mem_map
  refine ⟨x, ?_⟩
  rintro _ ⟨s, ⟨ho, hc⟩, rfl⟩
  change f x ∈ s ↔ s ∈ u.map f
  rw [hx]
  exact isLimit_lim _ ho hc
theorem IsPatchClosed.isSpectralMap [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    IsSpectralMap (Subtype.val : s → X) :=
  isSpectralMap_of_isInducing .subtypeVal (by rwa [Subtype.range_val])
theorem IsPatchClosed.spectralSpace [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    SpectralSpace s :=
  spectralSpace_of_isEmbedding .subtypeVal (by rwa [Subtype.range_val])
theorem IsPatchClosed.mem_closure_iff [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    {x : X} : x ∈ closure s ↔ ∃ y ∈ s, y ⤳ x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_ultrafilter.mp hx
    exact ⟨_, isPatchClosed_iff_lim.mp hs u hu, (isLimit_lim u).specializes hx⟩
  · rintro ⟨_, hy, h⟩
    exact h.mem_closed isClosed_closure (subset_closure hy)
theorem IsPatchClosed.isClosed [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    (hh : StableUnderSpecialization s) : IsClosed s := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨_, hy, h⟩ := hs.mem_closure_iff.mp hx
  exact hh h hy
theorem isPatchClosed_of_isCompact [PrespectralSpace X] {s : Set X} (hs : IsCompact s)
    (hh : StableUnderGeneralization s) : IsPatchClosed s := by
  refine isPatchClosed_iff.mpr fun x u hx hu => ?_
  obtain ⟨y, hy, h⟩ := isCompact_iff_ultrafilter_le_nhds.mp hs u (le_principal_iff.mpr hu)
  exact hh (hx.specializes h) hy
theorem isPatchClosed_generalizations [PrespectralSpace X] (x : X) :
    IsPatchClosed {y | y ⤳ x} :=
  isPatchClosed_iff.mpr fun _ _ hy h => hy.specializes fun _ hs =>
    mem_of_superset h fun _ hz => mem_of_mem_nhds (hz hs)
theorem isEmbedding_of_specializes [SpectralSpace X] [PrespectralSpace Y]
    {f : X → Y} (hf : IsSpectralMap f) (h : ∀ x y, f x ⤳ f y → x ⤳ y) :
    IsEmbedding f := by
  refine (isInducing_iff_nhds.mpr fun x => le_antisymm
    (map_le_iff_le_comap.mp (hf.continuous.tendsto x))
    (le_iff_ultrafilter.mpr fun u hu => ?_)).isEmbedding
  exact (isLimit_lim u).le_nhds.trans (h _ _ (((isLimit_lim u).map hf).specializes
    (map_le_iff_le_comap.mpr hu)))
theorem subbasis_of_specializes [SpectralSpace X] {B : Set (Set X)}
    (hB : ∀ s ∈ B, IsOpen s ∧ IsCompact s)
    (h : ∀ x y, (∀ s ∈ B, y ∈ s → x ∈ s) → x ⤳ y) :
    ‹TopologicalSpace X› = generateFrom B := by
  refine ext_nhds fun x => ?_
  rw [nhds_generateFrom]
  refine le_antisymm (le_iInf₂ fun s ⟨hx, hs⟩ => le_principal_iff.mpr ((hB s hs).1.mem_nhds hx))
    (le_iff_ultrafilter.mpr fun u hu => (isLimit_lim u).le_nhds.trans (h _ _ fun s hs hx => ?_))
  exact (isLimit_lim u (hB s hs).1 (hB s hs).2).mpr
    (le_principal_iff.mp ((le_iInf₂_iff.mp hu) s ⟨hx, hs⟩))
end OAI.NumberTheory.Transcendence.Spectral
end
end
end

-- OAI.NumberTheory.Transcendence.Deep.RZ.Basic
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Set Filter Topology TopologicalSpace Spectral
structure RZ (K : Type*) [Field K] where
  ring : ValuationSubring K
namespace RZ
variable {K L M : Type*} [Field K] [Field L] [Field M]
def equiv : RZ K ≃ ValuationSubring K := ⟨ring, mk, fun _ => rfl, fun _ => rfl⟩
def basic (x : K) : Set (RZ K) := {v | x ∈ v.1}
instance : TopologicalSpace (RZ K) := generateFrom (range basic)
@[simp] theorem mem_basic {v : RZ K} {x : K} : v ∈ basic x ↔ x ∈ v.1 := Iff.rfl
theorem isOpen_basic (x : K) : IsOpen (basic x) :=
  isOpen_generateFrom_of_mem (mem_range_self _)
def valuationsOver (S : Set K) : Set (RZ K) := {v | S ⊆ v.1}
theorem mem_over {S : Set K} {v : RZ K} : v ∈ valuationsOver S ↔ S ⊆ v.1 := Iff.rfl
theorem subbasis :
    (instTopologicalSpace : TopologicalSpace (RZ K)) = generateFrom (range basic) := rfl
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → RZ K} :
    Continuous f ↔ ∀ x, IsOpen (f ⁻¹' basic x) := by
  rw [subbasis, continuous_generateFrom_iff, forall_mem_range]
theorem specializes_iff {v w : RZ K} : v ⤳ w ↔ w.1 ≤ v.1 := by
  rw [specializes_iff_subbasis subbasis, forall_mem_range]
  exact ⟨fun h x hx => h x hx, fun h _ hx => h hx⟩
instance : T0Space (RZ K) := (t0Space_iff_inseparable _).mpr fun _ _ h =>
  equiv.injective (le_antisymm (specializes_iff.mp h.symm.specializes)
    (specializes_iff.mp h.specializes))
theorem basic_union_inv (x : K) : basic x ∪ basic (x⁻¹) = univ :=
  eq_univ_of_forall fun v => v.1.mem_or_inv_mem x
private theorem ufp (u : Ultrafilter (RZ K)) :
    ∃ v, ∀ s ∈ range basic, v ∈ s ↔ s ∈ u := by
  let V : ValuationSubring K :=
    { carrier := {x | ∀ᶠ (v : RZ K) in u, x ∈ v.1}
      zero_mem' := show ∀ᶠ (v : RZ K) in u, (0 : K) ∈ v.1 from .of_forall fun v => v.1.zero_mem
      one_mem' := show ∀ᶠ (v : RZ K) in u, (1 : K) ∈ v.1 from .of_forall fun v => v.1.one_mem, add_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.add_mem x y h.1 h.2
      mul_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.mul_mem x y h.1 h.2
      neg_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x} hx => hx.mono fun v h => v.1.neg_mem x h
      mem_or_inv_mem' := fun x => show basic x ∈ u ∨ basic x⁻¹ ∈ u from Ultrafilter.union_mem_iff.mp <| by
        rw [basic_union_inv]
        exact Filter.univ_mem }
  refine ⟨⟨V⟩, ?_⟩
  rintro _ ⟨_, rfl⟩
  exact Iff.rfl
instance : SpectralSpace (RZ K) := spectralSpace_of_subbasis subbasis ufp
theorem isCompact_basic (x : K) : IsCompact (basic x) :=
  isCompact_of_subbasis subbasis ufp (mem_range_self x)
theorem isPatchClosed_basic (x : K) : IsPatchClosed (basic x) :=
  isPatchClosed_of_isOpen (isOpen_basic x) (isCompact_basic x)
theorem isSpectralMap_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] {f : X → RZ K} :
    IsSpectralMap f ↔ ∀ x, IsOpen (f ⁻¹' basic x) ∧ IsCompact (f ⁻¹' basic x) :=
  ⟨fun h x => ⟨(isOpen_basic x).preimage h.continuous,
      h.isCompact_preimage_of_isOpen (isOpen_basic x) (isCompact_basic x)⟩,
    fun h => isSpectralMap_of_subbasis subbasis (forall_mem_range.mpr h)⟩
theorem over_eq (S : Set K) : valuationsOver S = ⋂ x ∈ S, basic x :=
  ext fun _ => by rw [mem_iInter₂]; exact Iff.rfl
theorem isPatchClosed_over (S : Set K) : IsPatchClosed (valuationsOver S) := by
  rw [over_eq]
  exact isPatchClosed_iInter fun x => isPatchClosed_iInter fun _ => isPatchClosed_basic x
instance (S : Set K) : SpectralSpace (valuationsOver S) := (isPatchClosed_over S).spectralSpace
theorem isCompact_over (S : Set K) : IsCompact (valuationsOver S) :=
  (isPatchClosed_over S).isCompact
theorem isOpen_over {S : Set K} (hS : S.Finite) : IsOpen (valuationsOver S) := by
  rw [over_eq]
  exact hS.isOpen_biInter fun x _ => isOpen_basic x
@[simp] theorem over_empty : valuationsOver (∅ : Set K) = univ :=
  ext fun _ => iff_of_true (empty_subset _) trivial
@[simp] theorem over_singleton (x : K) : valuationsOver {x} = basic x :=
  ext fun _ => singleton_subset_iff
theorem over_union (S T : Set K) : valuationsOver (S ∪ T) = valuationsOver S ∩ valuationsOver T :=
  ext fun _ => union_subset_iff
theorem over_insert (x : K) (S : Set K) : valuationsOver (insert x S) = basic x ∩ valuationsOver S :=
  ext fun _ => insert_subset_iff
theorem over_anti : Antitone (valuationsOver (K := K)) :=
  fun _ _ h _ hv => subset_trans h hv
theorem over_stableUnderGeneralization (S : Set K) : StableUnderGeneralization (valuationsOver S) :=
  fun _ _ h hv _ hx => specializes_iff.mp h (hv hx)
theorem basis : IsTopologicalBasis (valuationsOver '' {S : Set K | S.Finite}) := by
  refine (isTopologicalBasis_of_subbasis (subbasis (K := K))).of_isOpen_of_subset ?_ ?_
  · rintro _ ⟨_, h, rfl⟩; exact isOpen_over h
  · rintro _ ⟨f, ⟨hf, hf'⟩, rfl⟩
    rw [← image_univ] at hf'
    obtain ⟨S, -, hS, rfl⟩ := hf.exists_subset_finite_image_eq hf'
    exact ⟨S, hS, (over_eq S).trans (sInter_image _ _).symm⟩
theorem hasBasis_nhds (v : RZ K) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v ∈ valuationsOver S) valuationsOver := by
  refine hasBasis_iff.mpr fun t => ?_
  rw [basis.mem_nhds_iff]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, hv, h⟩; exact ⟨S, ⟨hS, hv⟩, h⟩
  · rintro ⟨S, ⟨hS, hv⟩, h⟩; exact ⟨_, ⟨S, hS, rfl⟩, hv, h⟩
theorem hasBasis_nhds_sub {U : Set (RZ K)} (v : U) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v.1 ∈ valuationsOver S) (fun S => Subtype.val ⁻¹' valuationsOver S) := by
  rw [nhds_subtype]
  exact (hasBasis_nhds _).comap _
def generic : RZ K := ⟨⊤⟩
theorem generic_spec (v : RZ K) : generic ⤳ v :=
  specializes_iff.mpr (show _ ≤ ⊤ from le_top)
instance : IrreducibleSpace (RZ K) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (generic_spec v) (mem_univ v)).isIrreducible
def genericOver (S : Set K) : valuationsOver S := ⟨generic, fun _ _ => trivial⟩
theorem genericOver_spec {S : Set K} (v : valuationsOver S) : genericOver S ⤳ v :=
  IsInducing.subtypeVal.specializes_iff.mp (generic_spec v.1)
instance (S : Set K) : IrreducibleSpace (valuationsOver S) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (genericOver_spec v) (mem_univ v)).isIrreducible
def restrict (f : K →+* L) : C(RZ L, RZ K) where
  toFun v := ⟨v.1.comap f⟩
  continuous_toFun := continuous_iff.mpr (fun x => isOpen_basic (f x))
@[simp] theorem restrict_ring (f : K →+* L) (v : RZ L) :
    (restrict f v).1 = v.1.comap f := rfl
@[simp] theorem restrict_id : restrict (RingHom.id K) = ContinuousMap.id (RZ K) := rfl
@[simp] theorem restrict_comp (f : K →+* L) (g : L →+* M) :
    restrict (g.comp f) = (restrict f).comp (restrict g) := rfl
@[simp] theorem restrict_preimage_basic (f : K →+* L) (x : K) :
    restrict f ⁻¹' basic x = basic (f x) := rfl
@[simp] theorem restrict_preimage_over (f : K →+* L) (S : Set K) :
    restrict f ⁻¹' valuationsOver S = valuationsOver (f '' S) :=
  Set.ext fun _ => by
    rw [mem_preimage, mem_over, mem_over, image_subset_iff]
    exact Iff.rfl
theorem isSpectralMap_restrict (f : K →+* L) : IsSpectralMap (restrict f) :=
  isSpectralMap_iff.mpr fun x => ⟨isOpen_basic (f x), isCompact_basic (f x)⟩
def map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    C(valuationsOver T, valuationsOver S) where
  toFun v := ⟨restrict f v.1, fun _ hx => v.2 (h hx)⟩
  continuous_toFun := ((restrict f).continuous.comp continuous_subtype_val).subtype_mk _
@[simp] theorem map_val {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T)
    (v : valuationsOver T) : (map f h v).1 = restrict f v.1 := rfl
theorem isSpectralMap_map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    IsSpectralMap (map f h) :=
  isSpectralMap_of_comp .subtypeVal
    ((isSpectralMap_restrict f).comp (isPatchClosed_over T).isSpectralMap)
section
open ValuationSubring
variable {A : ValuationSubring K} {B : ValuationSubring L}
theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]
theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have e : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_TFAE g).out 1 4
  rw [e]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap, he,
      coe_mem_nonunits_iff]
    exact hx
def valuationMap (f : K →+* L) (h : A ≤ B.comap f) : A →+* B :=
  (f.comp A.subtype).codRestrict B (fun x => h x.2)
@[simp] theorem valuationMap_apply (f : K →+* L) (h : A ≤ B.comap f) (x : A) :
    (valuationMap f h x : L) = f x := rfl
instance (f : K →+* L) : IsLocalHom (valuationMap (A := B.comap f) f le_rfl) :=
  (local_iff f _ (fun _ => rfl)).mpr rfl
theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩
end
theorem restrict_surjective (f : K →+* L) : Function.Surjective (restrict f) := fun v =>
  let ⟨W, h⟩ := exists_extension f v.1
  ⟨⟨W⟩, equiv.injective h⟩
theorem map_surjective (f : K →+* L) (S : Set K) :
    Function.Surjective (map f (mapsTo_image f S)) := by
  intro v
  obtain ⟨w, hw⟩ := restrict_surjective f v.1
  have : w ∈ valuationsOver (f '' S) := by
    rw [← restrict_preimage_over, mem_preimage, hw]
    exact v.2
  exact ⟨⟨w, this⟩, Subtype.ext hw⟩
def regular (U : Set (RZ K)) : Subring K := {
  carrier := {x | ∀ v ∈ U, x ∈ v.1}
  zero_mem' v _ := v.1.zero_mem
  one_mem' v _ := v.1.one_mem, add_mem' ha hb v hv := v.1.add_mem _ _ (ha v hv) (hb v hv)
  neg_mem' ha v hv := v.1.neg_mem _ (ha v hv)
  mul_mem' ha hb v hv := v.1.mul_mem _ _ (ha v hv) (hb v hv)
}
theorem mem_regular {U : Set (RZ K)} {x : K} :
    x ∈ regular U ↔ ∀ v ∈ U, x ∈ v.1 := Iff.rfl
theorem regular_anti : Antitone (regular (K := K)) :=
  fun _ _ h _ hx v hv => hx v (h hv)
theorem over_regular {U : Set (RZ K)} {S : Set K} :
    U ⊆ valuationsOver S ↔ S ⊆ regular U :=
  ⟨fun h _ hx _ hv => h hv hx, fun h _ hv _ hx => h hx _ hv⟩
theorem subset_regular_over (S : Set K) : S ⊆ regular (valuationsOver S) :=
  over_regular.mp subset_rfl
theorem over_regular_over (S : Set K) : valuationsOver (regular (valuationsOver S) : Set K) = valuationsOver S :=
  (over_anti (subset_regular_over S)).antisymm (over_regular.mpr subset_rfl)
@[simp] theorem over_closure (S : Set K) :
    valuationsOver (Subring.closure S : Set K) = valuationsOver S :=
  Set.ext fun v => Subring.closure_le (t := v.1.toSubring)
theorem regular_over_eq (S : Set K) :
    regular (valuationsOver S) = (integralClosure (Subring.closure S) K).toSubring := by
  rw [← iInf_valuationSubring_superset]
  refine SetLike.ext fun x => ?_
  rw [mem_regular, Subring.mem_iInf]
  exact ⟨fun h v => h ⟨v.1⟩ v.2, fun h v hv => h ⟨v.1, hv⟩⟩
theorem mem_regular_over {S : Set K} {x : K} :
    x ∈ regular (valuationsOver S) ↔ IsIntegral (Subring.closure S) x := by
  rw [regular_over_eq]
  exact mem_integralClosure_iff _ _
theorem mem_regular_over_subring {S : Subring K} {x : K} :
    x ∈ regular (valuationsOver (S : Set K)) ↔ IsIntegral S x := by
  rw [mem_regular_over, Subring.closure_eq]
@[simp] theorem regular_over_valuation (V : ValuationSubring K) :
    regular (valuationsOver (V : Set K)) = V.toSubring :=
  le_antisymm (fun _ hx => hx ⟨V⟩ (fun _ h => h)) (subset_regular_over (V : Set K))
theorem regular_restrict (f : K →+* L) (U : Set (RZ L)) :
    regular (restrict f '' U) = (regular U).comap f := by
  refine SetLike.ext fun x => ?_
  rw [mem_regular, forall_mem_image]
  exact Iff.rfl
theorem regular_restrict_over (f : K →+* L) (S : Set K) :
    regular (valuationsOver S) = (regular (valuationsOver (f '' S))).comap f := by
  rw [← regular_restrict, ← restrict_preimage_over,
    image_preimage_eq _ (restrict_surjective f)]
end RZ
end OAI.NumberTheory.Transcendence
end
end
end

-- OAI.NumberTheory.Transcendence.Deep.RZ.Place
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.RZ
structure Place (K L : Type*) [Field K] [Field L] where
  graph : Subring (K × L)
  functional : ∀ {x y z}, (x, y) ∈ graph → (x, z) ∈ graph → y = z
  complete : ∀ x, (∃ y, (x, y) ∈ graph) ∨ (x⁻¹, 0) ∈ graph
namespace Place
variable {K L M N : Type*} [Field K] [Field L] [Field M] [Field N]
variable {x x' : K} {y y' : L} {z : M}
def Maps (p : Place K L) (x : K) (y : L) : Prop := (x, y) ∈ p.graph
section
variable {p : Place K L}
lemma Maps.unique (h : p.Maps x y) (h' : p.Maps x y') : y = y' :=
  p.functional h h'
lemma zero (p : Place K L) : p.Maps 0 0 := p.graph.zero_mem
lemma one (p : Place K L) : p.Maps 1 1 := p.graph.one_mem
lemma Maps.add (h : p.Maps x y) (h' : p.Maps x' y') : p.Maps (x + x') (y + y') :=
  p.graph.add_mem h h'
lemma Maps.neg (h : p.Maps x y) : p.Maps (-x) (-y) :=
  p.graph.neg_mem h
lemma Maps.sub (h : p.Maps x y) (h' : p.Maps x' y') : p.Maps (x - x') (y - y') :=
  p.graph.sub_mem h h'
lemma Maps.mul (h : p.Maps x y) (h' : p.Maps x' y') : p.Maps (x * x') (y * y') :=
  p.graph.mul_mem h h'
lemma Maps.pow (h : p.Maps x y) (n : ℕ) : p.Maps (x ^ n) (y ^ n) :=
  p.graph.pow_mem h n
lemma Maps.ne_zero (h : p.Maps x y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hy (h.unique p.zero)
lemma Maps.not_inv_zero (h : p.Maps x y) (hx : x ≠ 0) : ¬ p.Maps x⁻¹ 0 := by
  intro h'
  have k := h.mul h'
  rw [mul_zero, mul_inv_cancel₀ hx] at k
  exact one_ne_zero (p.one.unique k)
lemma Maps.inv (h : p.Maps x y) (hy : y ≠ 0) : p.Maps x⁻¹ y⁻¹ := by
  obtain (⟨w, hw⟩ | hx) := p.complete x⁻¹
  · have k := h.mul hw
    rw [mul_inv_cancel₀ (h.ne_zero hy)] at k
    rw [inv_eq_of_mul_eq_one_right (k.unique p.one)]
    exact hw
  · rw [inv_inv] at hx
    exact (hy (h.unique hx)).elim
end
lemma ext {p q : Place K L} (h : ∀ ⦃x y⦄, p.Maps x y → q.Maps x y) : p = q := by
  suffices e : p.graph = q.graph by cases p; cases q; cases e; rfl
  refine le_antisymm (fun _ hx => h hx) ?_
  rintro ⟨x, y⟩ hy
  change q.Maps x y at hy
  obtain ⟨z, hz⟩ : ∃ z, p.Maps x z := by
    obtain rfl | hx := eq_or_ne x 0
    · exact ⟨0, p.zero⟩
    · exact (p.complete x).resolve_right (fun hb => hy.not_inv_zero hx (h hb))
  exact hy.unique (h hz) ▸ hz
def ofHom (f : K →+* L) : Place K L where
  graph := {
    carrier := {xy | f xy.1 = xy.2}
    zero_mem' := map_zero f
    one_mem' := map_one f, add_mem' := by simp +contextual
    mul_mem' := by simp +contextual
    neg_mem' := by simp +contextual }
  functional h h' := Eq.trans (Eq.symm h) h'
  complete x := .inl ⟨f x, rfl⟩
@[simp] lemma ofHom_maps (f : K →+* L) : (ofHom f).Maps x y ↔ f x = y := Iff.rfl
def id (K : Type*) [Field K] : Place K K := ofHom (.id K)
@[simp] lemma id_maps : (id K).Maps x x' ↔ x = x' := Iff.rfl
def comp (q : Place L M) (p : Place K L) : Place K M where
  graph := {
    carrier := {xz | ∃ y, p.Maps xz.1 y ∧ q.Maps y xz.2}
    zero_mem' := ⟨0, p.zero, q.zero⟩
    one_mem' := ⟨1, p.one, q.one⟩, add_mem' := by
      rintro _ _ ⟨_, h, g⟩ ⟨_, h', g'⟩
      exact ⟨_, h.add h', g.add g'⟩
    mul_mem' := by
      rintro _ _ ⟨_, h, g⟩ ⟨_, h', g'⟩
      exact ⟨_, h.mul h', g.mul g'⟩
    neg_mem' := by
      rintro _ ⟨_, h, g⟩
      exact ⟨_, h.neg, g.neg⟩ }
  functional := by
    rintro x z z' ⟨y, h, g⟩ ⟨y', h', g'⟩
    obtain rfl := h.unique h'
    exact g.unique g'
  complete x := by
    obtain (⟨y, h⟩ | hx) := p.complete x
    · obtain rfl | hy := eq_or_ne y 0
      · exact .inl ⟨_, _, h, q.zero⟩
      obtain (⟨z, g⟩ | g) := q.complete y
      · exact .inl ⟨_, _, h, g⟩
      · exact .inr ⟨_, Maps.inv h hy, g⟩
    · exact .inr ⟨_, hx, q.zero⟩
@[simp] lemma comp_maps (q : Place L M) (p : Place K L) :
    (q.comp p).Maps x z ↔ ∃ y, p.Maps x y ∧ q.Maps y z := Iff.rfl
lemma Maps.trans {p : Place K L} {q : Place L M} (h : p.Maps x y) (g : q.Maps y z) :
    (q.comp p).Maps x z := ⟨_, h, g⟩
lemma comp_assoc (r : Place M N) (q : Place L M) (p : Place K L) :
    (r.comp q).comp p = r.comp (q.comp p) := by
  apply ext
  rintro _ _ ⟨_, h, _, g, k⟩
  exact ⟨_, ⟨_, h, g⟩, k⟩
@[simp] lemma id_comp (p : Place K L) : (id L).comp p = p := ext (by simp)
@[simp] lemma comp_id (p : Place K L) : p.comp (id K) = p := ext (by simp)
@[simp] lemma ofHom_comp (f : K →+* L) (g : L →+* M) :
    ofHom (g.comp f) = (ofHom g).comp (ofHom f) := ext (by simp)
lemma ofHom_injective : Function.Injective (ofHom (K := K) (L := L)) := by
  intro f g e
  ext x
  exact (ofHom_maps f).mp (e ▸ ((ofHom_maps g).mpr rfl))
def eval (p : Place K L) (x : K) : L := Classical.epsilon (p.Maps x)
lemma Maps.eval_eq {p : Place K L} (h : p.Maps x y) : p.eval x = y :=
  Maps.unique (Classical.epsilon_spec (show ∃ y, p.Maps x y from ⟨_, h⟩)) h
variable (p : Place K L)
def dom : ValuationSubring K := {
  carrier := {x | ∃ y, p.Maps x y}
  zero_mem' := ⟨_, p.zero⟩
  one_mem' := ⟨_, p.one⟩, add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.add g⟩
  mul_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.mul g⟩
  neg_mem' := by rintro _ ⟨_, h⟩; exact ⟨_, h.neg⟩
  mem_or_inv_mem' x := (p.complete x).imp_right (fun h => ⟨_, h⟩)
}
lemma mem_dom : x ∈ p.dom ↔ ∃ y, p.Maps x y := Iff.rfl
lemma maps_eval (hx : x ∈ p.dom) : p.Maps x (p.eval x) := Classical.epsilon_spec hx
lemma Maps.mem {p : Place K L} (h : p.Maps x y) : x ∈ p.dom := ⟨_, h⟩
def toHom : p.dom →+* L where
  toFun x := p.eval x
  map_zero' := p.zero.eval_eq
  map_one' := p.one.eval_eq
  map_add' x y := ((p.maps_eval x.2).add (p.maps_eval y.2)).eval_eq
  map_mul' x y := ((p.maps_eval x.2).mul (p.maps_eval y.2)).eval_eq
lemma maps_toHom (x : p.dom) : p.Maps x (p.toHom x) := p.maps_eval x.2
lemma maps_zero_of_nonunits (hx : x ∈ p.dom.nonunits) : p.Maps x 0 := by
  obtain (rfl | h) := (p.dom.mem_nonunits_iff_or).mp hx
  · exact p.zero
  simpa only [Maps, inv_inv] using (p.complete x⁻¹).resolve_left h
open IsLocalRing
instance : IsLocalHom p.toHom := by
  apply ((local_hom_TFAE p.toHom).out 1 4).mpr
  intro x hx
  rw [Ideal.mem_comap, (p.maps_toHom x).unique (p.maps_zero_of_nonunits
    (ValuationSubring.coe_mem_nonunits_iff.mpr hx))]
  exact Ideal.zero_mem _
section
variable {V : ValuationSubring K} (f : V →+* L) [IsLocalHom f]
def ofValuation : Place K L where
  graph := (V.subtype.prod f).range
  functional := by
    rintro x y z ⟨a, ha⟩ ⟨b, hb⟩
    have e : a = b := Subtype.ext ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
    subst b
    exact congrArg Prod.snd (ha.symm.trans hb)
  complete x := by
    by_cases hx : x ∈ V
    · exact .inl ⟨f ⟨x,hx⟩, ⟨x,hx⟩, rfl⟩
    obtain ⟨h,h'⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
      ((V.mem_nonunits_iff_or (x := x⁻¹)).mpr (.inr (by simpa)))
    refine .inr ⟨⟨_, h⟩, Prod.ext rfl ?_⟩
    change f ⟨_, h⟩ = 0
    by_contra hn
    exact h' (IsLocalHom.map_nonunit (f := f) _ (isUnit_iff_ne_zero.mpr hn))
lemma ofValuation_maps : (ofValuation f).Maps x y ↔ ∃ hx : x ∈ V, f ⟨x, hx⟩ = y := by
  constructor
  · rintro ⟨⟨a, h⟩, e⟩
    obtain rfl : a = x := congrArg Prod.fst e
    exact ⟨h, congrArg Prod.snd e⟩
  · rintro ⟨h, rfl⟩; exact ⟨⟨_, h⟩, rfl⟩
@[simp] lemma ofValuation_dom : (ofValuation f).dom = V := by
  ext; simp [mem_dom, ofValuation_maps]
end
@[simp] lemma ofValuation_toHom : ofValuation p.toHom = p := by
  apply ext
  intro x y h
  obtain ⟨hx, rfl⟩ := (ofValuation_maps _).mp h
  exact p.maps_toHom ⟨x, hx⟩
def res (V : ValuationSubring K) : Place K (ResidueField V) := ofValuation (residue V)
@[simp] lemma res_dom (V : ValuationSubring K) : (res V).dom = V := ofValuation_dom _
def comap (V : ValuationSubring L) : ValuationSubring K := ((res V).comp p).dom
lemma dom_comp_mem (q : Place L M) :
    x ∈ (q.comp p).dom ↔ ∃ y, p.Maps x y ∧ y ∈ q.dom := by
  constructor
  · rintro ⟨_, _, h, g⟩; exact ⟨_, h, g.mem⟩
  · rintro ⟨_, h, _, g⟩; exact ⟨_, _, h, g⟩
lemma mem_comap (V : ValuationSubring L) :
    x ∈ p.comap V ↔ ∃ y, p.Maps x y ∧ y ∈ V := by
  rw [comap, dom_comp_mem, res_dom]
lemma Maps.mem_comap {p : Place K L} (h : p.Maps x y) (V : ValuationSubring L) :
    x ∈ p.comap V ↔ y ∈ V := by
  rw [Place.mem_comap]
  constructor
  · rintro ⟨_, g, hy⟩; exact g.unique h ▸ hy
  · exact fun hy => ⟨_, h, hy⟩
lemma comap_le (V : ValuationSubring L) : p.comap V ≤ p.dom := by
  intro x hx
  obtain ⟨_, h, _⟩ := (p.mem_comap _).mp hx
  exact h.mem
lemma dom_comp (q : Place L M) : (q.comp p).dom = p.comap q.dom :=
  SetLike.ext (fun _ => by rw [dom_comp_mem, mem_comap])
lemma comap_comp (q : Place L M) (V : ValuationSubring M) :
    (q.comp p).comap V = p.comap (q.comap V) := by
  rw [comap, ← comp_assoc, dom_comp]
  rfl
@[simp] lemma comap_ofHom (f : K →+* L) (V : ValuationSubring L) :
    (ofHom f).comap V = V.comap f := by
  ext; simp [mem_comap]
lemma comap_isSpectralMap :
    IsSpectralMap (fun v : RZ L => (⟨p.comap v.1⟩ : RZ K)) := by
  apply isSpectralMap_iff.mpr
  intro x
  by_cases hx : x ∈ p.dom
  · obtain ⟨y, h⟩ := (p.mem_dom).mp hx
    have e : _ = basic y := Set.ext (fun v =>
      show v ∈ ((fun v : RZ L => (⟨p.comap v.1⟩ : RZ K)) ⁻¹' basic x) ↔ _ from
        h.mem_comap v.1)
    rw [e]; exact ⟨isOpen_basic y, isCompact_basic y⟩
  · have e : ((fun v : RZ L => (⟨p.comap v.1⟩ : RZ K)) ⁻¹' basic x) = ∅ :=
      Set.eq_empty_of_forall_notMem (fun v h => hx (p.comap_le v.1 h))
    rw [e]; exact ⟨isOpen_empty, isCompact_empty⟩
def rz : C(RZ L, RZ K) := ⟨_, p.comap_isSpectralMap.continuous⟩
lemma rz_comp (q : Place L M) : (q.comp p).rz = p.rz.comp q.rz :=
  ContinuousMap.ext (fun v => RZ.equiv.injective (p.comap_comp q v.1))
lemma rz_ofHom (f : K →+* L) : (ofHom f).rz = restrict f :=
  ContinuousMap.ext (fun v => RZ.equiv.injective (comap_ofHom f v.1))
section
variable {U : ValuationSubring K} {V : ValuationSubring L} (h : U ≤ p.comap V)
def hom : U →+* V :=
  (p.toHom.comp (Subring.inclusion (show U.toSubring ≤ p.dom.toSubring from
    h.trans (p.comap_le V)))).codRestrict V fun x =>
      ((p.maps_toHom _).mem_comap V).mp (h x.2)
lemma coe_hom (x : U) : (p.hom h x : L) = p.eval x := rfl
lemma maps_hom (x : U) : p.Maps x (p.hom h x) :=
  p.maps_eval (p.comap_le V (h x.2))
instance : IsLocalHom (p.hom (U := p.comap V) le_rfl) := by
  constructor
  rintro x hx
  have hx' : (p.hom le_rfl x : L) ∉ V.nonunits := fun hn =>
    ValuationSubring.coe_mem_nonunits_iff.mp hn hx
  rw [V.mem_nonunits_iff_or, not_or, not_not] at hx'
  by_contra h
  have h' : (x : K) ∈ (p.comap V).nonunits := ValuationSubring.coe_mem_nonunits_iff.mpr h
  have m := p.maps_hom le_rfl x
  exact ((p.comap V).mem_nonunits_iff_or.mp h').resolve_left (m.ne_zero hx'.1)
    (((m.inv hx'.1).mem_comap V).mpr hx'.2)
end
variable {A : Type*} [CommRing A]
private def Func (G : Subring (K × L)) : Prop := ∀ y, (0, y) ∈ G → y = 0
private lemma func_range (f : A →+* K) (g : A →+* L)
    (h : RingHom.ker f ≤ RingHom.ker g) : Func (f.prod g).range := by
  rintro y ⟨x, e⟩
  exact (show g x = y from congrArg Prod.snd e) ▸ h (show f x = 0 from congrArg Prod.fst e)
private lemma exists_maximal (G : Subring (K × L)) (hG : Func G) :
    ∃ G', G ≤ G' ∧ Maximal Func G' := by
  refine zorn_le_nonempty₀ {H | Func H} ?_ G hG
  intro c hc hch X hX
  have : Nonempty c := ⟨⟨X, hX⟩⟩
  refine ⟨⨆ H : c, H.1, ?_, fun H h => le_iSup (fun H : c => H.1) ⟨_, h⟩⟩
  intro y hy
  obtain ⟨H, h⟩ := (Subring.mem_iSup_of_directed hch.directedOn.directed_val).mp hy
  exact hc H.2 y h
variable [IsAlgClosed L]
lemma nonempty_algHom [Algebra K A] [Algebra K L] [Algebra.FiniteType K A]
    [Nontrivial A] : Nonempty (A →ₐ[K] L) := by
  obtain ⟨I, _⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K I)⟩
private lemma specializes_point {G : Subring (K × L)} (hG : Maximal Func G)
    [IsLocalRing A] (V : ValuationSubring K) (f : A →+* V) (g : A →+* L)
    [IsLocalHom f] [IsLocalHom g] (h : G ≤ ((V.subtype.comp f).prod g).range) (x : V) :
    ∃ y, (x.val, y) ∈ G ∧ (residue V x = 0 → y = 0) := by
  let := (ResidueField.map f).toAlgebra
  let := (ResidueField.lift g).toAlgebra
  let C := Algebra.adjoin (ResidueField A) {residue V x}
  have := C.fg_iff_finiteType.mp ⟨{residue V x}, by rw [Finset.coe_singleton]⟩
  obtain ⟨e⟩ : Nonempty (C →ₐ[ResidueField A] L) := nonempty_algHom
  let S := C.toSubring.comap (residue V)
  let i := V.subtype.comp S.subtype
  let j := e.toRingHom.comp (((residue V).comp S.subtype).codRestrict C (fun z => z.2))
  have le : (i.prod j).range ≤ G := by
    refine hG.2 (func_range i j ?_) (h.trans ?_)
    · intro z hz
      have : z = 0 := Subtype.ext (Subtype.ext hz)
      exact this ▸ Ideal.zero_mem _
    · rintro _ ⟨a, rfl⟩
      have e₁ : residue V (f a) = algebraMap (ResidueField A) (ResidueField V) (residue A a) :=
        (ResidueField.map_residue _ _).symm
      have ha : residue V (f a) ∈ C := by rw [e₁]; exact C.algebraMap_mem _
      refine ⟨⟨f a, ha⟩, Prod.ext rfl ?_⟩
      change e ⟨_, ha⟩ = g a
      rw [show (⟨_, ha⟩ : C) = algebraMap (ResidueField A) C (residue A a) from
        Subtype.ext e₁, e.commutes]
      rfl
  have hx : residue V x ∈ C := Algebra.subset_adjoin (Set.mem_singleton _)
  exact ⟨e ⟨_, hx⟩, le ⟨⟨x, hx⟩, rfl⟩, fun h =>
    (congrArg e (show (⟨_, hx⟩ : C) = 0 from Subtype.ext h)).trans (map_zero e)⟩
private lemma complete_local {G : Subring (K × L)} (hG : Maximal Func G)
    [IsLocalRing A] (f : A →+* K) (g : A →+* L) [IsLocalHom g]
    (h : G ≤ (f.prod g).range) (x : K) :
    (∃ y, (x, y) ∈ G) ∨ (x⁻¹, 0) ∈ G := by
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have : IsLocalHom (f.codRestrict V hV) := hloc
  have aux := specializes_point hG V (f.codRestrict V hV) g h
  by_cases hx : x ∈ V
  · obtain ⟨y, hy, _⟩ := aux ⟨x, hx⟩
    exact .inl ⟨_, hy⟩
  · have hn : x⁻¹ ∈ V.nonunits :=
      V.mem_nonunits_iff_or.mpr (.inr (by simpa))
    obtain ⟨ha, hb⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hn
    obtain ⟨y, hy, hy0⟩ := aux ⟨_, ha⟩
    obtain rfl := hy0 ((residue_eq_zero_iff _).mpr hb)
    exact .inr hy
private lemma complete_maximal {G : Subring (K × L)} (hG : Maximal Func G)
    (x : K) : (∃ y, (x, y) ∈ G) ∨ (x⁻¹, 0) ∈ G := by
  let f := (RingHom.fst K L).comp G.subtype
  let g := (RingHom.snd K L).comp G.subtype
  let P := RingHom.ker g
  have : P.IsPrime := RingHom.ker_isPrime g
  have hg : ∀ s : P.primeCompl, IsUnit (g s) :=
    fun s => isUnit_iff_ne_zero.mpr s.2
  have hf : ∀ s : P.primeCompl, IsUnit (f s) := by
    intro s
    refine isUnit_iff_ne_zero.mpr (fun e => s.2 (hG.1 (g s) ?_))
    rw [← e]; exact s.1.2
  let B := Localization.AtPrime P
  let g' : B →+* L := IsLocalization.lift hg
  have : IsLocalHom g' := by
    constructor
    intro b hb
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj P.primeCompl b
    have hu : IsUnit (g a) := by
      rw [← IsLocalization.lift_eq (S := B) hg a, ← e, map_mul]
      exact hb.mul ((IsLocalization.map_units B s).map g')
    have hu' : IsUnit (algebraMap G B a) :=
      IsLocalization.map_units B (⟨a, hu.ne_zero⟩ : P.primeCompl)
    exact isUnit_of_mul_isUnit_left (e ▸ hu')
  refine complete_local hG (IsLocalization.lift hf) g' ?_ x
  intro a ha
  exact ⟨algebraMap G B ⟨a, ha⟩, Prod.ext (IsLocalization.lift_eq _ _) (IsLocalization.lift_eq _ _)⟩
theorem exists_maps (f : A →+* K) (g : A →+* L) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ p : Place K L, ∀ a, p.Maps (f a) (g a) := by
  obtain ⟨G, le, hm⟩ := exists_maximal _ (func_range f g h)
  refine ⟨⟨G, ?_, complete_maximal hm⟩, fun a => le ⟨_, rfl⟩⟩
  intro x y z hy hz
  refine sub_eq_zero.mp (hm.1 _ ?_)
  rw [← sub_self x]; exact G.sub_mem hy hz
theorem exists_maps_of_injective (f : A →+* K) (g : A →+* L) (hf : Function.Injective f) :
    ∃ p : Place K L, ∀ a, p.Maps (f a) (g a) :=
  exists_maps f g (by rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]; exact bot_le)
theorem exists_extension (f : K →+* M) :
    ∃ q : Place M L, q.comp (ofHom f) = p := by
  obtain ⟨q, h⟩ := exists_maps_of_injective (f.comp p.dom.subtype) p.toHom
    (f.injective.comp Subtype.val_injective)
  refine ⟨q, Eq.symm (ext ?_)⟩
  intro x y hy
  exact ⟨_, (ofHom_maps f).mpr rfl, hy.unique (p.maps_toHom ⟨x, hy.mem⟩) ▸ h ⟨x, hy.mem⟩⟩
end Place
end OAI.NumberTheory.Transcendence.RZ
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Normalization
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
variable {F : Type} [Field F] [Algebra K F]
open OAI.NumberTheory.Transcendence
private theorem inverse_not_mem (p : RZ.Place F K)
    (h : ∀ a, p.Maps (algebraMap K F a) a)
    {x : F} {b : K} (hx : p.Maps x b) (hne : x - algebraMap K F b ≠ 0) :
    (x - algebraMap K F b)⁻¹ ∉ p.dom := by
  rintro ⟨y, hy⟩
  have h₁ := (hx.sub (h b)).mul hy
  rw [mul_inv_cancel₀ hne, sub_self, zero_mul] at h₁
  exact zero_ne_one (h₁.unique p.one)
theorem exists_extends [IsCurve F] [PlaceTheory] {A : Type*} [CommRing A] [Algebra K A]
    (i : A →ₐ[K] F) (hi : Function.Injective i) (f : A →ₐ[K] K) :
    ∃ P : Place F, ∀ x, P.Reg (i x) ∧ P.res (i x) = f x := by
  obtain ⟨p, hp⟩ := RZ.Place.exists_maps_of_injective i.toRingHom f.toRingHom hi
  change ∀ x, p.Maps (i x) (f x) at hp
  have h (a) : p.Maps (algebraMap K F a) a := by
    simpa using hp (algebraMap K A a)
  have hproper : p.dom ≠ ⊤ := by
    intro e
    obtain ⟨t, ht, -⟩ := IsCurve.exists_nonconstant_finite (F := F)
    have ht' := p.maps_eval (x := t) (by rw [e]; trivial)
    exact inverse_not_mem p h ht' (sub_ne_zero.mpr fun h => ht ⟨_, h.symm⟩)
      (by rw [e]; trivial)
  obtain ⟨P, hP⟩ := place_of_not_top p.dom hproper (fun a => (h a).mem)
  refine ⟨P, fun x => ⟨(hP _).mpr (hp x).mem, P.res_eq_of_van_sub ?_⟩⟩
  apply or_iff_not_imp_left.mpr
  intro hne
  rw [← not_le, ← P.reg_inv_iff, hP]
  exact inverse_not_mem p h (hp x) hne
end OAI.NumberTheory.Vojta.Unbounded.Four
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Places
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve
open MvPolynomial Filter
variable (s : Curve)
private lemma res_f [PlaceTheory] (P : Place s.Fn) (hr : ∀ i, P.Reg (s.χ i)) :
    P.res ∘ s.f = coords (P.res ∘ s.χ) := by
  funext i
  have h := P.res_mv hr (coords X i)
  rw [map_coords, map_coords,
    show aeval s.χ ∘ X = s.χ from funext (aeval_X _),
    show eval _ ∘ X = P.res ∘ s.χ from funext fun _ => eval_X ..] at h
  exact h
lemma exists_lift [PlaceTheory] {x} (hx : x ∈ locus s.poly) :
    ∃ P : Place s.Fn, P.res ∘ s.f = coords x := by
  let g := Ideal.Quotient.liftₐ s.ideal (aeval x) fun q hq ↦ by
    rw [aeval_eq_eval]
    exact (locus_subset_of_dvd (Ideal.mem_span_singleton.mp hq) hx).2
  obtain ⟨P, hP⟩ := exists_extends (IsScalarTower.toAlgHom K s.CoordRing s.Fn)
    (IsFractionRing.injective ..) g
  have hr : ∀ i, P.Reg (s.χ i) := fun i ↦ (hP _).1
  have he : P.res ∘ s.χ = x := by
    funext i
    exact (hP _).2.trans (aeval_X x i)
  exact ⟨P, by rw [res_f s P hr, he]⟩
private lemma eventually_reg_χ [FinitenessOfSupport] :
    ∀ᶠ P : Place s.Fn in cofinite, ∀ i, P.Reg (s.χ i) :=
  eventually_all.mpr fun _ ↦ eventually_reg _
lemma eventually_res [FinitenessOfSupport] :
    ∀ᶠ P : Place s.Fn in cofinite, P.res ∘ s.χ ∈ locus s.poly ∧
      P.res ∘ s.f = coords (P.res ∘ s.χ) := by
  have hn : ∀ᶠ P : Place s.Fn in cofinite, ∀ i, P.res (s.f i) ≠ 0 :=
    eventually_all.mpr fun i ↦ eventually_res_ne_zero (s.f_ne_zero i)
  filter_upwards [eventually_reg_χ s, hn] with P hr hn
  refine ⟨⟨?_, ?_⟩, res_f s P hr⟩
  · unfold U
    rw [← res_f s P hr]
    exact hn
  · rw [← P.res_mv hr, s.aeval_poly, P.res_zero]
variable [DivisorTheory]
lemma frequently_res_iff (p : Poly) :
    (∃ᶠ P : Place s.Fn in cofinite, eval (P.res ∘ s.χ) p = 0) ↔ s.poly ∣ p := by
  constructor
  · contrapose
    intro hd
    rw [not_frequently]
    rw [← s.aeval_ker] at hd
    filter_upwards [eventually_reg_χ s, eventually_res_ne_zero hd] with P hr hn
    rwa [← P.res_mv hr]
  · intro hd
    exact s.eventually_res.frequently.mono fun _ h ↦ (locus_subset_of_dvd hd h.1).2
lemma dvd_of_locus_subset {p} (h : locus s.poly ⊆ locus p) : s.poly ∣ p :=
  (s.frequently_res_iff p).mp
    (s.eventually_res.frequently.mono fun _ hP ↦ (h hP.1).2)
end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.Arith
variable {F : Type} [Field F] [Algebra K F]
namespace CurveHeight
def parameter (P : Place F) : F := Classical.epsilon fun x => P.ord x = 1
def singlePole (P : Place F) : F := Classical.epsilon fun x =>
  P.ord x < 0 ∧ ∀ Q : Place F, Q ≠ P → 0 ≤ Q.ord x
def ld (x : F) (P : Place F) (v : Emb K) : ℝ := Real.log (v.abv (P.res x))
def detector (P Q : Place F) (v : Emb K) : ℝ :=
  max 0 (min (-ld (parameter P) Q v) (ld (singlePole P) Q v))
def loc (Q : Place F) : Divisor F →+ (Emb K → ℝ) :=
  Finsupp.liftAddHom fun P =>
    AddMonoidHom.mk' (fun n => n • detector P Q) (fun _ _ => add_smul ..)
end CurveHeight
def divHt (Q : Place F) : Divisor F →+ ℝ :=
  (Emb.mean K).toAddMonoidHom.comp (CurveHeight.loc Q)
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightProperties
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.Arith Filter
class HeightMachine : Prop where
  divHt_nonneg {F : Type} [Field F] [Algebra K F] [IsCurve F] (P : Place F)
      {D : Divisor F} (hD : 0 ≤ D) :
    0 ≤ divHt P D
  divHt_lineDiv {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ C, ∀ P : Place F, |divHt P (lineDiv x) - hgt (fun i => P.res (x i))| ≤ C
  divHt_poles {F : Type} [Field F] [Algebra K F] [IsCurve F] (x : F) :
    ∃ C, ∀ P : Place F, |divHt P (poles x) - height (P.res x)| ≤ C
  divHt_divs {F : Type} [Field F] [Algebra K F] [IsCurve F] (x : F) :
    ∃ C, ∀ P : Place F, |divHt P (divs x)| ≤ C
  divHt_equiv {F : Type} [Field F] [Algebra K F] [IsCurve F]
      (σ : F ≃ₐ[K] F) (j : Place F ≃ Place F)
      (hord : ∀ P x, (j P).ord x = P.ord (σ x))
      (hres : ∀ P x, (j P).res x = P.res (σ x))
      (D D' : Divisor F) (hD : ∀ P, D' P = D (j P)) :
    ∃ C, ∀ P : Place F, |divHt (j P) D - divHt P D'| ≤ C
  divHt_lower {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι : Type} [Fintype ι] (D : ι → Divisor F) (c : ι → ℝ)
      (hD : 0 < ∑ i, c i * deg (D i)) :
    ∃ C, ∀ P : Place F, C ≤ ∑ i, c i * divHt P (D i)
  rad_compare {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
      (D : Divisor F) (hD : 0 ≤ D) (hs : marks x ⊆ marks y ∪ D.support) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ z ∈ s, P.res z ∈ E) →
      rad E (fun i => P.res (x i)) ≤ rad E (fun i => P.res (y i)) + divHt P D + C
  rad_compare_save {F : Type} [Field F] [Algebra K F] [IsCurve F]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
      (D : Divisor F) (hD : 0 ≤ D) (hs : marks x ⊆ marks y ∪ D.support)
      (p : Nat.Primes) (z : F) (m : ℕ) (hm : 0 < m) (hz : poles z ≤ m • D) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place F in cofinite, ∀ (E : Num) [NumberField E],
      (∀ a ∈ s, P.res a ∈ E) → ∀ M : ℝ,
      (∀ v : Emb K, v.base = some p → M ≤ Real.log (v.abv (P.res z))) →
      rad E (fun i => P.res (x i)) ≤ rad E (fun i => P.res (y i)) + divHt P D - M / m + C
  res_mem {F : Type} [Field F] [Algebra K F] [IsCurve F]
      (S : Set F) (hS : IntermediateField.adjoin K S = ⊤)
      (s : Finset F) :
    ∃ E₀ : Num, NumberField E₀ ∧
      ∀ᶠ P : Place F in cofinite, ∀ E ≥ E₀, (∀ x ∈ S, P.res x ∈ E) → ∀ x ∈ s, P.res x ∈ E
export HeightMachine (divHt_nonneg divHt_lineDiv divHt_poles divHt_divs divHt_equiv divHt_lower
  rad_compare rad_compare_save)
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

