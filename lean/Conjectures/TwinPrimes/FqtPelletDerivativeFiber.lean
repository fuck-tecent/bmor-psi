import Mathlib
import Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg

/- The definitions of monic strata and prime support and the valuation identity
   are from susuqqim, FqtBezoutUnitsAndProgressionAvg, 37ea8a2a7abf1c6890c8863b0751a780c1d40e31.
   The factorization follows the frozen outline of J. D. Lichtman,
   TwinGoldFqt 67d6ad6, section 4. -/

open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace FqtPellet
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
lemma char_odd (h : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro he
  have : CharP F 2 := he ▸ ringChar.charP F
  obtain ⟨n,_,hn⟩ := FiniteField.card F 2
  have hd : 2 ∣ Fintype.card F := hn.symm ▸ dvd_pow_self _ n.ne_zero
  exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hd)

lemma char_int {x : F} {z : ℤ} (ho : Odd (Fintype.card F)) (hx : x ≠ 0)
    (hz : z ^ 2 = 1) (he : x ^ (Fintype.card F / 2) = (z : F)) :
    quadraticChar F x = z := by
  have hc := Ring.neg_one_ne_one_of_char_ne_two (char_odd ho)
  have hcast : ((quadraticChar F x : ℤ) : F) = (z : F) :=
    (quadraticChar_eq_pow_of_char_ne_two' (char_odd ho) x).trans he
  rcases quadraticChar_dichotomy hx with ha | ha <;>
    rcases sq_eq_one_iff.mp hz with hb | hb <;>
    rw [ha,hb] at hcast ⊢ <;> norm_num at hcast ⊢
  · exact hc hcast.symm
  · exact hc hcast

omit [Fintype F] [DecidableEq F] in
lemma rotate_pow {d q : ℕ} (x : F) (hq : x ^ (q ^ d) = x) (j : Fin d) :
    (x ^ (q ^ j.val)) ^ q = x ^ (q ^ (finRotate d j).val) := by
  rw [← pow_mul, ← pow_succ]
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    obtain ⟨j,hj⟩ := j
    by_cases h : j < d
    · rw [finRotate_of_lt h]
    · have he : j = d := by omega
      subst j
      rw [finRotate_last']
      simpa using hq

section Extension

variable {E : Type} [Field E] [Fintype E] [Algebra F E] [Module.Finite F E]

-- The trace matrix factors through a matrix whose columns Frobenius rotates cyclically.
lemma discr_basis (ho : Odd (Fintype.card F)) {d : ℕ} (b : Module.Basis (Fin d) F E) :
    quadraticChar F (Algebra.discr F b) = (-1 : ℤ) ^ (d - 1) := by
  have hd : Module.finrank F E = d := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hq : Fintype.card E = Fintype.card F ^ d := by
    rw [Module.card_eq_pow_finrank (K:=F),hd]
  let M : Matrix (Fin d) (Fin d) E :=
    Matrix.of (fun i j => b i ^ (Fintype.card F ^ j.val))
  have htr : (algebraMap F E).mapMatrix (Algebra.traceMatrix F b) =
      M * M.transpose := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, FiniteField.algebraMap_trace_eq_sum_pow, hd, Nat.card_eq_fintype_card,
      Finset.sum_range, Matrix.mul_apply, Matrix.transpose_apply,M, Matrix.of_apply,mul_pow]
  have hsq : algebraMap F E (Algebra.discr F b) = M.det ^ 2 := by
    rw [Algebra.discr_def,RingHom.map_det,htr,Matrix.det_mul,Matrix.det_transpose,sq]
  have hne := Algebra.discr_not_zero_of_basis F b
  have hm : M.det ≠ 0 := by
    intro he
    exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr hne
      (hsq.trans (by rw [he]; simp))
  let fr := (FiniteField.frobeniusAlgHom F E).toRingHom
  have hfr : fr.mapMatrix M = M.submatrix id (finRotate d) := by
    ext i j
    change (b i ^ (Fintype.card F ^ j.val)) ^ (Fintype.card F) =
      b i ^ (Fintype.card F ^ (finRotate d j).val)
    exact rotate_pow (b i) (by rw [← hq,FiniteField.pow_card]) j
  have hdet : M.det ^ (Fintype.card F) = (-1 : E) ^ (d-1) * M.det := by
    change fr M.det = _
    rw [RingHom.map_det,hfr,Matrix.det_permute']
    simp
  apply char_int ho hne
  · rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  apply (algebraMap F E).injective
  rw [map_pow,hsq,← pow_mul,Nat.two_mul_odd_div_two (Nat.odd_iff.mp ho)]
  push_cast
  apply mul_right_cancel₀ hm
  rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  exact hdet


lemma norm_character [DecidableEq E] (ho : Odd (Fintype.card F)) (x : E) :
    quadraticChar F (Algebra.norm F x) = quadraticChar E x := by
  by_cases hx : x = 0
  · simp [hx]
  have hcard : Fintype.card E = Fintype.card F ^ Module.finrank F E :=
    Module.card_eq_pow_finrank
  have ho' : Odd (Fintype.card E) := hcard.symm ▸ ho.pow
  apply char_int ho (Algebra.norm_ne_zero_iff.mpr hx) (quadraticChar_sq_one hx)
  apply (algebraMap F E).injective
  rw [map_pow,FiniteField.algebraMap_norm_eq_pow,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,← pow_mul,map_intCast,quadraticChar_eq_pow_of_char_ne_two' (char_odd ho')]
  have hdvd : Fintype.card F - 1 ∣ Fintype.card E - 1 := by
    rw [hcard]; exact Nat.sub_one_dvd_pow_sub_one _ _
  have hmul := Nat.div_mul_cancel hdvd
  have h1 := Nat.two_mul_odd_div_two (Nat.odd_iff.mp ho)
  have h2 := Nat.two_mul_odd_div_two (Nat.odd_iff.mp ho')
  nth_rw 2 [← h1] at hmul
  congr 1
  nlinarith

-- Identify the resultant with the norm by matching embeddings with distinct roots.
omit [DecidableEq F] in
lemma resultant_norm (b : PowerBasis F E) (g : Polynomial F) :
    (minpoly F b.gen).resultant g = Algebra.norm F (aeval b.gen g) := by
  let L := AlgebraicClosure E
  let i := algebraMap F L
  let f := minpoly F b.gen
  have hm : f.Monic := minpoly.monic b.isIntegral_gen
  have hn : (f.map i).roots.Nodup :=
    nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable F b.gen))
  have hres : i (f.resultant g) = ((f.map i).roots.map (fun y => (g.map i).eval y)).prod := by
    have he := resultant_eq_prod_eval (f.map i) (g.map i) g.natDegree
      (natDegree_map i).le (IsAlgClosed.splits _)
    rw [natDegree_map,(hm.map i).leadingCoeff,one_pow,one_mul,resultant_map_map] at he
    exact he
  apply i.injective
  rw [hres,← Finset.prod_mk _ hn,Algebra.norm_eq_prod_embeddings F L]
  symm
  refine prod_bij (fun σ _ => σ b.gen) ?_ ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_mk,mem_roots (hm.map i).ne_zero,IsRoot.def]
    rw [eval_map_algebraMap,aeval_algHom_apply]
    simp [f]
  · intro σ _ τ _ he
    exact b.algHom_ext he
  · intro y hy
    rw [Finset.mem_mk,mem_roots (hm.map i).ne_zero,IsRoot.def] at hy
    rw [eval_map_algebraMap] at hy
    exact ⟨b.lift y hy,mem_univ _,b.lift_gen y hy⟩
  · intro σ _
    rw [eval_map_algebraMap,aeval_algHom_apply]

end Extension


section Resultants
omit [Fintype F] [DecidableEq F]

-- Monicity makes the right degree padding immaterial.
lemma res_degree {f : Polynomial F} (hf : f.Monic) (g : Polynomial F) {k : ℕ}
    (hk : g.natDegree ≤ k) : f.resultant g f.natDegree k = f.resultant g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hf.coeff_natDegree, one_pow, one_mul]

lemma res_congr {f g h : Polynomial F} (hf : f.Monic) (he : f ∣ g - h) :
    f.resultant g = f.resultant h := by
  obtain ⟨u, hu⟩ := he
  have heq : g = h + f * u := by rw [← hu]; ring
  let k := g.natDegree + h.natDegree + (u.natDegree + f.natDegree)
  rw [← res_degree hf g (show g.natDegree ≤ k by unfold k; omega),
      ← res_degree hf h (show h.natDegree ≤ k by unfold k; omega)]
  exact (congrArg (fun r => f.resultant r f.natDegree k) heq).trans
    (resultant_add_mul_right _ _ _ _ _ (by unfold k; omega) le_rfl)

lemma res_mul {f : Polynomial F} (hf : f.Monic) (g h : Polynomial F) :
    f.resultant (g * h) = f.resultant g * f.resultant h := by
  rw [← res_degree hf (g*h) (natDegree_mul_le),resultant_mul_right _ _ _ _ le_rfl]

def eps (F : Type) [Field F] (n : ℕ) := (-1 : F) ^ (n * (n - 1) / 2)

lemma eps_sq (n : ℕ) : eps F n * eps F n = 1 := by
  rw [← sq,eps,← pow_mul,mul_comm, pow_mul]; simp

lemma eps_add (a b : ℕ) :
    eps F (a+b) = eps F a * eps F b * (-1 : F) ^ (a*b) := by
  unfold eps
  rw [← pow_add,← pow_add]
  congr 1
  have hu (c : ℕ) : c * (c-1) + c = c * c := by
    cases c with
    | zero => simp
    | succ c => simp only [Nat.add_sub_cancel]; ring
  have h : (a+b)*(a+b-1) = a*(a-1) + b*(b-1) + 2*(a*b) := by
    nlinarith [hu a,hu b,hu (a+b)]
  obtain ⟨u,hu⟩ := Nat.even_mul_pred_self a
  obtain ⟨v,hv⟩ := Nat.even_mul_pred_self b
  omega

lemma res_deriv {f : Polynomial F} (hf : f.Monic) :
    f.resultant f.derivative = eps F f.natDegree * f.discr := by
  by_cases hn : f.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hf hn]
    have h : discr (1 : Polynomial F) = 1 := by simpa using (discr_C (1 : F))
    simp [eps,h]
  rw [← res_degree hf f.derivative (natDegree_derivative_le f),
    resultant_deriv (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)),
    hf.leadingCoeff,mul_one]
  rfl

lemma discr_res {f : Polynomial F} (hf : f.Monic) :
    f.discr = eps F f.natDegree * f.resultant f.derivative := by
  rw [res_deriv hf, ← mul_assoc, eps_sq, one_mul]

lemma discr_mul {f g : Polynomial F} (hf : f.Monic) (hg : g.Monic) :
    (f*g).discr = f.discr * g.discr * f.resultant g ^ 2 := by
  have hr : (f*g).resultant (f*g).derivative =
      f.resultant (f.derivative * g) * g.resultant (f * g.derivative) := by
    rw [natDegree_mul hf.ne_zero hg.ne_zero, resultant_mul_left _ _ _ _ le_rfl]
    congr 1
    · apply res_congr hf
      rw [derivative_mul,add_sub_cancel_left]
      exact dvd_mul_right _ _
    · apply res_congr hg
      rw [derivative_mul,add_sub_cancel_right]
      exact dvd_mul_left _ _
  rw [discr_res (hf.mul hg),hr,natDegree_mul hf.ne_zero hg.ne_zero,eps_add,
    res_mul hf,res_mul hg, resultant_comm g f, mul_comm g.natDegree f.natDegree,
    discr_res hf,discr_res hg]
  have hn : ((-1 : F) ^ (f.natDegree * g.natDegree)) ^ 2 = 1 := by
    rw [← pow_mul,mul_comm,pow_mul]; simp
  linear_combination eps F f.natDegree * eps F g.natDegree * f.resultant f.derivative *
    g.resultant g.derivative * f.resultant g ^ 2 * hn

end Resultants


def eta (P g : Polynomial F) : ℤ :=
  @quadraticCharFun (Polynomial F ⧸ Ideal.span {P}) _ (Classical.decEq _)
    (fun _ => Classical.propDecidable _) (Ideal.Quotient.mk (Ideal.span {P}) g)

omit [Fintype F] [DecidableEq F] in
lemma minpoly_pb {P : Polynomial F} (hm : P.Monic) :
    minpoly F (AdjoinRoot.powerBasis' hm).gen = P := by
  rw [AdjoinRoot.powerBasis'_gen,AdjoinRoot.minpoly_root hm.ne_zero,
    hm.leadingCoeff,inv_one,map_one,mul_one]

lemma eta_res (ho : Odd (Fintype.card F)) {P : Polynomial F}
    (hm : P.Monic) (hi : Irreducible P) (g : Polynomial F) :
    quadraticChar F (P.resultant g) = eta P g := by
  have : Fact (Irreducible P) := ⟨hi⟩
  have : Module.Finite F (AdjoinRoot P) := hm.finite_adjoinRoot
  have : Finite (AdjoinRoot P) := Module.finite_of_finite F
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let : DecidableEq (AdjoinRoot P) := Classical.decEq _
  have hn := resultant_norm (AdjoinRoot.powerBasis' hm) g
  rw [minpoly_pb hm,AdjoinRoot.powerBasis'_gen,AdjoinRoot.aeval_eq] at hn
  rw [hn,norm_character ho,quadraticChar_apply]
  unfold eta quadraticCharFun
  congr 2

lemma prime_discr (ho : Odd (Fintype.card F)) {P : Polynomial F}
    (hm : P.Monic) (hi : Irreducible P) :
    quadraticChar F P.discr = (-1 : ℤ) ^ (P.natDegree - 1) := by
  have : Fact (Irreducible P) := ⟨hi⟩
  have : Module.Finite F (AdjoinRoot P) := hm.finite_adjoinRoot
  have : Finite (AdjoinRoot P) := Module.finite_of_finite F
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have he := discr_basis ho (AdjoinRoot.powerBasis' hm).basis
  rw [Algebra.discr_powerBasis_eq_norm,PowerBasis.finrank,AdjoinRoot.powerBasis'_dim,
    ← resultant_norm, minpoly_pb hm] at he
  rw [discr_res hm]
  exact he

def mu (f : Polynomial F) : ℤ :=
  @ite ℤ (Squarefree f) (Classical.propDecidable _) ((-1) ^ (primes f).card) 0

lemma mu_mul {P g : Polynomial F} (hm : P.Monic) (hi : Irreducible P) (hg : g.Monic)
    (hc : IsCoprime P g) : mu (P*g) = -mu g := by
  have hp : primes (P*g) = insert P (primes g) := by
    ext Q
    rw [mem_primes_iff (hm.mul hg).ne_zero, mem_insert,mem_primes_iff hg.ne_zero]
    constructor
    · rintro ⟨hQm,hQi,hd⟩
      have hq : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQi
      rcases hq.dvd_or_dvd hd with h | h
      · exact Or.inl (monic_eq_of_irreducible_dvd_pow hm hi hQm hQi (a:=1) (by simpa using h))
      · exact Or.inr ⟨hQm,hQi,h⟩
    · rintro (rfl|⟨hQm,hQi,hd⟩)
      · exact ⟨hm,hi,dvd_mul_right _ _⟩
      · exact ⟨hQm,hQi,dvd_mul_of_dvd_right hd P⟩
  have hn : P ∉ primes g := fun h =>
    hi.coprime_iff_not_dvd.mp hc ((mem_primes_iff hg.ne_zero).mp h).2.2
  have hs : Squarefree (P*g) ↔ Squarefree g := by
    rw [squarefree_mul_iff]
    exact ⟨fun h => h.2.2, fun h => ⟨hc.isRelPrime,hi.squarefree,h⟩⟩
  by_cases h : Squarefree g
  · simp [mu,hs.mpr h,h,hp,card_insert_of_notMem hn,pow_succ]
  · simp [mu,mt hs.mp h,h]

-- Remove one prime at a time. A common prime forces both sides to vanish.
lemma pellet (ho : Odd (Fintype.card F)) (f : Polynomial F) (hf : f.Monic) :
    mu f = (-1 : ℤ) ^ f.natDegree * quadraticChar F f.discr := by
  induction en : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hn : n = 0
    · have he := eq_one_of_monic_natDegree_zero hf (en.trans hn)
      have hd : discr (1 : Polynomial F) = 1 := by simpa using (discr_C (1 : F))
      have hp : primes (1 : Polynomial F) = ∅ := by simp [primes,sel]
      simp [he,hn,mu,hp,hd]
    obtain ⟨P,hm,hi,g,rfl⟩ := exists_monic_irreducible_dvd hf
      (show 1 ≤ (f.natDegree) by omega)
    have hg := hm.of_mul_monic_left hf
    have hn' := irreducible_natDegree_pos hi
    have he := natDegree_mul hm.ne_zero hg.ne_zero
    rw [he] at en
    have hrec := ih g.natDegree (by omega) g hg rfl
    rw [discr_mul hm hg]
    by_cases hc : IsCoprime P g
    · rw [mu_mul hm hi hg hc,map_mul,map_mul,
        quadraticChar_sq_one' (resultant_ne_zero P g hc),mul_one,prime_discr ho hm hi,
        ← en,pow_add,hrec]
      have hsign : (-1 : ℤ) ^ P.natDegree * (-1 : ℤ) ^ (P.natDegree - 1) = -1 := by
        rw [← pow_add,show P.natDegree + (P.natDegree - 1) =
          2 * (P.natDegree - 1) + 1 by omega,pow_succ,pow_mul]
        simp
      linear_combination - (-1 : ℤ) ^ g.natDegree * quadraticChar F g.discr * hsign
    · have hz : P.resultant g = 0 := resultant_eq_zero_iff.mpr ⟨Or.inl hm.ne_zero,hc⟩
      have hs : ¬ Squarefree (P*g) := fun h => hc (squarefree_mul_iff.mp h).1.isCoprime
      simp [mu,hs,hz]


def ord (P D : Polynomial F) : ℕ :=
  (@Finset.filter ℕ (fun k => P ^ k ∣ D) (fun _ => Classical.propDecidable _)
    (Finset.Icc 1 D.natDegree)).card

lemma ord_vp {P D : Polynomial F} (hd : D ≠ 0) (hP : P ∈ primes D) :
    ord P D = vp P D := by
  obtain ⟨hm,hi,_⟩ := (mem_primes_iff hd).mp hP
  have hb : vp P D ≤ D.natDegree := Nat.findGreatest_le _
  unfold ord
  have he : (@Finset.filter ℕ (fun k => P ^ k ∣ D) (fun _ => Classical.propDecidable _)
      (Finset.Icc 1 D.natDegree)) = Icc 1 (vp P D) := by
    ext k
    rw [mem_filter,mem_Icc,mem_Icc,pow_dvd_iff_le_vp hm hi hd k]
    omega
  rw [he,Nat.card_Icc,Nat.add_sub_cancel]

lemma factor_monic {D : Polynomial F} (hd : D.Monic) :
    D = ∏ P ∈ primes D, P ^ ord P D := by
  have hp (P) (h : P ∈ primes D) := (mem_primes_iff hd.ne_zero).mp h
  have hm (P) (h : P ∈ primes D) : (P ^ ord P D).Monic := (hp P h).1.pow _
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ hm) hd ?_ ?_
  · apply prod_dvd_of_coprime
    · intro P hP Q hQ hne
      apply IsCoprime.pow
      apply (hp P hP).2.1.coprime_iff_not_dvd.mpr
      intro hdv
      exact hne (monic_eq_of_irreducible_dvd_pow (hp Q hQ).1 (hp Q hQ).2.1
        (hp P hP).1 (hp P hP).2.1 (a:=1) (by simpa using hdv))
    · intro P hP
      rw [ord_vp hd.ne_zero hP]
      exact (pow_dvd_iff_le_vp (hp P hP).1 (hp P hP).2.1 hd.ne_zero _).mpr le_rfl
  · rw [natDegree_prod _ _ (fun P hP => (hm P hP).ne_zero)]
    refine (sum_vp_mul_natDegree _ D hd rfl).symm.le.trans ?_
    apply sum_le_sum
    intro P hP
    rw [natDegree_pow,ord_vp hd.ne_zero hP]

-- Separate the leading coefficient before taking the product over prime powers.
lemma factor_general {D : Polynomial F} (hd : D ≠ 0) :
    D = C D.leadingCoeff * ∏ P ∈ primes D, P ^ ord P D := by
  have hm := monic_normalize hd
  have hp : primes (normalize D) = primes D := by
    ext P
    rw [mem_primes_iff hm.ne_zero,mem_primes_iff hd,dvd_normalize_iff]
  have he (P : Polynomial F) : ord P (normalize D) = ord P D := by
    unfold ord
    congr 1
    ext k
    rw [mem_filter,mem_filter,natDegree_normalize,dvd_normalize_iff]
  have hf := factor_monic hm
  simp_rw [hp,he] at hf
  rw [← hf,leadingCoeff_mul_normalize]

lemma res_primes {D : Polynomial F} (hd : D ≠ 0) (f : Polynomial F) :
    D.resultant f =
      D.leadingCoeff ^ f.natDegree * ∏ P ∈ primes D, (P.resultant f) ^ ord P D := by
  let w (P : Polynomial F) := P ^ ord P D
  have hp (P) (h : P ∈ primes D) := (mem_primes_iff hd).mp h
  have hm (P) (h : P ∈ primes D) : (w P).Monic := (hp P h).1.pow _
  have hw : ∏ P ∈ primes D, (w P).leadingCoeff ≠ 0 :=
    prod_ne_zero_iff.mpr (fun P hP => (hm P hP).leadingCoeff.symm ▸ one_ne_zero)
  have hr := resultant_C_mul_left (∏ P ∈ primes D, w P) f
    (∏ P ∈ primes D, w P).natDegree f.natDegree D.leadingCoeff
  have he : C D.leadingCoeff * (∏ P ∈ primes D, w P) = D := (factor_general hd).symm
  rw [he, resultant_prod_left _ _ _ _ hw le_rfl] at hr
  have hdeg := congrArg natDegree he
  rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hd)] at hdeg
  rw [hdeg] at hr
  rw [hr]
  congr 1
  apply prod_congr rfl
  intro P hP
  exact resultant_pow_left _ _ _ _ (by rw [(hp P hP).1.leadingCoeff,one_pow]; exact one_ne_zero)
    le_rfl


omit [DecidableEq F] in
lemma prime_char (F : Type) [Field F] [Fintype F] : (ringChar F).Prime := by
  obtain ⟨n,h,_⟩ := FiniteField.card F (ringChar F)
  exact h

omit [DecidableEq F] in
lemma lift_root {P A t : Polynomial F} (hm : P.Monic) (hi : Irreducible P) (ha : ¬ P ∣ A) :
    ∃ c, P ∣ A * c ^ ringChar F - t := by
  have : Fact (Irreducible P) := ⟨hi⟩
  have : Module.Finite F (AdjoinRoot P) := hm.finite_adjoinRoot
  have : Finite (AdjoinRoot P) := Module.finite_of_finite F
  have : CharP (AdjoinRoot P) (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot P)).injective _
  have : ExpChar (AdjoinRoot P) (ringChar F) := ExpChar.prime (prime_char F)
  have hne : AdjoinRoot.mk P A ≠ 0 := fun h => ha (AdjoinRoot.mk_eq_zero.mp h)
  obtain ⟨y,hy⟩ := (frobeniusEquiv (AdjoinRoot P) (ringChar F)).surjective
    (AdjoinRoot.mk P t / AdjoinRoot.mk P A)
  obtain ⟨c,rfl⟩ := AdjoinRoot.mk_surjective y
  rw [frobeniusEquiv_def] at hy
  refine ⟨c,AdjoinRoot.mk_eq_mk.mp ?_⟩
  rw [map_mul,map_pow,hy,mul_div_cancel₀ _ hne]

omit [Fintype F] [DecidableEq F] in
lemma res_pow {P : Polynomial F} (hm : P.Monic) (g : Polynomial F) (k : ℕ) :
    P.resultant (g ^ k) = P.resultant g ^ k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    simp
  | succ k ih => rw [pow_succ,res_mul hm,ih,pow_succ]

lemma character_p (ho : Odd (Fintype.card F)) (x : F) :
    quadraticChar F x ^ ringChar F = quadraticChar F x := by
  by_cases h : x = 0
  · rw [h,quadraticChar_eq_zero_iff.mpr rfl,zero_pow (prime_char F).ne_zero]
  rcases quadraticChar_dichotomy h with he|he
  · rw [he,one_pow]
  · rw [he,((prime_char F).odd_of_ne_two (char_odd ho)).neg_one_pow]

def avoid (D A : Polynomial F) := sel (primes D) (fun P => ¬ P ∣ A)

def good (D A r a : Polynomial F) (c : Polynomial F → Polynomial F) :=
  ∀ P ∈ avoid D A, P ∣ A * (c P) ^ ringChar F - (A * r + a)

def base (A a P : Polynomial F) :=
  @ite (Polynomial F) (P ∣ A) (Classical.propDecidable _) a A

lemma good_exists {D : Polynomial F} (hd : D ≠ 0) (A r a : Polynomial F) :
    ∃ c, good D A r a c := by
  have he (P : Polynomial F) : ∃ y, P ∈ avoid D A →
      P ∣ A * y ^ ringChar F - (A * r + a) := by
    by_cases hp : P ∈ avoid D A
    · obtain ⟨hP,ha⟩ := mem_sel.mp hp
      obtain ⟨hm,hi,_⟩ := (mem_primes_iff hd).mp hP
      obtain ⟨c,hc⟩ := lift_root (t:=A*r+a) hm hi ha
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose c hc using he
  exact ⟨c,hc⟩

-- Split primes dividing A from those admitting a shift in the residue field.
lemma local_product (ho : Odd (Fintype.card F)) {D A r a : Polynomial F}
    (hd : D ≠ 0) (s : Polynomial F) {c : Polynomial F → Polynomial F}
    (hc : good D A r a c) :
    quadraticChar F (∏ P ∈ primes D, (P.resultant (a + A * (r + s ^ ringChar F))) ^ ord P D) =
    (∏ P ∈ primes D, eta P (base A a P) ^ ord P D) *
    (∏ P ∈ avoid D A, eta P (s + c P) ^ ord P D) := by
  rw [map_prod,avoid,sel,prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro P hp
  obtain ⟨hm,hi,_⟩ := (mem_primes_iff hd).mp hp
  rw [map_pow]
  by_cases h : P ∣ A
  · rw [ite_eq_right (not_not.mpr h),mul_one,res_congr hm
        (show P ∣ (a + A * (r + s ^ ringChar F)) - a by
          rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left h _),
        eta_res ho hm hi]
    simp [base,h]
  · have ht := hc P (mem_sel.mpr ⟨hp,h⟩)
    have : Fact (ringChar F).Prime := ⟨prime_char F⟩
    have he : P ∣ (a + A * (r + s ^ ringChar F)) - A * (s + c P) ^ ringChar F := by
      rw [add_pow_char]
      convert dvd_neg.mpr ht using 1
      ring
    rw [ite_eq_left h, res_congr hm he, res_mul hm, res_pow hm, map_mul,map_pow,
      character_p ho,eta_res ho hm hi,eta_res ho hm hi,mul_pow]
    simp [base,h]


omit [Fintype F] [DecidableEq F] in
lemma denominator {A a r s : Polynomial F} (hm : A.Monic)
    (h : (a + A * r).natDegree = (a + A * (r + s)).natDegree) :
    (a + A * (r + s)).resultant A = (a + A * r).resultant A := by
  have he := res_congr hm (show A ∣ (a + A * (r + s)) - (a + A * r) from ⟨s,by ring⟩)
  rw [resultant_comm, resultant_comm (a + A*r),he,h]

omit [Fintype F] [DecidableEq F] in
-- The Wronskian reduces modulo f to A times the derivative.
lemma deriv_relation {A f : Polynomial F} (hf : f.Monic) (hc : IsCoprime f A) :
    f.discr = (eps F f.natDegree * f.resultant (A * f.derivative - A.derivative * f)) /
      f.resultant A := by
  have hr : f.resultant (A * f.derivative - A.derivative * f) = f.resultant (A*f.derivative) :=
    res_congr hf ⟨-A.derivative,by ring⟩
  rw [hr,res_mul hf,discr_res hf,eq_div_iff (resultant_ne_zero f A hc)]
  ring

lemma deriv_zero (ho : Odd (Fintype.card F)) {A f : Polynomial F} (hf : f.Monic)
    (hc : IsCoprime f A) (hn : 1 ≤ f.natDegree)
    (h : A * f.derivative - A.derivative * f = 0) : mu f = 0 := by
  have hr := deriv_relation hf hc
  rw [h,resultant_zero_right,zero_pow (Nat.ne_of_gt hn),zero_mul,mul_zero,zero_div] at hr
  rw [pellet ho f hf,hr,quadraticChar_eq_zero_iff.mpr rfl,mul_zero]

lemma deriv_nonzero (ho : Odd (Fintype.card F)) {A a r s : Polynomial F}
    (hm : A.Monic) (hx : IsCoprime a A) :
    let f := a + A * (r + s ^ ringChar F)
    let m := f.natDegree
    let D := A * f.derivative - A.derivative * f
    f.Monic → (a + A * r).natDegree = m → D ≠ 0 →
      ∀ c, good D A r a c →
        mu f = (-1) ^ m * quadraticChar F
          (((-1 : F) ^ (m * (m - 1) / 2 + m * D.natDegree) * D.leadingCoeff ^ m) /
            Polynomial.resultant (a + A * r) A) *
          (∏ P ∈ primes D, eta P (base A a P) ^ ord P D) *
          (∏ P ∈ avoid D A, eta P (s + c P) ^ ord P D) := by
  intro f m D hf he hd c hc
  have hfa : IsCoprime f A := hx.add_mul_left_left _
  have hden : f.resultant A = (a + A * r).resultant A :=
    denominator hm (s := s ^ ringChar F) he
  have hre : f.discr = (eps F m * f.resultant D) / f.resultant A := deriv_relation hf hfa
  let u := ((-1 : F) ^ (m * (m - 1) / 2 + m * D.natDegree) * D.leadingCoeff ^ m) /
    (a + A * r).resultant A
  have hdsc : f.discr = u * ∏ P ∈ primes D, (P.resultant f) ^ ord P D := by
    rw [hre,hden,resultant_comm f D,res_primes hd]
    unfold u eps m
    rw [pow_add]
    ring
  rw [pellet ho f hf,hdsc,map_mul,local_product ho hd s hc]
  change (-1 : ℤ)^m * (quadraticChar F u * _) = (-1 : ℤ)^m * quadraticChar F u * _ * _
  ring

lemma fiber (ho : Odd (Fintype.card F)) (A a r s : Polynomial F)
    (hm : A.Monic) (hx : IsCoprime a A) :
    let f := a + A * (r + s ^ ringChar F)
    let m := f.natDegree
    let D := A * f.derivative - A.derivative * f
    f.Monic → 1 ≤ m → (a + A * r).natDegree = m →
    D = A ^ 2 * r.derivative + A * a.derivative - A.derivative * a ∧
    (D = 0 → mu f = 0) ∧
    (D ≠ 0 → (∃ c, good D A r a c) ∧ ∀ c, good D A r a c →
      mu f = (-1) ^ m * quadraticChar F
        (((-1 : F) ^ (m * (m - 1) / 2 + m * D.natDegree) * D.leadingCoeff ^ m) /
          Polynomial.resultant (a + A * r) A) *
        (∏ P ∈ primes D, eta P (base A a P) ^ ord P D) *
        (∏ P ∈ avoid D A, eta P (s + c P) ^ ord P D)) := by
  intro f m D hf hn he
  refine ⟨?_,deriv_zero ho hf (hx.add_mul_left_left _) hn,fun hd =>
    ⟨good_exists hd A r a, deriv_nonzero ho (r:=r) (s:=s) hm hx hf he hd⟩⟩
  unfold D f
  rw [derivative_add,derivative_mul,derivative_add,derivative_pow,
    CharP.cast_eq_zero F (ringChar F),map_zero]
  ring


lemma shift_mon {n : ℕ} {f h : Polynomial F} (hf : f ∈ mon n)
    (hh : h = 0 ∨ h.natDegree < n) : h + f ∈ mon n := by
  rcases hh with rfl|hh
  · simpa using hf
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hf
  have hlt := degree_lt_degree (show h.natDegree < f.natDegree by omega)
  rw [add_comm]
  exact mem_mon_iff.mpr ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans he⟩

-- The zero remainder case also covers a constant modulus.
lemma parametrize (B Q u v h : Polynomial F) (j : ℕ) (hb : B.Monic) (hq : Q.Monic)
    (hcop : IsCoprime B Q) (_ : Q ∣ B * u + h)
    (hu : (Q.natDegree = 0 ∧ u = 0) ∨ u.natDegree < Q.natDegree)
    (hv : Q * v = h + B * u) (hj : Q.natDegree ≤ j)
    (hh : h = 0 ∨ h.natDegree < B.natDegree + j) :
    let d := j - Q.natDegree
    (∀ W ∈ mon d, u + Q * W ∈ mon j ∧ v + B * W ∈ mon (B.natDegree + d) ∧
      B * (u + Q * W) + h = Q * (v + B * W)) ∧
    (∀ G ∈ mon j, ∀ Z : Polynomial F, B * G + h = Q * Z →
      ∃! W : Polynomial F, W ∈ mon d ∧ G = u + Q * W ∧ Z = v + B * W) ∧
    (IsCoprime (B * Q) h → IsCoprime u Q ∧ IsCoprime v B) := by
  intro d
  have eu : u = 0 ∨ u.natDegree < j := hu.imp (fun h => h.2) (fun h => lt_of_lt_of_le h hj)
  have ev : v = 0 ∨ v.natDegree < B.natDegree + d := by
    by_cases hz : v = 0
    · exact Or.inl hz
    right
    have he : Q.natDegree + v.natDegree = (h+B*u).natDegree := by
      rw [← hv,natDegree_mul hq.ne_zero hz]
    have hn : 0 < B.natDegree + j := by
      by_contra! hn
      have hu0 : u = 0 := eu.resolve_right (by omega)
      have hh0 : h = 0 := hh.resolve_right (by omega)
      rw [hh0,hu0,mul_zero,add_zero] at hv
      exact mul_ne_zero hq.ne_zero hz hv
    have hh' : h.natDegree < B.natDegree + j := by
      rcases hh with rfl|h
      · simpa using hn
      · exact h
    have hb' : (B*u).natDegree < B.natDegree + j := by
      by_cases h0 : u = 0
      · simpa [h0] using hn
      rw [natDegree_mul hb.ne_zero h0]
      exact Nat.add_lt_add_left (eu.resolve_left h0) _
    have hlt := lt_of_le_of_lt (natDegree_add_le h (B*u)) (max_lt hh' hb')
    unfold d
    omega
  refine ⟨?_,?_,?_⟩
  · intro W hw
    obtain ⟨hm,he⟩ := mem_mon_iff.mp hw
    refine ⟨shift_mon (mem_mon_iff.mpr ⟨hq.mul hm,?_⟩) eu,
      shift_mon (mem_mon_iff.mpr ⟨hb.mul hm,?_⟩) ev,?_⟩
    · rw [natDegree_mul hq.ne_zero hm.ne_zero,he,Nat.add_sub_of_le hj]
    · rw [natDegree_mul hb.ne_zero hm.ne_zero,he]
    · linear_combination -hv
  · intro G hg Z he
    have hdv : Q ∣ G - u := hcop.symm.dvd_of_dvd_mul_left
      ⟨Z-v, by linear_combination he + hv⟩
    obtain ⟨W,hW⟩ := hdv
    have heq : G = u + Q*W := by rw [← hW]; ring
    have hZ : Z = v + B*W := by
      apply mul_left_cancel₀ hq.ne_zero
      linear_combination -he - hv + B * hW
    have hmon : Q*W ∈ mon j := by
      rw [← hW,sub_eq_neg_add]
      exact shift_mon hg (by simpa using eu)
    obtain ⟨hm,he'⟩ := mem_mon_iff.mp hmon
    rw [natDegree_mul hq.ne_zero (right_ne_zero_of_mul hm.ne_zero)] at he'
    refine ⟨W,⟨mem_mon_iff.mpr ⟨hq.of_mul_monic_left hm,by unfold d; omega⟩,heq,hZ⟩,?_⟩
    intro Y hY
    exact mul_left_cancel₀ hq.ne_zero (add_left_cancel (hY.2.1.symm.trans heq))
  · intro hc
    obtain ⟨hb',hq'⟩ := IsCoprime.mul_left_iff.mp hc
    have hc1 := hq'.symm.add_mul_left_left (-v)
    have hc2 := hb'.symm.add_mul_left_left u
    rw [mul_neg,hv,show h + -(h + B * u) = -(B*u) by ring, IsCoprime.neg_left_iff,
      IsCoprime.mul_left_iff] at hc1
    rw [← hv,IsCoprime.mul_left_iff] at hc2
    exact ⟨hc1.2,hc2.2⟩

end
end FqtPellet

theorem Conjectures.TwinPrimes.FqtPelletDerivativeFiber : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  Odd (Fintype.card F) →
  let low := fun d : ℕ => Finset.univ.image (fun c : Fin d → F =>
    Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val)
  let mon := fun d : ℕ => (low d).image (fun f => Polynomial.X ^ d + f)
  let sel := fun (s : Finset (Polynomial F)) (p : Polynomial F → Prop) =>
    @Finset.filter _ p (fun x => Classical.propDecidable (p x)) s
  let primes := fun f : Polynomial F =>
    sel ((Finset.Icc 1 f.natDegree).biUnion mon) (fun P => Irreducible P ∧ P ∣ f)
  let μ := fun f : Polynomial F => @ite ℤ (Squarefree f) (Classical.propDecidable _) ((-1) ^ (primes f).card) 0
  let ord := fun P D : Polynomial F =>
    (@Finset.filter ℕ (fun k => P ^ k ∣ D) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D.natDegree)).card
  let p := ringChar F
  let η := fun P g : Polynomial F =>
    @quadraticCharFun (Polynomial F ⧸ Ideal.span {P}) _ (Classical.decEq _)
      (fun _ => Classical.propDecidable _) (Ideal.Quotient.mk (Ideal.span {P}) g)
  (∀ (B Q u v h : Polynomial F) (j : ℕ), B.Monic → Q.Monic → IsCoprime B Q →
    Q ∣ B * u + h → ((Q.natDegree = 0 ∧ u = 0) ∨ u.natDegree < Q.natDegree) →
    Q * v = h + B * u → Q.natDegree ≤ j → (h = 0 ∨ h.natDegree < B.natDegree + j) →
    let d := j - Q.natDegree
    (∀ W ∈ mon d, u + Q * W ∈ mon j ∧ v + B * W ∈ mon (B.natDegree + d) ∧
      B * (u + Q * W) + h = Q * (v + B * W)) ∧
    (∀ C ∈ mon j, ∀ Z : Polynomial F, B * C + h = Q * Z →
      ∃! W : Polynomial F, W ∈ mon d ∧ C = u + Q * W ∧ Z = v + B * W) ∧
    (IsCoprime (B * Q) h → IsCoprime u Q ∧ IsCoprime v B)) ∧
  (∀ f : Polynomial F, f.Monic → μ f = (-1) ^ f.natDegree * quadraticChar F f.discr) ∧
  (∀ A a r s : Polynomial F, A.Monic → IsCoprime a A →
    let W := r + s ^ p
    let f := a + A * W
    let m := f.natDegree
    let D := A * f.derivative - A.derivative * f
    f.Monic → 1 ≤ m → (a + A * r).natDegree = m →
    D = A ^ 2 * r.derivative + A * a.derivative - A.derivative * a ∧
    (D = 0 → μ f = 0) ∧
    (D ≠ 0 →
      let T := sel (primes D) (fun P => ¬ P ∣ A)
      let ok := fun c : Polynomial F → Polynomial F =>
        ∀ P ∈ T, P ∣ A * (c P) ^ p - (A * r + a)
      let b := fun P : Polynomial F => @ite (Polynomial F) (P ∣ A) (Classical.propDecidable _) a A
      (∃ c, ok c) ∧ ∀ c, ok c →
        μ f = (-1) ^ m * quadraticChar F
          (((-1 : F) ^ (m * (m - 1) / 2 + m * D.natDegree) * D.leadingCoeff ^ m) /
            Polynomial.resultant (a + A * r) A) *
          ((primes D).prod fun P => η P (b P) ^ ord P D) *
          (T.prod fun P => η P (s + c P) ^ ord P D)))) := by
  intro F _ _ _ ho
  exact ⟨FqtPellet.parametrize, FqtPellet.pellet ho, FqtPellet.fiber ho⟩
