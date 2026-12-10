import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.MixedFourCharacter
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.MixedFourthGate
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SixthGroupTrace

section

open scoped BigOperators Classical MatrixGroups InnerProductSpace ComplexOrder
open Matrix

namespace BlomerPascadiResearch

variable {q d : ℕ} [NeZero d] [NeZero (q*d)]
    [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    [Fintype (RingLine (ZMod (q*d)))] [DecidableEq (RingLine (ZMod (q*d)))]
    [Fintype (modulusHom (dvd_mul_left d q)).range] [DecidableEq (modulusHom (dvd_mul_left d q)).range]
    [Fintype (modulusHom (dvd_mul_left d q)).rangeRestrict.ker]

set_option maxRecDepth 10000 in
theorem mixed_packet_energy {H : ℕ} (hq : Squarefree q) (hcop : q.Coprime d)
    {I : Type*} [Fintype I] [DecidableEq I] (b : OrthonormalBasis I ℂ (supportedSpace (mixedEnd (d:=d) hq)))
    {R : ℝ} (hR : 0≤R)
    (hgate : let c := q*d
      (4*(c.divisors.card:ℝ)^2)^2*((((q*q.divisors.card)^2):ℕ):ℝ)*‖((mixedRegularGram hq b.toBasis H)^2).trace‖ ≤ (c:ℝ)^2*R^2)
    {Z : Type*} (s : Finset Z) (f : Z → ZMod (q*d)) (a : Z → ℂ) (hu : ∀ i∈s,IsUnit (f i)) :
    let v := WithLp.toLp 2 (ringLift (fun x => packet s f a (-x)))
    ‖(ringSandwich (q*d) H).toEuclideanLin v‖^2 ≤ R*‖v‖^2 := by
  let c := q*d
  let T := ringSandwich c H
  let h := Matrix.isHermitian_conjTranspose_mul_self T
  let k := ringGramElement c H
  let σ := mixedRep (d:=d) hq
  let J := mixedIntertwiner (d:=d) hq
  let π := (modulusHom (dvd_mul_left d q)).rangeRestrict
  let A := mixedRegularGram hq b.toBasis H
  have hσ := supported_isometry (mixedEnd (d:=d) hq) (mixed_end_mul hq) (mixed_end_adjoint hq)
  have hstar (g : SL(2,ZMod c)) := orthonormal_action_star σ hσ b g
  have hA : A.PosSemidef := matrix_gram_positive _ _ _ _ (lifted_star π _ hstar)
  have hrank := mixed_rep_rank (d:=d) hq b.toBasis
  apply matrix_active_singular_energy
  intro _ i hinner
  let v := h.eigenvectorBasis i
  let μ := h.eigenvalues i
  obtain ⟨j,hj,hjv⟩ := packet_detects_frequency (c:=c) s f a v hinner
  have hμ : 0≤μ := (Matrix.posSemidef_conjTranspose_mul_self T).eigenvalues_nonneg i
  have he : ((ringHilbert c).asAlgebraHom k) v=(μ:ℂ) • v := by
    rw [show (ringHilbert c).asAlgebraHom k=(T.conjTranspose*T).toEuclideanLin from ring_gram_evaluation H]
    apply WithLp.ofLp_injective 2
    change (T.conjTranspose*T)*ᵥ ⇑v=(μ:ℂ) • ⇑v
    simpa only [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_eq_complex_ofReal] using! h.mulVec_eigenvectorBasis i
  rw [representation_element_sum] at he
  have he' : (∑ g∈k.coeff.support,k.coeff g • σ g) (J v)=(μ:ℂ) • J v := by
    calc
      _ = J ((∑ g∈k.coeff.support,k.coeff g • ringHilbert c g) v) := by
        simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
        apply Finset.sum_congr rfl; intro g _
        exact congrArg (k.coeff g • ·) (LinearMap.congr_fun (J.isIntertwining' g) v).symm
      _ = _ := by rw [he,map_smul]
  have hn : mixedFunctional hq (f j) (J v)≠0 := by
    rw [mixed_functional_transfer hq hcop (hu j hj)]
    exact hjv
  have heig := primitive_amplified_trace π (reductionSection (dvd_mul_left d q)) (reduction_section_spec _)
    σ hσ b.toBasis hrank k.coeff.support k.coeff (J v) μ hμ he' (hu j hj) (mixedFunctional hq (f j)) hn
    (mixed_functional_translation hq (f j)) A hA (lifted_gram_sum b.toBasis σ π k) 2
  have hc : 0<(c:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q*d))
  exact le_of_pow_le_pow_left₀ (n:=2) (by decide) hR (le_of_mul_le_mul_left (heig.trans hgate) (sq_pos_of_pos hc))

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

theorem powerful_level_choice {q D : ℕ} (hq : Squarefree q) (hD : 0<D)
    (hc : q.Coprime D) (hfull : ∀ p, D.factorization p ≠ 1) :
    let d := Nat.ceilRoot 2 D
    let f := Nat.floorRoot 2 ((q*D)*d)
    d^3 ∣ D^2 ∧ f^5 ∣ D^4 ∧ D*f^4 ∣ d^8 := by
  let d := Nat.ceilRoot 2 D
  let f := Nat.floorRoot 2 ((q*D)*d)
  have hd : d≠0 := Nat.ceilRoot_ne_zero.mpr ⟨by decide,hD.ne'⟩
  have hqD := mul_ne_zero hq.ne_zero hD.ne'
  have hf : f≠0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,mul_ne_zero hqD hd⟩
  have hdp (p : ℕ) : d.factorization p=(D.factorization p+1)/2 := by
    simp only [d,Nat.factorization_ceilRoot,Finsupp.ceilDiv_apply,Nat.ceilDiv_eq_add_pred_div]
    omega
  have hfp (p : ℕ) : f.factorization p=(q.factorization p+D.factorization p+d.factorization p)/2 := by
    simp only [f,Nat.factorization_floorRoot,Nat.factorization_mul hqD hd,Nat.factorization_mul hq.ne_zero hD.ne',
      Finsupp.floorDiv_apply,Finsupp.add_apply,Nat.floorDiv_eq_div]
  have he (p : ℕ) : 3*d.factorization p ≤ 2*D.factorization p ∧
      5*f.factorization p ≤ 4*D.factorization p ∧ D.factorization p+4*f.factorization p ≤ 8*d.factorization p := by
    obtain ⟨hp,hc'⟩ := coprime_squarefree_valuation hq hc p
    have hh := hfull p
    rw [hfp,hdp]
    omega
  change d^3 ∣ D^2 ∧ f^5 ∣ D^4 ∧ D*f^4 ∣ d^8
  refine ⟨(Nat.factorization_le_iff_dvd (pow_ne_zero _ hd) (pow_ne_zero _ hD.ne')).mp ?_,
    (Nat.factorization_le_iff_dvd (pow_ne_zero _ hf) (pow_ne_zero _ hD.ne')).mp ?_,
    (Nat.factorization_le_iff_dvd (mul_ne_zero hD.ne' (pow_ne_zero _ hf)) (pow_ne_zero _ hd)).mp ?_⟩
  · intro p; simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using (he p).1
  · intro p; simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using (he p).2.1
  · intro p
    simpa only [Nat.factorization_mul hD.ne' (pow_ne_zero _ hf),Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using (he p).2.2

end BlomerPascadiResearch

end

section

open scoped Classical BigOperators

namespace BlomerPascadiResearch

theorem squarefree_squarefull_split {c : ℕ} (hc : 0<c) :
    ∃ q D : ℕ, 0<q ∧ 0<D ∧ q*D=c ∧ Squarefree q ∧ q.Coprime D ∧ ∀ p, D.factorization p≠1 := by
  classical
  let S := c.primeFactors.filter fun p => c.factorization p=1
  let q := S.prod id
  let D := c/q
  have hs : q ∣ ∏ p ∈ c.primeFactors,p := Finset.prod_dvd_prod_of_subset S c.primeFactors id (Finset.filter_subset ..)
  have hq := hs.trans (Nat.prod_primeFactors_dvd c)
  have hqp := Nat.pos_of_dvd_of_pos hq hc
  have hD := Nat.div_pos (Nat.le_of_dvd hc hq) hqp
  have hqD : q*D=c := Nat.mul_div_cancel' hq
  have hsf : Squarefree q := Squarefree.squarefree_of_dvd hs (Nat.squarefree_prod_primeFactors c)
  have mem (p : ℕ) (hp : p.Prime) : p ∣ q ↔ c.factorization p=1 := by
    constructor
    · intro hd
      obtain ⟨r,hr,hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mp hpr
      exact he ▸ (Finset.mem_filter.mp hr).2
    · intro h
      have hpc := (hp.dvd_iff_one_le_factorization hc.ne').mpr h.ge
      exact Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpc,hc.ne'⟩,h⟩)
  have hval (p : ℕ) : q.factorization p+D.factorization p=c.factorization p := by
    rw [← Finsupp.add_apply,← Nat.factorization_mul hqp.ne' hD.ne',hqD]
  refine ⟨q,D,hqp,hD,hqD,hsf,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hpq hpd
    have h1 := (mem p hp).mp hpq
    have h2 := Nat.factorization_eq_one_of_squarefree hsf hp hpq
    have h3 : 1 ≤ D.factorization p := (hp.dvd_iff_one_le_factorization hD.ne').mp hpd
    have h4 := hval p
    rw [h2,h1] at h4
    omega
  · intro p he
    by_cases hp : p.Prime
    · by_cases hpq : p ∣ q
      · have h1 := (mem p hp).mp hpq
        have h2 := Nat.factorization_eq_one_of_squarefree hsf hp hpq
        have h4 := hval p
        omega
      · have h1 := Nat.factorization_eq_zero_of_not_dvd hpq
        have h4 := hval p
        exact hpq ((mem p hp).mpr (by omega))
    · have hz := Nat.factorization_eq_zero_of_not_prime D hp
      omega

end BlomerPascadiResearch

end
