import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.HermitianTraceRank
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SquarefreeInversionPairing
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.RingGramRepresentation
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.QuotientBlockTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint

section

open scoped BigOperators Classical MatrixGroups
open Matrix OnePoint

namespace BlomerPascadiResearch

theorem field_infty_stabilizer {F : Type*} [Field F] [DecidableEq F] (g : SL(2,F)) :
    SpecialLinearGroup.toGL g • (∞ : OnePoint F)=∞ ↔ g.val 1 0=0 := by
  rw [OnePoint.smul_infty_eq_ite]
  change (if g.val 1 0=0 then ∞ else ((g.val 0 0/g.val 1 0:F):OnePoint F))=∞ ↔ _
  by_cases h : g.val 1 0=0 <;> simp [h]

theorem field_points_equal {F : Type*} [Field F] [DecidableEq F] (g h : SL(2,F)) :
    SpecialLinearGroup.toGL g • (∞:OnePoint F)=SpecialLinearGroup.toGL h • (∞:OnePoint F) ↔
    (QuotientGroup.mk g:RingLine F)=QuotientGroup.mk h := by
  rw [QuotientGroup.eq]
  change _ ↔ (g⁻¹*h).val 1 0=0
  rw [← field_infty_stabilizer,map_mul,map_inv,mul_smul,inv_smul_eq_iff,eq_comm]

noncomputable def fieldPoint {F : Type*} [Field F] [DecidableEq F] (z : RingLine F) : OnePoint F :=
  SpecialLinearGroup.toGL z.out • ∞

theorem field_point_mk {F : Type*} [Field F] [DecidableEq F] (g : SL(2,F)) :
    fieldPoint (QuotientGroup.mk g)=SpecialLinearGroup.toGL g • (∞:OnePoint F) :=
  (field_points_equal _ _).mpr (QuotientGroup.out_eq' _)

theorem field_point_injective {F : Type*} [Field F] [DecidableEq F] : Function.Injective (fieldPoint (F:=F)) := by
  intro x y h
  exact (QuotientGroup.out_eq' x).symm.trans (((field_points_equal x.out y.out).mp h).trans (QuotientGroup.out_eq' y))

theorem field_point_action {F : Type*} [Field F] [DecidableEq F] (g : SL(2,F)) (z : RingLine F) :
    fieldPoint (g • z)=SpecialLinearGroup.toGL g • fieldPoint z := by
  induction z using Quotient.inductionOn with
  | _ h =>
    change fieldPoint (QuotientGroup.mk (g*h))=SpecialLinearGroup.toGL g • fieldPoint (QuotientGroup.mk h)
    rw [field_point_mk,field_point_mk,map_mul,mul_smul]

noncomputable def squarefreeAxis {q : ℕ} (hq : Squarefree q) (p : q.primeFactors) : ZMod q →+* ZMod (p:ℕ) :=
  (Pi.evalRingHom _ p).comp (squarefreeCRT hq).toRingHom

noncomputable def squarefreePoint {q : ℕ} (hq : Squarefree q) (x : RingLine (ZMod q)) : ProductLine q :=
  fun p => fieldPoint (ringLineMap (squarefreeAxis hq p) x)

theorem squarefree_point_injective {q : ℕ} (hq : Squarefree q) : Function.Injective (squarefreePoint hq) := by
  intro x y h
  rw [← QuotientGroup.out_eq' x,← QuotientGroup.out_eq' y]
  apply (ring_line_eq ..).mpr
  apply (squarefreeCRT hq).injective
  funext p
  have he := field_point_injective (congrFun h p)
  have hz := (ring_line_eq _ _).mp (show ringLineMap (squarefreeAxis hq p) x = ringLineMap (squarefreeAxis hq p) y from he)
  change squarefreeAxis hq p (-(x.out.val 1 0)*y.out.val 0 0+x.out.val 0 0*y.out.val 1 0) = squarefreeAxis hq p 0
  simpa only [map_add,map_mul,map_neg,map_zero,sl_map_entry] using hz

noncomputable def mixedChart {q d : ℕ} (hq : Squarefree q) (x : RingLine (ZMod (q*d))) :
    ProductLine q × RingLine (ZMod d) := (squarefreePoint hq (crtPoint x).1,(crtPoint x).2)

theorem mixed_chart_injective {q d : ℕ} (hq : Squarefree q) (hc : q.Coprime d) :
    Function.Injective (mixedChart (d:=d) hq) := by
  intro x y he
  apply crt_point_injective hc
  exact Prod.ext (squarefree_point_injective hq (congrArg Prod.fst he)) (congrArg (fun z : ProductLine q × RingLine (ZMod d) => z.2) he)

noncomputable def axisGroup {q d : ℕ} (hq : Squarefree q) (p : q.primeFactors) : SL(2,ZMod (q*d)) →* GL (Fin 2) (ZMod (p:ℕ)) :=
  SpecialLinearGroup.toGL.comp ((SpecialLinearGroup.map (squarefreeAxis hq p)).comp (SpecialLinearGroup.map (smallReduction q d)))

theorem mixed_chart_action {q d : ℕ} (hq : Squarefree q) (g : SL(2,ZMod (q*d))) (x : RingLine (ZMod (q*d))) :
    mixedChart hq (g • x)=((fun p => axisGroup hq p g • (mixedChart hq x).1 p),
      SpecialLinearGroup.map (largeReduction q d) g • (mixedChart hq x).2) := by
  apply Prod.ext
  · funext p
    simp only [mixedChart,crtPoint,squarefreePoint,ring_line_map_action,field_point_action,axisGroup,MonoidHom.comp_apply]
  · exact ring_line_map_action _ _ _

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical InnerProductSpace ComplexConjugate
open Matrix

namespace BlomerPascadiResearch

theorem active_singular_energy {E F I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype I]
    (T : E →ₗ[ℂ] F) (b : OrthonormalBasis I ℂ E) (μ : I → ℝ)
    (he : ∀ i, T.adjoint (T (b i))=(μ i:ℂ) • b i) (x : E) (R : ℝ)
    (hR : ∀ i, ⟪b i,x⟫_ℂ≠0 → μ i≤R) : ‖T x‖^2 ≤ R*‖x‖^2 := by
  let A := T.adjoint.comp T
  have ha : A x = ∑ i,⟪b i,x⟫_ℂ • ((μ i:ℂ) • b i) := by
    calc
      _ = A (∑ i,⟪b i,x⟫_ℂ • b i) := congrArg A (b.sum_repr' x).symm
      _ = _ := by simp only [map_sum,map_smul,A,LinearMap.comp_apply,he]
  have ht (i : I) : ⟪b i,x⟫_ℂ*((μ i:ℂ)*⟪x,b i⟫_ℂ) = ((μ i*‖⟪b i,x⟫_ℂ‖^2:ℝ):ℂ) := by
    rw [← inner_conj_symm x (b i),mul_left_comm,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]
  have henn : ⟪T x,T x⟫_ℂ = ((∑ i,μ i*‖⟪b i,x⟫_ℂ‖^2:ℝ):ℂ) := by
    rw [← LinearMap.adjoint_inner_right]
    change ⟪x,A x⟫_ℂ=_
    rw [ha,inner_sum,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by simpa only [inner_smul_right] using ht i
  have hr : ‖T x‖^2=∑ i,μ i*‖⟪b i,x⟫_ℂ‖^2 := by
    have hh := congrArg Complex.re henn
    simpa only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] using hh
  rw [hr,← b.sum_sq_norm_inner_right x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hz : ⟪b i,x⟫_ℂ=0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_right (hR i hz) (sq_nonneg _)

theorem matrix_active_singular_energy {X : Type*} [Fintype X] [DecidableEq X] (T : Matrix X X ℂ)
    (x : EuclideanSpace ℂ X) (R : ℝ)
    (hb : let h := Matrix.isHermitian_conjTranspose_mul_self T
      ∀ i, ⟪h.eigenvectorBasis i,x⟫_ℂ ≠ 0 → h.eigenvalues i ≤ R) :
    ‖T.toEuclideanLin x‖^2 ≤ R*‖x‖^2 := by
  let h := Matrix.isHermitian_conjTranspose_mul_self T
  apply active_singular_energy T.toEuclideanLin h.eigenvectorBasis h.eigenvalues _ x R hb
  intro i
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  apply WithLp.ofLp_injective 2
  change T.conjTranspose *ᵥ (T *ᵥ ⇑(h.eigenvectorBasis i)) = (h.eigenvalues i : ℂ) • ⇑(h.eigenvectorBasis i)
  rw [Matrix.mulVec_mulVec]
  simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal] using! h.mulVec_eigenvectorBasis i

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups InnerProductSpace ComplexOrder
open Matrix

namespace BlomerPascadiResearch

variable {c : ℕ} [NeZero c] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))]
    {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]

noncomputable def regularGram (π : SL(2,ZMod c) →* Q) (H : ℕ) :=
  MonoidAlgebra.lift ℂ _ _ (quotientMatrixAction π (ringMatrixAction c)) (ringGramElement c H)

set_option maxRecDepth 10000 in
theorem packet_singular_trace {B H : ℕ} (π : SL(2,ZMod c) →* Q) [Fintype π.ker]
    (r : Q → SL(2,ZMod c)) (hr : ∀ i, π (r i)=i)
    (hB : (flatCoefficients (fun g : π.ker => ringMatrixAction c g.val)).rank ≤ B)
    {I : Type*} (s : Finset I) (f : I → ZMod c) (a : I → ℂ) (hu : ∀ i ∈ s, IsUnit (f i))
    (n : ℕ) (i : RingLine (ZMod c)) :
    let h := Matrix.isHermitian_conjTranspose_mul_self (ringSandwich c H)
    ⟪h.eigenvectorBasis i, WithLp.toLp 2 (ringLift (fun x => packet s f a (-x)))⟫_ℂ≠0 →
    (c:ℝ)^2*(h.eigenvalues i)^n ≤ (4*(c.divisors.card:ℝ)^2)^2*(B:ℝ)*‖((regularGram π H)^n).trace‖ := by
  let T := ringSandwich c H
  let h := Matrix.isHermitian_conjTranspose_mul_self T
  let v := h.eigenvectorBasis i
  let μ := h.eigenvalues i
  let k := ringGramElement c H
  let b := (EuclideanSpace.basisFun (RingLine (ZMod c)) ℂ).toBasis
  change ⟪v,WithLp.toLp 2 (ringLift (fun x => packet s f a (-x)))⟫_ℂ≠0 →
    (c:ℝ)^2*μ^n ≤ (4*(c.divisors.card:ℝ)^2)^2*(B:ℝ)*‖((regularGram π H)^n).trace‖
  intro hn
  obtain ⟨j,hj,hjv⟩ := packet_detects_frequency (c := c) s f a v hn
  have hμ : 0≤μ := (Matrix.posSemidef_conjTranspose_mul_self T).eigenvalues_nonneg i
  have he : ((ringHilbert c).asAlgebraHom k) v=(μ:ℂ) • v := by
    rw [show (ringHilbert c).asAlgebraHom k=(T.conjTranspose*T).toEuclideanLin from ring_gram_evaluation H]
    apply WithLp.ofLp_injective 2
    change (T.conjTranspose*T)*ᵥ ⇑v=(μ:ℂ) • ⇑v
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.ofReal_eq_complex_ofReal] using! h.mulVec_eigenvectorBasis i
  rw [representation_element_sum] at he
  have hA : (regularGram π H).PosSemidef := matrix_gram_positive _ _ _ _ (lifted_star π _ ring_matrix_star)
  exact primitive_amplified_trace π r hr (ringHilbert c) (permutation_hilbert_isometry _ _) b hB
    k.coeff.support k.coeff v μ hμ he (hu j hj) (affineFrequencyFunctional (f j)) hjv (affine_frequency_translation _)
    _ hA (lifted_gram_sum b (ringHilbert c) π k) n

theorem ring_packet_energy_of_trace {B H n : ℕ} (π : SL(2,ZMod c) →* Q) [Fintype π.ker]
    (r : Q → SL(2,ZMod c)) (hr : ∀ i,π (r i)=i)
    (hB : (flatCoefficients (fun g : π.ker => ringMatrixAction c g.val)).rank ≤ B)
    (hn : n ≠ 0) {R : ℝ} (hR : 0≤R)
    (ht : (4*(c.divisors.card:ℝ)^2)^2*(B:ℝ)*‖((regularGram π H)^n).trace‖ ≤ (c:ℝ)^2*R^n)
    {I : Type*} (s : Finset I) (f : I → ZMod c) (a : I → ℂ) (hu : ∀ i ∈ s, IsUnit (f i)) :
    let v := WithLp.toLp 2 (ringLift (fun x => packet s f a (-x)))
    ‖(ringSandwich c H).toEuclideanLin v‖^2 ≤ R*‖v‖^2 := by
  apply matrix_active_singular_energy
  intro _ i hi
  have hh := (packet_singular_trace π r hr hB s f a hu n i hi).trans ht
  have hc : 0<(c:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  exact le_of_pow_le_pow_left₀ hn hR (le_of_mul_le_mul_left hh (sq_pos_of_pos hc))

end BlomerPascadiResearch

end
