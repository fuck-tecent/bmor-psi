import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.RingPacketTransfer
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FourthGramWords
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrincipalActionCode
import Mathlib.Analysis.InnerProductSpace.Adjoint

section

open scoped BigOperators Classical MatrixGroups Kronecker
open Matrix hiding mul_inv_rev
open OnePoint

namespace BlomerPascadiResearch

abbrev MixedLine (q d : ℕ) := ProductLine q × RingLine (ZMod d)

noncomputable def mixedMatrix {q d : ℕ} [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    (hq : Squarefree q) (g : SL(2,ZMod (q*d))) : Matrix (MixedLine q d) (MixedLine q d) ℂ :=
  productR (fun p => (axisGroup hq p g)⁻¹) ⊗ₖ ringMatrixAction d (modulusHom (dvd_mul_left d q) g)

theorem mixed_matrix_mul {q d : ℕ} [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    (hq : Squarefree q) (g h : SL(2,ZMod (q*d))) : mixedMatrix hq g*mixedMatrix hq h=mixedMatrix hq (g*h) := by
  simp only [mixedMatrix,← Matrix.mul_kronecker_mul,productR_mul,map_mul,mul_inv_rev]

theorem mixed_matrix_adjoint {q d : ℕ} [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    (hq : Squarefree q) (g : SL(2,ZMod (q*d))) : (mixedMatrix hq g).conjTranspose=mixedMatrix hq g⁻¹ := by
  simp only [mixedMatrix,Matrix.conjTranspose_kronecker,productR_adjoint,ring_matrix_star,map_inv,inv_inv]

theorem local_centered_entry {F : Type*} [Field F] [Fintype F] [DecidableEq F] (g : GL (Fin 2) F) (x y : OnePoint F) :
    projectiveR g x y=(if g • x=y then (1:ℂ) else 0)-(Fintype.card (OnePoint F):ℂ)⁻¹ := by
  change (_ - meanMatrix (OnePoint F)) x y=_
  simp only [Matrix.sub_apply,meanMatrix,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply]
  by_cases he : g • x=y <;> simp [he]

theorem mixed_matrix_entry {q d : ℕ} [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    (hq : Squarefree q) (g : SL(2,ZMod (q*d))) (x y : MixedLine q d) :
    mixedMatrix hq g x y =
      (∏ p : q.primeFactors, ((if (axisGroup hq p g)⁻¹ • x.1 p=y.1 p then (1:ℂ) else 0)-
        (Fintype.card (OnePoint (ZMod (p:ℕ))):ℂ)⁻¹))*
      (if (modulusHom (dvd_mul_left d q) g)⁻¹ • x.2=y.2 then 1 else 0) := by
  change (∏ p,projectiveR _ (x.1 p) (y.1 p))*ringMatrixAction d _ x.2 y.2=_
  simp only [local_centered_entry,ringMatrixAction,matrix_action_apply,ringHilbert,permutation_hilbert_matrix]

theorem mixed_matrix_chart_column {q d : ℕ} [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    (hq : Squarefree q) (g : SL(2,ZMod (q*d))) (x : MixedLine q d) (z : RingLine (ZMod (q*d))) :
    mixedMatrix hq 1 x (mixedChart hq (g • z))=mixedMatrix hq g x (mixedChart hq z) := by
  rw [mixed_chart_action,mixed_matrix_entry,mixed_matrix_entry]
  simp only [map_one,inv_one,one_smul,inv_smul_eq_iff]
  rfl

theorem mixed_matrix_chart_row {q d : ℕ} [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    (hq : Squarefree q) (g : SL(2,ZMod (q*d))) (z : RingLine (ZMod (q*d))) (x : MixedLine q d) :
    mixedMatrix hq g (mixedChart hq z) x=mixedMatrix hq 1 (mixedChart hq (g⁻¹ • z)) x := by
  rw [mixed_chart_action,mixed_matrix_entry,mixed_matrix_entry]
  simp only [map_one,inv_one,one_smul,map_inv]
  rfl

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups Kronecker
open Matrix

namespace BlomerPascadiResearch

theorem rank_constant_tensor {G X Y : Type*} [Fintype X] [Fintype G] (A : G → Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    (flatCoefficients (fun g => A g ⊗ₖ B)).rank ≤ (Fintype.card X)^2 := by
  let L : Matrix ((X×Y)×(X×Y)) (X×X) ℂ := fun ij t =>
    if t=(ij.1.1,ij.2.1) then B ij.1.2 ij.2.2 else 0
  have he : flatCoefficients (fun g => A g ⊗ₖ B)=L*flatCoefficients A := by
    ext ij g
    change A g ij.1.1 ij.2.1*B ij.1.2 ij.2.2 = ∑ t : X×X,(if t=(ij.1.1,ij.2.1) then B ij.1.2 ij.2.2 else 0)*A g t.1 t.2
    rw [Finset.sum_eq_single (ij.1.1,ij.2.1)]
    · simp [mul_comm]
    · intro t _ ht; simp [ht]
    · simp
  rw [he]
  exact (Matrix.rank_mul_le_right ..).trans ((Matrix.rank_le_card_height _).trans_eq (by simp [pow_two]))

theorem product_line_size {q : ℕ} (hq : Squarefree q) : Fintype.card (ProductLine q)≤q*q.divisors.card := by
  have card (p : q.primeFactors) : Fintype.card (OnePoint (ZMod (p:ℕ)))=p.val+1 := (Fintype.card_option ..).trans (by rw [ZMod.card])
  change Fintype.card (∀ p : q.primeFactors,OnePoint (ZMod (p:ℕ))) ≤ _
  rw [Fintype.card_pi]
  simp only [card]
  calc
    _ ≤ ∏ p : q.primeFactors,(p.val*2) := Finset.prod_le_prod fun p _ => by have := (Nat.prime_of_mem_primeFactors p.property).pos; omega
    _ = q*(2^q.primeFactors.card) := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_coe]
      congr 1
      rw [Finset.prod_coe_sort q.primeFactors (fun p : ℕ => p),Nat.prod_primeFactors_of_squarefree hq]
    _ ≤ _ := Nat.mul_le_mul_left _ (prime_subsets_le_divisor_count hq.ne_zero)

theorem mixed_kernel_rank {q d : ℕ} [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    (hq : Squarefree q) [Fintype (modulusHom (dvd_mul_left d q)).rangeRestrict.ker] :
    (flatCoefficients (fun g : (modulusHom (dvd_mul_left d q)).rangeRestrict.ker => mixedMatrix hq g.val)).rank ≤ (q*q.divisors.card)^2 := by
  let K := (modulusHom (dvd_mul_left d q)).rangeRestrict.ker
  let A (g : K) := productR (fun p => (axisGroup hq p g.val)⁻¹)
  have he (g : K) : mixedMatrix hq g.val = A g ⊗ₖ (1:Matrix (RingLine (ZMod d)) _ ℂ) := by
    have h₁ : modulusHom (dvd_mul_left d q) g.val=1 := congrArg Subtype.val (show (modulusHom (dvd_mul_left d q)).rangeRestrict g.val=1 from g.property)
    rw [mixedMatrix,h₁,map_one]
  simp_rw [he]
  exact (rank_constant_tensor A _).trans (Nat.pow_le_pow_left (product_line_size hq) _)

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical InnerProductSpace MatrixGroups
open Matrix

namespace BlomerPascadiResearch

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

abbrev supportedSpace (S : G → Module.End ℂ V) := LinearMap.range (S 1)

theorem supported_identity (S : G → Module.End ℂ V) (hm : ∀ g h,S g*S h=S (g*h)) (v : supportedSpace S) :
    S 1 v.val=v.val := by
  obtain ⟨x,hx⟩ := v.property
  rw [← hx]
  change (S 1*S 1) x=S 1 x
  rw [hm,one_mul]

theorem supported_mem (S : G → Module.End ℂ V) (hm : ∀ g h,S g*S h=S (g*h)) (g : G) (v : V) : S g v∈supportedSpace S := by
  refine ⟨S g v,?_⟩
  change (S 1*S g) v=_
  rw [hm,one_mul]

def supportedRep (S : G → Module.End ℂ V) (hm : ∀ g h,S g*S h=S (g*h)) : Representation ℂ G (supportedSpace S) where
  toFun g := (S g).restrict (fun v _ => supported_mem S hm g v)
  map_one' := LinearMap.ext fun v => Subtype.ext (supported_identity S hm v)
  map_mul' g h := LinearMap.ext fun v => Subtype.ext (congrArg (fun F : Module.End ℂ V => F v.val) (hm g h).symm)

theorem supported_isometry (S : G → Module.End ℂ V) (hm : ∀ g h,S g*S h=S (g*h))
    (hs : ∀ g,(S g).adjoint=S g⁻¹) (g : G) (v : supportedSpace S) : ‖supportedRep S hm g v‖=‖v‖ := by
  change ‖S g v.val‖=‖v.val‖
  have he : (S g).adjoint (S g v.val)=v.val := by
    rw [hs]
    change (S g⁻¹*S g) v.val=_
    rw [hm,inv_mul_cancel,supported_identity S hm v]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hinner := congrArg Complex.re (LinearMap.adjoint_inner_right (S g) v.val (S g v.val))
  rw [he] at hinner
  simpa only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] using hinner.symm

theorem supported_trace (S : G → Module.End ℂ V) (hm : ∀ g h,S g*S h=S (g*h)) (g : G) :
    LinearMap.trace ℂ _ (supportedRep S hm g)=LinearMap.trace ℂ _ (S g) := by
  let i := (supportedSpace S).subtype
  let r := ((S 1).rangeRestrict).comp (S g)
  have hl : i.comp r=S g := by
    ext x
    change (S 1*S g) x=S g x
    rw [hm,one_mul]
  have hr : r.comp i=supportedRep S hm g := by
    apply LinearMap.ext; intro x
    apply Subtype.ext
    change (S 1*S g) x.val=S g x.val
    rw [hm,one_mul]
  rw [← hr,LinearMap.trace_comp_comm',hl]

theorem supported_coefficient_rank {H X Y : Type*} [Fintype H] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (S : G → Module.End ℂ V) (hm : ∀ g h,S g*S h=S (g*h)) (f : H → G)
    (b : Module.Basis X ℂ V) (a : Module.Basis Y ℂ (supportedSpace S)) :
    (flatCoefficients (fun t => LinearMap.toMatrix a a (supportedRep S hm (f t)))).rank ≤
      (flatCoefficients (fun t => LinearMap.toMatrix b b (S (f t)))).rank := by
  let p := (S 1).rangeRestrict
  let i := (supportedSpace S).subtype
  have he (t : H) : supportedRep S hm (f t) = p.comp ((S (f t)).comp i) := by
    apply LinearMap.ext; intro x
    apply Subtype.ext
    change S (f t) x.val=(S 1*S (f t)) x.val
    rw [hm,one_mul]
  simp_rw [he,LinearMap.toMatrix_comp a b a,LinearMap.toMatrix_comp a b b]
  exact flat_compression_rank _ _ _

end BlomerPascadiResearch

end
