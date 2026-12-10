import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SupportedRepresentation
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.FourthGramWords

section

open scoped BigOperators Classical MatrixGroups InnerProductSpace
open Matrix

namespace BlomerPascadiResearch

variable {q d : ℕ} [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]

noncomputable def mixedEnd (hq : Squarefree q) (g : SL(2,ZMod (q*d))) :
    Module.End ℂ (EuclideanSpace ℂ (MixedLine q d)) := (mixedMatrix hq g).toEuclideanLin

theorem mixed_end_mul (hq : Squarefree q) (g h : SL(2,ZMod (q*d))) : mixedEnd hq g*mixedEnd hq h=mixedEnd hq (g*h) := by
  apply LinearMap.ext; intro v
  apply WithLp.ofLp_injective 2
  change mixedMatrix hq g *ᵥ (mixedMatrix hq h *ᵥ ⇑v)=mixedMatrix hq (g*h) *ᵥ ⇑v
  rw [Matrix.mulVec_mulVec,mixed_matrix_mul]

theorem mixed_end_adjoint (hq : Squarefree q) (g : SL(2,ZMod (q*d))) : (mixedEnd hq g).adjoint=mixedEnd hq g⁻¹ := by
  rw [mixedEnd,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,mixed_matrix_adjoint]
  rfl

noncomputable abbrev mixedRep (hq : Squarefree q) := supportedRep (mixedEnd (d:=d) hq) (mixed_end_mul hq)

theorem mixed_rep_rank (hq : Squarefree q) {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℂ (supportedSpace (mixedEnd (d:=d) hq))) [Fintype (modulusHom (dvd_mul_left d q)).rangeRestrict.ker] :
    (flatCoefficients (fun t : (modulusHom (dvd_mul_left d q)).rangeRestrict.ker => LinearMap.toMatrix b b (mixedRep hq t.val))).rank ≤
      (q*q.divisors.card)^2 := by
  let a := (EuclideanSpace.basisFun (MixedLine q d) ℂ).toBasis
  have hmat (g : SL(2,ZMod (q*d))) : LinearMap.toMatrix a a (mixedEnd hq g)=mixedMatrix hq g :=
    LinearMap.toMatrix_toLin a a _
  have h := supported_coefficient_rank (mixedEnd hq) (mixed_end_mul hq) (fun t : (modulusHom (dvd_mul_left d q)).rangeRestrict.ker => t.val) a b
  simp_rw [hmat] at h
  exact h.trans (mixed_kernel_rank hq)

theorem mixed_rep_trace (hq : Squarefree q) {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I ℂ (supportedSpace (mixedEnd (d:=d) hq))) (g : SL(2,ZMod (q*d))) :
    (LinearMap.toMatrix b b (mixedRep hq g)).trace=(mixedMatrix hq g).trace := by
  let a := (EuclideanSpace.basisFun (MixedLine q d) ℂ).toBasis
  rw [← LinearMap.trace_eq_matrix_trace,supported_trace,LinearMap.trace_eq_matrix_trace ℂ a]
  rw [show LinearMap.toMatrix a a (mixedEnd hq g)=mixedMatrix hq g from LinearMap.toMatrix_toLin a a _]

theorem orthonormal_action_star {G W I : Type*} [Group G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Fintype I] [DecidableEq I]
    (σ : Representation ℂ G W) (hs : ∀ g w,‖σ g w‖=‖w‖) (b : OrthonormalBasis I ℂ W) (g : G) :
    (matrixAction b.toBasis σ g).conjTranspose=matrixAction b.toBasis σ g⁻¹ := by
  let U := orthonormalCoordinates σ hs b
  exact congrArg Subtype.val (map_inv U g).symm

variable [Fintype (RingLine (ZMod (q*d)))] [DecidableEq (RingLine (ZMod (q*d)))]

noncomputable def mixedColumns (hq : Squarefree q) : Matrix (MixedLine q d) (RingLine (ZMod (q*d))) ℂ :=
  (mixedMatrix hq (1:SL(2,ZMod (q*d)))).submatrix id (mixedChart hq)

theorem mixed_columns_left (hq : Squarefree q) (g : SL(2,ZMod (q*d))) :
    (mixedMatrix hq g*mixedColumns hq : Matrix (MixedLine q d) (RingLine (ZMod (q*d))) ℂ)=(mixedMatrix hq g).submatrix id (mixedChart hq) := by
  ext x z
  change (mixedMatrix hq g*mixedMatrix hq (1:SL(2,ZMod (q*d))) : Matrix (MixedLine q d) (MixedLine q d) ℂ) x (mixedChart hq z)=_
  rw [mixed_matrix_mul,mul_one]
  rfl

theorem mixed_columns_action [NeZero (q*d)] (hq : Squarefree q) (g : SL(2,ZMod (q*d))) :
    (mixedMatrix hq g*mixedColumns hq : Matrix (MixedLine q d) (RingLine (ZMod (q*d))) ℂ)=mixedColumns hq*ringMatrixAction (q*d) g := by
  rw [mixed_columns_left]
  ext y z
  change mixedMatrix hq g y (mixedChart hq z)=∑ x : RingLine (ZMod (q*d)),
    mixedMatrix hq 1 y (mixedChart hq x)*ringMatrixAction (q*d) g x z
  simp only [ringMatrixAction,matrix_action_apply,ringHilbert,permutation_hilbert_matrix,inv_smul_eq_iff]
  rw [Finset.sum_eq_single (g • z)]
  · simp [mixed_matrix_chart_column]
  · intro x _ hx; simp [hx]
  · simp

theorem mixed_columns_supported (hq : Squarefree q) (u : EuclideanSpace ℂ (RingLine (ZMod (q*d)))) :
    (mixedColumns (d:=d) hq).toEuclideanLin u ∈ supportedSpace (mixedEnd hq) := by
  refine ⟨(mixedColumns hq).toEuclideanLin u,?_⟩
  apply WithLp.ofLp_injective 2
  change mixedMatrix hq 1 *ᵥ (mixedColumns hq *ᵥ ⇑u)=mixedColumns hq *ᵥ ⇑u
  rw [Matrix.mulVec_mulVec]
  exact congrArg (fun A : Matrix (MixedLine q d) (RingLine (ZMod (q*d))) ℂ => A *ᵥ ⇑u) (mixed_columns_left hq (1:SL(2,ZMod (q*d))))

noncomputable def mixedIntertwiner [NeZero (q*d)] (hq : Squarefree q) :
    Representation.IntertwiningMap (ringHilbert (q*d)) (mixedRep hq) where
  toLinearMap := (mixedColumns hq).toEuclideanLin.codRestrict _ (mixed_columns_supported hq)
  isIntertwining' g := by
    apply LinearMap.ext; intro v
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    have hM : ringMatrixAction (q*d) g *ᵥ ⇑v = ⇑(ringHilbert (q*d) g v) :=
      LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun _ ℂ).toBasis (EuclideanSpace.basisFun _ ℂ).toBasis _ _
    change mixedColumns hq *ᵥ ⇑(ringHilbert (q*d) g v)=mixedMatrix hq g *ᵥ (mixedColumns hq *ᵥ ⇑v)
    rw [← hM,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    exact congrArg (fun A : Matrix (MixedLine q d) (RingLine (ZMod (q*d))) ℂ => A *ᵥ ⇑v) (mixed_columns_action hq g).symm

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

theorem shifted_character_sum_zero {A : Type*} [AddCommGroup A] [Fintype A] (χ : AddChar A ℂ)
    (b : A → ℂ) {t : A} (ht : χ t≠1) (hb : ∀ x,b (x+t)=b x) : (∑ x,χ x*b x)=0 := by
  let S := ∑ x,χ x*b x
  have he : S=χ t*S := by
    calc
      _ = ∑ x,χ (x+t)*b (x+t) := (Equiv.sum_comp (Equiv.addRight t) (fun x => χ x*b x)).symm
      _ = _ := by dsimp only [S]; simp only [AddChar.map_add_eq_mul,hb,Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  have hz : (1-χ t)*S=0 := by linear_combination he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht.symm)

theorem centered_delta_cancellation {I A : Type*} [Fintype I] [Fintype A] [AddCommGroup A]
    (χ : AddChar A ℂ) (b : A → ℂ) (f : I → A → ℂ) (a : I → ℂ)
    (h : ∀ i,∃ t : A,χ t≠1 ∧ (∀ x,b (x+t)=b x) ∧ ∀ j,j≠i → ∀ x,f j (x+t)=f j x) :
    (∑ x,(χ x*b x)*(∏ i,(f i x-a i)))=(∑ x,(χ x*b x)*∏ i,f i x) := by
  classical
  let s := (Finset.univ : Finset I)
  let T (u : Finset I) (x : A) := (χ x*b x)*((∏ i∈u,-a i)*(∏ i∈s \ u,f i x))
  have expand (x : A) : (χ x*b x)*(∏ i,(f i x-a i)) = ∑ u ∈ s.powerset,T u x := by
    simp only [sub_eq_neg_add,Finset.prod_add,Finset.mul_sum,T,s]
  calc
    _ = ∑ u ∈ s.powerset,∑ x,T u x := by simp_rw [expand]; exact Finset.sum_comm
    _ = ∑ x,T ∅ x := by
      apply Finset.sum_eq_single ∅
      · intro u _ hu
        obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hu
        obtain ⟨t,ht,hb,hf⟩ := h i
        let B (x : A) := b x*((∏ j∈u,-a j)*(∏ j∈s \ u,f j x))
        have he (x : A) : T u x=χ x*B x := by dsimp only [T,B]; ring
        simp_rw [he]
        apply shifted_character_sum_zero χ B ht
        intro x
        dsimp only [B]
        rw [hb]
        congr 2
        apply Finset.prod_congr rfl
        intro j hj
        exact hf j (fun hj' => (Finset.mem_sdiff.mp hj).2 (hj' ▸ hi)) x
      · simp
    _ = _ := by simp [T,s]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix OnePoint

namespace BlomerPascadiResearch

theorem line_map_affine {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) :
    ringLineMap φ (affineRingPoint x)=affineRingPoint (φ x) := by
  rw [affineRingPoint,ring_line_map_mk]
  apply congrArg QuotientGroup.mk
  apply Subtype.ext
  ext i j
  change φ (stepMatrix x i j)=stepMatrix (φ x) i j
  fin_cases i <;> fin_cases j <;> simp [stepMatrix]

theorem field_point_affine {F : Type*} [Field F] [DecidableEq F] (x : F) :
    fieldPoint (affineRingPoint x)=(x:OnePoint F) := by
  rw [affineRingPoint,field_point_mk,OnePoint.smul_infty_eq_ite]
  change (if (1:F)=0 then ∞ else ((x/1:F):OnePoint F))=_
  simp

theorem mixed_affine_first {q d : ℕ} (hq : Squarefree q) (p : q.primeFactors) (x : ZMod (q*d)) :
    (mixedChart hq (affineRingPoint x)).1 p=((squarefreeAxis hq p (smallReduction q d x)):OnePoint (ZMod (p:ℕ))) := by
  simp only [mixedChart,squarefreePoint,crtPoint,line_map_affine,field_point_affine]

theorem mixed_affine_second {q d : ℕ} (hq : Squarefree q) (x : ZMod (q*d)) :
    (mixedChart hq (affineRingPoint x)).2=affineRingPoint (largeReduction q d x) :=
  line_map_affine _ _

theorem isolating_translation {q d : ℕ} (hq : Squarefree q) (hd : 0<d) (p : q.primeFactors) :
    ∃ t : ZMod (q*d), t≠0 ∧ (∀ x : ZMod (q*d),
      (mixedChart hq (affineRingPoint (x+t))).2=(mixedChart hq (affineRingPoint x)).2) ∧
      ∀ j : q.primeFactors,j≠p → ∀ x : ZMod (q*d),
      (mixedChart hq (affineRingPoint (x+t))).1 j=(mixedChart hq (affineRingPoint x)).1 j := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hpq := Nat.dvd_of_mem_primeFactors p.property
  have hq0 := Nat.pos_of_ne_zero hq.ne_zero
  let T := (q/(p:ℕ))*d
  have hT : 0<T := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hq0 hpq) hp.pos) hd
  have hTc : T<q*d := Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self hq0 hp.one_lt) hd
  refine ⟨(T:ZMod (q*d)),fun h => (Nat.not_dvd_of_pos_of_lt hT hTc) ((ZMod.natCast_eq_zero_iff ..).mp h),?_,?_⟩
  · intro x
    have hz : (T:ZMod d)=0 := (ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_left d _)
    simp only [mixed_affine_second,map_add,map_natCast,hz,add_zero]
  · intro j hj x
    have hjp : (j:ℕ)≠(p:ℕ) := fun h => hj (Subtype.ext h)
    have hjp' := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors j.property) hp).mpr hjp
    have hjT : (j:ℕ)∣T := dvd_mul_of_dvd_left
      (Nat.dvd_div_of_mul_dvd_right (hjp'.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors j.property) hpq)) d
    have hz : (T:ZMod (j:ℕ))=0 := (ZMod.natCast_eq_zero_iff ..).mpr hjT
    simp only [mixed_affine_first,map_add,map_natCast,hz,add_zero]

end BlomerPascadiResearch

end
