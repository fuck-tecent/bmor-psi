import Conjectures.Goldbach.FctCube10.Base
import Conjectures.Goldbach.FctCube10.OneData
import Conjectures.Goldbach.FctCube10.Jacobian
import Conjectures.Goldbach.FctCube10.CleanSquareCard
import Conjectures.Goldbach.FctCube10.CleanLocalSelmer
import Conjectures.Goldbach.FctCube10.CleanImageSupport
import Conjectures.Goldbach.FctCube10.CleanWeightedNorm
import Conjectures.Goldbach.FctCube10.Norm
import Mathlib.NumberTheory.NumberField.Discriminant.Different

section
-- C10PBridge
open NumberField Module Polynomial Algebra
open FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.PCheck
noncomputable section
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem twist_prime (plus:Bool) : Prime (twist plus) := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,twist_norm]
  exact (show Nat.Prime 2 by decide)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem twist_irr (plus:Bool) : Irreducible (X^5-C (twist plus)) := by
  let T:=twist plus
  have hp : Prime T := twist_prime _
  have hm : (X^5-C T).Monic := by monicity!
  have hd : (X^5-C T).natDegree=5 := natDegree_X_pow_sub_C _
  have he : (X^5-C T).IsEisensteinAt (Ideal.span {T}) := by
    constructor
    · rw [hm.leadingCoeff,Ideal.mem_span_singleton]
      exact hp.not_unit ∘ isUnit_of_dvd_one
    · intro n hn
      rw [hd] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> norm_num [coeff_X_pow,coeff_C]
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      simp only [coeff_sub,coeff_X_pow,show (5:ℕ)≠0 by decide,show (0:ℕ)≠5 by decide,
        if_false,coeff_C_zero,zero_sub,dvd_neg]
      intro h
      have hh : T*T ∣ T*1 := by rw [mul_one,←sq];exact h
      exact hp.not_unit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left hp.ne_zero).mp hh))
  exact he.irreducible ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    hm.isPrimitive (by rw [hd];decide)
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {plus:Bool}
  (x : 𝓞 L) (x5 : x^5=algebraMap (𝓞 K) (𝓞 L) (twist plus))
include x5 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem twist_minpoly : minpoly (𝓞 K) x=X^5-C (twist plus) := by
  have hm : (X^5-C (twist plus)).Monic := by monicity!
  have he : aeval x (X^5-C (twist plus))=0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero];exact x5
  have hi : IsIntegral (𝓞 K) x:=⟨_,hm,he⟩
  have hd := minpoly.isIntegrallyClosed_dvd hi he
  have hd' := (minpoly.irreducible hi).dvd_symm (twist_irr plus) hd
  exact (minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly hm he
    (degree_le_of_dvd hd' (minpoly.ne_zero hi))).symm
include x5 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem twist_adjoin (hdeg : Module.finrank K L=5) :
    Algebra.adjoin K {algebraMap (𝓞 L) L x}=⊤ := by
  have hm : (minpoly K (algebraMap (𝓞 L) L x)).natDegree=5 := by
    have hi : IsIntegral (𝓞 K) x:=IsIntegral.of_finite _ _
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hi,twist_minpoly x x5,
      Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,natDegree_X_pow_sub_C]
  apply Algebra.toSubmodule_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Subalgebra.finrank_toSubmodule,(Algebra.adjoin.powerBasis (IsIntegral.of_finite K _)).finrank,hdeg]
  exact hm
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem twist_scaling (plus:Bool) :
    FctCube10.Ramification.T (if plus then 2 else 1) = twist plus := by
  apply RingOfIntegers.coe_injective
  rw [FctCube10.Ramification.T_eq]
  cases plus
  · simp only [twist,Bool.false_eq_true,if_false,eps_one,map_sub,map_pow]
    change a*(1-a)=a-a^2
    ring
  · simp only [twist,if_true,map_add,map_sub,map_mul,map_pow,map_ofNat]
    change a*eps 2=2+a-2*a^2
    rw [show (2:ℤ)=1+1 by decide,eps_add,eps_one]
    linear_combination a_relation
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem twist_exists {s:ℤ} (e:AdjoinRoot (f s) ≃ₐ[K] L)
    (hs:s=if plus then 1 else -2) :
    ∃ x:𝓞 L, x^5=algebraMap (𝓞 K) (𝓞 L) (twist plus) ∧
      Algebra.adjoin K {algebraMap (𝓞 L) L x}=⊤ ∧ Module.finrank K L=5 := by
  obtain ⟨z,hz⟩ := FctCube10.Ramification.fifth_root e (if plus then 0 else 1)
  have hk : 2*s+5*(if plus then 0 else 1)=if plus then 2 else 1 := by
    rw [hs];cases plus <;> decide
  rw [hk,twist_scaling] at hz
  have hd:=FctCube10.Ramification.ext_degree e
  exact ⟨z,hz,twist_adjoin z hz hd,hd⟩
end
end FctCube10.PCheck
end
section
-- C10PMuUnit
open NumberField NumberField.InfinitePlace Module IsDedekindDomain
open FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.PCheck
noncomputable section
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {s:ℤ} {plus:Bool}
 (e:AdjoinRoot (f s) ≃ₐ[K] L) (hs:s=if plus then 1 else -2)
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
private theorem base_unique (φ ψ : K →+* ℝ) (x:K) : φ x=ψ x := by
  have h : φ.toRatAlgHom=ψ.toRatAlgHom := by
    apply pb.algHom_ext
    change φ a = ψ a
    apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)).injective
    change (φ a)^3=(ψ a)^3
    rw [←map_pow,←map_pow,sub_eq_zero.mp a_relation,map_ofNat,map_ofNat]
  exact DFunLike.congr_fun h x
include e hs in
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem twist_real_places : nrRealPlaces L=1 := by
  classical
  obtain ⟨x,hx,ht,hd⟩:=twist_exists (plus:=plus) e hs
  have he : finrank ℚ L=15 := by rw [←finrank_mul_finrank ℚ K L,degree,hd]
  have hreal : nrRealPlaces L ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro v w
    apply Subtype.ext
    apply embedding_injective L
    let φ := embedding_of_isReal v.prop
    let ψ := embedding_of_isReal w.prop
    have hb (u:K) : φ (algebraMap K L u)=ψ (algebraMap K L u) :=
      base_unique (φ.comp (algebraMap K L)) (ψ.comp (algebraMap K L)) u
    have hh : (x:L)^5=algebraMap K L (twist plus:K) := by
      rw [←map_pow,hx,←IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
        IsScalarTower.algebraMap_apply (𝓞 K) K L]
    have hroot : φ (x:L)=ψ (x:L) := by
      apply (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 5)).injective
      change (φ (x:L))^5=(ψ (x:L))^5
      rw [←map_pow φ,←map_pow ψ,hh,hb]
    have hall (z:L) : φ z=ψ z := by
      have hz : z∈Algebra.adjoin K {algebraMap (𝓞 L) L x} := by rw [ht];trivial
      induction hz using Algebra.adjoin_induction with
      | mem y hy => rw [Set.mem_singleton_iff] at hy;rw [hy];exact hroot
      | algebraMap y => exact hb y
      | add _ _ _ _ hy hz => rw [map_add,map_add,hy,hz]
      | mul _ _ _ _ hy hz => rw [map_mul,map_mul,hy,hz]
    apply DFunLike.ext
    intro z
    rw [←embedding_of_isReal_apply v.prop,←embedding_of_isReal_apply w.prop]
    exact congrArg Complex.ofReal (hall z)
  have hc := (card_add_two_mul_card_eq_rank L).trans he
  omega
include e hs in
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem unit_classes_card : Nat.card (Units.ModPow (𝓞 L) 2)=256 := by
  have hd : finrank ℚ L=15 := by
    rw [←finrank_mul_finrank ℚ K L,degree,FctCube10.Ramification.ext_degree e]
  have hc := (card_add_two_mul_card_eq_rank L).trans hd
  rw [twist_real_places e hs] at hc
  have hr := NumberField.Units.finrank_add_nrComplexPlaces_add_one L
  rw [hd] at hr
  have hu : finrank ℤ (Additive (𝓞 L)ˣ)=7 := by omega
  rw [Units.card_modPow_two (by rw [ringChar.eq_zero];decide),hu]
  decide
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem even_range (L:Type) [Field L] [NumberField L] [IsPrincipalIdealRing (𝓞 L)] :
    selmerGroup (R:=𝓞 L) (K:=L) (S:=∅) (n:=2) =
      (Units.ModPow.map (algebraMap (𝓞 L) L : (𝓞 L) →* L) 2).range := by
  have : Subsingleton (ClassGroup (𝓞 L)) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [Nat.card_eq_fintype_card];exact NumberField.classNumber_eq_one_iff.mpr inferInstance)).1
  exact selmerGroup_empty
end
end FctCube10.PCheck
end
section
-- C10PGap
open NumberField IsDedekindDomain WithZero
namespace FctCube10.PCheck.Sm
noncomputable section
variable {L:Type} [Field L] [NumberField L] {p:𝓞 L} {w:Valuation L ℤᵐ⁰}
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
structure Local18 (p:𝓞 L) (w:Valuation L ℤᵐ⁰) : Prop where
  hp : Prime p
  pw : Eqv w 1 (p:L)
  two : Eqv w 15 2
  un : ∀u:𝓞 L, ¬p∣u → Eqv w 0 (u:L)
variable (c:Local18 p w)
include c in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem gap18 {x y:L} {n:ℕ} (hn:n<9) (hy:Eqv w 0 y)
    (h:Eqv w (2*(n:ℤ)+1) (x^2-y^2)) : False := by
  have he : x^2-y^2=(x-y)*(x-y+2*y) := by ring
  rw [he] at h
  have hxy:=left_ne_zero_of_mul h.1
  have hc := c.two.mul hy
  have hv : Eqv w (ν w (x-y)) (x-y):=⟨hxy,rfl⟩
  by_cases hhi : 15≤ν w (x-y)
  · have hc' := hv.high.down hhi
    have hf := hc'.mul (hc'.add hc.high)
    have hh:=(hf.resolve_left h.1).trans_eq h.2
    omega
  have hh := (hv.mul (hv.add hc.high (by omega))).2.symm.trans h.2
  omega
include c in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 2048 in
theorem lead_obstruction {z:𝓞 L} {n:ℕ} (hn:n<9) (hz:Lead p n z)
    (u a:Lˣ) (ha:(u:L)=(z:L)*(a:L)^2) (hd:High w 18 ((u:L)-1)) : False := by
  obtain ⟨s,t,hs,ht,hz⟩:=hz
  have hu : Eqv w 0 (u:L):=by simpa using (eq_one w).add hd (by decide)
  have hyr:=c.un s hs
  have he : Eqv w (2*(n:ℤ)+1) ((z:L)-(s:L)^2):=by
    change Eqv w _ (algebraMap (𝓞 L) L z-(algebraMap (𝓞 L) L s)^2)
    rw [hz,map_add,map_pow,map_mul,map_pow,add_sub_cancel_left]
    simpa using ((c.pw.pow (2*n+1)).mul (c.un t ht))
  have he' := he.sub (((hyr.pow 2).high.mul hd).down (by norm_num : (18:ℤ)≤_)) (by omega)
  have he'' := he'.div hu
  rw [sub_zero,show ((z:L)-(s:L)^2-(s:L)^2*((u:L)-1))/(u:L)=(a:L)⁻¹^2-(s:L)^2 by
    have hu0:=u.ne_zero
    have ha0:=a.ne_zero
    rw [div_eq_iff hu0,ha]
    field_simp
    ring] at he''
  exact gap18 c hn hyr he''
end
end FctCube10.PCheck.Sm
end
section
-- C10PLadder
open NumberField IsDedekindDomain WithZero
namespace FctCube10.PCheck.Sm.Ladder
noncomputable section
variable {L:Type} [Field L] [NumberField L]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
abbrev Classes (L:Type) [Field L] := Units.ModPow L 2
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
def Depth (p:𝓞 L) (n:ℕ) (c:Classes L) : Prop :=
  n<9 ∧ ∃ z:𝓞 L, Lead p n z ∧ ∃ u:Lˣ, (u:L)=(z:L) ∧ (u:Classes L)=c
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
def Above (p:𝓞 L) (n:ℕ) (c:Classes L) := ∃ i:ℕ, n ≤ i ∧ Depth p i c
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
def Pack (p:𝓞 L) (G:Subgroup (Classes L)) (n k:ℕ) : Prop :=
  ∃ ι:Type, Finite ι ∧ Nat.card ι=k ∧ ∃ f:ι→Classes L, (∀ i, f i ∈ G) ∧
    ∀ i j, i≠j → Above p n (f i * f j)
variable {n m k:ℕ} {c d:Classes L} {G:Subgroup (Classes L)} {p:𝓞 L} {w:Valuation L ℤᵐ⁰}
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem Depth.obstruction (h:Depth p n c) (s:Local18 p w) (u:Lˣ) (hu:(u:Classes L)=c)
    (hd:High w 18 ((u:L)-1)) : False := by
  obtain ⟨hn,z,hz,b,hb,he⟩:=h
  obtain ⟨a,ha⟩:=Units.ModPow.mk_eq_mk_iff.mp (hu.trans he.symm)
  refine lead_obstruction s hn hz u a ?_ hd
  rw [ha,Units.val_mul,Units.val_pow_eq_pow_val,hb]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem Depth.mul (h:Depth p n c) (h':Depth p m d) (hp:Prime p) (hlt:n<m) :
    Depth p n (c*d) := by
  obtain ⟨hn,z,hz,b,hb,he⟩:=h
  obtain ⟨_,z',hz',b',hb',he'⟩:=h'
  refine ⟨hn,z*z',Lead.mul hp hz hz' hlt,b*b',?_,?_⟩
  · rw [Units.val_mul,hb,hb'];rfl
  · rw [QuotientGroup.mk_mul,he,he']
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem pack_one (p:𝓞 L) (G:Subgroup (Classes L)) : Pack p G 9 1 := by
  exact ⟨Unit,inferInstance,by simp,fun _=>1,fun _=>G.one_mem,
    fun i j h=>False.elim (h (Subsingleton.elim i j))⟩
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem twice (c:Classes L) : c*c=1 := by rw [←sq];exact Units.ModPow.pow_eq_one c
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem Pack.step (h:Pack p G m k) (hp:Prime p) (hc:c∈G) (hn:Depth p n c) (hgap:n<m) :
    Pack p G n (2*k) := by
  obtain ⟨ι,hi,hk,f,hf,hf'⟩:=h
  let g : Bool × ι → Classes L := fun i => (if i.1 then c else 1)*f i.2
  have old (i j:ι) (hne:i≠j) : Above p n (f i*f j) := by
    obtain ⟨d,hd,hd'⟩:=hf' i j hne
    exact ⟨d,hgap.le.trans hd,hd'⟩
  have fresh (i j:ι) : Above p n (c*(f i*f j)) := by
    by_cases h:i=j
    · rw [h,twice,mul_one];exact ⟨n,le_rfl,hn⟩
    obtain ⟨d,hd,hd'⟩:=hf' i j h
    exact ⟨n,le_rfl,hn.mul hd' hp (hgap.trans_le hd)⟩
  refine ⟨Bool×ι,inferInstance,?_,g,?_,?_⟩
  · rw [Nat.card_prod,hk];simp
  · intro i
    apply G.mul_mem _ (hf _)
    split_ifs
    · exact hc
    · exact G.one_mem
  · rintro ⟨(_|_),i⟩ ⟨(_|_),j⟩ hne <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,one_mul]
    · exact old i j (fun e=>hne (by rw [e]))
    · rw [mul_left_comm];exact fresh i j
    · rw [mul_assoc];exact fresh i j
    · rw [mul_mul_mul_comm,twice,one_mul];exact old i j (fun e=>hne (by rw [e]))
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 7000 in
theorem Pack.unique (h:Pack p G n k) (s:Local18 p w) (hfin:Finite G) (hsize:Nat.card G≤k)
    (u:Lˣ) (hu:(u:Classes L)∈G) (hd:High w 18 ((u:L)-1)) :
    (u:Classes L)=1 := by
  obtain ⟨ι,hi,hk,f,hf,hf'⟩:=h
  let g : ι → G := fun i => ⟨f i,hf i⟩
  have inj : Function.Injective g := by
    intro i j he
    by_contra hne
    obtain ⟨d,_,hD⟩:=hf' i j hne
    have ee : f i=f j := congrArg Subtype.val he
    rw [ee,twice] at hD
    exact hD.obstruction s 1 (by simp) (by simp [High])
  have hs : Function.Surjective g :=
    ((Nat.bijective_iff_injective_and_card g).mpr
      ⟨inj,le_antisymm (Nat.card_le_card_of_injective _ inj) (by rw [hk];exact hsize)⟩).2
  obtain ⟨i,hi⟩:=hs ⟨_,hu⟩
  obtain ⟨j,hj⟩:=hs 1
  have hi' : f i=(u:Classes L) := congrArg Subtype.val hi
  have hj' : f j=1 := congrArg Subtype.val hj
  by_cases h:i=j
  · exact hi'.symm.trans (h ▸ hj')
  obtain ⟨d,_,hD⟩:=hf' i j h
  rw [hi',hj',mul_one] at hD
  exact (hD.obstruction s u rfl hd).elim
end
end FctCube10.PCheck.Sm.Ladder
end
section
-- C10PRelative
open NumberField Module Algebra FctCube10.PureCubic
namespace FctCube10.PCheck
noncomputable section
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
private def rm {R:Type} [CommRing R] (t u v w j k : R) : Matrix (Fin 5) (Fin 5) R :=
  !![u,t*k,t*j,t*w,t*v; v,u,t*k,t*j,t*w; w,v,u,t*k,t*j; j,w,v,u,t*k; k,j,w,v,u]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
private theorem rm_det {R:Type} [CommRing R] (t u v w j k : R) :
    (rm t u v w j k).det = poly (-t) u v w j k := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_four]
  simp only [Matrix.det_succ_row_zero (n:=3),Fin.sum_univ_four,Matrix.det_fin_three,
    Matrix.submatrix_apply]
  norm_num [Fin.succAbove,rm,Matrix.cons_val,poly]
  ring
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {plus:Bool}
  (x : 𝓞 L) (x5 : x^5=algebraMap (𝓞 K) (𝓞 L) (twist plus)) (hdeg:Module.finrank K L=5)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
private theorem rm_column (z : L) (t : K) (hz : z^5=algebraMap K L t)
    (b : Basis (Fin 5) K L) (hb : ∀ i : Fin 5, b i = z^i.val)
    (u v w j k : K) (l:Fin 5) :
    b.equivFun ((algebraMap K L u+algebraMap K L v*z+algebraMap K L w*z^2+
      algebraMap K L j*z^3+algebraMap K L k*z^4)*b l) = fun i => rm t u v w j k i l := by
  apply b.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,Basis.equivFun_symm_apply,Fin.sum_univ_succ,Fin.sum_univ_four]
  fin_cases l <;> norm_num [rm,hb,Algebra.smul_def]
  · ring
  · linear_combination (algebraMap K L k)*hz
  · linear_combination (algebraMap K L j+algebraMap K L k*z)*hz
  · linear_combination (algebraMap K L w+algebraMap K L j*z+algebraMap K L k*z^2)*hz
  · linear_combination (algebraMap K L v+algebraMap K L w*z+algebraMap K L j*z^2+algebraMap K L k*z^3)*hz
include x5 hdeg in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
theorem rel_formula (u v w j k:K) :
    Algebra.norm K ((algebraMap K L u)+(algebraMap K L v)*(x:L)+(algebraMap K L w)*(x:L)^2+
      (algebraMap K L j)*(x:L)^3+(algebraMap K L k)*(x:L)^4) = poly (-((twist plus):K)) u v w j k := by
  let B := PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite K _) (twist_adjoin x x5 hdeg)
  let b : Basis (Fin 5) K L := B.basis.reindex (finCongr (B.finrank.symm.trans hdeg))
  have hb (i:Fin 5) : b i = (x:L)^i.val := by
    rw [show b=B.basis.reindex (finCongr (B.finrank.symm.trans hdeg)) from rfl,
      Basis.reindex_apply,B.basis_eq_pow]
    rfl
  have hz : (x:L)^5=algebraMap K L (twist plus:K) := by
    rw [←map_pow,x5,←IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L]
  rw [Algebra.norm_eq_matrix_det b,←rm_det]
  congr 1
  ext i l
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  exact congrFun (rm_column (x:L) (twist plus:K) hz b hb u v w j k l) i
end
end FctCube10.PCheck
end
section
-- C10PDecode
open NumberField Module FctCube10.PureCubic
open scoped nonZeroDivisors
namespace FctCube10.PCheck
noncomputable section
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
theorem sub_pair_abs (u v : ℕ) : (u-v)+(v-u) = ((u:ℤ)-v).natAbs := by omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
theorem cn_abs (a b c:ℕ) : cn a b c =
    (N ((a:ℤ)-h) ((b:ℤ)-h) ((c:ℤ)-h)).natAbs := by
  let u := a^3 + 2*b^3 + 4*c^3 +3*h^2*(a+2*b+4*c)+6*h*(a*b+b*c+c*a)+6*h^3
  let v := 3*h*(a^2+2*b^2+4*c^2)+7*h^3+6*a*b*c+6*h^2*(a+b+c)
  have he : N ((a:ℤ)-h) ((b:ℤ)-h) ((c:ℤ)-h) = (u:ℤ)-v := by
    unfold N u v
    push_cast
    ring
  rw [he]
  exact sub_pair_abs u v
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
def digit (u:ℤ) : ℕ := (u+h).toNat
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
theorem digit_int (u:ℤ) (hu:|u|≤((2^100:ℕ):ℤ)) :
    (digit u:ℤ)=u+h := by
  rw [abs_le] at hu
  unfold digit
  exact Int.toNat_of_nonneg (by unfold h;omega)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
theorem decode {m:ℕ} (hm:m<M) {u v w:ℤ}
    (hu:|u|≤((2^100:ℕ):ℤ)) (hv:|v|≤((2^100:ℕ):ℤ)) (hw:|w|≤((2^100:ℕ):ℤ))
    (he : (m:Res)-H = enc (b:Res) u v w) :
    (N u v w).natAbs = cn (m % b) (m/b % b) (m/(b*b)) := by
  let q := digit u + digit v*b +digit w*(b*b)
  have hq : (q:Res) = (m:Res) := by
    have hvH : H=h*(1+b+b*b) := by decide +kernel
    have hd (x:ℤ) (hx:|x|≤((2^100:ℕ):ℤ)) : (digit x:Res)=(x:Res)+h := by
      rw [←Int.cast_natCast,digit_int x hx,Int.cast_add,Int.cast_natCast]
    rw [sub_eq_iff_eq_add] at he
    rw [he,hvH]
    unfold q enc
    push_cast
    rw [hd u hu,hd v hv,hd w hw]
    ring
  have i1:=digit_int u hu
  have i2:=digit_int v hv
  have i3:=digit_int w hw
  rw [abs_le] at hu hv hw
  have hk : q<M := by
    unfold q
    norm_num [b,h,M] at i1 i2 i3 ⊢
    omega
  have hem : q=m := CharP.natCast_injOn_Iio Res M hk hm hq
  have h1 : m % b=digit u := by
    rw [←hem]; unfold q
    norm_num [b,h] at i1 i2 i3 ⊢
    omega
  have h2 : m/b % b=digit v := by
    rw [←hem]; unfold q
    norm_num [b,h] at i1 i2 i3 ⊢
    omega
  have h3 : m/(b*b)=digit w := by
    rw [←hem]; unfold q
    norm_num [b,h] at i1 i2 i3 ⊢
    omega
  rw [h1,h2,h3,cn_abs,i1,i2,i3,add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
theorem final_code (plus:Bool) (Y:ℕ) :
    ∃ u v w : ℤ, valPoly plus Y = enc a u v w ∧ (N u v w).natAbs = nm plus Y := by
  obtain ⟨u,v,w,hu,he,h1,h2,h3⟩ := model_code plus Y
  refine ⟨u,v,w,hu,?_⟩
  exact decode (m:=code plus Y) (ret_val _ _ _ _ _ _).2 h1 h2 h3 he
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 18000 in
theorem checked_norm {L : Type} [Field L] [NumberField L] [Algebra K L]
    (hf : finrank K L = 5) {x : 𝓞 L} {plus : Bool}
    (x5 : x^5=algebraMap (𝓞 K) (𝓞 L) (twist plus)) : IntegralNorm plus x := by
  intro Y
  obtain ⟨u,v,w,he,hn⟩ := final_code plus Y
  rw [←hn]
  apply congrArg Int.natAbs
  apply IsFractionRing.injective ℤ ℚ
  rw [← Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=L) ℤ (nonZeroDivisors ℤ),
    ←Algebra.norm_norm (S:=K)]
  let ι:=algebraMap K L
  let j:=algebraMap (𝓞 L) L
  let i:=algebraMap (𝓞 K) (𝓞 L)
  have ha : j (i A) = ι a := by
    rw [show j=algebraMap (𝓞 L) L from rfl,show i=algebraMap (𝓞 K) (𝓞 L) from rfl,
        ←IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 K) K L A];rfl
  have ht (Z:ℕ) : tri L (ι a) Z = ι (tri K a Z) := by
    simp only [tri,map_add,map_sub,map_mul,map_pow,map_natCast,map_ofNat]
  rw [elt_map,ha]
  unfold elt
  simp only [ht]
  change Algebra.norm ℚ (Algebra.norm K (algebraMap K L (tri K a Y)+
    algebraMap K L (tri K a (Y/2^30))*(x:L)+algebraMap K L (tri K a (Y/2^60))*(x:L)^2+
    algebraMap K L (tri K a (Y/2^90))*(x:L)^3+algebraMap K L (tri K a (Y/2^120))*(x:L)^4)) = _
  rw [rel_formula x x5 hf,show poly (-((twist plus):K)) (tri K a Y)
    (tri K a (Y/2^30)) (tri K a (Y/2^60)) (tri K a (Y/2^90)) (tri K a (Y/2^120))=enc a u v w from he]
  exact norm_q u v w
end
end FctCube10.PCheck
end
section
-- C10PMuThree
open NumberField Module IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.PCheck
noncomputable section
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def linCode (plus:Bool) : ℕ :=
  if plus then 715712504170194098684785819221445054031191555
  else 714321425870431533823892880115484247338779135
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def quartCode (plus:Bool) : ℕ :=
  if plus then 721298582165317215971661672069239157630177793
  else 703157426033552034161548749414329255544222203
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def oriented {R:Type} [CommRing R] (plus:Bool) (x:R) := if plus then -x else x
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
theorem norm3Code (plus:Bool) : nm plus (linCode plus)=3 ∧ nm plus (quartCode plus)=81 := by
  cases plus <;> decide +kernel
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
private theorem nmod (a b:ℕ) : Nat.mod a b = a % b := rfl
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
private theorem ndiv (a b:ℕ) : Nat.div a b = a / b := rfl
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
private theorem lin3 {R:Type} [CommRing R] (h3:(3:R)=0) (plus:Bool) (x:R)
    (h:oriented plus x=1) : elt R (-1) x (linCode plus)=0 := by
  cases plus
  · change x=1 at h
    rw [h]
    norm_num [linCode,elt,tri,nmod,ndiv]
  · change -x=1 at h
    rw [show x= -1 by linear_combination -h]
    norm_num [linCode,elt,tri,nmod,ndiv]
    linear_combination 6*h3
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
private theorem quart3 {R:Type} [CommRing R] (h3:(3:R)=0) (plus:Bool) (x:R) :
    let y:=oriented plus x
    elt R (-1) x (quartCode plus) = (if plus then 1 else -1)*(y^4+y^3+y^2+y+1) := by
  cases plus
  · norm_num [quartCode,elt,tri,nmod,ndiv,oriented]
    linear_combination (-3*x^4+3*x^3-2*x^2+2*x-1)*h3
  · norm_num [quartCode,elt,tri,nmod,ndiv,oriented]
    linear_combination (x^4+x^3-2*x^2+3*x-3)*h3
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
theorem base_three (v:HeightOneSpectrum (𝓞 K)) (h3:(3:𝓞 K)∈v.asIdeal) :
    v.asIdeal=Ideal.span {A+1} ∧ v.asIdeal.absNorm=3 := by
  have he : A+1 ∈ v.asIdeal := by
    apply v.isPrime.mem_of_pow_mem 3
    rw [show (A+1)^3=3*(A^2+A+1) by linear_combination A_relation]
    exact v.asIdeal.mul_mem_right _ h3
  have hn : Ideal.absNorm (Ideal.span {A+1})=3 := by
    have h : Algebra.norm ℤ (A+1)=3 := by simpa [N,add_comm] using norm_z 1 1 0
    rw [Ideal.absNorm_span_singleton,h];rfl
  have hp : Prime (A+1) := Ideal.prime_of_irreducible_absNorm_span (by rw [hn];exact (by decide : Nat.Prime 3))
  have hi := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hj := (hi.isMaximal (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero)).eq_of_le v.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr he)
  exact ⟨hj.symm,hj ▸ hn⟩
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {plus:Bool}
  (x:𝓞 L) (hx:x^5=algebraMap (𝓞 K) (𝓞 L) (twist plus)) (hd:finrank K L=5)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def linIdeal (plus:Bool) (x:𝓞 L) := Ideal.span {elt (𝓞 L) (algebraMap (𝓞 K) (𝓞 L) A) x (linCode plus)}
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
def quartIdeal (plus:Bool) (x:𝓞 L) := Ideal.span {elt (𝓞 L) (algebraMap (𝓞 K) (𝓞 L) A) x (quartCode plus)}
include hx hd in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
theorem norms_three : (linIdeal plus x).absNorm=3 ∧ (quartIdeal plus x).absNorm=81 := by
  have hh:=checked_norm hd hx
  rw [linIdeal,quartIdeal,Ideal.absNorm_span_singleton,Ideal.absNorm_span_singleton,hh,hh]
  exact norm3Code plus
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
private theorem relNormThree (w:HeightOneSpectrum (𝓞 L)) (h3:(3:𝓞 K)∈(w.under (𝓞 K)).asIdeal) :
    w.asIdeal.absNorm=3^w.asIdeal.inertiaDeg (𝓞 K) := by
  rw [←Ideal.absNorm_pow_inertiaDeg (w.under (𝓞 K)).asIdeal w.asIdeal,
    (base_three _ h3).2]
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
private theorem ideal_eq {I J:Ideal (𝓞 L)} (h:I ≤ J)
    (h0: J.absNorm ≠ 0) (he:I.absNorm=J.absNorm) : I=J := by
  obtain ⟨P,hP⟩:=Ideal.dvd_iff_le.mpr h
  rw [hP,map_mul] at he
  have hu:=mul_left_cancel₀ h0 (he.trans (mul_one _).symm)
  rw [hP,Ideal.absNorm_eq_one_iff.mp hu,Ideal.mul_top]
include hx hd in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
theorem place_three (w:HeightOneSpectrum (𝓞 L)) (h3:(3:𝓞 K)∈(w.under (𝓞 K)).asIdeal) :
    (w.asIdeal = linIdeal plus x ∧ w.asIdeal.inertiaDeg (𝓞 K)=1) ∨
    (w.asIdeal = quartIdeal plus x ∧ w.asIdeal.inertiaDeg (𝓞 K)=4) := by
  let I:=w.asIdeal
  let φ:=Ideal.Quotient.mk I
  let i:=algebraMap (𝓞 K) (𝓞 L)
  have h3' : (3:𝓞 L) ∈ I := by change i 3∈I at h3;simpa only [map_ofNat] using h3
  have h0 : φ 3=0 := Ideal.Quotient.eq_zero_iff_mem.mpr h3'
  rw [map_ofNat] at h0
  have ha : φ (i A)= -1 := by
    have hh : i (A+1)∈I := by
      change (A+1)∈(w.under (𝓞 K)).asIdeal
      rw [(base_three _ h3).1]
      exact Ideal.mem_span_singleton_self _
    have hj : φ (i (A+1))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hh
    rw [map_add,map_add,map_one,map_one] at hj
    exact eq_neg_of_add_eq_zero_left hj
  let n:=w.asIdeal.inertiaDeg (𝓞 K)
  have hN : I.absNorm=3^n := relNormThree w h3
  have hn : 0<n:=w.asIdeal.inertiaDeg_pos (𝓞 K)
  have hI : I.absNorm≠0 := by rw [hN];positivity
  obtain ⟨h1,h4⟩:=norms_three x hx hd
  let y:=oriented plus (φ x)
  by_cases h:y=1
  · left
    have hle : linIdeal plus x ≤ I := by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change φ (elt _ (i A) x (linCode plus))=0
      rw [elt_map,ha];exact lin3 h0 plus _ h
    have hle' := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [hN,h1] at hle'
    have hn' : n≤1 := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
      (show 3^n≤3^1 from Nat.le_of_dvd (by decide : 0<3) hle')
    have he : n=1 := by omega
    exact ⟨(ideal_eq hle hI (by rw [h1,hN,he,pow_one])).symm,he⟩
  · right
    have hy5 : y^5=1 := by
      unfold y oriented
      cases plus
      · simp only [Bool.false_eq_true,if_false,←map_pow φ,hx,twist]
        change φ (i (A-A^2))=1
        rw [map_sub,map_sub,map_pow,map_pow,ha]
        linear_combination -h0
      · change (-φ x)^5=1
        rw [show (-φ x)^5= -(φ x)^5 by ring,←map_pow φ,hx]
        change -φ (i (2+A-2*A^2))=1
        rw [map_sub,map_sub,map_add,map_add,map_mul,map_mul,map_pow i,map_pow φ,ha,map_ofNat,map_ofNat]
        ring
    have hq : y^4+y^3+y^2+y+1=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr h : y-1≠0)
      linear_combination hy5
    have hle : quartIdeal plus x ≤ I := by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change φ (elt _ (i A) x (quartCode plus))=0
      rw [elt_map,ha,quart3 h0]
      change _*(y^4+y^3+y^2+y+1)=0
      rw [hq,mul_zero]
    have hle' := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [hN,h4] at hle'
    have hu : n≤4 := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
      (show 3^n≤3^4 from Nat.le_of_dvd (by decide : 0<81) hle')
    letI : I.IsMaximal:=w.isPrime.isMaximal w.ne_bot
    letI := Ideal.Quotient.field I
    have hcard : Nat.card ((𝓞 L) ⧸ I) = 3^n := by rw [← Ideal.absNorm_eq_natCard];exact hN
    letI : Finite ((𝓞 L) ⧸ I) := Nat.finite_of_card_ne_zero (hcard.trans_ne (by positivity))
    letI := Fintype.ofFinite ((𝓞 L) ⧸ I)
    have hy0 : y≠0 := by intro h';rw [h'] at hy5;simp at hy5
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have horder := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one y hy0)
    rw [orderOf_eq_prime hy5 h,←Nat.card_eq_fintype_card,hcard] at horder
    have he : n=4 := by interval_cases n <;> first | rfl | exact absurd horder (by decide)
    exact ⟨(ideal_eq hle hI (by rw [h4,hN,he];rfl)).symm,he⟩
include hx hd in
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
theorem quart_place : ∃ q:HeightOneSpectrum (𝓞 L),
    q.asIdeal=quartIdeal plus x ∧ (3:𝓞 K)∈(q.under (𝓞 K)).asIdeal ∧
    q.asIdeal.inertiaDeg (𝓞 K)=4 := by
  obtain ⟨h1,h4⟩:=norms_three x hx hd
  have hn : quartIdeal plus x ≠ ⊤ := fun h =>
    absurd (Ideal.absNorm_eq_one_iff.mpr h) (by rw [h4];decide)
  obtain ⟨I,hm,hle⟩:=Ideal.exists_le_maximal _ hn
  have h3 : (3:𝓞 L)∈I := by
    have hq:=hle (Ideal.absNorm_mem (quartIdeal plus x))
    rw [h4,Nat.cast_ofNat,show (81:𝓞 L)=3^4 by norm_num] at hq
    exact hm.isPrime.mem_of_pow_mem 4 hq
  have hi : I≠⊥ := by intro h;rw [h,Ideal.mem_bot] at h3;norm_num at h3
  let q:HeightOneSpectrum (𝓞 L) := ⟨I,hm.isPrime,hi⟩
  have h3' : (3:𝓞 K)∈(q.under (𝓞 K)).asIdeal := by
    change algebraMap (𝓞 K) (𝓞 L) (3:𝓞 K)∈I
    rwa [map_ofNat]
  rcases place_three x hx hd q h3' with h|h
  · let φ := Ideal.Quotient.mk I
    let i:=algebraMap (𝓞 K) (𝓞 L)
    have h0 : φ 3=0 := Ideal.Quotient.eq_zero_iff_mem.mpr h3
    rw [map_ofNat] at h0
    have ha : φ (i A)= -1 := by
      have hh : i (A+1)∈I := by
        change (A+1)∈(q.under (𝓞 K)).asIdeal
        rw [(base_three _ h3').1]
        exact Ideal.mem_span_singleton_self _
      have hj : φ (i (A+1))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hh
      rw [map_add,map_add,map_one,map_one] at hj
      exact eq_neg_of_add_eq_zero_left hj
    have hy : oriented plus (φ x)=1 := by
      let y:=oriented plus (φ x)
      letI := Ideal.Quotient.field I
      have hc : Nat.card ((𝓞 L) ⧸ I)=3 := by
        rw [←Ideal.absNorm_eq_natCard]
        change q.asIdeal.absNorm=3
        rw [h.1,h1]
      letI : Finite ((𝓞 L) ⧸ I) := Nat.finite_of_card_ne_zero (hc.trans_ne (by decide))
      letI := Fintype.ofFinite ((𝓞 L) ⧸ I)
      have hy5 : y^5=1 := by
        unfold y oriented
        cases plus
        · change (φ x)^5=1
          rw [←map_pow φ,hx]
          change φ (i (A-A^2))=1
          rw [map_sub,map_sub,map_pow,map_pow,ha]
          linear_combination -h0
        · change (-φ x)^5=1
          rw [show (-φ x)^5= -(φ x)^5 by ring,←map_pow φ,hx]
          change -φ (i (2+A-2*A^2))=1
          rw [map_sub,map_sub,map_add,map_add,map_mul,map_mul,map_pow i,map_pow φ,ha,map_ofNat,map_ofNat]
          ring
      have hy3:=FiniteField.pow_card y
      rw [←Nat.card_eq_fintype_card,hc] at hy3
      change y=1
      rw [show y=y^5 by linear_combination -(1+y^2)*hy3,hy5]
    have hq : φ (elt _ (i A) x (quartCode plus))=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_span_singleton_self _))
    rw [elt_map,ha,quart3 h0,hy] at hq
    exfalso
    cases plus <;> simp only [Bool.false_eq_true,if_false,if_true] at hq
    · exact one_ne_zero (by linear_combination hq+2*h0 : (1:(𝓞 L) ⧸ I)=0)
    · exact one_ne_zero (by linear_combination -hq+2*h0 : (1:(𝓞 L) ⧸ I)=0)
  · exact ⟨q,h.1,h3',h.2⟩
end
end FctCube10.PCheck
end
section
-- C10PMuBound
open NumberField Module IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
open FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.PCheck
noncomputable section
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {s:ℤ} {plus:Bool}
 (e:AdjoinRoot (f s) ≃ₐ[K] L) (hs:s=if plus then 1 else -2)
 (x : 𝓞 L) (hx:x^5=algebraMap (𝓞 K) (𝓞 L) (twist plus)) (hd:finrank K L=5)
 (q :HeightOneSpectrum (𝓞 L)) (hq:q.asIdeal=quartIdeal plus x)
 (h3q:(3:𝓞 K)∈(q.under (𝓞 K)).asIdeal) (h4:q.asIdeal.inertiaDeg (𝓞 K)=4)
include hx hd hq h3q h4 in
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem three_fibre (w:HeightOneSpectrum (𝓞 L)) (h3:(3:𝓞 K)∈(w.under (𝓞 K)).asIdeal)
    (hne:w≠q) : primesAbove (𝓞 K) (𝓞 L) {w.under (𝓞 K)}={w,q} ∧ w.asIdeal.inertiaDeg (𝓞 K)=1 := by
  have he:= (place_three x hx hd w h3).resolve_right
    (fun h => hne (HeightOneSpectrum.ext (h.1.trans hq.symm)))
  refine ⟨?_,he.2⟩
  ext z
  rw [mem_primesAbove_singleton_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro hz
    rcases place_three x hx hd z (by rw [hz];exact h3) with h|h
    · exact .inl (HeightOneSpectrum.ext (h.1.trans he.1.symm))
    · exact .inr (HeightOneSpectrum.ext (h.1.trans hq.symm))
  · rintro (rfl|rfl)
    · rfl
    · exact HeightOneSpectrum.ext ((base_three _ h3q).1.trans (base_three _ h3).1.symm)
include e hs hx hd hq h3q h4 in
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem only_quartic : (μ e).range ≤ selmerGroup (R:=𝓞 L) (K:=L) (S:={q}) (n:=2) := by
  intro z hz w hw
  by_cases hbad:w.under (𝓞 K)∈S235
  · have hn:=norm_μ e hz
    clear hz
    induction z using QuotientGroup.induction_on with
    | H u =>
      have h : (w.under (𝓞 K)).valuationOfNeZeroMod 2
          (Units.ModPow.map (Algebra.norm K : L →* K) 2 (u:Units.ModPow L 2))=1 := by
        rw [show Units.ModPow.map (Algebra.norm K : L →* K) 2 (u:Units.ModPow L 2)=1 from hn,map_one]
      rw [Units.ModPow.map_mk,valuationOfNeZeroMod_mk_eq_one_iff,
        toAdd_valuationOfNeZero_norm (𝓞 L)] at h
      apply (valuationOfNeZeroMod_mk_eq_one_iff w 2 u).mpr
      by_cases h3 : (3:𝓞 K)∈(w.under (𝓞 K)).asIdeal
      · obtain ⟨he,hi⟩:=three_fibre x hx hd q hq h3q h4 w h3 (by simpa using hw)
        rw [he,finsum_mem_insert _ hw (Set.finite_singleton q),finsum_mem_singleton,hi,h4,
          Nat.cast_one,one_mul,Nat.cast_ofNat,Nat.cast_ofNat] at h
        exact (dvd_add_left (dvd_mul_of_dvd_left (by decide : (2:ℤ)∣4) _)).mp h
      · have hf : primesAbove (𝓞 K) (𝓞 L) {w.under (𝓞 K)}={w} ∧ w.asIdeal.inertiaDeg (𝓞 K)=1 := by
          rcases hbad with h2|h3'|h5
          · apply Ramification.two_uniform e w
            change algebraMap (𝓞 K) (𝓞 L) (2:𝓞 K) ∈ w.asIdeal at h2
            rwa [map_ofNat] at h2
          · exact (h3 h3').elim
          · apply Ramification.five_uniform e (by rw [hs];cases plus <;> decide) w
            change algebraMap (𝓞 K) (𝓞 L) (5:𝓞 K) ∈ w.asIdeal at h5
            rwa [map_ofNat] at h5
        rw [hf.1,finsum_mem_singleton,hf.2,Nat.cast_one,one_mul] at h
        exact h
  · exact even_outside e hz w ((mem_primesAbove_iff ..).not.mpr hbad)
include e hs in
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem bound (h : ∀ z:Units.ModPow L 2, z∈(μ e).range →
    z∈selmerGroup (R:=𝓞 L) (K:=L) (S:=∅) (n:=2) → z=1) : Nat.card (μ e).range ≤ 2 := by
  obtain ⟨x,hx,_,hd⟩:=twist_exists (plus:=plus) e hs
  obtain ⟨q,hq,h3q,h4⟩:=quart_place x hx hd
  let f : (μ e).range → Multiplicative (ZMod 2) := fun z => q.valuationOfNeZeroMod 2 z.val
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply div_eq_one.mp
    have hm : a.val/b.val ∈ (μ e).range := (μ e).range.div_mem a.property b.property
    apply h _ hm
    intro w _
    by_cases he : w=q
    · subst w
      rw [map_div]
      exact div_eq_one.mpr hab
    · exact only_quartic e hs x hx hd q hq h3q h4 hm w (by simpa using he)
  refine (Nat.card_le_card_of_injective f hi).trans_eq ?_
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 2) ≃ ZMod 2),
      Nat.card_eq_fintype_card,ZMod.card]
end
end FctCube10.PCheck
end
section
-- C10PDiscriminant
open NumberField Module Polynomial Algebra FctCube10.PureCubic
open scoped nonZeroDivisors
namespace FctCube10.PCheck
noncomputable section
variable {L : Type} [Field L] [NumberField L] [Algebra K L] {plus:Bool}
  (x : 𝓞 L) (x5 : x^5=algebraMap (𝓞 K) (𝓞 L) (twist plus)) (hdeg:Module.finrank K L=5)
include x5 hdeg in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem twist_root_norm : (Algebra.norm ℤ x).natAbs = 2 := by
  have hT : Algebra.norm ℤ (algebraMap (𝓞 K) (𝓞 L) (twist plus))=(Algebra.norm ℤ (twist plus))^5 := by
    apply IsFractionRing.injective ℤ ℚ
    rw [←Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=L) ℤ (nonZeroDivisors ℤ),map_pow,
        ←Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ (nonZeroDivisors ℤ)]
    rw [←IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,IsScalarTower.algebraMap_apply (𝓞 K) K L,
        ←Algebra.norm_norm (S:=K),Algebra.norm_algebraMap,hdeg,map_pow]
  have hh:=congrArg (Algebra.norm ℤ) x5
  rw [map_pow,hT] at hh
  rw [(show Odd (5:ℕ) by decide).pow_injective hh,twist_norm]
include x5 hdeg in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1600000 in
theorem twist_discr : (NumberField.discr L).natAbs ≤ 7174453500000000000000 := by
  have hd15 : Module.finrank ℚ L=15 := by
    rw [←Module.finrank_mul_finrank ℚ K L,FctCube10.PureCubic.degree,hdeg]
  have hN : Algebra.norm ℤ (5:𝓞 L) = 5^15 := by
    simpa only [Nat.cast_ofNat, RingOfIntegers.rank,hd15] using Algebra.norm_natCast (R:=ℤ) (S:=𝓞 L) 5
  have h:= aeval_derivative_mem_differentIdeal (𝓞 K) K L x (twist_adjoin x x5 hdeg)
  rw [twist_minpoly x x5, derivative_sub,derivative_X_pow,derivative_C] at h
  simp only [map_sub,map_pow,map_mul,aeval_C,aeval_X,map_ofNat,sub_zero,map_zero,Nat.cast_ofNat] at h
  have hd : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ∣ Ideal.absNorm (Ideal.span {(5:𝓞 L)*x^4}) :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h)
  rw [Ideal.absNorm_span_singleton,map_mul,map_pow,Int.natAbs_mul,Int.natAbs_pow,twist_root_norm x x5 hdeg,hN] at hd
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L), discr_K, hdeg]
  exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) hd)).trans (by decide)
end
end FctCube10.PCheck
end
section
-- C10PPID
open NumberField Module FctCube10.PureCubic FctCube10.PureCubic.Five
namespace FctCube10.PCheck
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem pid_of_tables {L : Type} [Field L] [NumberField L] [Algebra K L]
    {plus : Bool} {s:ℤ} (e : AdjoinRoot (f s) ≃ₐ[K] L) (hs : s=if plus then 1 else -2)
    (h₁:Span plus 1 365902) (h₂:Small.Subset plus 2 1172) :
    IsPrincipalIdealRing (𝓞 L) := by
  obtain ⟨x,hx,_,hd⟩ := twist_exists (plus:=plus) e hs
  exact Small.pid_of_checked hd (twist_discr x hx hd) hx (checked_norm hd hx) h₁ h₂
end FctCube10.PCheck
end
