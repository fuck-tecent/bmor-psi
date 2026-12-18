import Conjectures.BenGreen.OrchardDensity.Proof01B

noncomputable section
section
noncomputable section
namespace Erdos101FourPencils
open IntermediateField
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem normalized_four_pencils [CharZero K] (Dx Dy : Derivation k K K) (x y u v : K)
    (hx : Dx x=1) (hy : Dy y=1) (hxy : Dx y=0) (hyx : Dy x=0)
    (hu : IsAlgebraic k⟮x⟯ u) (hxu : IsAlgebraic k⟮u⟯ x)
    (hv : IsAlgebraic k⟮y⟯ v) (hyv : IsAlgebraic k⟮v⟯ y)
    (h₀ : IsAlgebraic k⟮y/x⟯ (v/u))
    (h₁ : IsAlgebraic k⟮(y-1)/(x-1)⟯ ((v-1)/(u-1))) : u=x ∧ v=y := by
  have huY := algebraic_constant Dy hyx hu
  have hvX := algebraic_constant Dx hxy hv
  have hdu : Dx u ≠ 0 := fun h => one_ne_zero (hx.symm.trans (algebraic_constant Dx h hxu))
  have hdv : Dy v ≠ 0 := fun h => one_ne_zero (hy.symm.trans (algebraic_constant Dy h hyv))
  have x0 : x ≠ 0 := fun h => one_ne_zero (hx.symm.trans (h ▸ Dx.map_zero))
  have y0 : y ≠ 0 := fun h => one_ne_zero (hy.symm.trans (h ▸ Dy.map_zero))
  have x1 : x-1 ≠ 0 := fun h => one_ne_zero (hx.symm.trans ((sub_eq_zero.mp h) ▸ Dx.map_one_eq_zero))
  have y1 : y-1 ≠ 0 := fun h => one_ne_zero (hy.symm.trans ((sub_eq_zero.mp h) ▸ Dy.map_one_eq_zero))
  have u0 : u ≠ 0 := fun h => hdu (h ▸ Dx.map_zero)
  have v0 : v ≠ 0 := fun h => hdv (h ▸ Dy.map_zero)
  have u1 : u-1 ≠ 0 := fun h => hdu ((sub_eq_zero.mp h) ▸ Dx.map_one_eq_zero)
  have xy : x-y ≠ 0 := fun h => one_ne_zero (hx.symm.trans ((sub_eq_zero.mp h) ▸ hxy))
  have hA := radial_identity Dx Dy hx hy hxy hyx huY hvX u0 h₀
  have hB : (x-1)*Dx u*(v-1)=(y-1)*Dy v*(u-1) := by
    simpa using radial_identity Dx Dy (x := x-1) (y := y-1) (u := u-1) (v := v-1)
      (by simp [hx]) (by simp [hy]) (by simp [hxy]) (by simp [hyx])
      (by simp [huY]) (by simp [hvX]) u1 h₁
  let c := ratio x u
  have hc : c=ratio y v := by
    apply (div_eq_div_iff (mul_ne_zero u0 x1) (mul_ne_zero v0 y1)).mpr
    apply mul_left_cancel₀ hdu
    linear_combination (y-1)*(u-1)*hA - (y*u)*hB
  have cx : c*(u*(x-1))=(u-1)*x := div_mul_cancel₀ _ (mul_ne_zero u0 x1)
  have cy : c*(v*(y-1))=(v-1)*y := by rw [hc]; exact div_mul_cancel₀ _ (mul_ne_zero v0 y1)
  have cn : c ≠ 0 := div_ne_zero (mul_ne_zero u1 x0) (mul_ne_zero u0 x1)
  have dcx : Dx c=0 := by rw [hc]; simp [ratio,Derivation.leibniz_div,hxy,hvX]
  have dcy : Dy c=0 := by simp [c,ratio,Derivation.leibniz_div,hyx,huY]
  have ux := derivative_of_ratio Dx x u c hx dcx cx
  have vy := derivative_of_ratio Dy y v c hy dcy cy
  have huv : u*y=v*x := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero cn u0) v0)
    linear_combination x*y*hA - y*v*ux + x*u*vy
  let r := u/x
  have rx : r*x=u := div_mul_cancel₀ _ x0
  have ry : r*y=v := by dsimp [r]; field_simp; linear_combination huv
  rw [← rx] at cx
  rw [← ry] at cy
  have cxx : c*r*(x-1)=r*x-1 := by
    apply mul_right_cancel₀ x0
    linear_combination cx
  have cyy : c*r*(y-1)=r*y-1 := by
    apply mul_right_cancel₀ y0
    linear_combination cy
  have rr : (r-1)*(x-y) = 0 := by linear_combination (y-1)*cxx-(x-1)*cyy
  have r1 := sub_eq_zero.mp ((mul_eq_zero.mp rr).resolve_right xy)
  exact ⟨by simpa [r1] using rx.symm,by simpa [r1] using ry.symm⟩
lemma curve_rank_le_one (F : MvPolynomial (Fin 2) k) (hF : F ≠ 0) (w : Fin 2 → K)
    (hw : MvPolynomial.aeval w F=0) : (AlgebraicIndependent.matroid k K).eRk (Set.range w) ≤ 1 := by
  classical
  have hpair : Set.range w = ({w 0,w 1} : Set K) := by
    ext a
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | ha)
      · exact Set.mem_range_self 0
      · rw [Set.mem_singleton_iff.mp ha]
        exact Set.mem_range_self 1
  by_cases he : w 0 = w 1
  · simp [hpair,he]
  have inj : Function.Injective w := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hdep : (AlgebraicIndependent.matroid k K).Dep (Set.range w) := by
    apply (Matroid.not_indep_iff (by simp)).mp
    intro hind
    have hr : AlgebraicIndependent k ((↑) : Set.range w → K) := AlgebraicIndependent.matroid_indep_iff.mp hind
    exact hF (((algebraicIndependent_subtype_range inj).mp hr).eq_zero_of_aeval_eq_zero F hw)
  have ht := Matroid.eRk_lt_encard_of_dep_of_finite (Set.finite_range w) hdep
  rw [hpair,Set.encard_pair he] at ht
  exact ENat.lt_two_iff.mp (by simpa only [hpair] using ht)
lemma mem_matroid_closure {U : Set K} {a : K} :
    a ∈ (AlgebraicIndependent.matroid k K).closure U ↔ IsAlgebraic (adjoin k U) a := by
  rw [AlgebraicIndependent.matroid_closure_eq,IntermediateField.isAlgebraic_adjoin_iff]
  rfl
theorem curve_parameter (F : MvPolynomial (Fin 2) k) (hF : F ≠ 0) (w : Fin 2 → K)
    (hw : MvPolynomial.aeval w F=0) (s t : K) (hs : s ∈ adjoin k (Set.range w))
    (ht : t ∈ adjoin k (Set.range w)) (htr : Transcendental k s) : IsAlgebraic k⟮s⟯ t := by
  let M := AlgebraicIndependent.matroid k K
  let C := M.closure (Set.range w)
  have incl (a : K) (ha : a ∈ adjoin k (Set.range w)) : a ∈ C := by
    exact mem_matroid_closure.mpr (isAlgebraic_algebraMap (⟨a,ha⟩ : adjoin k (Set.range w)))
  have hi : M.Indep {s} := by
    apply AlgebraicIndependent.matroid_indep_iff.mpr
    exact (algebraicIndependent_singleton_iff (⟨s,Set.mem_singleton s⟩ : ({s} : Set K))).mpr htr
  have hR : M.eRk C ≤ M.eRk {s} := by
    rw [hi.eRk_eq_encard,Set.encard_singleton,M.eRk_closure_eq]
    exact curve_rank_le_one F hF w hw
  have hb := hi.isBasis_of_eRk_ge (Set.finite_singleton s) (Set.singleton_subset_iff.mpr (incl s hs)) hR
    (by simp [M])
  exact mem_matroid_closure.mp (hb.subset_closure (incl t ht))
def pencilParameters (a b : K) : Fin 4 → K := ![a,b,b/a,(b-1)/(a-1)]
theorem four_curve_pencils [CharZero K] (Dx Dy : Derivation k K K) (x y u v : K)
    (hx : Dx x=1) (hy : Dy y=1) (hxy : Dx y=0) (hyx : Dy x=0)
    (F : MvPolynomial (Fin 2) k) (hF : F ≠ 0) (w : Fin 4 → Fin 2 → K)
    (hw : ∀ i, MvPolynomial.aeval (w i) F=0)
    (hmem : ∀ i, pencilParameters x y i ∈ adjoin k (Set.range (w i)) ∧
      pencilParameters u v i ∈ adjoin k (Set.range (w i)))
    (hs : ∀ i, Transcendental k (pencilParameters x y i))
    (hu : Transcendental k u) (hv : Transcendental k v) : u=x ∧ v=y := by
  have forward (i : Fin 4) := curve_parameter F hF (w i) (hw i) _ _ (hmem i).1 (hmem i).2 (hs i)
  apply normalized_four_pencils Dx Dy x y u v hx hy hxy hyx (forward 0) ?_ (forward 1) ?_ (forward 2) (forward 3)
  · exact curve_parameter F hF (w 0) (hw 0) u x (hmem 0).2 (hmem 0).1 hu
  · exact curve_parameter F hF (w 1) (hw 1) v y (hmem 1).2 (hmem 1).1 hv
end Erdos101FourPencils
end
noncomputable section
namespace Erdos101GenericPencils
open KaehlerDifferential MvPolynomial
open scoped Classical TensorProduct IntermediateField.algebraAdjoinAdjoin
theorem extend_etale (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    (d : Derivation R S S) : ∃ E : Derivation R T T, ∀ s : S, E (algebraMap S T s)=algebraMap S T (d s) := by
  let f := (Algebra.linearMap S T).comp d.liftKaehlerDifferential
  let e := tensorKaehlerEquivOfFormallyEtale R S T
  let g := (f.liftBaseChange T).comp e.symm.toLinearMap
  refine ⟨g.compDer (D R T),?_⟩
  intro s
  change f.liftBaseChange T (e.symm (D R T (algebraMap S T s)))=_
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,one_smul]
  exact congrArg (algebraMap S T) (d.liftKaehlerDifferential_comp_D s)
def transport {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    (e : A ≃ₐ[R] S) (d : Derivation R A A) : Derivation R S S where
  toLinearMap := e.toLinearMap.comp (d.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [d.leibniz,smul_eq_mul]
theorem basis_derivation {k K ι : Type*} [Field k] [Field K] [Algebra k K] [CharZero K] {v : ι → K}
    (basis : IsTranscendenceBasis k v) (increments : ι → k) :
    ∃ d : Derivation k K K, ∀ i, d (v i)=algebraMap k K (increments i) := by
  let S := Algebra.adjoin k (Set.range v)
  let L := IntermediateField.adjoin k (Set.range v)
  have : Algebra.IsAlgebraic L K := basis.isAlgebraic_field
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  have : Algebra.FormallyEtale S L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  have : IsScalarTower S L K := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have : Algebra.FormallyEtale S K := Algebra.FormallyEtale.comp S L K
  let e := basis.1.aevalEquiv
  let δ := MvPolynomial.mkDerivation k (fun i => (C (increments i) : MvPolynomial ι k))
  obtain ⟨d,h⟩ := extend_etale k S K (transport e δ)
  refine ⟨d,?_⟩
  intro i
  have coordinate : algebraMap S K (e (X i))=v i := by
    rw [basis.1.algebraMap_aevalEquiv,aeval_X]
  rw [← coordinate,h]
  change algebraMap S K (e (δ (e.symm (e (X i)))))=_
  rw [e.symm_apply_apply,MvPolynomial.mkDerivation_X,basis.1.algebraMap_aevalEquiv,aeval_C]
theorem coordinate_partials {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero K]
    (x : Fin 2 → K) (independent : AlgebraicIndependent k x) :
    ∃ dx dy : Derivation k K K, dx (x 0)=1 ∧ dy (x 1)=1 ∧ dx (x 1)=0 ∧ dy (x 0)=0 := by
  classical
  obtain ⟨b,extend,basis⟩ := exists_isTranscendenceBasis_superset independent.to_subtype_range
  let p (i : Fin 2) : b := ⟨x i,extend (Set.mem_range_self _)⟩
  have diff : x 0 ≠ x 1 := independent.injective.ne (by decide)
  obtain ⟨dx,hx⟩ := basis_derivation basis (fun a => if a.1=x 0 then 1 else 0)
  obtain ⟨dy,hy⟩ := basis_derivation basis (fun a => if a.1=x 1 then 1 else 0)
  exact ⟨dx,dy,by simpa [p] using hx (p 0),by simpa [p] using hy (p 1),
    by simpa [p,diff.symm] using hx (p 1),by simpa [p,diff] using hy (p 0)⟩
end Erdos101GenericPencils
end
noncomputable section
namespace Erdos101ProjectiveChart
open IntermediateField Matrix MvPolynomial
open scoped Classical Matrix
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
abbrev Vec (k : Type*) := Fin 3 → k
abbrev Mat (k : Type*) := Matrix (Fin 3) (Fin 3) k
def lift (x : Fin 2 → K) : Vec K := ![x 0,x 1,1]
def normalize (v : Vec K) : Fin 2 → K := ![v 0/v 2,v 1/v 2]
def image (M : Mat k) (v : Vec K) : Vec K := (M.map (algebraMap k K)) *ᵥ v
lemma lift_normalize {v : Vec K} (nonzero : v 2 ≠ 0) : lift (normalize v)=(v 2)⁻¹ • v := by
  funext i; fin_cases i <;> simp [lift,normalize,div_eq_inv_mul,nonzero]
omit [Field K] in
lemma range_two (x : Fin 2 → K) : Set.range x={x 0,x 1} := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  · rintro (rfl|h)
    · exact Set.mem_range_self _
    · exact (Set.mem_singleton_iff.mp h) ▸ Set.mem_range_self 1
theorem independent_of_generates {x y : Fin 2 → K} (hx : AlgebraicIndependent k x)
    (contains : ∀ i, x i ∈ adjoin k (Set.range y)) : AlgebraicIndependent k y := by
  let M := AlgebraicIndependent.matroid k K
  have subset : Set.range x ⊆ M.closure (Set.range y) := by
    rintro _ ⟨i,rfl⟩
    have equiv : x i ∈ M.closure (Set.range y) ↔ IsAlgebraic (adjoin k (Set.range y)) (x i) := by
      rw [AlgebraicIndependent.matroid_closure_eq,IntermediateField.isAlgebraic_adjoin_iff]
      rfl
    exact equiv.mpr (isAlgebraic_algebraMap (⟨x i,contains i⟩ : adjoin k (Set.range y)))
  have xi : M.Indep (Set.range x) := AlgebraicIndependent.matroid_indep_iff.mpr hx.to_subtype_range
  have xne : x 0 ≠ x 1 := hx.injective.ne (by decide)
  have lower : 2 ≤ M.eRk (Set.range y) := by
    have b := M.eRk_mono subset
    rwa [xi.eRk_eq_encard,range_two x,Set.encard_pair xne,M.eRk_closure_eq] at b
  have yne : y 0 ≠ y 1 := by
    intro eq
    have small := M.eRk_le_encard (Set.range y)
    rw [range_two y,eq,Set.pair_eq_singleton,Set.encard_singleton] at small
    rw [range_two y,eq,Set.pair_eq_singleton] at lower
    exact (by decide : ¬(2:ℕ∞) ≤ 1) (lower.trans small)
  have yi : Function.Injective y := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have indep : M.Indep (Set.range y) := (M.indep_iff_eRk_eq_encard_of_finite (Set.finite_range y)).mpr
    (le_antisymm (M.eRk_le_encard _) (by simpa only [range_two y,Set.encard_pair yne] using lower))
  exact (algebraicIndependent_subtype_range yi).mp (AlgebraicIndependent.matroid_indep_iff.mp indep)
def form (c : Vec k) : MvPolynomial (Fin 2) k := C (c 0)*X 0+C (c 1)*X 1+C (c 2)
lemma form_ne {c : Vec k} (nz : c ≠ 0) : form c ≠ 0 := by
  intro zero; apply nz
  have h0 := congrArg (eval (![0,0] : Fin 2 → k)) zero
  have h1 := congrArg (eval (![1,0] : Fin 2 → k)) zero
  have h2 := congrArg (eval (![0,1] : Fin 2 → k)) zero
  simp [form] at h0 h1 h2
  funext i; fin_cases i
  · change c 0=0; simpa [h0] using h1
  · change c 1=0; simpa [h0] using h2
  · exact h0
lemma nonzero_row {x : Fin 2 → K} (hx : AlgebraicIndependent k x) {M : Mat k} {i : Fin 3}
    (row : M i ≠ 0) : image M (lift x) i ≠ 0 := by
  refine fun h => form_ne row (hx.eq_zero_of_aeval_eq_zero _ ?_)
  simpa [form,image,Matrix.mulVec,dotProduct,Fin.sum_univ_three,lift] using h
lemma apply_inverse (M N : Mat k) (inverse : N*M=1) (v : Vec K) : image N (image M v)=v := by
  dsimp [image]
  rw [Matrix.mulVec_mulVec,← Matrix.map_mul, inverse,Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]
lemma ratio_mem (M : Mat k) (y : Fin 2 → K) (i : Fin 3) :
    image M (lift y) i ∈ adjoin k (Set.range y) := by
  let L := adjoin k (Set.range y)
  have c (j : Fin 3) : algebraMap k K (M i j) ∈ L := L.algebraMap_mem _
  have b (j : Fin 2) : y j ∈ L := subset_adjoin _ _ (Set.mem_range_self _)
  simpa [image,Matrix.mulVec,dotProduct,Fin.sum_univ_three,lift] using
    L.add_mem (L.add_mem (L.mul_mem (c 0) (b 0)) (L.mul_mem (c 1) (b 1))) (c 2)
theorem independent_chart (M N : Mat k) (inverse : N*M=1) {x : Fin 2 → K} (hx : AlgebraicIndependent k x)
    (den : image M (lift x) 2 ≠ 0) : AlgebraicIndependent k (normalize (image M (lift x))) := by
  let w := image M (lift x)
  let y := normalize w
  let L := adjoin k (Set.range y)
  have back : image N (lift y) = (w 2)⁻¹ • lift x := by
    rw [show lift y=(w 2)⁻¹ • w from lift_normalize den]
    change (N.map (algebraMap k K)) *ᵥ ((w 2)⁻¹ • w)=_
    rw [Matrix.mulVec_smul]
    exact congrArg (fun z => (w 2)⁻¹ • z) (apply_inverse M N inverse _)
  apply independent_of_generates hx
  have m (i : Fin 3) : (w 2)⁻¹ * lift x i ∈ L := by
    have v := ratio_mem N y i
    rw [back] at v; exact v
  have scale : (w 2)⁻¹ ∈ L := by simpa [lift] using m 2
  have coord (i : Fin 3) : lift x i ∈ L := by
    have cancel : (w 2)⁻¹ * lift x i / (w 2)⁻¹=lift x i := by field_simp [show w 2 ≠ 0 from den]
    exact cancel ▸ L.div_mem (m i) scale
  intro i; fin_cases i
  · exact coord 0
  · exact coord 1
end Erdos101ProjectiveChart
end
noncomputable section
namespace Erdos101AlgebraicLine
open MvPolynomial
open scoped Classical Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
lemma evaluate_param (F : MvPolynomial (Fin 2) k) (g : Fin 2 → k[X]) (s : K) :
    Polynomial.aeval s (eval₂Hom Polynomial.C g F)=aeval (fun i => Polynomial.aeval s (g i)) F := by
  let A := (Polynomial.aeval (R := k) s).toRingHom.comp (eval₂Hom Polynomial.C g)
  let B := (aeval (fun i => Polynomial.aeval s (g i)) : MvPolynomial (Fin 2) k →ₐ[k] K).toRingHom
  have eq : A=B := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change Polynomial.aeval s (eval₂Hom Polynomial.C g (C c))=aeval (fun i => Polynomial.aeval s (g i)) (C c)
      simp only [eval₂Hom_C,Polynomial.aeval_C,aeval_C]
    · intro i
      change Polynomial.aeval s (eval₂Hom Polynomial.C g (X i))=aeval (fun i => Polynomial.aeval s (g i)) (X i)
      simp only [eval₂Hom_X',aeval_X]
  exact DFunLike.congr_fun eq F
lemma coords_of_param (F : MvPolynomial (Fin 2) k) (g : Fin 2 → k[X])
    (s t : K) (q w : Fin 2 → K)
    (qs : ∀ i, Polynomial.aeval s (g i)=q i) (wt : ∀ i, Polynomial.aeval t (g i)=w i)
    (fq : aeval q F ≠ 0) (fw : aeval w F = 0) : ∀ i, IsAlgebraic k (w i) := by
  let P := eval₂Hom Polynomial.C g F
  have nz : P ≠ 0 := by
    intro zero; apply fq
    rw [← show (fun i => Polynomial.aeval s (g i))=q from funext qs,← evaluate_param]
    change Polynomial.aeval s P=0; simp [zero]
  have root : Polynomial.aeval t P=0 := by
    rw [show Polynomial.aeval t P=aeval (fun i => Polynomial.aeval t (g i)) F from evaluate_param F g t,funext wt]
    exact fw
  let E := algebraicClosure k K
  have ht : t ∈ E := mem_algebraicClosure_iff.mpr (⟨P,nz,root⟩ : IsAlgebraic k t)
  intro i
  let z : E := Polynomial.aeval (⟨t,ht⟩ : E) (g i)
  have val : (z : K) = w i := by
    change (E.val : E →ₐ[k] K) (Polynomial.aeval (⟨t,ht⟩ : E) (g i))=_
    exact (Polynomial.aeval_algHom_apply E.val (⟨t,ht⟩ : E) (g i)).symm.trans (wt i)
  exact mem_algebraicClosure_iff.mp (val ▸ z.property)
def solveCoord (a b c : k) : k[X] := -(Polynomial.C a*Polynomial.X + Polynomial.C c)*Polynomial.C b⁻¹
lemma solveCoord_eq {a b c : k} (nonzero : b ≠ 0) (x y : K)
    (eq : algebraMap k K a*x+algebraMap k K b*y+algebraMap k K c=0) :
    Polynomial.aeval x (solveCoord a b c)=y := by
  have n : algebraMap k K b ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).mpr nonzero
  simp [solveCoord]
  field_simp [n]
  linear_combination -eq
theorem on_line {F : MvPolynomial (Fin 2) k} {w q : Fin 2 → K}
    (fw : aeval w F=0) (fq : aeval q F ≠ 0) (a b c : k) (normal : a ≠ 0 ∨ b ≠ 0)
    (qw : algebraMap k K a*q 0+algebraMap k K b*q 1+algebraMap k K c=0)
    (ww : algebraMap k K a*w 0+algebraMap k K b*w 1+algebraMap k K c=0) :
    ∀ i, IsAlgebraic k (w i) := by
  rcases normal with ha|hb
  · let g : Fin 2 → k[X] := ![solveCoord b a c,Polynomial.X]
    apply coords_of_param F g (q 1) (w 1) q w _ _ fq fw
    · intro i; fin_cases i
      · exact solveCoord_eq (c := c) ha (q 1) (q 0) (by simpa only [add_comm (algebraMap k K a*q 0)] using qw)
      · simp [g]
    · intro i; fin_cases i
      · exact solveCoord_eq (c := c) ha (w 1) (w 0) (by simpa only [add_comm (algebraMap k K a*w 0)] using ww)
      · simp [g]
  · let g : Fin 2 → k[X] := ![Polynomial.X,solveCoord a b c]
    apply coords_of_param F g (q 0) (w 0) q w _ _ fq fw
    · intro i; fin_cases i
      · simp [g]
      · exact solveCoord_eq hb _ _ qw
    · intro i; fin_cases i
      · simp [g]
      · exact solveCoord_eq hb _ _ ww
theorem on_algebraic_line {F : MvPolynomial (Fin 2) k} {w q : Fin 2 → K}
    (fw : aeval w F=0) (fq : aeval q F ≠ 0) (a b c : K)
    (ha : IsAlgebraic k a) (hb : IsAlgebraic k b) (hc : IsAlgebraic k c)
    (normal : a ≠ 0 ∨ b ≠ 0) (qw : a*q 0+b*q 1+c=0) (ww : a*w 0+b*w 1+c=0) :
    ∀ i, IsAlgebraic k (w i) := by
  let E := algebraicClosure k K
  let lift (x : K) (h : IsAlgebraic k x) : E := ⟨x,mem_algebraicClosure_iff.mpr h⟩
  let H := map (algebraMap k E) F
  have val (p : Fin 2 → K) : aeval p H=aeval p F := by
    change eval₂ (algebraMap E K) p (map (algebraMap k E) F)=_
    rw [eval₂_map,← IsScalarTower.algebraMap_eq k E K]
    rfl
  have nr : lift a ha ≠ 0 ∨ lift b hb ≠ 0 := normal.imp (fun hn eq => hn (congrArg Subtype.val eq))
    (fun hn eq => hn (congrArg Subtype.val eq))
  have result := on_line (F := H) ((val w).trans fw) (fun h => fq ((val q).symm.trans h))
    (lift a ha) (lift b hb) (lift c hc) nr qw ww
  intro i
  exact (result i).restrictScalars k
end Erdos101AlgebraicLine
end
noncomputable section
namespace Erdos101PencilParameters
open IntermediateField MvPolynomial Erdos101ProjectiveChart
open scoped Classical
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
def coeff (A : Vec k) : Vec K := fun i => algebraMap k K (A i)
def lineValue (A : Vec K) (p : Fin 2 → K) := A 0*p 0 + A 1*p 1 + A 2
lemma difference (A B : Vec K) (c : K) (p : Fin 2 → K) :
    lineValue (A-c • B) p=lineValue A p-c*lineValue B p := by simp [lineValue]; ring
lemma alg_diff (A B : Vec k) {c : K} (hc : IsAlgebraic k c) (i : Fin 3) :
    IsAlgebraic k (((coeff A : Vec K)-c • (coeff B : Vec K)) i) := by
  let E := algebraicClosure k K
  apply mem_algebraicClosure_iff.mp
  exact E.sub_mem (E.algebraMap_mem _) (E.mul_mem (mem_algebraicClosure_iff.mpr hc) (E.algebraMap_mem _))
lemma lineValue_mem (A : Vec k) (w : Fin 2 → K) : lineValue (coeff A) w ∈ adjoin k (Set.range w) := by
  let L := adjoin k (Set.range w)
  have v (i : Fin 2) : w i ∈ L := subset_adjoin _ _ (Set.mem_range_self i)
  exact L.add_mem (L.add_mem (L.mul_mem (L.algebraMap_mem _) (v 0)) (L.mul_mem (L.algebraMap_mem _) (v 1)))
    (L.algebraMap_mem _)
lemma generic_line {p : Fin 2 → K} (generic : AlgebraicIndependent k p) {A : Vec K}
    (algebraic : ∀ i, IsAlgebraic k (A i)) (zero : lineValue A p=0) : A=0 := by
  let E := algebraicClosure k K
  let C (i : Fin 3) : E := ⟨A i,mem_algebraicClosure_iff.mpr (algebraic i)⟩
  have all : C=0 := by
    by_contra nz
    have notZero := nonzero_row (generic.extendScalars E) (M := fun (_ : Fin 3) => C) (i := 0) nz
    apply notZero
    change (∑ j : Fin 3, A j * Erdos101ProjectiveChart.lift p j)=0
    simpa [Fin.sum_univ_three,Erdos101ProjectiveChart.lift,lineValue] using zero
  funext i
  exact congrArg Subtype.val (congrFun all i)
lemma curve_line {F : MvPolynomial (Fin 2) k} {q w : Fin 2 → K}
    (outside : aeval q F ≠ 0) (onCurve : aeval w F=0) (varies : ¬ ∀ i, IsAlgebraic k (w i))
    {A : Vec K} (algebraic : ∀ i, IsAlgebraic k (A i)) (zw : lineValue A w=0) (zq : lineValue A q=0) : A=0 := by
  by_cases normal : A 0 ≠ 0 ∨ A 1 ≠ 0
  · exact (varies (Erdos101AlgebraicLine.on_algebraic_line onCurve outside _ _ _ (algebraic 0) (algebraic 1)
      (algebraic 2) normal zq zw)).elim
  push Not at normal
  have last : A 2=0 := by simpa [lineValue,normal.1,normal.2] using zq
  funext i; fin_cases i
  · exact normal.1
  · exact normal.2
  · exact last
lemma ratio_mem (A B : Vec k) (q w : Fin 2 → K) {s : K} (sne : s ≠ 0)
    (top : lineValue (coeff A) w=s*lineValue (coeff A) q)
    (bottom : lineValue (coeff B) w=s*lineValue (coeff B) q) :
    lineValue (coeff A) q/lineValue (coeff B) q ∈ adjoin k (Set.range w) := by
  have valid := (adjoin k (Set.range w)).div_mem (lineValue_mem A w) (lineValue_mem B w)
  rwa [top,bottom,mul_div_mul_left _ _ sne] at valid
theorem source (A B : Vec k) {p w : Fin 2 → K} (generic : AlgebraicIndependent k p)
    (bn : (coeff B : Vec K) ≠ 0) (independent : ∀ r : K, (coeff A : Vec K) ≠ r • (coeff B : Vec K))
    {s : K} (sne : s ≠ 0) (top : lineValue (coeff A) w=s*lineValue (coeff A) p)
    (bottom : lineValue (coeff B) w=s*lineValue (coeff B) p) :
    lineValue (coeff B) p ≠ 0 ∧ Transcendental k (lineValue (coeff A) p/lineValue (coeff B) p) ∧
      lineValue (coeff A) p/lineValue (coeff B) p ∈ adjoin k (Set.range w) ∧ ¬ ∀ i, IsAlgebraic k (w i) := by
  have den : lineValue (coeff B) p ≠ 0 := fun h => bn (generic_line generic (fun i => isAlgebraic_algebraMap (B i)) h)
  let r := lineValue (coeff A) p/lineValue (coeff B) p
  have trans : Transcendental k r := by
    intro alg
    apply independent r
    apply sub_eq_zero.mp (generic_line generic (alg_diff A B alg) ?_)
    rw [difference,div_mul_cancel₀ _ den,sub_self]
  have mem := ratio_mem A B p w sne top bottom
  refine ⟨den,trans,mem,?_⟩
  intro all
  have incl : adjoin k (Set.range w) ≤ algebraicClosure k K := adjoin_le_iff.mpr (by
    rintro _ ⟨i,rfl⟩; exact mem_algebraicClosure_iff.mpr (all i))
  exact trans (mem_algebraicClosure_iff.mp (incl mem))
theorem target (A B : Vec k) {F : MvPolynomial (Fin 2) k} {q w : Fin 2 → K}
    (outside : aeval q F ≠ 0) (onCurve : aeval w F=0) (varies : ¬ ∀ i, IsAlgebraic k (w i))
    (bn : (coeff B : Vec K) ≠ 0) (independent : ∀ r : K, (coeff A : Vec K) ≠ r • (coeff B : Vec K))
    {s : K} (sne : s ≠ 0) (top : lineValue (coeff A) w=s*lineValue (coeff A) q)
    (bottom : lineValue (coeff B) w=s*lineValue (coeff B) q) :
    lineValue (coeff B) q ≠ 0 ∧ Transcendental k (lineValue (coeff A) q/lineValue (coeff B) q) ∧
    lineValue (coeff A) q/lineValue (coeff B) q ∈ adjoin k (Set.range w) := by
  have den : lineValue (coeff B) q ≠ 0 := by
    intro z; exact bn (curve_line outside onCurve varies (fun i => isAlgebraic_algebraMap (B i)) (by rw [bottom,z,mul_zero]) z)
  refine ⟨den,?_,ratio_mem A B q w sne top bottom⟩
  let r := lineValue (coeff A) q/lineValue (coeff B) q
  intro alg
  apply independent r
  have van : lineValue (coeff A-r • coeff B) q=0 := by rw [difference,div_mul_cancel₀ _ den,sub_self]
  apply sub_eq_zero.mp (curve_line outside onCurve varies (alg_diff A B alg) ?_ van)
  rw [difference] at van ⊢
  rw [top,bottom]
  linear_combination s*van
end Erdos101PencilParameters
end
noncomputable section
namespace Erdos101NormalizedSecants
open Matrix Erdos101PencilParameters Erdos101ProjectiveChart Erdos101FourPencils
open MvPolynomial (aeval)
open scoped Classical Matrix
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
def num (R : Type*) [Ring R] : Fin 4 → Vec R :=
  ![![1,0,0],![0,1,0],![0,1,0],![0,1,-1]]
def den (R : Type*) [Ring R] : Fin 4 → Vec R :=
  ![![0,0,1],![0,0,1],![1,0,0],![1,0,-1]]
def topRow (M : Mat k) (i : Fin 4) := num k i ᵥ* M
def botRow (M : Mat k) (i : Fin 4) := den k i ᵥ* M
lemma num_map (i : Fin 4) : (algebraMap k K) ∘ num k i = num K i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [num]
lemma den_map (i : Fin 4) : (algebraMap k K) ∘ den k i = den K i := by
  funext j; fin_cases i <;> fin_cases j <;> simp [den]
lemma top_map (M : Mat k) (i : Fin 4) :
    (coeff (topRow M i) : Vec K) = num K i ᵥ* M.map (algebraMap k K) := by
  funext j; simpa [coeff,topRow,num_map] using (algebraMap k K).map_vecMul M (num k i) j
lemma bot_map (M : Mat k) (i : Fin 4) :
    (coeff (botRow M i) : Vec K) = den K i ᵥ* M.map (algebraMap k K) := by
  funext j; simpa [coeff,botRow,den_map] using (algebraMap k K).map_vecMul M (den k i) j
lemma row_cancel (M N : Mat k) (inv : M*N=1) : Function.Injective (fun v : Vec K => v ᵥ* M.map (algebraMap k K)) := by
  intro a b eq
  have product : M.map (algebraMap k K)*N.map (algebraMap k K)=1 := by
    rw [← Matrix.map_mul,inv,Matrix.map_one _ (map_zero _) (map_one _)]
  have back := congrArg (fun v => v ᵥ* N.map (algebraMap k K)) eq
  simpa only [Matrix.vecMul_vecMul,product,Matrix.vecMul_one] using back
lemma good_rows (M N : Mat k) (inv : M*N=1) (i : Fin 4) :
    (coeff (botRow M i) : Vec K) ≠ 0 ∧ ∀ r : K, (coeff (topRow M i) : Vec K) ≠ r • coeff (botRow M i) := by
  rw [bot_map,top_map]
  have inj := row_cancel (K := K) M N inv
  constructor
  · intro eq
    have z := inj (eq.trans (Matrix.zero_vecMul _).symm)
    fin_cases i
    · have := congrFun z 2; simp [den] at this
    · have := congrFun z 2; simp [den] at this
    · have := congrFun z 0; simp [den] at this
    · have := congrFun z 0; simp [den] at this
  · intro r eq
    rw [← Matrix.smul_vecMul] at eq
    have z := inj eq
    fin_cases i
    · have := congrFun z 0; simp [num,den] at this
    · have := congrFun z 1; simp [num,den] at this
    · have := congrFun z 1; simp [num,den] at this
    · have := congrFun z 1; simp [num,den] at this
lemma value_dot (A : Vec K) (p : Fin 2 → K) : lineValue A p=A ⬝ᵥ lift p := by
  simp [lineValue,dotProduct,Fin.sum_univ_three,lift]
lemma top_value (M : Mat k) (i : Fin 4) (p : Fin 2 → K) :
    lineValue (coeff (topRow M i)) p=num K i ⬝ᵥ image M (lift p) := by
  rw [value_dot,top_map]; exact (Matrix.dotProduct_mulVec ..).symm
lemma bot_value (M : Mat k) (i : Fin 4) (p : Fin 2 → K) :
    lineValue (coeff (botRow M i)) p=den K i ⬝ᵥ image M (lift p) := by
  rw [value_dot,bot_map]; exact (Matrix.dotProduct_mulVec ..).symm
lemma canonical (v : Vec K) (regular : ∀ i, den K i ⬝ᵥ v ≠ 0) (i : Fin 4) :
    num K i ⬝ᵥ v / (den K i ⬝ᵥ v)=pencilParameters (normalize v 0) (normalize v 1) i := by
  have h2 : v 2 ≠ 0 := by simpa [den,dotProduct,Fin.sum_univ_three] using regular 0
  have h0 : v 0 ≠ 0 := by simpa [den,dotProduct,Fin.sum_univ_three] using regular 2
  have hd : v 0-v 2 ≠ 0 := by simpa [den,dotProduct,Fin.sum_univ_three,sub_eq_add_neg] using regular 3
  fin_cases i <;> simp [num,den,dotProduct,Fin.sum_univ_three,pencilParameters,Erdos101ProjectiveChart.normalize,sub_eq_add_neg]
  all_goals field_simp [h0,h2,hd]
def Direction (M : Mat k) (i : Fin 4) (p w : Fin 2 → K) : Prop :=
  ∃ s : K, s ≠ 0 ∧ lineValue (coeff (topRow M i)) w=s*lineValue (coeff (topRow M i)) p ∧
    lineValue (coeff (botRow M i)) w=s*lineValue (coeff (botRow M i)) p
lemma direction_dot (M : Mat k) (i : Fin 4) (p w : Fin 2 → K) : Direction M i p w ↔
    ∃ s : K, s ≠ 0 ∧ num K i ⬝ᵥ image M (lift w)=s*(num K i ⬝ᵥ image M (lift p)) ∧
      den K i ⬝ᵥ image M (lift w)=s*(den K i ⬝ᵥ image M (lift p)) := by
  simp only [Direction,top_value,bot_value]
theorem rigid [CharZero K] (M N V Z : Mat k) (mi : M*N=1) (im : N*M=1) (vi : V*Z=1)
    (p q : Fin 2 → K) (generic : AlgebraicIndependent k p)
    (F : MvPolynomial (Fin 2) k) (outside : aeval q F ≠ 0) (w : Fin 4 → Fin 2 → K)
    (hits : ∀ i, aeval (w i) F=0) (ab : ∀ i, Direction M i p (w i)) (cd : ∀ i, Direction V i q (w i)) :
    normalize (image M (lift p))=normalize (image V (lift q)) ∧
      image M (lift p) 2 ≠ 0 ∧ image V (lift q) 2 ≠ 0 := by
  let x := normalize (image M (lift p))
  let y := normalize (image V (lift q))
  let raw (L : Mat k) (z : Fin 2 → K) (i : Fin 4) := lineValue (coeff (topRow L i)) z/lineValue (coeff (botRow L i)) z
  have left (i : Fin 4) : lineValue (coeff (botRow M i)) p ≠ 0 ∧ Transcendental k (raw M p i) ∧
      raw M p i ∈ IntermediateField.adjoin k (Set.range (w i)) ∧ ¬ ∀ j, IsAlgebraic k (w i j) := by
    obtain ⟨s,sn,a,b⟩ := ab i
    exact source _ _ generic (good_rows M N mi i).1 (good_rows M N mi i).2 sn a b
  have right (i : Fin 4) : lineValue (coeff (botRow V i)) q ≠ 0 ∧ Transcendental k (raw V q i) ∧
      raw V q i ∈ IntermediateField.adjoin k (Set.range (w i)) := by
    obtain ⟨s,sn,a,b⟩ := cd i
    exact target _ _ outside (hits i) (left i).2.2.2 (good_rows V Z vi i).1 (good_rows V Z vi i).2 sn a b
  have regularM (i : Fin 4) : den K i ⬝ᵥ image M (lift p) ≠ 0 := (bot_value M i p) ▸ (left i).1
  have regularV (i : Fin 4) : den K i ⬝ᵥ image V (lift q) ≠ 0 := (bot_value V i q) ▸ (right i).1
  have lm (i : Fin 4) : raw M p i=pencilParameters (x 0) (x 1) i := by
    dsimp only [raw]; rw [top_value,bot_value]; exact canonical _ regularM i
  have rv (i : Fin 4) : raw V q i=pencilParameters (y 0) (y 1) i := by
    dsimp only [raw]; rw [top_value,bot_value]; exact canonical _ regularV i
  have pd : image M (lift p) 2 ≠ 0 := by simpa [den,dotProduct,Fin.sum_univ_three] using regularM 0
  have qd : image V (lift q) 2 ≠ 0 := by simpa [den,dotProduct,Fin.sum_univ_three] using regularV 0
  have independent : AlgebraicIndependent k x := independent_chart M N im generic pd
  obtain ⟨dx,dy,xx,yy,xy,yx⟩ := Erdos101GenericPencils.coordinate_partials x independent
  have nz : F ≠ 0 := fun z => outside (by simp [z])
  have yt (i : Fin 4) : Transcendental k (pencilParameters (y 0) (y 1) i) :=
    rv i ▸ (right i).2.1
  obtain ⟨eq₀,eq₁⟩ := four_curve_pencils dx dy (x 0) (x 1) (y 0) (y 1) xx yy xy yx F nz w hits
    (fun i => ⟨lm i ▸ (left i).2.2.1,rv i ▸ (right i).2.2⟩)
    (fun i => lm i ▸ (left i).2.1) (yt 0) (yt 1)
  refine ⟨?_,pd,qd⟩
  funext i; fin_cases i
  · exact eq₀.symm
  · exact eq₁.symm
end Erdos101NormalizedSecants
end
noncomputable section
namespace Erdos101SecantFrameCharts
open EuclideanGeometry MvPolynomial Matrix Erdos101ProjectiveChart
open scoped Classical Matrix
def standard (R : Type*) [Ring R] : Fin 4 → Vec R :=
  ![![0,1,0],![1,0,0],![0,0,1],![1,1,1]]
def pt (a : (EuclideanSpace ℝ (Fin 2))) : Vec ℝ := ![a 0,a 1,1]
def side (a b : (EuclideanSpace ℝ (Fin 2))) : Vec ℝ := ![a 1-b 1,b 0-a 0,a 0*b 1-a 1*b 0]
def area (a b c : (EuclideanSpace ℝ (Fin 2))) := side a b ⬝ᵥ pt c
lemma left (a b : (EuclideanSpace ℝ (Fin 2))) : area a b a=0 := by simp [area,side,pt,dotProduct,Fin.sum_univ_three]; ring
lemma right (a b : (EuclideanSpace ℝ (Fin 2))) : area a b b=0 := by simp [area,side,pt,dotProduct,Fin.sum_univ_three]; ring
lemma area_ne {a b c : (EuclideanSpace ℝ (Fin 2))} (tri : ¬ Collinear ℝ ({a,b,c} : Set (EuclideanSpace ℝ (Fin 2)))) : area a b c ≠ 0 := by
  intro zero; apply tri
  by_cases same : a=b
  · subst b; simpa using collinear_pair ℝ a c
  let v := side a b
  let F := Erdos101PencilConics.affineForm (v 0) (v 1) (v 2)
  have fn : F ≠ 0 := by
    intro bad
    obtain ⟨first,second,_⟩ := Erdos101PencilConics.affineForm_eq_zero bad
    apply same
    ext i; fin_cases i
    · exact (sub_eq_zero.mp second).symm
    · exact sub_eq_zero.mp first
  apply (Erdos101SecantComponents.linear_zeros_collinear fn (Erdos101PencilConics.affineForm_degree ..)).subset
  have val (p : (EuclideanSpace ℝ (Fin 2))) : eval (fun i => p i) F=area a b p := by
    simp [F,Erdos101PencilConics.affineForm,area,v,pt,dotProduct,Fin.sum_univ_three]
  rintro p (ha|hb|h)
  · rw [ha]; exact (val a).trans (left a b)
  · rw [hb]; exact (val b).trans (right a b)
  · rw [Set.mem_singleton_iff.mp h]; exact (val c).trans zero
def scaled (a b e : (EuclideanSpace ℝ (Fin 2))) : Vec ℝ := (area a b e)⁻¹ • side a b
lemma scaled_val (a b e p : (EuclideanSpace ℝ (Fin 2))) : scaled a b e ⬝ᵥ pt p = (area a b e)⁻¹ * area a b p :=
  smul_dotProduct ..
theorem chart (a b c e : (EuclideanSpace ℝ (Fin 2))) (abc : ¬ Collinear ℝ ({a,b,c} : Set (EuclideanSpace ℝ (Fin 2))))
    (abe : ¬ Collinear ℝ ({a,b,e} : Set (EuclideanSpace ℝ (Fin 2)))) (ace : ¬ Collinear ℝ ({a,c,e} : Set (EuclideanSpace ℝ (Fin 2))))
    (bce : ¬ Collinear ℝ ({b,c,e} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ M N : Mat ℝ, M*N=1 ∧ N*M=1 ∧ ∃ r : Fin 4 → ℝ, ∀ i, r i ≠ 0 ∧
      M *ᵥ pt (![a,b,c,e] i)=r i • standard ℝ i := by
  let M : Mat ℝ := ![scaled a c e,scaled b c e,scaled a b e]
  let r : Fin 4 → ℝ := ![(area b c e)⁻¹*area b c a,(area a c e)⁻¹*area a c b,
    (area a b e)⁻¹*area a b c,1]
  have xx := area_ne ace
  have yy := area_ne bce
  have zz := area_ne abe
  have r0 : area b c a ≠ 0 := area_ne (by
    have eq : ({b,c,a} : Set (EuclideanSpace ℝ (Fin 2)))={a,b,c} := by ext; simp [or_left_comm,or_comm]
    rwa [eq])
  have r1 : area a c b ≠ 0 := area_ne (by simpa only [Set.pair_comm] using abc)
  have nz (i : Fin 4) : r i ≠ 0 := by fin_cases i <;> simp [r,xx,yy,zz,r0,r1,area_ne abc]
  have hits (i : Fin 4) : M *ᵥ pt (![a,b,c,e] i)=r i • standard ℝ i := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [M,Matrix.mulVec,scaled_val,r,standard,left,right,xx,yy,zz]
  let columns : Fin 3 → Vec ℝ := ![(r 1)⁻¹ • pt b,(r 0)⁻¹ • pt a,(r 2)⁻¹ • pt c]
  let N : Mat ℝ := fun i j => columns j i
  have col (i j : Fin 3) : (M*N) i j=(M *ᵥ columns j) i := rfl
  have inv : M*N=1 := by
    ext i j; rw [col]
    fin_cases j
    · change (M *ᵥ ((r 1)⁻¹ • pt b)) i=_
      rw [Matrix.mulVec_smul,show M *ᵥ pt b=r 1 • standard ℝ 1 from hits 1,smul_smul,inv_mul_cancel₀ (nz 1),one_smul]
      fin_cases i <;> rfl
    · change (M *ᵥ ((r 0)⁻¹ • pt a)) i=_
      rw [Matrix.mulVec_smul,show M *ᵥ pt a=r 0 • standard ℝ 0 from hits 0,smul_smul,inv_mul_cancel₀ (nz 0),one_smul]
      fin_cases i <;> rfl
    · change (M *ᵥ ((r 2)⁻¹ • pt c)) i=_
      rw [Matrix.mulVec_smul,show M *ᵥ pt c=r 2 • standard ℝ 2 from hits 2,smul_smul,inv_mul_cancel₀ (nz 2),one_smul]
      fin_cases i <;> rfl
  exact ⟨M,N,inv,mul_eq_one_comm.mp inv,r,fun i => ⟨nz i,hits i⟩⟩
end Erdos101SecantFrameCharts
end
noncomputable section
namespace Erdos101ProjectiveAgreement
open Matrix MvPolynomial Erdos101ProjectiveChart
open scoped Classical Matrix
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
def Parallel (x y : Vec K) : Prop := ∀ i j, x i*y j=x j*y i
lemma parallel_of_scalar {x y : Vec K} {s : K} (h : x=s • y) : Parallel x y := by
  rw [h]; intro i j; simp; ring
lemma scalar_of_parallel {x y : Vec K} (h : Parallel x y) (hy : y ≠ 0) : ∃ s : K, x=s • y := by
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by by_contra! no; exact hy (funext no)
  refine ⟨x j/y j,?_⟩
  funext i; change x i=(x j/y j)*y i
  field_simp; exact h i j
def rowPoly (M : Mat k) (i : Fin 3) : MvPolynomial (Fin 2) k := C (M i 0)*X 0+C (M i 1)*X 1+C (M i 2)
lemma rowValue (M : Mat k) (i : Fin 3) (z : Fin 2 → K) :
    aeval z (rowPoly M i)=image M (lift z) i := by
  simp [rowPoly,image,Matrix.mulVec,dotProduct,Fin.sum_univ_three,lift]
theorem agree_everywhere {p : Fin 2 → K} (generic : AlgebraicIndependent k p) (M N : Mat k)
    (same : Parallel (image M (lift p)) (image N (lift p))) (z : Fin 2 → K) :
    Parallel (image M (lift z)) (image N (lift z)) := by
  intro i j
  let F := rowPoly M i*rowPoly N j-rowPoly M j*rowPoly N i
  have van : aeval p F=0 := by simp only [F,map_sub,map_mul,rowValue,sub_eq_zero]; exact same i j
  have ident := generic.eq_zero_of_aeval_eq_zero _ van
  have other := congrArg (aeval z) ident
  simpa only [F,map_sub,map_mul,rowValue,map_zero,sub_eq_zero] using other
lemma image_product (M N : Mat k) (z : Vec K) : image (M*N) z=image M (image N z) := by
  dsimp [image]; rw [Matrix.mulVec_mulVec,Matrix.map_mul]
lemma normalized_scalar {x y : Vec K} (hx : x 2 ≠ 0) (hy : y 2 ≠ 0)
    (same : Erdos101ProjectiveChart.normalize x=Erdos101ProjectiveChart.normalize y) :
    ∃ r : K, r ≠ 0 ∧ y=r • x := by
  let r := y 2 / x 2
  refine ⟨r,div_ne_zero hy hx,?_⟩
  have eq := congrArg (fun z => y 2 • lift z) same
  rw [lift_normalize hx,lift_normalize hy,smul_smul,smul_smul,mul_inv_cancel₀ hy,one_smul] at eq
  simpa only [r,div_eq_mul_inv] using eq.symm
theorem matrix_from_normalized (M N V : Mat k) (inv : N*M=1) {p q : Fin 2 → K}
    (agree : Erdos101ProjectiveChart.normalize (image M (lift p))=Erdos101ProjectiveChart.normalize (image V (lift q)))
    (hp : image M (lift p) 2 ≠ 0) (hq : image V (lift q) 2 ≠ 0) :
    ∃ r : K, r ≠ 0 ∧ image (N*V) (lift q)=r • lift p := by
  obtain ⟨r,nz,rv⟩ := normalized_scalar hp hq agree
  refine ⟨r,nz,?_⟩
  rw [image_product,rv]
  change N.map (algebraMap k K) *ᵥ (r • image M (lift p))=_
  rw [Matrix.mulVec_smul]
  exact congrArg (fun z => r • z) (apply_inverse M N inv _)
theorem transfer_anchor {p q x y : Fin 2 → K} (generic : AlgebraicIndependent k p)
    (M N B : Mat k) (inv : N*M=1) {s t v : K} (vn : v ≠ 0)
    (first : image M (lift p)=s • lift q) (second : image B (lift p)=t • lift q)
    (anchor : image B (lift x)=v • lift y) :
    ∃ c : K, c ≠ 0 ∧ image N (lift y)=c • lift x := by
  have par : Parallel (image M (lift p)) (image B (lift p)) := by
    rw [first,second]; intro i j; simp; ring
  have atX := agree_everywhere generic M B par x
  rw [anchor] at atX
  have parY : Parallel (image M (lift x)) (lift y) := by
    intro i j; have h := atX i j
    change _*(v * _)=_*(v * _) at h
    apply mul_left_cancel₀ vn; linear_combination h
  have lift_ne : lift y ≠ 0 := by
    intro eq; have atTwo := congrFun eq 2; simp [lift] at atTwo
  obtain ⟨c,fc⟩ := scalar_of_parallel parY lift_ne
  have back : lift x=c • image N (lift y) := by
    calc
      lift x=image N (image M (lift x)) := (apply_inverse M N inv _).symm
      _ = c • image N (lift y) := by rw [fc]; exact Matrix.mulVec_smul ..
  have cn : c ≠ 0 := by
    rintro rfl; have h := congrFun back 2; simp [lift] at h
  exact ⟨c⁻¹,inv_ne_zero cn,by rw [back,smul_smul,inv_mul_cancel₀ cn,one_smul]⟩
end Erdos101ProjectiveAgreement
end
noncomputable section
namespace Erdos101SecantLimits
open Filter Matrix EuclideanGeometry Erdos101GenericCenters Erdos101ProjectiveChart
open Erdos101NormalizedSecants Erdos101SecantFrameCharts Erdos101ProjectiveAgreement
open scoped Classical Filter Matrix
variable {β : Type*}
abbrev g (u : Ultrafilter β) (f : β → ℝ) : Limit u := Germ.ofFun f
abbrev seqVec (u : Ultrafilter β) (x : β → Vec ℝ) : Vec (Limit u) := fun i => g u (fun z => x z i)
abbrev seqMat (u : Ultrafilter β) (M : β → Mat ℝ) : Mat (Limit u) := fun i j => g u (fun z => M z i j)
abbrev xy (u : Ultrafilter β) (x : β → (EuclideanSpace ℝ (Fin 2))) := position u (fun z i => x z i)
lemma germ_nonzero (u : Ultrafilter β) {f : β → ℝ} : g u f ≠ 0 ↔ ∀ᶠ z in u, f z ≠ 0 := by
  change ¬ g u f=g u (fun _ => 0) ↔ _
  rw [Germ.coe_eq]
  exact Ultrafilter.eventually_not.symm
lemma vector_eq (u : Ultrafilter β) (a b : β → Vec ℝ) :
    seqVec u a=seqVec u b ↔ ∀ᶠ z in u, a z=b z := by
  constructor
  · intro h
    have each (i : Fin 3) : ∀ᶠ z in u, a z i=b z i := Germ.coe_eq.mp (congrFun h i)
    exact (Filter.eventually_all.mpr each).mono (fun _ hz => funext hz)
  · intro h; funext i; exact Germ.coe_eq.mpr (h.mono (fun _ hz => congrFun hz i))
lemma vec_smul (u : Ultrafilter β) (r : β → ℝ) (v : β → Vec ℝ) :
    seqVec u (fun z => r z • v z)=g u r • seqVec u v := rfl
lemma point_lift (u : Ultrafilter β) (x : β → (EuclideanSpace ℝ (Fin 2))) : lift (xy u x)=seqVec u (fun z => pt (x z)) := by
  funext i; fin_cases i <;> rfl
lemma mat_mul (u : Ultrafilter β) (M N : β → Mat ℝ) :
    seqMat u (fun z => M z*N z)=seqMat u M*seqMat u N := by
  ext i j; simp only [seqMat,Matrix.mul_apply,Fin.sum_univ_three]; rfl
lemma mat_one (u : Ultrafilter β) : seqMat u (fun _ => (1 : Mat ℝ))=1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [seqMat]; rfl
  · simp [seqMat,h]; rfl
lemma mat_inverse (u : Ultrafilter β) (M N : β → Mat ℝ) (h : ∀ z, M z*N z=1) :
    seqMat u M*seqMat u N=1 := by rw [← mat_mul,show (fun z => M z*N z)=_ from funext h,mat_one]
abbrev baseAlgebra (u : Ultrafilter β) (J : β → ℕ) : Algebra (Base u J) (Limit u) := (pull u J).toAlgebra
instance instLocalProof01lean1 (u : Ultrafilter β) (J : β → ℕ) : Algebra (Base u J) (Limit u) := baseAlgebra u J
lemma action (u : Ultrafilter β) (J : β → ℕ) (M : ℕ → Mat ℝ) (v : β → Vec ℝ) :
    image (seqMat (u.map J) M) (seqVec u v)=seqVec u (fun z => M (J z) *ᵥ v z) := by
  funext i
  simp only [image,seqMat,seqVec,Matrix.map_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  rfl
lemma num_dot (u : Ultrafilter β) (i : Fin 4) (v : β → Vec ℝ) :
    num (Limit u) i ⬝ᵥ seqVec u v=g u (fun z => num ℝ i ⬝ᵥ v z) := by
  fin_cases i <;> simp [num,dotProduct,Fin.sum_univ_three,seqVec]
  rfl
lemma den_dot (u : Ultrafilter β) (i : Fin 4) (v : β → Vec ℝ) :
    den (Limit u) i ⬝ᵥ seqVec u v=g u (fun z => den ℝ i ⬝ᵥ v z) := by
  fin_cases i <;> simp [den,dotProduct,Fin.sum_univ_three,seqVec]
  rfl
lemma standard_zeros (i : Fin 4) :
    num ℝ i ⬝ᵥ standard ℝ i=0 ∧ den ℝ i ⬝ᵥ standard ℝ i=0 := by
  fin_cases i <;> simp [num,den,standard,dotProduct,Fin.sum_univ_three]
lemma real_direction (M : Mat ℝ) (i : Fin 4) (a p w : (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (anchor : M *ᵥ pt a = r • standard ℝ i) (different : w ≠ a) (line : w∈line[ℝ,p,a]) :
    ∃ s : ℝ, s ≠ 0 ∧ num ℝ i ⬝ᵥ (M *ᵥ pt w)=s*(num ℝ i ⬝ᵥ (M *ᵥ pt p)) ∧
      den ℝ i ⬝ᵥ (M *ᵥ pt w)=s*(den ℝ i ⬝ᵥ (M *ᵥ pt p)) := by
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp line
  have tn : 1-t ≠ 0 := by
    intro h; have := sub_eq_zero.mp h; subst t; apply different; simpa using ht.symm
  have combo : pt w=(1-t) • pt p+t • pt a := by
    rw [← ht]; funext j; fin_cases j <;> simp [pt,AffineMap.lineMap_apply_module]
  have evalRow (b : Vec ℝ) (zero : b ⬝ᵥ standard ℝ i=0) :
      b ⬝ᵥ (M *ᵥ pt w)=(1-t)*(b ⬝ᵥ (M *ᵥ pt p)) := by
    rw [combo,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,anchor,dotProduct_add]
    simp only [dotProduct_smul,smul_eq_mul,zero,mul_zero,add_zero]
  exact ⟨1-t,tn,evalRow _ (standard_zeros i).1,evalRow _ (standard_zeros i).2⟩
theorem pivot_direction (u : Ultrafilter β) (J : β → ℕ) (M : ℕ → Mat ℝ) (i : Fin 4)
    (a : ℕ → (EuclideanSpace ℝ (Fin 2))) (p w : β → (EuclideanSpace ℝ (Fin 2))) (r : ℕ → ℝ) (anchor : ∀ n, M n *ᵥ pt (a n)=r n • standard ℝ i)
    (different : ∀ z, w z ≠ a (J z)) (line : ∀ z, w z∈line[ℝ,p z,a (J z)]) :
    Direction (seqMat (u.map J) M) i (xy u p) (xy u w) := by
  choose s nz top bot using fun z => real_direction (M (J z)) i (a (J z)) (p z) (w z) (r (J z))
    (anchor (J z)) (different z) (line z)
  rw [direction_dot]
  refine ⟨g u s,germ_nonzero u |>.mpr (.of_forall nz),?_,?_⟩
  · rw [point_lift,point_lift,action,action,num_dot,num_dot]
    exact Germ.coe_eq.mpr (.of_forall top)
  · rw [point_lift,point_lift,action,action,den_dot,den_dot]
    exact Germ.coe_eq.mpr (.of_forall bot)
end Erdos101SecantLimits
end
noncomputable section
namespace Erdos101MatchedFrames
open Matrix EuclideanGeometry Erdos101ProjectiveChart Erdos101SecantFrameCharts
open scoped Classical Matrix
abbrev Pair := (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))
structure Frame where
  v : Fin 4 → Pair
  M : Mat ℝ
  N : Mat ℝ
  V : Mat ℝ
  Z : Mat ℝ
  mn : M*N=1
  nm : N*M=1
  vz : V*Z=1
  zv : Z*V=1
  l : Fin 4 → ℝ
  r : Fin 4 → ℝ
  left : ∀ i, l i ≠ 0 ∧ M *ᵥ pt (v i).1=l i • standard ℝ i
  right : ∀ i, r i ≠ 0 ∧ V *ᵥ pt (v i).2=r i • standard ℝ i
theorem frameAt (W : Finset Pair) (S : Finset (EuclideanSpace ℝ (Fin 2))) (inside : W ⊆ S ×ˢ S)
    (cap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))) (left : Set.InjOn Prod.fst (W : Set Pair))
    (right : Set.InjOn Prod.snd (W : Set Pair)) (many : 25 ≤ W.card) (a : Pair) (ha : a ∈ W) :
    ∃ f : Frame, f.v 0=a ∧ ∀ i, f.v i ∈ W := by
  obtain ⟨b,hb,c,hc,d,hd,abc,abd,acd,bcd⟩ := Erdos101SecantSamples.frame_with_first W S Prod.fst Prod.snd
    (fun p h => Finset.mem_product.mp (inside h)) cap left right many ha
  obtain ⟨M,N,mn,nm,l,hl⟩ := chart _ _ _ _ abc.1 abd.1 acd.1 bcd.1
  obtain ⟨V,Z,vz,zv,r,hr⟩ := chart _ _ _ _ abc.2 abd.2 acd.2 bcd.2
  let v : Fin 4 → Pair := ![a,b,c,d]
  have L (i : Fin 4) : l i ≠ 0 ∧ M *ᵥ pt (v i).1=l i • standard ℝ i := by fin_cases i <;> apply hl
  have R (i : Fin 4) : r i ≠ 0 ∧ V *ᵥ pt (v i).2=r i • standard ℝ i := by fin_cases i <;> apply hr
  refine ⟨⟨v,M,N,V,Z,mn,nm,vz,zv,l,r,L,R⟩,rfl,?_⟩
  intro i; fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
def Frame.forward (f : Frame) := f.Z*f.M
def Frame.backward (f : Frame) := f.N*f.V
theorem Frame.inverse (f : Frame) : f.backward*f.forward=1 := by
  calc
    (f.N*f.V)*(f.Z*f.M)=f.N*((f.V*f.Z)*f.M) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [f.vz,one_mul,f.nm]
theorem Frame.anchor (f : Frame) (i : Fin 4) :
    f.forward *ᵥ pt (f.v i).1=(f.l i/f.r i) • pt (f.v i).2 := by
  have back := congrArg (fun x => f.Z *ᵥ x) (f.right i).2
  simp only [Matrix.mulVec_mulVec,f.zv,Matrix.one_mulVec,Matrix.mulVec_smul] at back
  rw [Frame.forward,← Matrix.mulVec_mulVec,(f.left i).2,Matrix.mulVec_smul,back,smul_smul,div_mul_cancel₀ _ (f.right i).1]
end Erdos101MatchedFrames
end
noncomputable section
namespace Erdos101FrameGerms
open Filter Matrix EuclideanGeometry Erdos101GenericCenters Erdos101ProjectiveChart
open Erdos101NormalizedSecants Erdos101SecantFrameCharts Erdos101ProjectiveAgreement
open Erdos101SecantLimits Erdos101MatchedFrames
open scoped Classical Filter Matrix
variable {β : Type*}
instance instLocalProof01lean2 (u : Ultrafilter β) (J : β → ℕ) : Algebra (Base u J) (Limit u) := baseAlgebra u J
theorem limitCharZero (u : Ultrafilter β) : CharZero (Limit u) :=
  charZero_of_injective_ringHom ((Germ.coeRingHom (u : Filter β)).comp (Pi.constRingHom β ℝ)).injective
def MapsAt (u : Ultrafilter β) (J : β → ℕ) (M : ℕ → Mat ℝ) (p q : β → (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ r : Limit u, r ≠ 0 ∧ image (seqMat (u.map J) M) (lift (xy u p))=r • lift (xy u q)
theorem maps_eventually (u : Ultrafilter β) (J : β → ℕ) {M : ℕ → Mat ℝ} {p q : β → (EuclideanSpace ℝ (Fin 2))}
    (h : MapsAt u J M p q) :
    ∀ᶠ z in u, ∃ r : ℝ, r ≠ 0 ∧ M (J z) *ᵥ pt (p z)=r • pt (q z) := by
  obtain ⟨r,nz,eq⟩ := h
  obtain ⟨s,hs⟩ : ∃ s : β → ℝ, g u s=r := Quot.mk_surjective r
  rw [← hs] at nz eq
  rw [point_lift,point_lift,action,← vec_smul,vector_eq] at eq
  filter_upwards [(germ_nonzero u).mp nz,eq] with z hz hv
  exact ⟨s z,hz,hv⟩
theorem maps_of_real (u : Ultrafilter β) (J : β → ℕ) {M : ℕ → Mat ℝ} {p q : β → (EuclideanSpace ℝ (Fin 2))}
    (s : β → ℝ) (sn : ∀ z, s z ≠ 0) (eq : ∀ z, M (J z) *ᵥ pt (p z)=s z • pt (q z)) :
    MapsAt u J M p q := by
  refine ⟨g u s,(germ_nonzero u).mpr (.of_forall sn),?_⟩
  rw [point_lift,point_lift,action,← vec_smul,vector_eq]
  exact .of_forall eq
def Pivots (uFrame : Frame) (F : Poly) (p q : (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ i, ∃ w : (EuclideanSpace ℝ (Fin 2)), MvPolynomial.eval (fun j => w j) F=0 ∧ w ≠ (uFrame.v i).1 ∧ w ≠ (uFrame.v i).2 ∧
    w∈line[ℝ,p,(uFrame.v i).1] ∧ w∈line[ℝ,q,(uFrame.v i).2]
theorem frame_maps (u : Ultrafilter β) (J : β → ℕ) (f : ℕ → Frame) (p q : β → (EuclideanSpace ℝ (Fin 2)))
    (generic : AlgebraicIndependent (Base u J) (xy u p)) (F : ℕ → Poly) (d : ℕ)
    (degree : ∀ n, (F n).totalDegree ≤ d) (outside : ∀ z, MvPolynomial.eval (fun i => q z i) (F (J z)) ≠ 0)
    (pivot : ∀ z, Pivots (f (J z)) (F (J z)) (p z) (q z)) :
    MapsAt u J (fun n => (f n).forward) p q ∧ MapsAt u J (fun n => (f n).backward) q p := by
  let _ : CharZero (Limit u) := limitCharZero u
  let v := u.map J
  let M := seqMat v (fun n => (f n).M)
  let N := seqMat v (fun n => (f n).N)
  let V := seqMat v (fun n => (f n).V)
  let Z := seqMat v (fun n => (f n).Z)
  have mn : M*N=1 := mat_inverse v _ _ (fun n => (f n).mn)
  have nm : N*M=1 := mat_inverse v _ _ (fun n => (f n).nm)
  have vz : V*Z=1 := mat_inverse v _ _ (fun n => (f n).vz)
  have zv : Z*V=1 := mat_inverse v _ _ (fun n => (f n).zv)
  obtain ⟨P,evalP⟩ := transfer_curve u J F d degree
  choose w hit wl wr lp lq using fun (i : Fin 4) z => pivot z i
  have nonzero : MvPolynomial.aeval (xy u q) P ≠ 0 := by
    change MvPolynomial.eval₂Hom (pull u J) _ P ≠ 0
    rw [evalP]; exact (germ_nonzero u).mpr (.of_forall outside)
  have hits (i : Fin 4) : MvPolynomial.aeval (xy u (w i)) P=0 := by
    change MvPolynomial.eval₂Hom (pull u J) _ P=0
    rw [evalP]; exact Germ.coe_eq.mpr (.of_forall (hit i))
  have left (i : Fin 4) : Direction M i (xy u p) (xy u (w i)) :=
    pivot_direction u J _ i _ _ _ _ (fun n => ((f n).left i).2) (wl i) (lp i)
  have right (i : Fin 4) : Direction V i (xy u q) (xy u (w i)) :=
    pivot_direction u J _ i _ _ _ _ (fun n => ((f n).right i).2) (wr i) (lq i)
  obtain ⟨eq,mp,vq⟩ := rigid M N V Z mn nm vz (xy u p) (xy u q) generic P nonzero _ hits left right
  constructor
  · unfold MapsAt; change ∃ r : Limit u, r ≠ 0 ∧ image (seqMat v (fun n => (f n).Z*(f n).M)) _=_
    rw [mat_mul]; exact matrix_from_normalized V Z M zv eq.symm vq mp
  · unfold MapsAt; change ∃ r : Limit u, r ≠ 0 ∧ image (seqMat v (fun n => (f n).N*(f n).V)) _=_
    rw [mat_mul]; exact matrix_from_normalized M N V nm eq mp vq
theorem common_anchor (u : Ultrafilter β) (J : β → ℕ) (f b : ℕ → Frame) (p q : β → (EuclideanSpace ℝ (Fin 2)))
    (generic : AlgebraicIndependent (Base u J) (xy u p))
    (first : MapsAt u J (fun n => (f n).forward) p q) (second : MapsAt u J (fun n => (b n).forward) p q)
    (i : Fin 4) : MapsAt u J (fun n => (f n).backward)
      (fun z => ((b (J z)).v i).2) (fun z => ((b (J z)).v i).1) := by
  have special := maps_of_real u J (M := fun n => (b n).forward)
    (p := fun z => ((b (J z)).v i).1) (q := fun z => ((b (J z)).v i).2)
    (fun z => (b (J z)).l i/(b (J z)).r i)
    (fun z => div_ne_zero ((b (J z)).left i).1 ((b (J z)).right i).1) (fun z => (b (J z)).anchor i)
  obtain ⟨s,_,fs⟩ := first
  obtain ⟨t,_,bs⟩ := second
  obtain ⟨c,cn,bc⟩ := special
  exact transfer_anchor generic _ _ _ (mat_inverse (u.map J) _ _ (fun n => (f n).inverse)) cn fs bs bc
end Erdos101FrameGerms
end
noncomputable section
namespace Erdos101FixedSecantLocus
open EuclideanGeometry Filter MvPolynomial Matrix Erdos101GenericCenters
open Erdos101ProjectiveChart Erdos101SecantFrameCharts Erdos101SecantLimits
open Erdos101MatchedFrames Erdos101FrameGerms
open Erdos101SecantPencils (Realized)
open scoped Classical Filter Matrix
instance instLocalProof01lean3 {β : Type*} (u : Ultrafilter β) (J : β → ℕ) : Algebra (Base u J) (Limit u) := baseAlgebra u J
structure Configuration (d : ℕ) where
  S : Finset (EuclideanSpace ℝ (Fin 2))
  U : Finset (EuclideanSpace ℝ (Fin 2))
  W : Finset Pair
  F : Poly
  nonzero : F ≠ 0
  degree : F.totalDegree ≤ d
  centers : U ⊆ S
  cap : NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2)))
  inside : W ⊆ S ×ˢ S
  first : Set.InjOn Prod.fst (W : Set Pair)
  second : Set.InjOn Prod.snd (W : Set Pair)
  size : 25 ≤ W.card
  distinct : 4*d < (W.image Prod.fst).card
  partners : ∀ p∈U, ∃ q : (EuclideanSpace ℝ (Fin 2)), p ≠ q ∧ eval (fun i => q i) F ≠ 0 ∧ ∀ v∈W, Realized S F (p,q) v
theorem through_finite (U : Finset (EuclideanSpace ℝ (Fin 2))) : ∃ F : Poly, F ≠ 0 ∧ F.totalDegree ≤ U.card ∧
    ∀ p∈U, eval (fun i => p i) F=0 := by
  let l (p : (EuclideanSpace ℝ (Fin 2))) : Poly := X 0-C (p 0)
  have nz (p : (EuclideanSpace ℝ (Fin 2))) : l p ≠ 0 := by
    intro eq
    have h := congrArg (eval (![p 0+1,0] : Fin 2 → ℝ)) eq
    simp [l] at h
  have degree (p : (EuclideanSpace ℝ (Fin 2))) : (l p).totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simp)
  refine ⟨∏ p∈U, l p,Finset.prod_ne_zero_iff.mpr (fun p _ => nz p),
    (totalDegree_finsetProd U l).trans ((Finset.sum_le_sum (fun p (_ : p∈U) => degree p)).trans_eq (by simp)),?_⟩
  intro p hp; rw [map_prod]; exact Finset.prod_eq_zero hp (by simp [l])
theorem bounded_subfamily {d : ℕ} (A : ℕ → Configuration d)
    {β : Type*} (u : Ultrafilter β) (J : β → ℕ) (p : β → (EuclideanSpace ℝ (Fin 2))) (hp : ∀ z, p z∈(A (J z)).U)
    (generic : AlgebraicIndependent (Base u J) (xy u p)) :
    ∃ B : ℕ → Finset (EuclideanSpace ℝ (Fin 2)), (∀ n, (B n).card ≤ 4*d*(4+2*d)) ∧ ∀ᶠ z in u, p z∈B (J z) := by
  classical
  choose q unequal outside realized using fun z => (A (J z)).partners (p z) (hp z)
  have nonempty (n : ℕ) : (A n).W.Nonempty := Finset.card_pos.mp (by have := (A n).size; omega)
  have frameFor (n : ℕ) (a : Pair) (ha : a∈(A n).W) := frameAt (A n).W (A n).S (A n).inside
    (A n).cap (A n).first (A n).second (A n).size a ha
  have usable (f : ℕ → Frame) (inW : ∀ n i, (f n).v i ∈ (A n).W) :
      MapsAt u J (fun n => (f n).forward) p q ∧ MapsAt u J (fun n => (f n).backward) q p := by
    apply frame_maps u J f p q generic (fun n => (A n).F) d (fun n => (A n).degree) outside
    intro z i
    obtain ⟨_,_,w,_,wf,wa,wb,_,lp,lq,_,_⟩ := realized z _ (inW (J z) i)
    exact ⟨w,wf,wa,wb,lp,lq⟩
  choose a ha using nonempty
  choose f _ inW using fun n => frameFor n (a n) (ha n)
  let M (n : ℕ) := (f n).backward
  obtain ⟨forward,backward⟩ := usable f inW
  have forCenters := maps_eventually u J backward
  let anchor (n : ℕ) (v : Pair) := ∃ s : ℝ, M n *ᵥ pt v.2=s • pt v.1
  have test (n : ℕ) : ∃ a∈(A n).W, anchor n a → ∀ v∈(A n).W, anchor n v := by
    by_cases all : ∀ v∈(A n).W, anchor n v
    · exact ⟨a n,ha n,fun _ => all⟩
    · push Not at all
      obtain ⟨b,hb,fail⟩ := all; exact ⟨b,hb,fun yes => (fail yes).elim⟩
  choose b hb detect using test
  choose f' starts inW' using fun n => frameFor n (b n) (hb n)
  have selected := maps_eventually u J (common_anchor u J f f' p q generic forward (usable f' inW').1 0)
  have anchors : ∀ᶠ z in u, ∀ v∈(A (J z)).W, anchor (J z) v := by
    filter_upwards [selected] with z hz
    obtain ⟨s,_,eq⟩ := hz
    exact detect (J z) ⟨s,by simpa only [starts] using eq⟩
  let works (n : ℕ) (v : (EuclideanSpace ℝ (Fin 2))) := ∃ q' : (EuclideanSpace ℝ (Fin 2)), v ≠ q' ∧
    (∃ r : ℝ, r ≠ 0 ∧ M n *ᵥ pt q'=r • pt v) ∧ ∀ h∈(A n).W, Realized (A n).S (A n).F (v,q') h
  let B (n : ℕ) := if ∀ v∈(A n).W, anchor n v then (A n).U.filter (works n) else ∅
  refine ⟨B,?_,?_⟩
  · intro n; dsimp only [B]; split_ifs with h
    · exact Erdos101MatchedProjectivity.matched_bound (A n).S _ ((Finset.filter_subset ..).trans (A n).centers)
        (A n).cap (A n).F (A n).nonzero (A n).degree (A n).W (A n).inside (A n).distinct (M n) h
        (fun v hv => (Finset.mem_filter.mp hv).2)
    · simp
  · filter_upwards [anchors,forCenters] with z hz center
    rw [show B (J z)=(A (J z)).U.filter (works (J z)) from if_pos hz]
    exact Finset.mem_filter.mpr ⟨hp z,q z,unequal z,center,realized z⟩
theorem uniform_locus (d : ℕ) : ∃ D : ℕ, ∀ A : Configuration d, ∃ F : Poly,
    F ≠ 0 ∧ F.totalDegree ≤ D ∧ ∀ p∈A.U, eval (fun i => p i) F=0 := by
  classical
  by_contra! fail
  choose A avoid using fail
  let β := (n : ℕ) × ↥(A n).U
  let J (z : β) := z.1
  let p (z : β) : (EuclideanSpace ℝ (Fin 2)) := z.2.val
  have escape (j : ℕ) (F : Poly) (nz : F ≠ 0) (bound : F.totalDegree ≤ j) :
      ∃ z : β, J z=j ∧ eval (fun i => p z i) F ≠ 0 := by
    obtain ⟨v,hv,h⟩ := avoid j F nz bound
    exact ⟨⟨j,⟨v,hv⟩⟩,rfl,h⟩
  obtain ⟨u,_,miss,generic⟩ := independent_center J (fun z i => p z i) escape
  obtain ⟨B,size,belongs⟩ := bounded_subfamily A u J p (fun z => z.2.property) generic
  choose G nonzero degree hits using fun n => through_finite (B n)
  have outside := miss G (4*d*(4+2*d)) nonzero (fun n => (degree n).trans (size n))
  exact (Ultrafilter.eventually_not.mp outside) (belongs.mono (fun z h => hits (J z) (p z) h))
theorem fraction_locus (d : ℕ) : ∃ D : ℕ, ∀ C : ℕ, 0 < C →
    ∀ S T U : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S → U ⊆ T → NonCollinearFor 5 (S : Set (EuclideanSpace ℝ (Fin 2))) →
    ∀ F : Poly, F ≠ 0 → F.totalDegree ≤ d → (∀ p∈T, eval (fun i => p i) F ≠ 0) →
    S.card ≤ C*U.card → ∀ W : Finset Pair, W ⊆ S ×ˢ S → max 25 (4*d+1) ≤ W.card →
    Set.InjOn Prod.fst (W : Set Pair) → Set.InjOn Prod.snd (W : Set Pair) →
    (∀ p∈U, ∃ q∈T, p ≠ q ∧ ∀ v∈W, Realized S F (p,q) v) →
    ∃ G : Poly, G ≠ 0 ∧ G.totalDegree ≤ D ∧
      (1/(C : ℝ))*S.card ≤ (T.filter (fun p => eval (fun i => p i) G=0)).card := by
  obtain ⟨D,locus⟩ := uniform_locus d
  refine ⟨D,?_⟩
  intro C cp S T U ts ut cap F nz degree outside many W ws size first second partners
  have large : 4*d < (W.image Prod.fst).card := by rw [Finset.card_image_of_injOn first]; omega
  let A : Configuration d := ⟨S,U,W,F,nz,degree,ut.trans ts,cap,ws,first,second,
    (le_max_left ..).trans size,large,fun p hp => by
      obtain ⟨q,hq,different,r⟩ := partners p hp
      exact ⟨q,different,outside q hq,r⟩⟩
  obtain ⟨G,gn,gd,all⟩ := locus A
  have sub : U ⊆ T.filter (fun p => eval (fun i => p i) G=0) := fun p hp =>
    Finset.mem_filter.mpr ⟨ut hp,all p hp⟩
  have pos : (0 : ℝ) < C := by exact_mod_cast cp
  refine ⟨G,gn,gd,?_⟩
  calc
    (1/(C : ℝ))*S.card=(S.card : ℝ)/C := by ring
    _ ≤ U.card := (div_le_iff₀ pos).mpr (by exact_mod_cast (show S.card ≤ U.card*C by simpa [Nat.mul_comm] using many))
    _ ≤ _ := by exact_mod_cast Finset.card_le_card sub
end Erdos101FixedSecantLocus
end
namespace Erdos101ExternalSecantCapture
open EuclideanGeometry MvPolynomial
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R1_H1_R1.H2 := by
  intro d τ positive
  let m := max 25 (4*d+1)
  obtain ⟨D,fixed⟩ := Erdos101FixedSecantLocus.fraction_locus d
  obtain ⟨C,cp,N,sample⟩ := Erdos101RichSecantSamples.sample_from_four_lines d m (le_max_left ..) τ positive
  refine ⟨D,1/(C : ℝ),one_div_pos.mpr (by exact_mod_cast cp),N,?_⟩
  intro S T size ts cap F nz degree outside many rich
  obtain ⟨W,U,pattern,dense⟩ := sample S T size ts cap F degree outside many rich
  obtain ⟨ut,ws,card,_,first,second,partners⟩ := pattern
  exact fixed C cp S T U ts ut cap F nz degree outside dense W ws card.ge first second partners
end Erdos101ExternalSecantCapture
theorem OMA.ExternalSecantsSolution : OMA.R_Erdos101_erdos_101_R1_H1_R1.H2 := Erdos101ExternalSecantCapture.main
end
end
