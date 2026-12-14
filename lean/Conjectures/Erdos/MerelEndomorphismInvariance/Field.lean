import Mathlib

namespace EIDLocalSeparated

open Function Polynomial

lemma common_period {I A : Type*} (T : A → A) (u : I → A)
    (h : ∀ i, u i ∈ periodicPts T) (s : Finset I) :
    ∃ n : ℕ, 0 < n ∧ ∀ i ∈ s, IsPeriodicPt T n (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨k,hk,hk'⟩ := ih
    obtain ⟨m,hm,hm'⟩ := mem_periodicPts.mp (h a)
    refine ⟨k*m,Nat.mul_pos hk hm,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with e|e
    · rw [e]
      exact hm'.const_mul k
    · exact (hk' i e).mul_const m

lemma natural_period {A : Type*} (T : A → A) (hT : ∀ y, y ∈ periodicPts T)
    (f : ℕ → A → A) (hf : ∀ n x, T (f n x) = f (n+1) (T x)) (x : A) :
    ∃ r : ℕ, 0 < r ∧ ∀ n, f (n+r) x = f n x := by
  obtain ⟨m,hm,hx⟩ := mem_periodicPts.mp (hT x)
  have iter (k n : ℕ) : T^[k] (f n x) = f (n+k) (T^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',ih,hf,iterate_succ_apply',Nat.add_succ]
      rfl
  have step (n : ℕ) : T^[m] (f n x) = f (n+m) x := by
    rw [iter,show T^[m] x = x from hx]
  obtain ⟨k,hk,hk'⟩ := common_period T (fun n => f n x) (fun n => hT _) (Finset.range m)
  refine ⟨k*m,Nat.mul_pos hk hm,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < m
    · have hfix : T^[k*m] x = x := hx.const_mul k
      have hfix' : T^[k*m] (f n x) = f n x := (hk' n (Finset.mem_range.mpr hn)).mul_const m
      rwa [iter,hfix] at hfix'
    · let j := n-m
      have hj : j < n := by omega
      have hd := congrArg (T^[m]) (ih j hj)
      rw [step,step,show j+k*m+m=n+k*m by omega,show j+m=n by omega] at hd
      exact hd

lemma periodic_algebraic {L E : Type*} [Field L] [Field E] [Algebra L E]
    [Algebra.IsAlgebraic L E] (σ : E →+* E)
    (hs : ∀ a : L, algebraMap L E a ∈ periodicPts σ) (x : E) :
    x ∈ periodicPts σ := by
  classical
  obtain ⟨p,hp,hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := L) x
  obtain ⟨m,hm,hm'⟩ := common_period σ (fun i => algebraMap L E (p.coeff i))
    (fun i => hs _) p.support
  let g := σ ^ m
  have closed (y : E) (hy : y ∈ p.rootSet E) : g y ∈ p.rootSet E := by
    rw [mem_rootSet_of_ne hp] at hy ⊢
    have he : g (aeval y p) = aeval (g y) p := by
      rw [aeval_def,aeval_def,eval₂_eq_sum,eval₂_eq_sum,Polynomial.sum,Polynomial.sum,map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ht : g (algebraMap L E (p.coeff i)) = algebraMap L E (p.coeff i) := hm' i hi
      rw [map_mul,ht,map_pow]
    rw [← he,hy,map_zero]
  let t : p.rootSet E → p.rootSet E := fun y => ⟨g y.val,closed y.val y.property⟩
  have inj : Injective t := fun _ _ e => Subtype.ext (g.injective (congrArg Subtype.val e))
  let z : p.rootSet E := ⟨x,(mem_rootSet_of_ne hp).mpr hpx⟩
  obtain ⟨k,hk,hk'⟩ := mem_periodicPts.mp (inj.mem_periodicPts z)
  have hc : Semiconj Subtype.val t g := fun _ => rfl
  refine mk_mem_periodicPts (Nat.mul_pos hm hk) ?_
  change σ^[m*k] x = x
  rw [iterate_mul]
  exact hk'.map hc

end EIDLocalSeparated

namespace EIDLocalSeparated

open Function

private noncomputable def liftOverBase (L U : Type) [Field L] [Field U]
    [Algebra L U] [Algebra.IsAlgebraic L U] : U →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift

set_option maxHeartbeats 2200000 in
lemma periodic_extension {Ω F : Type} [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω]
    [Field F] (b : Ω →+* F) (σ : Ω →+* Ω) :
    ∃ (E : Type) (_ : Field E) (v : F →+* E) (τ : E →+* E),
      (∀ z, τ (v (b z)) = v (b (σ z))) ∧ ∀ y, y ∈ periodicPts τ := by
  classical
  let _ : Algebra Ω F := b.toAlgebra
  have : CharZero F := by
    constructor
    intro i j hij
    apply Nat.cast_injective (R := Ω)
    exact b.injective (by simpa only [map_natCast] using hij)
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' Ω F
  let L := IntermediateField.adjoin Ω (Set.range x)
  let E := AlgebraicClosure L
  have : Algebra.IsAlgebraic L F := hx.isAlgebraic_field
  let v : F →ₐ[L] E := liftOverBase L F
  let P := MvPolynomial ι Ω
  let Q := FractionRing P
  let i : Q ≃ₐ[Ω] L := hx.1.aevalEquivField
  let j : Q →+* E := (algebraMap L E).comp i.toAlgHom.toRingHom
  let c : P →+* E := j.comp (algebraMap P Q)
  have hc : Injective c := j.injective.comp (IsFractionRing.injective P Q)
  let g : P →+* E := c.comp (MvPolynomial.map σ)
  have hg : Injective g := hc.comp (MvPolynomial.map_injective σ σ.injective)
  let u : Q →+* E := IsFractionRing.lift hg
  let r : L →+* E := u.comp i.symm.toAlgHom.toRingHom
  let r' : L →ₐ[ℚ] E := {r with commutes' := by intro q; simp}
  obtain ⟨t,ht⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (E := E) (L := L) (M := E) r'
  let τ := t.toRingHom
  have hj (a : Q) : τ (j a) = u a := by
    have h : τ (j a) = r (i a) := DFunLike.congr_fun ht (i a)
    exact h.trans (congrArg u (i.symm_apply_apply a))
  have he (p : P) : τ (c p) = c (MvPolynomial.map σ p) :=
    (hj (algebraMap P Q p)).trans (IsFractionRing.lift_algebraMap hg p)
  have hz (z : Ω) : c (MvPolynomial.C z) = v (b z) := by
    change algebraMap L E (i (algebraMap P Q (algebraMap Ω P z))) =
      v (algebraMap L F (algebraMap Ω L z))
    rw [← IsScalarTower.algebraMap_apply Ω P Q, i.commutes, v.commutes]
  have hs : Semiconj (fun z => v (b z)) σ τ := by
    intro z
    change v (b (σ z)) = τ (v (b z))
    rw [← hz, ← hz, he, MvPolynomial.map_C]
  have hσ : ∀ z : Ω, z ∈ periodicPts σ := by
    apply periodic_algebraic (L := ℚ) σ
    intro q
    apply mk_mem_periodicPts (n := 1) one_pos
    change σ (algebraMap ℚ Ω q) = algebraMap ℚ Ω q
    simp
  have hp (p : MvPolynomial ι Ω) : c p ∈ periodicPts τ := by
    induction p using MvPolynomial.induction_on with
    | C z =>
      rw [hz]
      obtain ⟨n,hn,hn'⟩ := mem_periodicPts.mp (hσ z)
      exact mk_mem_periodicPts hn (hn'.map hs)
    | add p q hp hq =>
      obtain ⟨m,hm,hm'⟩ := mem_periodicPts.mp hp
      obtain ⟨n,hn,hn'⟩ := mem_periodicPts.mp hq
      rw [map_add]
      refine mk_mem_periodicPts (Nat.mul_pos hm hn) ?_
      change (τ^(m*n)) (c p + c q) = c p + c q
      rw [map_add,show (τ^(m*n)) (c p) = c p from hm'.mul_const n,
        show (τ^(m*n)) (c q) = c q from hn'.const_mul m]
    | mul_X p k hp =>
      obtain ⟨m,hm,hm'⟩ := mem_periodicPts.mp hp
      have hX : τ (c (MvPolynomial.X k)) = c (MvPolynomial.X k) := by
        rw [he,MvPolynomial.map_X]
      rw [map_mul]
      refine mk_mem_periodicPts hm ?_
      change (τ^m) (c p * c (MvPolynomial.X k)) = c p * c (MvPolynomial.X k)
      rw [map_mul,show (τ^m) (c p) = c p from hm',
        show (τ^m) (c (MvPolynomial.X k)) = c (MvPolynomial.X k) from iterate_fixed hX m]
  refine ⟨E,inferInstance,v.toRingHom,τ,fun z => (hs z).symm,periodic_algebraic (L := L) τ ?_⟩
  intro z
  obtain ⟨a,rfl⟩ := i.surjective z
  change j a ∈ periodicPts τ
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective P a
  rw [map_div₀]
  obtain ⟨m,hm,hm'⟩ := mem_periodicPts.mp (hp p)
  obtain ⟨n,hn,hn'⟩ := mem_periodicPts.mp (hp q)
  refine mk_mem_periodicPts (Nat.mul_pos hm hn) ?_
  change (τ^(m*n)) (c p / c q) = c p / c q
  rw [map_div₀,show (τ^(m*n)) (c p) = c p from hm'.mul_const n,
    show (τ^(m*n)) (c q) = c q from hn'.const_mul m]

end EIDLocalSeparated

open CategoryTheory AlgebraicGeometry Function

namespace EIDLocalSeparated

variable {K E F : Type} [Field K] [Field E] [Field F]

lemma periodic_hom {A : Type} [CommRing A] [Algebra K A] [hft : Algebra.FiniteType K A]
    (τ : E →+* E) (ht : ∀ a, a ∈ periodicPts τ)
    (α : A →+* E) (hk : ∀ k : K, τ (α (algebraMap K A k)) = α (algebraMap K A k)) :
    ∃ n : ℕ, 0 < n ∧ (τ ^ n).comp α = α := by
  obtain ⟨s,hs⟩ := hft.out
  obtain ⟨n,hn,hg⟩ := common_period τ α (fun a => ht _) s
  let _ : Algebra K E := (α.comp (algebraMap K A)).toAlgebra
  let a : A →ₐ[K] E := { α with commutes' := fun _ => rfl }
  let b : A →ₐ[K] E := { (τ ^ n).comp α with
    commutes' := fun k => iterate_fixed (hk k) n }
  have hab : b = a := AlgHom.ext_of_adjoin_eq_top hs (fun i hi => hg i hi)
  exact ⟨n,hn,congrArg AlgHom.toRingHom hab⟩

set_option maxHeartbeats 1400000 in
lemma point_periodic (k : CommRingCat.of K ⟶ CommRingCat.of E)
    (X : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType X.hom]
    (τ : E →+* E) (ht : ∀ a, a ∈ periodicPts τ)
    (t : Over.mk (Spec.map k) ⟶ Over.mk (Spec.map k))
    (hte : t.left = Spec.map (CommRingCat.ofHom τ))
    (y : Over.mk (Spec.map k) ⟶ X) :
    y ∈ periodicPts (fun z : Over.mk (Spec.map k) ⟶ X => t ≫ z) := by
  classical
  let pt := Classical.arbitrary (Spec (CommRingCat.of E))
  let V := X.left.affineOpenCover
  let A := V.X (V.idx (y.left pt))
  let j : Spec A ⟶ X.left := V.f (V.idx (y.left pt))
  have _ : IsOpenImmersion j := by unfold j; infer_instance
  have hj : Set.range y.left ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    have uniq : ∀ a b : Spec (CommRingCat.of E), a = b := fun _ _ => Subsingleton.elim _ _
    rw [uniq x pt]
    exact V.covers _
  let α := Spec.preimage (IsOpenImmersion.lift j y.left hj)
  have hα : Spec.map α ≫ j = y.left := by rw [Spec.map_preimage,IsOpenImmersion.lift_fac]
  obtain ⟨s,hs⟩ := Spec.map_surjective (j ≫ X.hom)
  let _ : Algebra K A := s.hom.toAlgebra
  have _ : Algebra.FiniteType K A := by
    change s.hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := s)).mp
    rw [hs]
    infer_instance
  have hh : s ≫ α = k := by
    rw [← Spec.map_inj, Spec.map_comp, hs, ← Category.assoc,hα]
    exact Over.w y
  have hfix : k ≫ CommRingCat.ofHom τ = k := by
    rw [← Spec.map_inj, Spec.map_comp, ← hte]
    exact Over.w t
  have hbase (a : K) : τ (α.hom (algebraMap K A a)) = α.hom (algebraMap K A a) := by
    have he : α.hom (algebraMap K A a) = k a :=
      congrArg (fun m : CommRingCat.of K ⟶ CommRingCat.of E => m a) hh
    rw [he]
    exact congrArg (fun m : CommRingCat.of K ⟶ CommRingCat.of E => m a) hfix
  obtain ⟨n,hn,hfix'⟩ := periodic_hom τ ht α.hom hbase
  let T := fun z : Over.mk (Spec.map k) ⟶ X => t ≫ z
  have hstep (r : ℕ) :
      (T^[r] y).left = Spec.map (CommRingCat.ofHom ((τ^r).comp α.hom)) ≫ j := by
    induction r with
    | zero =>
      rw [iterate_zero_apply,pow_zero]
      exact hα.symm
    | succ r ih =>
      rw [iterate_succ_apply']
      change t.left ≫ (T^[r] y).left = _
      rw [hte,ih,← Spec.map_comp_assoc,pow_succ']
      rfl
  refine mk_mem_periodicPts hn (Over.OverMorphism.ext ?_)
  change (T^[n] y).left = y.left
  rw [hstep,hfix']
  exact hα

abbrev Test (R : Type) [Field R] := Over (Spec (CommRingCat.of R))

set_option maxHeartbeats 1800000 in
lemma natural_points_periodic (X q : Test K) [LocallyOfFiniteType X.hom]
    (f : ∀ T : Test K, (T ⟶ q) → (T ⟶ X) → (T ⟶ X))
    (hf : ∀ (T U : Test K) (u : T ⟶ U) (p : U ⟶ q) (x : U ⟶ X),
      u ≫ f U p x = f T (u ≫ p) (u ≫ x))
    (h : q ⟶ q) (k : CommRingCat.of K ⟶ CommRingCat.of F)
    (v : CommRingCat.of F ⟶ CommRingCat.of E)
    (τ : E →+* E) (ht : ∀ a, a ∈ periodicPts τ)
    (a : Over.mk (Spec.map k) ⟶ q)
    (hs : Spec.map (CommRingCat.ofHom τ) ≫ Spec.map v ≫ a.left =
      Spec.map v ≫ a.left ≫ h.left)
    (y : Over.mk (Spec.map k) ⟶ X) :
    ∃ (b : ℕ → (Over.mk (Spec.map k) ⟶ q)) (r : ℕ), b 0 = a ∧ 0 < r ∧
      (∀ n, b (n+1) = b n ≫ h) ∧
      ∀ n, f _ (b (n+r)) y = f _ (b n) y := by
  classical
  let U := Over.mk (Spec.map k)
  let V := Over.mk (Spec.map (k ≫ v))
  let i : V ⟶ U := Over.homMk (Spec.map v) (Spec.map_comp k v).symm
  have _ : AlgebraicGeometry.Surjective (Spec.map v) := by
    apply (surjective_iff _).mpr
    intro x
    exact ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩
  have _ : Epi (Spec.map v) := Flat.epi_of_flat_of_surjective _
  have _ : Epi i.left := inferInstanceAs (Epi (Spec.map v))
  have _ : Epi i := Over.epi_of_epi_left i
  let w := Spec.map (CommRingCat.ofHom τ)
  have hw : w ≫ V.hom = V.hom := by
    have he : w ≫ i.left ≫ a.left = i.left ≫ a.left ≫ h.left := hs
    have e := congrArg (fun z : V.left ⟶ q.left => z ≫ q.hom) he
    have e' : w ≫ i.left ≫ U.hom = i.left ≫ U.hom := by
      simpa only [Category.assoc,Over.w h,Over.w a] using e
    rw [Over.w i] at e'
    exact e'
  let t : V ⟶ V := Over.homMk w hw
  let b : ℕ → (U ⟶ q) := Nat.rec (motive := fun _ => U ⟶ q) a (fun _ p => p ≫ h)
  have hb (n : ℕ) : b (n+1) = b n ≫ h := rfl
  have hinc (n : ℕ) : t ≫ i ≫ b n = i ≫ b (n+1) := by
    induction n with
    | zero => exact Over.OverMorphism.ext hs
    | succ n ih =>
      calc
        _ = (t ≫ i ≫ b n) ≫ h := by rw [hb n,Category.assoc,Category.assoc]
        _ = _ := by rw [ih,hb (n+1),Category.assoc]
  let F' := fun (n : ℕ) (x : V ⟶ X) => f V (i ≫ b n) x
  have hs' (n : ℕ) (x : V ⟶ X) : t ≫ F' n x = F' (n+1) (t ≫ x) := by
    unfold F'
    rw [hf,hinc]
  obtain ⟨r,hr,hper⟩ := natural_period (fun z : V ⟶ X => t ≫ z)
    (point_periodic (k ≫ v) X τ ht t rfl) F' hs' (i ≫ y)
  refine ⟨b,r,rfl,hr,hb,fun n => (cancel_epi i).mp ?_⟩
  rw [hf,hf]
  exact hper n

end EIDLocalSeparated
