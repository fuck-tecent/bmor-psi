import Conjectures.Erdos.MerelFrobeniusDegree.B16
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Conjectures.Erdos.MerelFrobeniusDegree.B04
import Conjectures.Erdos.MerelFrobeniusDegree.S06
import Mathlib.Tactic.Abel
import Conjectures.Erdos.MerelFrobeniusDegree.D09
import Conjectures.Erdos.MerelFrobeniusDegree.B05
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Filtration

-- Polarization.LocalThickeningNoetherian
section

namespace MerelFD.Polarization

open AdicCompletion

variable {P R : Type*} [CommRing P] [CommRing R]

private theorem exists_completion_surjection (I : Ideal P) (J : Ideal R)
    (hI : I.FG) (hJ : J.FG) (f : P →+* R) (hf : Function.Surjective f)
    (hIJ : I.map f = J) :
    ∃ g : AdicCompletion I P →+* AdicCompletion J R, Function.Surjective g := by
  have hmap (n : ℕ) : I ^ n ≤ (J ^ n).comap f := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hIJ]
  let q (n : ℕ) := Ideal.quotientMap (J ^ n) f (hmap n)
  let F (n : ℕ) := (q n).comp (evalₐ I n).toRingHom
  have hF {m n : ℕ} (hmn : m ≤ n) : (Ideal.Quotient.factorPow J hmn).comp (F n) = F m := by
    apply RingHom.ext
    intro x
    change Ideal.Quotient.factorPow J hmn (q n (evalₐ I n x)) = q m (evalₐ I m x)
    rw [← completion_factor_eval I hmn x]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    rw [← ha]
    rfl
  let g := liftRingHom J F hF
  have hg (a : P) : g (algebraMap P _ a) = algebraMap R _ (f a) := by
    apply ext_evalₐ
    intro n
    rw [show g = liftRingHom J F hF from rfl, evalₐ_liftRingHom]
    rfl
  let L := I.map (algebraMap P (AdicCompletion I P))
  have hL : L.map g = J.map (algebraMap R (AdicCompletion J R)) := by
    have hh : g.comp (algebraMap P _) = (algebraMap R _).comp f := RingHom.ext hg
    rw [show L = I.map (algebraMap P _) from rfl, Ideal.map_map, hh, ← Ideal.map_map, hIJ]
  have : IsAdicComplete L (AdicCompletion I P) := AdicCompletion.isAdicComplete_self _ hI
  have : IsAdicComplete (L.map g) (AdicCompletion J R) := by
    rw [hL]
    exact AdicCompletion.isAdicComplete_self _ hJ
  refine ⟨g, surjective_of_mk_map_comp_surjective (I := L) g ?_⟩
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (evalOneₐ J y)
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨algebraMap P _ a, ?_⟩
  rw [RingHom.comp_apply, hg, Ideal.Quotient.eq, hL, ← ker_evalOneₐ_eq_map J hJ,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  exact hb

theorem completion_noetherian [IsNoetherianRing R] (J : Ideal R) :
    IsNoetherianRing (AdicCompletion J R) := by
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp J.fg_of_isNoetherianRing
  let f := (MvPolynomial.aeval (R := R) a).toRingHom
  have hf : Function.Surjective f := by
    intro r
    exact ⟨MvPolynomial.C r, MvPolynomial.aeval_C a r⟩
  have hIJ : (MvPolynomial.idealOfVars (Fin n) R).map f = J := by
    have he : f ∘ MvPolynomial.X = a := funext fun i ↦ MvPolynomial.aeval_X (R := R) a i
    rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp, he]
    exact ha
  obtain ⟨g, hg⟩ := exists_completion_surjection _ _ (MvPolynomial.fg_idealOfVars _ _)
    J.fg_of_isNoetherianRing f hf hIJ
  have : IsNoetherianRing
      (AdicCompletion (MvPolynomial.idealOfVars (Fin n) R) (MvPolynomial (Fin n) R)) :=
    isNoetherianRing_of_ringEquiv (MvPowerSeries (Fin n) R)
      (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ g hg

end MerelFD.Polarization

end

-- Polarization.MixedLine
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw

universe u
noncomputable section

variable {S : Scheme.{u}} {A X Y : Over S} (G : PointLaw A) (L : GermLine A.left)

theorem precomp_add (v : Y ⟶ X) (a b : X ⟶ A) :
    let _ := G.group X
    let _ := G.group Y
    v ≫ (a + b) = v ≫ a + v ≫ b := G.natural Y X v a b

theorem precomp_zero (v : Y ⟶ X) :
    let _ := G.group X
    let _ := G.group Y
    v ≫ (0 : X ⟶ A) = 0 := by
  let _ := G.group X
  let _ := G.group Y
  let h : (X ⟶ A) →+ (Y ⟶ A) := AddMonoidHom.mk' (fun w => v ≫ w) (G.natural Y X v)
  exact map_zero h

/-- The normalized difference in two variables. -/
def linePair (a b : X ⟶ A) : GermLine X.left :=
  let _ := G.group X
  linePull (a + b).left L * linePull (0 : X ⟶ A).left L /
    (linePull a.left L * linePull b.left L)

/-- Failure of the normalized difference of a fixed translation to be additive. -/
def mixedLine (a b c : X ⟶ A) : GermLine X.left :=
  let _ := G.group X
  linePair G L (a + b) c / (linePair G L a c * linePair G L b c)

theorem linePair_pull (v : Y ⟶ X) (a b : X ⟶ A) :
    linePull v.left (linePair G L a b) = linePair G L (v ≫ a) (v ≫ b) := by
  let _ := G.group X
  let _ := G.group Y
  simp only [linePair, map_div, map_mul, ← linePull_comp, ← Over.comp_left,
    precomp_add G, precomp_zero G]

theorem mixedLine_pull (v : Y ⟶ X) (a b c : X ⟶ A) :
    linePull v.left (mixedLine G L a b c) = mixedLine G L (v ≫ a) (v ≫ b) (v ≫ c) := by
  let _ := G.group X
  let _ := G.group Y
  simp only [mixedLine, map_div, map_mul, linePair_pull, precomp_add G]

theorem mixedLine_first_zero (b c : X ⟶ A) :
    let _ := G.group X
    mixedLine G L 0 b c = 1 := by
  let _ := G.group X
  have h : linePair G L (0 : X ⟶ A) c = 1 := by
    unfold linePair
    dsimp only
    rw [zero_add, mul_comm, div_self']
  simp only [mixedLine, zero_add, h, one_mul, div_self']

theorem mixedLine_second_zero (a c : X ⟶ A) :
    let _ := G.group X
    mixedLine G L a 0 c = 1 := by
  let _ := G.group X
  simpa only [mixedLine, add_zero, zero_add, mul_comm] using mixedLine_first_zero G L a c

theorem mixedLine_last_zero (a b : X ⟶ A) :
    let _ := G.group X
    mixedLine G L a b 0 = 1 := by
  let _ := G.group X
  simp only [mixedLine, linePair, add_zero, div_self', one_mul]

theorem mixedLine_translate (a b c t : X ⟶ A) :
    let _ := G.group X
    mixedLine G L a b c =
      mixedLine G L a b (t + c) / mixedLine G L a (b + c) t * mixedLine G L a c t := by
  let _ := G.group X
  apply Additive.ofMul.injective
  simp only [mixedLine, linePair, add_assoc, add_comm t c, ofMul_div, ofMul_mul]
  abel

theorem trivial_mul {Z : Scheme.{u}} {D E : GermLine Z} (hD : Trivial D) (hE : Trivial E) :
    Trivial (D * E) := by
  rw [← div_inv_eq_mul]
  have h := trivial_div (trivial_one _) hE
  rw [one_div] at h
  exact trivial_div hD h

end

end MerelFD.Polarization

end

-- Polarization.MixedConstantLocal
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw

universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    (G : PointLaw A) (L : GermLine A.left) (x : A.left)

/-- Triviality of the mixed line when the third map factors through the local scheme at x. -/
def LocalMixed : Prop :=
  ∀ (T : Over (Spec (.of K))) (a b c : T ⟶ A),
    (∃ d : T.left ⟶ Spec (A.left.presheaf.stalk x), d ≫ A.left.fromSpecStalk x = c.left) →
    Trivial (mixedLine G L a b c)

/-- It suffices for a translate and its translating point to have local factorizations. -/
theorem local_mixed_of_translate (h : LocalMixed G L x)
    {T : Over (Spec (.of K))} (a b c t : T ⟶ A)
    (ht : ∃ d : T.left ⟶ Spec (A.left.presheaf.stalk x), d ≫ A.left.fromSpecStalk x = t.left)
    (htc : let _ := G.group T
           ∃ d : T.left ⟶ Spec (A.left.presheaf.stalk x),
             d ≫ A.left.fromSpecStalk x = (t + c).left) :
    Trivial (mixedLine G L a b c) := by
  let _ := G.group T
  rw [mixedLine_translate G L a b c t]
  exact trivial_mul (trivial_div (h T a b (t + c) htc) (h T a (b + c) t ht)) (h T a c t ht)

end MerelFD.Polarization

end

-- Polarization.PairOver
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection

universe u
noncomputable section

variable {S : Scheme.{u}} {X Y Z : Over S}

def pairFst (X Y : Over S) : parameterProduct X Y ⟶ X :=
  Over.homMk (pullback.fst X.hom Y.hom) rfl

def pairSnd (X Y : Over S) : parameterProduct X Y ⟶ Y :=
  Over.homMk (pullback.snd X.hom Y.hom) pullback.condition.symm

def pairOver (a : Z ⟶ X) (b : Z ⟶ Y) : Z ⟶ parameterProduct X Y :=
  Over.homMk (pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm)) (by
    change _ ≫ pullback.fst X.hom Y.hom ≫ X.hom = Z.hom
    rw [← Category.assoc, pullback.lift_fst, Over.w])

theorem pairOver_fst (a : Z ⟶ X) (b : Z ⟶ Y) : pairOver a b ≫ pairFst X Y = a :=
  Over.OverMorphism.ext (pullback.lift_fst ..)

theorem pairOver_snd (a : Z ⟶ X) (b : Z ⟶ Y) : pairOver a b ≫ pairSnd X Y = b :=
  Over.OverMorphism.ext (pullback.lift_snd ..)

theorem pairOver_fst_left (a : Z ⟶ X) (b : Z ⟶ Y) :
    (pairOver a b).left ≫ pullback.fst X.hom Y.hom = a.left :=
  pullback.lift_fst ..

theorem pairOver_snd_left (a : Z ⟶ X) (b : Z ⟶ Y) :
    (pairOver a b).left ≫ pullback.snd X.hom Y.hom = b.left :=
  pullback.lift_snd ..

theorem pairProper (X Y : Over S) [IsProper X.hom] [IsProper Y.hom] :
    IsProper (parameterProduct X Y).hom :=
  inferInstanceAs (IsProper (pullback.fst X.hom Y.hom ≫ X.hom))

end

end MerelFD.Polarization

end

-- Polarization.MixedFamily
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw

universe u
noncomputable section

variable {S : Scheme.{u}} {A X Y : Over S} (G : PointLaw A) (L : GermLine A.left)

/-- The identity section supplied by the functorial group law. -/
def origin (G : PointLaw A) : SectionPoint A := by
  let _ := G.group (Over.mk (𝟙 S))
  exact 0

theorem origin_pull (T : Over S) :
    let _ := G.group T
    toBase T ≫ origin G = 0 := precomp_zero G _

def pairRow (G : PointLaw A) : A ⟶ parameterProduct A A :=
  let _ := G.group A
  pairOver (𝟙 _) 0

def pairCol (G : PointLaw A) : A ⟶ parameterProduct A A :=
  let _ := G.group A
  pairOver 0 (𝟙 _)

theorem pairRow_snd : (pairRow G).left ≫ pullback.snd A.hom A.hom = A.hom ≫ (origin G).left := by
  let _ := G.group A
  exact (pairOver_snd_left (𝟙 A) (0 : A ⟶ A)).trans
    (congrArg (fun f : A ⟶ A => f.left) (origin_pull G A)).symm

theorem pairCol_fst : (pairCol G).left ≫ pullback.fst A.hom A.hom = A.hom ≫ (origin G).left := by
  let _ := G.group A
  exact (pairOver_fst_left (0 : A ⟶ A) (𝟙 A)).trans
    (congrArg (fun f : A ⟶ A => f.left) (origin_pull G A)).symm

def mixedFamily (z : Y ⟶ A) :
    GermLine (parameterProduct (parameterProduct A A) Y).left :=
  let p := pairFst (parameterProduct A A) Y
  mixedLine G L (p ≫ pairFst A A) (p ≫ pairSnd A A) (pairSnd _ Y ≫ z)

theorem mixedFamily_pull (z : Y ⟶ A) (v : X ⟶ parameterProduct (parameterProduct A A) Y) :
    linePull v.left (mixedFamily G L z) =
      mixedLine G L ((v ≫ pairFst _ _) ≫ pairFst A A) ((v ≫ pairFst _ _) ≫ pairSnd A A)
        ((v ≫ pairSnd _ _) ≫ z) := by
  rw [mixedFamily, mixedLine_pull, Category.assoc, Category.assoc, Category.assoc]

theorem mixedFamily_apply (z : Y ⟶ A) (h : Trivial (mixedFamily G L z))
    (a b : X ⟶ A) (w : X ⟶ Y) : Trivial (mixedLine G L a b (w ≫ z)) := by
  have ht := trivial_pull (pairOver (pairOver a b) w).left h
  rwa [mixedFamily_pull, pairOver_fst, pairOver_fst, pairOver_snd, pairOver_snd] at ht

end

end MerelFD.Polarization

end

-- Polarization.PointedLocal
section

/-!
# The augmented local ring at a rational point

The structure map on the local scheme is induced by germs of constants.
The rational point gives a retraction of that algebra map.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry

universe u

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) (s : Spec (.of K) ⟶ A.left)

noncomputable abbrev pointCenter : A.left := s (Classical.arbitrary (Spec (.of K)))

noncomputable abbrev pointRing : Type u := A.left.presheaf.stalk (pointCenter A s)

noncomputable abbrev pointAlgebra : Algebra K (pointRing A s) :=
  ((A.left.presheaf.germ ⊤ (pointCenter A s) trivial).hom.comp
    (A.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)).toAlgebra

theorem pointAlgebra_apply (k : K) :
    let _ := pointAlgebra A s
    algebraMap K (pointRing A s) k = sectionScalar A k (pointCenter A s) := rfl

theorem pointStructure :
    let _ := pointAlgebra A s
    A.left.fromSpecStalk (pointCenter A s) ≫ A.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K (pointRing A s))) := by
  let _ := pointAlgebra A s
  let q := (Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appTop
  have hq : A.left.toSpecΓ ≫ Spec.map q = A.hom := by
    unfold q
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  rw [← hq, ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
  rfl

private theorem point_map_exists :
    ∃ f : pointRing A s →+* K,
      Spec.map (CommRingCat.ofHom f) ≫ A.left.fromSpecStalk (pointCenter A s) = s := by
  unfold pointRing pointCenter
  rw [Subsingleton.elim (Classical.arbitrary (Spec (.of K))) (IsLocalRing.closedPoint K)]
  exact ⟨(Scheme.stalkClosedPointTo s).hom, Scheme.Spec_stalkClosedPointTo_fromSpecStalk s⟩

noncomputable def pointAug (hs : s ≫ A.hom = 𝟙 _) :
    let _ := pointAlgebra A s
    pointRing A s →ₐ[K] K := by
  let _ := pointAlgebra A s
  let f := Classical.choose (point_map_exists A s)
  have hf : Spec.map (CommRingCat.ofHom f) ≫ A.left.fromSpecStalk (pointCenter A s) = s :=
    Classical.choose_spec (point_map_exists A s)
  have he : CommRingCat.ofHom (algebraMap K (pointRing A s)) ≫ CommRingCat.ofHom f = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← pointStructure A s, ← Category.assoc, hf, hs, Spec.map_id]
  exact { f with
    commutes' := fun k => congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of K => g k) he }

theorem pointAug_spec (hs : s ≫ A.hom = 𝟙 _) :
    let _ := pointAlgebra A s
    Spec.map (CommRingCat.ofHom (pointAug A s hs).toRingHom) ≫
      A.left.fromSpecStalk (pointCenter A s) = s :=
  Classical.choose_spec (point_map_exists A s)

theorem pointRing_noetherian [LocallyOfFiniteType A.hom] : IsNoetherianRing (pointRing A s) := by
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  infer_instance

end MerelFD.Polarization

end

-- Polarization.ProperDivisibilityKrull
section

open IsLocalRing

namespace MerelFD.Polarization

theorem dvd_of_local_approximations {S : Type*} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    (a b : S) (h : ∀ n : ℕ, ∃ c : S, b - a * c ∈ maximalIdeal S ^ (n + 1)) : a ∣ b := by
  let I := Ideal.span {a}
  have ha : Ideal.Quotient.mk I a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))
  apply Ideal.mem_span_singleton.mp
  change b ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← Submodule.mem_bot (R := S)]
  rw [← (maximalIdeal S).iInf_pow_smul_eq_bot_of_isLocalRing (M := S ⧸ I)
    (maximalIdeal.isMaximal S).ne_top]
  rw [Submodule.mem_iInf]
  intro m
  cases m with
  | zero => simp
  | succ n =>
    obtain ⟨c, hc⟩ := h n
    have hm : (b - a * c) • (1 : S ⧸ I) ∈
        maximalIdeal S ^ (n + 1) • (⊤ : Submodule S (S ⧸ I)) :=
      Submodule.smul_mem_smul hc Submodule.mem_top
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_sub, map_mul, ha, zero_mul,
      sub_zero, mul_one] at hm
    exact hm

end MerelFD.Polarization

end

-- Polarization.ProperDivisibilityOpen
section

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

variable {Y : Scheme.{u}} {M N : GermLine Y} {a b : Coeff Y}

theorem isOpen_section_dvd (ha : IsSection M a) (hb : IsSection N b) :
    IsOpen {y : Y | a y ∣ b y} := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  obtain ⟨U, hxU, r, hr⟩ := ha x
  obtain ⟨V, hxV, s, hs⟩ := hb x
  have h : Y.presheaf.germ U x hxU r ∣ Y.presheaf.germ V x hxV s := by
    rw [hr x hxU, hs x hxV, Units.mul_left_dvd, Units.dvd_mul_left]
    exact hx
  obtain ⟨c, hc⟩ := h
  obtain ⟨W, hWU, hxW, t, ht⟩ := Y.presheaf.exists_le_germ_eq c hxU
  let i : W ⟶ U := homOfLE hWU
  let p := Y.presheaf.map i.op r * t
  have hp (y : Y) (hy : y ∈ W) : Y.presheaf.germ W y hy p =
      Y.presheaf.germ U y (hWU hy) r * Y.presheaf.germ W y hy t :=
    (map_mul (Y.presheaf.germ W y hy).hom _ _).trans
      (congrArg (· * Y.presheaf.germ W y hy t) (Y.presheaf.germ_res_apply i y hy r))
  have he : Y.presheaf.germ V x hxV s = Y.presheaf.germ W x hxW p := by
    rw [hp, ht, hc]
  obtain ⟨T, hxT, j, k, hT⟩ := Y.presheaf.germ_eq x hxV hxW s p he
  refine ⟨T, ?_, T.isOpen, hxT⟩
  intro y hy
  have h' : Y.presheaf.germ U y (hWU (k.le hy)) r ∣ Y.presheaf.germ V y (j.le hy) s := by
    refine ⟨Y.presheaf.germ W y (k.le hy) t, ?_⟩
    exact (Y.presheaf.germ_res_apply j y hy s).symm.trans
      ((congrArg (Y.presheaf.germ T y hy) hT).trans
        ((Y.presheaf.germ_res_apply k y hy p).trans (hp y (k.le hy))))
  rw [hr y _, hs y _, Units.mul_left_dvd, Units.dvd_mul_left] at h'
  exact h'

end MerelFD.Polarization

end
