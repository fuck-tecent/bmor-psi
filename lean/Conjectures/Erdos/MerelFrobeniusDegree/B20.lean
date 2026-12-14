import Conjectures.Erdos.MerelFrobeniusDegree.B19
import Conjectures.Erdos.MerelFrobeniusDegree.S06
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Conjectures.Erdos.MerelFrobeniusDegree.B16
import Conjectures.Erdos.MerelFrobeniusDegree.B17
import Conjectures.Erdos.MerelFrobeniusDegree.B15
import Conjectures.Erdos.MerelFrobeniusDegree.B18
import Conjectures.Erdos.MerelFrobeniusDegree.B04
import Mathlib.AlgebraicGeometry.FunctionField

-- Polarization.SectionBaseLift
section

/-!
# Lifting and normalizing frames over an affine base

Frame ratios on a constant family are base units. This gives normalization
over an arbitrary algebra, and lifting across a quotient of a local algebra.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

variable {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

noncomputable def ringUnit (p : X ⟶ Spec (.of R)) (r : Rˣ) : UnitField X :=
  fun x => Units.map (X.presheaf.germ ⊤ x trivial).hom.toMonoidHom
    (Units.map p.appTop.hom.toMonoidHom
      (Units.map (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom r))

theorem ringUnit_val (p : X ⟶ Spec (.of R)) (r : Rˣ) (x : X) :
    (ringUnit p r x : X.presheaf.stalk x) = ringScalar p r x := rfl

theorem ringUnit_regular (p : X ⟶ Spec (.of R)) (r : Rˣ) (x : X) :
    UnitRegularAt (ringUnit p r) x :=
  ⟨⊤, trivial, Units.map p.appTop.hom.toMonoidHom
    (Units.map (Scheme.ΓSpecIso (.of R)).inv.hom.toMonoidHom r), fun _ _ => rfl⟩

private theorem frame_ratio_regular {L : GermLine X} {a b : UnitField X}
    (ha : IsFrame L a) (hb : IsFrame L b) (x : X) : UnitRegularAt (a / b) x := by
  have h := unit_regular_div (ha x) (hb x)
  rw [div_div_div_cancel_right] at h
  exact h

private theorem unit_section {a : UnitField X} (ha : ∀ x, UnitRegularAt a x) :
    IsSection 1 (fun x => (a x : X.presheaf.stalk x)) := by
  apply isSection_of_frame
  intro x
  change UnitRegularAt (a / 1) x
  rw [div_one]
  exact ha x

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) [Algebra K R] [Algebra K S]

theorem unitPull_ringUnit (φ : R →ₐ[K] S) (r : Rˣ) :
    unitPull (sectionBaseMap A φ) (ringUnit (sectionBaseSnd A R) r) =
      ringUnit (sectionBaseSnd A S) (Units.map φ.toRingHom.toMonoidHom r) := by
  funext x
  exact Units.ext (congrFun (coeffPull_ringScalar A φ r) x)

variable [IsProper A.hom] [PreconnectedSpace A.left] [AlgebraicGeometry.IsReduced A.left]
    (s : Spec (.of K) ⟶ A.left) (hs : s ≫ A.hom = 𝟙 _)

include hs

/-- A regular family of units on the base extension is a unit of the base algebra. -/
theorem section_base_unit_constant (a : UnitField (sectionBaseScheme A R))
    (ha : ∀ x, UnitRegularAt a x) :
    ∃ r : Rˣ, a = ringUnit (sectionBaseSnd A R) r := by
  obtain ⟨r, hr⟩ := section_base_constant A s hs R _ (unit_section ha)
  obtain ⟨t, ht⟩ := section_base_constant A s hs R _
    (unit_section (fun x => unit_regular_inv (ha x)))
  have h : r * t = 1 := by
    apply ringScalar_injective (sectionBaseSnd A R) (chartBaseSection R A.hom s hs)
      (chartBaseSection_snd R A.hom s hs)
    rw [map_mul, map_one, ← hr, ← ht]
    exact funext fun x => Units.mul_inv (a x)
  refine ⟨⟨r, t, h, (mul_comm _ _).trans h⟩, funext fun x => ?_⟩
  exact Units.ext (congrFun hr x)

/-- Any frame over a quotient lifts when the line is trivial over the local algebra. -/
theorem sectionBaseLift [IsLocalRing R] [Nontrivial S] (φ : R →ₐ[K] S)
    (hφ : Function.Surjective φ) (L : GermLine (sectionBaseScheme A R)) (hL : Trivial L)
    (a : UnitField (sectionBaseScheme A S)) (ha : IsFrame (linePull (sectionBaseMap A φ) L) a) :
    ∃ b : UnitField (sectionBaseScheme A R), IsFrame L b ∧ unitPull (sectionBaseMap A φ) b = a := by
  obtain ⟨b, hb⟩ := hL
  obtain ⟨t, ht⟩ := section_base_unit_constant A s hs _
    (frame_ratio_regular ha (isFrame_pull (sectionBaseMap A φ) hb))
  obtain ⟨r, hr⟩ := IsLocalRing.surjective_units_map_of_local_ringHom φ.toRingHom hφ
    (IsLocalHom.of_surjective _ hφ) t
  refine ⟨ringUnit (sectionBaseSnd A R) r * b, fun x => ?_, ?_⟩
  · rw [FrameAt, mul_div_assoc]
    exact unit_regular_mul (ringUnit_regular _ _ x) (hb x)
  · rw [map_mul, unitPull_ringUnit, hr, ← ht, div_mul_cancel]

variable (R : Type u) [CommRing R] [Algebra K R]
    (L : GermLine (sectionBaseScheme A R))

/-- A frame over the base point determines a frame globally, even for a nonreduced base. -/
theorem sectionBaseLift_unique (a b : UnitField (sectionBaseScheme A R)) (ha : IsFrame L a)
    (hb : IsFrame L b) (he : unitPull (chartBaseSection R A.hom s hs) a =
      unitPull (chartBaseSection R A.hom s hs) b) : a = b := by
  have h : unitPull (chartBaseSection R A.hom s hs) (a / b) = 1 := by
    rw [map_div, he, div_self']
  have hc := section_base_point_injective A s hs R _ _ (unit_section (frame_ratio_regular ha hb))
    (isSection_one _) (by
      funext x
      exact (congrArg Units.val (congrFun h x)).trans
        (map_one ((chartBaseSection R A.hom s hs).stalkMap x).hom).symm)
  exact div_eq_one.mp (funext fun x => Units.ext (congrFun hc x))

theorem sectionBaseLift_normalized (hL : Trivial L) (c : UnitField (Spec (.of R)))
    (hc : IsFrame (linePull (chartBaseSection R A.hom s hs) L) c) :
    ∃! b : UnitField (sectionBaseScheme A R),
      IsFrame L b ∧ unitPull (chartBaseSection R A.hom s hs) b = c := by
  obtain ⟨a, ha, he⟩ := normalize_along (sectionBaseSnd A R) (chartBaseSection R A.hom s hs)
    (chartBaseSection_snd R A.hom s hs) L hL c hc
  exact ⟨a, ⟨ha, he⟩, fun b hb => sectionBaseLift_unique A s hs R L b a hb.1 ha
    (hb.2.trans he.symm)⟩

end MerelFD.Polarization

end

-- Polarization.FormalFrames
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw IsLocalRing

universe u
noncomputable section
variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
    {R : Type u} [CommRing R] [Algebra K R] [IsLocalRing R]

abbrev thickMap (K R : Type u) [Field K] [CommRing R] [Algebra K R] [IsLocalRing R] (n : ℕ) :
    R →ₐ[K] infinitesimalRing R n :=
  Ideal.Quotient.mkₐ K (maximalIdeal R ^ (n + 1))

abbrev thickSlice (n : ℕ) : sectionBaseScheme A (infinitesimalRing R n) ⟶ sectionBaseScheme A R :=
  sectionBaseMap A (thickMap K R n)

abbrev thickStep (n : ℕ) :
    sectionBaseScheme A (infinitesimalRing R n) ⟶ sectionBaseScheme A (infinitesimalRing R (n+1)) :=
  sectionBaseMap A (infinitesimalStep K R n)

theorem thickStep_slice (n : ℕ) :
    thickStep A (R := R) n ≫ thickSlice A (n+1) = thickSlice A n := by
  rw [thickStep, thickSlice, sectionBaseMap_comp]
  rfl

theorem closedSlice_thick (π : R →ₐ[K] K) (n : ℕ) :
    closedSlice A (infinitesimalAug π n) ≫ thickSlice A n = closedSlice A π := by
  rw [thickSlice, closedSlice_map]
  rfl

def FormallyTrivial (L : GermLine (sectionBaseScheme A R)) : Prop :=
  ∀ n : ℕ, Trivial (linePull (thickSlice A n) L)

/-- Triviality at each order can be made compatible by lifting frame ratios
from the base rings. -/
theorem compatible_frames [PreconnectedSpace A.left] [IsProper A.hom]
    [AlgebraicGeometry.IsReduced A.left] (x : Spec (.of K) ⟶ A.left) (hx : x ≫ A.hom = 𝟙 _)
    (L : GermLine (sectionBaseScheme A R)) (h : FormallyTrivial A L) :
    ∃ b : ∀ n, UnitField (sectionBaseScheme A (infinitesimalRing R n)),
      (∀ n, IsFrame (linePull (thickSlice A n) L) (b n)) ∧
      ∀ n, unitPull (thickStep A n) (b (n+1)) = b n := by
  let T (n : ℕ) := {b : UnitField (sectionBaseScheme A (infinitesimalRing R n)) //
    IsFrame (linePull (thickSlice A n) L) b}
  have lift (n : ℕ) (b : T n) : ∃ c : T (n+1), unitPull (thickStep A n) c.val = b.val := by
    obtain ⟨c,hc,he⟩ := sectionBaseLift A x hx (infinitesimalStep K R n)
      (infinitesimalStep_surjective K R n) _ (h (n+1)) b.val (by
        rw [← linePull_comp, show sectionBaseMap A (infinitesimalStep K R n) ≫ thickSlice A (n+1) =
          thickSlice A n from thickStep_slice A n]
        exact b.property)
    exact ⟨⟨c,hc⟩,he⟩
  choose step hstep using lift
  obtain ⟨a,ha⟩ := h 0
  let b : ∀ n, T n := Nat.rec (motive := T) ⟨a,ha⟩ step
  exact ⟨fun n => (b n).val, fun n => (b n).property, fun n => hstep n (b n)⟩

end

end MerelFD.Polarization

end

-- Polarization.FormalCombinations
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable {ι : Type u} [Fintype ι] (M : GermLine A.left)
  (e : Module.Basis ι K (SectionSpace A M))

variable [IsLocalRing R] [PreconnectedSpace A.left] [IsProper A.hom] [AlgebraicGeometry.IsReduced A.left]
    (x : Spec (.of K) ⟶ A.left) (hx : x ≫ A.hom = 𝟙 _)
    (L : GermLine (sectionBaseScheme A R)) (a : Coeff (sectionBaseScheme A R))

include hx in
theorem formal_combinations (ha : IsSection (L⁻¹ * linePull (sectionBaseFst A R) M) a)
    (h : FormallyTrivial A L) (π : R →ₐ[K] K) (hne : coeffPull (closedSlice A π) a ≠ 0) :
    ∃ c : ∀ n, ι → infinitesimalRing R n,
      (∀ n i, infinitesimalStep K R n (c (n+1) i) = c n i) ∧
      (∀ n w, coeffPull (thickSlice A n) a w ∣ basisSum A M e (c n) w) ∧
      ∃ i, c 0 i ≠ 0 := by
  obtain ⟨b,hb,hstep⟩ := compatible_frames A x hx L h
  let u (n : ℕ) : Coeff (sectionBaseScheme A (infinitesimalRing R n)) := fun w => b n w
  have h₁ (n : ℕ) : IsSection (linePull (sectionBaseFst A (infinitesimalRing R n)) M)
      (u n * coeffPull (thickSlice A n) a) := by
    have h' := isSection_mul (isSection_of_frame (hb n)) (isSection_pull (thickSlice A n) ha)
    rw [map_mul, map_inv, mul_inv_cancel_left, ← linePull_comp, thickSlice,
      sectionBaseMap_fst] at h'
    exact h'
  choose c hc using fun n => section_base_span A M _ e _ (h₁ n)
  have he (n : ℕ) : basisSum A M e (c n) = u n * coeffPull (thickSlice A n) a := (hc n).symm
  refine ⟨c, ?_, fun n w => ?_, ?_⟩
  · intro n i
    have ht : coeffPull (thickStep A n) (u (n+1)) = u n :=
      funext fun w => congrArg Units.val (congrFun (hstep n) w)
    have hu : coeffPull (thickStep A n) (basisSum A M e (c (n+1))) =
        basisSum A M e (c n) := by
      rw [he, he]
      refine (map_mul (coeffPullHom (thickStep A n)) _ _).trans ?_
      exact congrArg₂ (· * ·) ht ((coeffPull_comp (thickStep A n) (thickSlice A (n+1)) a).symm.trans
        (congrArg (fun j => coeffPull j a) (thickStep_slice A n)))
    exact congrFun (section_base_change_unique A (infinitesimalStep K R n) M e _ _ hu) i
  · rw [he, Pi.mul_apply]
    exact dvd_mul_left _ _
  · by_contra! hz
    have ht : basisSum A M e (c 0) = 0 := by simp only [basisSum, hz, map_zero,
      zero_mul, Finset.sum_const_zero]
    rw [he] at ht
    have hk : coeffPull (thickSlice A 0) a = 0 := by
      funext w
      apply (b 0 w).mul_right_inj.mp
      exact (congrFun ht w).trans (mul_zero _).symm
    apply hne
    rw [← closedSlice_thick A π 0, coeffPull_comp, hk]
    exact map_zero (coeffPullHom _)

end

end MerelFD.Polarization

end

-- Polarization.CompleteDivisibility
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable {ι : Type u} [Fintype ι] (M : GermLine A.left)
  (e : Module.Basis ι K (SectionSpace A M))

open IsLocalRing
variable [IsLocalRing R] [IsNoetherianRing R]

abbrev completeMap (K R : Type u) [Field K] [CommRing R] [Algebra K R] [IsLocalRing R] :=
  IsScalarTower.toAlgHom K R (AdicCompletion (maximalIdeal R) R)

omit [IsNoetherianRing R] in
theorem completeMap_eval (n : ℕ) :
    (infinitesimalEval K R n).comp (completeMap K R) = thickMap K R n := by
  ext r
  exact infinitesimalEval_algebraMap K R n r

theorem complete_divisibility [IsProper A.hom]
    {N : GermLine (sectionBaseScheme A R)} {a : Coeff (sectionBaseScheme A R)} (ha : IsSection N a)
    (c : ∀ n, ι → infinitesimalRing R n)
    (hc : ∀ n i, infinitesimalStep K R n (c (n+1) i) = c n i)
    (hd : ∀ n w, coeffPull (thickSlice A n) a w ∣ basisSum A M e (c n) w)
    (i₀ : ι) (hi : c 0 i₀ ≠ 0) :
    ∃ d : ι → AdicCompletion (maximalIdeal R) R,
      (∀ w, coeffPull (sectionBaseMap A (completeMap K R)) a w ∣ basisSum A M e d w) ∧
      d i₀ ∉ (maximalIdeal R).map (algebraMap R _) := by
  let S := AdicCompletion (maximalIdeal R) R
  have : IsNoetherianRing S := completion_noetherian (maximalIdeal R)
  obtain ⟨d, he⟩ := exists_completion_coefficients K R c hc
  refine ⟨d, ?_, ?_⟩
  · refine proper_divisibility_of_ker (sectionBaseSnd A S)
      (isSection_pull (sectionBaseMap A (completeMap K R)) ha) (basisSum_section A M e d)
      (infinitesimalRing R) (fun n => (infinitesimalEval K R n).toRingHom)
      (infinitesimalEval_surjective K R) (infinitesimalEval_ker K R) ?_
    intro n
    apply baseCompare_divides A (infinitesimalEval K R n)
    intro w
    rw [← coeffPull_comp, sectionBaseMap_comp, completeMap_eval, basisSum_pull, funext (he n)]
    exact hd n w
  · intro hm
    have hker : RingHom.ker (infinitesimalEval K R 0) = maximalIdeal S :=
      (infinitesimalEval_ker K R 0).trans (pow_one _)
    have hk : d i₀ ∈ RingHom.ker (infinitesimalEval K R 0) := by
      rw [hker, AdicCompletion.maximalIdeal_eq_map]
      exact hm
    exact hi ((he 0 i₀).symm.trans hk)

end

end MerelFD.Polarization

end

-- Polarization.FormalDescent
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable {ι : Type u} [Fintype ι] (M : GermLine A.left)
  (e : Module.Basis ι K (SectionSpace A M))

open IsLocalRing
variable [IsLocalRing R] [IsNoetherianRing R]

theorem descend_formal_combinations [IsProper A.hom]
    {N : GermLine (sectionBaseScheme A R)} {a : Coeff (sectionBaseScheme A R)} (ha : IsSection N a)
    (c : ∀ n, ι → infinitesimalRing R n)
    (hc : ∀ n i, infinitesimalStep K R n (c (n+1) i) = c n i)
    (hd : ∀ n w, coeffPull (thickSlice A n) a w ∣ basisSum A M e (c n) w)
    (π : R →ₐ[K] K) (i₀ : ι) (hi : c 0 i₀ ≠ 0) :
    ∃ d : ι → R, (∀ w, a w ∣ basisSum A M e d w) ∧
      coeffPull (closedSlice A π) (basisSum A M e d) ≠ 0 := by
  have : CompactSpace (sectionBaseScheme A R) :=
    QuasiCompact.compactSpace_of_compactSpace (sectionBaseSnd A R)
  obtain ⟨b,hb,hb₀⟩ := complete_divisibility A M e ha c hc hd i₀ hi
  have hs (i : ι) : IsSection (linePull (sectionBaseFst A R) M)
      (coeffPull (sectionBaseFst A R) (e i).val) :=
    isSection_pull _ (e i).property
  obtain ⟨d,hd',hd₀⟩ := descend_section_divisibility (sectionBaseSnd A R) ha hs b
    (baseCompare_combination_divides A M e (completeMap K R) b a hb) i₀ (maximalIdeal R) hb₀
  refine ⟨d, hd', basisSum_special_nonzero A M e π d i₀ ?_⟩
  rw [← augmentation_ker π] at hd₀
  exact hd₀

end

end MerelFD.Polarization

end

-- Polarization.SectionDivide
section

/-!
# Division of sections on an integral scheme

Divisibility in every stalk gives a pointwise quotient. After choosing a
local representative at one point, the product identity holds throughout
its domain. Cancellation identifies it with the chosen quotient there.
-/

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory MerelFD.Seesaw

universe u

variable {X : Scheme.{u}} [IsIntegral X] {L : GermLine X} {a : Coeff X}

private theorem vanish_on_chart {U : X.Opens} (t : Γ(X, U)) (x : X)
    (ht : ∀ y, ∀ hy : y ∈ U, X.presheaf.germ U y hy t = ↑((L.val x y)⁻¹) * a y)
    {y : X} (hy : y ∈ U) (h : a y = 0) (z : X) (hz : z ∈ U) : a z = 0 := by
  have ht0 : t = 0 := by
    apply germ_injective_of_isIntegral X y hy
    rw [ht y hy, h, mul_zero, map_zero]
  apply ((L.val x z)⁻¹).mul_right_inj.mp
  rw [← ht z hz, ht0, map_zero, mul_zero]

/-- A nonzero section has nonzero germ at each point of an integral scheme. -/
theorem section_stalk_ne_zero (ha : IsSection L a) (ha0 : a ≠ 0) (x : X) : a x ≠ 0 := by
  intro h
  obtain ⟨U, hx, t, ht⟩ := ha x
  apply ha0
  funext y
  obtain ⟨V, hy, r, hr⟩ := ha y
  obtain ⟨z, hu, hv⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen ⟨x, hx⟩ ⟨y, hy⟩
  exact vanish_on_chart r y hr hv (vanish_on_chart t x ht hx h z hu) y hy

variable (L M : GermLine X) (a b : Coeff X)

/-- If a section of the line of homomorphisms divides the given section in
all stalks, the quotient is a section of the source line. -/
theorem section_divide (ha : IsSection (L⁻¹ * M) a) (hb : IsSection M b)
    (ha0 : a ≠ 0) (hd : ∀ w, a w ∣ b w) :
    ∃ c : Coeff X, IsSection L c ∧ a * c = b := by
  choose c hc using hd
  refine ⟨c, fun x => ?_, funext fun y => (hc y).symm⟩
  obtain ⟨U, hx, s, hs⟩ := ha x
  obtain ⟨V, hx', t, ht⟩ := hb x
  have he (y : X) (hy : y ∈ U) (hy' : y ∈ V) :
      X.presheaf.germ U y hy s * (↑((L.val x y)⁻¹) * c y) = X.presheaf.germ V y hy' t := by
    rw [hs y hy, ht y hy']
    change ↑(((L.val x y)⁻¹ * M.val x y)⁻¹) * a y * (↑((L.val x y)⁻¹) * c y) =
      ↑((M.val x y)⁻¹) * b y
    rw [mul_mul_mul_comm, ← Units.val_mul, ← mul_inv, mul_right_comm, inv_mul_cancel,
      one_mul, hc y]
  obtain ⟨W, hle, hw, w, hew⟩ := X.presheaf.exists_le_germ_eq
    ((↑((L.val x x)⁻¹) : X.presheaf.stalk x) * c x)
    (show x ∈ U ⊓ V from ⟨hx, hx'⟩)
  have hU : W ≤ U := hle.trans inf_le_left
  have hV : W ≤ V := hle.trans inf_le_right
  let i : W ⟶ U := homOfLE hU
  let j : W ⟶ V := homOfLE hV
  have hh : X.presheaf.map i.op s * w = X.presheaf.map j.op t := by
    apply germ_injective_of_isIntegral X x hw
    rw [map_mul, X.presheaf.germ_res_apply i, X.presheaf.germ_res_apply j, hew]
    exact he x hx hx'
  refine ⟨W, hw, w, fun y hy => ?_⟩
  have hn : X.presheaf.germ U y (hU hy) s ≠ 0 := by
    rw [hs y (hU hy)]
    exact mul_ne_zero (((L⁻¹ * M).val x y)⁻¹).ne_zero (section_stalk_ne_zero ha ha0 y)
  apply mul_left_cancel₀ hn
  rw [he y (hU hy) (hV hy)]
  have h := congrArg (X.presheaf.germ W y hy) hh
  rw [map_mul, X.presheaf.germ_res_apply i, X.presheaf.germ_res_apply j] at h
  exact h

theorem section_divide_nonzero (ha : IsSection (L⁻¹ * M) a) (hb : IsSection M b)
    (ha0 : a ≠ 0) (hd : ∀ w, a w ∣ b w) (hb0 : b ≠ 0) :
    ∃ c : Coeff X, IsSection L c ∧ a * c = b ∧ c ≠ 0 := by
  obtain ⟨c, hc, he⟩ := section_divide L M a b ha hb ha0 hd
  refine ⟨c, hc, he, fun h => hb0 ?_⟩
  rw [← he, h, mul_zero]

end MerelFD.Polarization

end
