import Mathlib
import Conjectures.Erdos.MerelSimpleFactors.Base

/- Adapted from the generic-point proof by andyblocker and goldbach-proofs
   contributors, Apache License 2.0, commit 8dbb0afa3.
   Source directory lean/Conjectures/Erdos/MerelPoincareRetraction.
   Use distinct namespaces here because two public modules both define
   the same transfer constructions. The source modules are listed below. -/

/- Conjectures.Erdos.MerelPoincareRetraction.D6 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm

noncomputable section

lemma lift_range {k : CommRingCat.{0}} {X U T : Over (Spec k)}
    (i : U ⟶ X) [IsOpenImmersion i.left] (x : T ⟶ X)
    (hr : Set.range x.left ⊆ Set.range i.left) : ∃ y : T ⟶ U, y ≫ i = x := by
  refine ⟨Over.homMk (IsOpenImmersion.lift i.left x.left hr) ?_,?_⟩
  · rw [← Over.w i,← Category.assoc,IsOpenImmersion.lift_fac,Over.w]
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X U Y : Over (Spec (CommRingCat.of k))} [IsIntegral X.left]
    {G : GroupLaw X} {H : GroupLaw Y} (hG : Pulls G) (d : Direction G)
    (i : U ⟶ X) [IsOpenImmersion i.left] (o : Origin H) (hH : Pulls H) (F : U ⟶ Y)
    {κ : CommRingCat.of k ⟶ X.left.functionField}

set_option maxHeartbeats 2300000 in
lemma coef_const [IsProper X.hom] [IsProper Y.hom]
    (hG : Pulls G) (hH : Pulls H) (x : aff κ ⟶ U) (hx : Generic (x ≫ i))
    (z : o.R) : ∃ a, κ a = coef d i o F hG hH x z := by
  let K := X.left.functionField
  apply closed_by_tests (K := K) κ.hom
  intro V hv
  let w := CommRingCat.ofHom (κ.hom.codRestrict V hv)
  have he : w ≫ ar V K = κ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  obtain ⟨y,hy⟩ := proper_lift (B := V) (K := K) he (x ≫ i)
  let a := y.left (IsLocalRing.closedPoint V)
  obtain ⟨W,hW,ha,hc⟩ := MsfMerelAffine.normal_neighborhood G hG a
  have _ : Nonempty W := ⟨⟨a,ha⟩⟩
  obtain ⟨u,j,hf,hj,hxj⟩ := generic_chart _ hx W hW
  have _ : IsOpenImmersion j.left := by rw [hj]; infer_instance
  have _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have _ : IsNoetherianRing Γ(X.left,W) := IsLocallyNoetherian.component_noetherian ⟨W,hW⟩
  have _ := functionField_isFractionRing_of_isAffineOpen X.left W hW
  have _ : IsDomain Γ(X.left,W) := IsIntegral.component_integral W
  obtain ⟨t,ht⟩ := coef_chart d i o F (A := Γ(X.left,W)) (K := K) hG hH x j hf hxj z
  have hr : Set.range y.left ⊆ Set.range j.left := by
    rw [hj,hW.range_fromSpec]
    rintro _ ⟨b,rfl⟩
    exact (IsLocalRing.specializes_closedPoint (R := V) b).mem_open
      (W.isOpen.preimage y.left.continuous) ha
  obtain ⟨l,hl⟩ := lift_range j y hr
  obtain ⟨g,hg,hgl⟩ := sc_exists l
  have hg' : g ≫ ar V K = X.left.germToFunctionField W := by
    rw [← Spec.map_inj,← cancel_mono j.left,Spec.map_comp]
    have hm : (sc (ar V K) he ≫ sc g hg) ≫ j = sc (X.left.germToFunctionField W) hf ≫ j := by
      rw [Category.assoc,hgl,hl,hy,hxj]
    exact congrArg (fun r => r.left) hm
  have ht' : (g t : K) = coef d i o F hG hH x z :=
    (congrArg (fun q : Γ(X.left,W) ⟶ K => q t) hg').trans ht
  rw [← ht']
  exact (g t).property

omit [IsAlgClosed k] [CharZero k] in
set_option maxHeartbeats 1500000 in
lemma coef_point (hG : Pulls G) (hH : Pulls H)
    (x : aff κ ⟶ U) (hx : Generic (x ≫ i)) (z : o.R)
    (a : k) (ha : κ a = coef d i o F hG hH x z)
    (p : aff (𝟙 (CommRingCat.of k)) ⟶ U) :
    a = coef d i o F hG hH p z := by
  let b := (p ≫ i).left (IsLocalRing.closedPoint k)
  have hb : b ∈ i.left.opensRange := ⟨p.left (IsLocalRing.closedPoint k),rfl⟩
  obtain ⟨W,hW,hw,hs⟩ := exists_isAffineOpen_mem_and_subset hb
  have _ : Nonempty W := ⟨⟨b,hw⟩⟩
  obtain ⟨u,j,hf,hj,hxj⟩ := generic_chart _ hx W hW
  have _ : IsOpenImmersion j.left := by rw [hj]; infer_instance
  have hj' : Set.range j.left ⊆ Set.range i.left := by rw [hj,hW.range_fromSpec]; exact hs
  obtain ⟨r,hr⟩ := lift_range i j hj'
  have _ : Mono i := Over.mono_of_mono_left i
  have hx' : sc (X.left.germToFunctionField W) hf ≫ r = x := by
    rw [← cancel_mono i,Category.assoc,hr,hxj]
  have hr' : u a = coef d i o F hG hH r z := by
    apply X.left.germToFunctionField_injective W
    rw [coef_map d i o F hG hH _ hf,hx',← ha]
    exact congrArg (fun e : CommRingCat.of k ⟶ X.left.functionField => e a) hf
  have hp : Set.range (p ≫ i).left ⊆ Set.range j.left := by
    rw [hj,hW.range_fromSpec]
    rintro _ ⟨t,rfl⟩
    have h : t = IsLocalRing.closedPoint k :=
      @Subsingleton.elim (PrimeSpectrum k) inferInstance _ _
    rw [h]
    exact hw
  obtain ⟨l,hl⟩ := lift_range j (p ≫ i) hp
  obtain ⟨g,hg,hgl⟩ := sc_exists l
  have hp' : sc g hg ≫ r = p := by rw [← cancel_mono i,Category.assoc,hr,hgl,hl]
  have ht : g (u a) = a := congrArg (fun q : CommRingCat.of k ⟶ CommRingCat.of k => q a) hg
  exact ht.symm.trans ((congrArg g hr').trans (by rw [coef_map d i o F hG hH _ hg,hp']))

set_option maxHeartbeats 1300000 in
lemma grad_const [IsProper X.hom] [IsProper Y.hom] (hG : Pulls G) (hH : Pulls H)
    (p q : aff (𝟙 (CommRingCat.of k)) ⟶ U) :
    grad d i H F hG p = grad d i H F hG q := by
  have _ : Nonempty U.left := ⟨p.left (IsLocalRing.closedPoint k)⟩
  obtain ⟨κ,w,hw⟩ := generic_exists (X := X)
  obtain ⟨x,rfl⟩ := generic_lift i w hw
  obtain ⟨o⟩ := origin_exists H
  apply o.coeff_ext hH _ _ (red_grad d i H hH F hG p) (red_grad d i H hH F hG q)
  intro z
  obtain ⟨a,ha⟩ := coef_const d i o F hG hH x hw z
  exact (coef_point d i o F hG hH x hw z a ha p).symm.trans
    (coef_point d i o F hG hH x hw z a ha q)

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.Smooth -/
section
open IsLocalRing KaehlerDifferential

namespace MsfMPTLocalSmoothReduced

variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

private lemma nat_unit (K : Type*) [Field K] [CharZero K] [Algebra K A]
    {j : ℕ} (hj : j ≠ 0) : IsUnit (j : A) := by
  simpa only [map_natCast] using
    ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hj : (j : K) ≠ 0)).map (algebraMap K A))

private lemma nil_derivative (d : Derivation K A A) {x : A} (hx : IsNilpotent x) :
    IsNilpotent (d x) := by
  obtain ⟨k,hk⟩ := hx
  suffices ∀ j : ℕ, x ^ k * d x ^ j = 0 → IsNilpotent (d x) by
    exact this 0 (by rw [hk,zero_mul])
  clear hk
  induction k with
  | zero =>
    intro j hj
    exact ⟨j,by simpa only [pow_zero,one_mul] using hj⟩
  | succ k ih =>
    intro j hj
    apply ih (1+j+j)
    have he := congrArg (fun y => d y * d x ^ j) hj
    simp only [map_zero,zero_mul,d.leibniz (x^(k+1)) (d x ^ j),d.leibniz_pow x (k+1),
      nsmul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
    apply (nat_unit K (A := A) (Nat.succ_ne_zero k)).mul_left_cancel
    rw [mul_zero]
    calc
      _ = (x^(k+1) * d (d x ^ j) + d x ^ j *
            ((↑(k+1 : ℕ) : A) * (x^k * d x))) * d x ^ j -
          x^(k+1) * d x ^ j * d (d x ^ j) := by simp only [pow_add,pow_one]; ring
      _ = 0 := by rw [he,hj,zero_mul,sub_zero]

omit [CharZero K] in
private lemma euler (I : Ideal A) (d : Derivation K A A)
    (h₀ : ∀ x, d x ∈ I) (h₁ : ∀ x ∈ I, d x - x ∈ I^2) :
    ∀ (n : ℕ) (x : A), x ∈ I ^ n → d x - (n : A) * x ∈ I ^ (n+1) := by
  intro n
  induction n with
  | zero =>
    intro x _
    simpa only [Nat.cast_zero,zero_mul,sub_zero,Nat.zero_add,pow_one] using h₀ x
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have hr : d (a*b) - (↑(n+1 : ℕ) : A)*(a*b) =
          (d a - (n : A)*a)*b + a*(d b - b) := by
        rw [d.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_add,Nat.cast_one]
        ring
      rw [hr]
      apply add_mem
      · rw [pow_succ I (n+1)]
        exact Ideal.mul_mem_mul (ih a ha) hb
      · rw [pow_add I n 2]
        exact Ideal.mul_mem_mul ha (h₁ b hb)
    · intro a b ha hb
      rw [map_add,mul_add,add_sub_add_comm]
      exact add_mem ha hb

lemma local_smooth_reduced (K : Type*) [Field K] [CharZero K] (A : Type*) [CommRing A]
    [Algebra K A] [IsNoetherianRing A] [IsLocalRing A]
    [Algebra.EssFiniteType K A] [Algebra.FormallySmooth K A] : IsReduced A := by
  classical
  have hs : Function.Surjective (algebraMap A (ResidueField A)) := residue_surjective
  have _ : Algebra.EssFiniteType K (ResidueField A) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom K A (ResidueField A)) hs
  have hsm : Algebra.FormallySmooth K (ResidueField A) := inferInstance
  obtain ⟨l,hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := K) hs).mp hsm
  let I := RingHom.ker (algebraMap A (ResidueField A))
  have hIm : I = maximalIdeal A := by
    change RingHom.ker (residue A) = _
    exact ker_residue
  let j := TensorProduct.mk A (ResidueField A) Ω[A⁄K] 1
  obtain ⟨t,ht⟩ := Module.projective_lifting_property I.toCotangent (l ∘ₗ j)
    I.toCotangent_surjective
  let d : Derivation K A A := (I.subtype ∘ₗ t).compDer (D K A)
  have hd (x : A) : d x ∈ I := (t (D K A x)).2
  have hd' (x : A) (hx : x ∈ I) : d x - x ∈ I ^ 2 := by
    change (↑(t (D K A x)) : A) - (↑(⟨x,hx⟩ : I) : A) ∈ I ^ 2
    rw [← I.toCotangent_eq]
    calc
      _ = (l ∘ₗ j) (D K A x) := DFunLike.congr_fun ht (D K A x)
      _ = _ := DFunLike.congr_fun hl (I.toCotangent ⟨x,hx⟩)
  have _ : Module.Free A Ω[A⁄K] := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis A Ω[A⁄K]
  have hdN {x : A} (hx : IsNilpotent x) (n : ℕ)
      (ih : ∀ y : A, IsNilpotent y → y ∈ I ^ n) : d x ∈ I ^ (n + 1) := by
    change (I.subtype ∘ₗ t) (D K A x) ∈ _
    rw [← b.linearCombination_repr (D K A x),Finsupp.linearCombination_apply,
      Finsupp.sum,map_sum,pow_succ]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,smul_eq_mul]
    exact Ideal.mul_mem_mul (ih _ (nil_derivative ((b.coord i).compDer (D K A)) hx)) (t (b i)).2
  have hN : ∀ (n : ℕ) (x : A), IsNilpotent x → x ∈ I ^ n := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [pow_zero,Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      intro x hx
      by_cases hn : n = 0
      · rw [hn,pow_one,hIm]
        apply (mem_maximalIdeal x).mpr
        intro hu
        obtain ⟨j,hj⟩ := hx
        have hu' := hu.pow j
        rw [hj] at hu'
        exact not_isUnit_zero hu'
      have hnx := sub_mem (hdN hx n ih) (euler I d hd hd' n x (ih x hx))
      rw [sub_sub_cancel] at hnx
      obtain ⟨a,ha⟩ := isUnit_iff_exists_inv'.mp (nat_unit K (A := A) hn)
      simpa only [← mul_assoc,ha,one_mul] using (I ^ (n+1)).mul_mem_left a hnx
  constructor
  intro x hx
  apply IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal A) A) x
  intro n
  apply SModEq.zero.mpr
  rw [Ideal.smul_eq_mul,Ideal.mul_top,← hIm]
  exact hN n x hx

theorem smooth_reduced (K : Type*) [Field K] [CharZero K] (A : Type*) [CommRing A]
    [Algebra K A] [Algebra.Smooth K A] : IsReduced A := by
  have _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  apply isReduced_ofLocalizationMaximal A
  intro J hJ
  exact local_smooth_reduced K (Localization.AtPrime J)

end MsfMPTLocalSmoothReduced


namespace MsfMPTLocalGeometry

open AlgebraicGeometry CategoryTheory

variable {Ω : Type} [Field Ω]

lemma reduced_scheme [CharZero Ω] {P : Scheme.{0}}
    (p : P ⟶ Spec (CommRingCat.of Ω)) [Smooth p] : AlgebraicGeometry.IsReduced P := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover P P.affineOpenCover.openCover).mpr
  intro i
  let A := P.affineOpenCover.X i
  let j : Spec A ⟶ P := P.affineOpenCover.f i
  have _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (P.affineOpenCover.openCover.f i))
  obtain ⟨a,ha⟩ := Spec.map_surjective (j ≫ p)
  let _ : Algebra Ω A := a.hom.toAlgebra
  have _ : Algebra.Smooth Ω A := by
    change a.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth) (φ := a)).mp
    rw [ha]
    infer_instance
  exact (affine_isReduced_iff A).mpr (MsfMPTLocalSmoothReduced.smooth_reduced Ω A)

end MsfMPTLocalGeometry
end

/- Conjectures.Erdos.MerelPoincareRetraction.D8 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm

noncomputable section
variable {k A : CommRingCat.{0}} {X U Y : Over (Spec k)}

def drop (u : k ⟶ A) : aff (du u) ⟶ aff (du u) := lift₀ u ≫ red u

def Preserves (G : GroupLaw X) (H : GroupLaw Y) (i : U ⟶ X) (F : U ⟶ Y)
    (u : k ⟶ A) : Prop :=
  let _ := G (aff (du u))
  let _ := H (aff (du u))
  ∀ a b : aff (du u) ⟶ U, drop u ≫ (a ≫ i - b ≫ i) = (a ≫ i - b ≫ i) →
    drop u ≫ (a ≫ F - b ≫ F) = (a ≫ F - b ≫ F)

lemma diff_vanish (G : GroupLaw X) (hG : Pulls G)
    (a : aff (du (𝟙 k)) ⟶ X) :
    let _ := G (aff (du (𝟙 k)))
    let _ := G (aff (𝟙 k))
    red (𝟙 k) ≫ (a - (drop (𝟙 k) ≫ a)) = 0 := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  dsimp only
  unfold drop
  rw [pre_sub G hG,← Category.assoc _ (lift₀ _ ≫ _),← Category.assoc,red_lift,Category.id_comp,
    sub_self]

lemma gradient_repr {G : GroupLaw X} (hG : Pulls G)
    (i : U ⟶ X) [IsOpenImmersion i.left] (H : GroupLaw Y)
    (F : U ⟶ Y) (d : Direction G) (a : aff (du (𝟙 k)) ⟶ U)
    (hd : let _ := G (aff (du (𝟙 k))); d.v = (a ≫ i) - (drop (𝟙 k) ≫ a ≫ i)) :
    let _ := H (aff (du (𝟙 k)))
    grad d i H F hG (red (𝟙 k) ≫ a) = (a ≫ F) - (drop (𝟙 k) ≫ a ≫ F) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ := H (aff (du (𝟙 k)))
  have _ : Mono i := Over.mono_of_mono_left i
  have hbase : baseD (𝟙 k) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (mapD (𝟙 k)) = 𝟙 (Spec (D k))
    rw [show mapD (𝟙 k) = 𝟙 (D k) from CommRingCat.hom_ext
      (RingHom.ext fun _ => TrivSqZeroExt.ext rfl rfl),Spec.map_id]
  have h : shifted d i hG (red (𝟙 k) ≫ a) = a := by
    rw [← cancel_mono i,shifted_spec]
    unfold shift
    rw [hbase,Category.id_comp,hd]
    unfold drop
    simp only [Category.assoc]
    abel
  unfold grad drop
  rw [h,Category.assoc,Category.assoc]

lemma swap_eq {A : Type} [AddCommGroup A] {a b c d : A}
    (h : a - b = c - d) : a - c = b - d := by
  calc
    _ = (a - b) - (c - b) := by abel
    _ = _ := by rw [h]; abel

lemma integral_group {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    {Z : Over (Spec (CommRingCat.of L))} [IsProper Z.hom] [Smooth Z.hom]
    [GeometricallyConnected Z.hom] (J : GroupLaw Z) (hJ : Pulls J) :
    IsIntegral Z.left := by
  have _ : ConnectedSpace Z.left := GeometricallyConnected.connectedSpace_of_subsingleton Z.hom
  have _ : IrreducibleSpace Z.left := MsfMerelAffine.irreducible J hJ
  have _ := MsfMPTLocalGeometry.reduced_scheme Z.hom
  exact isIntegral_of_irreducibleSpace_of_isReduced _

set_option maxHeartbeats 1500000 in
lemma preserves_closed {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    {Z V W : Over (Spec (CommRingCat.of L))} [IsProper Z.hom] [Smooth Z.hom]
    [GeometricallyConnected Z.hom] [IsProper W.hom] (J : GroupLaw Z) (hJ : Pulls J)
    (P : GroupLaw W) (hP : Pulls P) (j : V ⟶ Z) [IsOpenImmersion j.left] (T : V ⟶ W) :
    Preserves J P j T (𝟙 (CommRingCat.of L)) := by
  have _ := integral_group J hJ
  let u := 𝟙 (CommRingCat.of L)
  let _ : ∀ R, AddCommGroup (R ⟶ Z) := J
  let _ : ∀ R, AddCommGroup (R ⟶ W) := P
  intro a b h
  let d : Direction J := ⟨(a ≫ j) - (drop u ≫ a ≫ j),diff_vanish J hJ (a ≫ j)⟩
  have hd : d.v = (b ≫ j) - (drop u ≫ b ≫ j) := by
    rw [pre_sub J hJ] at h
    change (a ≫ j) - (drop u ≫ a ≫ j) = _
    exact swap_eq h.symm
  have hr := grad_const d j T hJ hP (red u ≫ a) (red u ≫ b)
  rw [gradient_repr hJ j P T d a rfl,gradient_repr hJ j P T d b hd] at hr
  rw [pre_sub P hP]
  exact (swap_eq hr).symm

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.T6 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

open IsLocalRing

variable {k E : Type} [Field k] [Field E] {X : Over (Spec (CommRingCat.of k))}

lemma integral_all [CharZero k] [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom] (G : GroupLaw X) (hG : Pulls G) :
    IsIntegral X.left := by
  let L := AlgebraicClosure k
  let a := Spec.map (ar k L)
  have _ : Surjective a := by
    rw [surjective_iff]
    intro y
    exact ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩
  have _ : IsIntegral (pullback X.hom a) :=
    integral_group (Z := BC.base X a) _ (BC.pulls a G hG)
  have _ : IrreducibleSpace X.left :=
    (pullback.fst X.hom a).surjective.irreducibleSpace (pullback.fst X.hom a).continuous
  have _ := MsfMPTLocalGeometry.reduced_scheme X.hom
  exact isIntegral_of_irreducibleSpace_of_isReduced _


variable {Y : Over (Spec (CommRingCat.of k))}
    {K L : Type} [Field K] [Field L]
    {κ : CommRingCat.of k ⟶ CommRingCat.of K}

structure Frame (G : GroupLaw X) (i : Y ⟶ X) (x : aff κ ⟶ X)
    (δ : CommRingCat.of k ⟶ CommRingCat.of L) [IsIntegral (Fiber Y δ).left]
    (a : CommRingCat.of K ⟶ CommRingCat.of E) where
  ζ : aff δ ⟶ X
  v : CommRingCat.of L ⟶ CommRingCat.of E
  y : aff (δ ≫ v) ⟶ Y
  ha : κ ≫ a = δ ≫ v
  eq : let _ := G (aff (δ ≫ v))
       sc a ha ≫ x = sc v (u := δ) rfl ≫ ζ + y ≫ i
  joint : Together a v
  lift : ∀ {B : Type} [Field B] {w : CommRingCat.of k ⟶ CommRingCat.of B}
    (d : CommRingCat.of L ⟶ CommRingCat.of B) (hd : δ ≫ d = w)
    (z : aff w ⟶ Y),
      center (pair (sc d hd) z) = genericPoint (Fiber Y δ).left →
        ∃ (ρ : CommRingCat.of E ⟶ CommRingCat.of B) (hρ : (δ ≫ v) ≫ ρ = w),
          v ≫ ρ = d ∧ sc ρ hρ ≫ y = z

lemma frame_lift (δ : CommRingCat.of k ⟶ CommRingCat.of L) [IsIntegral (Fiber Y δ).left]
    {v : CommRingCat.of L ⟶ (Fiber Y δ).left.functionField}
    {p : aff (δ ≫ v) ⟶ Fiber Y δ} (hp : Generic p)
    (hs : p ≫ stem Y δ = sc v (u := δ) rfl)
    {B : Type} [Field B] {w : CommRingCat.of k ⟶ CommRingCat.of B}
    (d : CommRingCat.of L ⟶ CommRingCat.of B) (hd : δ ≫ d = w)
    (z : aff w ⟶ Y) (hz : center (pair (sc d hd) z) = genericPoint (Fiber Y δ).left) :
    ∃ (ρ : (Fiber Y δ).left.functionField ⟶ CommRingCat.of B) (hρ : (δ ≫ v) ≫ ρ = w),
      v ≫ ρ = d ∧ sc ρ hρ ≫ p ≫ coord Y δ = z := by
  obtain ⟨ρ,hρ,he⟩ := generic_factor hp _ hz
  refine ⟨ρ,hρ,?_,by rw [← Category.assoc,he,coord_pair]⟩
  have t := congrArg (fun q => q ≫ stem Y δ) he
  change (sc ρ hρ ≫ p) ≫ stem Y δ = pair (sc d hd) z ≫ stem Y δ at t
  rw [Category.assoc,hs,sc_comp,stem_pair] at t
  exact sc_ext _ _ _ _ t

variable [IsIntegral X.left]

lemma witness_generic (G : GroupLaw X) (hG : Pulls G) (i : Y ⟶ X)
    (z : X.left) (hz : z ∈ candidates G i)
    {δ : CommRingCat.of k ⟶ X.left.residueField z}
    [IsIntegral (Fiber Y δ).left]
    (ζ : aff δ ⟶ X) (hζ : ζ.left = X.left.fromSpecResidueField z) :
    let _ := G (Fiber Y δ)
    (stem Y δ ≫ ζ + coord Y δ ≫ i).left (genericPoint (Fiber Y δ).left) =
      genericPoint X.left := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  obtain ⟨E,_,w,x,y,hx,h⟩ := hz
  obtain ⟨d,hd⟩ := through_residue X.left z (x - y ≫ i).left h
  rw [← hζ] at hd
  have hδ : δ ≫ d = w := by
    rw [← Spec.map_inj,Spec.map_comp]
    change Spec.map d ≫ (aff δ).hom = (aff w).hom
    rw [← Over.w ζ,← Category.assoc,hd,Over.w]
  exact meets_generic (L := X.left.residueField z) G hG i ζ x y hx (sc d hδ) (Over.OverMorphism.ext hd)

set_option maxHeartbeats 2600000 in
lemma frame_exists [CharZero k] [IsProper X.hom] [IsProper Y.hom] [Smooth Y.hom]
    [GeometricallyConnected Y.hom] (G : GroupLaw X) (hG : Pulls G)
    (H : GroupLaw Y) (hH : Pulls H) (i : Y ⟶ X) [Mono i]
    {u : CommRingCat.of k ⟶ X.left.functionField} (x : aff u ⟶ X) (hx : Generic x) :
    ∃ (L : Type) (_fL : Field L) (E : Type) (_fE : Field E)
      (δ : CommRingCat.of k ⟶ CommRingCat.of L)
      (_hi : IsIntegral (Fiber Y δ).left)
      (a : X.left.functionField ⟶ CommRingCat.of E),
      a.hom.EssFiniteType ∧
      (let _ := a.hom.toAlgebra; Algebra.IsAlgebraic X.left.functionField E) ∧
      Nonempty (Frame (K := X.left.functionField) G i x δ a) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  obtain ⟨z,hz,hm⟩ := minimal_point G H i
  let L : Type := X.left.residueField z
  obtain ⟨δ,hδ⟩ := Spec.map_surjective (X.left.fromSpecResidueField z ≫ X.hom)
  let ζ : aff δ ⟶ X := Over.homMk (X.left.fromSpecResidueField z) hδ.symm
  have hcz : CharZero L := (RingHom.charZero_iff δ.hom.injective).mp inferInstance
  let W := Fiber Y δ
  have _ : IsIntegral W.left :=
    @integral_all L inferInstance (BC.base Y (Spec.map δ)) hcz inferInstance inferInstance
      inferInstance _ (BC.pulls _ H hH)
  obtain ⟨v,p,hp,hs,hv⟩ := stem_generic Y δ
  let y := p ≫ coord Y δ
  let q := stem Y δ ≫ ζ + coord Y δ ≫ i
  have hq : (p ≫ q).left (closedPoint W.left.functionField) = genericPoint X.left := by
    change q.left (p.left (closedPoint W.left.functionField)) = _
    rw [generic_center hp]
    exact witness_generic G hG i z hz ζ rfl
  obtain ⟨a,ha,he⟩ := generic_factor (E := W.left.functionField) hx (p ≫ q) hq
  unfold q at he
  rw [pre_add G hG,← Category.assoc p _ ζ,hs] at he
  have hj : Together (K := X.left.functionField) (D₀ := L) (E := W.left.functionField) a v := by
    intro A f g h₁ h₂
    exact joint_generic (K := X.left.functionField) (L := L) G hG i ζ x hp hs a ha he f g h₁ h₂
  refine ⟨L,inferInstance,W.left.functionField,inferInstance,δ,inferInstance,a,?_,?_,
    ⟨⟨ζ,v,y,ha,he,hj,fun d hd z' => frame_lift (L := L) δ hp hs d hd z'⟩⟩⟩
  · have hv' := ess_stalk (k := L) (X := BC.base Y (Spec.map δ))
      (genericPoint W.left) v hv
    apply RingHom.EssFiniteType.of_comp u.hom
    change (u ≫ a).hom.EssFiniteType
    rw [ha]
    exact (ess_residue (X := X) z δ hδ).comp hv'
  · apply algebraic_joint (K := X.left.functionField) (D₀ := L) (E := W.left.functionField) a v hj
    refine minimal_integral (K := X.left.functionField) (E := W.left.functionField) G hG i z hm x (generic_center hx) a ha v y ?_
    have e : sc a ha ≫ x - y ≫ i = sc v (u := δ) rfl ≫ ζ := by
      rw [he]
      unfold y
      rw [Category.assoc p,add_sub_cancel_right]
    exact congrArg (fun t => t.left) e

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.D10 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm

noncomputable section

lemma field_smooth (L K : Type) [Field L] [Field K] [Algebra L K] [CharZero L] :
    Algebra.FormallySmooth L K := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis L K
  let v : s → K := (↑)
  let A := Algebra.adjoin L (Set.range v)
  let B := IntermediateField.adjoin L (Set.range v)
  have hAB : A ≤ B.toSubalgebra := Algebra.adjoin_le
    fun _ h => IntermediateField.subset_adjoin _ _ h
  have ha : Algebra.IsAlgebraic A K := hs.isAlgebraic
  have hb : Algebra.IsAlgebraic B K := ⟨fun x =>
    IsAlgebraic.tower_top_of_subalgebra_le hAB (ha.isAlgebraic x)⟩
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

open Polynomial in
lemma function_smooth {k K : Type} [Field k] [Field K] [CharZero k] [Algebra k K]
    (z : K) (hz : Transcendental k z) :
    let _ := (Polynomial.aeval (R := k) z).toRingHom.toAlgebra
    Algebra.FormallySmooth k[X] K := by
  let f := (Polynomial.aeval (R := k) z).toRingHom
  let _ := f.toAlgebra
  have hi : Function.Injective f := transcendental_iff_injective.mp hz
  let L := FractionRing k[X]
  let _ : Algebra L K := (IsFractionRing.lift (K := L) hi).toAlgebra
  have _ : IsScalarTower k[X] L K :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hi x).symm
  have _ : Algebra.FormallySmooth k[X] L := .of_isLocalization (nonZeroDivisors _)
  have _ := field_smooth L K
  exact .comp k[X] L K

lemma fst_nil (R : CommRingCat.{0}) : IsNilpotent (RingHom.ker (fst R).hom) := by
  refine ⟨2,?_⟩
  apply (pow_two (RingHom.ker (fst R).hom)).trans
  change RingHom.ker (fst R).hom * RingHom.ker (fst R).hom = ⊥
  apply le_antisymm _ bot_le
  apply Ideal.mul_le.mpr
  intro x hx y hy
  have hr : (x : TrivSqZeroExt R R).fst = 0 := RingHom.mem_ker.mp hx
  have hs : (y : TrivSqZeroExt R R).fst = 0 := RingHom.mem_ker.mp hy
  change x * y = 0
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul,hr,zero_mul,TrivSqZeroExt.fst_zero]
  · change (x : TrivSqZeroExt R R).fst * (y : TrivSqZeroExt R R).snd +
        (x : TrivSqZeroExt R R).snd * (y : TrivSqZeroExt R R).fst = 0
    rw [hr,hs,mul_zero,zero_mul,add_zero]

open Polynomial in
set_option maxHeartbeats 1800000 in
lemma vary {k K : Type} [Field k] [Field K] [CharZero k]
    (u : CommRingCat.of k ⟶ CommRingCat.of K) (z : K)
    (hz : let _ := u.hom.toAlgebra; Transcendental k z) :
    ∃ a : Axis u, (a.τ z : TrivSqZeroExt K K).snd = 1 := by
  let _ := u.hom.toAlgebra
  let R := CommRingCat.of K
  let Z : TrivSqZeroExt K K := (z,1)
  let p := (Polynomial.aeval (R := k) z).toRingHom
  let q : k[X] →+* TrivSqZeroExt K K := Polynomial.eval₂RingHom (du u).hom Z
  have hx : (fst R).hom.comp q = p := by
    apply Polynomial.ringHom_ext
    · intro c
      change (fst R) (Polynomial.eval₂ (du u).hom Z (C c)) = Polynomial.aeval z (C c)
      rw [Polynomial.eval₂_C,Polynomial.aeval_C]
      rfl
    · change (fst R) (Polynomial.eval₂ (du u).hom Z X) = Polynomial.aeval z X
      rw [Polynomial.eval₂_X,Polynomial.aeval_X]
      rfl
  let _ := p.toAlgebra
  let _ := q.toAlgebra
  have _ : Algebra.FormallySmooth k[X] K := function_smooth z hz
  let m : TrivSqZeroExt K K →ₐ[k[X]] K :=
    ⟨(fst R).hom,fun x => DFunLike.congr_fun hx x⟩
  have hs : Function.Surjective m := fun b => ⟨inc R b,rfl⟩
  have hn : IsNilpotent (RingHom.ker m.toRingHom) := fst_nil R
  let r := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k[X] K) m hs hn
  have hr (x : k[X]) : r (Polynomial.aeval z x) = Polynomial.eval₂ (du u).hom Z x :=
    r.commutes x
  have hb : u ≫ CommRingCat.ofHom r = du u := by
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    have h := hr (C c)
    rw [Polynomial.aeval_C,Polynomial.eval₂_C] at h
    exact h
  have hp : CommRingCat.ofHom r ≫ fst R = 𝟙 R :=
    CommRingCat.hom_ext (RingHom.ext fun x =>
      Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k[X] K) m hs hn x)
  refine ⟨⟨CommRingCat.ofHom r,hb,hp⟩,?_⟩
  have h := hr X
  rw [Polynomial.aeval_X,Polynomial.eval₂_X] at h
  exact congrArg TrivSqZeroExt.snd h

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.Pair -/
section
namespace MsfMerelProjNorm.PB
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {S : Scheme.{0}} {X Y Z T : Over S} (r : X ⟶ Z) (p : Y ⟶ Z)

def obj : Over S := Over.mk (pullback.snd r.left p.left ≫ Y.hom)

def fst : obj r p ⟶ X := Over.homMk (pullback.fst r.left p.left) (by
  change pullback.fst r.left p.left ≫ X.hom = pullback.snd r.left p.left ≫ Y.hom
  rw [← Over.w r, ← Over.w p, ← Category.assoc,pullback.condition,Category.assoc])

def snd : obj r p ⟶ Y := Over.homMk (pullback.snd r.left p.left) rfl

lemma condition : fst r p ≫ r = snd r p ≫ p := Over.OverMorphism.ext pullback.condition

def lift (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ r = b ≫ p) : T ⟶ obj r p := by
  have h' : a.left ≫ r.left = b.left ≫ p.left := congrArg (fun k : T ⟶ Z => k.left) h
  exact Over.homMk (pullback.lift a.left b.left h') (by
    change pullback.lift a.left b.left h' ≫ pullback.snd r.left p.left ≫ Y.hom = T.hom
    rw [← Category.assoc,pullback.lift_snd,Over.w])

lemma lift_fst (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ r = b ≫ p) :
    lift r p a b h ≫ fst r p = a := Over.OverMorphism.ext (pullback.lift_fst ..)

lemma lift_snd (a : T ⟶ X) (b : T ⟶ Y) (h : a ≫ r = b ≫ p) :
    lift r p a b h ≫ snd r p = b := Over.OverMorphism.ext (pullback.lift_snd ..)

lemma ext {a b : T ⟶ obj r p} (ha : a ≫ fst r p = b ≫ fst r p)
    (hb : a ≫ snd r p = b ≫ snd r p) : a = b := by
  apply Over.OverMorphism.ext
  exact pullback.hom_ext (f := r.left) (g := p.left)
    (congrArg (fun k : T ⟶ X => k.left) ha) (congrArg (fun k : T ⟶ Y => k.left) hb)

def term (A : Over S) : A ⟶ Over.mk (𝟙 S) := Over.homMk A.hom (Category.comp_id _)

lemma term_comp (a : T ⟶ X) : a ≫ term X = term T := Over.OverMorphism.ext (Over.w a)

abbrev prod (A B : Over S) := obj (term A) (term B)
abbrev left (A B : Over S) := fst (term A) (term B)
abbrev right (A B : Over S) := snd (term A) (term B)

def pair (a : T ⟶ X) (b : T ⟶ Y) : T ⟶ prod X Y :=
  lift _ _ a b ((term_comp a).trans (term_comp b).symm)

lemma pair_left (a : T ⟶ X) (b : T ⟶ Y) : pair a b ≫ left X Y = a := lift_fst ..
lemma pair_right (a : T ⟶ X) (b : T ⟶ Y) : pair a b ≫ right X Y = b := lift_snd ..

end
end MsfMerelProjNorm.PB
end

/- Conjectures.Erdos.MerelPoincareRetraction.D11 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section
variable {k : Type} [Field k] {Z Y : Over (Spec (CommRingCat.of k))}

lemma field_epi {L : Type} [Field L] (u : CommRingCat.of k ⟶ CommRingCat.of L) :
    Epi (Spec.map u) := by
  have _ : Surjective (Spec.map u) := by
    rw [surjective_iff]
    intro y
    exact ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩
  exact Flat.epi_of_flat_of_surjective _

lemma generic_dom [IsIntegral Z.left] {u : CommRingCat.of k ⟶ Z.left.functionField}
    {x : aff u ⟶ Z} (hx : Generic x) : IsDominant x.left := by
  refine ⟨?_⟩
  intro y
  have hy := specializes_iff_mem_closure.mp (genericPoint_specializes y)
  refine closure_mono ?_ hy
  apply Set.singleton_subset_iff.mpr
  exact ⟨IsLocalRing.closedPoint Z.left.functionField,by
    unfold Generic at hx
    rw [hx,Scheme.fromSpecStalk_closedPoint]⟩

def Stationary (f : Z ⟶ Y) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (v : CommRingCat.of k ⟶ CommRingCat.of L) (p : aff (du v) ⟶ Z),
      drop v ≫ p ≫ f = p ≫ f

lemma coord_factor {K : Type} [Field K] (u : CommRingCat.of k ⟶ CommRingCat.of K)
    {R : CommRingCat.{0}} (p : R ⟶ CommRingCat.of K)
    (hp : ∀ x : R, ∃ a, u a = p x) : ∃ q : R ⟶ CommRingCat.of k, q ≫ u = p := by
  let e : k ≃+* u.hom.range := RingEquiv.ofBijective u.hom.rangeRestrict
    ⟨fun _ _ h => u.hom.injective (congrArg Subtype.val h),fun y => by
      obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩⟩
  let r := p.hom.codRestrict u.hom.range hp
  refine ⟨CommRingCat.ofHom (e.symm.toRingHom.comp r),?_⟩
  exact CommRingCat.hom_ext (RingHom.ext fun b => congrArg Subtype.val (e.apply_symm_apply (r b)))

set_option maxHeartbeats 1700000 in
lemma no_variation [CharZero k] {K : Type} [Field K]
    (u : CommRingCat.of k ⟶ CommRingCat.of K) (x : aff u ⟶ Z)
    (f : Z ⟶ Y) (hf : Stationary f) {R : CommRingCat.{0}}
    (j : Spec R ⟶ Y.left) [IsOpenImmersion j] (p : R ⟶ CommRingCat.of K)
    (hp : Spec.map p ≫ j = (x ≫ f).left) (z : R) :
    let _ := u.hom.toAlgebra; IsAlgebraic k (p z) := by
  let _ := u.hom.toAlgebra
  have _ : CharZero K := (RingHom.charZero_iff u.hom.injective).mp inferInstance
  by_contra h
  obtain ⟨a,ha⟩ := vary u (p z) h
  let L := AlgebraicClosure K
  let v := u ≫ ar K L
  let e := extD (ar K L) (u := u) rfl
  have hv : drop v ≫ e ≫ a.pt ≫ x ≫ f = e ≫ a.pt ≫ x ≫ f := by
    have H := hf L v (e ≫ a.pt ≫ x)
    simp only [Category.assoc] at H
    exact H
  have hdrop : drop v ≫ e ≫ a.pt = lift₀ v ≫ sc (ar K L) (u := u) rfl := by
    unfold drop e
    rw [Category.assoc,← Category.assoc (red v),red_ext,Category.assoc,Axis.red_pt,Category.comp_id]
  rw [← Category.assoc (drop v),← Category.assoc (drop v ≫ e),Category.assoc (drop v) e,
    hdrop] at hv
  have he : p ≫ ar K L ≫ inc (CommRingCat.of L) = p ≫ a.τ ≫ mapD (ar K L) := by
    rw [← Spec.map_inj,← cancel_mono j]
    simp only [Spec.map_comp,Category.assoc,hp]
    rw [Category.assoc] at hv
    exact congrArg (fun t => t.left) hv
  have ht := congrArg (fun q : R ⟶ D (CommRingCat.of L) =>
    (q z : TrivSqZeroExt L L).snd) he
  change (0 : L) = algebraMap K L (a.τ (p z) : TrivSqZeroExt K K).snd at ht
  rw [ha,map_one] at ht
  exact zero_ne_one ht

set_option maxHeartbeats 1400000 in
lemma point_constant [CharZero k] [IsAlgClosed k] {K : Type} [Field K]
    (u : CommRingCat.of k ⟶ CommRingCat.of K) (x : aff u ⟶ Z)
    (f : Z ⟶ Y) (hf : Stationary f) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y, PB.term (aff u) ≫ y = x ≫ f := by
  let C := Y.left.affineOpenCover
  let z := (x ≫ f).left (IsLocalRing.closedPoint K)
  let R := C.X (C.idx z)
  let j : Spec R ⟶ Y.left := C.f (C.idx z)
  have hj : IsOpenImmersion j := by unfold j; infer_instance
  have hr : Set.range (x ≫ f).left ⊆ Set.range j := by
    rintro _ ⟨b,rfl⟩
    have hb : b = IsLocalRing.closedPoint K :=
      @Subsingleton.elim (PrimeSpectrum K) inferInstance _ _
    rw [hb]
    exact C.covers z
  obtain ⟨p,hp⟩ := Spec.map_surjective (IsOpenImmersion.lift j (x ≫ f).left hr)
  have h : Spec.map p ≫ j = (x ≫ f).left := by rw [hp,IsOpenImmersion.lift_fac]
  let _ := u.hom.toAlgebra
  obtain ⟨q,hq⟩ := coord_factor u p (by
    intro a
    let T := integralClosure k K
    have ha : IsIntegral k (p a) := (show IsAlgebraic k (p a) from
      no_variation u x f hf j p h a).isIntegral
    obtain ⟨b,hb⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := T)).2
      (⟨_,ha⟩ : T)
    exact ⟨b,congrArg Subtype.val hb⟩)
  have hqp : Spec.map u ≫ Spec.map q ≫ j = (x ≫ f).left := by
    rw [← Category.assoc,← Spec.map_comp,hq,h]
  have _ := field_epi u
  refine ⟨Over.homMk (Spec.map q ≫ j) ?_,Over.OverMorphism.ext hqp⟩
  change (Spec.map q ≫ j) ≫ Y.hom = 𝟙 _
  rw [← cancel_epi (Spec.map u),← Category.assoc,hqp,Over.w,Category.comp_id]
  rfl

lemma stationary_const [CharZero k] [IsAlgClosed k] [IsIntegral Z.left] [IsSeparated Y.hom]
    (f : Z ⟶ Y) (hf : Stationary f) :
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y, PB.term Z ≫ y = f := by
  obtain ⟨u,x,hx⟩ := generic_exists (X := Z)
  obtain ⟨y,hy⟩ := point_constant (K := Z.left.functionField) u x f hf
  have _ := generic_dom hx
  refine ⟨y,Over.OverMorphism.ext ?_⟩
  apply ext_of_isDominant_of_isSeparated Y.hom
    ((Over.w _).trans (Over.w _).symm) x.left
  exact congrArg (fun q => q.left) (show x ≫ PB.term Z ≫ y = x ≫ f from
    by rw [← Category.assoc,PB.term_comp,hy])

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.T7 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

variable {K E Ω C : Type} [Field K] [Field E] [Field Ω] [Field C]

abbrev Emb (a : CommRingCat.of K ⟶ CommRingCat.of E)
    (s : CommRingCat.of K ⟶ CommRingCat.of Ω) :=
  {σ : CommRingCat.of E ⟶ CommRingCat.of Ω // a ≫ σ = s}

variable {a : CommRingCat.of K ⟶ CommRingCat.of E}
    {s : CommRingCat.of K ⟶ CommRingCat.of Ω}

lemma emb_finite [IsAlgClosed Ω]
    (ha : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (hf : a.hom.EssFiniteType) (s : CommRingCat.of K ⟶ CommRingCat.of Ω) :
    Finite (Emb a s) := by
  let _ := a.hom.toAlgebra
  let _ := s.hom.toAlgebra
  have _ : Algebra.IsAlgebraic K E := ha
  have _ : Algebra.EssFiniteType K E := hf
  have _ : Finite (E →ₐ[K] Ω) := finite_embeddings
  let c : Emb a s → E →ₐ[K] Ω := fun t =>
    ⟨t.val.hom, fun x => congrArg (fun f => f x) t.property⟩
  apply Finite.of_injective c
  intro f g h
  exact Subtype.ext (CommRingCat.hom_ext (congrArg AlgHom.toRingHom h))

lemma emb_lift [IsAlgClosed C]
    (hs : let _ := s.hom.toAlgebra; Algebra.IsAlgebraic K Ω)
    (h : CommRingCat.of K ⟶ CommRingCat.of C) :
    ∃ j : CommRingCat.of Ω ⟶ CommRingCat.of C, s ≫ j = h := by
  let _ := s.hom.toAlgebra
  let _ := h.hom.toAlgebra
  have _ : Algebra.IsAlgebraic K Ω := hs
  let j : Ω →ₐ[K] C := IsAlgClosed.lift
  exact ⟨CommRingCat.ofHom j.toRingHom, CommRingCat.hom_ext (RingHom.ext j.commutes)⟩

lemma emb_factor [IsAlgClosed Ω]
    (ha : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (j : CommRingCat.of Ω ⟶ CommRingCat.of C)
    (ρ : CommRingCat.of E ⟶ CommRingCat.of C) (hρ : a ≫ ρ = s ≫ j) :
    ∃ σ : Emb a s, σ.val ≫ j = ρ := by
  let _ := a.hom.toAlgebra
  let _ := s.hom.toAlgebra
  let _ := j.hom.toAlgebra
  let _ := (s ≫ j).hom.toAlgebra
  have _ : IsScalarTower K Ω C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsAlgebraic K E := ha
  let g : E →ₐ[K] C := ⟨ρ.hom,fun x => congrArg (fun f => f x) hρ⟩
  obtain ⟨q,hq⟩ := coord_factor j ρ (by
    intro x
    have hi : IsAlgebraic Ω (g x) :=
      IsAlgebraic.tower_top Ω (IsAlgebraic.algHom g (Algebra.IsAlgebraic.isAlgebraic x))
    obtain ⟨b,hb⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := Ω) (K := integralClosure Ω C)).2 (⟨g x,hi.isIntegral⟩ : integralClosure Ω C)
    exact ⟨b,congrArg Subtype.val hb⟩)
  have _ : Mono j := ConcreteCategory.mono_of_injective j j.hom.injective
  exact ⟨⟨q,by rw [← cancel_mono j,Category.assoc,hq,hρ]⟩,hq⟩

lemma emb_permutation [IsAlgClosed Ω] [Finite (Emb a s)]
    (ha : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (j : CommRingCat.of Ω ⟶ CommRingCat.of C)
    (ρ : Emb a s → (CommRingCat.of E ⟶ CommRingCat.of C))
    (hρ : ∀ σ, a ≫ ρ σ = s ≫ j)
    (hinj : Function.Injective ρ) :
    ∃ e : Equiv.Perm (Emb a s), ∀ σ, (e σ).val ≫ j = ρ σ := by
  choose f hf using fun σ => emb_factor ha j (ρ σ) (hρ σ)
  have hi : Function.Injective f := by
    intro x y he
    apply hinj
    rw [← hf x,← hf y,he]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.T8 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

variable {k K E Ω C : Type} [Field k] [Field K] [Field E] [Field Ω] [Field C]
    {Y : Over (Spec (CommRingCat.of k))}
    {κ : CommRingCat.of k ⟶ CommRingCat.of K}
    {u : CommRingCat.of k ⟶ CommRingCat.of E}
    {a : CommRingCat.of K ⟶ CommRingCat.of E}
    {s : CommRingCat.of K ⟶ CommRingCat.of Ω}

lemma galois_descend [CharZero K] [IsAlgClosed Ω]
    (hs : let _ := s.hom.toAlgebra; Algebra.IsAlgebraic K Ω)
    (p : aff (κ ≫ s) ⟶ Y)
    (hp : ∀ j : CommRingCat.of Ω ⟶ CommRingCat.of Ω,
      ∀ h : s ≫ j = s, sc j (u := κ ≫ s) (by rw [Category.assoc,h]) ≫ p = p) :
    ∃ r : aff κ ⟶ Y, sc s (u := κ) rfl ≫ r = p := by
  let _ := s.hom.toAlgebra
  have _ : IsAlgClosure K Ω := ⟨inferInstance,hs⟩
  let W := Y.left.affineOpenCover
  let z := center p
  let R := W.X (W.idx z)
  let i : Spec R ⟶ Y.left := W.f (W.idx z)
  have hi : IsOpenImmersion i := by unfold i; infer_instance
  have hr : Set.range p.left ⊆ Set.range i := by
    rintro _ ⟨b,rfl⟩
    have hb : b = IsLocalRing.closedPoint Ω :=
      @Subsingleton.elim (PrimeSpectrum Ω) inferInstance _ _
    rw [hb]
    exact W.covers z
  obtain ⟨t,ht⟩ := Spec.map_surjective (IsOpenImmersion.lift i p.left hr)
  have h : Spec.map t ≫ i = p.left := by rw [ht,IsOpenImmersion.lift_fac]
  obtain ⟨q,hq⟩ := coord_factor s t (by
    intro x
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (t x)).mpr
    intro e
    let j := CommRingCat.ofHom e.toAlgHom.toRingHom
    have hj : s ≫ j = s := CommRingCat.hom_ext (RingHom.ext e.commutes)
    have h₀ : Spec.map j ≫ p.left = p.left := congrArg (fun f => f.left) (hp j hj)
    have h₁ : t ≫ j = t := by
      rw [← Spec.map_inj,← cancel_mono i,Spec.map_comp,Category.assoc,h,h₀]
    exact congrArg (fun f => f x) h₁)
  have hqp : Spec.map s ≫ Spec.map q ≫ i = p.left := by
    rw [← Category.assoc,← Spec.map_comp,hq,h]
  have _ := field_epi s
  refine ⟨Over.homMk (Spec.map q ≫ i) ?_,Over.OverMorphism.ext hqp⟩
  change (Spec.map q ≫ i) ≫ Y.hom = Spec.map κ
  rw [← cancel_epi (Spec.map s),← Category.assoc,hqp,Over.w,← Spec.map_comp]
  rfl

lemma sum_move {I : Type} [Fintype I] {V W : Over (Spec (CommRingCat.of k))}
    (H : GroupLaw Y) (hH : Pulls H) (g : V ⟶ W) (z : I → (W ⟶ Y)) :
    let _ := H V
    let _ := H W
    g ≫ (∑ j, z j) = ∑ j, g ≫ z j := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  exact map_sum (pull H hH g) z Finset.univ

def conjugate (ha : κ ≫ a = u) (y : aff u ⟶ Y) (σ : Emb a s) :
    aff (κ ≫ s) ⟶ Y :=
  sc σ.val (u := u) (by rw [← ha,Category.assoc,σ.property]) ≫ y

lemma reindex [IsAlgClosed Ω] [Fintype (Emb a s)]
    (H : GroupLaw Y) (hH : Pulls H)
    (ha : κ ≫ a = u) (y : aff u ⟶ Y)
    (halg : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    {w : CommRingCat.of k ⟶ CommRingCat.of C}
    (j : CommRingCat.of Ω ⟶ CommRingCat.of C) (hj : (κ ≫ s) ≫ j = w)
    (ρ : Emb a s → (CommRingCat.of E ⟶ CommRingCat.of C))
    (hρ : ∀ σ, a ≫ ρ σ = s ≫ j)
    (hinj : Function.Injective ρ)
    (hbase : ∀ σ, u ≫ ρ σ = w) :
    let _ := H (aff w)
    let _ := H (aff (κ ≫ s))
    sc j hj ≫ (∑ σ : Emb a s, conjugate ha y σ) =
      ∑ σ : Emb a s, sc (ρ σ) (hbase σ) ≫ y := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  obtain ⟨e,he⟩ := emb_permutation halg j ρ hρ hinj
  dsimp only
  rw [sum_move H hH]
  refine (Equiv.sum_comp e (fun σ => sc j hj ≫ conjugate ha y σ)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro σ _
  unfold conjugate
  rw [← Category.assoc]
  refine congrArg (fun t => t ≫ y) (Over.OverMorphism.ext ?_)
  change Spec.map j ≫ Spec.map (e σ).val = Spec.map (ρ σ)
  rw [← Spec.map_comp,he]

lemma trace_descend [CharZero K] [IsAlgClosed Ω] [Fintype (Emb a s)]
    (H : GroupLaw Y) (hH : Pulls H)
    (ha : κ ≫ a = u) (y : aff u ⟶ Y)
    (halg : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (hs : let _ := s.hom.toAlgebra; Algebra.IsAlgebraic K Ω) :
    let _ := H (aff (κ ≫ s))
    ∃ r : aff κ ⟶ Y, sc s (u := κ) rfl ≫ r = ∑ σ : Emb a s, conjugate ha y σ := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  apply galois_descend hs
  intro j hj
  exact reindex H hH ha y halg j (by rw [Category.assoc,hj]) (fun σ => σ.val)
    (fun σ => σ.property.trans hj.symm) Subtype.val_injective
    (fun σ => by rw [← ha,Category.assoc,σ.property])

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.D9 -/
section
namespace MsfMerelDifferential.BC

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm

noncomputable section

variable {k L A : CommRingCat.{0}} {X U Y : Over (Spec k)}
variable (u : k ⟶ L) {w : L ⟶ A} {t : k ⟶ A} (h : u ≫ w = t)

set_option maxHeartbeats 4000000 in
def resIso (h : u ≫ w = t) : aff t ≅ res (Spec.map u) (aff w) where
  hom := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map w ≫ Spec.map u = Spec.map t
    rw [Category.id_comp,← Spec.map_comp,h])
  inv := Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ Spec.map t = Spec.map w ≫ Spec.map u
    rw [Category.id_comp,← Spec.map_comp,h])
  hom_inv_id := Over.OverMorphism.ext (Category.id_comp _)
  inv_hom_id := Over.OverMorphism.ext (Category.id_comp _)

def point (h : u ≫ w = t) (X : Over (Spec k)) :
    (aff w ⟶ base X (Spec.map u)) ≃ (aff t ⟶ X) :=
  (compEquiv X (Spec.map u) (aff w)).trans {
    toFun := fun x => (resIso u h).hom ≫ x
    invFun := fun x => (resIso u h).inv ≫ x
    left_inv := fun x => by dsimp only; rw [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
    right_inv := fun x => by dsimp only; rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp] }

lemma point_apply (h : u ≫ w = t) (x : aff w ⟶ base X (Spec.map u)) :
    point u h X x = (resIso u h).hom ≫ compEquiv X (Spec.map u) (aff w) x :=
  rfl

lemma point_linear (h : u ≫ w = t) (x : aff w ⟶ base U (Spec.map u)) (i : U ⟶ X) :
    point u h X (x ≫ act (Spec.map u) i) = point u h U x ≫ i := by
  rw [point_apply,act_app,point_apply,Category.assoc]

lemma point_sub (h : u ≫ w = t) (G : GroupLaw X) (hG : Pulls G)
    (x y : aff w ⟶ base X (Spec.map u)) :
    let _ := law X (Spec.map u) G (aff w)
    let _ := G (aff t)
    point u h X (x-y) = point u h X x - point u h X y := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ := law X (Spec.map u) G (aff w)
  have hxy : compEquiv X (Spec.map u) (aff w) (x-y) =
      compEquiv X (Spec.map u) (aff w) x - compEquiv X (Spec.map u) (aff w) y :=
    map_sub (addEquiv (Spec.map u) G (aff w)) x y
  dsimp only
  rw [point_apply u h (x-y),point_apply u h x,point_apply u h y,hxy,pre_sub G hG]

lemma dual_base (h : u ≫ w = t) : u ≫ du w = du t := by
  unfold du
  rw [← Category.assoc,h]

set_option maxHeartbeats 1500000 in
lemma point_drop (h : u ≫ w = t) (x : aff (du w) ⟶ base X (Spec.map u)) :
    point u (dual_base u h) X (drop w ≫ x) =
      drop t ≫ point u (dual_base u h) X x := by
  rw [point_apply,point_apply u _ x,natE,← Category.assoc,← Category.assoc]
  refine congrArg (fun c => c ≫ compEquiv X (Spec.map u) (aff (du w)) x)
    (Over.OverMorphism.ext ?_)
  change 𝟙 _ ≫ (Spec.map (inc A) ≫ Spec.map (fst A)) =
    (Spec.map (inc A) ≫ Spec.map (fst A)) ≫ 𝟙 _
  rw [Category.id_comp,Category.comp_id]

set_option maxHeartbeats 1500000 in
lemma preserves_iff (h : u ≫ w = t) (G : GroupLaw X) (hG : Pulls G)
    (H : GroupLaw Y) (hH : Pulls H) (i : U ⟶ X) (F : U ⟶ Y) :
    Preserves (law X (Spec.map u) G) (law Y (Spec.map u) H)
      (act (Spec.map u) i) (act (Spec.map u) F) w ↔ Preserves G H i F t := by
  let _ := G (aff (du t))
  let _ := H (aff (du t))
  let _ := law X (Spec.map u) G (aff (du w))
  let _ := law Y (Spec.map u) H (aff (du w))
  have e {Z : Over (Spec k)} (J : GroupLaw Z) (hJ : Pulls J) (j : U ⟶ Z)
      (a b : aff (du w) ⟶ base U (Spec.map u)) :
      let _ := J (aff (du t))
      let _ := law Z (Spec.map u) J (aff (du w))
      let r := act (Spec.map u) j
      let p := point u (dual_base u h) U
      drop w ≫ (a ≫ r - b ≫ r) = a ≫ r - b ≫ r ↔
        drop t ≫ (p a ≫ j - p b ≫ j) = p a ≫ j - p b ≫ j := by
    let _ := J (aff (du t))
    let _ := law Z (Spec.map u) J (aff (du w))
    dsimp only
    rw [← (point u (dual_base u h) Z).injective.eq_iff,point_drop u h,point_sub _ _ _ hJ,
      point_linear,point_linear]
  constructor
  · intro l a b
    obtain ⟨a,rfl⟩ := (point u (dual_base u h) U).surjective a
    obtain ⟨b,rfl⟩ := (point u (dual_base u h) U).surjective b
    exact fun ha => (e H hH F a b).mp (l a b ((e G hG i a b).mpr ha))
  · intro l a b ha
    exact (e H hH F a b).mpr (l _ _ ((e G hG i a b).mp ha))

lemma preserves {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (v : k ⟶ CommRingCat.of E) [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom] [IsProper Y.hom]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) :
    Preserves G H i F v := by
  let s := Spec.map v
  have _ := act_open s i
  apply (preserves_iff v (Category.comp_id v) G hG H hH i F).mp
  exact preserves_closed _ (pulls s G hG) _ (pulls s H hH) _ _

end
end MsfMerelDifferential.BC
end

/- Conjectures.Erdos.MerelPoincareRetraction.D14 -/
section
namespace MsfMerelDifferential

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm

noncomputable section
open BC
variable {L : Type} [Field L] {X U : Over (Spec (CommRingCat.of L))}

lemma translate_iso (G : GroupLaw X) (hG : Pulls G)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ X) :
    let _ := G X
    IsIso ((𝟙 X + PB.term X ≫ t : X ⟶ X).left) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let α := (𝟙 X + PB.term X ≫ t : X ⟶ X)
  let β := (𝟙 X - PB.term X ≫ t : X ⟶ X)
  have hab : α ≫ β = 𝟙 X := by
    unfold β
    rw [pre_sub G hG,Category.comp_id,← Category.assoc,PB.term_comp]
    unfold α
    abel
  have hba : β ≫ α = 𝟙 X := by
    unfold α
    rw [pre_add G hG,Category.comp_id,← Category.assoc,PB.term_comp]
    unfold β
    abel
  exact ⟨β.left,congrArg (fun e => e.left) hab,congrArg (fun e => e.left) hba⟩

lemma shift_lift [IsIntegral X.left] [Nonempty U.left] (G : GroupLaw X) (hG : Pulls G)
    (i : U ⟶ X) [IsOpenImmersion i.left] {v : CommRingCat.of L ⟶ X.left.functionField}
    (x : aff v ⟶ X) (hx : Generic x) (t : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ X) :
    let _ := G (aff v)
    ∃ y : aff v ⟶ U, y ≫ i = x + PB.term (aff v) ≫ t := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let β := (𝟙 X + PB.term X ≫ (-t) : X ⟶ X)
  have _ : IsIso β.left := translate_iso G hG (-t)
  have _ : IsOpenImmersion (i ≫ β).left := inferInstanceAs (IsOpenImmersion (i.left ≫ β.left))
  obtain ⟨y,hy⟩ := generic_lift (i ≫ β) x hx
  refine ⟨y,?_⟩
  unfold β at hy
  rw [← Category.assoc,pre_add G hG,Category.comp_id,← Category.assoc _ (PB.term X),
    PB.term_comp,pre_neg G hG] at hy
  rw [← hy]
  abel

lemma res_term {R : CommRingCat.{0}} (u : R ⟶ CommRingCat.of L) :
    ∃ e : res (Spec.map u) (Over.mk (𝟙 (Spec (CommRingCat.of L)))) ⟶ aff u, e.left = 𝟙 _ :=
  ⟨Over.homMk (𝟙 _) rfl,rfl⟩

variable {k : Type} [Field k] {Z V : Over (Spec (CommRingCat.of k))}

set_option maxHeartbeats 2400000 in
lemma common_shift [CharZero L] [IsAlgClosed L] [IsProper Z.hom] [Smooth Z.hom]
    [GeometricallyConnected Z.hom] [Nonempty V.left]
    (u : CommRingCat.of k ⟶ CommRingCat.of L)
    (G : GroupLaw Z) (hG : Pulls G) (i : V ⟶ Z) [IsOpenImmersion i.left] :
    ∃ (T : Over (Spec (CommRingCat.of k))) (_ : Nonempty T.left) (p : T ⟶ aff u)
      (_ : Epi p) (a : T ⟶ V),
        let _ := G T
        ∀ t : aff u ⟶ Z, ∃ b : T ⟶ V, (b ≫ i) - (a ≫ i) = p ≫ t := by
  let f := Spec.map u
  let J := law Z f G
  have hJ := pulls f G hG
  let I := act f i
  have _ : IsOpenImmersion I.left := act_open f i
  have _ : Surjective f := by
    rw [surjective_iff]
    exact fun _ => ⟨IsLocalRing.closedPoint L,Subsingleton.elim _ _⟩
  have _ : Nonempty (base V f).left := by
    have h : Surjective (pullback.fst V.hom f) := by infer_instance
    obtain ⟨a,_⟩ := (surjective_iff _).mp h (Classical.arbitrary V.left)
    exact ⟨a⟩
  have _ := integral_group _ hJ
  obtain ⟨v,x,hx⟩ := generic_exists (X := base Z f)
  obtain ⟨a,ha⟩ := generic_lift I x hx
  let P := Over.mk (𝟙 (Spec (CommRingCat.of L)))
  let W := aff v
  let T := res f W
  obtain ⟨e,he⟩ := res_term u
  let p : T ⟶ aff u := liftMap f (PB.term W) ≫ e
  have ep : Epi p := by
    have hl : p.left = Spec.map v := by
      change Spec.map v ≫ e.left = Spec.map v
      rw [he]
      exact Category.comp_id (Spec.map v)
    have _ : Epi p.left := by rw [hl]; exact field_epi (L := (base Z f).left.functionField) v
    exact Over.epi_of_epi_left p
  let _ := G T
  let _ := J W
  refine ⟨T,⟨IsLocalRing.closedPoint (base Z f).left.functionField⟩,p,ep,
    compEquiv V f W a,?_⟩
  intro _ t
  let s := (compEquiv Z f P).symm (e ≫ t)
  obtain ⟨b,hb⟩ := shift_lift J hJ I x hx s
  refine ⟨compEquiv V f W b,?_⟩
  have hxy : (b ≫ I) - (a ≫ I) = PB.term W ≫ s := by rw [hb,ha]; abel
  have h := congrArg (compEquiv Z f W) hxy
  have hm : compEquiv Z f W ((b ≫ I) - (a ≫ I)) =
      compEquiv Z f W (b ≫ I) - compEquiv Z f W (a ≫ I) :=
    map_sub (addEquiv f G W) _ _
  unfold I at hm h
  rw [hm,act_app,act_app,natE] at h
  unfold s at h
  rw [Equiv.apply_symm_apply] at h
  exact h.trans (Category.assoc _ _ _).symm

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.T9 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

open BC
variable {k L Ω B : Type} [Field k] [Field L] [Field Ω] [Field B]
    {Y : Over (Spec (CommRingCat.of k))}
    {δ : CommRingCat.of k ⟶ CommRingCat.of L}
    {u : CommRingCat.of k ⟶ CommRingCat.of Ω}

lemma fiber_surj (Y : Over (Spec (CommRingCat.of k)))
    (d : CommRingCat.of L ⟶ CommRingCat.of Ω) (hd : δ ≫ d = u) :
    Surjective (pair (stem Y u ≫ sc d hd) (coord Y u)).left := by
  let r := (pair (stem Y u ≫ sc d hd) (coord Y u)).left
  have h₁ : r ≫ pullback.fst Y.hom (Spec.map δ) = pullback.fst Y.hom (Spec.map u) :=
    congrArg (fun m => m.left) (coord_pair (stem Y u ≫ sc d hd) (coord Y u))
  have h₂ : pullback.snd Y.hom (Spec.map u) ≫ Spec.map d =
      r ≫ pullback.snd Y.hom (Spec.map δ) :=
    congrArg (fun m => m.left) (stem_pair (stem Y u ≫ sc d hd) (coord Y u)).symm
  have h : IsPullback (pullback.snd Y.hom (Spec.map u)) r
      (Spec.map d) (pullback.snd Y.hom (Spec.map δ)) := by
    refine IsPullback.of_bot ?_ h₂ (IsPullback.of_hasPullback Y.hom (Spec.map δ)).flip
    rw [h₁,← Spec.map_comp,hd]
    exact (IsPullback.of_hasPullback _ _).flip
  have e : Surjective (Spec.map d) := by
    rw [surjective_iff]
    intro z
    exact ⟨IsLocalRing.closedPoint Ω,Subsingleton.elim _ _⟩
  exact MorphismProperty.of_isPullback (P := @Surjective) h e

lemma project_generic {P Q : Over (Spec (CommRingCat.of k))}
    [IsIntegral P.left] [IsIntegral Q.left] {w : CommRingCat.of k ⟶ CommRingCat.of B}
    (p : aff w ⟶ P) (hp : center p = genericPoint P.left)
    (q : P ⟶ Q) (hq : Surjective q.left) :
    center (p ≫ q) = genericPoint Q.left := by
  obtain ⟨t,ht⟩ := (surjective_iff _).mp hq (genericPoint Q.left)
  change q.left (center p) = _
  rw [hp]
  exact generic_image q.left ht

set_option maxHeartbeats 2200000 in
lemma shift_generic [IsIntegral (Fiber Y u).left]
    (H : GroupLaw Y) (hH : Pulls H)
    {w : CommRingCat.of Ω ⟶ CommRingCat.of B}
    (t : aff (u ≫ w) ⟶ Fiber Y u)
    (ht : center t = genericPoint (Fiber Y u).left)
    (hs : t ≫ stem Y u = sc w (u := u) rfl)
    (z : aff u ⟶ Y) :
    let _ := H (aff (u ≫ w))
    center (pair (sc w (u := u) rfl) (t ≫ coord Y u + sc w (u := u) rfl ≫ z)) =
      genericPoint (Fiber Y u).left := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let f := Spec.map u
  let V := base Y f
  let O := Over.mk (𝟙 (Spec (CommRingCat.of Ω)))
  let J := law Y f H
  have hJ := pulls f H hH
  let _ := J V
  obtain ⟨e,he⟩ := res_term u
  let b := (compEquiv Y f O).symm (e ≫ z)
  let β := (𝟙 V + PB.term V ≫ b : V ⟶ V)
  let r := liftMap f β
  have _ : IsIso β.left := translate_iso J hJ b
  have hr : Surjective r.left := inferInstanceAs (Surjective β.left)
  have hr₁ : r ≫ coord Y u = coord Y u + stem Y u ≫ z := by
    have hj : liftMap f (PB.term V) ≫ e = stem Y u := by
      apply Over.OverMorphism.ext
      change V.hom ≫ e.left = V.hom
      rw [he]
      exact Category.comp_id V.hom
    have hh : compEquiv Y f V β = compEquiv Y f V (𝟙 V) +
        compEquiv Y f V (PB.term V ≫ b) := map_add (addEquiv f H V) _ _
    have hc : compEquiv Y f V (𝟙 V) = coord Y u :=
      Over.OverMorphism.ext (Category.id_comp _)
    have hβ : compEquiv Y f V β = r ≫ coord Y u := by
      have hl := natE f β (𝟙 V)
      rw [Category.comp_id,hc] at hl
      exact hl
    rw [hβ,hc,natE] at hh
    unfold b at hh
    rw [Equiv.apply_symm_apply,← Category.assoc _ e,hj] at hh
    exact hh
  have hr₂ : r ≫ stem Y u = stem Y u := Over.OverMorphism.ext (Over.w β)
  have heq : t ≫ r = pair (sc w (u := u) rfl)
      (t ≫ coord Y u + sc w (u := u) rfl ≫ z) := by
    apply fiber_ext
    · rw [coord_pair,Category.assoc,hr₁,pre_add H hH,← Category.assoc t _ z,hs]
    · rw [stem_pair,Category.assoc,hr₂,hs]
  dsimp only
  rw [← heq]
  exact project_generic t ht r hr

lemma joint_generic_shift [IsIntegral (Fiber Y u).left] [IsIntegral (Fiber Y δ).left]
    (H : GroupLaw Y) (hH : Pulls H)
    {w : CommRingCat.of Ω ⟶ CommRingCat.of B}
    (t : aff (u ≫ w) ⟶ Fiber Y u)
    (ht : center t = genericPoint (Fiber Y u).left)
    (hs : t ≫ stem Y u = sc w (u := u) rfl)
    (d : CommRingCat.of L ⟶ CommRingCat.of Ω) (hd : δ ≫ d = u) (z : aff u ⟶ Y) :
    let _ := H (aff (u ≫ w))
    center (pair (sc (d ≫ w) (u := δ) (by rw [← Category.assoc,hd]))
      (t ≫ coord Y u + sc w (u := u) rfl ≫ z)) = genericPoint (Fiber Y δ).left := by
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let y := t ≫ coord Y u + sc w (u := u) rfl ≫ z
  let a := pair (sc w (u := u) rfl) y
  have h := project_generic a (shift_generic H hH t ht hs z) _ (fiber_surj Y d hd)
  have heq : a ≫ pair (stem Y u ≫ sc d hd) (coord Y u) =
      pair (sc (d ≫ w) (u := δ) (by rw [← Category.assoc,hd])) y := by
    unfold a
    apply fiber_ext
    · rw [coord_pair,Category.assoc,coord_pair,coord_pair]
    · rw [stem_pair,Category.assoc,stem_pair,← Category.assoc,stem_pair,sc_comp]
  rw [heq] at h
  exact h

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.T10 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

variable {k K L E Ω B : Type} [Field k] [Field K] [Field L] [Field E] [Field Ω] [Field B]
    {X Y : Over (Spec (CommRingCat.of k))}
    {κ : CommRingCat.of k ⟶ CommRingCat.of K}
    {δ : CommRingCat.of k ⟶ CommRingCat.of L}
    {a : CommRingCat.of K ⟶ CommRingCat.of E}
    {s : CommRingCat.of K ⟶ CommRingCat.of Ω}
    {w : CommRingCat.of Ω ⟶ CommRingCat.of B}
    {G : GroupLaw X} {H : GroupLaw Y} {i : Y ⟶ X} {x : aff κ ⟶ X}
    [IsIntegral (Fiber Y δ).left]

lemma Frame.shift (F : Frame G i x δ a) (hG : Pulls G) (hi : Linear H G i)
    (σ : Emb a s) (t : aff ((κ ≫ s) ≫ w) ⟶ Y)
    (ρ : CommRingCat.of E ⟶ CommRingCat.of B) (hρ : (δ ≫ F.v) ≫ ρ = (κ ≫ s) ≫ w)
    (hv : F.v ≫ ρ = (F.v ≫ σ.val) ≫ w)
    (ht : let _ := H (aff ((κ ≫ s) ≫ w))
      sc ρ hρ ≫ F.y = t + sc w (u := κ ≫ s) rfl ≫ conjugate F.ha F.y σ) :
    let _ := G (aff ((κ ≫ s) ≫ w))
    sc (a ≫ ρ) (u := κ) (v := (κ ≫ s) ≫ w) (by rw [← Category.assoc,F.ha,hρ]) ≫ x =
      (sc (s ≫ w) (u := κ) (v := (κ ≫ s) ≫ w) (by rw [Category.assoc]) ≫ x) + t ≫ i := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let l := sc ρ hρ
  let r := sc w (u := κ ≫ s) rfl ≫
    sc σ.val (u := δ ≫ F.v) (v := κ ≫ s) (by rw [← F.ha,Category.assoc,σ.property])
  have h₁ : l ≫ sc a F.ha = sc (a ≫ ρ) (u := κ) (v := (κ ≫ s) ≫ w) (by rw [← Category.assoc,F.ha,hρ]) :=
    sc_comp ..
  have h₂ : r ≫ sc a F.ha = sc (s ≫ w) (u := κ) (v := (κ ≫ s) ≫ w)
      (by rw [Category.assoc]) := by
    apply Over.OverMorphism.ext
    change (Spec.map w ≫ Spec.map σ.val) ≫ Spec.map a = Spec.map (s ≫ w)
    rw [Category.assoc,← Spec.map_comp,σ.property,Spec.map_comp]
  have h₃ : l ≫ sc F.v (u := δ) rfl = r ≫ sc F.v (u := δ) rfl := by
    apply Over.OverMorphism.ext
    change Spec.map ρ ≫ Spec.map F.v = (Spec.map w ≫ Spec.map σ.val) ≫ Spec.map F.v
    rw [← Spec.map_comp,hv,Spec.map_comp,Spec.map_comp,Category.assoc]
  have h₄ : l ≫ F.y = t + r ≫ F.y := by
    unfold r
    rw [Category.assoc (sc w (u := κ ≫ s) rfl)]
    exact ht
  dsimp only
  rw [← h₁,← h₂,Category.assoc l,Category.assoc r,F.eq,pre_add G hG,pre_add G hG,
    ← Category.assoc l _ F.ζ,← Category.assoc r _ F.ζ,h₃,
    ← Category.assoc l F.y,← Category.assoc r F.y,h₄,post_add hi]
  abel

lemma Frame.moves (F : Frame G i x δ a) (H : GroupLaw Y) (hH : Pulls H)
    [IsIntegral (Fiber Y (κ ≫ s)).left]
    (p : aff ((κ ≫ s) ≫ w) ⟶ Fiber Y (κ ≫ s))
    (hp : center p = genericPoint (Fiber Y (κ ≫ s)).left)
    (he : p ≫ stem Y (κ ≫ s) = sc w (u := κ ≫ s) rfl)
    (σ : Emb a s) :
    let _ := H (aff ((κ ≫ s) ≫ w))
    ∃ (ρ : CommRingCat.of E ⟶ CommRingCat.of B) (hρ : (δ ≫ F.v) ≫ ρ = (κ ≫ s) ≫ w),
      F.v ≫ ρ = (F.v ≫ σ.val) ≫ w ∧
      sc ρ hρ ≫ F.y = p ≫ coord Y (κ ≫ s) + sc w (u := κ ≫ s) rfl ≫ conjugate F.ha F.y σ := by
  have h : δ ≫ F.v ≫ σ.val = κ ≫ s := by rw [← Category.assoc,← F.ha,Category.assoc,σ.property]
  exact F.lift _ _ _ (joint_generic_shift H hH p hp he _ h (conjugate F.ha F.y σ))

lemma Frame.inj (F : Frame G i x δ a)
    (ρ : Emb a s → (CommRingCat.of E ⟶ CommRingCat.of B))
    (hv : ∀ σ, F.v ≫ ρ σ = (F.v ≫ σ.val) ≫ w) : Function.Injective ρ := by
  have _ : Mono w := ConcreteCategory.mono_of_injective w w.hom.injective
  intro σ τ h
  apply Subtype.ext
  apply F.joint
  · exact σ.property.trans τ.property.symm
  · rw [← cancel_mono w,← hv,← hv,h]

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.T11 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

variable {k K L E Ω B : Type} [Field k] [Field K] [Field L] [Field E] [Field Ω] [Field B]
    {X Y : Over (Spec (CommRingCat.of k))}
    {κ : CommRingCat.of k ⟶ CommRingCat.of K}
    {δ : CommRingCat.of k ⟶ CommRingCat.of L}
    {a : CommRingCat.of K ⟶ CommRingCat.of E}
    {s : CommRingCat.of K ⟶ CommRingCat.of Ω}
    {w : CommRingCat.of Ω ⟶ CommRingCat.of B}
    {G : GroupLaw X} {H : GroupLaw Y} {i : Y ⟶ X} {x : aff κ ⟶ X}
    [IsIntegral (Fiber Y δ).left]

set_option maxHeartbeats 2500000 in
lemma Frame.trace_move (F : Frame G i x δ a)
    [IsAlgClosed Ω] [IsAlgClosed B] [Fintype (Emb a s)] [Nonempty (Emb a s)]
    [IsIntegral (Fiber Y (κ ≫ s)).left] [Mono x.left]
    (hG : Pulls G) (hH : Pulls H) (hi : Linear H G i)
    (halg : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (hs : let _ := s.hom.toAlgebra; Algebra.IsAlgebraic K Ω)
    (r : aff κ ⟶ Y)
    (hr : let _ := H (aff (κ ≫ s))
      sc s (u := κ) rfl ≫ r = ∑ σ : Emb a s, conjugate F.ha F.y σ)
    (p : aff ((κ ≫ s) ≫ w) ⟶ Fiber Y (κ ≫ s))
    (hp : center p = genericPoint (Fiber Y (κ ≫ s)).left)
    (he : p ≫ stem Y (κ ≫ s) = sc w (u := κ ≫ s) rfl) :
    let _ := G (aff ((κ ≫ s) ≫ w))
    let _ := H (aff ((κ ≫ s) ≫ w))
    let t := p ≫ coord Y (κ ≫ s)
    let b := sc w (u := κ ≫ s) rfl ≫ sc s (u := κ) rfl
    ∃ c : aff ((κ ≫ s) ≫ w) ⟶ aff κ,
      c ≫ x = b ≫ x + t ≫ i ∧
      c ≫ r = b ≫ r + Fintype.card (Emb a s) • t := by
  classical
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let t := p ≫ coord Y (κ ≫ s)
  let b := sc w (u := κ ≫ s) rfl ≫ sc s (u := κ) rfl
  choose ρ hρ hv ht using F.moves H hH p hp he
  have hκ (σ) : κ ≫ a ≫ ρ σ = (κ ≫ s) ≫ w := by rw [← Category.assoc,F.ha,hρ]
  have hm (σ) : sc (a ≫ ρ σ) (hκ σ) ≫ x = b ≫ x + t ≫ i := by
    unfold b
    rw [sc_comp]
    exact F.shift hG hi σ t _ (hρ σ) (hv σ) (ht σ)
  let σ₀ := Classical.arbitrary (Emb a s)
  let c := sc (a ≫ ρ σ₀) (hκ σ₀)
  refine ⟨c,hm σ₀,?_⟩
  have _ : Mono x := Over.mono_of_mono_left x
  have hconst (σ) : a ≫ ρ σ = a ≫ ρ σ₀ :=
    sc_ext _ _ (hκ σ) (hκ σ₀) ((cancel_mono x).mp ((hm σ).trans (hm σ₀).symm))
  obtain ⟨j,hj⟩ := emb_lift hs (a ≫ ρ σ₀)
  have hu : (κ ≫ s) ≫ j = (κ ≫ s) ≫ w := by rw [Category.assoc,hj,hκ]
  have hc : sc j hu ≫ sc s (u := κ) rfl = c := by
    apply Over.OverMorphism.ext
    change Spec.map j ≫ Spec.map s = Spec.map (a ≫ ρ σ₀)
    rw [← Spec.map_comp,hj]
  have hsum := reindex H hH F.ha F.y halg j hu ρ
    (fun σ => (hconst σ).trans hj.symm) (F.inj ρ hv) hρ
  change c ≫ r = b ≫ r + Fintype.card (Emb a s) • t
  rw [← hc,Category.assoc (sc j hu),hr,hsum]
  unfold b
  rw [Category.assoc (sc w (u := κ ≫ s) rfl),hr,sum_move H hH]
  simp_rw [ht]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,add_comm]

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.D12 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm

noncomputable section
variable {k : Type} [Field k] {X U Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom] [IsProper Y.hom]

lemma vertical_diff (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y)
    {Z : Over (Spec (CommRingCat.of k))} (r s : Z ⟶ U)
    (t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
    (h : let _ := G Z; r ≫ i - s ≫ i = PB.term Z ≫ t) :
    let _ := H Z
    Stationary (r ≫ F - s ≫ F) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  intro _ L _ _ _ v p
  have hv : (p ≫ r) ≫ i - (p ≫ s) ≫ i = PB.term (aff (du v)) ≫ t := by
    rw [Category.assoc,Category.assoc,← pre_sub G hG,h,← Category.assoc,PB.term_comp]
  have he := BC.preserves v G hG H hH i F (p ≫ r) (p ≫ s)
  rw [pre_sub H hH,← Category.assoc p r,← Category.assoc p s]
  apply he
  rw [hv,← Category.assoc,PB.term_comp]

def Coincides (G : GroupLaw X) (H : GroupLaw Y) (i : U ⟶ X) (F : U ⟶ Y)
    (T : Over (Spec (CommRingCat.of k))) : Prop :=
  let _ := G T
  let _ := H T
  ∀ a b c d : T ⟶ U, (a ≫ i) - (b ≫ i) = (c ≫ i) - (d ≫ i) →
    (a ≫ F) - (b ≫ F) = (c ≫ F) - (d ≫ F)

set_option maxHeartbeats 1800000 in
lemma coincides_closed [CharZero k] [IsAlgClosed k]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) :
    Coincides G H i F (Over.mk (𝟙 (Spec (CommRingCat.of k)))) := by
  let P := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  have _ := integral_group G hG
  intro a b c d he
  let t := (a ≫ i) - (b ≫ i)
  let j := (PB.term U ≫ t) + i
  let V := PB.obj i j
  let r := PB.fst i j
  let s := PB.snd i j
  have hj (z w : P ⟶ U) (h : (z ≫ i) - (w ≫ i) = t) : z ≫ i = w ≫ j := by
    have hw : w ≫ PB.term U = 𝟙 P := Over.OverMorphism.ext (Over.w w)
    unfold j
    rw [pre_add G hG,← Category.assoc,hw,Category.id_comp,← h,sub_add_cancel]
  let x := PB.lift i j a b (hj a b rfl)
  let y := PB.lift i j c d (hj c d he.symm)
  have _ : Nonempty V.left := ⟨x.left (IsLocalRing.closedPoint k)⟩
  have _ : IsOpenImmersion s.left := by
    change IsOpenImmersion (Limits.pullback.snd i.left j.left)
    infer_instance
  have _ : IsIntegral V.left := isIntegral_of_isOpenImmersion (s.left ≫ i.left)
  have hr : (r ≫ i) - (s ≫ i) = PB.term V ≫ t := by
    rw [PB.condition]
    unfold j
    rw [pre_add G hG,← Category.assoc,PB.term_comp,add_sub_cancel_right]
  obtain ⟨q,hq⟩ := stationary_const _ (vertical_diff G hG H hH i F r s t hr)
  have e : x ≫ (r ≫ F - s ≫ F) = y ≫ (r ≫ F - s ≫ F) := by
    rw [← hq,← Category.assoc,← Category.assoc,PB.term_comp,PB.term_comp]
  rw [pre_sub H hH,pre_sub H hH,← Category.assoc x r,← Category.assoc x s,
    ← Category.assoc y r,← Category.assoc y s] at e
  simpa only [r,s,x,y,PB.lift_fst,PB.lift_snd] using e

set_option maxHeartbeats 1900000 in
lemma coincides_field {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (u : CommRingCat.of k ⟶ CommRingCat.of L)
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) : Coincides G H i F (aff u) := by
  let v := Spec.map u
  let P := aff (𝟙 (CommRingCat.of L))
  let _ := G (aff u)
  let _ := H (aff u)
  let _ := BC.law X v G P
  let _ := BC.law Y v H P
  have _ := BC.act_open v i
  have hC := coincides_closed _ (BC.pulls v G hG) _ (BC.pulls v H hH)
    (BC.act v i) (BC.act v F)
  have ht : P = Over.mk (𝟙 _) := by unfold P aff; rw [Spec.map_id]
  have hp : Coincides (BC.law X v G) (BC.law Y v H) (BC.act v i) (BC.act v F) P := by
    rw [ht]
    exact hC
  let β := BC.point u (Category.comp_id u) U
  intro a b c d e
  obtain ⟨a,rfl⟩ := β.surjective a
  obtain ⟨b,rfl⟩ := β.surjective b
  obtain ⟨c,rfl⟩ := β.surjective c
  obtain ⟨d,rfl⟩ := β.surjective d
  have hc := hp a b c d (by
    apply (BC.point u (Category.comp_id u) X).injective
    unfold v
    simp only [BC.point_sub _ _ G hG,BC.point_linear]
    exact e)
  have h := congrArg (BC.point u (Category.comp_id u) Y) hc
  unfold v at h
  simp only [BC.point_sub _ _ H hH,BC.point_linear] at h
  exact h

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.D13 -/
section
namespace MsfMerelDifferential

open CategoryTheory AlgebraicGeometry MsfMerelProjNorm

noncomputable section
variable {k : Type} [Field k] [CharZero k] {X U Y T : Over (Spec (CommRingCat.of k))}

lemma through_geom (T : Over (Spec (CommRingCat.of k))) (x : T.left) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
      (u : CommRingCat.of k ⟶ CommRingCat.of L) (p : aff u ⟶ T)
      (m : Spec (CommRingCat.of L) ⟶ Spec (T.left.residueField x)), Epi m ∧
        m ≫ T.left.fromSpecResidueField x = p.left := by
  let K := T.left.residueField x
  obtain ⟨v,hv⟩ := Spec.map_surjective (T.left.fromSpecResidueField x ≫ T.hom)
  have _ : CharZero K := (RingHom.charZero_iff v.hom.injective).mp inferInstance
  let L := AlgebraicClosure K
  let m := Spec.map (ar K L)
  let u := v ≫ ar K L
  refine ⟨L,inferInstance,inferInstance,inferInstance,u,
    Over.homMk (m ≫ T.left.fromSpecResidueField x) ?_,m,field_epi (ar K L),rfl⟩
  change (m ≫ T.left.fromSpecResidueField x) ≫ T.hom = Spec.map u
  rw [Category.assoc,← hv]
  exact (Spec.map_comp _ _).symm

lemma ext_geom [AlgebraicGeometry.IsReduced T.left] [IsSeparated Y.hom]
    (a b : T ⟶ Y) (h : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
      (u : CommRingCat.of k ⟶ CommRingCat.of L) (p : aff u ⟶ T), p ≫ a = p ≫ b) :
    a = b := by
  apply Over.OverMorphism.ext
  refine ext_of_fromSpecResidueField_eq _ _ Y.hom Set.univ dense_univ ?_
    ((Over.w a).trans (Over.w b).symm)
  intro x _
  obtain ⟨L,_,_,_,u,p,m,_,hm⟩ := through_geom T x
  rw [← cancel_epi m,← Category.assoc,← Category.assoc,hm]
  exact congrArg (fun e => e.left) (h L u p)

lemma surjective_geom (a : U ⟶ T)
    (h : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
      (u : CommRingCat.of k ⟶ CommRingCat.of L) (p : aff u ⟶ T),
      ∃ (V : Over (Spec (CommRingCat.of k))) (_ : Nonempty V.left)
        (b : V ⟶ aff u) (q : V ⟶ U), q ≫ a = b ≫ p) :
    Surjective a.left := by
  rw [surjective_iff]
  intro x
  obtain ⟨L,_,_,_,u,p,m,_,hm⟩ := through_geom T x
  obtain ⟨V,hV,b,q,hq⟩ := h L u p
  let z := Classical.arbitrary V.left
  refine ⟨q.left z,?_⟩
  have e : q.left ≫ a.left = b.left ≫ p.left := congrArg (fun e => e.left) hq
  rw [← Scheme.Hom.comp_apply,e,← hm,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply]

set_option maxHeartbeats 1750000 in
lemma coincidence [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom]
    [IsProper Y.hom] [AlgebraicGeometry.IsReduced T.left]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) :
    Coincides G H i F T := by
  let _ : ∀ V, AddCommGroup (V ⟶ X) := G
  let _ : ∀ V, AddCommGroup (V ⟶ Y) := H
  intro a b c d e
  apply ext_geom
  intro L _ _ _ u p
  rw [pre_sub H hH,pre_sub H hH,← Category.assoc p a,← Category.assoc p b,
    ← Category.assoc p c,← Category.assoc p d]
  apply coincides_field u G hG H hH i F
  rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    ← pre_sub G hG,← pre_sub G hG,e]

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.D15 -/
section
namespace MsfMerelDifferential

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm

noncomputable section
variable {k : Type} [Field k] [CharZero k] {X U Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom] [IsProper Y.hom]

lemma descend_vertical {W : Over (Spec (CommRingCat.of k))}
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y)
    (δ : W ⟶ X) [Smooth δ.left] [QuasiCompact δ.left] [Surjective δ.left]
    (r s : W ⟶ U) (hd : let _ := G W; (r ≫ i) - (s ≫ i) = δ) :
    let _ := H W
    ∃ f : X ⟶ Y, δ ≫ f = (r ≫ F) - (s ≫ F) := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  have _ : Smooth W.hom := by rw [← Over.w δ]; infer_instance
  let P := PB.obj δ δ
  let l := PB.fst δ δ
  let m := PB.snd δ δ
  have _ : Smooth P.hom := by
    change Smooth (pullback.snd δ.left δ.left ≫ W.hom)
    infer_instance
  have _ := MsfMPTLocalGeometry.reduced_scheme P.hom
  have he : l ≫ ((r ≫ F) - (s ≫ F)) = m ≫ ((r ≫ F) - (s ≫ F)) := by
    rw [pre_sub H hH,pre_sub H hH,← Category.assoc l r,← Category.assoc l s,
      ← Category.assoc m r,← Category.assoc m s]
    apply coincidence G hG H hH i F
    rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,
      ← pre_sub G hG,← pre_sub G hG,hd]
    exact PB.condition δ δ
  apply Transfer.descend δ (by infer_instance)
  intro T a b hab
  have h := congrArg (fun z : P ⟶ Y => PB.lift δ δ a b hab ≫ z) he
  simpa only [l,m,← Category.assoc,PB.lift_fst,PB.lift_snd] using h

def Difference (G : GroupLaw X) (H : GroupLaw Y) (i : U ⟶ X) (F : U ⟶ Y)
    (f : X ⟶ Y) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of k))) (a b : T ⟶ U),
    let _ := G T
    let _ := H T
    ((a ≫ i) - (b ≫ i)) ≫ f = (a ≫ F) - (b ≫ F)

set_option maxHeartbeats 2800000 in
lemma descent [Nonempty U.left]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) :
    ∃ f : X ⟶ Y, Difference G H i F f := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let P := PB.prod U X
  let l := PB.left U X
  let m := PB.right U X
  let j : P ⟶ X := m + l ≫ i
  let W := PB.obj i j
  let r := PB.fst i j
  let v := PB.snd i j
  let s := v ≫ l
  let δ := v ≫ m
  have _ : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have _ : Smooth U.hom := by rw [← Over.w i]; infer_instance
  have _ : QuasiCompact U.hom := by rw [← Over.w i]; infer_instance
  have _ : Smooth m.left := by
    change Smooth (pullback.snd U.hom X.hom)
    infer_instance
  have _ : QuasiCompact m.left := by
    change QuasiCompact (pullback.snd U.hom X.hom)
    infer_instance
  have _ : Smooth P.hom := by rw [← Over.w m]; infer_instance
  have _ : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have _ : IsOpenImmersion v.left := by
    change IsOpenImmersion (pullback.snd i.left j.left)
    infer_instance
  have _ : Smooth δ.left := by change Smooth (v.left ≫ m.left); infer_instance
  have _ : QuasiCompact δ.left := by change QuasiCompact (v.left ≫ m.left); infer_instance
  have hd : (r ≫ i) - (s ≫ i) = δ := by
    rw [PB.condition]
    change (v ≫ (m + l ≫ i)) - ((v ≫ l) ≫ i) = v ≫ m
    rw [pre_add G hG,Category.assoc,add_sub_cancel_right]
  have lift (T : Over (Spec (CommRingCat.of k))) (a b : T ⟶ U) :
      ∃ p : T ⟶ W, p ≫ r = a ∧ p ≫ s = b := by
    let t := (a ≫ i) - (b ≫ i)
    have h : a ≫ i = PB.pair b t ≫ j := by
      unfold j l m
      rw [pre_add G hG,← Category.assoc,PB.pair_left,PB.pair_right]
      exact (sub_add_cancel _ _).symm
    exact ⟨PB.lift i j a (PB.pair b t) h,PB.lift_fst ..,by
      unfold s v l
      rw [← Category.assoc,PB.lift_snd,PB.pair_left]⟩
  have _ : Surjective δ.left := by
    apply surjective_geom
    intro L _ _ _ u p
    obtain ⟨T,hT,q,_,a,ha⟩ := common_shift u G hG i
    obtain ⟨b,hb⟩ := ha p
    obtain ⟨z,hr,hs⟩ := lift T b a
    exact ⟨T,hT,q,z,by rw [← hd,pre_sub G hG,← Category.assoc z r,
      ← Category.assoc z s,hr,hs,hb]⟩
  obtain ⟨f,hf⟩ := descend_vertical G hG H hH i F δ r s hd
  refine ⟨f,?_⟩
  intro T a b
  obtain ⟨z,hr,hs⟩ := lift T a b
  have h : z ≫ δ ≫ f = z ≫ ((r ≫ F) - (s ≫ F)) := by rw [hf]
  rw [← hd,← Category.assoc,pre_sub G hG,pre_sub H hH,
    ← Category.assoc z r,← Category.assoc z s,← Category.assoc z r,← Category.assoc z s,hr,hs] at h
  exact h

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.D16 -/
section
namespace MsfMerelDifferential

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm

noncomputable section
variable {k : Type} [Field k] [CharZero k] {X U Y : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom] [IsProper Y.hom]

omit [CharZero k] [IsProper Y.hom] in
set_option maxHeartbeats 1700000 in
lemma linear_field [Nonempty U.left] {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (u : CommRingCat.of k ⟶ CommRingCat.of L)
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) {f : X ⟶ Y}
    (hf : Difference G H i F f) (x y : aff u ⟶ X) :
    let _ := G (aff u)
    let _ := H (aff u)
    (x + y) ≫ f = x ≫ f + y ≫ f := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  obtain ⟨T,_,p,_,a,ha⟩ := common_shift u G hG i
  obtain ⟨b,hb⟩ := ha y
  obtain ⟨c,hc⟩ := ha (x+y)
  rw [pre_add G hG] at hc
  have hx : (c ≫ i) - (b ≫ i) = p ≫ x := by
    calc
      _ = ((c ≫ i) - (a ≫ i)) - ((b ≫ i) - (a ≫ i)) := by abel
      _ = _ := by rw [hc,hb,add_sub_cancel_right]
  rw [← cancel_epi p,pre_add H hH,← Category.assoc p x,← Category.assoc p y,
    ← Category.assoc p (x+y),pre_add G hG,← hc,← hx,← hb,hf T,hf T,hf T]
  abel

set_option maxHeartbeats 1700000 in
lemma linear_diff [Nonempty U.left]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) {f : X ⟶ Y}
    (hf : Difference G H i F f) : Linear G H f := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let P := PB.prod X X
  let r := PB.left X X
  let s := PB.right X X
  have _ : Smooth P.hom := by
    change Smooth (pullback.snd X.hom X.hom ≫ X.hom)
    infer_instance
  have _ := MsfMPTLocalGeometry.reduced_scheme P.hom
  have h : (r+s) ≫ f = r ≫ f + s ≫ f := by
    apply ext_geom
    intro L _ _ _ u p
    rw [← Category.assoc,pre_add G hG,pre_add H hH,← Category.assoc p r,
      ← Category.assoc p s]
    exact linear_field u G hG H hH i F hf _ _
  intro T x y
  have ht := congrArg (fun z : P ⟶ Y => PB.pair x y ≫ z) h
  rw [← Category.assoc,pre_add G hG,pre_add H hH,
    ← Category.assoc (PB.pair x y) r,← Category.assoc (PB.pair x y) s] at ht
  unfold r s at ht
  rw [PB.pair_left,PB.pair_right] at ht
  exact ht

theorem affine_extension [Nonempty U.left]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    (i : U ⟶ X) [IsOpenImmersion i.left] (F : U ⟶ Y) :
    ∃ f : X ⟶ Y, Linear G H f ∧ Difference G H i F f := by
  obtain ⟨f,hf⟩ := descent G hG H hH i F
  exact ⟨f,linear_diff G hG H hH i F hf,hf⟩

end
end MsfMerelDifferential
end

/- Conjectures.Erdos.MerelPoincareRetraction.T12 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

lemma spread [IsIntegral X.left] [LocallyOfFiniteType Y.hom]
    {κ : CommRingCat.of k ⟶ X.left.functionField}
    {x : aff κ ⟶ X} (hx : Generic x) (r : aff κ ⟶ Y) :
    ∃ (U : Over (Spec (CommRingCat.of k))) (_ : Nonempty U.left)
      (j : U ⟶ X) (_ : IsOpenImmersion j.left)
      (F : U ⟶ Y) (η : aff κ ⟶ U), η ≫ j = x ∧ η ≫ F = r := by
  have h : r.left ≫ Y.hom = X.left.fromSpecStalk (genericPoint X.left) ≫ X.hom :=
    (Over.w r).trans ((Over.w x).symm.trans
      (congrArg (fun t => t ≫ X.hom) hx))
  let A := Scheme.PartialMap.ofFromSpecStalk X.hom Y.hom r.left h
  have hu : genericPoint X.left ∈ A.domain :=
    Scheme.PartialMap.mem_domain_ofFromSpecStalk X.hom Y.hom r.left h
  let U := Over.mk (A.domain.ι ≫ X.hom)
  let j : U ⟶ X := Over.homMk A.domain.ι rfl
  let F : U ⟶ Y := Over.homMk A.hom
    (Scheme.PartialMap.ofFromSpecStalk_comp X.hom Y.hom r.left h)
  let a := A.domain.fromSpecStalkOfMem _ hu
  have ha : a ≫ A.domain.ι = x.left := (A.domain.fromSpecStalkOfMem_ι _ hu).trans (Eq.symm hx)
  have h₀ : a ≫ U.hom = (aff κ).hom := by
    change a ≫ A.domain.ι ≫ X.hom = _
    rw [← Category.assoc,ha,Over.w]
  refine ⟨U,⟨⟨genericPoint X.left,hu⟩⟩,j,inferInstanceAs (IsOpenImmersion A.domain.ι),
    F,Over.homMk a h₀,Over.OverMorphism.ext ha,Over.OverMorphism.ext ?_⟩
  exact Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk X.hom Y.hom r.left h

def Relation {K : Type} [Field K] [IsIntegral Y.left] {κ : CommRingCat.of k ⟶ CommRingCat.of K}
    (G : GroupLaw X) (H : GroupLaw Y) (i : Y ⟶ X)
    (x : aff κ ⟶ X) (r : aff κ ⟶ Y) (n : ℕ) : Prop :=
  ∃ (B : Type) (_inst : Field B) (w : CommRingCat.of k ⟶ CommRingCat.of B)
    (b c : aff w ⟶ aff κ) (t : aff w ⟶ Y),
    let _ := G (aff w)
    let _ := H (aff w)
    center t = genericPoint Y.left ∧ c ≫ x = b ≫ x + t ≫ i ∧ c ≫ r = b ≫ r + n • t

set_option maxHeartbeats 2000000 in
lemma finish [CharZero k] [IsIntegral X.left] [IsIntegral Y.left]
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom] [IsProper Y.hom]
    (G : GroupLaw X) (hG : Pulls G) (H : GroupLaw Y) (hH : Pulls H)
    {κ : CommRingCat.of k ⟶ X.left.functionField} {x : aff κ ⟶ X} (hx : Generic x)
    (i : Y ⟶ X) (r : aff κ ⟶ Y) (n : ℕ) (h : Relation G H i x r n) :
    let _ := H Y
    ∃ f : X ⟶ Y, Linear G H f ∧ i ≫ f = n • 𝟙 Y := by
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  obtain ⟨U,_,j,_,F,η,hx',hr⟩ := spread hx r
  obtain ⟨f,hf,hdiff⟩ := affine_extension G hG H hH j F
  obtain ⟨B,_,w,b,c,t,ht,h₁,h₂⟩ := h
  have e := hdiff _ (c ≫ η) (b ≫ η)
  dsimp only at e
  rw [Category.assoc c,Category.assoc b,hx',Category.assoc c,Category.assoc b,hr,
    h₁,h₂,add_sub_cancel_left,add_sub_cancel_left] at e
  have hdom : IsDominant t.left := by
    refine ⟨fun y => closure_mono ?_ (genericPoint_specializes y).mem_closure⟩
    exact Set.singleton_subset_iff.mpr ⟨IsLocalRing.closedPoint B,ht⟩
  refine ⟨f,hf,Over.OverMorphism.ext ?_⟩
  apply ext_of_isDominant_of_isSeparated Y.hom
    ((Over.w _).trans (Over.w _).symm) t.left
  have hh : t ≫ i ≫ f = t ≫ (n • 𝟙 Y) := by
    rw [← Category.assoc,e,show t ≫ (n • 𝟙 Y) = n • (t ≫ 𝟙 Y) from
      map_nsmul (pull H hH t) n (𝟙 Y),Category.comp_id]
  exact congrArg (fun c => c.left) hh

end
end MsfMerelDifferential.Trace
end

/- Conjectures.Erdos.MerelPoincareRetraction.T13 -/
section
namespace MsfMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MsfMerelProjNorm TopologicalSpace

noncomputable section

variable {k K L E Ω B : Type} [Field k] [Field K] [Field L] [Field E] [Field Ω] [Field B]
    {X Y : Over (Spec (CommRingCat.of k))}
    {κ : CommRingCat.of k ⟶ CommRingCat.of K}
    {δ : CommRingCat.of k ⟶ CommRingCat.of L}
    {a : CommRingCat.of K ⟶ CommRingCat.of E}
    {s : CommRingCat.of K ⟶ CommRingCat.of Ω}
    {w : CommRingCat.of Ω ⟶ CommRingCat.of B}
    {G : GroupLaw X} {H : GroupLaw Y} {i : Y ⟶ X} {x : aff κ ⟶ X}
    [IsIntegral (Fiber Y δ).left]

lemma generic_above {u : CommRingCat.of k ⟶ CommRingCat.of Ω}
    [IsIntegral (Fiber Y u).left] :
    ∃ (B : Type) (_fB : Field B) (_ : IsAlgClosed B)
      (w : CommRingCat.of Ω ⟶ CommRingCat.of B) (p : aff (u ≫ w) ⟶ Fiber Y u),
      center p = genericPoint (Fiber Y u).left ∧ p ≫ stem Y u = sc w (u := u) rfl := by
  obtain ⟨v,q,hq,hs,_⟩ := stem_generic Y u
  let A := (Fiber Y u).left.functionField
  let L := AlgebraicClosure A
  let l := ar A L
  let b := sc l (u := u ≫ v) (v := u ≫ v ≫ l) (Category.assoc _ _ _)
  refine ⟨L,inferInstance,inferInstance,v ≫ l,b ≫ q,
    (field_center (K := A) (S := L) l (Category.assoc _ _ _) q).trans (generic_center hq),?_⟩
  rw [Category.assoc b,hs]
  exact sc_comp ..

lemma transitive_alg {C : Type} [Field C] [Algebra E C] [Algebra.IsAlgebraic E C]
    (a : CommRingCat.of K ⟶ CommRingCat.of E)
    (ha : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E) :
    let _ := (a ≫ ar E C).hom.toAlgebra
    Algebra.IsAlgebraic K C := by
  let _ := a.hom.toAlgebra
  let _ := (a ≫ ar E C).hom.toAlgebra
  have _ : Algebra.IsAlgebraic K E := ha
  have _ : IsScalarTower K E C :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.trans K E _

set_option maxHeartbeats 2500000 in
lemma Frame.obtain_relation [CharZero K] [IsProper Y.hom] [Smooth Y.hom]
    [GeometricallyConnected Y.hom] [IsIntegral Y.left] [Mono x.left]
    (F : Frame G i x δ a)
    (hG : Pulls G) (hH : Pulls H) (hi : Linear H G i)
    (halg : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (hfin : a.hom.EssFiniteType) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (r : aff κ ⟶ Y), Relation G H i x r n := by
  classical
  let _ : ∀ T, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T, AddCommGroup (T ⟶ Y) := H
  let Ω := AlgebraicClosure E
  let s := a ≫ ar E Ω
  let u := κ ≫ s
  have hs : let _ := s.hom.toAlgebra; Algebra.IsAlgebraic K Ω :=
    transitive_alg (C := Ω) a halg
  have _ : Finite (Emb a s) := emb_finite halg hfin s
  let _ : Fintype (Emb a s) := Fintype.ofFinite _
  have _ : Nonempty (Emb a s) := ⟨⟨ar E Ω,rfl⟩⟩
  obtain ⟨r,hr⟩ := trace_descend H hH F.ha F.y halg hs
  have _ : CharZero Ω := (RingHom.charZero_iff s.hom.injective).mp inferInstance
  have _ : IsIntegral (Fiber Y u).left :=
    integral_group (Z := BC.base Y (Spec.map u)) _ (BC.pulls _ H hH)
  obtain ⟨B,_,_,w,p,hp,he⟩ := generic_above (Y := Y) (u := u)
  obtain ⟨c,hc,hc'⟩ := F.trace_move hG hH hi halg hs r hr p hp he
  have _ : Surjective (Spec.map u) := by
    rw [surjective_iff]
    intro z
    exact ⟨IsLocalRing.closedPoint Ω,Subsingleton.elim _ _⟩
  refine ⟨Fintype.card (Emb a s),Fintype.card_pos,r,B,inferInstance,u ≫ w,
    sc w (u := u) rfl ≫ sc s (u := κ) rfl,c,p ≫ coord Y u,?_,hc,hc'⟩
  exact project_generic p hp _ (inferInstanceAs (Surjective (pullback.fst Y.hom (Spec.map u))))

end
end MsfMerelDifferential.Trace
end
