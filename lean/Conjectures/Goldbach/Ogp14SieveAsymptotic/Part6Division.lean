import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.T42
import Conjectures.Erdos.Ea14FrobeniusQuotient
import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part5Interfaces

open FiniteLevel ArtinLines WeierstrassCurve
open OAI.NumberTheory.Transcendence Arith Local
open scoped Classical
noncomputable section
namespace Artin

variable {W : WeierstrassCurve ℤ} {r : ℕ} (P : Fin r → (Curve W).Point)

-- The torsion basis and the division lifts use the isogeny results of
-- RedTeamAHeckeProgressionMoments, from the Tau Ceti contributors.
namespace DivisionAux
open Filter Topology TauCeti.Isogeny

lemma divisible {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]
    (E : WeierstrassCurve K) [E.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun x : E.toAffine.Point => n • x) := by
  intro x
  have h : (n : Hom E.toAffine E.toAffine) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨y,hy⟩ := Hom.pointMap_surjective h x
  exact ⟨y, by rwa [← nsmul_one, Hom.nsmul_pointMap, Hom.one_def, Hom.id_pointMap] at hy⟩

lemma elliptic {K : Type} [Field K] [CharZero K] [(Rational W).IsElliptic] :
    (W.baseChange K).IsElliptic := by
  have h := (Rational W).isUnit_Δ.ne_zero
  change (W.map (Int.castRingHom ℚ)).Δ ≠ 0 at h
  rw [map_Δ] at h
  change (W.Δ : ℚ) ≠ 0 at h
  refine ⟨?_⟩
  rw [WeierstrassCurve.baseChange, map_Δ, isUnit_iff_ne_zero]
  change (W.Δ : K) ≠ 0
  exact_mod_cast (show W.Δ ≠ 0 by exact_mod_cast h)

lemma act_mul (σ τ : GQ) (x : Geo W) :
    act W (σ * τ) x = act W σ (act W τ x) := by
  cases x <;> rfl

lemma act_one (x : Geo W) : act W 1 x = x := by
  cases x <;> rfl

lemma act_lift (σ : GQ) (x : (Curve W).Point) :
    act W σ (liftQ W x) = liftQ W x := by
  cases x with
  | zero => rfl
  | some x y h =>
    apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
    exact ⟨σ.commutes x, σ.commutes y⟩

lemma act_lc (σ : GQ) (x : Geo W) : ∀ᶠ τ in 𝓝 σ, act W τ x = act W σ x := by
  cases x with
  | zero => exact Eventually.of_forall fun _ => rfl
  | some x y h =>
    filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ,
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic y) σ] with τ hx hy
    simp only [act, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

end DivisionAux

open DivisionAux in
set_option maxHeartbeats 1200000 in
theorem division_exists [(Rational W).IsElliptic] (l : Nat.Primes) :
    Nonempty (Division P l) := by
  let : Fact l.val.Prime := ⟨l.property⟩
  have : (W.baseChange qbar).IsElliptic := elliptic
  obtain ⟨b⟩ := (W.baseChange qbar).nonempty_basis_torsionBy l.val
    (Nat.cast_ne_zero.mpr l.property.ne_zero)
  let T := AddSubgroup.torsionBy (Geo W) (l.val : ℤ)
  let e : V l.val ≃+ T := b.equivFun.symm.toAddEquiv
  let t : V l.val →+ Geo W := T.subtype.comp e.toAddMonoidHom
  have inj : Function.Injective t := Subtype.val_injective.comp e.injective
  have tor (x : Geo W) : (∃ a, t a = x) ↔ l.val • x = 0 := by
    rw [← AddSubgroup.torsionBy.nsmul_iff]
    change _ ↔ x ∈ T
    constructor
    · rintro ⟨a,rfl⟩
      exact (e a).property
    · intro hx
      obtain ⟨a,ha⟩ := e.surjective ⟨x,hx⟩
      exact ⟨a,congrArg Subtype.val ha⟩
  choose Q hQ using fun i => divisible (W.baseChange qbar) l.property.ne_zero (liftQ W (P i))
  change ∀ i, l.val • Q i = liftQ W (P i) at hQ
  have hg (σ : GQ) (a : V l.val) : ∃ y, t y = act W σ (t a) := by
    rw [tor, ← map_nsmul, (tor _).mp ⟨a,rfl⟩, map_zero]
  choose g hg using hg
  have lin (σ τ : GQ) (x : V l.val) : g (σ * τ) x = g σ (g τ x) := by
    apply inj
    rw [hg,hg,hg,act_mul]
  have inv (σ : GQ) (x : V l.val) : g σ⁻¹ (g σ x) = x := by
    rw [← lin, inv_mul_cancel]
    exact inj ((hg _ _).trans (act_one _))
  let G (σ : GQ) : V l.val ≃+ V l.val :=
    { toFun := g σ
      invFun := g σ⁻¹
      left_inv := inv σ
      right_inv := by intro x; simpa only [inv_inv] using inv σ⁻¹ x
      map_add' := by intro x y; apply inj; rw [hg,map_add,map_add,map_add,hg,hg] }
  have hv (σ : GQ) (i : Fin r) : ∃ y, t y = act W σ (Q i) - Q i := by
    rw [tor, smul_sub, ← map_nsmul, hQ, act_lift, sub_self]
  choose v hv using hv
  refine ⟨⟨⟨G,v,lin,?_,?_⟩,t,inj,tor,Q,hQ,fun σ x => (hg σ x).symm,
    fun σ i => (hv σ i).symm⟩⟩
  · intro σ τ i
    change _ = _ + g σ _
    apply inj
    rw [map_add,hg,hv,hv,hv,act_mul,map_sub]
    abel
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
    filter_upwards [Filter.eventually_all.mpr (fun x => act_lc σ (t x)),
      Filter.eventually_all.mpr (fun i => act_lc σ (Q i))] with τ ht hu
    refine Prod.ext (AddEquiv.ext fun x => inj ?_) (funext fun i => inj ?_)
    · change t (g τ x) = t (g σ x)
      rw [hg,hg,ht]
    · change t (v τ i) = t (v σ i)
      rw [hv,hv,hu]

-- Ea14 identifies the Frobenius difference quotient over the residue field.
def FrobeniusQuotient : Prop := (by
  classical
  exact
    ∀ (X : Type) [AddCommGroup X] (F : X →+ X) (M : ℕ), 1 ≤ M →
    Function.Surjective (fun y : X => M • y) →
    let V := (nsmulAddMonoidHom (α := X) M).ker
    Finite V → Finite F.ker →
    let D := AddSubgroup.closure {v : V | ∃ w : V, F w = (v : X)}
    ∃ f : F.ker →+ (V ⧸ D), Function.Surjective f ∧
      (∀ x, f x = 0 ↔ ∃ y : F.ker, M • y = x) ∧
      (∀ (x : F.ker) (y : X), M • y = (x : X) →
        ∃ v : V, (v : X) = F y ∧ f x = QuotientAddGroup.mk v))

namespace DivisionAux
open IsLocalRing Polynomial
variable {p : ℕ} [Fact p.Prime]
abbrev K (p : ℕ) [Fact p.Prime] := Qpbar p
abbrev O (p : ℕ) [Fact p.Prime] := integers (K p)
abbrev k (p : ℕ) [Fact p.Prime] := res (K p)
abbrev X (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :=
  (W.baseChange (k p)).toAffine.Point

lemma unit_cast {n : ℕ} (h : ¬ p ∣ n) : IsUnit (n : O p) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast]
  exact fun hz => h ((CharP.cast_eq_zero_iff (k p) p n).mp hz)

lemma unit_disc (hd : (red W p).Δ ≠ 0) : IsUnit (W.baseChange (O p)).Δ := by
  have h : (W.Δ : ZMod p) ≠ 0 := by
    change (W.map _).Δ ≠ 0 at hd
    rw [map_Δ] at hd
    exact hd
  rw [baseChange, map_Δ, algebraMap_int_eq, ← residue_ne_zero_iff_isUnit]
  change residue (O p) (W.Δ : O p) ≠ 0
  rw [map_intCast]
  exact fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((CharP.intCast_eq_zero_iff (k p) p W.Δ).mp e))

lemma base_twice {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (W.baseChange A).map f = W.baseChange B := by
  rw [baseChange, WeierstrassCurve.map_map]
  exact congrArg W.map (Subsingleton.elim _ _)

lemma integralW (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    WeierstrassCurve.IsIntegral (O p) (W.baseChange (K p)) :=
  ⟨⟨W.baseChange (O p), (base_twice _).symm⟩⟩

lemma integral_model [WeierstrassCurve.IsIntegral (O p) (W.baseChange (K p))] :
    integralModel (O p) (W.baseChange (K p)) = W.baseChange (O p) := by
  apply WeierstrassCurve.map_injective (f := algebraMap (O p) (K p)) Subtype.val_injective
  exact (baseChange_integralModel_eq _ _).trans (base_twice _).symm

-- The leading coefficient of ΨSq is l². It is a unit at every p away from l,
-- so no denominators of division points enter the exceptional set.
lemma torsion_int [(Rational W).IsElliptic] {l : ℕ} (hl : ¬ p ∣ l)
    {x y : K p} (h : (W.baseChange (K p)).toAffine.Nonsingular x y)
    (ht : l • Affine.Point.some _ _ h = 0) : ‖x‖ ≤ 1 := by
  have : (W.baseChange (K p)).IsElliptic := elliptic
  have he := (eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ h (l : ℤ)).mpr
    (zsmul_fromAffine_eq_zero_iff.mpr ht)
  let f := (W.baseChange (O p)).ΨSq (l : ℤ)
  have hev : aeval x f = 0 := by
    rw [aeval_def, ← eval_map]
    unfold f
    rw [← map_ΨSq, base_twice]
    exact he
  have hu : IsUnit f.leadingCoeff := by
    have hl' : IsUnit ((l : ℤ) : O p) := by rw [Int.cast_natCast]; exact unit_cast hl
    unfold f
    rw [leadingCoeff_ΨSq _ hl'.ne_zero]
    exact hl'.pow 2
  obtain ⟨u,hu⟩ := hu
  have hi := isIntegral_leadingCoeff_smul f x hev
  rw [← hu] at hi
  have hm := hi.smul (↑u⁻¹ : O p)
  rw [smul_smul, Units.inv_mul, one_smul] at hm
  exact valuation_integers.mem_of_integral hm

def modp (x : K p) (hx : ‖x‖ ≤ 1) : k p := residue (O p) ⟨x,hx⟩

-- Keep the residue curve as a parameter to transport the reduction map
-- from the chosen integral model to the base change of the original model.
structure Red (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (E : WeierstrassCurve (k p)) where
  f : (W.baseChange (K p)).toAffine.Point →+ E.toAffine.Point
  some : ∀ {x y : K p} (h : (W.baseChange (K p)).toAffine.Nonsingular x y) (hx : ‖x‖ ≤ 1),
    ∃ (hy : ‖y‖ ≤ 1) (h' : E.toAffine.Nonsingular (modp x hx) (modp y hy)),
      f (.some x y h) = .some _ _ h'
  zero : ∀ {x y : K p} (h : (W.baseChange (K p)).toAffine.Nonsingular x y) (_ : 1 < ‖x‖),
    f (.some x y h) = 0

set_option maxHeartbeats 1000000 in
lemma red_exists (hd : (red W p).Δ ≠ 0) :
    Nonempty (Red W p (W.baseChange (k p))) := by
  have := integralW W p
  have hi := integral_model (W := W) (p := p)
  have : (integralModel (O p) (W.baseChange (K p))).IsElliptic := by
    rw [hi]
    exact ⟨unit_disc hd⟩
  have eq : (integralModel (O p) (W.baseChange (K p))).map (residue (O p)) =
      W.baseChange (k p) := by rw [hi, base_twice]; rfl
  rw [← eq]
  let v := NormedField.valuation (K := K p)
  have : (integralModel v.valuationSubring (W.baseChange (K p)).toAffine).IsElliptic := this
  refine ⟨Affine.Point.reductionHom v, ?_, ?_⟩
  · intro x y h hx
    have hx' : v x ≤ 1 := hx
    have h' := (Affine.some_mem_nonsingularReduction_iff v h hx').mp
      (by rw [Affine.nonsingularReduction_eq_top]; exact AddSubgroup.mem_top _)
    exact ⟨Affine.valuation_y_le_one_of_valuation_x_le_one v h.left hx', h',
      Affine.Point.reductionHom_some_of_valuation_le_one v h hx' h'⟩
  · intro x y h hx
    exact Affine.Point.reductionHom_some_of_one_lt v h hx

end DivisionAux

namespace DivisionAux
open IsLocalRing
variable {p : ℕ} [Fact p.Prime]
abbrev Reduction (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :=
  Red W p (W.baseChange (k p))

def specialize (R : Reduction W p) (ι : qbar →+* K p) : Geo W →+ X W p :=
  R.f.comp (Affine.Point.map (W' := W) ι.toIntAlgHom)

def extend {A B : Type} [Field A] [Field B] [DecidableEq A] [DecidableEq B]
    (W : WeierstrassCurve ℤ) (f : A →+* B) :
    (W.baseChange A).toAffine.Point →+ (W.baseChange B).toAffine.Point :=
  Affine.Point.map (W' := W) f.toIntAlgHom

lemma extend_inj {A B : Type} [Field A] [Field B] [DecidableEq A] [DecidableEq B]
    (W : WeierstrassCurve ℤ) (f : A →+* B) : Function.Injective (extend W f) :=
  Affine.Point.map_injective (W' := W) f.toIntAlgHom

lemma extend_ns {A B : Type} [Field A] [Field B] (W : WeierstrassCurve ℤ)
    (f : A →+* B) (x y : A) :
    (W.baseChange B).toAffine.Nonsingular (f x) (f y) ↔
      (W.baseChange A).toAffine.Nonsingular x y :=
  W.toAffine.baseChange_nonsingular f.toIntAlgHom.injective x y

def residueAct (W : WeierstrassCurve ℤ) (s : GQp p) : X W p →+ X W p :=
  extend W (MulSemiringAction.toRingHom (GQp p) (k p) s)

def inc (p : ℕ) [Fact p.Prime] : ZMod p →+* k p :=
  ZMod.castHom (dvd_refl p) (k p)

def incl (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] : Pt W p →+ X W p :=
  extend W (inc p)

lemma inc_ns (x y : ZMod p) :
    (W.baseChange (k p)).toAffine.Nonsingular (inc p x) (inc p y) ↔
      (red W p).Nonsingular x y :=
  extend_ns W (inc p) x y

-- The inverse of geometric Frobenius acts by p-th powers.
lemma fixed (s : GQp p) (hs : IsGeoFrob s p) (x : k p) :
    s • x = x ↔ ∃ a : ZMod p, inc p a = x := by
  rw [← pow_card_eq_iff, Nat.card_eq_fintype_card, ZMod.card, ← hs.inv_res]
  exact ⟨fun h => by rw [← h, inv_smul_smul, h],
    fun h => by rw [← h, smul_inv_smul, h]⟩

lemma fixed_pts (s : GQp p) (hs : IsGeoFrob s p) (u : X W p) :
    residueAct W s u = u ↔ ∃ z, incl W p z = u := by
  constructor
  · cases u with
    | zero => exact fun _ => ⟨0,rfl⟩
    | some x y h =>
      intro e
      obtain ⟨hx,hy⟩ := Affine.Point.some.inj e
      obtain ⟨a,rfl⟩ := (fixed s hs x).mp hx
      obtain ⟨b,rfl⟩ := (fixed s hs y).mp hy
      exact ⟨.some a b ((inc_ns _ _).mp h),rfl⟩
  · rintro ⟨z,rfl⟩
    cases z with
    | zero => rfl
    | some x y h =>
      apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
      exact ⟨(fixed s hs _).mpr ⟨x,rfl⟩,(fixed s hs _).mpr ⟨y,rfl⟩⟩

def fixedEquiv (W : WeierstrassCurve ℤ) (s : GQp p) (hs : IsGeoFrob s p) :
    Pt W p ≃+ (residueAct W s - AddMonoidHom.id _).ker := by
  let f := (incl W p).codRestrict (residueAct W s - AddMonoidHom.id _).ker
    (fun z => sub_eq_zero.mpr ((fixed_pts s hs _).mpr ⟨z,rfl⟩))
  refine AddEquiv.ofBijective f ⟨fun _ _ h => ?_, fun y => ?_⟩
  · exact extend_inj W (inc p) (congrArg Subtype.val h)
  · obtain ⟨z,hz⟩ := (fixed_pts s hs y.val).mp (sub_eq_zero.mp y.property)
    exact ⟨z,Subtype.ext hz⟩

lemma act_inertia {s : GQp p} (hs : s ∈ inertia p) (u : X W p) :
    residueAct W s u = u := by
  cases u with
  | zero => rfl
  | some x y h =>
    apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
    exact ⟨mem_inertia.mp hs x,mem_inertia.mp hs y⟩

lemma modp_act (ι : qbar →+* K p) (s : GQp p) (x : qbar)
    (hx : ‖ι x‖ ≤ 1) (hy : ‖ι (resQ ι s x)‖ ≤ 1) :
    modp (ι (resQ ι s x)) hy = s • modp (ι x) hx := by
  unfold modp
  rw [← ResidueField.residue_smul]
  exact congrArg (residue (O p)) (Subtype.ext (resQ_apply ι s x))

set_option maxHeartbeats 1000000 in
lemma equivariant (R : Reduction W p) (ι : qbar →+* K p) (s : GQp p) (u : Geo W) :
    specialize R ι (act W (resQ ι s) u) = residueAct W s (specialize R ι u) := by
  cases u with
  | zero => simp only [← Affine.Point.zero_def, map_zero]
  | some x y h =>
    have h₁ : (W.baseChange (K p)).toAffine.Nonsingular (ι x) (ι y) := (W.toAffine.baseChange_nonsingular ι.toIntAlgHom.injective x y).mpr h
    have h₂ : (W.baseChange (K p)).toAffine.Nonsingular (ι (resQ ι s x)) (ι (resQ ι s y)) := (W.toAffine.baseChange_nonsingular
      (ι.toIntAlgHom.comp (resQ ι s).toRingHom.toIntAlgHom).injective x y).mpr h
    change R.f (.some (ι (resQ ι s x)) (ι (resQ ι s y)) h₂) =
      residueAct W s (R.f (.some (ι x) (ι y) h₁))
    have eq : ‖ι (resQ ι s x)‖ = ‖ι x‖ := by rw [resQ_apply, norm_gqp_apply]
    rcases le_or_gt ‖ι x‖ 1 with hx|hx
    · obtain ⟨hy,ha,ea⟩ := R.some h₁ hx
      obtain ⟨hy',hb,eb⟩ := R.some h₂ (eq.trans_le hx)
      rw [ea,eb]
      apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
      exact ⟨modp_act ι s x _ _,modp_act ι s y _ _⟩
    · rw [R.zero h₁ hx,R.zero h₂ (hx.trans_eq eq.symm), map_zero]

lemma faithful [(Rational W).IsElliptic] (R : Reduction W p) (ι : qbar →+* K p)
    {l : ℕ} (hl : ¬ p ∣ l) (u : Geo W) (ht : l • u = 0)
    (hz : specialize R ι u = 0) : u = 0 := by
  cases u with
  | zero => rfl
  | some x y h =>
    let a := Affine.Point.map (W' := W) ι.toIntAlgHom
    have ht' := congrArg a ht
    rw [map_nsmul,map_zero] at ht'
    let h' := (W.toAffine.baseChange_nonsingular ι.toIntAlgHom.injective x y).mpr h
    have hx := torsion_int (W := W) hl h' ht'
    obtain ⟨_,hu,he⟩ := R.some h' hx
    exact (Affine.Point.some_ne_zero hu (he.symm.trans hz)).elim

lemma rat_mod (x : ℚ) (h : ¬ p ∣ x.den) :
    ∃ hx : ‖(x : K p)‖ ≤ 1, modp (x : K p) hx = inc p (x : ZMod p) := by
  let u := (unit_cast h).unit
  let a : O p := x.num * (↑u⁻¹ : O p)
  have ha : (a : K p) = x := by
    change algebraMap (O p) (K p) a = _
    rw [Rat.cast_def]
    unfold a
    apply (eq_div_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mpr
    rw [← map_natCast (algebraMap (O p) (K p)), ← map_mul]
    change algebraMap (O p) (K p) ((x.num * (↑u⁻¹ : O p)) * (u : O p)) = _
    rw [mul_assoc, Units.inv_mul, mul_one, map_intCast]
  refine ⟨ha ▸ norm_coe_le_one a,?_⟩
  have e : (⟨(x : K p), ha ▸ norm_coe_le_one a⟩ : O p) = a := Subtype.ext ha.symm
  unfold modp
  rw [e,Rat.cast_def,map_div₀,map_intCast,map_natCast]
  apply (eq_div_iff (fun hz => h ((CharP.cast_eq_zero_iff (k p) p x.den).mp hz))).mpr
  rw [← map_natCast (residue (O p)), ← map_mul]
  change residue (O p) ((x.num * (↑u⁻¹ : O p)) * (u : O p)) = _
  rw [mul_assoc, Units.inv_mul, mul_one, map_intCast]

lemma rational (R : Reduction W p) (ι : qbar →+* K p) (z : (Curve W).Point)
    (hx : ¬ p ∣ (px z).den) (hy : ¬ p ∣ (py z).den) :
    valid p z ∧ specialize R ι (liftQ W z) = incl W p (canonical p z) := by
  cases z with
  | zero => exact ⟨trivial,by simp [canonical, ← Affine.Point.zero_def]⟩
  | some x y h =>
    change ¬ p ∣ x.den at hx
    change ¬ p ∣ y.den at hy
    obtain ⟨hx',ex⟩ := rat_mod x hx
    obtain ⟨hy',ey⟩ := rat_mod y hy
    have e : ∀ z : ℚ, ι (algebraMap ℚ qbar z) = (z : K p) := fun z => by simp
    have h' : (W.baseChange (K p)).toAffine.Nonsingular (x : K p) (y : K p) := by
      rw [← e x,← e y]
      exact (W.toAffine.baseChange_nonsingular
        (ι.toIntAlgHom.comp (Algebra.ofId ℚ qbar).toRingHom.toIntAlgHom).injective x y).mpr h
    have ee : specialize R ι (liftQ W (.some x y h)) = R.f (.some _ _ h') := by
      apply congrArg R.f
      apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
      exact ⟨e x,e y⟩
    obtain ⟨_,hs,es⟩ := R.some h' hx'
    have hn := (inc_ns (W := W) (x : ZMod p) (y : ZMod p)).mp (by rw [← ex,← ey]; exact hs)
    refine ⟨Or.inr ⟨hy,hn⟩,?_⟩
    rw [ee,es,canonical,ite_eq_right hx,mkPt,dite_eq_left hn]
    apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
    exact ⟨ex,ey⟩

-- Inertia acts trivially after reduction. Its displacement on each lift
-- is torsion, so faithfulness on torsion makes the displacement zero.
lemma unram [(Rational W).IsElliptic] {p l : Nat.Primes} (D : Division P l)
    (R : Reduction W p.val) (hl : ¬ p.val ∣ l.val) :
    UnramifiedAt p D.toLayer.trivialAt := by
  intro ι s hs
  have h (u : Geo W) (hu : l.val • u = 0 ∨ ∃ i, l.val • u = liftQ W (P i)) :
      act W (resQ ι s) u - u = 0 := by
    apply faithful R ι hl
    · rw [smul_sub, ← map_nsmul]
      rcases hu with h | ⟨i,h⟩
      · rw [h,map_zero,sub_self]
      · rw [h,act_lift,sub_self]
    · rw [map_sub,equivariant,act_inertia hs,sub_self]
  constructor
  · refine AddEquiv.ext fun x => D.inj ?_
    exact (D.onTorsion _ x).symm.trans
      (sub_eq_zero.mp (h (D.t x) (.inl ((D.torsion _).mp ⟨x,rfl⟩))))
  · refine funext fun i => D.inj ?_
    exact (D.onLifts _ i).symm.trans
      ((h (D.Q i) (.inr ⟨i,D.divides i⟩)).trans (map_zero D.t).symm)

lemma red_elliptic (hd : (red W p).Δ ≠ 0) :
    (W.baseChange (k p)).IsElliptic := by
  have : (W.baseChange (O p)).IsElliptic := ⟨unit_disc hd⟩
  have hh := base_twice (W := W) (residue (O p))
  exact hh ▸ (inferInstanceAs ((W.baseChange (O p)).map (residue (O p))).IsElliptic)

abbrev Tor (A : Type) [AddCommGroup A] (n : ℕ) := (nsmulAddMonoidHom (α := A) n).ker

-- Both torsion groups have order l², so injectivity gives a full basis.
lemma specialized_basis [(Rational W).IsElliptic] {l : Nat.Primes} (D : Division P l)
    (R : Reduction W p) (ι : qbar →+* K p) (hd : (red W p).Δ ≠ 0)
    (hl : ¬ p ∣ l.val) :
    ∃ e : V l.val ≃+ Tor (X W p) l.val, ∀ z, (e z).val = specialize R ι (D.t z) := by
  have : Fact l.val.Prime := ⟨l.property⟩
  have := red_elliptic hd
  let f := ((specialize R ι).comp D.t).codRestrict (Tor (X W p) l.val) (fun z => by
    change l.val • specialize R ι (D.t z) = 0
    rw [← map_nsmul, (D.torsion _).mp ⟨z,rfl⟩,map_zero])
  have inj : Function.Injective f := by
    intro x y h
    apply D.inj
    apply sub_eq_zero.mp
    apply faithful R ι hl
    · exact (D.torsion _).mp ⟨x-y,map_sub _ _ _⟩
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val h)
  have hc : Nat.card (Tor (X W p) l.val) = l.val^2 := by
    have h : Tor (X W p) l.val = AddSubgroup.torsionBy (X W p) (l.val : ℤ) := by
      ext
      exact AddSubgroup.torsionBy.nsmul_iff.symm
    rw [h]
    have he : ((l.val : ℤ) : k p) ≠ 0 := by
      rw [Int.cast_natCast]
      exact fun hz => hl ((CharP.cast_eq_zero_iff (k p) p l.val).mp hz)
    exact (W.baseChange (k p)).natCard_torsionBy he
  have : Finite (Tor (X W p) l.val) := Nat.finite_of_card_ne_zero
    (by rw [hc]; exact pow_ne_zero _ l.property.ne_zero)
  have hb := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨inj, by rw [hc]; simp [V,Nat.card_eq_fintype_card,ZMod.card]⟩
  exact ⟨AddEquiv.ofBijective f hb, fun _ => rfl⟩

end DivisionAux

namespace DivisionAux
open SieveIndex
section Columns
variable {l : ℕ} [Fact l.Prime] (g : V l ≃+ V l) (v : Fin r → V l)

def delta : V l →+ V l := g.toAddMonoidHom - AddMonoidHom.id _
def generated : AddSubgroup (V l) := (comb v).range ⊔ (delta g).range

lemma mem_generated (z : V l) :
    z ∈ generated g v ↔ ∃ (a : Fin r → ℤ) (x : V l), comb v a + delta g x = z := by
  rw [generated, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,_,⟨x,rfl⟩,h⟩
    exact ⟨a,x,h⟩
  · rintro ⟨a,x,rfl⟩
    exact ⟨_,⟨a,rfl⟩,_,⟨x,rfl⟩,rfl⟩

lemma cols_mem (a : ZMod l × ZMod l) (ha : a ∈ cols r l g v) :
    ∃ x ∈ generated g v, pair x = a := by
  apply (cols_all r l g v (fun a => ∃ x ∈ generated g v, pair x = a)).mpr _ a ha
  constructor
  · intro x
    exact ⟨delta g x, AddSubgroup.mem_sup_right ⟨x,rfl⟩,rfl⟩
  · intro i
    refine ⟨v i,AddSubgroup.mem_sup_left ⟨fun j => if j = i then 1 else 0,?_⟩,rfl⟩
    simp [comb]

def det (a : ZMod l × ZMod l) : V l →+ ZMod l where
  toFun z := a.1 * z 1 - a.2 * z 0
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add]; ring

lemma det_all (h : generated g v = ⊤) (a : ZMod l × ZMod l)
    (ha : ∀ b ∈ cols r l g v, a.1 * b.2 = a.2 * b.1) (z : V l) :
    a.1 * z 1 = a.2 * z 0 := by
  obtain ⟨hg,hv⟩ := (cols_all r l g v (fun b => a.1 * b.2 = a.2 * b.1)).mp ha
  obtain ⟨c,x,rfl⟩ := (mem_generated g v z).mp ((AddSubgroup.eq_top_iff' _).mp h z)
  have hv' (i : Fin r) : det a (v i) = 0 := sub_eq_zero.mpr (hv i)
  have hg' : det a (delta g x) = 0 := sub_eq_zero.mpr (hg x)
  apply sub_eq_zero.mp
  change det a (comb v c + delta g x) = 0
  rw [map_add,hg',add_zero]
  change det a (∑ i, c i • v i) = 0
  simp only [map_sum,map_zsmul,hv',smul_zero,Finset.sum_const_zero]

lemma deficient_iff : deficient r l g v ↔ generated g v ≠ ⊤ := by
  constructor
  · intro hd h
    let x : V l := ![1,0]
    let y : V l := ![0,1]
    have hx : ∀ b ∈ cols r l g v, (pair x).1 * b.2 = (pair x).2 * b.1 := by
      intro b hb
      exact (mul_comm _ _).trans ((det_all g v h b (hd b hb) x).symm.trans (mul_comm _ _))
    have he := det_all g v h (pair x) hx y
    simp [pair,x,y] at he
  · intro h a ha b hb
    obtain ⟨x,hx,rfl⟩ := cols_mem g v a ha
    obtain ⟨y,hy,rfl⟩ := cols_mem g v b hb
    change x 0 * y 1 = x 1 * y 0
    by_contra hn
    apply h
    apply (AddSubgroup.eq_top_iff' _).mpr
    intro z
    let d := x 0 * y 1 - x 1 * y 0
    have hd : d ≠ 0 := sub_ne_zero.mpr hn
    let a := (z 0 * y 1 - z 1 * y 0) / d
    let b := (x 0 * z 1 - x 1 * z 0) / d
    have eq : a • x + b • y = z := by
      funext i
      fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,a,b] <;>
        field_simp <;> unfold d <;> ring!
    rw [← eq]
    exact (generated g v).add_mem (zmod_smul_mem hx a) (zmod_smul_mem hy b)

end Columns

-- Compare the two presentations of the same quotient. The generators Q
-- map to the same classes as the translation columns v.
lemma onto_iff_gen {l : ℕ} [Fact l.Prime] (g : V l ≃+ V l) (v : Fin r → V l)
    {A C : Type} [AddCommGroup A] [AddCommGroup C] (Q : Fin r → A)
    (q : A →+ C) (f : V l →+ C) (hq : Function.Surjective q) (hf : Function.Surjective f)
    (kq : ∀ x, q x = 0 ↔ ∃ y : A, l • y = x)
    (kf : ∀ z, f z = 0 ↔ ∃ x, delta g x = z)
    (hv : ∀ i, q (Q i) = f (v i)) :
    onto Q l ↔ generated g v = ⊤ := by
  have hcomb (a : Fin r → ℤ) : q (∑ i, a i • Q i) = f (comb v a) := by
    change _ = f (∑ i, a i • v i)
    simp only [map_sum,map_zsmul,hv]
  rw [AddSubgroup.eq_top_iff']
  constructor
  · intro ho z
    obtain ⟨u,hu⟩ := hq (f z)
    obtain ⟨a,y,rfl⟩ := ho u
    rw [map_add,hcomb,(kq _).mpr ⟨y,rfl⟩,add_zero] at hu
    obtain ⟨x,hx⟩ := (kf (z - comb v a)).mp (by rw [map_sub,hu,sub_self])
    exact (mem_generated g v z).mpr ⟨a,x,by rw [hx,add_sub_cancel]⟩
  · intro ht u
    obtain ⟨z,hz⟩ := hf (q u)
    obtain ⟨a,x,rfl⟩ := (mem_generated g v z).mp (ht z)
    rw [map_add,(kf _).mpr ⟨x,rfl⟩,add_zero] at hz
    obtain ⟨y,hy⟩ := (kq (u - ∑ i, a i • Q i)).mp (by rw [map_sub,hcomb,hz,sub_self])
    exact ⟨a,y,by rw [hy,add_sub_cancel]⟩

set_option maxHeartbeats 1000000 in
lemma quotient_test (fq : FrobeniusQuotient) {l : ℕ} [Fact l.Prime]
    {A Y : Type} [AddCommGroup A] [AddCommGroup Y] [Finite A]
    (F : Y →+ Y) (div : Function.Surjective (fun y : Y => l • y))
    (j : A ≃+ F.ker) (Q : Fin r → A) (u : Fin r → Y)
    (hu : ∀ i, l • u i = (j (Q i)).val)
    (e : V l ≃+ Tor Y l) (g : V l ≃+ V l) (v : Fin r → V l)
    (hg : ∀ x, F (e x).val = (e (delta g x)).val)
    (hv : ∀ i, F (u i) = (e (v i)).val) :
    ¬ onto Q l ↔ deficient r l g v := by
  have finT : Finite (Tor Y l) := Finite.of_surjective e e.surjective
  have finK : Finite F.ker := Finite.of_surjective j j.surjective
  let T := Tor Y l
  let H := AddSubgroup.closure {w : T | ∃ z : T, F z = (w : Y)}
  obtain ⟨f,hf,kf,hf'⟩ := fq Y F l (Fact.out : l.Prime).one_lt.le div finT finK
  let q := f.comp j.toAddMonoidHom
  let m := (QuotientAddGroup.mk' H).comp e.toAddMonoidHom
  rw [deficient_iff]
  apply not_congr
  refine onto_iff_gen g v Q q m (hf.comp j.surjective)
    ((QuotientAddGroup.mk'_surjective H).comp e.surjective) ?_ ?_ ?_
  · intro x
    change f (j x) = 0 ↔ _
    rw [kf]
    constructor
    · rintro ⟨w,hw⟩
      obtain ⟨y,rfl⟩ := j.surjective w
      exact ⟨y,j.injective (by rw [map_nsmul,hw])⟩
    · rintro ⟨y,rfl⟩
      exact ⟨j y,(map_nsmul j l y).symm⟩
  · intro z
    let d := e.toAddMonoidHom.comp (delta g)
    have hH : H = d.range := by
      have eq : {w : T | ∃ u : T, F u = (w : Y)} = (d.range : Set T) := by
        ext w
        constructor
        · rintro ⟨u,hw⟩
          obtain ⟨x,rfl⟩ := e.surjective u
          exact ⟨x,Subtype.ext ((hg x).symm.trans hw)⟩
        · rintro ⟨x,rfl⟩
          exact ⟨e x,hg x⟩
      unfold H
      rw [eq,AddSubgroup.closure_eq]
    change (QuotientAddGroup.mk (e z) : T ⧸ H) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff,hH]
    exact ⟨fun ⟨x,hx⟩ => ⟨x,e.injective hx⟩,fun ⟨x,hx⟩ => ⟨x,congrArg e hx⟩⟩
  · intro i
    obtain ⟨w,hw,he⟩ := hf' (j (Q i)) (u i) (hu i)
    have eq : w = e (v i) := Subtype.ext (hw.trans (hv i))
    exact he.trans (congrArg (QuotientAddGroup.mk' H) eq)

set_option maxHeartbeats 1500000 in
lemma test [(Rational W).IsElliptic] (fq : FrobeniusQuotient) {p l : Nat.Primes}
    (D : Division P l) (R : Reduction W p.val) (hd : (red W p.val).Δ ≠ 0)
    (hl : ¬ p.val ∣ l.val)
    (hp : ∀ i, specialize R (Prime.PIT.Cyclic.emb p) (liftQ W (P i)) =
      incl W p.val (canonical p.val (P i))) :
    ¬ Cutoff.ok P l.val p.val ↔ D.toLayer.fails (Prime.PIT.Cyclic.F p) := by
  let ι := Prime.PIT.Cyclic.emb p
  let s := Prime.PIT.Cyclic.g p
  let σ := Prime.PIT.Cyclic.F p
  let a := specialize R ι
  -- Use geometric Frobenius minus the identity on all residue points.
  let F := residueAct W s - AddMonoidHom.id _
  have hs : IsGeoFrob s p.val := (exists_geoFrob p.val).choose_spec
  let j : Pt W p.val ≃+ F.ker := fixedEquiv W s hs
  have : Fact l.val.Prime := ⟨l.property⟩
  have := red_elliptic hd
  have : Finite (Pt W p.val) := ptFinite W p.val
  obtain ⟨e,he⟩ := specialized_basis P D R ι hd hl
  have heq : Cutoff.ok P l.val p.val ↔ onto (fun i => canonical p.val (P i)) l.val :=
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨p.property,h⟩⟩
  rw [heq]
  have eq (z : Geo W) : F (a z) = a (act W σ z - z) := by
    rw [map_sub]
    exact congrArg (fun w => w - a z) (equivariant R ι s z).symm
  refine quotient_test fq F (divisible (W.baseChange (k p.val)) l.property.ne_zero) j
    (fun i => canonical p.val (P i)) (fun i => a (D.Q i)) ?_ e (D.g σ) (D.v σ) ?_ ?_
  · intro i
    rw [← map_nsmul, D.divides]
    exact hp i
  · intro x
    change F (e x).val = (e (D.g σ x - x)).val
    rw [he,he]
    change F (a (D.t x)) = a (D.t _)
    rw [eq,D.onTorsion,map_sub D.t]
  · intro i
    rw [eq,D.onLifts,he]

end DivisionAux

open DivisionAux in
set_option maxHeartbeats 1000000 in
theorem good_reduction [(Rational W).IsElliptic] (D : Family P)
    (fq : FrobeniusQuotient) : ∃ B : Finset ℕ, Compatible P D B := by
  let B := W.Δ.natAbs.primeFactors ∪ Finset.univ.biUnion (fun i =>
    (px (P i)).den.primeFactors ∪ (py (P i)).den.primeFactors)
  refine ⟨B, fun p hp => ?_⟩
  have hd : (red W p.val).Δ ≠ 0 := by
    change (W.map (Int.castRingHom (ZMod p.val))).Δ ≠ 0
    rw [map_Δ]
    change (W.Δ : ZMod p.val) ≠ 0
    rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have he := (Rational W).isUnit_Δ.ne_zero
    rw [Rational,map_Δ] at he
    have hn : W.Δ ≠ 0 := fun e => he (by rw [e,map_zero])
    exact hp (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨p.property,by simpa using Int.natAbs_dvd_natAbs.mpr h,by simpa using hn⟩))
  obtain ⟨R⟩ := red_exists hd
  have h (i : Fin r) : valid p.val (P i) ∧
      specialize R (Prime.PIT.Cyclic.emb p) (liftQ W (P i)) =
        incl W p.val (canonical p.val (P i)) := by
    have hi : p.val ∉ (px (P i)).den.primeFactors ∪ (py (P i)).den.primeFactors :=
      fun h => hp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))
    apply rational
    · exact fun hx => hi (Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨p.property,hx,Rat.den_ne_zero _⟩))
    · exact fun hy => hi (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨p.property,hy,Rat.den_ne_zero _⟩))
  refine ⟨(pass_iff P 0 p.val).mpr ⟨hd,fun i => (h i).1,?_⟩,?_⟩
  · exact fun l hl h0 => (hl.pos.not_ge h0).elim
  · intro l hpl
    have hl : ¬ p.val ∣ l.val := fun h => hpl
      (Subtype.ext ((l.property.dvd_iff_eq p.property.ne_one).mp h).symm)
    exact ⟨unram P (D l) R hl, test P fq (D l) R hd hl (fun i => (h i).2)⟩

theorem compatible_family [(Rational W).IsElliptic] :
    ∃ (D : Family P) (B : Finset ℕ), Compatible P D B := by
  let D : Family P := fun l => Classical.choice (division_exists P l)
  exact ⟨D, good_reduction P D Conjectures.Erdos.Ea14FrobeniusQuotient⟩

end Artin
