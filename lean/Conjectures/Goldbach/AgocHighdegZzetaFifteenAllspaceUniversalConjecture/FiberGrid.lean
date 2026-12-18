import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.UnitGrid

/- Adapted from @zhengjieji, Seven, 13 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/
open Seven

-- FiberGrid
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Fifteen
noncomputable section

local instance : IsPrincipalIdealRing O := fifteen_pid

def unitRayGroup (m : ℕ) : Subgroup Oˣ := coneE (frozenLevel m) ⊓ (unitScaleHom m).range


section Projection

variable {D I : Finset ℕ} (hI : I ⊆ D)

def halfProject (hI : I ⊆ D) (i : I) : HalfRing D →+* ZMod i.val :=
  Pi.evalRingHom _ ((⟨i.val, hI i.property⟩ : D), (0:Fin 4))

def selectedPrime (φ : ∀ p : D, O →+* ZMod p.val) (hI : I ⊆ D) (i : I) : O →+* ZMod i.val :=
  φ ⟨i.val,hI i.property⟩

lemma halfProject_apply (φ : ∀ p : D, O →+* ZMod p.val) (i : I) (x : O) :
    halfProject hI i (splitTuple φ x) = selectedPrime φ hI i x := rfl

theorem halfProject_surjective :
    Function.Surjective (coordinateGroupMap (MonoidHom.id (HalfRing D)ˣ) (halfProject hI)) := by
  intro y
  let f : HalfRing D := fun p =>
    if h : p.1.val ∈ I then (y ⟨p.1.val,h⟩ : ZMod p.1.val) else 1
  have hu : IsUnit f := by
    apply Pi.isUnit_iff.mpr
    intro p
    unfold f
    split
    · exact Units.isUnit _
    · exact isUnit_one
  refine ⟨hu.unit, ?_⟩
  funext i
  apply Units.ext
  change ((if h : i.val ∈ I then ↑(y ⟨i.val,h⟩) else 1) : ZMod i.val) = ↑(y i)
  rw [dite_eq_left i.property]

theorem halfProject_stable (φ : ∀ p : D, O →+* ZMod p.val)
    (m : ℕ) (e : Oˣ) (he : e ∈ unitRayGroup m) :
    ∃ g : (coordinateGroupMap (unitScaleHom m) (selectedPrime φ hI)).range,
      ∀ i, halfProject hI i (splitTuple φ e) =
        (coordinateProjection (unitScaleHom m) (selectedPrime φ hI) i g : ZMod i.val) := by
  obtain ⟨v,hv⟩ := he.2
  rw [← hv]
  exact ⟨(coordinateGroupMap (unitScaleHom m) (selectedPrime φ hI)).rangeRestrict v,
    fun _ => rfl⟩

end Projection

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

abbrev modulus := coneLevel (frozenLevel m) q.D

def primary : (HalfRing q.D)ˣ := (splitTuple_unit q.φ (fun p => q.D_prime p p.property)
  (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).1.unit

def conjugate : (HalfRing q.D)ˣ := (splitTuple_unit q.φ (fun p => q.D_prime p p.property)
  (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).2.unit

def raySet (i : Fin 5) := coneRays q.A (q.hw i).unit q.primary q.conjugate

def hits (i : Fin 5) := q.cell.filter fun x => q.P i x ≠ 0

lemma hits_balanced (i : Fin 5) (x : O) (hx : x ∈ q.hits i) :
    ConeBalanced c C (8 * T) (x + shiftedPosition z q.b₀ i) := by
  refine q.hbal x (Finset.mem_filter.mp hx).1 _ ?_
  rw [add_sub_cancel_left]
  exact q.hpositions i

lemma hits_prime (i : Fin 5) (x : O) (hx : x ∈ q.hits i) :
    Prime (x + shiftedPosition z q.b₀ i) := q.P_prime _ _ (Finset.mem_filter.mp hx).2

theorem hits_on_ray (i : Fin 5) (x : O) (hx : x ∈ q.hits i)
    (hn : nrm q.modulus < nrm (x + shiftedPosition z q.b₀ i)) :
    qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i := by
  let b := shiftedPosition z q.b₀ i
  have hd : IsCoprime (x + b) q.modulus := by
    apply (q.hits_prime i x hx).coprime_iff_not_dvd.mpr
    intro hdiv
    have hpos : 0 < nrm q.modulus := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr q.hd)
    exact (not_le.mpr hn) (Nat.le_of_dvd hpos (by
      obtain ⟨u,hu⟩ := hdiv
      rw [hu,nrm_mul]
      exact dvd_mul_right _ _))
  have hU := (isUnit_qModMk_iff.mpr hd).map q.A.toRingHom
  change IsUnit (q.A _) at hU
  rw [q.hA, Prod.isUnit_iff, Prod.isUnit_iff] at hU
  let t := q.primary⁻¹ * hU.2.1.unit
  have hx' := (Finset.mem_filter.mp hx).2
  rw [P, ite_eq_left (Finset.mem_filter.mp hx).1, latticeWeight_ne_zero] at hx'
  obtain ⟨hh,he⟩ := (coneLattice_mem _ _ _ _).mp hx'.1
  apply (coneRays_mem_iff _ _ _ _ _).mpr
  refine ⟨t,?_⟩
  rw [q.hA]
  apply Prod.ext
  · exact (map_add _ _ _).trans ((congrArg (· + _) hh).trans (zero_add _))
  apply Prod.ext
  · change splitTuple q.φ (x + b) =
      (q.primary : HalfRing q.D) * ((↑q.primary⁻¹ : HalfRing q.D) * (splitTuple q.φ (x + b)))
    rw [← mul_assoc,q.primary.mul_inv,one_mul]
  · change splitTuple q.φ (starO (x+b)) =
      (q.conjugate : HalfRing q.D) * ((↑q.primary⁻¹ : HalfRing q.D) * splitTuple q.φ (x + b))
    apply q.primary.isUnit.mul_left_cancel
    rw [mul_left_comm (q.primary : HalfRing q.D), ← mul_assoc (q.primary : HalfRing q.D),
      q.primary.mul_inv, one_mul]
    change splitTuple q.φ z * splitTuple q.φ (starO (x+b)) =
      splitTuple q.φ (starO z) * splitTuple q.φ (x+b)
    rw [map_add, map_add, map_add]
    unfold b
    linear_combination -he - q.hcross i

variable {n : ℕ} (hl : principalGrid n ≤ spanI q.modulus) (hI : I ⊆ q.D)
    [∀ i : I, Fact i.val.Prime]

def probe (hl : principalGrid n ≤ spanI q.modulus) (hI : I ⊆ q.D) :
    Γ n →+ (∀ i : I, ZMod i.val) where
  toFun x i := halfProject hI i (rayParameter q.A q.primary (Ideal.Quotient.factor hl x))
  map_zero' := by funext i; simp [rayParameter]
  map_add' x y := by funext i; simp [rayParameter,mul_add]

lemma probe_mk (x : O) :
    q.probe hl hI (gridMap n x) = unitResidues (selectedPrime q.φ hI) z x := by
  funext i
  change halfProject hI i (rayParameter q.A q.primary (qModMk q.modulus x)) =
    selectedPrime q.φ hI i x / selectedPrime q.φ hI i z
  rw [rayParameter, q.hA, map_mul]
  let u := Units.map (halfProject hI i).toMonoidHom q.primary
  change (↑u⁻¹ : ZMod i.val) * selectedPrime q.φ hI i x =
    selectedPrime q.φ hI i x / (u : ZMod i.val)
  rw [eq_div_iff u.ne_zero, mul_comm (↑u⁻¹ : ZMod i.val), mul_assoc, u.inv_mul, mul_one]

lemma selectedPrime_ne (i : I) : selectedPrime q.φ hI i z ≠ 0 :=
  (q.primary.isUnit.map (halfProject hI i)).ne_zero

def probeShift (hI : I ⊆ q.D) (i : Fin 5) :=
  unitResidues (selectedPrime q.φ hI) z (shiftedPosition z q.b₀ i)

lemma probe_add (i : Fin 5) (x : O) :
    q.probe hl hI (gridMap n x) + q.probeShift hI i =
      fun j => halfProject hI j (rayParameter q.A q.primary
        (qModMk q.modulus (x + shiftedPosition z q.b₀ i))) := by
  rw [probeShift, ← q.probe_mk hl hI, ← map_add, ← map_add]
  rfl

lemma probe_unit (i : Fin 5) (x : O)
    (hx : qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i) :
    q.probe hl hI (gridMap n x) + q.probeShift hI i ∈ fiberUnits (fun j : I => ZMod j.val) := by
  rw [q.probe_add, fiber_units_mem]
  obtain ⟨r,hr⟩ := hx
  intro j
  rw [← hr, rayParameter_value]
  exact (r.isUnit.map _).ne_zero

lemma F_zero_outside (i : Fin 5) (y : Γ n)
    (hy : y ∉ (q.hits i).image (gridMap n)) : q.F n i y = 0 := by
  unfold F liftWeights
  refine Finset.sum_eq_zero fun x hx => ?_
  split
  · next he =>
    by_contra! hn
    exact hy (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hn⟩,he⟩)
  · rfl

lemma F_at_hit (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (i : Fin 5) (x : O) (hx : x ∈ q.hits i) : q.F n i (gridMap n x) = 1 := by
  obtain ⟨hx',hn⟩ := Finset.mem_filter.mp hx
  rw [F,lift_at _ _ _ (q.P_support i) x (fun t ht he => hi ht hx' he)]
  exact (q.P_indicator i x).resolve_left hn

lemma probe_support (i : Fin 5)
    (hs : ∀ x ∈ q.hits i, qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i)
    (y : Γ n)
    (hy : q.probe hl hI y + q.probeShift hI i ∉ fiberUnits (fun j : I => ZMod j.val)) :
    (q.F n i y : ℂ) = 0 := by
  apply Complex.ofReal_eq_zero.mpr
  apply q.F_zero_outside
  intro h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  exact hy (q.probe_unit hl hI i x (hs x hx))

lemma probe_mass [Fintype (Γ n)] (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (i : Fin 5)
    (hs : ∀ x ∈ q.hits i, qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i)
    (R : (∀ j : I, ZMod j.val) → ℝ) :
    (∑ y ∈ fiberUnits (fun j : I => ZMod j.val),
      fiberMass (q.probe hl hI) (q.probeShift hI i) (fun a => (q.F n i a : ℂ)) y * R y) =
      ∑ x ∈ q.hits i, R (fun j => halfProject hI j (rayParameter q.A q.primary
        (qModMk q.modulus (x + shiftedPosition z q.b₀ i)))) := by
  simp only [fiberMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  let t := (q.hits i).image (gridMap n)
  have hsub : t ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (by
    intro y _ hy
    simp [fiberPart, q.F_zero_outside i y hy])]
  unfold t
  have hj : Set.InjOn (gridMap n) (↑(q.hits i) : Set O) := hi.mono (Finset.filter_subset _ _)
  rw [Finset.sum_image hj]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [fiberPart,q.F_at_hit hi i x hx,Complex.ofReal_one,apply_ite (‖·‖ : ℂ → ℝ),
    norm_one,norm_zero,ite_pow,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq]
  rw [ite_eq_left (q.probe_unit hl hI i x (hs x hx)),q.probe_add]

theorem hits_on_ray_eventually {m : ℕ} {z : O} {ε δ c C : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ h : ℕ, ∀ S, ∀ q : ConeSelection m z ε δ c C T h S,
      ∀ i x, x ∈ q.hits i →
        qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i := by
  filter_upwards [shellBudget_small (show 0 < (8*c)^8 / 2 by positivity),
    eventually_ge_atTop 1] with T hT ht
  intro h S q i x hx
  apply q.hits_on_ray i x hx
  have hs : (nrm q.modulus : ℝ) ≤ (8*c)^8 / 2 * T := by
    rw [modulus,coneLevel_norm]
    exact (Nat.cast_le.mpr (splitCost_mono q.hS q.hD)).trans (q.hbudget.trans hT)
  have hbal := q.hits_balanced i x hx
  have hl := nrm_lower_of_le_emb (by positivity : 0 ≤ c * (8 * (T:ℝ))) (fun v => (hbal.2 v).1)
  rw [deg_eq, cone_degree, show c * (8 * (T:ℝ)) = (8*c) * T by ring, mul_pow] at hl
  apply Nat.cast_lt (α:=ℝ) |>.mp
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hp := pow_le_pow_right₀ ht' (by decide : 1 ≤ 8)
  rw [pow_one] at hp
  exact hs.trans_lt (lt_of_lt_of_le (by
    nlinarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (8*c)^8),
      show 0 < (8*c)^8 * T by positivity]) hl)

end ConeSelection
end
end Fifteen
end

-- FiberMassBound
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Fifteen
noncomputable section

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def stableBound (n : ℕ) [Fintype (Γ n)] (W : ℝ) : Prop :=
  (∀ i x, x ∈ q.hits i → qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i) ∧
  ∀ [Fintype (QMod q.modulus)ˣ] [Fintype (HalfRing q.D)ˣ] (i : Fin 5)
    (D : Set (QMod q.modulus)), (∀ a ∈ D, IsUnit a) →
    (∀ e ∈ unitRayGroup m, ∀ a, a * qModMk q.modulus e ∈ D ↔ a ∈ D) →
    (((q.hits i).filter (fun x => qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ D)).card : ℝ)
      ≤ (W * totalMass (q.F n) / Fintype.card (HalfRing q.D)ˣ) * rayVolume D

lemma ray_cost [Fintype (QMod q.modulus)ˣ] [Fintype (HalfRing q.D)ˣ] :
    (qTotient q.modulus : ℝ) * Real.log (shellX T : ℝ) =
      coneCost (frozenLevel m) q.D (shellX T) * Fintype.card (HalfRing q.D)ˣ := by
  let _ : Finite (O ⧸ frozenLevel m) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (frozenLevel_ne m)).ne'
  let _ : Fintype (O ⧸ frozenLevel m)ˣ := Fintype.ofFinite _
  rw [coneCRT_card q.A q.hd, coneCost, Nat.card_eq_fintype_card,
    ← Nat.cast_pow, ← halfRing_units_card q.D q.D_prime, Nat.card_eq_fintype_card,
    Nat.cast_mul, Nat.cast_pow]
  ring

theorem shell_le_mass (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hd : 0 < δ) (hh : 4*δ*T ≤ h) (n : ℕ) [Fintype (Γ n)] :
    (shellX T : ℝ) ≤ (2/δ)^8 * q.price * totalMass (q.F n) := by
  have hl : 5 * (1 - 2 * ε) * (h:ℝ)^8 ≤ (1 + ε) * q.price * totalMass (q.F n) := by
    rw [F_mass, price, ← mul_assoc]
    exact q.hmass
  have hh₀ : (h:ℝ)^8 ≤ q.price * totalMass (q.F n) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
    rw [← mul_assoc (1+ε) q.price]
    refine le_trans ?_ hl
    exact mul_le_mul_of_nonneg_right (by linarith only [he']) (by positivity)
  have hm : 8*(T:ℝ) ≤ 2/δ*h := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith only [hh]
  rw [shellX, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact (pow_le_pow_left₀ (by positivity) hm 8).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hh₀ (by positivity))


end ConeSelection
end
end Fifteen
end
