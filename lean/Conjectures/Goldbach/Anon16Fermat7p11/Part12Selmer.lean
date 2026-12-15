import Conjectures.Goldbach.Anon16Fermat7p11.Part5ZCertificate
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QWitness
import Conjectures.Goldbach.Anon16Fermat7p11.Part9LCertificate

noncomputable section
namespace F711.Dyadic
open D0 NumberField
open scoped Polynomial

section
variable (E : Type) [Field E]

abbrev Residue := 𝓞 E ⧸ Ideal.span {(2 : 𝓞 E)}
abbrev red : 𝓞 E →+* Residue E := Ideal.Quotient.mk _

def unitRed : USC E →* SC (Residue E)ˣ :=
  push (Units.map (red E : 𝓞 E →* Residue E))

/-- A square class with an integral representative reducing to a square unit. -/
def good (x : SC Eˣ) : Prop :=
  ∃ (r : 𝓞 E) (hr : (r:E) ≠ 0) (w : (Residue E)ˣ),
    red E r = (w : Residue E)^2 ∧ x = ↑(Units.mk0 (r:E) hr)

variable {E}

theorem good_div {x y : SC Eˣ} (hx : good E x) (hy : good E y) : good E (x/y) := by
  obtain ⟨r,hr,w,hw,rfl⟩ := hx
  obtain ⟨s,hs,v,hv,rfl⟩ := hy
  have inv (u : Eˣ) : (↑u : SC Eˣ)⁻¹ = ↑u := by
    apply inv_eq_of_mul_eq_one_right
    rw [← sq,← QuotientGroup.mk_pow]
    exact (trivial_iff _).mpr ⟨u,rfl⟩
  have hne : ((r*s:𝓞 E):E) ≠ 0 := by simpa using mul_ne_zero hr hs
  refine ⟨r*s,hne,w*v,by rw [map_mul,hw,hv,Units.val_mul,mul_pow],?_⟩
  rw [div_eq_mul_inv,inv,← QuotientGroup.mk_mul]
  exact congrArg (QuotientGroup.mk (s := (powMonoidHom (α := Eˣ) 2).range))
    (Units.ext (by rfl))

theorem red_of_good (u : USC E) (h : good E (fromUnit E u)) : unitRed E u = 1 := by
  induction u using QuotientGroup.induction_on with
  | _ u =>
    obtain ⟨r,hr,w,hw,he⟩ := h
    obtain ⟨z,hz⟩ := QuotientGroup.eq.mp (show (↑(incl E u) : SC Eˣ) = _ from he)
    have hze : (z:E)^2 = (((u⁻¹ : (𝓞 E)ˣ).val*r:𝓞 E):E) := congrArg Units.val hz
    let a : 𝓞 E := ⟨z, IsIntegral.of_pow (by decide : 0 < 2)
      (hze ▸ ((u⁻¹ : (𝓞 E)ˣ).val*r:𝓞 E).prop)⟩
    have ha : a^2 = (u⁻¹ : (𝓞 E)ˣ).val*r := RingOfIntegers.ext hze
    let f := Units.map (red E : 𝓞 E →* Residue E)
    have hq : (red E a)^2 = (f u⁻¹ : (Residue E)ˣ).val * (w : Residue E)^2 := by
      rw [← map_pow,ha,map_mul,hw]; rfl
    have hu : IsUnit (red E a) := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
      (hq.symm ▸ (f u⁻¹).isUnit.mul (w.isUnit.pow 2))
    have hh : hu.unit^2 = f u⁻¹ * w^2 := Units.ext hq
    change (↑(f u) : SC (Residue E)ˣ) = 1
    apply (trivial_iff _).mpr
    refine ⟨w / hu.unit, ?_⟩
    rw [div_pow,hh,map_inv]
    rw [div_eq_iff_eq_mul, ← mul_assoc, mul_inv_cancel, one_mul]

end

section
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def relativeRed : (unitNorm F E).ker →* SC (Residue E)ˣ :=
  (unitRed E).comp (unitNorm F E).ker.subtype

omit [NumberField F] in
/-- Compare two classes in a common ideal-class fiber. Their quotient comes
from a relative unit whose reduction is square. -/
theorem good_bound {ι : Type} (g : ι → Global F E) (hi : Function.Injective g)
    (hg : ∀ x, good E (g x).val) (hc : Nat.card (unitNorm F E).ker = 32768) :
    Nat.card ι * Nat.card (relativeRed F E).range ≤ Nat.card (ClTwo E) * 32768 := by
  classical
  let : Finite (unitNorm F E).ker := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  choose z I hz hI hcl using (fun i => half_class F E (g i))
  let c : ι → ClTwo E := fun i => ⟨ClassGroup.mk E (I i), hcl i⟩
  have b : ∀ t : Set.range c, ∃ x, c x = t.val := fun t => t.prop
  choose a ha using b
  let idx (x : ι) : Set.range c := ⟨c x,x,rfl⟩
  have fiber (x : ι) :
      ∃ u : (relativeRed F E).ker, fromUnit E u.val.val = (g x).val / (g (a (idx x))).val := by
    let y := a (idx x)
    have he : c y = c x := ha (idx x)
    obtain ⟨v,hv⟩ := same_half E _ _ _ _ (hI x) (hI y) (congrArg Subtype.val he.symm)
    rw [← hz x, ← hz y] at hv
    have hv' : unitNorm F E v = 1 := by
      apply fromUnit_trivial
      rw [norm_of_unit, hv, map_div, (g x).prop.1, (g y).prop.1, div_one]
    exact ⟨⟨⟨v,hv'⟩,red_of_good v (hv.symm ▸ good_div (hg x) (hg y))⟩,hv⟩
  choose u hu using fiber
  let f : ι → ClTwo E × (relativeRed F E).ker := fun x => (c x, u x)
  have hf : Function.Injective f := by
    intro x y h
    obtain ⟨h₁,h₂⟩ : c x = c y ∧ u x = u y := Prod.mk.inj h
    have he := hu x
    rw [h₂, hu y, show idx x = idx y from Subtype.ext h₁] at he
    exact hi (Subtype.ext (div_left_inj.mp he.symm))
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod] at h
  have hq := (relativeRed F E).ker.card_eq_card_quotient_mul_card_subgroup
  rw [hc, Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv, mul_comm] at hq
  rw [hq,← mul_assoc]
  exact Nat.mul_le_mul_right _ h

end

section
variable {E : Type} [Field E]

def SquareModTwo (x : E) : Prop := good E (Descent.sc x).toMul

theorem square_of_scaled {x z : E} (hx : x ≠ 0) (hz : z ≠ 0) {r : 𝓞 E}
    (he : x*z^2 = (r:E)) (w : (Residue E)ˣ) (hw : red E r = (w : Residue E)^2) :
    SquareModTwo x := by
  have hr : (r:E) ≠ 0 := he ▸ mul_ne_zero hx (pow_ne_zero _ hz)
  refine ⟨r,hr,w,hw,?_⟩
  have h : Descent.sc (r:E) = Descent.sc x := by
    rw [← he,Descent.sc_mul hx (pow_ne_zero _ hz), Descent.sc_sq]
    exact add_zero (Descent.sc x)
  rw [← h, Descent.sc, dite_eq_right hr]
  rfl

theorem good_neg {x : Descent.SC E} (h : good E x.toMul) : good E (-x).toMul := by
  have he := Descent.sc_even x
  rw [two_smul ℕ x] at he
  have hv : x = -x := (eq_neg_iff_add_eq_zero (a := x) (b := x)).mpr he
  rwa [← hv]

end

private theorem le_two {a b n : ℕ} (ha : 0 < a) (hb : a * 16384 ≤ b)
    (h : n * b ≤ a * 32768) : n ≤ 2 :=
  Nat.le_of_mul_le_mul_right (h.trans (by
    rw [show 32768 = 16384*2 by decide, ← mul_assoc, mul_comm 2 b]
    exact Nat.mul_le_mul_right 2 hb)) ((Nat.mul_pos ha (by decide)).trans_le hb)

def LocalC : Prop :=
  ∀ u v : K[X], u.Monic → IsCoprime c3 u → u ∣ c3 - v^2 → u.natDegree ≤ 5 →
    SquareModTwo (Descent.candidate u)

theorem boundC (hr : Nat.card (ClTwo Descent.L) * 16384 ≤
    Nat.card (relativeRed K Descent.L).range) (hl : LocalC) : Nat.card Descent.imageC ≤ 2 := by
  apply le_two Descent.class_two_positive hr
  refine good_bound K Descent.L Descent.embedGlobal Descent.embedGlobal_injective
    ?_ Descent.relative_unit_classes
  intro x
  obtain ⟨P,hP⟩ := x.prop
  obtain ⟨u,v,hu,hc,hv,hb,_,he⟩ := Descent.small_candidate P
  change good Descent.L x.val.toMul
  rw [← hP,he]
  exact hl u v hu hc hv hb

def LocalD4 : Prop :=
  ∀ u v : K[X], u.Monic → IsCoprime d4 u → u ∣ d4 - v^2 → u.natDegree ≤ 5 →
    SquareModTwo (D4.candidate u)

theorem boundD4 (hr : Nat.card (ClTwo D4.L) * 16384 ≤
    Nat.card (relativeRed K D4.L).range) (hl : LocalD4) : Nat.card D4.M ≤ 2 := by
  let : Nonempty (ClTwo D4.L) := ⟨⟨1,one_pow _⟩⟩
  apply le_two Nat.card_pos hr
  refine good_bound K D4.L D4.globalMap D4.globalMap_injective ?_ D4.relative_unit_classes
  intro x
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective x
  change good D4.L (D4.δ P).toMul
  obtain ⟨u,v,hu,hb,_,hc,hv,he⟩ := reduced_pair Descent.d4_irreducible D4.degree P
  rcases he with e|e
  · rw [e,D4.pair_image hu hc hv]
    exact hl u v hu hc hv hb
  rw [e,map_neg,D4.pair_image hu hc hv]
  exact good_neg (hl u v hu hc hv hb)

local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

def LocalD0 : Prop :=
  ∀ u v : K[X], u.Monic → IsCoprime d0 u → u ∣ d0 - v^2 → u.natDegree ≤ 5 →
    SquareModTwo (signed u)

theorem doubleD0 (hr : Nat.card (ClTwo L) * 32768 ≤ Nat.card (relativeRed K L).range)
    (hl : LocalD0) (P : Jac d0) : ∃ Q : Jac d0, P = 2 • Q := by
  classical
  choose c hc using image_global
  let g : Set.range δ → Global K L := fun x => c x.prop.choose
  have hg (x : Set.range δ) : (g x).val = x.val.toMul := (hc _).trans
    (congrArg Additive.toMul x.prop.choose_spec)
  have hi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Additive.toMul.injective
    rw [← hg,← hg,h]
  have ht (x : Set.range δ) : good L (g x).val := by
    obtain ⟨X,hX⟩ := x.prop
    rw [hg,← hX]
    obtain ⟨u,v,hu,hb,_,ha,hv,he⟩ := reduced_pair Descent.d0_irreducible d0_degree X
    rcases he with e|e
    · rw [e,pair_image hu ha hv]
      exact hl u v hu ha hv hb
    rw [e,map_neg,pair_image hu ha hv]
    exact good_neg (hl u v hu ha hv hb)
  have b := good_bound K L g hi ht relative_unit_classes
  let : Nonempty (ClTwo L) := ⟨⟨1,one_pow _⟩⟩
  have hp : 0 < Nat.card (relativeRed K L).range := (Nat.mul_pos Nat.card_pos (by decide)).trans_le hr
  have hle : Nat.card (Set.range δ) ≤ 1 := Nat.le_of_mul_le_mul_right
    (b.trans (hr.trans_eq (one_mul _).symm)) hp
  let := finite_global
  have hf : Finite (Set.range δ) := Finite.of_injective _ hi
  exact (kernel P).mp ((Set.ncard_le_one_iff (Set.range δ).toFinite).mp hle
    ⟨P,rfl⟩ ⟨0,map_zero _⟩)

end F711.Dyadic
end
