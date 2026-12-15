import Conjectures.Goldbach.Anon16Fermat7p11.Part7QBase
import Conjectures.Goldbach.Anon16Fermat7p11.Part7QDescent

noncomputable section
namespace F711.D0
open NumberField FractionalIdeal
open scoped nonZeroDivisors
section
variable {E : Type} [Field E] [NumberField E]

theorem fi_square_inj {I J : FI E} (h : I^2 = J^2) : I = J := by
  have he : I.val^2 = J.val^2 := congrArg Units.val h
  apply Units.ext
  refine (finprod_heightOneSpectrum_factorization' E I.ne_zero).symm.trans
    (Eq.trans ?_ (finprod_heightOneSpectrum_factorization' E J.ne_zero))
  apply finprod_congr
  intro v
  have hv := congrArg (count E v) he
  rw [count_pow,count_pow] at hv
  exact congrArg ((v.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ^ ·)
    (mul_left_cancel₀ (by norm_num : (↑(2:ℕ):ℤ) ≠ 0) hv)

theorem ideal_of_unit (u : (𝓞 E)ˣ) : principal E (incl E u) = 1 := by
  apply Units.ext
  change spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E u.val) = 1
  rw [← coeIdeal_span_singleton,Ideal.span_singleton_eq_top.mpr u.isUnit,
    coeIdeal_top]

theorem class_unique {x y : Eˣ} {I J : FI E}
    (hx : I^2 = principal E x) (hy : J^2 = principal E y)
    (h : (↑x : SC Eˣ) = ↑y) : ClassGroup.mk E I = ClassGroup.mk E J := by
  obtain ⟨z,hz⟩ := QuotientGroup.eq.mp h
  change z^2 = x⁻¹ * y at hz
  have he : I * principal E z = J := by
    apply fi_square_inj
    rw [mul_pow,hx,hy,← map_pow,hz,← map_mul,mul_inv_cancel_left]
  rw [← he,map_mul,(principal_trivial E _).mpr ⟨z,rfl⟩,mul_one]

variable [Algebra K E] [Module.Finite K E]

/-- A generator of a squared ideal can be multiplied by a base unit to
make its norm a square. This uses principality only in the cubic field. -/
theorem adjust_norm (hd : Module.finrank K E = 11)
    (I : Ideal (𝓞 E)) (x : 𝓞 E) (hx : I^2 = Ideal.span {x}) :
    ∃ u : (𝓞 E)ˣ, IsSquare (Algebra.norm K ((x:E) * (incl E u : E))) := by
  let : IsPrincipalIdealRing (𝓞 K) := pid_base
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal (Ideal.relNorm (𝓞 K) I)
  have he := congrArg (Ideal.relNorm (𝓞 K)) hx
  rw [map_pow, Ideal.relNorm_singleton, ha, Ideal.span_singleton_pow] at he
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he.symm
  have hv := congrArg (algebraMap (𝓞 K) K) hu
  rw [map_mul, Algebra.algebraMap_intNorm (L := E), map_pow] at hv
  let w := Units.map (algebraMap (𝓞 K) (𝓞 E) : (𝓞 K) →* 𝓞 E) u
  refine ⟨w,?_⟩
  change IsSquare (Algebra.norm K ((x:E) * algebraMap K E (algebraMap (𝓞 K) K u.val)))
  rw [map_mul, Algebra.norm_algebraMap,hd]
  refine (isSquare_iff_exists_sq _).mpr ⟨algebraMap (𝓞 K) K a *
    algebraMap (𝓞 K) K u.val ^ 5,?_⟩
  rw [mul_pow,← hv]
  ring

set_option maxHeartbeats 350000 in
theorem lift_two (hd : Module.finrank K E = 11) (c : ClTwo E) :
    ∃ (x : Eˣ) (I : FI E), I^2 = principal E x ∧ ClassGroup.mk E I = c.val ∧
      normSC K E (↑x) = 1 := by
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective c.val
  have hh : ClassGroup.mk0 (J^2) = 1 := by rw [map_pow,hJ,c.prop]
  have principal_rep (A : (Ideal (𝓞 E))⁰) (h : ClassGroup.mk0 A = 1) :
      ∃ a, A.val = Ideal.span {a} := by
    have := (ClassGroup.mk0_eq_one_iff A.prop).mp h
    exact Submodule.IsPrincipal.principal A.val
  obtain ⟨a,ha⟩ := principal_rep (J^2) hh
  change J.val ^ 2 = Ideal.span {a} at ha
  have hn : a ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 2 (nonZeroDivisors.coe_ne_zero J)) (by
      rw [ha,Ideal.span_singleton_eq_bot.mpr rfl]; rfl)
  obtain ⟨u,hu⟩ := adjust_norm hd J.val a ha
  let x := Units.mk0 (algebraMap (𝓞 E) E a)
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hn)
  refine ⟨x * incl E u, FractionalIdeal.mk0 E J, ?_, (ClassGroup.mk_mk0 E J).trans hJ,
    square_norm (x * incl E u) hu⟩
  rw [map_mul,ideal_of_unit,mul_one]
  apply Units.ext
  change (J.val : FractionalIdeal (𝓞 E)⁰ E)^2 = spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E a)
  rw [← coeIdeal_pow,ha,coeIdeal_span_singleton]

set_option maxHeartbeats 350000 in
theorem reverse_embedding (hd : Module.finrank K E = 11) :
    Nonempty ((ClTwo E × (unitNorm K E).ker) ↪ Global K E) := by
  classical
  choose x I hI hc hn using lift_two hd
  have hu (u : USC E) : ∃ z : Eˣ, (↑z : SC Eˣ) = fromUnit E u ∧ principal E z = 1 := by
    induction u using QuotientGroup.induction_on with
    | _ u => exact ⟨incl E u,rfl,ideal_of_unit u⟩
  choose z hz hz' using hu
  let A := ClTwo E × (unitNorm K E).ker
  let w (a : A) := x a.1 * z a.2.val
  have hw (a : A) : (↑(w a) : SC Eˣ) = ↑(x a.1) * fromUnit E a.2.val := by
    unfold w
    rw [QuotientGroup.mk_mul,hz]
  have he (a : A) : I a.1 ^ 2 = principal E (w a) := by
    unfold w
    rw [map_mul,hz',mul_one,hI]
  let g : A → Global K E := fun a => ⟨↑(w a), by
    rw [hw,map_mul,hn,← norm_of_unit,MonoidHom.mem_ker.mp a.2.prop,map_one,one_mul],
    by rw [push_mk]; exact (trivial_iff _).mpr ⟨_,he a⟩⟩
  refine ⟨⟨g,?_⟩⟩
  intro a b h
  have h' : (↑(w a) : SC Eˣ) = ↑(w b) := congrArg Subtype.val h
  have hc' := class_unique (he a) (he b) h'
  rw [hc,hc] at hc'
  have hab : a.1 = b.1 := Subtype.ext hc'
  rw [hw,hw,hab] at h'
  refine Prod.ext hab (Subtype.ext (div_eq_one.mp (fromUnit_trivial E _ ?_)))
  rw [map_div,mul_left_cancel h',div_self']

end

local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

/-- Exact size before imposing local conditions. -/
theorem global_card : Nat.card (Global K L) = Nat.card (ClTwo L) * 32768 := by
  refine le_antisymm global_bound ?_
  have := finite_global
  obtain ⟨f⟩ := reverse_embedding relative_degree
  have h := Nat.card_le_card_of_injective f f.injective
  rwa [Nat.card_prod,relative_unit_classes] at h

end F711.D0
end
