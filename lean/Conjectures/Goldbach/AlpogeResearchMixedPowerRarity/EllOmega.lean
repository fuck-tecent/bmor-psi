import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationFields

/- EllOmegaDefs -/
section

/-! Constant points on the Mordell cubic, via the affine base change map. -/
namespace MixPow.Ell
open WeierstrassCurve
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem mordell_ext (F : Type*) [Field F] [Algebra ℂ F] :
    (mordell (1:ℂ)).baseChange F = mordell (1:F) := by
  simp [mordell, Affine.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem emb_nonsingular (x y : ℂ) :
    (mordell (1:K)).Nonsingular (algebraMap ℂ K x) (algebraMap ℂ K y) ↔
      (mordell (1:ℂ)).Nonsingular x y := by
  rw [← mordell_ext K]
  exact Affine.map_nonsingular _ (algebraMap ℂ K).injective x y

variable [DecidableEq K]

private def transport {F : Type*} [Field F] [DecidableEq F] {W V : Affine F} (e : W = V) :
    W.Point →+ V.Point := by
  subst V
  exact AddMonoidHom.id _

private theorem transport_some {F : Type*} [Field F] [DecidableEq F] {W V : Affine F}
    (e : W = V) {x y : F} (h : W.Nonsingular x y) :
    transport e (.some x y h) = .some x y (e ▸ h) := by
  subst V
  rfl

def emb : EP (1:ℂ) →+ EP (1:K) :=
  (transport (mordell_ext K)).comp
    ((Affine.Point.map (W' := mordell (1:ℂ)) (Algebra.ofId ℂ K)).comp
      (transport (mordell_ext ℂ).symm))

theorem emb_some {x y : ℂ} (h : (mordell (1:ℂ)).Nonsingular x y) :
    emb (K := K) (.some x y h) = .some (algebraMap ℂ K x) (algebraMap ℂ K y)
      ((emb_nonsingular x y).mpr h) := by
  simp only [emb, AddMonoidHom.comp_apply, transport_some, Affine.Point.map_some]
  rfl

end
end MixPow.Ell

end

/- EllOmegaTangent -/
section

/-! The two components of the tangent vector. The second component
determines its coefficient even at a point of order two. -/

namespace MixPow.Ell.Omega
open KaehlerDifferential
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

def form (x y : K) : Ω[K⁄ℂ] := (2*y)⁻¹ • D ℂ K x

def Tangent (x y : K) (w : Ω[K⁄ℂ]) : Prop :=
  D ℂ K x = (2*y) • w ∧ D ℂ K y = (3*x^2) • w

omit [Algebra ℂ K] in
theorem equation {x y : K} (h : (mordell (1:K)).Nonsingular x y) : y^2 = x^3 + 1 := by
  simpa [WeierstrassCurve.Affine.equation_iff, mordell] using h.1

theorem D_sq (x : K) : D ℂ K (x^2) = (2*x) • D ℂ K x := by
  rw [Derivation.leibniz_pow]
  norm_num
  module

theorem D_cube (x : K) : D ℂ K (x^3) = (3*x^2) • D ℂ K x := by
  rw [Derivation.leibniz_pow]
  norm_num
  module

theorem D_two : D ℂ K 2 = 0 := by simpa using (D ℂ K).map_natCast 2

theorem D_three : D ℂ K 3 = 0 := by simpa using (D ℂ K).map_natCast 3

variable {x y : K}

theorem tangent (h : (mordell (1:K)).Nonsingular x y) : Tangent x y (form x y) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have de := congrArg (D ℂ K) (equation h)
  rw [D_sq, map_add, Derivation.map_one_eq_zero, add_zero, D_cube] at de
  by_cases hy : y = 0
  · subst y
    have hx : 3*x^2 ≠ 0 := by
      simpa [mordell] using
        ((WeierstrassCurve.Affine.nonsingular_iff' ..).mp h).2
    have dx : D ℂ K x = 0 := (smul_right_inj hx).mp (by simpa using de.symm)
    simp [Tangent, form, dx]
  · have hy' : 2*y ≠ 0 := mul_ne_zero (by norm_num) hy
    have dx : D ℂ K x = (2*y) • form x y := (smul_inv_smul₀ hy' _).symm
    refine ⟨dx, (smul_right_inj hy').mp ?_⟩
    rw [de, dx, smul_comm]

theorem form_unique (h : (mordell (1:K)).Nonsingular x y) {w : Ω[K⁄ℂ]}
    (hw : Tangent x y w) : form x y = w := by
  obtain ⟨dx, dy⟩ := tangent h
  have hh : 3*x^2 ≠ 0 ∨ 2*y ≠ 0 := by
    simpa [mordell] using ((WeierstrassCurve.Affine.nonsingular_iff' ..).mp h).2
  exact hh.elim (fun e => (smul_right_inj e).mp (dy.symm.trans hw.2))
    (fun e => (smul_right_inj e).mp (dx.symm.trans hw.1))

end
end MixPow.Ell.Omega

end

/- EllOmegaChord -/
section

/-! Differentiate the secant and tangent formulas on the cubic.
No coordinate of the third intersection is divided out. -/

namespace MixPow.Ell.Omega
open KaehlerDifferential
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K] {x y u v l : K} {w z : Ω[K⁄ℂ]}

theorem secant (h : Tangent x y w) (g : Tangent u v z) (hx : x ≠ u)
    (he : y - v = l*(x-u)) (hp : l*(y+v) = x^2+x*u+u^2) :
    D ℂ K l = (x-(l^2-x-u)) • w + (u-(l^2-x-u)) • z := by
  have hx1 : 3*x^2 - 2*l*y = (x-u)*(x-(l^2-x-u)) := by
    linear_combination -hp - l*he
  have hx2 : 3*u^2 - 2*l*v = (u-x)*(u-(l^2-x-u)) := by
    linear_combination -hp + l*he
  have hd := congrArg (D ℂ K) he
  rw [Derivation.leibniz, map_sub, map_sub, h.1, h.2, g.1, g.2] at hd
  apply (smul_right_inj (sub_ne_zero.mpr hx)).mp
  calc
    _ = (3*x^2) • w - (3*u^2) • z - l • ((2*y) • w - (2*v) • z) := by rw [hd]; abel
    _ = (3*x^2 - 2*l*y) • w - (3*u^2 - 2*l*v) • z := by module
    _ = _ := by rw [hx1, hx2]; module

theorem doubling (h : Tangent x y w) (hy : 2*y ≠ 0) (hp : l*(2*y) = 3*x^2) :
    D ℂ K l = (x-(l^2-x-x)) • w + (x-(l^2-x-x)) • w := by
  have hd := congrArg (D ℂ K) hp
  rw [Derivation.leibniz, Derivation.leibniz, D_two, smul_zero, add_zero,
    Derivation.leibniz, D_three, smul_zero, add_zero, D_sq, h.1, h.2] at hd
  apply (smul_right_inj hy).mp
  calc
    _ = (3:K) • (2*x) • (2*y) • w - l • (2:K) • (3*x^2) • w := by rw [← hd]; abel
    _ = _ := by rw [← hp]; module

theorem third (h : Tangent x y w) (g : Tangent u v z)
    (he : y - v = l*(x-u)) (hp : l*(y+v) = x^2+x*u+u^2)
    (hd : D ℂ K l = (x-(l^2-x-u)) • w + (u-(l^2-x-u)) • z) :
    Tangent (l^2-x-u) (-(l*((l^2-x-u)-x)+y)) (w+z) := by
  let r := l^2-x-u
  let s := -(l*(r-x)+y)
  have hs : l*(x-r)-y = s := by unfold s; ring
  have hs' : l*(u-r)-v = s := by unfold s; linear_combination he
  have hr : D ℂ K r = (2*s) • (w+z) := by
    change D ℂ K (l^2-x-u) = _
    rw [map_sub, map_sub, D_sq, hd, h.1, g.1]
    calc
      _ = (2*(l*(x-r)-y)) • w + (2*(l*(u-r)-v)) • z := by unfold r; module
      _ = _ := by rw [hs, hs', smul_add]
  refine ⟨hr, ?_⟩
  have h₁ : (x-r)^2 + 2*l*(y-s) - 3*x^2 = 3*r^2 := by
    unfold s r
    linear_combination 2*hp + 2*l*he
  have h₂ : (x-r)*(u-r) - 2*l*s = 3*r^2 := by
    unfold s r
    linear_combination hp + l*he
  change D ℂ K (-(l*(r-x)+y)) = (3*r^2) • (w+z)
  rw [map_neg, map_add, Derivation.leibniz, map_sub, hr, h.1, h.2, hd]
  calc
    _ = ((x-r)^2 + 2*l*(y-s) - 3*x^2) • w + ((x-r)*(u-r) - 2*l*s) • z := by
      unfold r
      module
    _ = _ := by rw [h₁, h₂, smul_add]

end
end MixPow.Ell.Omega

end

/- EllOmegaHom -/
section

/-! The invariant differential as a homomorphism on affine points
with the point at infinity sent to zero. -/
namespace MixPow.Ell
open KaehlerDifferential
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

namespace Omega

def eval : EP (1:K) → Ω[K⁄ℂ]
  | .zero => 0
  | .some x y _ => form x y

variable [DecidableEq K] {x y u v : K}

open WeierstrassCurve in
private theorem form_add (h : (mordell (1:K)).Nonsingular x y)
    (g : (mordell (1:K)).Nonsingular u v)
    (hne : ¬(x = u ∧ y = (mordell (1:K)).negY u v)) :
    let l := (mordell (1:K)).slope x u y v
    form ((mordell (1:K)).addX x u l) ((mordell (1:K)).addY x u y l) =
      form x y + form u v := by
  dsimp only
  apply form_unique (Affine.nonsingular_add h g hne)
  simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
    zero_mul, sub_zero, add_zero]
  let l := (mordell (1:K)).slope x u y v
  by_cases hx : x = u
  · subst u
    have hy : y ≠ (mordell (1:K)).negY x v := fun e => hne ⟨rfl, e⟩
    have hy' := (Affine.Y_eq_of_X_eq h.1 g.1 rfl).resolve_right hy
    subst v
    have h2 : 2*y ≠ 0 := by
      rw [two_mul, ← sub_neg_eq_add]
      exact sub_ne_zero.mpr (by simpa [mordell] using hy)
    have hsl : l*(2*y) = 3*x^2 := by
      unfold l
      rw [Affine.slope_of_Y_ne rfl hy]
      simp only [Affine.negY, zero_mul, mul_zero, sub_zero, add_zero,
        sub_neg_eq_add, ← two_mul]
      exact div_mul_cancel₀ _ h2
    have hr : l*(y+y) = x^2+x*x+x^2 := by linear_combination hsl
    exact third (tangent h) (tangent h) (by ring) hr (doubling (tangent h) h2 hsl)
  · have he : y-v = l*(x-u) := by
      unfold l
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    have hp : l*(y+v) = x^2+x*u+u^2 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
      linear_combination equation h - equation g - (y+v)*he
    exact third (tangent h) (tangent g) he hp (secant (tangent h) (tangent g) hx he hp)

open WeierstrassCurve in
theorem eval_add (P Q : EP (1:K)) : eval (P+Q) = eval P + eval Q := by
  cases P with
  | zero => exact (zero_add (eval Q)).symm
  | some x y h =>
    cases Q with
    | zero => exact (add_zero (form x y)).symm
    | some u v g =>
      by_cases e : x = u ∧ y = (mordell (1:K)).negY u v
      · rw [Affine.Point.add_of_Y_eq e.1 e.2]
        change 0 = form x y + form u v
        rw [e.1, e.2]
        simp [form, mul_neg]
      · rw [Affine.Point.add_some e]
        exact form_add h g e

end Omega

variable [DecidableEq K]

def omega : EP (1:K) →+ Ω[K⁄ℂ] where
  toFun := Omega.eval
  map_zero' := rfl
  map_add' := Omega.eval_add

theorem omega_some {x y : K} (h : (mordell (1:K)).Nonsingular x y) :
    omega (.some x y h) = (2*y)⁻¹ • D ℂ K x := rfl

end
end MixPow.Ell

end

/- EllOmega -/
section

/-! The kernel consists of the complex points. The differential criterion
for algebraicity is from OAI.NumberTheory.Transcendence.Fields. -/

namespace MixPow.Ell
open KaehlerDifferential
noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

theorem exists_const_of_D_eq_zero {x : K} (h : D ℂ K x = 0) :
    ∃ c : ℂ, algebraMap ℂ K c = x := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hx : x ∈ algebraicClosure ℂ K :=
    mem_algebraicClosure_iff.mpr (OAI.NumberTheory.Transcendence.Fields.D_eq_zero.mp h)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure ℂ K)] at hx
  exact IntermediateField.mem_bot.mp hx

variable [DecidableEq K]

theorem exists_const_of_omega_eq_zero {P : EP (1:K)} (h : omega P = 0) :
    ∃ Q : EP (1:ℂ), emb Q = P := by
  cases P with
  | zero => exact ⟨0, map_zero emb⟩
  | some x y g =>
    change Omega.form x y = 0 at h
    obtain ⟨dx, dy⟩ := Omega.tangent g
    rw [h, smul_zero] at dx dy
    obtain ⟨a, rfl⟩ := exists_const_of_D_eq_zero dx
    obtain ⟨b, rfl⟩ := exists_const_of_D_eq_zero dy
    exact ⟨.some a b ((emb_nonsingular a b).mp g), emb_some _⟩

theorem omega_emb (P : EP (1:ℂ)) : omega (emb (K := K) P) = 0 := by
  cases P with
  | zero => exact (congrArg omega (map_zero emb)).trans (map_zero omega)
  | some x y h =>
    rw [emb_some, omega_some, Derivation.map_algebraMap, smul_zero]

theorem omega_eq_zero_iff {P : EP (1:K)} :
    omega P = 0 ↔ ∃ Q : EP (1:ℂ), emb Q = P :=
  ⟨exists_const_of_omega_eq_zero, by rintro ⟨Q, rfl⟩; exact omega_emb Q⟩

end
end MixPow.Ell

end
