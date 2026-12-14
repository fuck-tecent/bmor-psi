import Mathlib
import Conjectures.Goldbach.Ogp14Artin
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M02

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight

variable {r n : ℕ} {W : WeierstrassCurve ℤ}

def pairSum {G : Type} [AddCommGroup G] (P : Fin r → G) (a : Coeff r n) :=
  ∑ i, (a i).val • P i

def Fiber {G : Type} [AddCommGroup G] (P : Fin r → G) (n : ℕ) :=
  {x : Coeff r n × G // n • x.2 = pairSum P x.1}

variable (P : Fin r → (Curve W).Point)
abbrev pts := fun i => liftQ W (P i)
abbrev Y (n : ℕ) := Fiber (pts P) n

lemma pair_map {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H)
    (Q : Fin r → G) (a : Coeff r n) :
    f (pairSum Q a) = pairSum (fun i => f (Q i)) a := by simp [pairSum]

set_option maxHeartbeats 1000000 in
lemma tor_card {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] [NeZero n]
    (E : WeierstrassCurve K) [E.IsElliptic] (h : (n : K) ≠ 0) :
    Nat.card (Tor E.toAffine.Point n) = n^2 := by
  have e : Tor E.toAffine.Point n = AddSubgroup.torsionBy E.toAffine.Point (n:ℤ) := by
    ext
    exact AddSubgroup.torsionBy.nsmul_iff.symm
  rw [e]
  obtain ⟨b⟩ := E.nonempty_basis_torsionBy n h
  rw [Nat.card_congr b.equivFun.toEquiv,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]

variable [(Rational W).IsElliptic] [NeZero n]
lemma sizeY : Nat.card (Y P n) = n^r * n^2 := by
  have : (W.baseChange qbar).IsElliptic := elliptic
  choose u hu using fun a : Coeff r n =>
    divisible (W.baseChange qbar) (NeZero.ne n) (pairSum (pts P) a)
  change ∀ a, n • u a = pairSum (pts P) a at hu
  let e : Y P n ≃ Coeff r n × Tor (Geo W) n :=
    { toFun := fun x => (x.val.1,⟨x.val.2-u x.val.1, by
        change n • (x.val.2-u x.val.1) = 0
        rw [smul_sub, hu,x.property,sub_self]⟩)
      invFun := fun y => ⟨(y.1,y.2.val + u y.1),by
        change n • (y.2.val + u y.1) = _
        rw [smul_add,hu,show n • y.2.val = 0 from y.2.property,zero_add]⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (sub_add_cancel ..))
      right_inv := fun y => Prod.ext rfl (Subtype.ext (add_sub_cancel_right ..)) }
  rw [Nat.card_congr e,Nat.card_prod,tor_card _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  simp [Coeff,Nat.card_eq_fintype_card,ZMod.card]

instance finY : Finite (Y P n) := Nat.finite_of_card_ne_zero (by rw [sizeY]; exact Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne n)) (pow_ne_zero _ (NeZero.ne n)))

def moveY (σ : GQ) (x : Y P n) : Y P n :=
  ⟨(x.val.1,act W σ x.val.2),by
    change n • act W σ x.val.2 = pairSum (pts P) x.val.1
    rw [← map_nsmul,x.property,pair_map]
    simp only [pts,act_lift]⟩

lemma move_mul (σ τ : GQ) (x : Y P n) :
    moveY P (σ*τ) x = moveY P σ (moveY P τ x) :=
  Subtype.ext (Prod.ext rfl (act_mul ..))

lemma move_one (x : Y P n) : moveY P 1 x = x :=
  Subtype.ext (Prod.ext rfl (act_one ..))

def space (n : ℕ) [NeZero n] : Space where
  X := Y P n
  ρ := {
    toFun := fun σ => {
      toFun := moveY P σ
      invFun := moveY P σ⁻¹
      left_inv := fun x => by rw [← move_mul,inv_mul_cancel,move_one]
      right_inv := fun x => by rw [← move_mul,mul_inv_cancel,move_one] }
    map_one' := Equiv.ext (move_one P)
    map_mul' := fun σ τ => Equiv.ext (move_mul P σ τ) }
  lc := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro σ
    filter_upwards [eventually_all.mpr (fun x : Y P n => act_lc σ x.val.2)] with τ h
    exact Equiv.ext fun x => Subtype.ext (Prod.ext rfl (h x))

lemma inertiaY {p : Nat.Primes} (R : Reduction W p.val) (hl : ¬ p.val ∣ n) :
    UnramifiedAt p (fun σ => (space P n).ρ σ = 1) := by
  intro ι s hs
  apply Equiv.ext
  intro x
  apply Subtype.ext
  refine Prod.ext rfl (sub_eq_zero.mp ?_)
  change act W (resQ ι s) x.val.2 - x.val.2 = 0
  apply faithful R ι hl
  · rw [smul_sub,← map_nsmul, x.property,pair_map]
    simp only [pts,act_lift,sub_self]
  · rw [map_sub,equivariant,act_inertia hs,sub_self]


