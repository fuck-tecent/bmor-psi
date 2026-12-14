import Mathlib
import Conjectures.Goldbach.Ogp14Tight.Division

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight
variable {r n : ℕ} {W : WeierstrassCurve ℤ}
variable (P : Fin r → (Curve W).Point) [(Rational W).IsElliptic] [NeZero n]
set_option maxHeartbeats 1400000 in
lemma degreeY : Nat.card (space P n).ρ.range ≤ n^(2*r+4) := by
  have : (W.baseChange qbar).IsElliptic := elliptic
  let T := AddSubgroup.torsionBy (Geo W) (n:ℤ)
  obtain ⟨b⟩ := (W.baseChange qbar).nonempty_basis_torsionBy n (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have ht : Nat.card T = n^2 := by
    rw [Nat.card_congr b.equivFun.toEquiv,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [ht]; exact pow_ne_zero _ (NeZero.ne n))
  choose u hu using fun i => divisible (W.baseChange qbar) (NeZero.ne n) (pts P i)
  change ∀ i, n • u i = pts P i at hu
  let v (σ : GQ) (i : Fin r) : T := ⟨act W σ (u i)-u i,by
    rw [AddSubgroup.torsionBy.nsmul_iff,smul_sub,← map_nsmul,hu]
    exact sub_eq_zero.mpr (act_lift ..)⟩
  let g (σ : GQ) : T →+ T := ((act W σ).comp T.subtype).codRestrict T (fun x => by
    rw [AddSubgroup.torsionBy.nsmul_iff]
    change n • act W σ x.val = 0
    rw [← map_nsmul,AddSubgroup.torsionBy.nsmul_iff.mp x.property,map_zero])
  choose s hs using (space P n).ρ.rangeRestrict_surjective
  let f : (space P n).ρ.range → (Fin r → T) × (Fin 2 → T) :=
    fun a => (v (s a),fun i => g (s a) (b i))
  have hf : Function.Injective f := by
    intro x y e
    have ev : v (s x) = v (s y) := congrArg Prod.fst e
    have eu : (fun i => act W (s x) (u i)) = (fun i => act W (s y) (u i)) :=
      funext fun i => sub_left_injective (b := u i) (congrArg Subtype.val (congrFun ev i))
    have eg : (g (s x)).toZModLinearMap n = (g (s y)).toZModLinearMap n :=
      b.ext fun i => congrFun (congrArg Prod.snd e) i
    rw [← hs x,← hs y]
    apply Subtype.ext
    apply Equiv.ext
    intro z
    refine Subtype.ext (Prod.ext rfl ?_)
    let a := z.val.1
    let t : T := ⟨z.val.2 - pairSum u a,by
      rw [AddSubgroup.torsionBy.nsmul_iff,smul_sub,z.property]
      have h : n • pairSum u a = pairSum (pts P) a := by
        simpa only [nsmulAddMonoidHom_apply,hu] using pair_map (nsmulAddMonoidHom n) u a
      exact sub_eq_zero.mpr h.symm⟩
    have et : act W (s x) (z.val.2 - pairSum u a) = act W (s y) (z.val.2 - pairSum u a) :=
      congrArg Subtype.val (DFunLike.congr_fun eg t)
    rw [map_sub,map_sub,pair_map,pair_map,eu] at et
    exact sub_left_inj.mp et
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, ht, Nat.card_fin, Nat.card_fin,
    ← pow_mul, ← pow_mul, ← pow_add]
