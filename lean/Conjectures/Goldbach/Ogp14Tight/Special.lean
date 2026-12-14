import Mathlib
import Conjectures.Goldbach.Ogp14Tight.Division

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight

variable {r n : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)
variable [(Rational W).IsElliptic] [NeZero n] {p : Nat.Primes}

lemma liftTor (R : Reduction W p.val) (ι : qbar →+* K p.val) (hd : (red W p.val).Δ ≠ 0)
    (hl : ¬ p.val ∣ n) (z : X W p.val) (hz : n • z = 0) :
    ∃ y : Geo W, n • y = 0 ∧ specialize R ι y = z := by
  have := red_elliptic hd
  have : (W.baseChange qbar).IsElliptic := elliptic
  let a := specialize R ι
  let f : Tor (Geo W) n → Tor (X W p.val) n := fun x =>
    ⟨a x.val,by
      change n • a x.val = 0
      rw [← map_nsmul,show n • x.val = 0 from x.property,map_zero]⟩
  have hx := tor_card (W.baseChange (k p.val)) (n := n)
    (fun hz => hl ((CharP.cast_eq_zero_iff (k p.val) p.val n).mp hz))
  have : Finite (Tor (X W p.val) n) := Nat.finite_of_card_ne_zero
    (hx.trans_ne (pow_ne_zero _ (NeZero.ne n)))
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply faithful R ι hl
    · rw [smul_sub,show n • x.val = 0 from x.property,show n • y.val = 0 from y.property,sub_self]
    · rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val he)
  have hg := tor_card (W.baseChange qbar) (n := n) (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have : Finite (Tor (Geo W) n) := Nat.finite_of_card_ne_zero
    (hg.trans_ne (pow_ne_zero _ (NeZero.ne n)))
  obtain ⟨y,hy⟩ := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf,hg.trans hx.symm⟩).2 ⟨z,hz⟩
  exact ⟨y.val,y.property,congrArg Subtype.val hy⟩

abbrev reduced (p : ℕ) [Fact p.Prime] := fun i => canonical p (P i)

set_option maxHeartbeats 1200000 in
lemma compare (R : Reduction W p.val) (hd : (red W p.val).Δ ≠ 0) (hl : ¬ p.val ∣ n)
    (hp : ∀ i, specialize R (Prime.PIT.Cyclic.emb p) (pts P i) =
      incl W p.val (reduced P p.val i)) :
    Nat.card {x : (space P n).X // (space P n).ρ (Prime.PIT.Cyclic.F p) x = x} =
      Nat.card (Fiber (reduced P p.val) n) := by
  let ι := Prime.PIT.Cyclic.emb p
  let s := Prime.PIT.Cyclic.g p
  let σ := Prime.PIT.Cyclic.F p
  let a := specialize R ι
  let j := incl W p.val
  have hj : Function.Injective j := extend_inj W (inc p.val)
  have hs : IsGeoFrob s p.val := (exists_geoFrob p.val).choose_spec
  let D := {x : Y P n // moveY P σ x = x}
  have eq (c : Coeff r n) : a (pairSum (pts P) c) = j (pairSum (reduced P p.val) c) := by
    rw [pair_map,pair_map,show (fun i => a (pts P i)) = (fun i => j (reduced P p.val i))
      from funext hp]
  have fixedI (x : D) : ∃ z, j z = a x.val.val.2 := by
    apply (fixed_pts s hs _).mp
    rw [show residueAct W s (a x.val.val.2) = a (act W σ x.val.val.2) from
      (equivariant R ι s _).symm]
    exact congrArg a (congrArg (fun y : Y P n => y.val.2) x.property)
  choose z hz using fixedI
  let f : D → Fiber (reduced P p.val) n := fun x => ⟨(x.val.val.1,z x),by
    apply hj
    change j (n • z x) = j (pairSum (reduced P p.val) x.val.val.1)
    rw [map_nsmul,hz,← map_nsmul,x.val.property,eq]⟩
  apply Nat.card_eq_of_bijective f
  constructor
  · intro x y e
    have e₁ : x.val.val.1 = y.val.val.1 := congrArg (fun u => u.val.1) e
    have e₂ : z x = z y := congrArg (fun u => u.val.2) e
    refine Subtype.ext (Subtype.ext (Prod.ext e₁ (sub_eq_zero.mp ?_)))
    apply faithful R ι hl
    · rw [smul_sub,x.val.property,y.val.property,e₁,sub_self]
    · change a _ = _
      rw [map_sub,← hz,← hz,e₂,sub_self]
  · intro y
    have : (W.baseChange qbar).IsElliptic := elliptic
    obtain ⟨u,hu⟩ := divisible (W.baseChange qbar) (NeZero.ne n) (pairSum (pts P) y.val.1)
    change n • u = _ at hu
    have ht : n • (j y.val.2 - a u) = 0 := by
      exact (smul_sub n (j y.val.2) (a u)).trans (sub_eq_zero.mpr (
        (map_nsmul j n y.val.2).symm.trans ((congrArg j y.property).trans
        ((eq y.val.1).symm.trans ((congrArg a hu.symm).trans (map_nsmul a n u))))))
    obtain ⟨v,hv,hv'⟩ := liftTor R ι hd hl _ ht
    let x : Y P n := ⟨(y.val.1,v + u),by
      change n • (v+u) = _
      rw [smul_add,hv,hu,zero_add]⟩
    have he : a x.val.2 = j y.val.2 := by
      change a (v+u) = _
      rw [map_add,show a v = _ from hv',sub_add_cancel]
    have hfix : moveY P σ x = x := by
      refine Subtype.ext (Prod.ext rfl (sub_eq_zero.mp ?_))
      change act W σ x.val.2 - x.val.2 = 0
      apply faithful R ι hl
      · rw [smul_sub,← map_nsmul,x.property,pair_map]
        simp only [pts,act_lift,sub_self]
      · rw [map_sub]
        exact sub_eq_zero.mpr ((equivariant R ι s _).trans ((fixed_pts s hs _).mpr ⟨_,he.symm⟩))
    exact ⟨⟨x,hfix⟩,Subtype.ext (Prod.ext rfl (hj ((hz ⟨x,hfix⟩).trans he)))⟩
