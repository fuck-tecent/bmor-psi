import Mathlib
import Conjectures.Goldbach.ChowlaRelativeMomentContraction
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Contr.Base
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Lat

/-! H-C1, MinContrShift, part 1: forked from KcTargetThm26BilinearV2/Minor/Contr/P1.lean (itself
forked from ChowlaRelativeMomentContraction, MomentParams).  Changes: the position set `wbox` is
a field (any finite set of primitive vectors with `1 ≤ s τ ≤ 16`), the level is `Lv ^ A` with
`Lv = log x`, and every edge carries the weight `h(a) conj(h(b))`. -/

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC (wgS mem_wgS PosOK)

noncomputable section

open ChowlaRUON ChowlaRMC Classical

structure SMP where
  lam : ℕ → ℝ
  Jn : ℕ
  Rn : ℕ
  A : ℝ
  k : ℕ
  η : ℝ → ℝ
  ψ : ℝ → ℝ
  H : ℕ
  Jp : Finset ℕ
  M : ℕ
  N₀ : ℕ
  Y : ℕ
  D : ℕ
  s : ℝ
  t : ℝ
  r : ℝ
  Lv : ℝ
  hw : ℕ → ℂ
  wbox : Finset Point
  wprim : ∀ w ∈ wbox, Int.gcd w.1 w.2 = 1
  wtau : ∀ w ∈ wbox, 1 ≤ s * tau r w ∧ s * tau r w ≤ 16

namespace SMP

open Classical

variable (P : SMP)

def R : ℕ := P.Rn
def κ : ℝ := ((P.Jn + 1).factorial : ℝ) ^ P.k / VV P.lam P.H P.Jp ^ (P.Jn + 1)
def level : ℝ := P.Lv ^ P.A
def active : Finset ℕ := AY P.lam P.H P.Jp P.Y
def cset : Finset ℕ := (Finset.Icc 1 (8 * P.D * P.Y)).filter (IsProdCard P.lam P.H P.Jp (P.Jn + 1))
def divisors (c : ℕ) := c.divisors.filter (fun b => b ∈ P.active ∧ P.D ≤ c / b ∧ c / b < 2 * P.D)
def cofactors (c : ℕ) := (P.divisors c).image (fun b => c / b)
def productsOn (I : Finset ℕ) := (Finset.Icc 1 P.H).filter (IsActiveProd P.lam P.H I)
def logScale (i : ℕ) := sc P.lam i

def exceptional (c : ℕ) (r : ℝ) (I : Finset ℕ) (i T : ℕ) : Prop :=
  ∃ d₁ ∈ P.cofactors c, ∃ d₂ ∈ P.cofactors c,
    ∃ Z₁ ∈ P.productsOn (I.erase i), ∃ Z₂ ∈ P.productsOn (I.erase i),
      d₁ * Z₁ ≠ d₂ * Z₂ ∧
      distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (T : ℝ) * r) <
        100 * Real.exp (-P.logScale i)

def good (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ P.divisors c, ∀ l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
      (P.Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I ∈ P.Jp.powerset, ∀ hI : I.Nonempty,
    let i := I.max' hI
    ∑ T ∈ (P.productsOn (P.Jp \ I)).filter (P.exceptional c r I i),
      (1 : ℝ) / ((T : ℝ) * VV P.lam P.H (P.Jp \ I)) ≤ Real.exp (-(P.logScale i) / 4))

def states := (P.wbox ×ˢ P.cset).filter (fun u => P.good u.2 (rrel P.r u.1))
def primes := P.states.biUnion (fun u => u.2.primeFactors)

def allowed (u v : Vertex) : Prop :=
  let d := Nat.gcd u.2 v.2
  u.2 / d ∈ P.active ∧ v.2 / d ∈ P.active ∧ P.D ≤ d ∧ d < 2 * P.D ∧ (d : ℤ) ∣ det u.1 v.1

def edge (u v : Vertex) : ℂ :=
  let d := Nat.gcd u.2 v.2
  let b := u.2 / d
  let a := v.2 / d
  (((1 : ℝ) / (((P.Jn + 1 : ℝ) ^ P.k) * VV P.lam P.H P.Jp) * (P.D / (d : ℝ)) *
    P.η (a / (P.Y : ℝ)) * P.η (b / (P.Y : ℝ))) : ℂ) *
    P.hw a * star (P.hw b) * Hrel P.ψ P.level P.Y ((-det u.1 v.1) / (d : ℤ)) a b

def closedWalk {n : ℕ} (γ : Fin (n + 1) → Vertex) : Prop :=
  (γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧ ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)

def moment (n : ℕ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => P.states)).filter (fun γ =>
    (γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧
    (∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ),
      (P.κ : ℂ) * (∏ p ∈ pathPrimes γ, (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ)

local instance primeFact (q : P.primes) : Fact q.val.Prime := by
  obtain ⟨u, _, h⟩ := Finset.mem_biUnion.mp q.property
  exact ⟨Nat.prime_of_mem_primeFactors h⟩

def density {n : ℕ} (γ : Fin (n + 1) → Vertex) := liftDensity (fun i : P.primes => i.val) γ

theorem state_props {u : Vertex} (hu : u ∈ P.states) :
    Int.gcd u.1.1 u.1.2 = 1 ∧ u.2 ≠ 0 ∧ u.1 ∈ P.wbox ∧ u.2 ∈ P.cset ∧ P.good u.2 (rrel P.r u.1) := by
  obtain ⟨hbox, hg⟩ := Finset.mem_filter.mp hu
  obtain ⟨hw, hc⟩ := Finset.mem_product.mp hbox
  have hprim := P.wprim _ hw
  have hpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
  exact ⟨hprim, by omega, hw, hc, hg⟩

theorem moment_transfer (n : ℕ) :
    P.moment n =
      ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => P.states)).filter P.closedWalk,
        (P.κ : ℂ) * (P.density γ : ℂ) *
          ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) := by
  classical
  unfold moment
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hv (j) := P.state_props (Fintype.mem_piFinset.mp hγ j)
  have hcov (p : ℕ) (hp : p ∈ pathPrimes γ) : ∃ q : P.primes, q.val = p := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    exact ⟨⟨p, Finset.mem_biUnion.mpr ⟨γ j, Fintype.mem_piFinset.mp hγ j, hj⟩⟩, rfl⟩
  rw [density, path_density_eq_frozen _ Subtype.val_injective γ (fun j => (hv j).1)
    (fun j => (hv j).2.1) hcov]
  by_cases hc : P.closedWalk γ
  · obtain ⟨h₀, hn, he⟩ := hc
    by_cases ha : agreeLines γ <;> simp [closedWalk, h₀, hn, he, ha, Complex.ofReal_prod]
  · have h : ¬ ((γ 0).1 = (1, 0) ∧ (γ (Fin.last n)).1 = (1, 0) ∧
        (∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ) :=
      fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
    rw [ite_eq_right h, ite_eq_right hc]

end SMP

end

end KcThm26.CM.KcShiftSharp

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC (wgS mem_wgS PosOK)

noncomputable section

open ChowlaRUON ChowlaRMC


namespace SMP

open Classical

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev Memory := (q : P.primes) → Option (Option (ZMod q.val))

def vacuum : P.Memory := fun _ => none

def flag (u : Vertex) := primeFlags (fun q : P.primes => q.val) u.1 u.2

def lineTransition (u : Vertex) (z : P.Memory) (v : Vertex) (t : P.Memory) : ℝ :=
  ∏ q, lineStep (P.flag u q) (z q) (P.flag v q) (t q)

def initialWeight (u : Vertex) : ℝ := ∏ q, activeWeight (P.flag u q)

def endWeight (t : P.Memory) : ℝ := ∏ q, if t q = none then 1 else 0

def projectedEdge (u v : Vertex) := if P.allowed u v then P.edge u v else 0

def positionIndicator (u : Vertex) : ℂ := if u.1 = (1, 0) then 1 else 0

def transfer (u : Vertex) (z : P.Memory) (v : Vertex) (t : P.Memory) : ℂ :=
  P.projectedEdge u v * (P.lineTransition u z v t : ℂ)

def startWeight (u : Vertex) : ℂ := (P.κ : ℂ) * (P.initialWeight u : ℂ) * positionIndicator u

def finishWeight (u : Vertex) (t : P.Memory) : ℂ := positionIndicator u * (P.endWeight t : ℂ)

theorem endWeight_indicator (t : P.Memory) : P.endWeight t = if t = P.vacuum then 1 else 0 := by
  unfold endWeight
  rw [Fintype.prod_ite_zero]
  by_cases he : t = P.vacuum
  · subst t
    simp [vacuum]
  · have hn : ¬∀ q, t q = none := fun h => he (funext h)
    rw [ite_eq_right hn, ite_eq_right he]

theorem transfer_on_path {n : ℕ} (γ : Fin (n + 1) → Vertex) :
    P.startWeight (γ 0) * propagate P.transfer (P.finishWeight (γ (Fin.last n)))
      (List.ofFn (fun j : Fin n => γ j.succ)) (γ 0) P.vacuum =
      if P.closedWalk γ then (P.κ : ℂ) * (P.density γ : ℂ) *
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) else 0 := by
  let xs := List.ofFn (fun j : Fin n => γ j.succ)
  have hL : P.density γ = P.initialWeight (γ 0) *
      propagate P.lineTransition P.endWeight xs (γ 0) P.vacuum := by
    unfold density liftDensity
    change _ * propagate _ _ _ _ _ = _ * _
    congr 1
    have he : List.ofFn (fun j : Fin n => P.flag (γ j.succ)) = xs.map P.flag := by
      rw [List.map_ofFn]
      rfl
    change propagate _ _ (List.ofFn fun j : Fin n => P.flag (γ j.succ)) (P.flag (γ 0)) P.vacuum = _
    rw [he]
    exact propagate_map P.flag _ _ xs (γ 0) P.vacuum
  have he : (∏ j : Fin n, P.projectedEdge (γ j.castSucc) (γ j.succ)) =
      if ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ) then
        ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) else 0 := by
        by_cases h : ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)
        · rw [ite_eq_left h]
          exact Finset.prod_congr rfl fun j _ => ite_eq_left (h j)
        · rw [ite_eq_right h]
          obtain ⟨j, hj⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  change P.startWeight (γ 0) * propagate
    (fun u z v t => P.projectedEdge u v * (P.lineTransition u z v t : ℂ))
    (fun t => positionIndicator (γ (Fin.last n)) * (P.endWeight t : ℂ))
    (List.ofFn fun j : Fin n => γ j.succ) (γ 0) P.vacuum = _
  rw [propagate_boundary_scalar, propagate_scalar, edgeProduct_fin, he]
  have hcast := propagate_hom Complex.ofRealHom P.lineTransition P.endWeight xs (γ 0) P.vacuum
  change ((propagate P.lineTransition P.endWeight xs (γ 0) P.vacuum : ℝ) : ℂ) =
    propagate (fun u z v t => (P.lineTransition u z v t : ℂ)) (fun t => (P.endWeight t : ℂ))
      (List.ofFn fun j : Fin n => γ j.succ) (γ 0) P.vacuum at hcast
  rw [← hcast, hL]
  simp only [startWeight, closedWalk, positionIndicator, Complex.ofReal_mul]
  by_cases h₀ : (γ 0).1 = (1, 0) <;> by_cases hn : (γ (Fin.last n)).1 = (1, 0) <;>
    by_cases ha : ∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ) <;>
    simp [h₀, hn, ha]
  ring

theorem matrix_moment (n : ℕ) :
    P.moment n = ∑ x : P.states, P.startWeight x *
      kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t)
        (fun u t => P.finishWeight u.val t) n x P.vacuum := by
  rw [P.moment_transfer, Finset.sum_filter]
  simp_rw [← P.transfer_on_path]
  rw [sum_subtype_paths]
  let K := fun (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) => P.transfer u.val z v.val t
  let b := fun (u : P.states) t => P.finishWeight u.val t
  let a := fun (u : P.states) => P.startWeight u.val
  convert (sum_walk_operator K a b n P.vacuum) using 1
  apply Finset.sum_congr rfl
  intro γ _
  apply congrArg (P.startWeight (γ 0).val * ·)
  have he : List.ofFn (fun j : Fin n => (γ j.succ).val) =
      (List.ofFn (fun j : Fin n => γ j.succ)).map Subtype.val := by
    rw [List.map_ofFn]
    rfl
  rw [he]
  exact propagate_map Subtype.val P.transfer _ _ _ _

theorem active_card {H k a : ℕ} {lam : ℕ → ℝ} {Jp : Finset ℕ} (hH : 4 ≤ H)
    (hJ : Jp.card = k) (ha : IsActiveProd lam H Jp a) : a.primeFactors.card = k := by
  obtain ⟨f, hf, rfl⟩ := ha
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro i hi j hj h
    by_contra hne
    have hpi := (hf i hi).2.2
    rw [h] at hpi
    exact ADPARAMS_inInt_disjoint hH hne hpi (hf j hj).2.2
  rw [(ADPARAMS_sqfree_prod _ _ (fun j hj => (hf j hj).1) hinj).2.1,
    Finset.card_image_of_injOn hinj, hJ]

def support (z : P.Memory) := Finset.univ.filter (fun q => z q ≠ none)

theorem support_vacuum : P.support P.vacuum = ∅ := by simp [support, vacuum]

theorem support_step {u v : Vertex} {z t : P.Memory} (hH : 4 ≤ P.H)
    (hJ : P.Jp.card = P.k) (hu : u ∈ P.states)
    (h : P.transfer u z v t ≠ 0) : (P.support t).card ≤ (P.support z).card + P.k := by
  classical
  have hloc : P.lineTransition u z v t ≠ 0 := by
    intro he
    apply h
    simp [transfer, he]
  have hA : P.allowed u v := by
    by_contra h'
    apply h
    simp [transfer, projectedEdge, h']
  let d := Nat.gcd u.2 v.2
  let b := u.2 / d
  have hbc : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b ∈ P.active := hA.1
  have hbn : b ≠ 0 := fun he => (P.state_props hu).2.1 (by simpa [he] using hbc.symm)
  have hcard : b.primeFactors.card = P.k :=
    active_card hH hJ (Finset.mem_filter.mp hb).2
  have hm : Set.MapsTo (fun q : P.primes => q.val)
      (P.support t \ P.support z : Finset _) (b.primeFactors : Set ℕ) := by
    intro q hq
    obtain ⟨ht, hz⟩ := Finset.mem_sdiff.mp hq
    have ht' : t q ≠ none := (Finset.mem_filter.mp ht).2
    have hz' : z q = none := by simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and,
      not_not] using hz
    have hq' := Finset.prod_ne_zero_iff.mp hloc q (Finset.mem_univ _)
    change lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 at hq'
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp ht'
    rw [hz', hl] at hq'
    by_cases huq : q.val ∣ u.2 <;> by_cases hvq : q.val ∣ v.2
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
    · have hd : ¬ q.val ∣ d := fun hh => hvq (hh.trans (Nat.gcd_dvd_right _ _))
      have hup : q.val ∣ b * d := hbc ▸ huq
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, ((P.primeFact q).out.dvd_mul.mp hup).resolve_right hd, hbn⟩
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
    · simp [flag, primeFlags, huq, hvq, lineStep] at hq'
  have hh := Finset.card_le_card_of_injOn _ hm Subtype.val_injective.injOn
  rw [hcard] at hh
  calc (P.support t).card ≤ ((P.support t \ P.support z) ∪ P.support z).card := by
         apply Finset.card_le_card
         intro q hq
         by_cases hq' : q ∈ P.support z
         · exact Finset.mem_union_right _ hq'
         · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hq'⟩)
    _ ≤ _ := by have := Finset.card_union_le (P.support t \ P.support z) (P.support z); omega

def restricted (m : ℕ) (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) : ℂ :=
  if (P.support z).card ≤ m ∧ (P.support t).card ≤ m then P.transfer u.val z v.val t else 0

theorem restrict_iter (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (m n : ℕ) (u : P.states)
    (z : P.Memory) (b : P.states → P.Memory → ℂ) (hn : (P.support z).card + P.k * n ≤ m) :
    kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t) b n u z =
      kernelIter (P.restricted m) b n u z := by
  exact restrict_kernelIter (fun (u : P.states) z v t => P.transfer u.val z v.val t)
    (fun z => (P.support z).card) P.k (fun u _ _ _ he => P.support_step hH hJ u.property he)
    b m n u z hn

theorem bounded_matrix_moment (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (n : ℕ) :
    P.moment n = ∑ x : P.states, P.startWeight x *
      kernelIter (P.restricted (P.k * n)) (fun u t => P.finishWeight u.val t) n x P.vacuum := by
  rw [P.matrix_moment]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [P.restrict_iter hH hJ (P.k * n) n x P.vacuum _ (by simp [P.support_vacuum])]

end SMP

end

end KcThm26.CM.KcShiftSharp

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC (wgS mem_wgS PosOK)

noncomputable section


end

end KcThm26.CM.KcShiftSharp

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC (wgS mem_wgS PosOK)

noncomputable section

open ChowlaRUON ChowlaRMC

namespace SMP

open Classical

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

abbrev Space := ↥P.states × P.Memory

def weight (x : P.Space) : ℝ := P.κ * ∏ q, lineMass (P.flag x.1.val q) (x.2 q)

def boundary (x : P.Space) : ℂ := P.finishWeight x.1.val x.2

def matrix (m : ℕ) (x y : P.Space) : ℂ := P.restricted m x.1 x.2 y.1 y.2

theorem weight_nonneg (x : P.Space) : 0 ≤ P.weight x := by
  have hv : 0 ≤ VV P.lam P.H P.Jp := Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  apply mul_nonneg
  · dsimp only [κ]
    positivity
  · exact Finset.prod_nonneg (fun _ _ => by unfold lineMass atom; split <;> positivity)

theorem vacuum_weight (u : P.states) :
    P.weight (u, P.vacuum) = P.κ * P.initialWeight u.val := by
  unfold weight initialWeight
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  simp [lineMass, vacuum, activeWeight]

theorem boundary_eq (u : P.states) (z : P.Memory) :
    P.boundary (u, z) = if u.val.1 = (1, 0) ∧ z = P.vacuum then 1 else 0 := by
  simp only [boundary, finishWeight, positionIndicator, endWeight_indicator]
  split_ifs <;> simp_all

theorem initialWeight_eq (u : P.states) :
    P.initialWeight u.val = ∏ p ∈ u.val.2.primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by
  let T := Finset.univ.filter (fun q : P.primes => q.val ∣ u.val.2)
  have he : T.image Subtype.val = u.val.2.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, (Finset.mem_filter.mp hq).2, (P.state_props u.property).2.1⟩
    · intro hp
      have hq : p ∈ P.primes := Finset.mem_biUnion.mpr ⟨u.val, u.property, hp⟩
      exact Finset.mem_image.mpr ⟨⟨p, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.dvd_of_mem_primeFactors hp⟩, rfl⟩
  rw [← he, Finset.prod_image Subtype.val_injective.injOn, Finset.prod_filter]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h : q.val ∣ u.val.2 <;> simp [flag, primeFlags, h, activeWeight, prime_line_mass]

theorem boundary_energy (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (hv : 0 < VV P.lam P.H P.Jp) :
    energy P.weight P.boundary ≤ 1 := by
  let T := Finset.univ.filter (fun u : P.states => u.val.1 = (1, 0))
  let g := fun c : ℕ => P.κ * ∏ p ∈ c.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
  have hroot : energy P.weight P.boundary = ∑ u ∈ T, g u.val.2 := by
    unfold energy
    rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single P.vacuum]
    · rw [P.vacuum_weight, P.initialWeight_eq, P.boundary_eq]
      change P.κ * _ * _ = if u.val.1 = (1, 0) then P.κ * _ else 0
      by_cases h : u.val.1 = (1, 0) <;> simp [h]
    · intro z _ hz
      rw [P.boundary_eq, ite_eq_right (fun hh => hz hh.2)]
      simp
    · simp
  have hinj : Set.InjOn (fun u : P.states => u.val.2) (T : Set _) := by
    intro u hu v hv he
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) he
  have hsub : T.image (fun u : P.states => u.val.2) ⊆ P.cset := by
    intro c hc
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
    exact (P.state_props u.property).2.2.2.1
  have hgn (c : ℕ) : 0 ≤ g c := by
    unfold g κ
    positivity
  rw [hroot, ← Finset.sum_image hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => hgn c)).trans
    (initial_mass_le_one hH hJ hv)

theorem moment_pairing (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (n : ℕ) :
    P.moment n = pairing P.weight P.boundary ((matVec (P.matrix (P.k * n)))^[n] P.boundary) := by
  rw [P.bounded_matrix_moment hH hJ, pairing, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single P.vacuum]
  · rw [P.vacuum_weight, P.boundary_eq, kernelIter_eq_matVec]
    change (P.κ : ℂ) * (P.initialWeight u.val : ℂ) * positionIndicator u.val * _ = _
    let v := (matVec (P.matrix (P.k * n)))^[n] P.boundary (u, P.vacuum)
    change (P.κ : ℂ) * (P.initialWeight u.val : ℂ) * positionIndicator u.val * v =
      ((P.κ * P.initialWeight u.val : ℝ) : ℂ) *
        (star (if u.val.1 = (1, 0) ∧ P.vacuum = P.vacuum then (1 : ℂ) else 0) * v)
    by_cases h : u.val.1 = (1, 0) <;> simp [positionIndicator, h]
  · intro z _ hz
    simp [P.boundary_eq, hz]
  · simp

theorem moment_bound_of_contraction (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hv : 0 < VV P.lam P.H P.Jp) (E : ℝ) (n : ℕ) (hL : 1 ≤ P.Lv)
    (h : weightedBound P.weight (P.matrix (P.k * n)) (P.Lv ^ (-E))) :
    ‖P.moment n‖ ≤ P.Lv ^ (-(n : ℝ) * E) := by
  have hpos : 0 < P.Lv := lt_of_lt_of_le zero_lt_one hL
  rw [P.moment_pairing hH hJ]
  have hB := (pairing_iterate_bound (P.weight_nonneg) (Real.rpow_pos_of_pos hpos _).le h P.boundary n).trans
    (mul_le_mul_of_nonneg_left (P.boundary_energy hH hJ hv) (pow_nonneg (Real.rpow_pos_of_pos hpos _).le n))
  rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le, show -E * (n : ℝ) = -(n : ℝ) * E by ring] at hB
  exact hB

end SMP

end

end KcThm26.CM.KcShiftSharp

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC (wgS mem_wgS PosOK)

noncomputable section

open ChowlaRUON ChowlaRMC Classical

def factors (lam : ℕ → ℝ) (H : ℕ) (I : Finset ℕ) (a : ℕ) : ℕ → ℕ :=
  if h : IsActiveProd lam H I a then h.choose else fun _ => 1

theorem factors_spec {lam : ℕ → ℝ} {H a : ℕ} {I : Finset ℕ} (h : IsActiveProd lam H I a) :
    (∀ i ∈ I, inIntP lam H i (factors lam H I a i)) ∧ a = ∏ i ∈ I, factors lam H I a i := by
  simpa only [factors, dite_eq_left h] using h.choose_spec

theorem factor_dvd {lam : ℕ → ℝ} {H a i : ℕ} {I : Finset ℕ} (ha : IsActiveProd lam H I a)
    (hi : i ∈ I) : factors lam H I a i ∣ a := by
  calc factors lam H I a i ∣ ∏ j ∈ I, factors lam H I a j := Finset.dvd_prod_of_mem _ hi
    _ = a := (factors_spec ha).2.symm

theorem factors_inj {lam : ℕ → ℝ} {H a : ℕ} {I : Finset ℕ} (hH : 4 ≤ H) (ha : IsActiveProd lam H I a) :
    Set.InjOn (factors lam H I a) (I : Set ℕ) := by
  intro i hi j hj hh
  by_contra hne
  have h := ((factors_spec ha).1 i hi).2.2
  rw [hh] at h
  exact ADPARAMS_inInt_disjoint hH hne h ((factors_spec ha).1 j hj).2.2

theorem factors_image {lam : ℕ → ℝ} {H a : ℕ} {I : Finset ℕ} (hH : 4 ≤ H) (ha : IsActiveProd lam H I a) :
    a.primeFactors = I.image (factors lam H I a) := by
  calc a.primeFactors = (∏ j ∈ I, factors lam H I a j).primeFactors := congrArg Nat.primeFactors (factors_spec ha).2
    _ = _ := (ADPARAMS_sqfree_prod _ _ (fun i hi => ((factors_spec ha).1 i hi).1) (factors_inj hH ha)).2.1

theorem prodcard_quotient {H c b m : ℕ} {lam : ℕ → ℝ} {I : Finset ℕ} (hH : 4 ≤ H)
    (hc : IsProdCard lam H I (m + 1) c) (hb : IsActiveProd lam H I b) (hbc : b ∣ c) :
    IsProdCard lam H I m (c / b) ∧ Nat.Coprime b (c / b) := by
  obtain ⟨hsq, hmem, hprod⟩ := prodcard_members hH hc
  let f := factors lam H I b
  have hf := factors_spec hb
  let S := members lam H c
  have hfm (i : ℕ) (hi : i ∈ I) : f i ∈ S i := by
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨(hf.1 i hi).1, (factor_dvd hb hi).trans hbc, hsq.ne_zero⟩, hf.1 i hi⟩
  have he : b * (∏ i ∈ I, ∏ p ∈ (S i).erase (f i), p) = c := by
    conv_lhs => lhs; rw [hf.2]
    rw [← Finset.prod_mul_distrib, hprod]
    exact Finset.prod_congr rfl (fun i hi => Finset.mul_prod_erase (S i) id (hfm i hi))
  have hbpos : 0 < b := by
    calc 0 < ∏ i ∈ I, f i := Finset.prod_pos (fun i hi => (hf.1 i hi).1.pos)
      _ = b := hf.2.symm
  have hmul := Nat.mul_div_cancel' hbc
  refine ⟨⟨fun i => (S i).erase (f i), fun i hi => ?_, ?_⟩, ?_⟩
  · obtain ⟨hs, hcard⟩ := Finset.mem_powersetCard.mp (hmem i hi)
    refine Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hs, ?_⟩
    rw [Finset.card_erase_of_mem (hfm i hi), show (S i).card = m + 1 from hcard]
    omega
  · apply Nat.eq_of_mul_eq_mul_left hbpos
    exact hmul.trans he.symm
  · rw [← hmul] at hsq
    exact (Nat.squarefree_mul_iff.mp hsq).1

namespace SMP

variable (P : SMP)

theorem product_mass (I : Finset ℕ) :
    ∑ T ∈ P.productsOn I, (1 : ℝ) / T ≤ VV P.lam P.H I := by
  let f := factors P.lam P.H I
  let F (T : ℕ) (j : ℕ) (_ : j ∈ I) := f T j
  let S := I.pi (fun j => Pj P.lam P.H j)
  let w := fun g : (j : ℕ) → j ∈ I → ℕ => ∏ j : I, (1 : ℝ) / g j.val j.property
  have hm {T} (h : T ∈ P.productsOn I) : IsActiveProd P.lam P.H I T := (Finset.mem_filter.mp h).2
  have hi : Set.InjOn F (P.productsOn I : Set ℕ) := by
    intro T h U h' he
    exact ((factors_spec (hm h)).2.trans (Finset.prod_congr rfl
      (fun j hj => congrFun (congrFun he j) hj))).trans (factors_spec (hm h')).2.symm
  have hsub : (P.productsOn I).image F ⊆ S := by
    intro g hg
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hTlo, hThi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hT).1
    refine Finset.mem_pi.mpr fun j hj => ?_
    have h := (factors_spec (hm hT)).1 j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1.one_le,
      (Nat.le_of_dvd (by omega) (factor_dvd (hm hT) hj)).trans hThi⟩, h⟩
  calc ∑ T ∈ P.productsOn I, (1 : ℝ) / T = ∑ T ∈ P.productsOn I, w (F T) := by
         refine Finset.sum_congr rfl fun T hT => ?_
         simp only [w, F, f, one_div, Finset.prod_inv_distrib]
         apply congrArg (fun x : ℝ => x⁻¹)
         have hf : T = ∏ j : I, factors P.lam P.H I T j.val := by
           rw [Finset.prod_coe_sort I (factors P.lam P.H I T)]
           exact (factors_spec (hm hT)).2
         exact_mod_cast hf
    _ = ∑ g ∈ (P.productsOn I).image F, w g := (Finset.sum_image hi).symm
    _ ≤ ∑ g ∈ S, w g := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold w; positivity)
    _ = VV P.lam P.H I := by
      unfold S w KcThm26.CM.VV Vj
      rw [Finset.prod_sum]
      apply Finset.sum_congr rfl
      intro g _
      rfl

theorem normalized_product_mass (I : Finset ℕ) (hv : 0 < VV P.lam P.H I) :
    ∑ T ∈ P.productsOn I, (1 : ℝ) / ((T : ℝ) * VV P.lam P.H I) ≤ 1 := by
  simp only [div_mul_eq_div_div, ← Finset.sum_div]
  exact (div_le_one hv).mpr (P.product_mass I)

theorem admissible_divisor {u v : Vertex} (hu : u ∈ P.states) (ha : P.allowed u v) :
    let d := u.2.gcd v.2
    u.2 / d ∈ P.divisors u.2 ∧ d ∈ P.cofactors u.2 := by
  let d := u.2.gcd v.2
  let b := u.2 / d
  have hd : d ∣ u.2 := Nat.gcd_dvd_left _ _
  have hb : b ∣ u.2 := Nat.div_dvd_of_dvd hd
  have h := (P.state_props hu).2.1
  have he : u.2 / b = d := Nat.div_div_self hd h
  have hh : b ∈ P.divisors u.2 := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨hb, h⟩, ha.1, he ▸ ha.2.2.1, he ▸ ha.2.2.2.1⟩
  exact ⟨hh, Finset.mem_image.mpr ⟨b, hh, he⟩⟩

theorem allowed_symm {u v : Vertex} (ha : P.allowed u v) : P.allowed v u := by
  unfold allowed at ha ⊢
  rw [Nat.gcd_comm]
  refine ⟨ha.2.1, ha.1, ha.2.2.1, ha.2.2.2.1, ?_⟩
  rw [show det v.1 u.1 = -det u.1 v.1 by unfold det; ring]
  exact dvd_neg.mpr ha.2.2.2.2

theorem state_good_block {u : Vertex} (hu : u ∈ P.states) {b : ℕ} (hb : b ∈ P.divisors u.2)
    {v : Point} (hdv : ((u.2 / b : ℕ) : ℤ) ∣ det u.1 v) :
    u.1 ∈ wgS P.wbox P.Y (u.2 / b) P.r v := by
  obtain ⟨_, _, hw, _, hgood⟩ := P.state_props hu
  refine Finset.mem_filter.mpr ⟨hw, hdv, fun l hl => ?_⟩
  rcases Nat.eq_zero_or_pos P.Y with hY0 | hYpos
  · rw [hY0] at hl
    have h0 : ((0 : ℕ) : ℝ) ^ ((1 : ℝ) / 5) = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]
    rw [h0, Nat.floor_zero] at hl
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
    omega
  · have hY1 : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hYpos
    have hl_mem : l ∈ Finset.Icc 1 ⌊(P.Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊ := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hl
      have hfl : ⌊(P.Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊ ≤ ⌊(P.Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊ :=
        Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
      exact Finset.mem_Icc.mpr ⟨h1, h2.trans hfl⟩
    have hle : (P.Y : ℝ) ^ (-(7 : ℝ) / 10) ≤ (P.Y : ℝ) ^ (-(51 : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    exact lt_of_le_of_lt hle (hgood.1 b hb l hl_mem)

end SMP

end

end KcThm26.CM.KcShiftSharp

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC (wgS mem_wgS PosOK)

noncomputable section

open ChowlaRUON ChowlaRMC


namespace SMP

open Classical

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def exits (u v : Vertex) := Finset.univ.filter (fun q : P.primes => q.val ∣ u.2 ∧ ¬q.val ∣ v.2)

def births (u : Vertex) (z : P.Memory) (v : Vertex) :=
  Finset.univ.filter (fun q : P.primes => ¬q.val ∣ u.2 ∧ q.val ∣ v.2 ∧ z q = none)

def returns (u : Vertex) (z : P.Memory) (v : Vertex) :=
  Finset.univ.filter (fun q : P.primes => ¬q.val ∣ u.2 ∧ q.val ∣ v.2 ∧ z q ≠ none)

theorem sum_lineTransition (u : Vertex) (z : P.Memory) (v : Vertex) :
    ∑ t, |P.lineTransition u z v t| = ∏ q, lineRow (P.flag u q) (z q) (P.flag v q) := by
  unfold lineTransition lineRow
  simp_rw [Finset.abs_prod]
  exact (Fintype.prod_sum (fun (q : P.primes) (t : Option (Option (ZMod q.val))) =>
    |lineStep (P.flag u q) (z q) (P.flag v q) t|)).symm

theorem lineRow_bound (u : Vertex) (z : P.Memory) (v : Vertex) :
    ∑ t, |P.lineTransition u z v t| ≤ (3 : ℝ) ^ (P.exits u v).card *
      ∏ q ∈ P.births u z v, (1 : ℝ) / ((q.val : ℝ) + 1) := by
  rw [P.sum_lineTransition]
  refine (Finset.prod_le_prod₀ (fun q _ => lineRow_nonneg _ _ _) (fun q _ => lineRow_bounded (P.flag u q) (z q) (P.flag v q))).trans_eq ?_
  rw [Finset.prod_mul_distrib]
  apply congrArg₂ (· * ·)
  · rw [← Finset.prod_const, exits, Finset.prod_filter]
    exact Finset.prod_congr rfl (fun q _ => by
      by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2 <;> simp [flag, primeFlags, hu, hv])
  · rw [births, Finset.prod_filter]
    exact Finset.prod_congr rfl (fun q _ => by
      by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2 <;> simp [flag, primeFlags, hu, hv, prime_line_mass])

theorem exits_card_le {u v : Vertex} (hu : u ∈ P.states) (ha : P.allowed u v)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) : (P.exits u v).card ≤ P.k := by
  let d := u.2.gcd v.2
  let b := u.2 / d
  have he : b * d = u.2 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b ∈ P.active := ha.1
  have hbn : b ≠ 0 := fun h => (P.state_props hu).2.1 (by simpa [h] using he.symm)
  have hcard := active_card hH hJ (Finset.mem_filter.mp hb).2
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun q : P.primes => q.val) _ Subtype.val_injective.injOn
  intro q hq
  obtain ⟨hp, hn⟩ := (Finset.mem_filter.mp hq).2
  have hd : ¬q.val ∣ d := fun hh => hn (hh.trans (Nat.gcd_dvd_right _ _))
  have hh : q.val ∣ b * d := he ▸ hp
  exact Nat.mem_primeFactors.mpr ⟨Fact.out, ((P.primeFact q).out.dvd_mul.mp hh).resolve_right hd, hbn⟩

theorem positive_return_of_change {u v : Vertex} {z t : P.Memory}
    (hz : z ≠ t) (h : P.lineTransition u z v t ≠ 0) :
    (P.returns u z v).Nonempty ∨ (P.returns v t u).Nonempty := by
  have hne : ∃ q, z q ≠ t q := by
    by_contra! hg
    exact hz (funext hg)
  obtain ⟨q, hq⟩ := hne
  have hq' := Finset.prod_ne_zero_iff.mp h q (Finset.mem_univ _)
  change lineStep (P.flag u q) (z q) (P.flag v q) (t q) ≠ 0 at hq'
  by_cases hu : q.val ∣ u.2 <;> by_cases hv : q.val ∣ v.2
  · cases h₁ : z q <;> cases h₂ : t q <;> simp [flag, primeFlags, hu, hv, h₁, h₂, lineStep] at hq hq'
  · right
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu, ?_⟩⟩
    intro ht
    cases h₁ : z q <;> simp [flag, primeFlags, hu, hv, h₁, ht, lineStep] at hq hq'
  · left
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, ?_⟩⟩
    intro hz'
    cases h₁ : t q <;> simp [flag, primeFlags, hu, hv, h₁, hz', lineStep] at hq hq'
  · simp [flag, primeFlags, hu, hv, lineStep, hq] at hq'

end SMP

end

end KcThm26.CM.KcShiftSharp

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC (wgS mem_wgS PosOK)

noncomputable section

open ChowlaRUON ChowlaRMC Classical

namespace SMP

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def divisor (u v : Vertex) := u.2.gcd v.2
def incoming (u v : Vertex) := v.2 / divisor u v
def departing (u v : Vertex) := u.2 / divisor u v

def atPrime (z : P.Memory) (p : ℕ) : Option (Option (ZMod p)) :=
  if h : p ∈ P.primes then z ⟨p, h⟩ else none

def incomingFactor (u v : Vertex) : ℕ → ℕ := factors P.lam P.H P.Jp (incoming u v)

def returnIndices (u : Vertex) (z : P.Memory) (v : Vertex) : Finset ℕ :=
  P.Jp.filter (fun i => P.atPrime z (P.incomingFactor u v i) ≠ none)

def partProd (u v : Vertex) (I : Finset ℕ) := ∏ i ∈ I, P.incomingFactor u v i

theorem allowed_arithmetic {u v : Vertex} (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (hv : v ∈ P.states) (ha : P.allowed u v) :
    IsActiveProd P.lam P.H P.Jp (incoming u v) ∧
      IsProdCard P.lam P.H P.Jp (P.Jn) (divisor u v) ∧
      Nat.Coprime (incoming u v) u.2 ∧
      v.2 = incoming u v * divisor u v ∧ u.2 = departing u v * divisor u v := by
  let d := divisor u v
  let a := incoming u v
  let b := departing u v
  have hd₁ : d ∣ u.2 := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ v.2 := Nat.gcd_dvd_right _ _
  have hb : b ∈ P.active := ha.1
  have ha' : a ∈ P.active := ha.2.1
  have hac := (Finset.mem_filter.mp ha').2
  have hbmul : b * d = u.2 := Nat.div_mul_cancel hd₁
  have hamul : a * d = v.2 := Nat.div_mul_cancel hd₂
  have hp := (P.state_props hv).2.1
  have hpos : 0 < u.2.gcd v.2 := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (P.state_props hu).2.1)
  have hcop : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hpos).symm
  have h := prodcard_quotient hH (Finset.mem_filter.mp (P.state_props hv).2.2.2.1).2 hac
    (Nat.div_dvd_of_dvd hd₂)
  change IsProdCard P.lam P.H P.Jp (P.Jn) (v.2 / a) ∧ Nat.Coprime a (v.2 / a) at h
  rw [show v.2 / a = d from Nat.div_div_self hd₂ hp] at h
  refine ⟨hac, h.1, ?_, hamul.symm, hbmul.symm⟩
  rw [← hbmul]
  exact Nat.coprime_mul_iff_right.mpr ⟨hcop, h.2⟩

theorem part_mem {u v : Vertex} (ha : P.allowed u v) (hYH : 4 * P.Y ≤ P.H)
    {I : Finset ℕ} (hI : I ⊆ P.Jp) : P.partProd u v I ∈ P.productsOn I := by
  let a := incoming u v
  have ha' : a ∈ P.active := ha.2.1
  obtain ⟨hIcc, h⟩ := Finset.mem_filter.mp ha'
  have hf := (factors_spec h).1
  have he := (factors_spec h).2
  have hd : P.partProd u v I ∣ a := by
    calc P.partProd u v I ∣ ∏ i ∈ P.Jp, P.incomingFactor u v i :=
           Finset.prod_dvd_prod_of_subset _ _ _ hI
      _ = a := he.symm
  have hap : 0 < a := by
    calc 0 < ∏ j ∈ P.Jp, P.incomingFactor u v j := Finset.prod_pos (fun j hj => (hf j hj).1.pos)
      _ = a := he.symm
  have hTpos : 0 < P.partProd u v I :=
    Finset.prod_pos (fun i hi => (hf i (hI hi)).1.pos)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hTpos, (Nat.le_of_dvd hap hd).trans
    ((Finset.mem_Icc.mp hIcc).2.trans hYH)⟩, P.incomingFactor u v, fun i hi => hf i (hI hi), rfl⟩

theorem split_product {u v : Vertex} (ha : P.allowed u v) {I : Finset ℕ}
    (hI : I ⊆ P.Jp) {i : ℕ} (hi : i ∈ I) :
    v.2 = P.incomingFactor u v i * (divisor u v * P.partProd u v (I.erase i) *
      P.partProd u v (P.Jp \ I)) := by
  have h : IsActiveProd P.lam P.H P.Jp (incoming u v) := (Finset.mem_filter.mp ha.2.1).2
  have he := (factors_spec h).2
  have hd : incoming u v * divisor u v = v.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  rw [← hd]
  conv_lhs => lhs; rw [he]
  change (∏ j ∈ P.Jp, P.incomingFactor u v j) * _ = _
  rw [← Finset.prod_sdiff hI, ← Finset.mul_prod_erase I (P.incomingFactor u v) hi]
  unfold partProd
  ring

def rawDet (u v : Vertex) := det u.1 v.1 = (v.2 : ℤ) - u.2

theorem good_return_fiber {u : Vertex} {z : P.Memory} (hH : 4 ≤ P.H) (hYH : 4 * P.Y ≤ P.H)
    (hu : u ∈ P.states) (hs : 0 < P.s) {I : Finset ℕ} {i p T : ℕ} [Fact p.Prime]
    (hi : i ∈ I) (hI : I ⊆ P.Jp) (hp : 16 ≤ p) (hbad : ¬P.exceptional u.2 (rrel P.r u.1) I i T)
    (S : Finset Vertex) (hS : ∀ v ∈ S, v ∈ P.states ∧ P.allowed u v ∧ rawDet u v ∧
      P.incomingFactor u v i = p ∧ P.partProd u v (P.Jp \ I) = T ∧
      P.atPrime z p = some (line p v.1)) : S.card ≤ 1 := by
  obtain he | ⟨v₀, hv₀⟩ := S.eq_empty_or_nonempty
  · simp [he]
  have h₀ := hS v₀ hv₀
  have ha₀ := P.allowed_arithmetic hH hu h₀.1 h₀.2.1
  have hact := (factors_spec ha₀.1).1 i (hI hi)
  have hpd := factor_dvd ha₀.1 (hI hi)
  change inIntP P.lam P.H i (P.incomingFactor u v₀ i) at hact
  change P.incomingFactor u v₀ i ∣ incoming u v₀ at hpd
  rw [h₀.2.2.2.1] at hact hpd
  have hpc : ¬p ∣ u.2 := fun h => hact.1.not_dvd_one (ha₀.2.2.1 ▸ Nat.dvd_gcd hpd h)
  have hbox {u : Vertex} (hu : u ∈ P.states) : P.s * tau P.r u.1 ∈ Set.Icc (1 : ℝ) 16 :=
    ⟨(P.wtau _ (P.state_props hu).2.2.1).1, (P.wtau _ (P.state_props hu).2.2.1).2⟩
  apply raw_target_fiber_card (p := p) (c := u.2) (Tf := T) hs (P.state_props hu).1 (hbox hu)
    hpc hact.2.2.1 hp S (divisor u) (fun v => P.partProd u v (I.erase i))
  · intro v hv
    obtain ⟨hvs, ha, hr, hf, ht, _⟩ := hS v hv
    have hh := P.split_product ha hI hi
    rw [hf, ht] at hh
    exact ⟨hbox hvs, hh, hr⟩
  · intro v hv v' hv'
    have hv'₁ := hS v hv
    have hv'₂ := hS v' hv'
    apply (line_eq_iff (P.state_props hv'₁.1).1 (P.state_props hv'₂.1).1).mp
    exact Option.some.inj (hv'₁.2.2.2.2.2.symm.trans hv'₂.2.2.2.2.2)
  · intro v hv v' hv' hn
    apply le_of_not_gt
    intro he
    have h₁ := (hS v hv).2.1
    have h₂ := (hS v' hv').2.1
    exact hbad ⟨_, (P.admissible_divisor hu h₁).2, _, (P.admissible_divisor hu h₂).2,
      _, P.part_mem h₁ hYH ((Finset.erase_subset _ _).trans hI),
      _, P.part_mem h₂ hYH ((Finset.erase_subset _ _).trans hI), hn, he⟩

theorem births_mass_le {u v : Vertex} (z : P.Memory) (hH : 4 ≤ P.H)
    (hu : u ∈ P.states) (hv : v ∈ P.states) (ha : P.allowed u v) :
    (∏ q ∈ P.births u z v, (1 : ℝ) / ((q.val : ℝ) + 1)) ≤
      1 / (P.partProd u v (P.Jp \ P.returnIndices u z v) : ℝ) := by
  let I := P.Jp \ P.returnIndices u z v
  let f := P.incomingFactor u v
  let a := incoming u v
  have hh := P.allowed_arithmetic hH hu hv ha
  have hf := factors_spec hh.1
  have he : (P.births u z v).image Subtype.val = I.image f := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨huq, hvq, hz⟩ := (Finset.mem_filter.mp hq).2
      have hpd : ¬q.val ∣ divisor u v := fun hm => huq (hm.trans (Nat.gcd_dvd_left _ _))
      rw [hh.2.2.2.1] at hvq
      have hqa : q.val ∣ a := ((P.primeFact q).out.dvd_mul.mp hvq).resolve_right hpd
      have han : a ≠ 0 := fun h => (P.state_props hv).2.1 (by simpa [show incoming u v = 0 from h] using hh.2.2.2.1)
      have hmem := Nat.mem_primeFactors.mpr ⟨(P.primeFact q).out, hqa, han⟩
      rw [factors_image hH hh.1] at hmem
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
      change f i = q.val at he
      refine Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, ?_⟩, he⟩
      intro h
      have hn := (Finset.mem_filter.mp h).2
      change P.atPrime z (f i) ≠ none at hn
      rw [he, atPrime, dite_eq_left q.property] at hn
      exact hn hz
    · intro hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hj := (Finset.mem_sdiff.mp hi).1
      have hfd : f i ∣ a := factor_dvd hh.1 hj
      have hpf := (hf.1 i hj).1
      have hfv : f i ∣ v.2 := hh.2.2.2.1 ▸ hfd.trans (dvd_mul_right _ _)
      have hfu : ¬f i ∣ u.2 := fun h => hpf.not_dvd_one (hh.2.2.1 ▸ Nat.dvd_gcd hfd h)
      have hq : f i ∈ P.primes := Finset.mem_biUnion.mpr ⟨v, hv,
        Nat.mem_primeFactors.mpr ⟨hpf, hfv, (P.state_props hv).2.1⟩⟩
      have hnone : P.atPrime z (f i) = none := by
        by_contra hn
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hj, hn⟩)
      rw [atPrime, dite_eq_left hq] at hnone
      exact Finset.mem_image.mpr ⟨⟨_, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfu, hfv, hnone⟩, rfl⟩
  let g := fun p : ℕ => (1 : ℝ) / ((p : ℝ) + 1)
  change (∏ q ∈ P.births u z v, g q.val) ≤ _
  have hfI : Set.InjOn f (I : Set ℕ) := (factors_inj hH hh.1).mono (Finset.sdiff_subset : I ⊆ P.Jp)
  rw [← Finset.prod_image (f := g) Subtype.val_injective.injOn, he, Finset.prod_image hfI]
  calc ∏ i ∈ I, g (f i) ≤ ∏ i ∈ I, (1 : ℝ) / (f i : ℝ) := by
         apply Finset.prod_le_prod₀ (fun _ _ => by unfold g; positivity)
         intro i hi
         exact one_div_le_one_div_of_le (by exact_mod_cast (hf.1 i (Finset.mem_sdiff.mp hi).1).1.pos)
           (by linarith)
    _ = _ := by simp only [partProd, Nat.cast_prod, one_div, Finset.prod_inv_distrib]; rfl

end SMP

end

end KcThm26.CM.KcShiftSharp


namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC (wgS mem_wgS PosOK)

noncomputable section

open ChowlaRUON ChowlaRMC Classical

/-- Lattice coordinates on a subset `U ⊆ W` whose elements have `d ∣ det w x` and
`|det w x / d| ≤ 17280 * Y`, allowing direct use of `ChowlaRUON.lattice_box`. -/
theorem wbox_kap_coords {W : Finset Point} {Y D d : ℕ} {s r : ℝ} {w : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hw_good : w ∈ wgS W Y d r w)
    (U : Finset Point)
    (hU : ∀ x ∈ U, x ∈ W ∧ (d : ℤ) ∣ det w x ∧ |det w x / (d : ℤ)| ≤ 17280 * (Y : ℤ)) :
    (∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((d : ℝ) * rrel r w))) ∧
    Set.InjOn (kap w d) (U : Set Point) ∧
    (∀ x ∈ U, |((kap w d x).1 : ℝ)| ≤ 17280 * (Y : ℝ) ∧
      1 / 16 ≤ ((kap w d x).2 : ℝ) + ((kap w d x).1 : ℝ) * ((d : ℝ) * rrel r w) ∧
      ((kap w d x).2 : ℝ) + ((kap w d x).1 : ℝ) * ((d : ℝ) * rrel r w) ≤ 16) := by
  obtain ⟨hwW, _, hdiow⟩ := mem_wgS hw_good
  have hgw := (hW w hwW).1
  have hD0 := COORDS_det_wstar w hgw
  have hs0 : 0 < s := by linarith [hs.1]
  have hτw : 0 < tau r w := by
    have h1 := (hW w hwW).2.1
    by_contra hle; push_neg at hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0.le hle]
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rw [← mul_assoc]
    exact hdiow l hl
  · intro x hx y hy heq
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg Prod.snd heq
    simp only [kap] at e1 e2
    have hdx : (d : ℤ) ∣ w.1 * x.2 - w.2 * x.1 := (hU x hx).2.1
    have hdy : (d : ℤ) ∣ w.1 * y.2 - w.2 * y.1 := (hU y hy).2.1
    have hq : w.1 * x.2 - w.2 * x.1 = w.1 * y.2 - w.2 * y.1 := by
      rw [← Int.ediv_mul_cancel hdx, ← Int.ediv_mul_cancel hdy, e1]
    obtain ⟨a1, a2⟩ := COORDS_decomp w x hD0
    obtain ⟨b1, b2⟩ := COORDS_decomp w y hD0
    refine Prod.ext ?_ ?_
    · linear_combination a1 - b1 + w.1 * e2 + (wstar w).1 * hq
    · linear_combination a2 - b2 + w.2 * e2 + (wstar w).2 * hq
  · intro x hx
    obtain ⟨hxW, hdx, hbound⟩ := hU x hx
    obtain ⟨-, hsx1, hsx2⟩ := hW x hxW
    obtain ⟨-, hsw1, hsw2⟩ := hW w hwW
    have hℓ := Int.ediv_mul_cancel hdx
    obtain ⟨a1, a2⟩ := COORDS_decomp w x hD0
    change x.1 = (x.1 * (wstar w).2 - x.2 * (wstar w).1) * w.1 + (w.1 * x.2 - w.2 * x.1) * (wstar w).1 at a1
    change x.2 = (x.1 * (wstar w).2 - x.2 * (wstar w).1) * w.2 + (w.1 * x.2 - w.2 * x.1) * (wstar w).2 at a2
    have hℓ_eq : (kap w d x).1 * (d : ℤ) = w.1 * x.2 - w.2 * x.1 := hℓ
    have ha1R : (x.1 : ℝ) = ((kap w d x).2 : ℝ) * (w.1 : ℝ) + ((kap w d x).1 : ℝ) * (d : ℝ) * ((wstar w).1 : ℝ) := by
      have : x.1 = (kap w d x).2 * w.1 + (kap w d x).1 * (d : ℤ) * (wstar w).1 := by
        rw [hℓ_eq]; exact a1
      exact_mod_cast this
    have ha2R : (x.2 : ℝ) = ((kap w d x).2 : ℝ) * (w.2 : ℝ) + ((kap w d x).1 : ℝ) * (d : ℝ) * ((wstar w).2 : ℝ) := by
      have : x.2 = (kap w d x).2 * w.2 + (kap w d x).1 * (d : ℤ) * (wstar w).2 := by
        rw [hℓ_eq]; exact a2
      exact_mod_cast this
    have hτx_eq : tau r x = ((kap w d x).2 : ℝ) * tau r w +
        ((kap w d x).1 : ℝ) * (d : ℝ) * (((wstar w).1 : ℝ) + r * ((wstar w).2 : ℝ)) := by
      unfold tau; rw [ha1R, ha2R]; ring
    have hrrel : rrel r w = (((wstar w).1 : ℝ) + r * ((wstar w).2 : ℝ)) / tau r w := by
      simp only [rrel, wstar, tau]; push_cast; ring
    have hrat : ((kap w d x).2 : ℝ) + ((kap w d x).1 : ℝ) * ((d : ℝ) * rrel r w) = tau r x / tau r w := by
      rw [hrrel, hτx_eq]; field_simp [hτw.ne']
    refine ⟨?_, ?_, ?_⟩
    · change |((det w x / (d : ℤ) : ℤ) : ℝ)| ≤ 17280 * (Y : ℝ)
      exact_mod_cast hbound
    · rw [hrat, le_div_iff₀ hτw]
      nlinarith
    · rw [hrat, div_le_iff₀ hτw]
      nlinarith

end

end KcThm26.CM.KcShiftSharp
