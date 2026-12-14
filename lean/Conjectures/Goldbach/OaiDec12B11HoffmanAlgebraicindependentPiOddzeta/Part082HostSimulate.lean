import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part017MesoSpec
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part038PhaseBProfile
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part073HostVerify

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskEuler
section

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

section Prefix

variable {n : ℕ}

theorem cycle_induction [NeZero n] {P : Fin n → Prop} (base : P 0)
    (step : ∀ i, P i → P (i+1)) (i : Fin n) : P i := by
  obtain _|n := n
  · exact Fin.elim0 i
  exact Fin.induction base (fun j => by simpa [Fin.coeSucc_eq_succ] using step j.castSucc) i

theorem potential_exists [NeZero n] (x : Fin n → ℚ) (h : ∑ i, x i = 0) :
    ∃ c : Fin n → ℚ, ∀ i, c (i+1) - c i = x i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  let c : Fin (n+1) → ℚ := Fin.induction 0 fun i r => r + x i.castSucc
  have aux (i : Fin n) : c (i.castSucc + 1) - c i.castSucc = x i.castSucc := by
    simp [c, Fin.coeSucc_eq_succ]
  refine ⟨c, Fin.lastCases ?_ aux⟩
  have : ∑ i, (c (i+1) - c i) = ∑ i, x i := by
    rw [Finset.sum_sub_distrib, h]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) c)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc x] at this
  simp only [aux] at this
  exact add_left_cancel this

private theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    linear_combination ht - 2 * (∑ i, y (Fin.succ i)) * hs

theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  have := area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)
  simpa [hy] using this

end Prefix

variable {V : Type}

def rot : Equiv.Perm (Dart V) :=
  (Equiv.refl V).prodCongr (Equiv.addRight 1)

theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl

def face (G : Map V) : Equiv.Perm (Dart V) :=
  G.involutive.toPerm.trans rot

theorem face_apply (G : Map V) (d : Dart V) :
    face G d = rot (G.flip d) := rfl

structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn

namespace Net

variable {b : ℕ} (n : Net V b)

def boundary : List (Dart V) := List.ofFn n.t

theorem mem (i : Fin b) : n.t i ∈ n.boundary := by simp [boundary]

theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj

theorem fixed_of_mem (d : Dart V) (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i

theorem other {d : Dart V} (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  fun he => hd (by rwa [← n.g.flip_flip d, n.fixed_of_mem _ he])

def A : Submodule ℚ (Dart V → ℚ) := {
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}, add_mem' hx hy := fun d hd => by
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]
}

def B : n.A →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem flow_iff (x : n.A) : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨fun h => funext h.sum, fun h => ⟨fun v => congrFun h v, x.property⟩⟩

def C : Submodule ℚ (Dart V → ℚ) := {
  carrier := {c | ∀ d ∉ n.boundary, c (face n.g d) = c d}, add_mem' hx hy := fun d hd => by simp [hx d hd, hy d hd]
  zero_mem' := fun _ _ => rfl
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]
}

theorem cross (c : n.C) {d : Dart V} (hd : d ∉ n.boundary) :
    c.val (rot d) = c.val (n.g.flip d) := by
  simpa [face_apply] using c.property _ (n.other hd)

def deriv (c : Dart V → ℚ) (d : Dart V) : ℚ := c (rot d) - c d

theorem flow_deriv (c : n.C) : n.g.Flow n.boundary (deriv c.val) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => c.val (v,p))
  · intro d hd
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp [deriv, h, n.cross c hd]

def toFlow {x : Dart V → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  ⟨⟨x,hx.neg⟩, (n.flow_iff _).mp hx⟩

def D [NeZero b] : n.C →ₗ[ℚ] LinearMap.ker n.B × ℚ where
  toFun c := (n.toFlow (n.flow_deriv c), c.val (n.t 0))
  map_add' x y := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (x.val + y.val) d = deriv x.val d + deriv y.val d
    simp [deriv]; ring
  map_smul' r x := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (r • x.val) d = r • deriv x.val d
    simp [deriv, mul_sub]

theorem D_injective [NeZero b] : Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h₀ : c.val (n.t 0) = 0 := congrArg Prod.snd hc
  have h (d : Dart V) : c.val (rot d) = c.val d :=
    sub_eq_zero.mp (congrArg (fun p => p.1.val.val d) hc)
  have hp' (v : V) : ∀ p : Port, c.val (v,p) = c.val (v,0) := by
    exact cycle_induction rfl (fun p ih => (h (v,p)).trans ih)
  have hp (d : Dart V) : c.val d = c.val (d.1,0) := hp' _ _
  refine Subtype.ext (funext fun d => ?_)
  change c.val d = 0
  rw [← h₀, hp d, hp (n.t 0)]
  refine (n.conn _ _).const (fun v => c.val (v,0)) ?_
  intro d
  by_cases hd : d ∈ n.boundary
  · rw [n.fixed_of_mem d hd]
  · rw [← hp d, ← hp (n.g.flip d), ← n.cross c hd, h]

private def single {α : Type} (a : α) (i : α) : ℚ :=
  if i = a then 1 else 0

private theorem sum_single_port (d : Dart V) (v : V) :
    ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]

private theorem dot_single {α : Type} [Fintype α] (a : α) (w : α → ℚ) :
    ∑ i, w i * single a i = w a := by simp [single]

private def endSpike (i : Fin b) : n.A := ⟨single (n.t i), by
  intro d hd
  have h : d ≠ n.t i := by rintro rfl; exact hd (n.mem i)
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd (e.symm ▸ n.mem i)
  simp [single,h,k]⟩

private theorem B_endSpike (i : Fin b) :
    n.B (n.endSpike i) = single (n.t i).1 := funext (sum_single_port _)

private def spike (d : Dart V) : n.A := ⟨single d - single (n.g.flip d), by
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    show n.g.flip p = d ↔ p = n.g.flip d from n.g.involutive.eq_iff]
  split_ifs <;> rfl⟩

private theorem B_spike (d : Dart V) :
    n.B (n.spike d) = single d.1 - single (n.g.flip d).1 := by
  ext v
  simp [B, spike, Finset.sum_sub_distrib, sum_single_port]
private theorem endSpike_t (i j : Fin b) : (n.endSpike i).val (n.t j) = single i j := by
  simp [endSpike, single, n.inj.eq_iff]

private theorem spike_t (d : Dart V) (j : Fin b) : (n.spike d).val (n.t j) = 0 := by
  have h : n.t j = n.g.flip d ↔ n.t j = d := by rw [← n.g.involutive.eq_iff, n.fixed]
  simp [spike, single, h]; split_ifs <;> simp

private theorem range_single [NeZero b] (v : V) : ∃ z, n.B z = single v := by
  refine (n.conn (n.t 0).1 v).induct (P := fun w => ∃ z, n.B z = single w) ⟨_, n.B_endSpike _⟩ ?_
  rintro w p ⟨z,hz⟩
  exact ⟨z - n.spike (w,p), by rw [map_sub, hz, B_spike]; simp⟩

theorem B_surjective [Fintype V] [NeZero b] : Surjective n.B := by
  choose z hz using n.range_single
  intro f
  refine ⟨∑ v, f v • z v, ?_⟩
  ext
  simp [map_sum, hz, single]

section Area

variable [Fintype V]

theorem totalFormula (x y c : Dart V → ℚ) (hc : deriv c = x)
    (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this

theorem boundarySum {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) :
    ∑ i, y (n.t i) = 0 := by
  simpa [boundary, List.map_ofFn, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem

theorem outerFormula [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (n.t i))
    (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map fun d => (x d,y d)) = ∑ i, (2*z i + x (n.t i))*y (n.t i) := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz (n.boundarySum hy)

private def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := ∑ d, a d * y.val d - ∑ i, w i * y.val (n.t i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' r _ := by simp [mul_left_comm _ r, mul_sub, Finset.mul_sum]

private theorem discrepancy_endSpike (a : Dart V → ℚ) (w : Fin b → ℚ) (i : Fin b) :
    n.discrepancy a w (n.endSpike i) = a (n.t i) - w i := by
  simp only [discrepancy, LinearMap.coe_mk, AddHom.coe_mk, endSpike_t, dot_single]
  simp [endSpike, dot_single]

private theorem discrepancy_spike (a : Dart V → ℚ) (w : Fin b → ℚ) (d : Dart V) :
    n.discrepancy a w (n.spike d) = a d - a (n.g.flip d) := by
  simp [discrepancy, spike_t]
  simp [spike, mul_sub, Finset.sum_sub_distrib, dot_single]

variable [NeZero b]

private theorem exact_discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ)
    (h : ∀ y, n.B y = 0 → n.discrepancy a w y = 0) :
    ∃ s : V → ℚ, (∀ i, a (n.t i) - w i = s (n.t i).1) ∧
      (∀ d, a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1) := by
  have k (y z : n.A) (e : n.B y = n.B z) :
      n.discrepancy a w y = n.discrepancy a w z := by
    rw [← sub_eq_zero, ← map_sub]; exact h _ (by simp [e])
  choose u hu using n.range_single
  refine ⟨fun v => n.discrepancy a w (u v), ?_, ?_⟩
  · intro i
    rw [← n.discrepancy_endSpike]; apply k
    rw [B_endSpike, hu]
  · intro d
    rw [← n.discrepancy_spike, ← map_sub]; apply k
    rw [B_spike, map_sub, hu, hu]

def Follows (c : Dart V → ℚ) :=
  ∀ i, c (face n.g (n.t i)) = c (n.t (i+1))

theorem integrate (h : n.g.Disk n.boundary) (x : Dart V → ℚ)
    (hx : n.g.Flow n.boundary x) (r : ℚ) :
    ∃ c : n.C, deriv c.val = x ∧ c.val (n.t 0) = r ∧ n.Follows c.val := by
  obtain ⟨c, hc⟩ : ∃ c, deriv c = x := by
    choose p hp using fun v => potential_exists _ (hx.sum v)
    exact ⟨fun d => p d.1 d.2, funext (fun d => hp _ _)⟩
  have hc' (d : Dart V) : c (rot d) - c d = x d := congrFun hc d
  obtain ⟨z,hz⟩ := potential_exists (fun i => x (n.t i)) (n.boundarySum hx)
  let a (d : Dart V) := 2*c d + x d
  let w (i : Fin b) := 2*z i + x (n.t i)
  have hd (y : n.A) (hy' : n.B y = 0) : n.discrepancy a w y = 0 := by
    have hy := (n.flow_iff y).mpr hy'
    let u (d : Dart V) := (x d, y.val d)
    have hu : n.g.Flow n.boundary u := by
      constructor
      · intro v
        ext <;> simp [u,Prod.fst_sum,Prod.snd_sum,hx.sum,hy.sum]
      · intro d dmem; exact Prod.ext (hx.neg d dmem) (hy.neg d dmem)
    exact sub_eq_zero.mpr <| (n.totalFormula _ _ _ hc hy).symm.trans <|
      (h u hu).trans (n.outerFormula _ _ _ hz hy)
  obtain ⟨s, hs, he⟩ := n.exact_discrepancy a w hd
  dsimp [a,w] at hs he
  let c' (d : Dart V) := c d - s d.1/2 + (r-z 0)
  have mem : c' ∈ n.C := by
    intro d hnot
    rw [face_apply]
    have hr (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [c', hr]
    linear_combination hc' (n.g.flip d) - he d / 2 + hx.neg d hnot / 2
  have trace (i : Fin b) : c' (n.t i) = z i + (r-z 0) := by
    dsimp [c']; linear_combination hs i / 2
  have gradient (d : Dart V) : c' (rot d) - c' d = x d := by
    simpa [c', rot_apply] using hc' d
  refine ⟨⟨c',mem⟩, funext gradient, ?_, ?_⟩
  · change c' (n.t 0) = r
    rw [trace]; ring
  · intro i
    rw [face_apply, n.fixed]
    change c' (rot (n.t i)) = c' (n.t (i+1))
    linear_combination gradient (n.t i) + trace i - trace (i+1) - hz i

theorem integrated_area (c : n.C) (hf : n.Follows c.val)
    (x y : Dart V → ℚ) (hx : deriv c.val = x) (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = area (n.boundary.map fun d => (x d,y d)) := by
  subst x
  let z (i : Fin b) := c.val (n.t i)
  have hz (i : Fin b) : z (i+1) - z i = deriv c.val (n.t i) := by
    simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [n.totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c.val d + deriv c.val d)*y d
  have hn (d : Dart V) (hd : d ∉ n.boundary) : f (n.g.flip d) = - f d := by
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp only [f, hy.neg d hd, deriv, h, n.cross c hd]
    ring
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm

theorem disk_iff :
    n.g.Disk n.boundary ↔ Surjective n.D ∧ ∀ c : n.C, n.Follows c.val := by
  constructor
  · intro h
    have g (p : LinearMap.ker n.B × ℚ) : ∃ c, n.D c = p ∧ n.Follows c.val := by
      obtain ⟨c,h₁,h₂,h₃⟩ := n.integrate h _ ((n.flow_iff p.1.val).mpr p.1.property) p.2
      exact ⟨c, Prod.ext (Subtype.ext <| Subtype.ext h₁) h₂, h₃⟩
    refine ⟨fun p => ?_, fun c => ?_⟩
    · obtain ⟨c,hc,_⟩ := g p; exact ⟨c,hc⟩
    · obtain ⟨c',hc',hf⟩ := g (n.D c)
      rwa [← n.D_injective hc']
  · rintro ⟨hs,hf⟩ u hu
    have hx : n.g.Flow n.boundary (fun d => (u d).1) :=
      ⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg Prod.fst (hu.neg d hd)⟩
    have hy : n.g.Flow n.boundary (fun d => (u d).2) :=
      ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd => congrArg Prod.snd (hu.neg d hd)⟩
    obtain ⟨c,hc⟩ := hs (n.toFlow hx,0)
    exact n.integrated_area c (hf c) _ _ (congrArg (fun p => p.1.val.val) hc) hy

end Area

private theorem surj_iff {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module ℚ U] [Module ℚ W] [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (f : U →ₗ[ℚ] W × ℚ) (hi : Injective f) :
    Surjective f ↔ finrank ℚ U = finrank ℚ W + 1 := by
  rw [← finrank_self ℚ, ← finrank_prod]
  exact ⟨fun h => (LinearEquiv.ofBijective f ⟨hi,h⟩).finrank_eq,
   fun h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hi⟩

theorem criterion [NeZero b] [Fintype V] :
    n.g.Disk n.boundary ↔
      (finrank ℚ n.C + Nat.card V = finrank ℚ n.A + 1) ∧
      (∀ c : n.C, n.Follows c.val) := by
  rw [disk_iff]
  apply and_congr_left'
  have hh := surj_iff (U := n.C) (W := LinearMap.ker n.B) n.D n.D_injective
  rw [hh, ← n.B.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr n.B_surjective, finrank_top, finrank_pi,
    Nat.card_eq_fintype_card]
  omega

theorem finrank_restrict [Fintype V] (S : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (h : Bijective (fun c : S => fun d : Subtype P => c.val d.val)) :
    finrank ℚ S = Nat.card (Subtype P) := by
  let f : S →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [(LinearEquiv.ofBijective f h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

theorem finrank_A [Fintype V] {K : Type} [LinearOrder K]
    (key : Dart V → K) (hi : Injective key) (P : Dart V → Prop)
    (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ key d < key (n.g.flip d)) :
    finrank ℚ n.A = Nat.card (Subtype P) := by
  rw [finrank_restrict n.A P]
  constructor
  · intro x y e
    have h d (hd : P d) : x.val d = y.val d := congrFun e ⟨d,hd⟩
    ext d
    by_cases hd : d ∈ n.boundary
    · exact h d ((hp d).mpr (.inl hd))
    rcases lt_trichotomy (key d) (key (n.g.flip d)) with hlt|he|hgt
    · exact h d ((hp d).mpr (.inr hlt))
    · have zero (z : n.A) : z.val d = 0 := neg_eq_self.mp
        (by rw [← z.property _ hd, ← hi he])
      rw [zero, zero]
    · rw [← neg_inj, ← x.property d hd, ← y.property d hd]
      apply h; rw [hp, flip_flip]; exact .inr hgt
  · intro f
    let x d := if h : P d then f ⟨d,h⟩ else
      if h : P (n.g.flip d) then -f ⟨_,h⟩ else 0
    refine ⟨⟨x,?_⟩, ?_⟩
    · intro d hd
      simp only [x, flip_flip]
      have : P d → ¬ P (n.g.flip d) := by
        simp [hp, hd, n.other hd]
        exact fun h => h.le
      split_ifs <;> simp_all
    · funext d
      exact dite_eq_left d.property

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

structure Runs (D : Type) (M b : ℕ) where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ d e, mark d ≠ none → mark e = none → key d ≤ key e

namespace Runs

abbrev Label (M b : ℕ) := Fin M × Fin M × Option (Fin b)

variable {D : Type} {M b : ℕ} (r : Runs D M b)

/-- Current label must have matching distance (or be the root);
root-key and end-mark are constant along the run. -/
structure Check (key : Fin M) (mark : Option (Fin b)) (l l' : Label M b) : Prop where
  le : l.1 ≤ key
  here : l.1 = key → l.2.1.val = 0 ∧ l.2.2 = mark
  there : l.1 ≠ key → mark = none ∧ l.2.1.val = l'.2.1.val + 1
  carry : mark = none → l'.1 = l.1 ∧ l'.2.2 = l.2.2

include r in theorem finite : Finite D := Finite.of_injective _ r.inj

def step (d : D) := if r.mark d = none then r.perm d else d

def orbit (d : D) : Set D := Set.range fun n => r.step^[n] d
theorem orbit_self (d : D) : d ∈ r.orbit d := ⟨0,rfl⟩

theorem best (d : D) :
    ∃ e ∈ r.orbit d, ∀ f ∈ r.orbit d, r.key e ≤ r.key f := by
  have := r.finite
  let := Fintype.ofFinite D
  simpa using Finset.exists_min_image (r.orbit d).toFinset r.key
    ⟨d,Set.mem_toFinset.mpr (r.orbit_self d)⟩

def root (d : D) := (r.best d).choose

theorem mem (d : D) : r.root d ∈ r.orbit d := (r.best d).choose_spec.1

theorem optimal (d e : D) (h : e ∈ r.orbit d) : r.key (r.root d) ≤ r.key e :=
  (r.best d).choose_spec.2 e h

theorem next_le (d : D) : r.key (r.root (r.step d)) ≤ r.key d := by
  have := r.finite
  by_cases hd : r.mark d = none
  swap
  · rw [show r.step d = d by simp [step,hd]]
    exact r.optimal _ _ (r.orbit_self d)
  let S := r.orbit (r.step d)
  by_cases h : ∃ e ∈ S, r.mark e ≠ none
  · obtain ⟨e,hem,he⟩ := h
    exact (r.optimal _ e hem).trans (r.priority e d he hd)
  have closed : Set.MapsTo r.perm S S := by
    intro e he
    have m : r.mark e = none := by_contra fun ne => h ⟨e,he,ne⟩
    rw [show r.perm e = r.step e by simp [step,m]]
    obtain ⟨i,rfl⟩ := he
    exact ⟨i+1, iterate_succ_apply' ..⟩
  let p (e : S) : S := ⟨r.perm e, closed e.property⟩
  have sur : Surjective p := Finite.surjective_of_injective
    fun _ _ eq => Subtype.ext (r.perm.injective (congrArg Subtype.val eq))
  obtain ⟨e,he⟩ := sur ⟨_,r.orbit_self (r.step d)⟩
  have eq : r.perm e = r.step d := congrArg Subtype.val he
  have ed : e.val = d := r.perm.injective (by simpa [step,hd] using eq)
  apply r.optimal
  exact (show d ∈ S from ed ▸ e.property)

theorem root_step (d : D) : r.root (r.step d) = r.root d := by
  apply r.inj
  apply le_antisymm
  · obtain ⟨i,hi⟩ := r.mem d
    cases i with
    | zero =>
      have : d = r.root d := hi
      exact (r.next_le d).trans_eq (congrArg _ this)
    | succ i => exact r.optimal _ _ ⟨i,hi⟩
  · obtain ⟨i,hi⟩ := r.mem (r.step d)
    exact r.optimal _ _ ⟨i+1, hi⟩
theorem root_next (d : D) (hd : r.mark d = none) : r.root (r.perm d) = r.root d := by
  simpa [step,hd] using r.root_step d

theorem root_stop (d : D) (hd : r.mark d ≠ none) : r.root d = d := by
  obtain ⟨i,hi⟩ := r.mem d
  exact hi.symm.trans (iterate_fixed (show r.step d = d by simp [step,hd]) i)

theorem invariant {α : Type} (f : D → α)
    (hf : ∀ d, r.mark d = none → f (r.perm d) = f d) (d : D) :
    f (r.root d) = f d := by
  suffices h : ∀ i, f (r.step^[i] d) = f d by
    obtain ⟨i,hi⟩ := r.mem d
    rw [← hi]; exact h i
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact Eq.trans (show f (r.step _) = f _ by unfold step; split; exact hf _ ‹_›; rfl) ih

theorem root_root (d : D) : r.root (r.root d) = r.root d :=
  r.invariant r.root r.root_next d

theorem reaches (d : D) : ∃ i, r.step^[i] d = r.root d := r.mem d

def distance (d : D) := Nat.find (r.reaches d)

theorem distance_spec (d : D) : r.step^[r.distance d] d = r.root d :=
  Nat.find_spec (r.reaches d)

theorem distance_zero (d : D) (hd : r.root d = d) : r.distance d = 0 :=
  Nat.eq_zero_of_le_zero <| Nat.find_min' (r.reaches d) (by rw [hd]; rfl)

theorem distance_step (d : D) (hd : r.root d ≠ d) :
    r.distance d = r.distance (r.step d) + 1 := by
  apply le_antisymm
  · exact Nat.find_min' (r.reaches d) ((r.distance_spec (r.step d)).trans (r.root_step d))
  · have h := r.distance_spec d
    cases e : r.distance d with
    | zero =>
      rw [e, iterate_zero_apply] at h; exact (hd h.symm).elim
    | succ i =>
      apply Nat.succ_le_succ
      exact Nat.find_min' (r.reaches (r.step d)) (by rw [r.root_step, ← h, e]; rfl)

theorem bounded (d : D) : r.distance d < M := by
  have aux (i : ℕ) : i ≤ r.distance d →
      r.distance (r.step^[i] d) + i = r.distance d := by
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      rw [iterate_succ_apply']
      have := ih (by omega)
      have hn : r.root (r.step^[i] d) ≠ r.step^[i] d :=
        fun he => by have := r.distance_zero _ he; omega
      have := r.distance_step _ hn
      omega
  let f (i : Fin (r.distance d+1)) := r.step^[i.val] d
  have hinj : Injective f := by
    intro i j e
    unfold f at e
    have hi := aux i (by omega)
    have hj := aux j (by omega)
    rw [e] at hi
    exact Fin.ext (by omega)
  rw [Nat.lt_iff_add_one_le]
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ (r.inj.comp hinj)

def label (d : D) : Label M b :=
  (r.key (r.root d), ⟨r.distance d,r.bounded d⟩, r.mark (r.root d))
theorem valid (d : D) : Check (r.key d) (r.mark d) (r.label d) (r.label (r.perm d)) := by
  unfold label
  constructor
  · exact r.optimal _ _ (r.orbit_self d)
  · intro e
    have he := r.inj (show r.key (r.root d) = r.key d from e)
    exact ⟨r.distance_zero d he, congrArg _ he⟩
  · intro e
    have he : r.root d ≠ d := fun h => e (congrArg _ h)
    have hm : r.mark d = none := by_contra fun h => he (r.root_stop d h)
    exact ⟨hm, by simpa [step,hm] using r.distance_step d he⟩
  · intro hm; simp [r.root_next d hm]

theorem unique (l : D → Label M b)
    (h : ∀ d, Check (r.key d) (r.mark d) (l d) (l (r.perm d))) :
    l = r.label := by
  let s := r.label
  have hs := r.valid
  have mono (a c : D → Label M b)
      (ha : ∀ d, Check (r.key d) (r.mark d) (a d) (a (r.perm d)))
      (hc : ∀ d, Check (r.key d) (r.mark d) (c d) (c (r.perm d)))
      (d : D) : (c d).1 ≤ (a d).1 := by
    induction d using (measure (fun d => (a d).2.1.val)).wf.induction with
    | h d ih =>
      by_cases e : (a d).1 = r.key d
      · rw [e]; exact (hc d).le
      obtain ⟨m,k⟩ := (ha d).there e
      rw [← ((ha d).carry m).1, ← ((hc d).carry m).1]
      exact ih _ (show (a (r.perm d)).2.1.val < (a d).2.1.val by omega)
  have he (d : D) : (l d).1 = (r.label d).1 :=
    le_antisymm (mono s l hs h d) (mono l s h hs d)
  funext d
  induction d using (measure (fun d => (l d).2.1.val)).wf.induction with
  | h d ih =>
    refine Prod.ext (he d) ?_
    by_cases e : (l d).1 = r.key d
    · obtain ⟨k,f⟩ := (h d).here e
      obtain ⟨k',f'⟩ := (hs d).here (by rwa [← he])
      exact Prod.ext (Fin.ext (k.trans k'.symm)) (f.trans f'.symm)
    · obtain ⟨m,k⟩ := (h d).there e
      have k' := ((hs d).there (by rwa [← he])).2
      have eq := ih (r.perm d) (show (l (r.perm d)).2.1.val < (l d).2.1.val by omega)
      refine Prod.ext (Fin.ext (by rw [k,k',eq])) ?_
      rw [← ((h d).carry m).2, ← ((hs d).carry m).2, eq]

theorem at_root (d : D) : (r.label d).1 = r.key d ↔ r.root d = d :=
  r.inj.eq_iff

variable [NeZero b]

def Ordered : Prop :=
  ∀ d i, r.mark d = some i → (r.label (r.perm d)).2.2 = some (i+1)

theorem Ordered.each {r : Runs D M b} (h : r.Ordered) (h₀ : ∃! d, r.mark d = some 0)
    (i : Fin b) : ∃! d, r.mark d = some i := by
  have := r.finite
  let := Fintype.ofFinite D
  let w (i : Fin b) (d : D) : ℕ := if r.mark d = some i then 1 else 0
  have hs (j : Fin b) : (∃! d, r.mark d = some j) ↔ ∑ d, w j d = 1 := by
    simp [w, Finset.card_eq_one, Finset.ext_iff]
    apply exists_congr
    intro d
    change (r.mark d = some j ∧ ∀ d', r.mark d' = some j → d' = d) ↔ _
    exact ⟨fun ⟨hd,hu⟩ d' => ⟨hu d', by rintro rfl; exact hd⟩,
      fun e => ⟨(e d).mpr rfl, fun d' => (e d').mp⟩⟩
  refine cycle_induction (P := fun i => ∃! d, r.mark d = some i) h₀ ?_ i
  intro j hj
  let g d := w (j+1) (r.root d)
  have he (d : D) : w (j+1) d + g (r.perm d) = w j d + g d := by
    cases e : r.mark d with
    | none => simp [g,w,e,r.root_next d e]
    | some k =>
      have next : r.mark (r.root (r.perm d)) = some (k+1) := h d k e
      simp [g,w,e,r.root_stop d (by simp [e]),next,add_comm]
  rw [hs] at hj ⊢
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun d _ => he d)
  simpa [Finset.sum_add_distrib, Equiv.sum_comp r.perm, hj] using sum
end Runs

namespace Net

variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g)
    (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)

include mark

theorem marked (d : Dart V) : d ∈ n.boundary ↔ r.mark d ≠ none := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp [(mark (n.t i) i).mpr rfl]
  · intro h
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
    rw [(mark _ i).mp hi]
    exact n.mem i

include perm

theorem mem_C (c : Dart V → ℚ) :
    c ∈ n.C ↔ ∀ d, c (r.root d) = c d := by
  constructor
  · intro hc
    apply r.invariant
    intro d hd
    rw [perm]
    exact hc d (by simp [n.marked r mark,hd])
  · intro hc d hd
    have : r.mark d = none := by simpa [n.marked r mark] using hd
    rw [← perm, ← hc (r.perm d), r.root_next d this, hc]

theorem finrank_C [Fintype V] :
    finrank ℚ n.C = Nat.card {d // r.root d = d} := by
  apply finrank_restrict
  constructor
  · intro c c' e
    ext d
    rw [← (n.mem_C r perm mark _).mp c.property d, ← (n.mem_C r perm mark _).mp c'.property d]
    exact congrFun e ⟨_, r.root_root _⟩
  · intro f
    let c d := f ⟨r.root d, r.root_root d⟩
    have hc : c ∈ n.C :=
      (n.mem_C r perm mark _).mpr fun d => congrArg f (Subtype.ext (r.root_root d))
    exact ⟨⟨c,hc⟩, funext fun d => congrArg f (Subtype.ext d.property)⟩

variable [NeZero b]

theorem follows_iff : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered := by
  constructor
  · intro h d i hi
    obtain rfl := (mark d i).mp hi
    change r.mark (r.root _) = _
    rw [mark]
    let c (d : Dart V) : ℚ := if r.root d = n.t (i+1) then 1 else 0
    have hc : c ∈ n.C := by rw [n.mem_C r perm mark]; simp [c,r.root_root]
    have he : c (r.perm (n.t i)) = c (n.t (i+1)) := by rw [perm]; exact h ⟨c,hc⟩ i
    have k : r.root (n.t (i+1)) = n.t (i+1) :=
      r.root_stop _ ((n.marked r mark _).mp (n.mem _))
    simpa [c,k] using he
  · intro h c i
    have e : r.root (r.perm (n.t i)) = n.t (i+1) :=
      (mark _ _).mp (h _ i ((mark _ i).mpr rfl))
    rw [← perm, ← e, (n.mem_C r perm mark _).mp c.property]

theorem criterion_runs [Fintype V] :
    n.g.Disk n.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)} + 1) ∧
      r.Ordered := by
  rw [criterion, n.finrank_C r perm mark, n.follows_iff r perm mark,
    n.finrank_A r.key r.inj (fun d => r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d))]
  simp [n.marked r mark]

end Net

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
section

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}

def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none

def key (n : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*n.val + p.val + (if mark t p = none then 4*M else 0), by
    have : p.val < 4 := p.isLt; split <;> omega⟩

def runs (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name) :
    Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,p⟩ ⟨w,q⟩ e
    have h := congrArg Fin.val e
    simp only [key] at h
    have : p.val < 4 := p.isLt
    have : q.val < 4 := q.isLt
    obtain ⟨h₁,h₂⟩ : name v = name w ∧ p.val = q.val := by split_ifs at h <;> omega
    exact Prod.ext (hi h₁) (Fin.ext h₂)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt; omega

section Criterion

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)

theorem mark_eq (v : V) (p : Port) (i : Fin b) :
    ((runs G t name hi)).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]

theorem each_iff (i : Fin b) :
    (∃! d, ((runs G t name hi)).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique, mark_eq]

def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1

theorem criterion [NeZero b] [Fintype V] (hr : ∃! v, t v = some 0) (conn : G.Preconn) :
    G.Panel t ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧
      CountEq G (runs G t name hi) ∧ ((runs G t name hi)).Ordered := by
  have aux (each : ∀ i, ∃! v, t v = some i)
      (stub : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G (runs G t name hi) ∧ ((runs G t name hi)).Ordered := by
    have inj : Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i, ← hf j, e])
    let n : Net V b := {
      g := G, conn := conn
      t i := (f i,0)
      inj := fun _ _ e => inj (congrArg Prod.fst e)
      fixed i := stub _ (by simp [hf])
    }
    apply n.criterion_runs (runs G t name hi) rfl
    rintro ⟨v,p⟩ i
    rw [mark_eq]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨h,k⟩ => ⟨(each i).unique k (hf i),h⟩, by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.stub, (aux h.each h.stub _ h.terminal_root).mp h.disk⟩
  · rintro ⟨stub,num,ord⟩
    have each (i) : ∃! v, t v = some i :=
      (each_iff G t name hi i).mp (ord.each ((each_iff ..).mpr hr) i)
    exact ⟨conn, each, stub, fun f hf => (aux each stub f hf).mpr ⟨num,ord⟩⟩

end Criterion

def count (P : Port → Prop) := Nat.card (Subtype P)

theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))

theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]

abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b

def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2

def nextLabel (e : Env (Data M b)) (p : Port) :=
  (e.nbr p).1.2.2 ((e.nbr p).2+1)

def Generate (e : Env (Data M b)) :=
  ∀ p, Runs.Check (code (e.self,p)) (mark e.self.1 p) (e.self.2.2 p) (nextLabel e p)

def left (e : Env (Data M b)) :=
  count (fun p => (e.self.2.2 p).1 = code (e.self,p)) + 1

def right (e : Env (Data M b)) :=
  count fun p => mark e.self.1 p ≠ none ∨ code (e.self,p) < code (e.nbr p)

def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  (∀ p i, mark e.self.1 p = some i → (nextLabel e p).2.2 = some (i+1))

section Data

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)

def view (c : V → Tags M b) (v : V) : Env (Data M b) :=
  G.env (fun x => (t x,name x,c x)) v

variable (hi : Injective name)

include hi

theorem generate_iff (c : V → Tags M b) :
    (∀ v, Generate ((view G t name) c v)) ↔ c = fun v p => ((runs G t name hi)).label (v,p) := by
  constructor
  · intro h
    exact funext fun v => funext fun p =>
      congrFun (((runs G t name hi)).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)) (v,p)
  · rintro rfl v p; exact ((runs G t name hi)).valid (v,p)

theorem gen_unique : ∃! c, ∀ v, Generate ((view G t name) c v) := by
  simp [generate_iff G t name hi]

theorem verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (conn : G.Preconn)
    (c : V → Tags M b) (hc : ∀ v, Generate ((view G t name) c v)) :
    G.Panel t ↔
      (∀ v, Verify ((view G t name) c v)) ∧
      ∑ v, left ((view G t name) c v) = ∑ v, right ((view G t name) c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  let e := (view G t name) (fun v p => ((runs G t name hi)).label (v,p))
  have test :
      (∀ v, Verify (e v)) ↔
        (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ ((runs G t name hi)).Ordered := by
    constructor
    · intro h
      exact ⟨fun v hv => ((runs G t name hi)).inj ((h v).1 hv), fun d => (h d.1).2 d.2⟩
    · rintro ⟨hs,ho⟩ v
      exact ⟨fun hv => congrArg ((runs G t name hi)).key (hs v hv), fun p => ho (v,p)⟩
  have cnt : (∑ v, left (e v) = ∑ v, right (e v) + 1) ↔ CountEq G (runs G t name hi) := by
    rw [CountEq, ← sum_count, ← sum_count]
    have L (v) : left (e v) = count (fun p => ((runs G t name hi)).root (v,p) = (v,p)) + 1 := by
      simp_rw [← ((runs G t name hi)).at_root]
      rfl
    simp only [L, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    rfl
  rw [criterion G t name hi hr conn, test, cnt]
  tauto

end Data

variable (N : NameScheme M) (S : SumScheme M 5)

abbrev alphabet (b : ℕ) := N.alphabet × Tags M b × S.alphabet × S.alphabet

theorem card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  simp only [alphabet, Tags, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card (Option (Fin b)) = b+1 by simp [Nat.card_eq_fintype_card], Port]
  let u := M+b+2
  have hu : 2 ≤ u := by omega
  have h8 : 8*u ≤ u^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (show 2^3 ≤ _ from Nat.pow_le_pow_left hu _)
  have hM : 8*M ≤ u^4 := by omega
  have hb : b+1 ≤ u^1 := by rw [pow_one]; omega
  have hN := N.card.trans (Nat.pow_le_pow_left (show M+2 ≤ u by omega) _)
  have hS := S.card.trans (Nat.pow_le_pow_left (show M+5+2 ≤ u^4 by omega) _)
  apply (Nat.mul_le_mul hN (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM (Nat.mul_le_mul hM hb)) 4)
    (Nat.mul_le_mul hS hS))).trans
  simp only [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

variable [NeZero b]

def root (t : Option (Fin b)) := decide (t = some 0)

def project (e : (Env (Option (Fin b) × alphabet N S b))) : Env (Data M b) :=
  e.map fun x => (x.1,N.name x.2.1,x.2.2.1)

structure Fill (e : (Env (Option (Fin b) × alphabet N S b))) : Prop where
  names : N.test (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project N S e)
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) (left (project N S e))
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) (right (project N S e))

def Accept (e : (Env (Option (Fin b) × alphabet N S b))) :=
  Verify (project N S e) ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1

section Proof

variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)

def loc (c : V → alphabet N S b) (v : V) : (Env (Option (Fin b) × alphabet N S b)) :=
  G.env (fun x => (t x,c x)) v

include hr

omit [Fintype V] in
theorem root_unique : ∃! v, (root ∘ t) v = true := by simpa [root] using hr

theorem fill_unique (hm : Nat.card V ≤ M) (conn : G.Preconn) :
    ∃! c, ∀ v, Fill N S ((loc N S G t) c v) := by
  have hu := root_unique t hr
  obtain ⟨n, hn, un⟩ := N.valid G _ hm hu conn
  let name := N.name ∘ n
  have hi : Injective name := (N.sound G _ hu n hn).2.1
  obtain ⟨p, hp, up⟩ := gen_unique G t name hi
  let e := view G t name p
  obtain ⟨a, ha, ua⟩ := S.valid G _ hm hu conn (left ∘ e)
    (fun _ => Nat.succ_le_succ (count_le _))
  obtain ⟨b', hb, ub⟩ := S.valid G _ hm hu conn (right ∘ e)
    (fun _ => (count_le _).trans (by decide))
  refine ⟨fun v => (n v,p v,a v,b' v), fun v => ⟨hn v,hp v,ha v,hb v⟩, ?_⟩
  intro c hc
  have hn' : (fun v => (c v).1) = n := un _ fun v => (hc v).names
  subst n
  have hp' : (fun v => (c v).2.1) = p := up _ fun v => (hc v).tags
  subst p
  have ha' : (fun v => (c v).2.2.1) = a := ua _ fun v => (hc v).lhs
  have hb' : (fun v => (c v).2.2.2) = b' := ub _ fun v => (hc v).rhs
  rw [← ha', ← hb']

theorem fill_sound (c : V → alphabet N S b) (hc : ∀ v, Fill N S ((loc N S G t) c v)) :
    (G.Panel t ↔ ∀ v, Accept N S ((loc N S G t) c v)) ∧
    Injective (fun v => N.name (c v).1) ∧ Nat.card V ≤ M := by
  have hu := root_unique t hr
  obtain ⟨conn,hi,hm⟩ := N.sound G _ hu (fun v => (c v).1) (fun v => (hc v).names)
  refine ⟨?_,hi,hm⟩
  let name v := N.name (c v).1
  let p v := (c v).2.1
  let e := view G t name p
  have ha := S.sound G _ hu (left ∘ e) (fun v => (c v).2.2.1) (fun v => (hc v).lhs)
  have hb := S.sound G _ hu (right ∘ e) (fun v => (c v).2.2.2) (fun v => (hc v).rhs)
  rw [verify G t name hi hr conn p (fun v => (hc v).tags)]
  change _ ↔ ∀ v, Verify (e v) ∧ S.total (c v).2.2.1 = S.total (c v).2.2.2 + 1
  have : Nonempty V := ⟨hr.exists.choose⟩
  simp only [ha,hb,comp_apply,forall_and,forall_const]
  rfl

end Proof

def cert : PanelCert M b where
  alphabet := alphabet N S b
  finite := inferInstance
  card := card N S
  name x := N.name x.1
  test e := Fill N S e ∧ Accept N S e
  valid := by
    intro V _ G t hm h
    let := Fintype.ofFinite V
    obtain ⟨c,hc,u⟩ := fill_unique N S G t (h.each 0) hm h.preconn
    have k := (fill_sound N S G t (h.each 0) c hc).1.mp h
    exact ⟨c, fun v => ⟨hc v,k v⟩, fun q hq => u q (fun v => (hq v).1)⟩
  sound := by
    intro V _ G t hr c hc
    let := Fintype.ofFinite V
    obtain ⟨h,k⟩ := fill_sound N S G t hr c (fun v => (hc v).1)
    exact ⟨h.mpr (fun v => (hc v).2), k⟩
  rooted := by
    intro V _ G t c hc v
    have := N.rooted G (root ∘ t) (fun w => (c w).1) (fun w => (hc w).1.names) v
    simpa [root] using this

end PanelChecker

theorem HasPanelCert.assemblyStep [HasNames] : HasPanelCert :=
  ⟨fun M _ _ => ⟨PanelChecker.cert (HasNames.names M).some (HasNames.sums M 5).some⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
section

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable {s : Scale}

/-- The soup satisfies the simulation budgets. -/
structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
        ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))) c)

theorem box_injective : Function.Injective S.box :=
  fun _ _ h => patch_injective _ (congrArg Prod.snd h)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
        ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))⟩)

theorem notes_box (a : σ) (c : A.Coord) :
    notesAmt (S.notes r a) (S.box c) = q a c := by
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    S.box_injective.eq_iff rfl rfl

theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) :
    notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hb ⟨_, h.symm⟩)

theorem easy_notes :
    (notesCodec s).Easy (arityGate s) D (s.B (((10^200)^3*10^10))) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · exact (S.data.threshold_easy.comp (r.dst_easy j)).mono (by
        exact (Nat.le_trans (BoundCore.R_add s true (S.data.coord.len * arity s) (arity s) ⟨0,(2*((10^200)^3)),0,1⟩
            1 1 (by
              exact BoundCore.R_mul s true S.data.coord.len (arity s) ⟨0,(((10^200)^3)),0,1⟩ ⟨0,(((10^200)^3)),0,1⟩
                (BoundCore.R_trans true S.data.coord.len (arity s) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
                S.data.coord_fast.len_le (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
                (BoundCore.v_B s (((10^200)^3))))) (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v
                s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3))))) (BoundCore.R_trans true (arity
            s) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v s ⟨0,(2*((10^200)^3)),0,1⟩) (BoundCore.R_of_eq
            true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3))))
            (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩ ⟨0,(2*((10^200)^3)),0,1⟩ (by decide +kernel)))))
            (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(2*((10^200)^3)),0,2⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩
            (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10))) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩)
            (BoundCore.v_B s (((10^200)^3*10^10)))))))
    · exact ((r.dst_easy j).patch _).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
        ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10)))))))
  · exact (r.amount_easy j).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
      ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
      (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10)))))))

end

def rowEm := Classical.choice S.data.charge_emits.pad
def extEm := Classical.choice S.data.ext_emits.pad

/-! ## Legal payloads -/

def unit : Weight := ⟨1, le_rfl⟩

def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)

theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt]

def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩

def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v

def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
      ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
      (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))⟩

def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
        ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e

theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)

def base (s : Scale) : s.pid := fun _ => false

def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by exact (Nat.le_trans (by
        exact BoundCore.L_mul s true s.N (s.B (peak - gap / 10)) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq
          true s.N (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_trans true
          (s.B (peak - gap / 10)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩))
          (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.R_of_eq true (s.B (peak - gap / 10))
          (Nat.pow 2 (BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩)) (BoundCore.L_B s ((10^101
          - 1)*((10^200)^4*10^99)))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,((10^101
          - 1)*((10^200)^4*10^99))⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt
      (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))
      (by
        exact BoundCore.L_pow s false 2 (span s) ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (BoundCore.L_lit_lo
          s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10))) (BoundCore.v
          s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))⟩

def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by exact (Nat.le_trans (BoundCore.R_trans true (s.D + 1) (Nat.pow 2 ((BoundCore.v s ⟨0,1000000,0,2⟩).add
      1)) (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,3⟩)) (BoundCore.L_add s.D 1 (BoundCore.v s ⟨0,1000000,0,2⟩)
      (by
        exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
          2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
          s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s ⟨0,0,0,0⟩))
      (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,2⟩)) (BoundCore.L_lit_hi s 1 0 (by decide +kernel)) (Nat.le_of_lt
      (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,0,0⟩ ⟨0,1000000,0,2⟩ (by decide +kernel)))))) (BoundCore.R_two
      true ((BoundCore.v s ⟨0,1000000,0,2⟩).add 1) (BoundCore.v s ⟨0,1000000,0,3⟩) (BoundCore.R_add s
      true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (BoundCore.v s ⟨0,1000000,0,2⟩))
      (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,1000000,0,1⟩ (by decide +kernel))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
      s ⟨0,1000000,0,3⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 (span s) ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (BoundCore.L_lit_lo
          s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10))) (BoundCore.v
          s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))))))⟩

def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/-! ## Complexity -/

private theorem easy_three {σ : Type} {D : Signals σ} (u : Amt s) {v : σ → Amt s}
    (hv : Digits (arityGate s) D (arity s) (fun a => (v a).val)) (j) :
    (amtCodec s).Easy (arityGate s) D (s.B (((10^200)^3*10^20))) (fun a => three u (v a) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact easy_signed_iff.mpr (hv.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
      ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^20)))
      (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20))))))))
  · exact easy_signed_iff.mpr ((hv.neg (span s) (fun a => (v a).property)).mono (by exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (span s + 2) (arity s + 3) ⟨0,(((10^200)^3*10^10)),0,2⟩ ⟨0,(((10^200)^3)),0,2⟩
          (BoundCore.R_add s true (span s) 2 ⟨0,(((10^200)^3*10^10)),0,1⟩ 1 1 (BoundCore.R_of_eq true
          (s.B (((10^200)^3*10^10))) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))
          (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩)
          (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (arity
          s) 3 ⟨0,(((10^200)^3)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s
          ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3)))) (BoundCore.R_trans true 3 (BoundCore.v
          s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.R_of_eq true 3 (BoundCore.v s
          ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,(((10^200)^3)),0,1⟩
          (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^10)
      + ((10^200)^3)),0,4⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false
      (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20))))))))

theorem easy_row : (payloadCodec s).Easy (arityGate s) S.data.row.src (s.B (((10^200)^3*10^20))) S.row :=
  easy_payload_iff.mpr ⟨(Easy.id S.data.row).patch _,
    easy_signed_iff.mpr (S.data.weight_easy.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩
        ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^20)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20)))))))),
    easy_three oneAmt (v := S.exponent) S.data.exp_easy,
    (S.easy_notes S.rowEm).mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10))) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3*10^10)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^10)),0,1⟩
        ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^20)))
        (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20)))))))⟩

theorem easy_exterior :
    (payloadCodec s).Easy (arityGate s) s.headerCodec.src (s.B (((10^200)^3*10^30))) S.exterior := by
  have hh := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  refine easy_payload_iff.mpr ⟨.const _, .const _, fun j => ?_, ?_⟩
  · have hv := easy_three S.cap (v := fun h : s.Header => pin h.2.2)
      (hh.snd.snd.fin_val.cast.mono (Nat.zero_le _)) j
    exact (Easy.ite (hh.fst.eq_const (base s)) hv (.const (k := 0) zeroAmt)).mono (by
      exact (Nat.le_trans (BoundCore.R_add s true (s.pidCodec.len * (0 + 2) + s.B (((10^200)^3*10^20)) + 0)
          1 ⟨0,(((10^200)^3*10^20)),0,2⟩ 2 1 (BoundCore.R_add s true (s.pidCodec.len * (0 + 2) + s.B (((10^200)^3*10^20)))
          0 ⟨0,(((10^200)^3*10^20)),0,2⟩ 2 0 (BoundCore.R_add s true (s.pidCodec.len * (0 + 2)) (s.B (((10^200)^3*10^20)))
          ⟨0,(((10^200)^3*10^20)),0,1⟩ 1 1 (BoundCore.R_trans true (s.pidCodec.len * (0 + 2)) (BoundCore.v
          s ⟨0,1000000,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (by
            exact BoundCore.R_mul s true s.pidCodec.len (0 + 2) ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_trans
              true s.pidCodec.len s.L (BoundCore.v s ⟨0,1000000,0,1⟩) (Eq.le (Scale.pid_len s)) (BoundCore.R_of_eq
              true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))) (BoundCore.R_add
              s true 0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
              s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq
          true (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B
          s (((10^200)^3*10^20))))) (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s
          ⟨0,(((10^200)^3*10^20)),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
          s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(((10^200)^3*10^20)),0,0⟩))) (BoundCore.R_trans
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,(((10^200)^3*10^20)),0,3⟩ ⟨0,(((10^200)^3*10^30)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
          false (s.B (((10^200)^3*10^30))) (BoundCore.v s ⟨0,(((10^200)^3*10^30)),0,1⟩) (BoundCore.v_B
          s (((10^200)^3*10^30)))))))
  · exact ((S.easy_notes S.extEm).comp (c := Soup.inputCodec s)
      (hh.fst.prod hh.snd.fst)).mono (by rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add s true 0 (s.B (((10^200)^3*10^10))) ⟨0,(((10^200)^3*10^10)),0,0⟩
          0 1 (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,0⟩)
          (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros
          s ⟨0,0,0,0⟩ ⟨0,(((10^200)^3*10^10)),0,0⟩)) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10)))
          (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10))))) (Nat.le_trans
          (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^10)),0,1⟩ ⟨0,(((10^200)^3*10^30)),0,1⟩
          (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^30))) (BoundCore.v s ⟨0,(((10^200)^3*10^30)),0,1⟩)
          (BoundCore.v_B s (((10^200)^3*10^30)))))))

theorem test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  let f (r : A.Row) : Data s := (none, S.row r)
  let g (h : s.Header) : Data s := (some h, S.exterior h)
  have he (a : Data s) :
      (a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g) ↔ S.Legal a := by
    constructor
    · rintro (rfl|⟨r, rfl⟩|⟨h, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some r, rfl⟩
      · rfl
    · rcases a with ⟨_|h, b⟩
      · rintro ⟨_|r, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · intro e
        exact Or.inr (Or.inr ⟨h, Prod.ext rfl e⟩)
  have hb := (Easy.id (dataCodec s) (w := arityGate s) (k := 0)).eq_const (none, blank s)
  have hf : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn f) 0 id :=
    Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) f).snd).1
  have hg : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn g) 0 id :=
    Easy.of_some (Easy.from_input (dataCodec s) g).fst
  have hu := S.data.row_fast.test_image (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨.const _, S.easy_row⟩) hf
  have hv := s.fast_headerCodec.test_image (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨(Easy.id _).some, S.easy_exterior⟩) hg
  exact ((hb.or (hu.or hv)).congr he).mono (by
    simp only [Nat.mul_zero]
    exact (Nat.le_trans (BoundCore.R_add s true ((dataCodec s).len * (0 + 2) + (0 + (arity s + (dataCodec
        s).len * (s.B (((10^200)^3*10^20)) + 2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (((10^200)^3*10^30))
        + 2) + 2)) + 1)) 1 ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,7⟩ 7 1 (BoundCore.R_add s true
        ((dataCodec s).len * (0 + 2)) (0 + (arity s + (dataCodec s).len * (s.B (((10^200)^3*10^20)) +
        2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (((10^200)^3*10^30)) + 2) + 2)) + 1) ⟨0,(((10^200)^3*10^30)
        + ((10^200)^3*10^20)),0,1⟩ 1 6 (BoundCore.R_trans true ((dataCodec s).len * (0 + 2)) (BoundCore.v
        s ⟨0,(((10^200)^3*10^20)),0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩)
        (by
          exact BoundCore.R_mul s true (dataCodec s).len (0 + 2) ⟨0,(((10^200)^3*10^20)),0,1⟩ ⟨0,0,0,2⟩
            (BoundCore.R_trans true (dataCodec s).len (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩)
            (fast_data s 0).len_le (BoundCore.R_of_eq true (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩)
            (BoundCore.v_B s (((10^200)^3*10^20))))) (BoundCore.R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq
            true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^20)),0,2⟩
        ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true
        (0 + (arity s + (dataCodec s).len * (s.B (((10^200)^3*10^20)) + 2) + 2) + (0 + (s.B (10 ^ 9) +
        (dataCodec s).len * (s.B (((10^200)^3*10^30)) + 2) + 2))) 1 ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,5⟩
        5 1 (BoundCore.R_add s true (0 + (arity s + (dataCodec s).len * (s.B (((10^200)^3*10^20)) + 2)
        + 2)) (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (((10^200)^3*10^30)) + 2) + 2)) ⟨0,(((10^200)^3*10^30)
        + ((10^200)^3*10^20)),0,1⟩ 1 4 (BoundCore.R_trans true (0 + (arity s + (dataCodec s).len * (s.B
        (((10^200)^3*10^20)) + 2) + 2)) (BoundCore.v s ⟨0,(2*((10^200)^3*10^20)),0,4⟩) (BoundCore.v s
        ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩) (BoundCore.R_add s true 0 (arity s + (dataCodec
        s).len * (s.B (((10^200)^3*10^20)) + 2) + 2) ⟨0,(2*((10^200)^3*10^20)),0,0⟩ 0 4 (BoundCore.R_trans
        true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(2*((10^200)^3*10^20)),0,0⟩) (BoundCore.R_of_eq
        true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(2*((10^200)^3*10^20)),0,0⟩))
        (BoundCore.R_add s true (arity s + (dataCodec s).len * (s.B (((10^200)^3*10^20)) + 2)) 2 ⟨0,(2*((10^200)^3*10^20)),0,3⟩
        3 1 (BoundCore.R_add s true (arity s) ((dataCodec s).len * (s.B (((10^200)^3*10^20)) + 2)) ⟨0,(2*((10^200)^3*10^20)),0,1⟩
        1 2 (BoundCore.R_trans true (arity s) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v s ⟨0,(2*((10^200)^3*10^20)),0,1⟩)
        (BoundCore.R_of_eq true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B
        s (((10^200)^3)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩ ⟨0,(2*((10^200)^3*10^20)),0,1⟩
        (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (dataCodec s).len (s.B (((10^200)^3*10^20)) + 2) ⟨0,(((10^200)^3*10^20)),0,1⟩
            ⟨0,(((10^200)^3*10^20)),0,2⟩ (BoundCore.R_trans true (dataCodec s).len (s.B (((10^200)^3*10^20)))
            (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (fast_data s 0).len_le (BoundCore.R_of_eq true
            (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20)))))
            (BoundCore.R_add s true (s.B (((10^200)^3*10^20))) 2 ⟨0,(((10^200)^3*10^20)),0,1⟩ 1 1 (BoundCore.R_of_eq
            true (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B
            s (((10^200)^3*10^20)))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
            s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
            s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))))))
        (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(2*((10^200)^3*10^20)),0,1⟩)
        (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,2⟩ ⟨0,(2*((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(2*((10^200)^3*10^20)),0,4⟩ ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel))))
        (BoundCore.R_add s true 0 (s.B (10 ^ 9) + (dataCodec s).len * (s.B (((10^200)^3*10^30)) + 2) +
        2) ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,0⟩ 0 4 (BoundCore.R_trans true 0 (BoundCore.v
        s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,0⟩) (BoundCore.R_of_eq
        true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(((10^200)^3*10^30)
        + ((10^200)^3*10^20)),0,0⟩)) (BoundCore.R_add s true (s.B (10 ^ 9) + (dataCodec s).len * (s.B
        (((10^200)^3*10^30)) + 2)) 2 ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,3⟩ 3 1 (BoundCore.R_add
        s true (s.B (10 ^ 9)) ((dataCodec s).len * (s.B (((10^200)^3*10^30)) + 2)) ⟨0,(((10^200)^3*10^30)
        + ((10^200)^3*10^20)),0,1⟩ 1 2 (BoundCore.R_trans true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
        (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩) (BoundCore.R_of_eq true (s.B
        (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s (10^9))) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(10^9),0,1⟩ ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (dataCodec s).len (s.B (((10^200)^3*10^30)) + 2) ⟨0,(((10^200)^3*10^20)),0,1⟩
            ⟨0,(((10^200)^3*10^30)),0,2⟩ (BoundCore.R_trans true (dataCodec s).len (s.B (((10^200)^3*10^20)))
            (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (fast_data s 0).len_le (BoundCore.R_of_eq true
            (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20)))))
            (BoundCore.R_add s true (s.B (((10^200)^3*10^30))) 2 ⟨0,(((10^200)^3*10^30)),0,1⟩ 1 1 (BoundCore.R_of_eq
            true (s.B (((10^200)^3*10^30))) (BoundCore.v s ⟨0,(((10^200)^3*10^30)),0,1⟩) (BoundCore.v_B
            s (((10^200)^3*10^30)))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
            s ⟨0,(((10^200)^3*10^30)),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
            s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^30)),0,1⟩ (by decide +kernel)))))))
        (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩)
        (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩)
        (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩)
        (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,1⟩ (by decide +kernel))))) (Nat.le_trans
        (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^30) + ((10^200)^3*10^20)),0,8⟩ ⟨0,(((10^200)^3*10^100)),0,1⟩
        (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^100))) (BoundCore.v s ⟨0,(((10^200)^3*10^100)),0,1⟩)
        (BoundCore.v_B s (((10^200)^3*10^100)))))))

/-! ## Input and packet correspondence -/

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

theorem exists_session : Nonempty S.Session := by
  have h : 4 ≤ arityGate s := by exact (Nat.le_trans (BoundCore.R_of_eq true 4 (BoundCore.v s ⟨0,0,0,4⟩) (BoundCore.v_lit s 4)) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,4⟩ ⟨0,30000,0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B 30000) (BoundCore.v s ⟨0,30000,0,1⟩) (BoundCore.v_B s 30000))))
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le h le_rfl)
    (s.B_pos _) S.test_legal
  exact ⟨⟨x, y, fun t u => hy (t, u.body) u.script⟩⟩

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

theorem allowed_none (u) :
    Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only
    rintro ⟨⟨a, e⟩, rfl⟩
    change S.padded a = b at e
    subst b
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, rfl⟩

theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩

theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j

open Recut

theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl

theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)

/-! ## Checking the count -/

variable (a : Tape A)

theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents, ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl

set_option maxRecDepth 5000 in
theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) :=
  J.prod_plans (M := Multiplicative ℤ) i a f h

theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he

set_option maxRecDepth 5000 in
theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  congr 1
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c

theorem box_outside {b} (hb : b ∉ Set.range S.box) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes b) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => exact S.notes_outside S.extEm _ hb
  | some j =>
    change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
    cases a _
    · exact blank_notes b
    · exact S.notes_outside S.rowEm _ hb

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]

set_option maxRecDepth 5000 in
theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    simp
  have h1 : J.tally i a 1 = A.exponent (contents a) + i.val := J.tally_eq i a 1
  have h2 : J.tally i a 2 = -A.exponent (contents a) + -(i.val : ℤ) :=
    (J.tally_eq i a 2).trans (congrArg₂ (· + ·) (Multiset.sum_map_neg (f := A.exp)) rfl)
  constructor
  · intro h
    have := h 0
    have := h 1
    have := h 2
    omega
  · intro h j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  constructor
  · intro h
    obtain ⟨hc, he⟩ := (J.tally_spec i a).mp h.special
    refine ⟨h.sorted, ⟨hc, by omega, by omega, fun c => ?_⟩, he⟩
    rw [← J.box_plans i]
    exact h.box _
  · rintro ⟨hs, h, he⟩
    refine ⟨J.permitted_plans i a, hs, fun b => ?_, (J.tally_spec i a).mpr ⟨h.size, he⟩⟩
    by_cases hb : b ∈ Set.range S.box
    · obtain ⟨c, rfl⟩ := hb
      rw [box_plans]
      exact h.charges _
    · rw [box_outside _ _ _ hb]
      exact Int.natCast_nonneg _

/-! ## Matching counts -/

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩

set_option maxRecDepth 5000 in
theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (congrArg Subtype.val e)
  · intro a
    exact ite_eq_left a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (ite_eq_right h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩

theorem diagonal :
    (verifier s).val J.input = 1 + A.val J.input := by
  apply val_eq_one_add
  intro j
  rw [verifier_count, J.score_pinCounts]

end Session
end Sim

set_option maxRecDepth 5000 in
theorem assemblyStep : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, ?_⟩
  rintro A h ⟨d⟩
  obtain ⟨J⟩ := Sim.exists_session (A := A) ⟨h, d⟩
  exact ⟨J.input, J.diagonal⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

end
end
end
