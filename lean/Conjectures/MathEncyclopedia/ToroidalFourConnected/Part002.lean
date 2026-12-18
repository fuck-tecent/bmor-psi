import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part000
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Chain
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Real

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusInterval
namespace GNW.TorusInterval

 
def InMod (N a b x y : ℤ) : Prop := ∃ j : ℤ, x ≤ a + j * N ∧ b + j * N ≤ y

 
theorem shift_mul (N : ℤ) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N)) (j : ℤ) :
    ∀ u v, P u v → P (u + j * N) (v + j * N) := by
  refine Int.induction_on j ?_ ?_ ?_
  · intro u v h
    simpa using h
  · intro k ih u v h
    have h' := hadd _ _ (ih u v h)
    have e1 : u + ((k : ℤ) + 1) * N = u + (k : ℤ) * N + N := by ring
    have e2 : v + ((k : ℤ) + 1) * N = v + (k : ℤ) * N + N := by ring
    rw [e1, e2]
    exact h'
  · intro k ih u v h
    have h' := hsub _ _ (ih u v h)
    have e1 : u + (-(k : ℤ) - 1) * N = u + -(k : ℤ) * N - N := by ring
    have e2 : v + (-(k : ℤ) - 1) * N = v + -(k : ℤ) * N - N := by ring
    rw [e1, e2]
    exact h'

 
theorem explicit_of_inMod (N x y : ℤ) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N))
    (h : ∃ u v, P u v ∧ InMod N u v x y) :
    ∃ u v, P u v ∧ x ≤ u ∧ v ≤ y := by
  obtain ⟨u, v, hp, j, h1, h2⟩ := h
  exact ⟨u + j * N, v + j * N, shift_mul N P hadd hsub j u v hp, h1, h2⟩

 
theorem normalize (N x : ℤ) (hN : 0 < N) (P : ℤ → ℤ → Prop)
    (hadd : ∀ u v, P u v → P (u + N) (v + N))
    (hsub : ∀ u v, P u v → P (u - N) (v - N)) (r s : ℤ) (h : P r s) :
    ∃ r' s', P r' s' ∧ s' - r' = s - r ∧ x ≤ r' ∧ r' < x + N := by
  have h1 := Int.mul_ediv_add_emod (r - x) N
  have h2 := Int.emod_nonneg (r - x) (ne_of_gt hN)
  have h3 := Int.emod_lt_of_pos (r - x) hN
  have hs := shift_mul N P hadd hsub (-((r - x) / N)) r s h
  have e1 : r + -((r - x) / N) * N = r - N * ((r - x) / N) := by ring
  have e2 : s + -((r - x) / N) * N = s - N * ((r - x) / N) := by ring
  rw [e1, e2] at hs
  generalize N * ((r - x) / N) = Q at h1 hs
  generalize (r - x) % N = t at h1 h2 h3
  exact ⟨_, _, hs, by omega, by omega, by omega⟩

theorem red_blue_everywhere (N m n : ℤ) (Red Blue : ℤ → ℤ → Prop)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hN : 2 * (m + n) ≤ N)
    (hRed_le : ∀ u v, Red u v → u ≤ v)
    (hRed_add : ∀ u v, Red u v → Red (u + N) (v + N))
    (hRed_sub : ∀ u v, Red u v → Red (u - N) (v - N))
    (hBlue_add : ∀ a b, Blue a b → Blue (a + N) (b + N))
    (hBlue_sub : ∀ a b, Blue a b → Blue (a - N) (b - N))
    
    (fact1 : ∀ x a b, Blue a b → x + m < a → b < x + N →
        ∃ u v, Red u v ∧ InMod N u v x (x + m - 1))
    
    (fact2 : ∀ y u v, Red u v → y + n - 1 < u → v < y - 1 + N →
        ∃ a b, Blue a b ∧ InMod N a b y (y + n - 1))
    (R₀ : ∃ u v, Red u v ∧ v - u + 1 ≤ m) :
    (∀ x, ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1) ∧
    (∀ y, ∃ a b, Blue a b ∧ y ≤ a ∧ b ≤ y + n - 1) := by
  have hN0 : 0 < N := by omega
  have redIn : ∀ x, (∃ u v, Red u v ∧ InMod N u v x (x + m - 1)) →
      ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 :=
    fun x h => explicit_of_inMod N x (x + m - 1) Red hRed_add hRed_sub h
  have blueIn : ∀ y, (∃ a b, Blue a b ∧ InMod N a b y (y + n - 1)) →
      ∃ a b, Blue a b ∧ y ≤ a ∧ b ≤ y + n - 1 :=
    fun y h => explicit_of_inMod N y (y + n - 1) Blue hBlue_add hBlue_sub h
  
  have fromY : ∀ x y u v, x + m + 1 ≤ y → y + n ≤ x + N → Red u v →
      y + n - 1 < u → v < y - 1 + N →
      ∃ u' v', Red u' v' ∧ x ≤ u' ∧ v' ≤ x + m - 1 := by
    intro x y u v hy1 hy2 hr hu hv
    obtain ⟨a, b, hb, ha1, hb1⟩ := blueIn y (fact2 y u v hr hu hv)
    exact redIn x (fact1 x a b hb (by omega) (by omega))
  
  have step : ∀ x r s, Red r s → s - r + 1 ≤ m → x ≤ r → r < x + N →
      (r - x ≤ N - n - (s - r + 1) - 1 ∨ m + n + 1 ≤ r - x) →
      ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 := by
    intro x r s hr hc hx1 hx2 hcase
    rcases hcase with h | h
    · by_cases hmt : s - x ≤ m - 1
      · exact fromY x (x + m + 1) (r + N) (s + N) le_rfl (by omega) (hRed_add r s hr)
          (by omega) (by omega)
      · exact fromY x (s + 2) (r + N) (s + N) (by omega) (by omega) (hRed_add r s hr)
          (by omega) (by omega)
    · exact fromY x (x + m + 1) r s le_rfl (by omega) hr (by omega) (by omega)
  have redAll : ∀ x, ∃ u v, Red u v ∧ x ≤ u ∧ v ≤ x + m - 1 := by
    intro x
    obtain ⟨r0, s0, hr0, hc0⟩ := R₀
    obtain ⟨r, s, hr, hrs, hx1, hx2⟩ := normalize N x hN0 Red hRed_add hRed_sub r0 s0 hr0
    by_cases hcase : r - x ≤ N - n - (s - r + 1) - 1 ∨ m + n + 1 ≤ r - x
    · exact step x r s hr (by omega) hx1 hx2 hcase
    · 
      obtain ⟨u1, v1, hr1, hu1, hv1⟩ :=
        step (x + 1) r s hr (by omega) (by omega) (by omega) (Or.inl (by omega))
      have hle := hRed_le u1 v1 hr1
      exact step x u1 v1 hr1 (by omega) (by omega) (by omega) (Or.inl (by omega))
  refine ⟨redAll, fun y => ?_⟩
  obtain ⟨u, v, hr, hu, hv⟩ := redAll (y + n)
  exact blueIn y (fact2 y u v hr (by omega) (by omega))

end GNW.TorusInterval
end Source_TorusInterval

section Source_TorusHamilton
namespace GNW

open SimpleGraph

theorem isHamiltonian_of_twoRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) (hHG : H ≤ G) (h2 : ∀ v, (H.neighborSet v).ncard = 2)
    (hconn : H.Connected) : G.IsHamiltonian := by
  intro _
  obtain ⟨v⟩ := hconn.nonempty
  have hcyc : H.IsCycles := fun w _ => h2 w
  have hn : (H.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [h2 v]; norm_num
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v) rfl hn
  refine ⟨v, p.mapLe hHG, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
  refine ⟨hp.mapLe hHG, fun w => ?_⟩
  have hw : w ∈ (H.connectedComponentMk v).supp := by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hconn.preconnected w v
  rw [← hverts, Walk.mem_verts_toSubgraph] at hw
  simpa [Walk.mapLe, Walk.support_map] using hw

end GNW
end Source_TorusHamilton

section Source_DiscJordan
open Equiv Function Module

namespace GNW

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

lemma zmod2_add_eq_one_iff (a b : ZMod 2) : a + b = 1 ↔ (a = 1 ↔ ¬ b = 1) := by
  revert a b; decide

namespace CMap

variable {D : Type*} [Fintype D] [DecidableEq D] (M : CMap D)

omit [Fintype D] [DecidableEq D] in
lemma α_pow_apply (n : ℕ) (d : D) : (M.α ^ n) d = d ∨ (M.α ^ n) d = M.α d := by
  induction n with
  | zero => left; simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih with h | h
    · right; rw [h]
    · left; rw [h, M.α_α]

omit [DecidableEq D] in
 
lemma edge_eq_edge_iff (d d' : D) : M.edge d' = M.edge d ↔ d' = d ∨ d' = M.α d := by
  rw [edge_eq_iff]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rcases M.α_pow_apply n d' with h1 | h1
    · left; rw [← hn, h1]
    · right; rw [← hn, h1, M.α_α]
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩

omit [Fintype D] [DecidableEq D] in
lemma face_σ_eq_face_α (d : D) : M.face (M.σ d) = M.face (M.α d) :=
  (M.face_α_eq_face_σ d).symm

 
def bd : (M.Edge → ZMod 2) →ₗ[ZMod 2] (M.Vertex → ZMod 2) where
  toFun g v := ∑ d, if M.vert d = v then g (M.edge d) else 0
  map_add' := by
    intro g h; funext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  map_smul' := by
    intro c g; funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp

lemma bd_apply (g : M.Edge → ZMod 2) (v : M.Vertex) :
    M.bd g v = ∑ d, if M.vert d = v then g (M.edge d) else 0 := rfl

 
def fbd : (M.Face → ZMod 2) →ₗ[ZMod 2] (M.Edge → ZMod 2) where
  toFun g e := ∑ d, if M.edge d = e then g (M.face d) else 0
  map_add' := by
    intro g h; funext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  map_smul' := by
    intro c g; funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp

 
lemma sum_edge_eq (d : D) (f : D → ZMod 2) :
    (∑ d', if M.edge d' = M.edge d then f d' else 0) = f d + f (M.α d) := by
  have hne : d ≠ M.α d := fun h => M.α_ne d h.symm
  rw [← Finset.sum_filter]
  have : Finset.univ.filter (fun d' => M.edge d' = M.edge d) = {d, M.α d} := by
    ext d'; simp [M.edge_eq_edge_iff]
  rw [this, Finset.sum_pair hne]

lemma fbd_edge (g : M.Face → ZMod 2) (d : D) :
    M.fbd g (M.edge d) = g (M.face d) + g (M.face (M.α d)) :=
  M.sum_edge_eq d (fun d' => g (M.face d'))

 
lemma bd_fbd (g : M.Face → ZMod 2) : M.bd (M.fbd g) = 0 := by
  funext v
  rw [bd_apply]
  simp only [fbd_edge]
  have h1 : (∑ d, if M.vert d = v then g (M.face d) + g (M.face (M.α d)) else 0) =
      (∑ d, if M.vert d = v then g (M.face d) else 0) +
      (∑ d, if M.vert d = v then g (M.face (M.α d)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have h2 : (∑ d, if M.vert d = v then g (M.face (M.α d)) else 0) =
      (∑ d, if M.vert d = v then g (M.face d) else 0) := by
    rw [← Equiv.sum_comp M.σ (fun d => if M.vert d = v then g (M.face d) else 0)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [M.face_σ_eq_face_α]
  rw [h1, h2, zmod2_add_self]
  rfl

lemma range_fbd_le : LinearMap.range M.fbd ≤ LinearMap.ker M.bd := by
  rintro _ ⟨g, rfl⟩
  exact M.bd_fbd g

 
lemma ker_fbd_le (hc : M.Connected) :
    LinearMap.ker M.fbd ≤ Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)} := by
  intro g hg
  rw [LinearMap.mem_ker] at hg
  have hα : ∀ d, g (M.face (M.α d)) = g (M.face d) := by
    intro d
    have := congrFun hg (M.edge d)
    rw [fbd_edge] at this
    exact (zmod2_eq_of_add_eq_zero this).symm
  have hstep : ∀ d e, Relation.ReflTransGen (fun x y => y = M.σ x ∨ y = M.α x) d e →
      g (M.face e) = g (M.face d) := by
    intro d e h
    induction h with
    | refl => rfl
    | tail _ hxy ih =>
      rcases hxy with rfl | rfl
      · rw [M.face_σ_eq_face_α, hα, ih]
      · rw [hα, ih]
  by_cases hD : Nonempty D
  · obtain ⟨d0⟩ := hD
    rw [Submodule.mem_span_singleton]
    refine ⟨g (M.face d0), ?_⟩
    funext f
    obtain ⟨d, rfl⟩ := M.face_surjective f
    simp [hstep d0 d (hc d0 d)]
  · have : IsEmpty M.Face := by
      constructor; intro f
      obtain ⟨d, -⟩ := M.face_surjective f
      exact hD ⟨d⟩
    have : g = 0 := funext fun f => isEmptyElim f
    rw [this]; exact Submodule.zero_mem _

 
def vsum : (M.Vertex → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun h := ∑ v, h v
  map_add' := by intro g h; simp [Finset.sum_add_distrib]
  map_smul' := by intro c g; simp [Finset.mul_sum]

lemma bd_single_edge (d : D) :
    M.bd (Pi.single (M.edge d) 1) = Pi.single (M.vert d) 1 + Pi.single (M.head d) 1 := by
  funext v
  rw [bd_apply]
  have : ∀ d', (if M.vert d' = v then (Pi.single (M.edge d) (1 : ZMod 2) : M.Edge → ZMod 2) (M.edge d')
      else 0) = if M.edge d' = M.edge d then (if M.vert d' = v then 1 else 0) else 0 := by
    intro d'
    by_cases h1 : M.edge d' = M.edge d <;> by_cases h2 : M.vert d' = v <;>
      simp [h1, h2]
  simp only [this]
  rw [M.sum_edge_eq d (fun d' => if M.vert d' = v then (1 : ZMod 2) else 0)]
  simp only [Pi.add_apply, Pi.single_apply, head]
  by_cases h1 : v = M.vert d <;> by_cases h2 : v = M.vert (M.α d) <;> simp [h1, h2, eq_comm]

lemma fun_add_add {ι : Type*} (a b c : ι → ZMod 2) : (a + b) + (a + c) = c + b := by
  funext i
  simp only [Pi.add_apply]
  have := zmod2_add_self (a i)
  linear_combination this

lemma single_add_mem_range (hc : M.Connected) (d0 : D) (v : M.Vertex) :
    (Pi.single v (1 : ZMod 2) + Pi.single (M.vert d0) 1 : M.Vertex → ZMod 2) ∈
      LinearMap.range M.bd := by
  obtain ⟨d, rfl⟩ := M.vert_surjective v
  induction hc d0 d with
  | refl =>
    have : (Pi.single (M.vert d0) (1 : ZMod 2) + Pi.single (M.vert d0) 1 : M.Vertex → ZMod 2) = 0 := by
      funext i; simp [zmod2_add_self]
    rw [this]; exact Submodule.zero_mem _
  | @tail x y _ hxy ih =>
    rcases hxy with rfl | rfl
    · simpa using ih
    · have hmem := Submodule.add_mem _ ih ⟨_, M.bd_single_edge x⟩
      rw [fun_add_add] at hmem
      simpa [head] using hmem

lemma ker_vsum_le (hc : M.Connected) : LinearMap.ker M.vsum ≤ LinearMap.range M.bd := by
  intro h hh
  rw [LinearMap.mem_ker] at hh
  change ∑ v, h v = 0 at hh
  by_cases hD : Nonempty D
  · obtain ⟨d0⟩ := hD
    have key : h = ∑ v, h v • (Pi.single v (1 : ZMod 2) + Pi.single (M.vert d0) 1) := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hh, zero_mul, add_zero]
      simp [Pi.single_apply]
    rw [key]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (M.single_add_mem_range hc d0 v)
  · have : IsEmpty M.Vertex := by
      constructor; intro v
      obtain ⟨d, -⟩ := M.vert_surjective v
      exact hD ⟨d⟩
    have : h = 0 := funext fun v => isEmptyElim v
    rw [this]; exact Submodule.zero_mem _

 
theorem range_fbd_eq_ker_bd (hs : M.IsSphere) :
    LinearMap.range M.fbd = LinearMap.ker M.bd := by
  obtain ⟨hc, he⟩ := hs
  apply Submodule.eq_of_le_of_finrank_le M.range_fbd_le
  have h1 := LinearMap.finrank_range_add_finrank_ker M.fbd
  have h2 := LinearMap.finrank_range_add_finrank_ker M.bd
  have h3 := LinearMap.finrank_range_add_finrank_ker M.vsum
  have h4 : finrank (ZMod 2) (LinearMap.ker M.fbd) ≤ 1 := by
    refine (Submodule.finrank_mono (M.ker_fbd_le hc)).trans ?_
    refine (finrank_span_le_card ({fun _ => (1 : ZMod 2)} : Set (M.Face → ZMod 2))).trans ?_
    simp
  have h5 : finrank (ZMod 2) (LinearMap.range M.vsum) ≤ 1 := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  have h6 : finrank (ZMod 2) (LinearMap.ker M.vsum) ≤ finrank (ZMod 2) (LinearMap.range M.bd) :=
    Submodule.finrank_mono (M.ker_vsum_le hc)
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2 h3
  have he' : (Fintype.card M.Vertex : ℤ) - Fintype.card M.Edge + Fintype.card M.Face = 2 := by
    simpa [euler, numV, numE, numF, Nat.card_eq_fintype_card] using he
  omega

 

theorem even_eq_faceBoundary (hs : M.IsSphere) (E : Finset D) (hE : ∀ d ∈ E, M.α d ∈ E)
    (hev : ∀ v, Even (E.filter fun d => M.vert d = v).card) :
    ∃ S : Set M.Face, ∀ d, d ∈ E ↔ (M.face d ∈ S ↔ M.face (M.α d) ∉ S) := by
  classical
  let z : M.Edge → ZMod 2 := fun e => if ∃ d ∈ E, M.edge d = e then 1 else 0
  have hz : ∀ d, z (M.edge d) = if d ∈ E then 1 else 0 := by
    intro d
    by_cases hd : d ∈ E
    · have : ∃ d' ∈ E, M.edge d' = M.edge d := ⟨d, hd, rfl⟩
      simp [z, hd, this]
    · have : ¬ ∃ d' ∈ E, M.edge d' = M.edge d := by
        rintro ⟨d', hd', he⟩
        rcases (M.edge_eq_edge_iff d d').1 he with rfl | rfl
        · exact hd hd'
        · exact hd (by simpa [M.α_α] using hE _ hd')
      simp [z, hd, this]
  have hbd : M.bd z = 0 := by
    funext v
    rw [bd_apply]
    simp only [hz]
    have : (∑ d, if M.vert d = v then (if d ∈ E then (1 : ZMod 2) else 0) else 0) =
        ((E.filter fun d => M.vert d = v).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      rw [← Finset.sum_subset (Finset.subset_univ E)]
      · refine Finset.sum_congr rfl fun d hd => ?_
        by_cases h : M.vert d = v <;> simp [h, hd]
      · intro d _ hd
        by_cases h : M.vert d = v <;> simp [h, hd]
    rw [this]
    obtain ⟨k, hk⟩ := hev v
    rw [hk]; push_cast; exact zmod2_add_self _
  have hmem : z ∈ LinearMap.range M.fbd := by
    rw [M.range_fbd_eq_ker_bd hs]; exact hbd
  obtain ⟨g, hg⟩ := hmem
  refine ⟨{f | g f = 1}, fun d => ?_⟩
  have := congrFun hg (M.edge d)
  rw [fbd_edge, hz] at this
  simp only [Set.mem_ofPred_eq]
  rw [← zmod2_add_eq_one_iff, this]
  by_cases hd : d ∈ E <;> simp [hd]

 
theorem even_side (hs : M.IsSphere) (E : Finset D) (hE : ∀ d ∈ E, M.α d ∈ E)
    (hev : ∀ v, Even (E.filter fun d => M.vert d = v).card) :
    ∃ s : D → Prop, (∀ d, s (M.φ d) ↔ s d) ∧ ∀ d, d ∈ E ↔ (s d ↔ ¬ s (M.α d)) := by
  obtain ⟨S, hS⟩ := M.even_eq_faceBoundary hs E hE hev
  exact ⟨fun d => M.face d ∈ S, fun d => by simp only [M.face_φ], hS⟩

end CMap

end GNW
end Source_DiscJordan
