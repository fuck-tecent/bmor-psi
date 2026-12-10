import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCUnlinked

namespace GoldbachAppendixC
open Finset ChowlaRMC ChowlaRUON Classical KcThm26.CM
noncomputable section
local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1400000 in
def sharpVertex (P : KcThm26.CM.MomentParams) (u : Vertex) : Prop :=
  ∀ b ∈ P.divisors u.2, ∀ l ∈ Icc 1 ⌊(P.Y:ℝ)^(49/100:ℝ)⌋₊,
    (P.Y:ℝ)^(-(51/100):ℝ) < distInt ((l:ℝ)*((u.2/b:ℕ):ℝ)*rrel P.r u.1)

set_option maxHeartbeats 1400000 in
def sharpStates (P : KcThm26.CM.MomentParams) := P.states.filter (sharpVertex P)

set_option maxHeartbeats 1400000 in
def sharpMoment (P : KcThm26.CM.MomentParams) (n : ℕ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset fun _ : Fin (n+1) => sharpStates P).filter (fun γ =>
    (γ 0).1=(1,0) ∧ (γ (Fin.last n)).1=(1,0) ∧
    (∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ),
    (P.κ:ℂ)*(∏ p∈pathPrimes γ, (((1:ℝ)/((p:ℝ)+1)):ℂ))*∏ j : Fin n,P.edge (γ j.castSucc) (γ j.succ)

set_option maxHeartbeats 1400000 in
private def gate (P : KcThm26.CM.MomentParams) (u v : Vertex) : ℂ :=
  if sharpVertex P u ∧ sharpVertex P v then 1 else 0

set_option maxHeartbeats 1400000 in
private def cutTransfer (P : KcThm26.CM.MomentParams) (u : Vertex) (z : P.Memory) (v : Vertex) (t : P.Memory) :=
  gate P u v * P.transfer u z v t

set_option maxHeartbeats 1400000 in
private theorem gate_path (P : KcThm26.CM.MomentParams) {n : ℕ} (hn : 0<n) (γ : Fin (n+1) → Vertex) :
    (∏ j : Fin n,gate P (γ j.castSucc) (γ j.succ)) = if ∀ i,sharpVertex P (γ i) then 1 else 0 := by
  have hiff : (∀ j : Fin n, sharpVertex P (γ j.castSucc) ∧ sharpVertex P (γ j.succ)) ↔ ∀ i,sharpVertex P (γ i) := by
    constructor
    · intro h
      exact Fin.cases ((h ⟨0,hn⟩).1) (fun j => (h j).2)
    · exact fun h j => ⟨h _,h _⟩
  unfold gate
  by_cases h : ∀ j : Fin n, sharpVertex P (γ j.castSucc) ∧ sharpVertex P (γ j.succ)
  · simp [h,hiff.mp h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [ite_eq_right (fun ha => h (hiff.mpr ha))]
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

set_option maxHeartbeats 1400000 in
private theorem cut_transfer_on_path (P : KcThm26.CM.MomentParams) {n : ℕ} (hn : 0<n) (γ : Fin (n+1) → Vertex) :
    P.startWeight (γ 0) * propagate (cutTransfer P) (P.finishWeight (γ (Fin.last n)))
      (List.ofFn fun j : Fin n => γ j.succ) (γ 0) P.vacuum =
      if (∀ i,sharpVertex P (γ i)) ∧ P.closedWalk γ then
        (P.κ:ℂ)*(P.density γ:ℂ)*∏ j : Fin n,P.edge (γ j.castSucc) (γ j.succ) else 0 := by
  unfold cutTransfer
  rw [propagate_scalar,edgeProduct_fin,gate_path P hn,mul_left_comm,P.transfer_on_path]
  by_cases h : ∀ i,sharpVertex P (γ i) <;> simp [h]

set_option maxHeartbeats 1400000 in
private theorem sharp_matrix_moment (P : KcThm26.CM.MomentParams) {n : ℕ} (hn : 0<n) :
    sharpMoment P n = ∑ x : P.states, P.startWeight x *
      kernelIter (fun (u : P.states) z v t => cutTransfer P u.val z v.val t)
        (fun u t => P.finishWeight u.val t) n x P.vacuum := by
  let K := fun (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) => cutTransfer P u.val z v.val t
  let b := fun (u : P.states) t => P.finishWeight u.val t
  let a := fun u : P.states => P.startWeight u.val
  have hsum : sharpMoment P n =
      ∑ γ∈Fintype.piFinset (fun _ : Fin (n+1) => P.states), P.startWeight (γ 0) *
        propagate (cutTransfer P) (P.finishWeight (γ (Fin.last n))) (List.ofFn fun j : Fin n => γ j.succ) (γ 0) P.vacuum := by
    simp_rw [cut_transfer_on_path P hn]
    unfold sharpMoment; rw [sum_filter]
    let T := Fintype.piFinset (fun _ : Fin (n+1) => sharpStates P)
    let U := Fintype.piFinset (fun _ : Fin (n+1) => P.states)
    have hTU : T⊆U := fun γ hγ => Fintype.mem_piFinset.mpr fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hγ i)).1
    trans ∑ γ∈T, if (∀ i,sharpVertex P (γ i)) ∧ P.closedWalk γ then
        (P.κ:ℂ)*(P.density γ:ℂ)*∏ j : Fin n,P.edge (γ j.castSucc) (γ j.succ) else 0
    · refine sum_congr rfl fun γ hγ => ?_
      have hv (i) := P.state_props (Fintype.mem_piFinset.mp (hTU hγ) i)
      have hcov (p : ℕ) (hp : p∈pathPrimes γ) : ∃ q : P.primes, q.val=p := by
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
        exact ⟨⟨p,mem_biUnion.mpr ⟨γ j,Fintype.mem_piFinset.mp (hTU hγ) j,hj⟩⟩,rfl⟩
      have hkeep : ∀ i,sharpVertex P (γ i) := fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hγ i)).2
      rw [KcThm26.CM.MomentParams.density,path_density_eq_frozen _ Subtype.val_injective γ (fun j => (hv j).1) (fun j => (hv j).2.1) hcov]
      by_cases hc : P.closedWalk γ
      · obtain ⟨h₀,hl,he⟩ := hc
        by_cases ha : agreeLines γ <;> simp [KcThm26.CM.MomentParams.closedWalk,hkeep,h₀,hl,he,ha,Complex.ofReal_prod]
      · have hf : ¬((γ 0).1=(1,0) ∧ (γ (Fin.last n)).1=(1,0) ∧
            (∀ j : Fin n, P.allowed (γ j.castSucc) (γ j.succ)) ∧ agreeLines γ) := fun h => hc ⟨h.1,h.2.1,h.2.2.1⟩
        simp [hf,hc]
    · apply sum_subset hTU
      intro γ hγ hnot
      have ht : ¬∀ i,sharpVertex P (γ i) := fun h => hnot (Fintype.mem_piFinset.mpr
        (fun i => mem_filter.mpr ⟨Fintype.mem_piFinset.mp hγ i,h i⟩))
      simp [ht]
  rw [hsum,sum_subtype_paths]
  convert (sum_walk_operator K a b n P.vacuum) using 1
  apply sum_congr rfl
  intro γ _
  apply congrArg (P.startWeight (γ 0).val * ·)
  have he : List.ofFn (fun j : Fin n => (γ j.succ).val) = (List.ofFn (fun j : Fin n => γ j.succ)).map Subtype.val := by rw [List.map_ofFn]; rfl
  rw [he]
  exact propagate_map Subtype.val (cutTransfer P) _ _ _ _

set_option maxHeartbeats 1400000 in
/-- Restricting both ends of each matrix edge imposes the strengthened good
condition at every vertex of a positive-length walk, including both endpoints. -/
theorem sharp_moment_pairing (P : KcThm26.CM.MomentParams) (hH : 4 ≤ P.H)
    (hJ : P.Jp.card=P.k) (n : ℕ) (hn : 0<n) :
    sharpMoment P n = pairing P.weight P.boundary
      ((matVec (restrictKernel (sharpSource P) (P.matrix (P.k*n))))^[n] P.boundary) := by
  let kr := fun (u : P.states) z (v : P.states) t => cutTransfer P u.val z v.val t
  let k := restrictKernel (sharpSource P) (P.matrix (P.k*n))
  let b := fun (u : P.states) t => P.finishWeight u.val t
  have hstep (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) (hne : kr u z v t≠0) :
      (P.support t).card ≤ (P.support z).card+P.k := by
    exact P.support_step hH hJ u.property (right_ne_zero_of_mul hne)
  have hk : (fun (u : P.states) z (v : P.states) t =>
      if (P.support z).card ≤ P.k*n ∧ (P.support t).card ≤ P.k*n then kr u z v t else 0) =
      (fun u z v t => k (u,z) (v,t)) := by
    funext u z v t
    dsimp only [kr,k,cutTransfer,gate,restrictKernel,KcThm26.CM.MomentParams.matrix,KcThm26.CM.MomentParams.restricted]
    have hu : sharpSource P (u,z) ↔ sharpVertex P u.val := Iff.rfl
    have hv : sharpSource P (v,t) ↔ sharpVertex P v.val := Iff.rfl
    simp only [hu,hv]; split_ifs <;> simp_all
  have hh (u : P.states) : kernelIter kr b n u P.vacuum = (matVec k)^[n] P.boundary (u,P.vacuum) := by
    rw [restrict_kernelIter kr (fun z => (P.support z).card) P.k hstep b (P.k*n) n u P.vacuum (by simp [P.support_vacuum]),hk]
    exact kernelIter_eq_matVec _ _ _ _ _
  rw [sharp_matrix_moment P hn,pairing,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single P.vacuum]
  · rw [P.vacuum_weight,P.boundary_eq]
    change (P.κ:ℂ)*(P.initialWeight u.val:ℂ)*KcThm26.CM.MomentParams.positionIndicator u.val*kernelIter kr b n u P.vacuum = _
    rw [hh]
    by_cases h : u.val.1=(1,0) <;> simp [KcThm26.CM.MomentParams.positionIndicator,h,k]
  · intro z _ hz; simp [P.boundary_eq,hz]
  · simp

end
end GoldbachAppendixC
