import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccCore
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccFactor

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/Label.lean.
The last cut has moved to one third.
-/

/-!
Use the labelled arrangements of PortWangSquarefreeOccupationFactorialCount.
Their class order is exactly that of the slots, and retaining all labels is
injective because their product recovers the original prime by subtraction.
-/

open Finset
noncomputable section
namespace OC

theorem slot_le {d : ℕ} (v : List ℕ) (i : Fin (d+1)) : slot d v i ≤ 4 := by
  unfold slot
  cases he : (slots v)[i.val]? with
  | none => exact Nat.zero_le _
  | some q =>
    obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp (List.mem_of_getElem? he)
    change q ≤ 4
    rw [(List.mem_replicate.mp hq).2]
    simp at hj
    omega

private def bucket (N m : ℕ) (i : Fin 5) :=
  m.primeFactorsList.filter fun q => factorClass N q == i

private def blocks (f : Fin 5 → List ℕ) := f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

private def labels (N m : ℕ) : Finset (List ℕ) :=
  (Fintype.piFinset (fun i => (bucket N m i).permutations.toFinset)).image blocks

private theorem labels_card (N m : ℕ) (h : Squarefree m) :
    (labels N m).card = ((occupation N m).map Nat.factorial).prod :=
  Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccFactor N m h

private theorem bucket_count (N m q : ℕ) (i : Fin 5) :
    (bucket N m i).count q =
      if factorClass N q = i then m.primeFactorsList.count q else 0 := by
  split
  next he => exact List.count_filter (beq_iff_eq.mpr he)
  next he =>
    apply List.count_eq_zero_of_not_mem
    exact fun hm => he (beq_iff_eq.mp (List.mem_filter.mp hm).2)

private theorem blocks_perm (N m : ℕ) :
    (blocks (bucket N m)).Perm m.primeFactorsList := by
  apply List.perm_iff_count.mpr
  intro q
  simp only [blocks,List.count_append,bucket_count]
  generalize factorClass N q = i
  fin_cases i <;> simp

private theorem label_class {N m : ℕ} {l : List ℕ} (hl : l ∈ labels N m) :
    l.Perm m.primeFactorsList ∧
      l.map (fun q => (factorClass N q).val) = slots (occupation N m) := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hl
  have hh (i : Fin 5) : (f i).Perm (bucket N m i) :=
    List.mem_permutations.mp (List.mem_toFinset.mp (Fintype.mem_piFinset.mp hf i))
  refine ⟨((((hh 4).append (hh 3)).append (hh 2)).append (hh 1) |>.append (hh 0)).trans
    (blocks_perm N m),?_⟩
  have he (i : Fin 5) : (f i).map (fun q => (factorClass N q).val) =
      List.replicate ((m.primeFactorsList.map (factorClass N)).count i) i.val := by
    have hn : (m.primeFactorsList.map (factorClass N)).count i = (f i).length := by
      rw [(hh i).length_eq, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
      rfl
    rw [hn]
    refine List.map_eq_replicate_iff.mpr fun q hq => ?_
    exact congrArg Fin.val (beq_iff_eq.mp
      (List.mem_filter.mp ((hh i).mem_iff.mp hq)).2)
  simp only [blocks,List.map_append,he]
  simp [slots,occupation,List.append_assoc]

private lemma class_range {N q : ℕ} (hl : (N:ℝ) ^ (9/100:ℝ) ≤ (q:ℝ)) (hu : q < N) :
    (N:ℝ)^edge (factorClass N q).val ≤ q ∧
      (q:ℝ) < (N:ℝ)^edge ((factorClass N q).val+1) := by
  have hn : (q:ℝ) < N := by exact_mod_cast hu
  unfold factorClass
  split_ifs <;> norm_num [edge,endpoints] <;>
    exact ⟨by first | assumption | exact le_of_not_gt (by assumption),by assumption⟩

private def vector (d : ℕ) (l : List ℕ) : Fin (d+1) → ℕ :=
  fun i => l[i.val]?.getD 0

private lemma list_vector {l : List ℕ} {d : ℕ} (hl : l.length = d+1) :
    List.ofFn (vector d l) = l := by
  apply List.ext_getElem ((List.length_ofFn).trans hl.symm)
  intro i h₁ h₂
  rw [List.getElem_ofFn]
  exact congrArg (fun o : Option ℕ => o.getD 0) (List.getElem?_eq_getElem h₂)

private lemma in_pool {N p d : ℕ} {l : List ℕ} {v : List ℕ}
    (ha : applies N p) (hv : occupation N (N-p) = v)
    (hl : l ∈ labels N (N-p)) (hlen : l.length = d+1) :
    vector d l ∈ pool (slot d v) N := by
  obtain ⟨hperm,hslots⟩ := label_class hl
  rw [hv] at hslots
  obtain ⟨hp,hpn,hm,_,hrough⟩ := ha
  refine Fintype.mem_piFinset.mpr fun i => ?_
  let q := vector d l i
  have hq : l[i.val]? = some q := by
    have hi : i.val < l.length := hlen.symm ▸ i.isLt
    simp only [q,vector,List.getElem?_eq_getElem hi,Option.getD_some]
  have hmemb : q ∈ (N-p).primeFactorsList := hperm.mem_iff.mp (List.mem_of_getElem? hq)
  have hslot : slot d v i = (factorClass N q).val := by
    rw [slot, ← hslots,List.getElem?_map,hq]
    rfl
  have hpr := Nat.prime_of_mem_primeFactorsList hmemb
  have hlt : q < N := by
    have := Nat.le_of_mem_primeFactorsList hmemb
    have := hp.pos
    omega
  have hnd : ¬ q ∣ N := by
    intro hd
    have hp' : q ∣ p := by
      rw [← Nat.sub_sub_self (by omega : p ≤ N)]
      exact Nat.dvd_sub hd (Nat.dvd_of_mem_primeFactorsList hmemb)
    exact hpn ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hp' ▸ hd)
  rw [hslot]
  exact mem_filter.mpr ⟨mem_range.mpr (show q < 2*N+1 by omega),hpr,hnd,
    class_range (hrough q hmemb) hlt⟩

private def rows (d : ℕ) (v : List ℕ) (N : ℕ) : Finset (Σ _ : ℕ, List ℕ) :=
  (targets d v N).sigma fun p => labels N (N-p)

private lemma row_info {d N : ℕ} {v : List ℕ} {x : Σ _ : ℕ, List ℕ}
    (hx : x ∈ rows d v N) :
    List.ofFn (vector d x.2) = x.2 ∧ N - val (vector d x.2) = x.1 ∧
      vector d x.2 ∈ shell (slot d v) N := by
  classical
  obtain ⟨hp,hl⟩ := mem_sigma.mp hx
  obtain ⟨hpn,ha,he⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hm := (label_class hl).1
  have hlen := hm.length_eq.trans h₁
  have hpf := in_pool ha h₂ hl hlen
  have hlist := list_vector hlen
  have hp' : x.1 < N := mem_range.mp hpn
  obtain ⟨hprime,_,h₃,_,_⟩ := ha
  have hval : val (vector d x.2) = N-x.1 := by
    rw [val,← Fin.prod_ofFn,hlist,hm.prod_eq,Nat.prod_primeFactorsList (by omega)]
  have hpv : N - val (vector d x.2) = x.1 := by omega
  refine ⟨hlist,hpv,mem_filter.mpr ⟨hpf,?_,hpv.symm ▸ hprime⟩⟩
  have := hprime.pos
  omega

theorem label_bound_all (d : ℕ) (v : List ℕ) (N : ℕ) :
    (targets d v N).card * (v.map Nat.factorial).prod ≤ (shell (slot d v) N).card := by
  classical
  have hcard : (rows d v N).card = (targets d v N).card * (v.map Nat.factorial).prod := by
    rw [rows,card_sigma,← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨_,ha,he⟩ := mem_filter.mp hp
    rw [labels_card _ _ ha.2.2.2.1,(Prod.mk.inj he).2]
  rw [← hcard]
  refine card_le_card_of_injOn (fun x => vector d x.2) (fun x hx => (row_info hx).2.2) ?_
  intro x hx y hy he
  obtain ⟨hl,hp,_⟩ := row_info hx
  obtain ⟨hl',hp',_⟩ := row_info hy
  exact Sigma.ext (hp.symm.trans ((congrArg (fun q => N-val q) he).trans hp'))
    (heq_of_eq (hl.symm.trans ((congrArg List.ofFn he).trans hl')))

/-- The uniform counting statement restricted to the parameters of the asymptotic. -/
theorem label_bound {d : ℕ} {v : List ℕ} :
    (hv : v.length = 5) → (hs : v.sum = d+1) → ∀ {N : ℕ}, (hN : 2 ≤ N) →
      (targets d v N).card * (v.map Nat.factorial).prod ≤ (shell (slot d v) N).card :=
  fun _ _ {N} _ => label_bound_all d v N

end OC
end
