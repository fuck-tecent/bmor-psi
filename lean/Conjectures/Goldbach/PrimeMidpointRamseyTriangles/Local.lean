import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.LocalBounds

/-! Product estimates. At a common prime of the two moduli we use the local
identity before taking the product, so only one centered kernel remains. -/

noncomputable section
namespace PrimeMid
open Finset

namespace Local

private theorem prod_eq (F : ℕ → Ker) (l : ℕ) : kp F l = ∏ p ∈ l.primeFactors, F p := by
  funext a b
  simp only [kp, Finset.prod_apply]

private theorem primes_lcm {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    (q.lcm d).primeFactors = q.primeFactors ∪ d.primeFactors := by
  apply Subset.antisymm
  · rw [← Nat.primeFactors_mul hq.ne' hd.ne']
    exact Nat.primeFactors_mono (Nat.lcm_dvd_mul q d) (Nat.mul_pos hq hd).ne'
  · have hpos := (Nat.lcm_pos hq hd).ne'
    exact union_subset (Nat.primeFactors_mono (Nat.dvd_lcm_left q d) hpos)
      (Nat.primeFactors_mono (Nat.dvd_lcm_right q d) hpos)

private def chunk (s t : Finset ℕ) (p : ℕ) : Ker :=
  (if p ∈ s then V p else 1) * (if p ∈ t then U p else 1)

private theorem chunk_prod (s t : Finset ℕ) :
    ∏ p ∈ s ∪ t, chunk s t p = (∏ p ∈ s, V p) * (∏ p ∈ t, U p) := by
  have es : (s ∪ t).filter (· ∈ s) = s := by ext p; simp
  have et : (s ∪ t).filter (· ∈ t) = t := by ext p; simp
  unfold chunk
  rw [prod_mul_distrib, ← prod_filter, ← prod_filter, es, et]

variable {X p : ℕ} {A s t : Finset ℕ} {H D : Ker}

private theorem mul_chunk (h : Dom A H D) (hA : Good X A)
    (hp : p.Prime) (hpX : p ≤ X) (hst : p ∈ s ∪ t) :
    Dom A (H * chunk s t p) ((10:ℝ) • (D * C p)) := by
  by_cases hs : p ∈ s
  · by_cases ht : p ∈ t
    · rw [chunk, ite_eq_left hs, ite_eq_left ht]
      exact mul_VU h hA hp hpX
    · rw [chunk, ite_eq_left hs, ite_eq_right ht, mul_one]
      exact (mul_V h hA hp hpX).mono_smul (h.pos.mul_C hp.pos) (by norm_num)
  · have ht := (mem_union.mp hst).resolve_left hs
    rw [chunk, ite_eq_right hs, ite_eq_left ht, one_mul]
    exact (mul_U h hp).mono_smul (h.pos.mul_C hp.pos) (by norm_num)

private theorem chunks_dom (hA : Good X A) (hpX : ∀ p ∈ s ∪ t, Nat.Prime p ∧ p ≤ X)
    (u : Finset ℕ) (hu : u ⊆ s ∪ t) :
    Dom A (∏ p ∈ u, chunk s t p) (((10:ℝ)^u.card) • ∏ p ∈ u, C p) := by
  induction u using Finset.induction_on with
  | empty => simpa using (Dom.one (A := A))
  | @insert p u hp ih =>
    have hm := hu (mem_insert_self p u)
    have hn := mul_chunk (ih (fun _ hk => hu (mem_insert_of_mem hk))) hA
      (hpX p hm).1 (hpX p hm).2 hm
    rw [smul_mul_assoc, smul_smul, ← pow_succ'] at hn
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp, mul_comm (chunk s t p),
      mul_comm (C p)]
    exact hn

private theorem U_prod_dom {T : ℝ} (h : Dom A H (T • diag)) (hT : 0 ≤ T)
    (u : Finset ℕ) (hu : ∀ p ∈ u, Nat.Prime p) :
    Dom A (H * ∏ p ∈ u, U p) (((4:ℝ)^u.card * T) • diag) := by
  induction u using Finset.induction_on with
  | empty => simpa using h
  | @insert p u hp ih =>
    have hpr := hu p (mem_insert_self p u)
    have hn := mul_U (ih fun _ hk => hu _ (mem_insert_of_mem hk)) hpr
    rw [smul_mul_assoc, smul_smul, ← mul_assoc, ← pow_succ'] at hn
    rw [prod_insert hp, card_insert_of_notMem hp, mul_comm (U p), ← mul_assoc]
    exact hn.diag_C (by positivity) hpr.pos

end Local

open Local

theorem kp_K_pos (A : Finset ℕ) (l : ℕ) : Pos A (kp K l) := by
  rw [Local.prod_eq]
  suffices h : ∀ u : Finset ℕ, (∀ p ∈ u, Nat.Prime p) → Pos A (∏ p ∈ u, K p) from
    h l.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  intro u
  induction u using Finset.induction_on with
  | empty => intro _; rw [prod_empty]; exact Pos.one
  | @insert p u hp ih =>
    intro hu
    rw [prod_insert hp, mul_comm]
    exact (ih fun _ hk => hu _ (mem_insert_of_mem hk)).mul_K (hu p (mem_insert_self p u))

theorem kp_VU_dom {X : ℕ} {A : Finset ℕ} {q d : ℕ} (hA : Good X A) (hq : q ≤ X) (hd : d ≤ X)
    (hq0 : 0 < q) (hd0 : 0 < d) :
    Dom A (fun a b => kp V q a b * kp U d a b)
      (fun a b => (10:ℝ)^(q.lcm d).primeFactors.card * kp C (q.lcm d) a b) := by
  change Dom A (kp V q * kp U d) (((10:ℝ)^(q.lcm d).primeFactors.card) • kp C (q.lcm d))
  rw [Local.prod_eq, Local.prod_eq, Local.prod_eq, primes_lcm hq0 hd0, ← chunk_prod]
  refine chunks_dom hA ?_ _ (Subset.refl _)
  intro p hp
  rcases mem_union.mp hp with h | h
  · exact ⟨Nat.prime_of_mem_primeFactors h, (Nat.le_of_mem_primeFactors h).trans hq⟩
  · exact ⟨Nat.prime_of_mem_primeFactors h, (Nat.le_of_mem_primeFactors h).trans hd⟩

theorem kp_U_dom {A : Finset ℕ} {H : Ker} {T : ℝ}
    (h : Dom A H (fun a b => T * diag a b)) (hT : 0 ≤ T) (d : ℕ) :
    Dom A (fun a b => H a b * kp U d a b)
      (fun a b => (4:ℝ)^d.primeFactors.card * T * diag a b) := by
  change Dom A (H * kp U d) (((4:ℝ)^d.primeFactors.card * T) • diag)
  rw [Local.prod_eq]
  exact U_prod_dom h hT _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)

end PrimeMid
end
