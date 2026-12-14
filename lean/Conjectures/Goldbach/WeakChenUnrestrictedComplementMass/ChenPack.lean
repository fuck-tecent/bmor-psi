import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPackGeometry
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBoxDefs

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 tazocin and Goldbach-Proofs contributors.
Adapted from CGandGameEngineLearner/goldbach-proofs at
c6a5a42cd0b842eec733443a0beacaa839792dba, file
lean/Conjectures/Goldbach/PortWangSieveS7ThirdBandSingleMarkUpper/Split.lean,
itself adapted from WeakChenLi2026S1SieveLower.Distribution.Split
at commit 0d0371e43 (Apache-2.0).
Changes: pass the variable dyadic endpoint through all Fourier rows,
and separate uniform and fixed splitting parameters at the final step.
-/

/-!
# Upper-weight expansion for marked and switched sums

All boxes at the same splitting point use the same budget. The linear
combination and divisor-factor estimates are those of the third band.
-/

noncomputable section
namespace ChenMass.Pack

open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus WangSieve
open WangS1 (RawSplit565)
open WangS1.Split (Bounded Length Rows support_iff Grid fourier_tuple cost liftSeed)
open WangS1.Mark565 (boxes selected Expansion packet prepare)
open scoped Classical

variable {z a μ δ τ ν η : ℝ} {k D r J R : ℕ} {P : Finset ℕ}
variable {j : Fin r → ℕ} {seed : ArithmeticFunction ℂ}

theorem selected_eq (f : Ready z μ δ ν k D P) (r d : ℕ) :
    selected k D r P d = rosserDegreeCount P r D true d := by
  rw [selected,boxes,rosserDegreeCount,rosser_group_by_bins P (2^k) r D d true f.cap']

theorem rank_expansion (f : Ready z μ δ ν k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (d : ℕ) :
    rosserArithmeticWeight P D true d =
      ∑ r : Fin (R+1), (-1:ℝ) ^ r.val * (selected k D r.val P d).re := by
  simp_rw [fun r => selected_eq f r d]
  simp_rw [← rosser_degree_eq_count P D _ d true f.prime]
  change mainRosser P D true d = _
  by_cases hd : rosserPermitted P D true d
  · obtain ⟨x,hx,ht,_⟩ := permitted_tuple_exists f.prime hd rfl
    have hr := (rosser_tuple_rank_le hη (f.level₂.trans f.level_cap)
      f.level_cap (fun i => hp _ (hx i)) ht).trans hR
    let i : Fin (R+1) := ⟨d.primeFactors.card,by omega⟩
    rw [sum_eq_single i]
    · exact (ite_eq_left (show d.primeFactors.card = i.val from rfl)).symm
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h.symm))
    exact fun h => False.elim (h (mem_univ i))
  simp [rosser_signed_indicator,hd]

theorem rows_of_bin (f : Ready z μ δ ν k D P) (hk : 0 < k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) {g : Fin r → ArithmeticFunction ℂ}
    (hg : ∀ i n, ‖g i n‖ ≤ 1 ∧ (g i n ≠ 0 → n ∈ primeBin P (j i))) :
    Rows k (fun i => tag z k (j i)) g := by
  refine ⟨fun i n => (hg i n).1,?_,?_⟩
  · intro i n hn
    obtain ⟨hp,he⟩ := mem_filter.mp ((hg i n).2 hn)
    have hh := bin_covers hk (f.cap n hp)
    rw [bin,he] at hh
    exact hh
  intro i n hn
  have hm := (mem_filter.mp ((hg i n).2 hn)).1
  have hp := f.prime _ hm
  refine support_iff.mpr ⟨hp.pos,?_⟩
  intro a ha h
  rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp h]
  exact hrough _ hm

theorem fourier (f : Ready z μ δ ν k D P) (j : Fin r → ℕ) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r) ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ primeBin P (j i))) ∧
      ∀ d, rosserBoxCount P j D true d = ∑ a, w a * (∏ i, g a i) d :=
  fourier_tuple f.level₂ f.level_cap f.prime f.cap' true j

theorem box_expansion (f : Ready z μ δ ν k D P) (hk : (r+2)*100000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : r+1+(r+1)+1 ≤ J)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hs : Bounded 0 seed) (hl : Length k (μ+1/100000) seed)
    {j : Fin r → ℕ} (hj : j ∈ boxes k D r P) :
    Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * rosserBoxCount P j D true (n/d)).re)
      (cost k r) := by
  obtain ⟨w,g,hw,hg,he⟩ := fourier f j
  have hp := pack_box f hk hj hν hν'
  let component (a : Grid k r) (n : ℕ) :=
    (w a * (seed * ∏ i, g a i) n).re
  have hpiece (a : Grid k r) : Expansion k J ν (component a) (8 * ‖w a‖) := by
    have hr := rows_of_bin f (by omega : 0 < k) hrough (hg a)
    obtain ⟨l,s,t,ht,h⟩ := prepare hr hs hl hp
    unfold component
    rw [← h]
    exact packet ht hJ (w a)
  apply (WangS1.Mark565.Expansion.sum component (fun a => 8*‖w a‖) hpiece).transfer
  · rw [← mul_sum,cost]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  intro n
  simp_rw [he,mul_sum]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [show component a n = (w a * (seed * ∏ i, g a i) n).re from rfl,
    convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun d _ => by ring)

theorem degree_expansion (f : Ready z μ δ ν k D P) (hk : (r+2)*100000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : r+1+(r+1)+1 ≤ J)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hs : Bounded 0 seed) (hl : Length k (μ+1/100000) seed) :
    Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * selected k D r P (n/d)).re)
      (2 * rosserExpansionCost (2^k) r) := by
  let F := boxes k D r P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    seed d * rosserBoxCount P j.val D true (n/d)).re
  have hc (j : F) : Expansion k J ν (c j) (cost k r) :=
    box_expansion f hk hrough hJ hν hν' hs hl j.property
  apply (WangS1.Mark565.Expansion.sum c (fun _ => cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F boxes boxProfiles
      refine (card_le_card (filter_subset ..)).trans_eq ?_
      simp [Fintype.card_piFinset,prod_const]
    have hcost : 0 ≤ cost k r := by
      have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
        Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
      unfold cost
      positivity
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcnt) hcost).trans_eq ?_
    rw [Nat.cast_pow,rosserExpansionCost,cost]
    ring
  intro n
  simp only [selected,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

theorem raw_fixed (f : Ready z μ δ ν k D P)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : R+1+(R+1)+1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed s))
    (hl : Length k (μ+1/100000) (liftSeed s)) :
    ChenBox.FixedSplit565 J k ν (↑(s * rosserArithmeticWeight P D true) : ℕ → ℝ) := by
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed s d * selected k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : Expansion k J ν (c r) (2*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (degree_expansion f he hrough (by omega) hν hν' hs hl).scale _
      (by simp [abs_pow])
  have e : Expansion k J ν (↑(s * rosserArithmeticWeight P D true) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
    apply (WangS1.Mark565.Expansion.sum c _ hh).transfer
    · rwa [← mul_sum]
    intro n
    rw [convolution_apply]
    simp_rw [rank_expansion f hη hR hp,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp only [c,Complex.re_sum,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [show liftSeed s d = (s d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  obtain ⟨N,b,A,B,hb,hpair,he⟩ := e
  exact ⟨N,b,A,B,hb,hpair,fun n _ => he n⟩

/-- Uniform decomposition of a single marked upper weight. -/
theorem raw (f : Frame z a μ δ τ k D P) (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : R+1+(R+1)+1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed s))
    (hl : Length k (μ+1/100000) (liftSeed s)) :
    RawSplit565 J k (↑(s * rosserArithmeticWeight P D true) : ℕ → ℝ) := by
  intro ν hν hν'
  exact raw_fixed (f.ready ν) hν hν' hk hη hR hp hrough hJ hcost s hs hl

/-- A switch uses one prescribed splitting point and no mark. -/
theorem raw_switch (f : SwitchFrame z δ ν k D P)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : R+1+(R+1)+1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed s))
    (hl : Length k (1/100000) (liftSeed s)) :
    ChenBox.FixedSplit565 J k ν (↑(s * rosserArithmeticWeight P D true) : ℕ → ℝ) := by
  exact raw_fixed f.ready hν hν' hk hη hR hp hrough hJ hcost s hs
    (by simpa only [zero_add] using hl)

end ChenMass.Pack
end
