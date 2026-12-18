import Conjectures.Goldbach.BuchstabD1aMultibandL1.Packets
/- Adapted from tazocin and Goldbach-Proofs contributors, WeakChenUnrestrictedComplementMass, Apache-2.0. -/
noncomputable section
namespace ChenMass.Pack.Hybrid
open WangS2.Bins (Expansion)
open WangS7 (hybridShape)
open WangS1.Split (mass)
open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus WangSieve
open WangS1.Split (Bounded Length Rows support_iff Grid fourier_tuple cost liftSeed)
open WangS1.Mark565 (boxes selected)
open scoped Classical
def Fits (z μ δ : ℝ) : Prop :=
  ∀ {r : ℕ} (v : Fin r → ℝ) (ν : ℝ), 333/1000 ≤ ν → ν ≤ 1/2 →
    Profile z δ v (List.finRange r) → 49998/100000 ≤ μ + mass v (List.finRange r) →
    WangS3.Geometry.Flexible v (List.finRange r) μ ν
variable {z a μ δ τ ν η : ℝ} {k D r J R : ℕ} {P : Finset ℕ}
variable {j : Fin r → ℕ} {seed : ArithmeticFunction ℂ}
theorem box_expansion (f : Ready z 0 δ ν k D P) (fit : Fits z μ δ) (htot : μ + δ ≤ 0.57995) (hk : (r+2)*100000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4*(r+2)+3 ≤ J)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hs : Bounded 0 seed) (hl : Length k (μ+1/100000) seed)
    {j : Fin r → ℕ} (hj : j ∈ boxes k D r P) :
    Expansion hybridShape k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * rosserBoxCount P j D true (n/d)).re)
      (2 * cost k r) := by
  obtain ⟨w,g,hw,hg,he⟩ := fourier f j
  let v := fun i => tag z k (j i)
  have hv : Profile z δ v (List.finRange r) := by
    obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
    unfold v
    rw [← weight_eq z k hx]
    exact bin_profile f.budget hk (fun i =>
      (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) f.cost ht
  have hmass : μ + mass v (List.finRange r) ≤ 582495/1000000 := by
    have e := hv.square r
    rw [WangS1.Split.acc,List.take_of_length_le (by simp)] at e
    linarith only [e,hv.pos r,htot]
  let component (a : Grid k r) (n : ℕ) :=
    (w a * (seed * ∏ i, g a i) n).re
  have hpiece (a : Grid k r) : Expansion hybridShape k J ν (component a) (16 * ‖w a‖) := by
    have hr := rows_of_bin f (by omega : 0 < k) hrough (hg a)
    have e := WangS3.Packets.allocated (by omega : 0 < k) hr (hs.mono (by decide : 0 ≤ 1)) hl
      (xs:=List.finRange r) (fun i _ => show 0 ≤ tag z k (j i) from le_min f.budget.pos (by positivity))
      hmass (fit v ν hν hν' hv) hν' (by simpa using hJ) (w a)
    simpa [component,List.prod_ofFn,← List.ofFn_eq_map] using e
  apply (WangS2.Bins.Expansion.sum component (fun a => 16*‖w a‖) hpiece).transfer
  · rw [← mul_sum,cost]
    linarith only [hw]
  intro n _
  simp_rw [he,mul_sum]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [show component a n = (w a * (seed * ∏ i, g a i) n).re from rfl,
    convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun d _ => by ring)

theorem degree_expansion (f : Ready z 0 δ ν k D P) (fit : Fits z μ δ) (htot : μ + δ ≤ 0.57995) (hk : (r+2)*100000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4*(r+2)+3 ≤ J)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    (hs : Bounded 0 seed) (hl : Length k (μ+1/100000) seed) :
    Expansion hybridShape k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * selected k D r P (n/d)).re)
      (4 * rosserExpansionCost (2^k) r) := by
  let F := boxes k D r P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    seed d * rosserBoxCount P j.val D true (n/d)).re
  have hc (j : F) : Expansion hybridShape k J ν (c j) (2 * cost k r) :=
    box_expansion f fit htot hk hrough hJ hν hν' hs hl j.property
  apply (WangS2.Bins.Expansion.sum c (fun _ => 2 * cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F boxes boxProfiles
      refine (card_le_card (filter_subset ..)).trans_eq ?_
      simp [Fintype.card_piFinset,prod_const]
    have hcost : 0 ≤ 2 * cost k r := by
      have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
        Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
      unfold cost
      positivity
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcnt) hcost).trans_eq ?_
    rw [Nat.cast_pow,rosserExpansionCost,cost]
    ring
  intro n _
  simp only [selected,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

theorem raw_fixed (f : Ready z 0 δ ν k D P) (fit : Fits z μ δ) (htot : μ + δ ≤ 0.57995)
    (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4*(R+2)+3 ≤ J)
    (hcost : 4 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed s))
    (hl : Length k (μ+1/100000) (liftSeed s)) :
    Expansion hybridShape k J ν (↑(s * rosserArithmeticWeight P D true) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed s d * selected k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : Expansion hybridShape k J ν (c r) (4*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (degree_expansion f fit htot he hrough (by omega) hν hν' hs hl).scale _
      (by simp [abs_pow])
  have e : Expansion hybridShape k J ν (↑(s * rosserArithmeticWeight P D true) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
    apply (WangS2.Bins.Expansion.sum c _ hh).transfer
    · rwa [← mul_sum]
    intro n _
    rw [convolution_apply]
    simp_rw [rank_expansion f hη hR hp,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp only [c,Complex.re_sum,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [show liftSeed s d = (s d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  exact e
end ChenMass.Pack.Hybrid
end
