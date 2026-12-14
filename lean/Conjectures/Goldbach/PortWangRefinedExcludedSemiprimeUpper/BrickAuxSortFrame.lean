import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.RosserAllocation

/- BrickAuxSortFrame -/
section

/-! Adapted from Goldbach-Proofs contributors,
WeakChenLi2026S2SieveLower.RosserAllocation, Apache-2.0.
Earlier sources are RoughSemiprimeJointTenth.RosserAllocation at
535756d182695a46dcc52db63def774131db933d and the split into rows from
PortWangSieveS1BaseCountLowerPremise and WeakChenLi2026S1SieveLower
at d4e785c37e7733e64e175f86b07156eb324f7f0f, Apache-2.0.
Here the permitted prime range fills the entire dyadic label interval. -/

open Finset Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Rows support_iff Grid fourier_tuple)
open Wang2.Sort (Profile tagWeight bin_profile)
open scoped Classical
noncomputable section
namespace EXBrick.Sort

structure Frame (θ : ℝ) (k Pₗ : ℕ) (P : Finset ℕ) : Prop where
  level₂ : 2 ≤ Pₗ
  cost : (Pₗ : ℝ) ≤ (2^k:ℝ)^(θ-1/100000)
  level_cap : Pₗ ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k : ℝ)^(201/1000 : ℝ)
  cap' : ∀ p ∈ P, p ≤ 2^k

variable {r k D : ℕ} {x j : Fin r → ℕ} {u : Bool}
  {P : Finset ℕ} {θ : ℝ}

theorem frame_profile (f : Frame θ k D P) (hθ : 51/100 ≤ θ) (hk : (r+2)*100000 ≤ k)
    (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) (ht : tupleRosserCut D u x) :
    Profile (fun i => tagWeight k (j i)) θ u := by
  rw [← JointTenth.Sort.weight_eq (k:=k) hx]
  exact bin_profile hθ hk (fun i =>
    (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) f.cost ht

theorem rows_of_bin (f : Frame θ k D P) (hk : 0 < k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) {g : Fin r → ArithmeticFunction ℂ}
    (hg : ∀ i n, ‖g i n‖ ≤ 1 ∧ (g i n ≠ 0 → n ∈ primeBin P (j i))) :
    Rows k (fun i => tagWeight k (j i)) g := by
  refine ⟨fun i n => (hg i n).1,?_,?_⟩
  · intro i n hn
    obtain ⟨hp,he⟩ := mem_filter.mp ((hg i n).2 hn)
    have hc := f.cap n hp
    have hh := JointTenth.Sort.bin_covers hk hc
    rw [JointTenth.Sort.bin,he] at hh
    exact hh
  intro i n hn
  have hm := (mem_filter.mp ((hg i n).2 hn)).1
  have hp := f.prime _ hm
  refine support_iff.mpr ⟨hp.pos,?_⟩
  intro a ha h
  rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp h]
  exact hrough _ hm

theorem fourier (f : Frame θ k D P) (u : Bool) (j : Fin r → ℕ) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r) ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ primeBin P (j i))) ∧
      ∀ d, rosserBoxCount P j D u d = ∑ a, w a * (∏ i, g a i) d :=
  fourier_tuple f.level₂ f.level_cap f.prime f.cap' u j

end EXBrick.Sort

end

end
