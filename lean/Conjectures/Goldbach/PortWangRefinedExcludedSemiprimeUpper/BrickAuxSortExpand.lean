import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBoxPiece
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortPackRank
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortPackCap

/- BrickAuxSortExpand -/
section

/-!
Summing the high-modulus packets at a single frequency. Adapted from
Goldbach-Proofs contributors, PortWangSieveSbbSameBandPairLowerPremise/
MarkCombine.lean and MarkReady.lean (Apache-2.0).
Adapted from WeakChenLi2026S2SieveLower/CutExpansion.lean and CutReady.lean,
goldbach-proofs af9cab63c3166acd61386b8627e2019becb05e4d (Apache-2.0).
Based on logtrusoul's RoughSemiprimeJointTenth/WeightedDistribution.lean
at 535756d182695a46dcc52db63def774131db933d (Apache-2.0), and on
WangS1.Split and WangS1.Split565 in PortWangSieveS1BaseCountLowerPremise
and WeakChenLi2026S1SieveLower at d4e785c37e7733e64e175f86b07156eb324f7f0f
(Apache-2.0).
-/

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost liftSeed Length Bounded block_half block_cost)
open Wang2.Pack (Weight Small Capped)
open scoped Classical
noncomputable section
namespace EXBrick.Sort

variable {k D r R J : ℕ} {θ ν η : ℝ} {test : Multiset ℝ → Prop} {P : Finset ℕ}

private theorem degree {seed : ArithmeticFunction ℂ}
    (f : EXBrick.Sort.Frame θ k D P) (hθ : 0.51 ≤ θ)
    (hk : (r+2)*100000 ≤ k) (hJ : r+1 ≤ J)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) (hp : CanPack test θ ν)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed) :
    BB.Pack.Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * bundle test k D r P (n/d)).re)
      (2 * rosserExpansionCost (2^k) r) := by
  let F := highBoxes test k D r P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    seed d * rosserBoxCount P j.val D true (n/d)).re
  have hc (j : F) : BB.Pack.Expansion k J ν (c j) (cost k r) := by
    obtain ⟨hj,hlarge⟩ := mem_filter.mp j.property
    obtain ⟨hj,hpass⟩ := mem_filter.mp hj
    obtain ⟨x,hx,hcut⟩ := (mem_filter.mp hj).2
    have hpr := EXBrick.Sort.frame_profile f (by linarith) hk hx hcut
    apply EXBrick.Box.piece (j := j.val) f hk hJ hrough hs hl
    apply hp _ hpr hpass
    simpa [WangS1.Split.mass,Fin.sum_univ_def] using hlarge
  apply (BB.Pack.Expansion.sum c (fun _ => cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F highBoxes boxes boxProfiles
      refine (card_filter_le ..).trans ((card_filter_le ..).trans ((card_filter_le ..).trans_eq ?_))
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
  simp only [bundle,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

private theorem raw (f : EXBrick.Sort.Frame θ k D P) (hθ : 0.51 ≤ θ)
    (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) (hpack : CanPack test θ ν)
    (hJ : R+1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (w : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed w))
    (hl : Length k (1/100000) (liftSeed w)) :
    BB.Pack.Expansion k J ν (↑(line true test k D P w) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed w d * bundle test k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : BB.Pack.Expansion k J ν (c r) (2*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (degree f hθ he (by omega) hrough hpack hs hl).scale _ (by simp [abs_pow])
  apply (BB.Pack.Expansion.sum c _ hh).transfer
  · rwa [← mul_sum]
  intro n
  rw [line,convolution_apply]
  simp_rw [rank_sift f hη hR hp,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [c,bundle,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  refine sum_congr rfl fun i _ => ?_
  rw [show liftSeed w d = (w d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  ring

theorem both_ready {η : ℝ} (hη : 0 < η) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {test : Multiset ℝ → Prop} {θ ν : ℝ} {D : ℕ} {P : Finset ℕ}
        {seed : ArithmeticFunction ℝ},
        0.51 ≤ θ → θ ≤ 0.595 → EXBrick.Sort.Frame θ k D P →
        (∀ p ∈ P, p ∉ r3Primes (2^k)) → (∀ p ∈ P, (N:ℝ)^η ≤ p) →
        (∀ p ∈ P, ¬ p ∣ N) → CanPack test θ ν → WangSieve.Seed η N seed →
        let hi := line true test k D P seed
        let lo := line false test k D P seed
        Wang2.Pack.Unit N hi ∧ Wang2.Pack.Small 1 hi ∧ Wang2.Pack.Capped (2^k) 0.595 hi ∧
          BB.Pack.Expansion k J ν hi ((1+(k:ℝ))^J) ∧
          Wang2.Pack.Unit N lo ∧ Wang2.Pack.Small 1 lo ∧ Wang2.Pack.Capped (2^k) 0.49501 lo := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,by omega,?_⟩
  filter_upwards [hcost,eventually_ge_atTop ((R+2)*100000)] with
    k hcost' hk N hN hl hu test θ ν D P seed hθ hθ' f hrough hp hc hpack hseed
  have hk' : 0 < k := by omega
  have hs₀ : Bounded 0 (liftSeed seed) := by
    intro n
    change ‖(seed n:ℂ)‖ ≤ _
    simpa using hseed.bounded n
  have hsL : Length k (1/100000) (liftSeed seed) := by
    intro n hn
    have hn' : n ≤ smallLevel N := le_of_not_gt (fun h => hn
      (by simp [liftSeed,hseed.support n (by omega)]))
    exact (Nat.cast_le.mpr hn').trans
      ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  have hunit : Wang2.Pack.Unit N seed :=
    fun _ h => prime_support_coprime (fun _ hp => (primeSet_mem.mp hp).2.2.1) hseed.prime h
  refine ⟨line_unit f true hunit hc,line_small f true hs₀,line_capped f true hθ' hsL,
    ?_,line_unit f false hunit hc,line_small f false hs₀,line_low_capped f hk' hsL⟩
  exact raw f hθ hk (half_pos hη) (le_refl R)
    (fun p hm => (block_half hN hl hη.le).trans (hp p hm))
    hrough hpack (by omega) hcost' seed hs₀ hsL

end EXBrick.Sort
end

end
