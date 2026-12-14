import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkCombineRank
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkPiece

/-!
Adapts the marked dyadic summation of
PortWangSieveSbbSameBandPairLowerPremise.MarkCombine (Apache-2.0).
Summing the high-modulus packets for a fixed pair of marked bins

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
namespace PM.Mark

variable {c : Cell} {k D r R J : ℕ} {s t ν η : ℝ} {A B P : Finset ℕ}

private theorem degree {seed : ArithmeticFunction ℂ}
    (f : Data c k D s t A B P) (hd : CanPack c) (hk : (r+4)*100000 ≤ k)
    (hJ : r+3 ≤ J) (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed) :
    BB.Pack.Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * bundle c k D r s t A B P (n/d)).re)
      (2 * rosserExpansionCost (2^k) r) := by
  let F := highBoxes c k D r s t P
  let family (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    seed d * BB.Mark.count A B P j.val D (n/d)).re
  have hc (j : F) : BB.Pack.Expansion k J ν (family j) (cost k r) :=
    piece f hd hk hJ hν hν' hs hl (mem_filter.mp j.property).1 (mem_filter.mp j.property).2
  apply (BB.Pack.Expansion.sum family (fun _ => cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F highBoxes Wang2.Sort.boxes boxProfiles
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

private theorem aggregate (f : Data c k D s t A B P) (hd : CanPack c) (hk : (R+4)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hJ : R+3 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (w : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed w))
    (hl : Length k (1/100000) (liftSeed w)) :
    ∀ ν : ℝ, 0.024 ≤ ν → ν ≤ 0.4045 →
      BB.Pack.Expansion k J ν (↑(line c true k D s t A B P w) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  intro ν hν hν'
  let family (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed w d * bundle c k D r.val s t A B P (n/d)).re
  have hh (r : Fin (R+1)) : BB.Pack.Expansion k J ν (family r) (2*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 4)).trans hk
    exact (degree f hd he (by omega) hν hν' hs hl).scale _ (by simp [abs_pow])
  apply (BB.Pack.Expansion.sum family _ hh).transfer
  · rwa [← mul_sum]
  intro n
  rw [line,convolution_apply]
  simp_rw [rank_line f hη hR hp,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [family,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [show liftSeed w d = (w d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  ring

theorem expands (hd : CanPack c) (η : ℝ) (hη : 0 < η) :
  ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
    ∀ {D : ℕ} {s t : ℝ} {A B P : Finset ℕ} {seed : ArithmeticFunction ℝ},
      Data c k D s t A B P → (∀ p ∈ P, (2^k:ℝ)^η ≤ p) →
      Bounded 0 (liftSeed seed) → Length k (1/100000) (liftSeed seed) →
      ∀ ν : ℝ, 0.024 ≤ ν → ν ≤ 0.4045 →
      BB.Pack.Expansion k J ν (↑(line c true k D s t A B P seed) : ℕ→ℝ) ((1+(k:ℝ))^J) := by
  let R := ⌈1/η⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,by omega,?_⟩
  filter_upwards [hcost,eventually_ge_atTop ((R+4)*100000)] with k hc hk D s t A B P seed f hp hs hl
  exact aggregate f hd hk hη (le_refl R) (by simpa using hp) (by omega) hc seed hs hl

theorem combine (hd : CanPack c) (η : ℝ) (hη : 0 < η) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ {L D : ℕ} {s t : ℝ} {A B P : Finset ℕ} {seed : Weight},
        2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
        Data c k D s t A B P → (∀ p ∈ P, (L:ℝ)^η ≤ p) → Seed η L seed →
        let w := line c true k D s t A B P seed
        Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.595 w →
          BB.Pack.Ready k L J w := by
  obtain ⟨J,hJ,he⟩ := expands hd (η/2) (half_pos hη)
  refine ⟨J,hJ,?_⟩
  filter_upwards [he] with k hx L D s t A B P seed h2 hl hu f hp hs
  intro w hunit hsmall hlevel
  refine ⟨hunit,hsmall,hlevel,hx f ?_ ?_ ?_⟩
  · intro p hm
    have hh := (block_half h2 hl hη.le).trans (hp p hm)
    simpa using hh
  · intro n
    change ‖(seed n:ℂ)‖ ≤ _
    simpa using hs.bounded n
  intro n hn
  have hle : n ≤ smallLevel L := le_of_not_gt (fun h => hn
    (by simp [liftSeed,hs.support n (by omega)]))
  exact (Nat.cast_le.mpr hle).trans
    ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))

end PM.Mark
end
