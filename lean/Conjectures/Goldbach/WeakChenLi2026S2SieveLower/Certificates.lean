import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LayerMass
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificate
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutGuard
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutPointwise

/-!
Adapted from logtrusoul's RoughSemiprimeJointTenth.SieveWeights and
PortWangSieveS1BaseCountLowerPremise.Sieve (Goldbach-Proofs,
535756d182695a46dcc52db63def774131db933d, Apache-2.0).
The Brun construction uses a smaller cutoff to ensure that every band
satisfies the loss estimate. The upper weight remains unpruned.
-/

noncomputable section
namespace Wang2.Layer

open Finset Filter WangSieve Dyadic2k.RI
open Pack (Weight Ready)
open private FIGold.upper_brun_weights from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.UpperWeights

private theorem tiny_seed_pair {e : ℝ} (he : 0 < e) :
    ∃ η : ℝ, 0 < η ∧ η < 1/10^10 ∧
      ∀ᶠ N : ℕ in atTop, ∃ aL aU, SeedPair η e N aL aU := by
  obtain ⟨M,hM,hsmall⟩ := FIGold.upper_brun_weights e he
  let η := (1/20000000000) / (M:ℝ)
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1/10^10 :=
    (div_le_self (by norm_num : (0:ℝ) ≤ 1/20000000000) hm').trans_lt (by norm_num)
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [(floor_power_tendsto hη).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N hz hN
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hbudget : ⌊(N:ℝ)^η⌋₊ ^ M ≤ smallLevel N := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    calc
      _ ≤ ((N:ℝ)^η)^M := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = (N:ℝ)^(1/20000000000:ℝ) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
        unfold η
        rw [div_mul_cancel₀ _ hm.ne']
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hp : primeSet η N ⊆ oddPrimesUpTo ⌊(N:ℝ)^η⌋₊ := filter_subset _ _
  obtain ⟨aL,aU,hs,hb,hpr,hpt,hL,hU,hV,hLU⟩ := hsmall _ _ hz hbudget _ hp
  refine ⟨aL,aU,⟨fun n hn => (hs n hn).1,fun n => (hb n).1,?_⟩,
    ⟨fun n hn => (hs n hn).2,fun n => (hb n).2,?_⟩,hpt,hL,hU,hV,hLU⟩
  · intro n hn p hp'
    exact Classical.byContradiction (fun h => hn (hpr n p hp' h).1)
  · intro n hn p hp'
    exact Classical.byContradiction (fun h => hn (hpr n p hp' h).2)

private theorem sandwich (P : Layer) :
    ∀ᶠ L : ℕ in atTop, ∀ (k : ℕ) (η : ℝ), ∀ m ≠ 0,
      divisorSum (Sort.outer (Sort.guard P.Θ) false k (P.D false L) (P.primes η L)) m ≤
        sieveSetIndicator (P.primes η L) m ∧
      sieveSetIndicator (P.primes η L) m ≤ divisorSum (P.large true η L) m := by
  have hz : P.z * 1 < P.level true := by norm_num [level]; linarith [P.zhi]
  filter_upwards [cut_level P.zpos.le zero_lt_one hz,
    (floor_power_tendsto (P.range_level true).1).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with L hcut h2 hL k η m hm
  rw [div_one, Real.rpow_one] at hcut
  have hU (p) (hp : p ∈ P.primes η L) : p < P.D true L :=
    (Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)
  have hd := P.upper_le hL
  have hD (p) (hp : p ∈ P.primes η L) : p < P.D false L := (hU p hp).trans_le hd
  exact ⟨Cut.divisor_sum (Sort.allow k (Sort.guard P.Θ)) _ _ hm
    (fun _ hp => (band_info hp).1) hD (h2.trans hd),
    (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) hU h2).2⟩

theorem certificates (P : Layer)
    (hready : ∀ η : ℝ, 0 < η → ∃ J, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ (u : Bool) (s : Weight), Seed η L s →
        Ready k L J (s * Sort.outer (Sort.guard P.Θ) u k (P.D u L) (P.primes η L)))
    (hloss : ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ η : ℝ, 0 < η → η ≤ 1/10^10 →
      oddTotientMass (P.D false L) (P.large false η L) -
        oddTotientMass (P.D false L)
          (Sort.outer (Sort.guard P.Θ) false k (P.D false L) (P.primes η L)) ≤
        P.δ / densityLimit P.z * rosserDensityProduct (P.primes η L)) :
    ∃ J, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∃ x y w : Weight, Certificate P k L J x y w := by
  obtain ⟨e,ht⟩ := P.choose
  obtain ⟨η,hη,hη',hs⟩ := tiny_seed_pair ht.pos
  obtain ⟨J,hJ,hr⟩ := hready η hη
  refine ⟨J,hJ,?_⟩
  filter_upwards [hr, hloss, eventually_on_block hs,
    eventually_on_block (P.mass_eventually ht.pos), eventually_on_block (sandwich P)]
    with k hr hloss hs hm hp L hL hl hu
  obtain ⟨a,b,hs⟩ := hs L hl
  let w := Sort.outer (Sort.guard P.Θ) false k (P.D false L) (P.primes η L)
  have hpr : HasPrimeSupport (P.primes η L) w :=
    fun n hn => P.outer_prime false n (Cut.weight_ne hn).2
  have hw : Supported (P.D false L) w := by
    intro n h
    by_contra hn
    exact (Cut.weight_ne hn).2 (P.outer_support false η n h)
  have hbound := P.normalized (by linarith : η < 1/100000) hu hL ht (hm L hl)
    hs hpr hw (hloss L hL hl hu η hη hη'.le)
  refine ⟨_,_,_,hr L hL hl hu false b hs.upper, hr L hL hl hu true a hs.lower,
    hr L hL hl hu true b hs.upper, ?_, ?_⟩
  · intro m h
    have hd := (presievedRosser_pointwise (band_disjoint η P.z L)
      a b w (P.large true η L) hs.lower.prime hs.upper.prime hpr (P.outer_prime true)
      h (hs.pointwise m h) (hp L hl k η m h)).1
    rw [band_union (by omega : 1 ≤ L) (show η ≤ P.z by linarith [P.zlo]),
      presievedLower,sub_mul] at hd
    exact hd
  rw [presievedLower,sub_mul] at hbound
  exact hbound

end Wang2.Layer
end
