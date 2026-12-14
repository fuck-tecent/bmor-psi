import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefixPolicy
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefixRows
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefixPieces
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSplitDef

/-!
SPDX-License-Identifier: Apache-2.0

For a fixed path, allocate the marked rows and all Rosser rows together.
One degree gives a complex Fourier sum. Taking real parts, multiplying by
the sign of the degree and summing gives a single split with a logarithmic
cost. This works with either sign of the Rosser weight.
Adapted from Goldbach-Proofs, PortWangSieveS2SecondCutoffBaseLower/Weights.lean
at revision acd786e73c02e7cfeba4e7cda998230a839c7413.
-/

noncomputable section
namespace WuChen.Mesh
open Finset Filter Dyadic2k.RI WangS4.Pack WangS2.Bins Goldbach.Dyadic2k.HighModulus
open WangSieve (band band_mem Seed eventually_on_block floor_power_tendsto)
open WangS7 (hybridShape)
open WangS1.Split (tagWeight)
open scoped Classical

variable {k N r R D n J : ℕ} {P : Finset ℕ} {η z d ν : ℝ} {t : Bool} {xs : List ℕ}
    {s : ArithmeticFunction ℂ} {seed : ArithmeticFunction ℝ}

private def allowedTail (n : ℕ) (xs : List ℕ) (ν : ℝ) {r : ℕ} (v : Fin r → ℝ) : Prop :=
  Allowed wideGate (Sum.elim (top n) v)
    (xs.map Sum.inl ++ (List.finRange r).map Sum.inr) ν

private theorem allocate_tail {v : Fin r → ℝ} {g : Fin r → ArithmeticFunction ℂ}
    (hk : 0 < k) (hr : Rows k (top n) (prefixRow n N)) (hg : Rows k v g)
    (hs : Bounded 1 s) (hl : Length k (1/100000) s) (ha : allowedTail n xs ν v)
    (hJ : 4*(xs.length+r+2)+3 ≤ J) (w : ℂ) :
    Expansion hybridShape k J ν
      (fun m => (w * ((s * (xs.map (prefixRow n N)).prod) * ∏ j, g j) m).re) (16*‖w‖) := by
  have hp := allocated (xs := xs.map Sum.inl ++ (List.finRange r).map Sum.inr)
    (J := J) (wide_realizes hk) (rows_sum hr hg) hs hl ha (by simpa) w
  rw [sum_rows_product, ← Fin.prod_univ_def, ← mul_assoc] at hp
  exact hp

private theorem rank_expansion (hk : 0 < k) (hr : Rows k (top n) (prefixRow n N))
    (ha : Series k r (allowedTail n xs ν) (rosserDegreeCount P r D t))
    (hs : Bounded 1 s) (hl : Length k (1/100000) s)
    (hJ : 4*(xs.length+r+2)+3 ≤ J) :
    Expansion hybridShape k J ν (rankPiece (s * (xs.map (prefixRow n N)).prod) P r D t)
      (16 * rosserExpansionCost (2^k) r) := by
  obtain ⟨ι,hι,w,v,g,hw,hg,he⟩ := ha
  let B := s * (xs.map (prefixRow n N)).prod
  let piece (i : ι) (m : ℕ) := (w i * (B * ∏ j, g i j) m).re
  have hp (i : ι) : Expansion hybridShape k J ν (piece i) (16 * ‖w i‖) :=
    allocate_tail hk hr (hg i).1 hs hl (hg i).2 hJ (w i)
  apply (Expansion.sum piece _ hp).transfer
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  intro m _
  change (∑ j ∈ m.divisors, B j * rosserDegreeCount P r D t (m / j)).re = _
  simp_rw [he, mul_sum]
  rw [sum_comm, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show piece i m = (w i * (B * ∏ j, g i j) m).re from rfl, convolution_apply, mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun j _ => by ring)

private theorem all_ranks (hx : ∀ i ∈ xs, i ∈ cells n h a) (f : Frame k D P)
    (hk : 0 < k) (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R)
    (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (hq : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hr : Rows k (top n) (prefixRow n N)) (hs : Bounded 1 (liftSeed seed))
    (hl : Length k (1/100000) (liftSeed seed)) (hJ : 4*(xs.length+R+2)+3 ≤ J)
    (ha : ∀ r : ℕ, r ≤ R → ∀ j ∈ boxProfiles P (2^k) r D t,
      allowedTail n xs ν (fun i => tagWeight k (j i))) :
    Expansion hybridShape k J ν (↑(mark n N xs *
      (seed * rosserArithmeticWeight P D t)) : ℕ → ℝ) (fee R k) := by
  let B := liftSeed seed * (xs.map (prefixRow n N)).prod
  let c (r : Fin (R+1)) (m : ℕ) := (-1:ℝ)^r.val * rankPiece B P r.val D t m
  have he (r : Fin (R+1)) : Expansion hybridShape k J ν (c r)
      (16 * rosserExpansionCost (2^k) r.val) := by
    have hv : Series k r.val (allowedTail n xs ν) (rosserDegreeCount P r.val D t) :=
      rank_series f hk hq (ha r.val (Nat.le_of_lt_succ r.isLt))
    exact (rank_expansion hk hr hv hs hl (J := J) (by omega)).scale _ (by simp [abs_pow])
  apply (Expansion.sum c _ he).transfer le_rfl
  intro m _
  unfold c B
  rw [← lift_mark' N hx, ← lift_mul, ← mul_assoc, mul_comm (mark n N xs)]
  exact rank_weighted f hη hR hp t _ m

theorem separates_of_ranks (hx : ∀ i ∈ xs, i ∈ cells n h a) (hz : z ≤ 9/100)
    (hd : 0 < d) (hd1 : d ≤ 1) (ha : AllowsRanks n xs d z t) :
    Separates hybridShape n xs d z t := by
  intro η hη hηz
  let R := ⌈2/η⌉₊
  have hR : ⌈1/(η/2)⌉₊ ≤ R := by
    rw [show (1:ℝ)/(η/2) = 2/η by field_simp]
  obtain ⟨J, _, hc⟩ := fee_le R
  let K := max (4*(xs.length+R+2)+3) J
  have hK : 4*(xs.length+R+2)+3 ≤ K := le_max_left _ _
  refine ⟨K, ?_⟩
  filter_upwards [ha η hη hηz R le_rfl, hc, prefix_rows,
    rough_cut (half_pos hη), eventually_gt_atTop 0, eventually_on_block (eventually_ge_atTop 2),
    eventually_on_block ((floor_power_tendsto hd).eventually_ge_atTop 2)]
    with k hpol hfee hrow hcut hk hn hD N hl hu seed hs ν hν hν'
  have h2 := hn N hl
  have hp (p : ℕ) (hm : p ∈ band η z N) : ((2^k:ℕ):ℝ)^(η/2) < p :=
    (block_half h2 hl hη.le).trans_lt (band_mem.mp hm).2.2.2.1
  have hq (p : ℕ) (hm : p ∈ band η z N) (he : p ∈ r3Primes (2^k)) : False :=
    (hcut.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  have hf := rank_frame (η := η) h2 hu hz hd1 (hD N hl)
  have he := all_ranks (ν := ν) (t := t) hx hf hk (half_pos hη) hR
    (fun p hm => (hp p hm).le) hq (hrow N hl hu n)
    ((lift_bound hs.bounded).mono (by decide)) (rank_seed_length hu hs) hK
    (fun r hr j hj => hpol N hl hu r hr j hj ν hν hν')
  obtain ⟨m, b, α, β, hb, hα, heq⟩ := he
  have hcost : fee R k ≤ (1+(k:ℝ))^K := hfee.trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_max_right _ _))
  exact ⟨m, b, α, β, hb.trans hcost, hα, heq⟩

end WuChen.Mesh
end
