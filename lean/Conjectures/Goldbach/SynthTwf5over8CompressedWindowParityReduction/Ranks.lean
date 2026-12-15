import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.RankSplit

/-! Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise/MarkCombine.lean and
MarkReady.lean at b2a343c18a578b18e8350e71caf5dbe8dd171e4b,
and @tazocin, SynthLichtman2023TwfGoldbachUpperBound33907/WuPrefixPieces.lean
at the same revision. Here the initial list and the sign are both variable. -/

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost tagWeight liftSeed Bounded Length block_half block_cost mass)
open WangS1 (bin)
open WuChen.Mesh
open scoped Classical
noncomputable section
namespace Compressed


def bottom : ℝ := 0.00005

def Allows (n : ℕ) (xs : List ℕ) (d z : ℝ) : Prop :=
  (xs.map (top n)).sum + d ≤ 0.62459 ∧
    ((xs.map (top n)).sum + d ≤ 0.4949 ∨
      z ≤ bottom ∧ Can id (xs.map (top n)) d)

variable {k n L D r R J : ℕ} {d z s η ν : ℝ} {xs : List ℕ} {P : Finset ℕ} {t : Bool}

lemma Allows.pack (h : Allows n xs d z) {j : Fin r → ℕ}
    (hb : Suffix r (fun i => tagWeight k (j i)) (d+0.00001) (z+0.000005) t)
    (hν : 0.014 ≤ ν) (hν' : ν ≤ 0.3345)
    (hf : 0.495 ≤ (xs.map (top n)).sum + ∑ i, tagWeight k (j i)) :
    Packed id (xs.map (top n) ++ bins k j) ν := by
  have hl : 0.495 ≤ (xs.map (top n)).sum + (bins k j).sum := by
    simpa only [bins,Fin.sum_univ_def] using hf
  have ht : (bins k j).sum ≤ d + 0.00001 := hb.total
  rcases h.2 with h|⟨hz,hc⟩
  · linarith
  refine hc _ _ (Profile.small ?_ ?_) hν hν' ?_
  · simp [mass]; linarith
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨hb.pos i, (hb.cap i).trans (by unfold bottom at hz; linarith)⟩
  · simpa [mass] using hl

structure Frame (k n L D : ℕ) (xs : List ℕ) (P : Finset ℕ) : Prop where
  f : WangS4.Pack.Frame k D P
  hl : 1 ≤ L
  hn : xs.Nodup
  sep : ∀ i ∈ xs, Disjoint (cellPrimes n L i) P
  small : ∀ p ∈ P, PrimeRow k (bin k p) p
  rows : ∀ i ∈ xs, ∀ p ∈ cellPrimes n L i, PrimeRow k (top n i) p

theorem degree {seed : ArithmeticFunction ℂ}
    (f : Frame k n L D xs P) (ha : Allows n xs d z)
    (hb : ∀ j ∈ boxProfiles P (2^k) r D t,
      Suffix r (fun i => tagWeight k (j i)) (d+0.00001) (z+0.000005) t)
    (hJ : xs.length+r+1 ≤ J) (hν : 0.014 ≤ ν) (hν' : ν ≤ 0.3345)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed) :
    BB.WinPack.Expansion k J ν
      (fun m => (∑ a ∈ m.divisors, seed a *
        bundle k n L D r (xs.map (top n)).sum xs P t (m/a)).re)
      (2 * rosserExpansionCost (2^k) r) := by
  let F := bigBins k D r (xs.map (top n)).sum P t
  let c (j : F) (m : ℕ) := (∑ a ∈ m.divisors,
    seed a * decorate n L xs (rosserBoxCount P j.val D t) (m/a)).re
  have hc (j : F) : BB.WinPack.Expansion k J ν (c j) (cost k r) := by
    obtain ⟨h₀,h₁⟩ := mem_filter.mp j.property
    obtain ⟨Q,_,h⟩ := (initial f.f f.small j.val t).mark f.hl f.hn f.sep f.rows
    exact h.expand (ha.pack (hb j.val h₀) hν hν' h₁) hν'
      (by simpa [bins] using hJ) hs hl
  apply (BB.WinPack.Expansion.sum c (fun _ => cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F bigBins boxProfiles
      refine (card_filter_le ..).trans ((card_filter_le ..).trans_eq ?_)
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
  intro m
  simp only [bundle,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

theorem raw (f : Frame k n L D xs P) (ha : Allows n xs d z)
    (hb : ∀ r : ℕ, r ≤ R → ∀ j ∈ boxProfiles P (2^k) r D t,
      Suffix r (fun i => tagWeight k (j i)) (d+0.00001) (z+0.000005) t)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hJ : xs.length + R + 1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (w : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed w))
    (hl : Length k (1/100000) (liftSeed w)) :
    ∀ ν : ℝ, 0.014 ≤ ν → ν ≤ 0.3345 →
      BB.WinPack.Expansion k J ν (↑(line true k n L D xs P t w) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  intro ν hν hν'
  let c (r : Fin (R+1)) (m : ℕ) := (-1:ℝ)^r.val *
    (∑ a ∈ m.divisors, liftSeed w a * bundle k n L D r.val (xs.map (top n)).sum xs P t (m/a)).re
  have hh (r : Fin (R+1)) : BB.WinPack.Expansion k J ν (c r) (2*rosserExpansionCost (2^k) r.val) :=
    (degree f ha (hb r.val (by omega)) (by omega) hν hν' hs hl).scale _ (by simp [abs_pow])
  apply (BB.WinPack.Expansion.sum c _ hh).transfer
  · rwa [← mul_sum]
  intro m
  rw [line,convolution_apply]
  simp_rw [rank_line f.f hη hR hp,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [c,Complex.re_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show liftSeed w a = (w a : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  ring

end Compressed
