import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Fourier
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuRankBins

/-! Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise/MarkCombine.lean and
MarkReady.lean at b2a343c18a578b18e8350e71caf5dbe8dd171e4b,
and @tazocin, SynthLichtman2023TwfGoldbachUpperBound33907/WuPrefixPieces.lean
at the same revision. Here the initial list and the sign are both variable. -/

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost tagWeight liftSeed Bounded Length block_half block_cost)
open WangS1 (bin)
open WuChen.Mesh
open scoped Classical
open private Dyadic2k.RI.rosser_weight_eq_sum_ranks from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers
noncomputable section
namespace Compressed

def large (k : ℕ) (s : ℝ) (d : ℕ) : Prop :=
  0.495 ≤ s + (d.primeFactors.val.map (bin k)).sum

def sift (u : Bool) (k D : ℕ) (s : ℝ) (P : Finset ℕ) (t : Bool) : ArithmeticFunction ℝ :=
  ⟨fun d => if large k s d ↔ u = true then rosserArithmeticWeight P D t d else 0, by simp⟩

def line (u : Bool) (k n L D : ℕ) (xs : List ℕ) (P : Finset ℕ) (t : Bool)
    (seed : ArithmeticFunction ℝ) :=
  seed * (WuChen.Mesh.mark n L xs * sift u k D (xs.map (top n)).sum P t)

lemma line_eq (k n L D : ℕ) (xs : List ℕ) (P : Finset ℕ) (t : Bool) (seed : ArithmeticFunction ℝ) :
    WuChen.Mesh.mark n L xs * (seed * rosserArithmeticWeight P D t) =
      line true k n L D xs P t seed + line false k n L D xs P t seed := by
  have h (s : ℝ) : sift true k D s P t + sift false k D s P t = rosserArithmeticWeight P D t := by
    ext d
    rw [add_apply]
    change (if large k s d ↔ true = true then rosserArithmeticWeight P D t d else 0) +
      (if large k s d ↔ false = true then rosserArithmeticWeight P D t d else 0) = _
    by_cases he : large k s d <;> simp [he]
  rw [line,line,← mul_add,← mul_add,h]
  ac_rfl

def bigBins (k D r : ℕ) (s : ℝ) (P : Finset ℕ) (t : Bool) : Finset (Fin r → ℕ) :=
  (boxProfiles P (2^k) r D t).filter (fun j => 0.495 ≤ s + ∑ i, tagWeight k (j i))

def bundle (k n L D r : ℕ) (s : ℝ) (xs : List ℕ) (P : Finset ℕ) (t : Bool) (m : ℕ) : ℂ :=
  ∑ j ∈ bigBins k D r s P t, decorate n L xs (rosserBoxCount P j D t) m

variable {k n L D r R : ℕ} {s η : ℝ} {xs : List ℕ} {P : Finset ℕ} {t : Bool}

private theorem large_iff (f : WangS4.Pack.Frame k D P) {j : Fin r → ℕ} {m : ℕ}
    (hn : rosserBoxCount P j D t m ≠ 0) :
    large k s m ↔ 0.495 ≤ s + ∑ i, tagWeight k (j i) := by
  obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hh : tupleRosserCut D t x ∧ (∏ i, x i) = m := by
    by_contra h
    exact hne (ite_eq_right h)
  have hp (i : Fin r) := f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have he := (tuple_primes_facts hh.1.1 hp).1
  have hw := WangS4.Pack.weight_eq (k:=k) hx
  rw [large,← hh.2,he,tuplePrimes,image_val_of_injOn hh.1.1.injective.injOn,Multiset.map_map]
  change (0.495 ≤ s + ∑ i, bin k (x i)) ↔ _
  rw [hw]

private theorem selected (f : WangS4.Pack.Frame k D P) (r m : ℕ) :
    (if large k s m then rosserDegreeCount P r D t m else 0) =
      ∑ j ∈ bigBins k D r s P t, rosserBoxCount P j D t m := by
  rw [rosserDegreeCount,rosser_group_by_bins P (2^k) r D m t f.cap',bigBins,sum_filter,ite_sum_zero]
  refine sum_congr rfl fun j _ => ?_
  by_cases hn : rosserBoxCount P j D t m = 0
  · simp [hn]
  simp only [large_iff f hn]

private theorem rank_sift (f : WangS4.Pack.Frame k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (m : ℕ) :
    sift true k D s P t m = ∑ r : Fin (R+1), (-1:ℝ)^r.val *
      (∑ j ∈ bigBins k D r.val s P t, rosserBoxCount P j D t m).re := by
  change (if large k s m ↔ true = true then mainRosser P D t m else 0) = _
  have he := Dyadic2k.RI.rosser_weight_eq_sum_ranks hη (f.level₂.trans f.level_cap)
    f.level_cap hR P t (fun p hm => ⟨f.prime p hm, hp p hm⟩) m
  simp only [iff_true,he,← selected f]
  by_cases h : large k s m <;> simp [h]

private lemma bundle_cons (i m : ℕ) :
    bundle k n L D r s (i::xs) P t m =
      ∑ p ∈ cellPrimes n L i, if p ∣ m then bundle k n L D r s xs P t (m/p) else 0 := by
  unfold bundle
  simp only [decorate,extra]
  rw [sum_comm]
  simp_rw [ite_sum_zero]

theorem rank_line (f : WangS4.Pack.Frame k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (m : ℕ) :
    (WuChen.Mesh.mark n L xs * sift true k D s P t) m =
      ∑ r : Fin (R+1), (-1:ℝ)^r.val * (bundle k n L D r.val s xs P t m).re := by
  induction xs generalizing m with
  | nil =>
    rw [mark_nil,one_mul]
    exact rank_sift f hη hR hp _
  | cons i xs ih =>
    rw [mark_cons,mul_assoc,show digit n L i = BB.Mark.tags (cellPrimes n L i) from rfl,
      BB.Mark.tags_mul]
    simp only [bundle_cons,Complex.re_sum,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : p ∣ m
    · simp only [ite_eq_left h]
      exact ih _
    simp [h]

end Compressed
