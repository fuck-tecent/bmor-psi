import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.LineBounds
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Pool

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

open BB.WinBlocks (Site)
open Wang2.Pack (Weight Small Capped)

def Fine (n : ℕ) : Prop := step n ≤ 0.00000000001

theorem fine : ∀ᶠ n : ℕ in atTop, Fine n :=
  step_zero.eventually_le_const (by norm_num : (0:ℝ) < 0.00000000001)

structure Leaf (n : ℕ) (xs : List ℕ) (d z : ℝ) : Prop where
  thin : Fine n
  allows : Allows n xs d z
  hn : xs.Nodup
  hx : ∀ i ∈ xs, z ≤ bot n i
  ht : ∀ i ∈ xs, top n i ≤ 1
  hz : 1/100000 ≤ z
  hz' : z ≤ 9/100
  hd : 2*z ≤ d
  hd' : d ≤ 0.583

variable {k n L i p : ℕ} {d z s η : ℝ} {xs : List ℕ}

lemma Leaf.zpos (h : Leaf n xs d z) : 0 < z := by linarith only [h.hz]
lemma Leaf.dpos (h : Leaf n xs d z) : 0 < d := by linarith only [h.hd,h.zpos]

private lemma log_large (h : Site k L) (hη : 0 < η)
    (he : 200000*Real.log 2 / η ≤ Real.log ((2^k:ℕ):ℝ))
    (hp : (L:ℝ)^η < p) : 100000 * Real.log 2 ≤ Real.log p := by
  have ht := (block_half (by have := h.big; omega : 2 ≤ L) h.low hη.le).trans_lt hp
  have hl := Real.log_le_log (by positivity) ht.le
  rw [Real.log_rpow (by positivity)] at hl
  linarith only [hl,(div_le_iff₀ hη).mp he]

private lemma top_log (h : Site k L) (hf : Fine n)
    (hz : 1/100000 ≤ bot n i) (_hu : top n i ≤ 1)
    (he : 1000000*Real.log 2 ≤ Real.log L) (hp : (L:ℝ)^bot n i < p) :
    (0.99999*top n i) * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ) := by
  have hL := h.pos
  have hp' := Real.log_le_log (by positivity) hp.le
  rw [Real.log_rpow (by positivity)] at hp'
  have hl : 0 ≤ Real.log L := Real.log_natCast_nonneg _
  have hi : Real.log (2^k:ℝ) ≤ Real.log 2 + Real.log L := by
    rw [← Real.log_mul (by norm_num) (by exact_mod_cast h.pos.ne')]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h.low)
  have htop := top_nonneg n i
  have hbot : 0.99999*top n i * (1 + 1/1000000) ≤ bot n i := by
    unfold Fine at hf
    unfold bot at hz ⊢
    linarith
  have ht : Real.log (2^k:ℝ) ≤ (1 + 1/1000000) * Real.log L := by
    linarith only [he,hi]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 0.99999*top n i)).trans
    (by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hbot hl).trans hp')

theorem Leaf.frame (a : Leaf n xs d z) (hη : 0 < η) (hz : η ≤ z) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L →
      Frame k n L ⌊(L:ℝ)^d⌋₊ xs (band η z L) := by
  have hd := (floor_power_tendsto a.dpos).eventually_ge_atTop 2
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
    (1000000*Real.log 2)
  filter_upwards [WangS1.Split.rough_cut (half_pos hη),eventually_on_block hd,
    BB.WinBlocks.logs.eventually_ge_atTop (200000*Real.log 2 / η),eventually_on_block hl,
    eventually_gt_atTop 0] with k hr hd' he hl' hk L h
  have hL : 2 ≤ L := by have := h.big; omega
  have h₁ : (1:ℝ) ≤ L := by exact_mod_cast h.pos
  have f := rank_frame (η:=η) hL h.high a.hz' (by linarith only [a.hd'] : d ≤ 1) (hd' L h.low)
  have rough (p : ℕ) (hp : (L:ℝ)^η < p) : p ∉ r3Primes (2^k) := by
    intro ht
    have hx := (block_half hL h.low hη.le).trans_lt hp
    exact (hr.trans_lt hx).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp ht).1)
  refine ⟨f,h.pos,a.hn,?_,?_,?_⟩
  · intro i hi
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (band_mem.mp hp).2.2.2.1.not_ge ((band_mem.mp hq).2.2.2.2.trans
      (Real.rpow_le_rpow_of_exponent_le h₁ (a.hx i hi)))
  · intro p hp
    have hb := (band_mem.mp hp).2.2.2.1
    refine ⟨f.prime _ hp,rough p hb,WangS1.Split.bin_covers hk (f.cap _ hp),?_⟩
    linarith only [WangS1.Split.bin_log hk (f.prime p hp).pos,log_large h hη he hb,
      Real.log_pos (by norm_num : (1:ℝ)<2)]
  · intro i hi p hp
    obtain ⟨hpr,_,_,hb,ht⟩ := band_mem.mp hp
    refine ⟨hpr,rough p ((Real.rpow_le_rpow_of_exponent_le h₁ (hz.trans (a.hx i hi))).trans_lt hb),
      ht.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h.high) (top_nonneg _ _)),?_⟩
    exact top_log h a.thin (a.hz.trans (a.hx i hi)) (a.ht i hi) (hl' L h.low) hb

theorem Leaf.ready (a : Leaf n xs d z) (hη : 0 < η) (hz : η ≤ z) (t : Bool) :
    ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ seed : Weight, Seed η L seed →
      let D := ⌊(L:ℝ)^d⌋₊
      let P := band η z L
      let x := line true k n L D xs P t seed
      let y := line false k n L D xs P t seed
      BB.WinPack.Ready k L J x ∧ Wang2.Pack.Unit L y ∧ Small 1 y ∧
        Capped (2^k) 0.49501 y ∧ Capped (2^k) 0.625 y := by
  let R := ⌈1/(η/2)⌉₊ + xs.length
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,?_⟩
  filter_upwards [a.frame hη hz,hcost,
    suffix_eventually (t:=t) R hη a.zpos a.hd (by norm_num : (0:ℝ)<0.00001)]
    with k hf hc hb L h seed hs D P x y
  have f := hf L h
  have hL : 2 ≤ L := by have := h.big; omega
  have he : (D:ℝ) ≤ (2^k:ℝ)^d := (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^d)).trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h.high) a.dpos.le)
  refine ⟨⟨line_unit f true t hs, line_small f true t hs, line_high f h.high hs a.allows he true t,?_⟩,
    line_unit f false t hs, line_small f false t hs, line_low f h.high hs t,
    line_high f h.high hs a.allows he false t⟩
  obtain ⟨hs₀,hl⟩ := seed_size h.high hs
  refine raw (R:=R) f a.allows ?_ (half_pos hη) (Nat.le_add_right _ _)
    ?_ (by unfold R at hJ; omega) hc seed hs₀ hl
  · intro r hr j hj
    simpa only [show (0.00001:ℝ)/2 = 0.000005 by norm_num] using hb L h.low h.high r hr j hj
  · intro p hp
    simpa using (block_half hL h.low hη.le).trans (band_mem.mp hp).2.2.2.1.le

end Compressed
