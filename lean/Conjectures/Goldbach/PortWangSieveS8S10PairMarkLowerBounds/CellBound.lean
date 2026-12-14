import Main
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.BBFinal
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.PairComplete
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CanPack
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Scalar
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Point
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.HBFix
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkPrice
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MarkFixPrice
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.CountSaving
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.MassLower

/-!
Adapted from the Goldbach-Proofs contributors' CountPrice and BBFinal in
PortWangSieveSbbSameBandPairLowerPremise, revision
6e19901db9f24497b4ca988433f71cf64c686e4f (Apache-2.0). The logarithmic
comparison follows WeakChenLi2026S2SieveLower.CentralCount, revision
64cc7901a8629e7d3865e45143b165b6924d9e6c, based on logtrusoul's
RoughSemiprimeJointTenth.CentralCount, 535756d182695a46dcc52db63def774131db933d
(Apache-2.0). We choose the tolerance separately for each positive cell.
-/

open Filter Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open BB.Blocks (Site)
open BB.Count (Price volume volume_lower)
open Wang2.Pack (Weight save)
namespace PM.Count

open private Wang2.Layer.tiny_seed_pair from Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates

private lemma three_errors {k N : ℕ} {x : ℝ} (hx : 0 < x) (hN : 2 ≤ N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (ht : 1200000 / x ≤ Real.log N) (ht' : 1 ≤ Real.log N) :
    3 * save (2^k) 4 ≤ 0.00001 * x * base N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp : 0 < Real.log N := by linarith
  have hs : Real.log N ≤ Real.log ((2^k:ℕ):ℝ) := Real.log_le_log hn (Nat.cast_le.mpr hu)
  have hb : ((2^k:ℕ):ℝ) ≤ 2*N := by exact_mod_cast hl
  have ha : 6 ≤ 0.00001 * x * sing N * Real.log N := by
    linarith only [mul_le_mul_of_nonneg_right (sing_lower universal_half N)
      (mul_nonneg hx.le hp.le), (div_le_iff₀ hx).mp ht]
  have he : save (2^k) 2 ≤ 2*N / Real.log N ^ 2 :=
    div_le_div₀ (by positivity) hb (by positivity) (pow_le_pow_left₀ hp.le hs 2)
  have he' : save (2^k) 4 ≤ save (2^k) 2 := BB.Blocks.save_mono (ht'.trans hs) (by decide)
  refine (mul_le_mul_of_nonneg_left (he'.trans he) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [base]
  field_simp
  linarith only [ha]

private lemma main_ratio :
    ∀ᶠ N : ℕ in atTop, densityLimit (9/100) * 0.99995 ≤ densityRatio (9/100) N := by
  have hd : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  exact (densityRatio_tendsto (by norm_num : (0:ℝ) < 9/100) (by norm_num)).eventually_const_le (by linarith)

private lemma fix_ratio : ∀ᶠ N : ℕ in atTop, densityRatio 0.025 N ≤ 100 := by
  apply (densityRatio_tendsto (by norm_num : (0:ℝ) < 0.025) (by norm_num)).eventually_le_const
  have h : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  unfold densityLimit
  rw [div_lt_iff₀ (by norm_num)]
  linarith

private lemma main_price {c : Cell} (hc : c.Valid) {w : ℝ} (hw : 0 < w)
    (hscale : 0 < c.scale) {k N : ℕ} (hN : 2 ≤ N) (hu : N ≤ 2^k)
    (hmass : c.scale ≤ pairMass c N)
    (hratio : densityLimit (9/100) * 0.99995 ≤ densityRatio (9/100) N)
    {η e : ℝ} {a b : Weight} (hη : η ≤ 1/10^10) (hs : SeedPair η e N a b)
    (hraw : w * rosserDensityProduct (band η (9/100) N) ≤
      densityLimit (9/100) * oddTotientMass (c.level N)
        (Wang2.Sort.outer c.pass false k (c.level N) (band η (9/100) N))) :
    0.99995 * (c.scale * w) * base N ≤ (N:ℝ) * Price k (full c η k N b) := by
  have hm : c.scale * w * rosserDensityProduct (primeSet (9/100) N) ≤
      densityLimit (9/100) * Price k (full c η k N b) := by
    rw [price_full hc hN hu hη hs.upper,
      ← density_split (by omega : 1 ≤ N) (by linarith : η ≤ 9/100)]
    have hpos := mul_nonneg hw.le (density_band_nonneg η (9/100) N)
    calc
      _ = rosserDensityProduct (primeSet η N) *
          (c.scale * (w * rosserDensityProduct (band η (9/100) N))) := by ring
      _ ≤ _ := mul_le_mul hs.massV (mul_le_mul hmass hraw hpos (hscale.le.trans hmass))
        (mul_nonneg hscale.le hpos) ((density_nonneg η N).trans hs.massV)
  have hd : 0 < densityLimit (9/100) := by unfold densityLimit; positivity
  apply le_of_mul_le_mul_left _ hd
  have h₁ := mul_le_mul_of_nonneg_right hratio (base_pos universal_half hN).le
  rw [densityRatio_eq hN] at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hscale hw).le,
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)]

private lemma cell_price {c : Cell} (hc : c.Valid) {w : ℝ} (hw : c.RawLower w)
    (hw₀ : 0 < w) (hscale : 0 < c.scale)
    (hmass : ∀ᶠ N : ℕ in atTop, c.scale ≤ pairMass c N)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 0.01) (hes : e ≤ c.scale * w / 10^10) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ {η : ℝ} {a b : Weight}, η ≤ 1/10^10 → SeedPair η e N a b →
        0.9988 * (c.scale * w) * base N + 3 * save (2^k) 4 ≤
          volume N * Price k (full c η k N b) -
            (volume N * Price k (fixFull c η N b) - volume N * Price k (fixFull c η N a)) := by
  have hx := mul_pos hscale hw₀
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv := volume_lower (by norm_num : (0.99895:ℝ) < 999/1000 - 1/100000)
  filter_upwards [hw,price_fix hc,eventually_on_block hmass,eventually_on_block main_ratio,
    eventually_on_block fix_ratio,eventually_on_block (ht.eventually_ge_atTop (1200000/(c.scale*w))),
    eventually_on_block (ht.eventually_ge_atTop 1),eventually_on_block hv] with
    k hraw hfix hm h₁ h₂ hlog hlog' hvol N hN hl hu η a b hη hs
  have hb := base_pos universal_half hN
  have hmain := main_price hc hw₀ hscale hN hu (hm N hl) (h₁ N hl) hη hs (hraw N hN hl hu η hη)
  have hdiff : (N:ℝ) * (Price k (fixFull c η N b) - Price k (fixFull c η N a)) ≤
      0.000001 * (c.scale * w) * base N := by
    have h₅ := mul_le_mul_of_nonneg_right (h₂ N hl) hb.le
    rw [densityRatio_eq hN] at h₅
    have h₆ := mul_le_mul_of_nonneg_left (hfix N hN hl hu hη he he' hs) (Nat.cast_nonneg N)
    linarith only [h₆, mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 100*e),
      mul_le_mul_of_nonneg_right hes hb.le]
  let W := Price k (full c η k N b) -
    (Price k (fixFull c η N b) - Price k (fixFull c η N a))
  have hW : 0.99994 * (c.scale * w) * base N ≤ (N:ℝ) * W := by
    unfold W
    linarith only [hmain,hdiff,mul_pos hx hb]
  have hW₀ : 0 < W := pos_of_mul_pos_right
    ((mul_pos (mul_pos (by norm_num : (0:ℝ) < 0.99994) hx) hb).trans_le hW) (Nat.cast_nonneg _)
  rw [← mul_sub,← mul_sub]
  exact (show _ ≤ 0.99895 * (N:ℝ) * W by
    linarith only [hW,mul_pos hx hb,three_errors hx hN hl hu (hlog N hl) (hlog' N hl)]).trans
      (mul_le_mul_of_nonneg_right (hvol N hl) hW₀.le)

theorem cell_bound {c : Cell} (hc : c.Valid) (hd : CanPack c) {w : ℝ} (hw : c.RawLower w) :
    ∀ᶠ N : ℕ in atTop, Even N → 0.9988 * (c.scale * w) ≤ normal c N := by
  have hscale := Cell.scale_pos hc
  rcases le_or_gt w 0 with hneg | hw₀
  · filter_upwards [eventually_ge_atTop 2] with N hN _
    have hnormal : 0 ≤ normal c N := by
      refine div_nonneg (sum_nonneg fun p _ => ?_) (Wang2.Count.H_pos hN).le
      unfold tally
      split <;> positivity
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos hscale.le hneg)).trans hnormal
  let e := min 0.001 (c.scale * w / 10^10)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he' : e ≤ 0.01 := (min_le_left _ _).trans (by norm_num)
  have hp := cell_price hc hw hw₀ hscale (mass_lower hc) he he' (min_le_right _ _)
  obtain ⟨η,hη,hη',hevent⟩ := Wang2.Layer.tiny_seed_pair he
  apply eventually_of_block
  filter_upwards [normalized_lower hc,hp,total_saving hc hd LFunction_eq_zero_re BB.First.good
    hη hη'.le 4,fix_saving hc LFunction_eq_zero_re η 4,eventually_on_block hevent,
    eventually_on_block (eventually_ge_atTop 8)] with k hn hp' ht hf hs hN N hl hu hE
  have h : Site k N := ⟨hE,hl,hu,hN N hl⟩
  have h2 : 2 ≤ N := (by decide : 2 ≤ 8).trans h.big
  obtain ⟨a,b,hb⟩ := hs N hl
  refine hn N h2 hl hu hη'.le hb _ ?_
  have hm := hp' N h2 hl hu hη'.le hb
  have ht' := (abs_le.mp (ht N h b hb.upper)).1
  have ha' := (abs_le.mp (hf N h a hb.lower)).1
  have hb' := (abs_le.mp (hf N h b hb.upper)).2
  linarith only [hm,ht',ha',hb']

end PM.Count
