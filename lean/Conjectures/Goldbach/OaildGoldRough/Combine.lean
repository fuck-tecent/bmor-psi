import Conjectures.Goldbach.OaildGoldRough.Mass
import Conjectures.Goldbach.OaildGoldRough.Distribution
import Conjectures.Goldbach.OaildGoldRough.FI.UpperBlock

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, FouvryIwaniec1983GoldbachUpperBound34over9
and logtrusoul's Dyadic2kLitHighModulusGhClosure and Dyadic2kLitRiNarrowStripSieve.
The residue is L and the summation endpoint may be smaller. -/

noncomputable section
namespace OaildInterior
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

open Dyadic2k.RI
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open private FIGold.upper_divisorSum from Conjectures.Goldbach.OaildGoldRough.FI.UpperCount

def total (E H : ℕ) (w : ArithmeticFunction ℝ) :=
  ∑ n ∈ Ico 1 E with Odd n, vonMangoldt n * divisorSum w (H - n)

theorem expand (E H T : ℕ) (hle : E ≤ H) (w : ArithmeticFunction ℝ)
    (hsupp : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ T) :
    total E H w = (E : ℝ) * oddTotientMass T w +
      (∑ d ∈ oddModuli T, w d *
        ((∑ n ∈ Ico 1 E with Odd n ∧ n % d = H % d, vonMangoldt n) - (E : ℝ) / d.totient)) := by
  calc
    _ = ∑ n ∈ Ico 1 E with Odd n, ∑ d ∈ oddModuli T,
          w d * (if n % d = H % d then vonMangoldt n else 0) := by
      apply sum_congr rfl
      intro n hn
      rw [FIGold.upper_divisorSum w hsupp ((mem_Ico.mp (mem_filter.mp hn).1).2.trans_le hle), mul_comm, sum_filter, sum_mul]
      apply sum_congr rfl
      intro d _
      split <;> simp
    _ = ∑ d ∈ oddModuli T, w d *
          (∑ n ∈ Ico 1 E with Odd n ∧ n % d = H % d, vonMangoldt n) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← mul_sum, ← sum_filter, filter_filter]
    _ = _ := by
      unfold oddTotientMass
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      ring

private theorem split_error (E k H : ℕ) (w : ArithmeticFunction ℝ)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime H d) :
    weightedError (oddModuli (upperT k)) w (err E H) =
      weightedError (smallMods k H) w (err E H) +
      weightedError (largeMods k H) w (err E H) := by
  have hlow : lowCutoff k ≤ upperT k := by
    apply Nat.floor_mono
    apply Real.rpow_le_rpow_of_exponent_le _ (by norm_num)
    exact_mod_cast (show 1 ≤ (2 : ℕ) ^ k from one_le_pow₀ (by decide))
  have hh (d : ℕ) : d ∈ largeMods k H ↔
      (lowCutoff k < d ∧ d ≤ upperT k) ∧ Odd d ∧ Nat.Coprime H d := by
    simp only [largeMods, Goldbach.Dyadic2k.HighModulus.highModuli, oddInterval, lowCutoff, upperT, dyadicFloorPower,
      mem_filter, mem_Ioc, and_assoc]
  have hl (d : ℕ) : d ∈ smallMods k H ↔
      (0 < d ∧ d ≤ lowCutoff k) ∧ Odd d ∧ Nat.Coprime H d := by
    simp only [smallMods, mem_filter, mem_Ioc, and_assoc]
  have hdis : Disjoint (smallMods k H) (largeMods k H) := by
    exact disjoint_left.mpr (fun d hd hd' => (not_lt_of_ge ((hl d).mp hd).1.2) ((hh d).mp hd').1.1)
  have hun (d : ℕ) : d ∈ smallMods k H ∪ largeMods k H ↔
      d ∈ oddModuli (upperT k) ∧ Nat.Coprime H d := by
    rw [mem_union, hl, hh, oddModuli, mem_filter, mem_Icc]
    constructor
    · rintro (⟨⟨hd0, hd⟩, ho, hcop⟩ | ⟨⟨hd0, hd⟩, ho, hcop⟩)
      · exact ⟨⟨⟨hd0, hd.trans hlow⟩, ho⟩, hcop⟩
      · exact ⟨⟨⟨by omega, hd⟩, ho⟩, hcop⟩
    · rintro ⟨⟨⟨hd0, hd⟩, ho⟩, hcop⟩
      rcases le_or_gt d (lowCutoff k) with h|h
      · exact Or.inl ⟨⟨hd0, h⟩, ho, hcop⟩
      · exact Or.inr ⟨⟨h, hd⟩, ho, hcop⟩
  unfold weightedError
  rw [← sum_union hdis]
  symm
  refine sum_subset (fun d hd => ((hun d).mp hd).1) ?_
  intro d hd hnot
  have hw : w d = 0 := by
    by_contra hne
    exact hnot ((hun d).mpr ⟨hd, hc d hne⟩)
  rw [hw, zero_mul]


theorem edge_estimate (e : Edge) (hc : APCommon) (hg : Goldbach.Dyadic2k.HighModulus.DirichletGRH) (J : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, Even H →
      let k := Nat.clog 2 H
      ∀ w : ArithmeticFunction ℝ,
      (∀ d, w d ≠ 0 → Odd d ∧ d ≤ upperT k) →
      (∀ d, w d ≠ 0 → Nat.Coprime H d) →
      (∀ d, |w d| ≤ (J+1:ℝ)*(d.divisors.card:ℝ)^J) → APSplit J k w →
      |total (e.atN H) H w - (e.atN H:ℝ) * oddTotientMass (upperT k) w| ≤
        4 * δ * ((H:ℝ) / Real.log H) := by
  filter_upwards [upper_clog_tendsto.eventually (low_bound e hg J δ hδ),
    upper_clog_tendsto.eventually (high_bound e hc hg J δ hδ),eventually_gt_atTop 1]
    with H hlo hhi hH he
  let k := Nat.clog 2 H
  intro k' w hs hp hb hsplit
  obtain ⟨h1,h2⟩ := upper_clog_bounds hH
  have hl := hlo H he h1 h2 w (fun d _ => hb d)
  have hu := hhi H he h1 h2 w ⟨fun d _ => hb d,hsplit⟩
  have eq : total (e.atN H) H w = (e.atN H:ℝ) * oddTotientMass (upperT k) w +
      weightedError (oddModuli (upperT k)) w (err (e.atN H) H) :=
    expand _ _ _ (e.le H) w hs
  rw [eq,split_error _ _ _ w hp]
  change |(e.atN H:ℝ) * oddTotientMass (upperT k) w + _ -
    (e.atN H:ℝ) * oddTotientMass (upperT k) w| ≤ _
  rw [add_sub_cancel_left]
  exact (abs_add_le _ _).trans ((add_le_add hl hu).trans (by
    have := mul_le_mul_of_nonneg_left (upper_scale_le hH h1 h2) hδ.le
    linarith only [this]))

lemma arithmetic {x l y z a b c m : ℝ} (hx : 0 < x) (hl : 0 < l) (hc : 0 < c)
    (hy : x ≤ 10 * (z-y)) (hm : c ≤ l*m)
    (ha : |a - y*m| ≤ 4 * (c/200) * (x/l))
    (hb : |b - z*m| ≤ 4 * (c/200) * (x/l)) :
    c/200 * x/l < b - a := by
  have hm' : c/l ≤ m := (div_le_iff₀' hl).mpr hm
  have ht := mul_le_mul (show x/10 ≤ z-y by linarith) hm' (by positivity) (by linarith)
  have hpos : 0 < c*x/l := by positivity
  simp only [div_eq_mul_inv] at ht hpos ha hb ⊢
  linarith only [ht,hpos,(abs_le.mp ha).2,(abs_le.mp hb).1]

def window (H : ℕ) := (Ico (leftEnd.atN H) (rightEnd.atN H)).filter Odd

lemma window_eq {H : ℕ} (hH : 32 ≤ H) (w : ArithmeticFunction ℝ) :
    (∑ n ∈ window H, vonMangoldt n * divisorSum w (H-n)) =
      total (rightEnd.atN H) H w - total (leftEnd.atN H) H w := by
  let A := (Ico 1 (leftEnd.atN H)).filter Odd
  let B := (Ico 1 (rightEnd.atN H)).filter Odd
  have hsub : A ⊆ B :=
    filter_subset_filter _ (Ico_subset_Ico_right (by simp only [leftEnd,rightEnd];omega))
  have heq : window H = B \ A := by
    ext n
    by_cases ho : Odd n <;> simp [window,A,B,leftEnd,rightEnd,ho]; omega
  rw [heq, eq_sub_iff_add_eq]
  exact sum_sdiff hsub (f := fun n => vonMangoldt n * divisorSum w (H-n))

theorem heavy (hc : APCommon) (hg : Goldbach.Dyadic2k.HighModulus.DirichletGRH) :
    ∀ᶠ H : ℕ in atTop, Even H → ∃ (η : ℝ) (w : ArithmeticFunction ℝ),
      (∀ m : ℕ, m ≠ 0 → divisorSum w m ≤ sieveSetIndicator (upperP η H ∪ upperQ η H) m) ∧
      Chebyshev.psi H - Chebyshev.theta H <
        ∑ n ∈ window H, vonMangoldt n * divisorSum w (H-n) := by
  obtain ⟨e,he,hgap⟩ := margin
  obtain ⟨η,hη,hη',hseed⟩ := seeds e he
  obtain ⟨J,hJ,hsplit⟩ := splittings e hη hη'
  let c := mainConst * (gain / 2)
  have hc' : 0 < c := mul_pos mainConst_pos (half_pos gain_pos)
  have hδ : 0 < c / 200 := by positivity
  filter_upwards [hseed,upper_clog_tendsto.eventually hsplit,
    edge_estimate leftEnd hc hg J hδ, edge_estimate rightEnd hc hg J hδ,
    mass hη' hgap,cut,upperZ_lt_D,
    (upper_floor_tendsto (by norm_num : (0:ℝ) < 5299/10000)).eventually_gt_atTop 1,
    GoldbachRoughFifth.eventually_bvPrimePower_cost 1 _ hδ, eventually_ge_atTop 32]
    with H hse hs hl hr hm hcut hz hd hpp hH heven
  obtain ⟨l,u,hlu⟩ := hse
  have h2 : 1 < H := by omega
  obtain ⟨h1,h2'⟩ := upper_clog_bounds h2
  have hlevel := upper_level h2.le h2'
  have hsplit' := hs H heven h1 h2' l u hlu hcut.2.2
  let w := wt η H l u
  have ha := hl heven w (supported hlu hlevel) (cop hlu) (coeff hlu hJ) hsplit'
  have hb := hr heven w (supported hlu hlevel) (cop hlu) (coeff hlu hJ) hsplit'
  refine ⟨η,w,fun _ h => point hlu hd hz h,?_⟩
  rw [window_eq hH]
  have hx : (1:ℝ) < H := by exact_mod_cast h2
  have hp := hpp 1 (by rw [Nat.cast_one];exact Real.one_le_rpow hx.le (by norm_num))
  rw [Nat.cast_one,one_mul,Real.rpow_one] at hp
  have hy : (H:ℝ) ≤ 10 * ((rightEnd.atN H:ℝ) - leftEnd.atN H) := by
    have h : H + 10 * leftEnd.atN H ≤ 10 * rightEnd.atN H := by
      simp only [leftEnd,rightEnd]
      omega
    have h' : (H:ℝ) + 10 * leftEnd.atN H ≤ 10 * (rightEnd.atN H:ℝ) := by exact_mod_cast h
    linarith
  exact hp.trans_lt (arithmetic (zero_lt_one.trans hx) (Real.log_pos hx) hc' hy
    (hm l u hlu _ hlevel) ha hb)

end OaildInterior
