import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.SelBound
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArray
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriGeomFreq
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixRange

/- TriDoubleDefs -/
section

/-! The same array estimate as the Goldbach-Proofs BB.Spectrum.DoubleAt
in PortWangSieveSbbSameBandPairLowerPremise.SelBound (Apache-2.0),
with levels up to the full parameter and a smaller test range. -/

open Finset
open scoped ContDiff
open Goldbach.Dyadic2k.HighModulus.BilateralLocal BB.Spectrum
namespace Tri

def DoubleAt (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (r s L : ℕ), Odd r → Odd s → r.Coprime s →
    0 < L → L ≤ H → ((r*s : ℕ) : ℝ) ≤ (H:ℝ) →
    L.Coprime (r*s) → ∀ ε : ℤ, |ε| = 1 → ∀ D M N : ℝ,
    (H:ℝ)^(-(10:ℝ)) ≤ D → D ≤ (H:ℝ)^(δ/40:ℝ) →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 →
    ∀ S T : Finset ℕ, freqBox S M → freqBox T N →
    ∀ (φ : ℝ → ℂ) (R : ℝ), ContDiff ℝ ∞ φ →
    Function.support φ ⊆ Set.Icc (-8:ℝ) 8 → 0 ≤ R →
    (∀ u ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 → ‖iteratedDeriv n φ u‖ ≤ R) →
    ∀ (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ m ∈ S, ∀ n ∈ T, ‖a m n‖ ≤ ‖b m‖) → (∀ m ∈ S, ‖b m‖ ≤ B) →
      ‖∑ m ∈ S, ∑ n ∈ T, a m n * geom r s ε (logTest D φ) m (L*n)‖ ≤
        R * max 1 D⁻¹ * ((H:ℝ)^δ * max ((H:ℝ)^(1/4:ℝ)) (Real.sqrt ((r*s:ℕ):ℝ))) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
          (B + Real.sqrt (N/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S b))

end Tri

end

/- TriDouble -/
section

/-! Extend the two-frequency bound of the Goldbach-Proofs module
PortWangSieveSbbSameBandPairLowerPremise.SelBound (Apache-2.0)
by enlarging its height to the maximum of the height and the squared level. -/

open Filter

namespace Tri

private theorem height_loss {H p δ : ℝ} (hH : 1 ≤ H) (hp : 0 ≤ p)
    (hle : p ≤ H) (hδ : 0 < δ) :
    (max H (p^2))^(1/4 + δ/2 : ℝ) ≤ H^δ * max (H^(1/4:ℝ)) (Real.sqrt p) := by
  have h0 := zero_lt_one.trans_le hH
  have hx : 0 < max H (p^2) := h0.trans_le (le_max_left _ _)
  have hx2 : max H (p^2) ≤ H^2 :=
    max_le (le_self_pow₀ hH (by decide)) (pow_le_pow_left₀ hp hle 2)
  have hQ : (max H (p^2))^(1/4:ℝ) = max (H^(1/4:ℝ)) (Real.sqrt p) := by
    rw [Real.rpow_max h0.le (sq_nonneg _) (by norm_num),
        ← Real.rpow_natCast_mul hp 2, Real.sqrt_eq_rpow,
        show ((2:ℕ):ℝ)*(1/4:ℝ) = 1/2 by norm_num]
  have hE : (max H (p^2))^(δ/2:ℝ) ≤ H^δ := by
    refine (Real.rpow_le_rpow hx.le hx2 (by positivity : (0:ℝ) ≤ δ/2)).trans_eq ?_
    rw [← Real.rpow_natCast_mul h0.le 2, show ((2:ℕ):ℝ) * (δ/2) = δ by push_cast; ring]
  rw [Real.rpow_add hx, mul_comm, hQ]
  exact mul_le_mul_of_nonneg_right hE (by positivity)

theorem double_input (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ H : ℕ in atTop, DoubleAt H δ := by
  obtain ⟨H₀, h⟩ := eventually_atTop.mp (BB.Spectrum.double_input (δ/2) (by positivity))
  filter_upwards [eventually_ge_atTop H₀, eventually_ge_atTop (1:ℕ)] with H h0 hH
  intro r s L hr hs hrs hL hLH hP hcop ε hε D M N hd hd' hu hv S T hS hT
    φ R hφ hsupp hR hdr a b B hB ha hb
  let X := max H ((r*s)^2)
  have hx : H ≤ X := le_max_left _ _
  have hX : (H:ℝ) ≤ (X:ℝ) := Nat.cast_le.mpr hx
  have hp : ((r*s:ℕ):ℝ) ≤ (X:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast (show (r*s)^2 ≤ X from le_max_right _ _))
  have h1 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hdX : (X:ℝ)^(-(10:ℝ)) ≤ D :=
    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le h1) hX (by norm_num)).trans hd
  have hdX' : D ≤ (X:ℝ)^(δ/2/20:ℝ) := by
    rw [show δ/2/20 = δ/40 by ring]
    exact hd'.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hX (by positivity))
  have hn := pow_le_pow_left₀ (Nat.cast_nonneg H) hX 10
  have hh := h X (h0.trans hx) r s L hr hs hrs hL (hLH.trans hx) hp hcop ε hε
    D M N hdX hdX' (hu.trans hn) (hv.trans hn) S T hS hT φ R hφ hsupp hR hdr a b B hB ha hb
  have hc : (X:ℝ)^(1/4 + δ/2:ℝ) ≤
      (H:ℝ)^δ * max ((H:ℝ)^(1/4:ℝ)) (Real.sqrt ((r*s:ℕ):ℝ)) := by
    rw [show X = max H ((r*s)^2) from rfl, Nat.cast_max, Nat.cast_pow]
    exact height_loss h1 (Nat.cast_nonneg _) hP hδ
  refine hh.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity)) (Real.sqrt_nonneg _)) (by positivity)

end Tri

end

/- TriMellinArray -/
section

/-!
Transfer to a separately chosen logarithmic test for each frequency pair.
Adapted from Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise
ProfileArrayDefs and ProfileArray (Apache-2.0). We use the existing Fourier
basis, inversion and summation results but keep the larger level factor.
-/

open private BB.Profile.packet_eq BB.Profile.scaleCharge BB.Profile.sum_bound
  BB.Profile.scaled_coeff BB.Profile.inv_bound
  from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.ProfileArray

open Finset Filter MeasureTheory
open Goldbach.Dyadic2k.HighModulus.BilateralLocal BB.Spectrum BB.Profile
open scoped FourierTransform
noncomputable section
namespace Tri

def ArrayAt (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (r s L : ℕ), Odd r → Odd s → r.Coprime s →
    0 < L → L ≤ H → ((r*s : ℕ) : ℝ) ≤ (H:ℝ) →
    L.Coprime (r*s) → ∀ ε : ℤ, |ε| = 1 → ∀ D M N : ℝ,
    (H:ℝ)^(-(9:ℝ)) ≤ D → D ≤ (H:ℝ)^(δ/160:ℝ) →
    M ≤ (H:ℝ)^10 → N ≤ (H:ℝ)^10 →
    ∀ S T : Finset ℕ, freqBox S M → freqBox T N →
    ∀ (F : ℕ → ℕ → ℝ → ℂ) (R : ℝ), 0 ≤ R →
    (∀ m ∈ S, ∀ n ∈ T, Regular (F m n) R) →
    ∀ (b : ℕ → ℂ) (B : ℝ), 0 ≤ B → (∀ m ∈ S, ‖b m‖ ≤ B) →
      ‖∑ m ∈ S, ∑ n ∈ T, b m * geom r s ε (logTest D (F m n)) m (L*n)‖ ≤
        R * max 1 D⁻¹ * ((H:ℝ)^δ * max ((H:ℝ)^(1/4:ℝ)) (Real.sqrt ((r*s:ℕ):ℝ))) * Real.sqrt (M*N/((r*s:ℕ):ℝ)) *
          (B + Real.sqrt (N/((r*s:ℕ):ℝ)) * Real.sqrt (coeffSq S b))

private def charge (H : ℕ) (δ R D M N P B Y : ℝ) : ℝ :=
  R * max 1 D⁻¹ * ((H:ℝ)^δ * max ((H:ℝ)^(1/4:ℝ)) (Real.sqrt P)) * Real.sqrt (M*N/P) *
    (B + Real.sqrt (N/P) * Real.sqrt Y)

variable {H r s L : ℕ} {D δ R M N B Y C A P : ℝ} {ε i : ℤ} {S T : Finset ℕ}
  {F : ℕ → ℕ → ℝ → ℂ} {b : ℕ → ℂ}

private theorem charge_bound (hH : 0 < (H:ℝ)) (hi : i ∈ shifts) (hd : 0 < D)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hc : 0 < C) (ha : 0 < A) (t : ℝ) :
    let π₀ := R * (C/(1+|t|)^6)
    A * (1+|t|)^4 * max 1 (scaled D i)⁻¹ * ((H:ℝ)^(δ/2) * max ((H:ℝ)^(1/4:ℝ)) (Real.sqrt P)) *
      Real.sqrt (M*N/P) * (B * π₀ + Real.sqrt (N/P) * (Real.sqrt Y * π₀)) ≤
      A * C * Real.exp 60 * charge H (δ/2) R D M N P B Y * decay t := by
  dsimp only
  calc
    _ ≤ A * (1+|t|)^4 * (Real.exp 60 * max 1 D⁻¹) * ((H:ℝ)^(δ/2) * max ((H:ℝ)^(1/4:ℝ)) (Real.sqrt P)) *
        Real.sqrt (M*N/P) * (B * (R * (C/(1+|t|)^6)) +
          Real.sqrt (N/P) * (Real.sqrt Y * (R * (C/(1+|t|)^6)))) := by
      have hu := BB.Profile.inv_bound hi hd
      gcongr
    _ = _ := by
      unfold charge decay
      have h₁ : 0 < 1+|t| := by positivity
      field_simp

private theorem packet_bound (hc : 0 < C) (ha : 0 < A)
    (hf : ∀ m ∈ S, ∀ n ∈ T, ∀ t : ℝ, ‖𝓕 (F m n) t‖ ≤ R * (C/(1+|t|)^6))
    (h : DoubleAt H (δ/2)) (hH : Real.exp 60 ≤ (H:ℝ))
    (hz : Real.exp 60 ≤ (H:ℝ)^(δ/160))
    (hr : Odd r) (hs : Odd s) (hrs : r.Coprime s)
    (hL : 0 < L) (hLH : L ≤ H) (hp : ((r*s:ℕ):ℝ) ≤ (H:ℝ))
    (hg : L.Coprime (r*s)) (he : |ε| = 1)
    (hd : (H:ℝ)^(-(9:ℝ)) ≤ D) (hu : D ≤ (H:ℝ)^(δ/160:ℝ))
    (hm : M ≤ (H:ℝ)^10) (hn : N ≤ (H:ℝ)^10)
    (hS : freqBox S M) (hT : freqBox T N) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (hb : ∀ m ∈ S, ‖b m‖ ≤ B) (hi : i ∈ shifts)
    (t : ℝ) (hc' : ∀ x ∈ Set.Icc (-8:ℝ) 8, ∀ n : ℕ, n ≤ 4 →
      ‖iteratedDeriv n (basis i t) x‖ ≤ A*(1+|t|)^4) :
    ‖packet r s L ε D S T F b i t‖ ≤
      A * C * Real.exp 60 * charge H (δ/2) R D M N ((r*s:ℕ):ℝ) B (coeffSq S b) * decay t := by
  have hh : 0 < (H:ℝ) := (Real.exp_pos _).trans_le hH
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hsc := scale_band (δ:=δ/2) hi hH
    (by rw [show δ/2/80 = δ/160 by ring]; exact hz) hd
    (by rw [show δ/2/80 = δ/160 by ring]; exact hu)
  rw [show δ/2/2/20 = δ/2/40 by ring] at hsc
  let θ := R * (C/(1+|t|)^6)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hf₀ (m : ℕ) (hm' : m ∈ S) (n : ℕ) (hn' : n ∈ T) :
      ‖b m * 𝓕 (F m n) t‖ ≤ ‖b m * (θ:ℂ)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left (hf m hm' n hn' t) (norm_nonneg _)
  have hb₀ (m : ℕ) (hm' : m ∈ S) : ‖b m * (θ:ℂ)‖ ≤ B * θ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_right (hb m hm') hθ
  have hgeo := h r s L hr hs hrs hL hLH hp hg ε he (scaled D i) M N hsc.1 hsc.2 hm hn
    S T hS hT (basis i t) (A*(1+|t|)^4) (basis_smooth i t) (basis_supp i t) (by positivity)
    hc' _ _ _ (mul_nonneg hB hθ) hf₀ hb₀
  rw [BB.Profile.scaled_coeff hθ] at hgeo
  unfold BB.Profile.packet
  simp_rw [← mul_assoc]
  exact hgeo.trans (charge_bound hh hi hD hR hB hc ha t)

private theorem absorb (hH : 0 < (H:ℝ)) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (h : BB.Profile.scaleCharge A C ≤ (H:ℝ)^(δ/2)) :
    BB.Profile.scaleCharge A C * charge H (δ/2) R D M N P B Y ≤
      charge H δ R D M N P B Y := by
  have hq : 0 ≤ charge H (δ/2) R D M N P B Y := by unfold charge; positivity
  apply (mul_le_mul_of_nonneg_right h hq).trans_eq
  unfold charge
  have he : (H:ℝ) ^ (δ/2) * (H:ℝ) ^ (δ/2) = (H:ℝ)^δ := by
    rw [← Real.rpow_add hH, add_halves]
  rw [← he]
  ring

theorem array_input (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ H : ℕ in atTop, ArrayAt H δ := by
  obtain ⟨A,hA,h₁⟩ := basis_bound
  obtain ⟨C,hC,h₂⟩ := fourier_bound
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hl := (tendsto_rpow_atTop (show (0:ℝ) < δ/160 by positivity)).comp ht
  have hk := (tendsto_rpow_atTop (show (0:ℝ) < δ/2 by positivity)).comp ht
  filter_upwards [double_input (δ/2) (by positivity), ht.eventually_ge_atTop (Real.exp 60),
    hl.eventually_ge_atTop (Real.exp 60), hk.eventually_ge_atTop (BB.Profile.scaleCharge A C)]
    with H h hH hz hcost
  intro r s L hr hs hrs hL hLH hp hg ε he D M N hd hu hm hn S T hS hT F R hR hF b B hB hb
  have hh : 0 < (H:ℝ) := (Real.exp_pos _).trans_le hH
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  rw [BB.Profile.packet_eq hr.pos hs.pos hD hF b ε L]
  refine le_trans (BB.Profile.sum_bound (A:=A) (C:=C)
    (Y:=charge H (δ/2) R D M N ((r*s:ℕ):ℝ) B (coeffSq S b)) ?_)
      (absorb hh hR hB hcost)
  intro i hi t
  exact packet_bound hC hA (fun m h₀ n h₀' => h₂ (hF m h₀ n h₀')) h hH hz
    hr hs hrs hL hLH hp hg he hd hu hm hn hS hT hR hB hb hi t (h₁ i hi t)

end Tri
end

end

/- TriMellinMix -/
section

/-!
Changing the modulus variable to the Kuznetsov argument. The frequency
coefficient can depend arbitrarily on both slots. Adapted from
Goldbach-Proofs, PortWangSieveSbbSameBandPairLowerPremise.MixRange
and ProfileBlock (Apache-2.0).
-/

open private BB.First.mix_card
  from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MixRange

open Finset Filter BB.Profile BB.Spectrum
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
noncomputable section
namespace Tri

variable {r s L m n Y : ℕ} {M N C R Z : ℝ} {ε : ℤ} {S T : Finset ℕ}

private def mixed (W V : ℝ → ℂ) (μ : ℕ → ℝ) (M N : ℝ)
    (a : ℕ → ℕ → ℂ) (m n : ℕ) (h : ℝ) : ℂ :=
  let x := logRatio 1 m n M N * Real.exp (-h)
  a m n * (W x * V (μ m / x))

private theorem mixed_regular {W V : ℝ → ℂ} (μ : ℕ → ℝ)
    (hreg : ∀ x t : ℝ, 1/100 ≤ |x| → |x| ≤ 100 →
      Regular (fun h : ℝ => W (x * Real.exp (-h)) * V (t / (x * Real.exp (-h)))) R)
    (hS : freqBox S M) (hT : freqBox T N) {a : ℕ → ℕ → ℂ}
    (ha : ∀ m ∈ S, ∀ n ∈ T, ‖a m n‖ ≤ Z) (hZ : 0 ≤ Z)
    (hm : m ∈ S) (hn : n ∈ T) :
    Regular (mixed W V μ M N a m n) (Z * R) := by
  obtain ⟨hl,hu⟩ := ratio_bounds (by norm_num : |(1:ℤ)| = 1) hS hT hm hn
  have hx := hreg _ (μ m) hl hu
  unfold mixed
  refine ⟨contDiff_const.mul hx.smooth,?_,mul_nonneg hZ hx.nn,?_⟩
  · intro x he
    apply hx.supp
    exact fun h => he ((congrArg (a m n * ·) h).trans (mul_zero _))
  · intro x k hk
    rw [iteratedDeriv_const_mul_field, norm_mul]
    exact mul_le_mul (ha m hm n hn) (hx.bound _ _ hk) (norm_nonneg _) hZ

private theorem mixed_geom {W V : ℝ → ℂ} (hw : ∀ x, W x ≠ 0 → x ≤ 4)
    (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    (hm : 0 < m) (hn : 0 < n) (hM : 0 < M) (hN : 0 < N)
    (hC : 0 < C) (hY : 4*C ≤ (s:ℝ)*Y) (a : ℕ → ℕ → ℂ) (μ : ℕ → ℝ) (ε : ℤ) :
    a m n * (∑ c ∈ Icc 1 Y, W (((s*c:ℕ):ℝ)/C) * V (μ m / (((s*c:ℕ):ℝ)/C)) *
      geomTerm r s c ε (fun _ => 1) m (L*n)) =
    geom r s ε (logTest (mixD M N C L r) (mixed W V μ M N a m n)) m (L*n) := by
  let Φ := logTest (mixD M N C L r) (mixed W V μ M N a m n)
  have he : scaleD r s L M N (C/s) = mixD M N C L r := by
    rw [scaleD,mixD,mul_div_cancel₀ _ (by positivity)]
  have ht (c : ℕ) (hc : 0 < c) :
      geomTerm r s c ε Φ m (L*n) =
        a m n * (W (((s*c:ℕ):ℝ)/C) * V (μ m / (((s*c:ℕ):ℝ)/C)) *
          geomTerm r s c ε (fun _ => 1) m (L*n)) := by
    have hv := ratio_exp hr hs hL hm hn hM hN
      (show 0 < C/(s:ℝ) by positivity) hc 1
    rw [Int.cast_one, one_mul, div_div_eq_mul_div, mul_comm (c:ℝ), ← Nat.cast_mul, he] at hv
    rw [geomTerm_split]
    unfold Φ logTest
    rw [ite_eq_left (show 0 < argument r s c m (L*n) by unfold argument; positivity)]
    dsimp only [mixed]
    rw [hv, mul_assoc]
  have hout (c : ℕ) (hc : c ∉ Icc 1 Y) : geomTerm r s c ε Φ m (L*n) = 0 := by
    rcases c.eq_zero_or_pos with rfl|hc'
    · simp [geomTerm]
    have hcy : Y < c := by simp only [mem_Icc] at hc; omega
    have hz : W (((s*c:ℕ):ℝ)/C) = 0 := by
      by_contra h
      have hle := (div_le_iff₀ hC).mp (hw _ h)
      rw [Nat.cast_mul] at hle
      exact (hY.trans_lt (mul_lt_mul_of_pos_left (by exact_mod_cast hcy)
        (by positivity))).not_ge hle
    rw [ht _ hc', hz, zero_mul, zero_mul, mul_zero]
  rw [geom, tsum_eq_sum hout, mul_sum]
  exact sum_congr rfl fun c hc => (ht c (mem_Icc.mp hc).1).symm

theorem mellin_input (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ H : ℕ in atTop, MellinAt H δ := by
  filter_upwards [array_input δ hδ] with H harr
  intro r s L hr hs hrs hL hLH hp hc ε he M N C hC hd hu hM hN S T hS hT W V R hw hR
    hreg a Z hZ ha μ Y hY
  have hm : 0 < M := by linarith [hS.1]
  have hn : 0 < N := by linarith [hT.1]
  have heq : (∑ m ∈ S, ∑ n ∈ T, a m n *
      ∑ c ∈ Icc 1 Y, W (((s*c:ℕ):ℝ)/C) * V (μ m / (((s*c:ℕ):ℝ)/C)) *
        geomTerm r s c ε (fun _ => 1) m (L*n)) =
      ∑ m ∈ S, ∑ n ∈ T, (1:ℂ) *
        geom r s ε (logTest (mixD M N C L r) (mixed W V μ M N a m n)) m (L*n) := by
    refine sum_congr rfl fun m h₁ => sum_congr rfl fun n h₂ => ?_
    rw [one_mul]
    exact mixed_geom hw hr.pos hs.pos hL (by exact_mod_cast hm.trans (hS.2 m h₁).1)
      (by exact_mod_cast hn.trans (hT.2 n h₂).1) hm hn hC hY a μ ε
  have h := harr r s L hr hs hrs hL hLH hp hc ε he _ M N hd hu hM hN S T hS hT
    (mixed W V μ M N a) _ (mul_nonneg hZ hR)
    (fun _ hm _ hn => mixed_regular μ hreg hS hT ha hZ hm hn)
    (fun _ => 1) 1 zero_le_one (by simp)
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans ?_
  unfold mixCost
  rw [Nat.cast_mul]
  refine le_trans (b:=Real.sqrt r * (Z * R * max 1 (mixD M N C L r)⁻¹ *
    ((H:ℝ)^δ * max ((H:ℝ)^(1/4:ℝ)) (Real.sqrt ((r:ℝ)*s))) * Real.sqrt (M*N/((r:ℝ)*s)) *
    (1 + Real.sqrt (N/((r:ℝ)*s)) * Real.sqrt (2*M)))) ?_ (by exact le_of_eq (by ring))
  gcongr
  exact BB.First.mix_card hS

end Tri
end

end
