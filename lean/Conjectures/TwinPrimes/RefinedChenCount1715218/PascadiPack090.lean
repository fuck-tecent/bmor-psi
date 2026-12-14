import Conjectures.TwinPrimes.RefinedChenCount1715218.PoissonPack085
import Conjectures.TwinPrimes.RefinedChenCount1715218.VariancePack086
import Conjectures.TwinPrimes.RefinedChenCount1715218.GeometryPack059
import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack060
import Conjectures.TwinPrimes.RefinedChenCount1715218.VariancePack089
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

open Finset Filter Real ChenSwitch TwinSwitch.RChenDisp TwinSwitch.RChenETwo Chen1715.High
open Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Chen1715.Pascadi

noncomputable section

theorem merged_swap (R S : ℕ) (b c : ℕ → ℂ) :
    Geometry.merged R S b c = splitWeight S R (fun s r => c s*b r) := by
  funext n
  unfold Geometry.merged splitWeight
  rw [sum_comm]
  simp only [mul_comm]

 
theorem eventually_pascadi_physical (P A J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ {M N Q R S K : ℕ} {q r s u : ℝ}
      {B F : ℕ → ℝ} {b c : ℕ → ℂ},
      Geometry.Physical H M N Q R S → R4Physical H P M N B F →
      log N/log H ≤ 44/100 → ChenTriangle.TripleShape (1/10^8) (log N/log H) q s r →
      (Q:ℝ) ≤ (H:ℝ)^q → (R:ℝ) ≤ (H:ℝ)^r → (S:ℝ) ≤ (H:ℝ)^s →
      (∀ n, ‖b n‖ ≤ (n.divisors.card:ℝ)^J) →
      (∀ n, ‖c n‖ ≤ (n.divisors.card:ℝ)^J) →
      (∀ n, ¬Odd n → b n = 0) → (∀ n, ¬Odd n → c n = 0) →
      ColumnWeight H R S (2*J+1) u (Geometry.merged R S b c) →
      ShortWeight H N K F →
      (∑ e ∈ aux 1, ‖weightedPairs N Q (bulkT R S) (Geometry.merged R S b c) F e (pairCount M) -
        weightedPairs N Q (bulkT R S) (Geometry.merged R S b c) F e
          (fun q t u _ _ => jointZero M q t u)‖) ≤ 2*((M:ℝ)*N^2/(Q*log H^A)) := by
  let μ : ℝ := 1/10^8
  let δ : ℝ := μ/200
  have hμ : 0 < μ := by norm_num [μ]
  have hδ : 0 < δ := by positivity
  obtain ⟨C,hC,hSpec⟩ := eventually_pascadi_goodPairs P (J+4)
  filter_upwards [eventually_gt_atTop (1:ℕ), variance_cut_pairs A (2*J+1) hδ,
    tendsto_natCast_atTop_atTop.eventually hSpec,
    tendsto_natCast_atTop_atTop.eventually (eventually_base_div_large hμ),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_power_log_le C 0 (A:ℝ) (show 0 < μ/80 by positivity))]
    with H hH hVar hSpec hLarge hPower
  intro M N Q R S K q r s u B F b c hp hR4 ht hShape hQ hR hS hb hc hob hoc hcol hF
  let x : ℝ := H
  let τ := log N/log H
  let X := baseModulus Q R S/(M:ℝ)
  let L := ⌊x^δ*baseModulus Q R S/(M:ℝ)⌋₊
  let j := Nat.log 2 L+1
  let Z : ℕ := 2^j
  have hx : 1 < x := by change (1:ℝ) < H; exact_mod_cast hH
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < log x := log_pos hx
  have hN : x^τ = N := by
    rw [rpow_def_of_pos hx₀, mul_comm]
    dsimp [τ,x]
    rw [div_mul_cancel₀ _ hlog.ne',exp_log (by exact_mod_cast hp.nPos)]
  have hTlo : 28/100 ≤ τ := by
    have hh : (333:ℝ)/1000 ≤ τ := hR4.exponent.1
    linarith only [hh]
  have hNlo : x^τ/2 ≤ N := by rw [hN]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hNhi : (N:ℝ) ≤ 2*x^τ := by rw [hN]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hQ₂ : (Q:ℝ) ≤ 2*x^q := hQ.trans (by linarith only [rpow_nonneg hx₀.le q])
  have hR₂ : (R:ℝ) ≤ 2*x^r := hR.trans (by linarith only [rpow_nonneg hx₀.le r])
  have hS₂ : (S:ℝ) ≤ 2*x^s := hS.trans (by linarith only [rpow_nonneg hx₀.le s])
  have hNM : (N:ℝ)*M ≤ x := by
    change (N:ℝ)*M ≤ H
    exact_mod_cast (Nat.mul_comm N M ▸ hR4.upper)
  have hNMlo : x/(log x)^P ≤ 4*(N:ℝ)*M := by
    apply (div_le_iff₀ (pow_pos hlog P)).mpr
    exact hR4.lower.trans_eq (by ring)
  have hHigh : x^(1/2-μ/10000) ≤ 8*(Q:ℝ)*R*S := by
    refine (rpow_le_rpow_of_exponent_le hx.le (show 1/2-μ/10000 ≤ 1/2-1/10^14 by
      norm_num [μ])).trans ?_
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hp.high
  have hHigh' : x^(1/2-μ/10000) ≤ 8*(Q:ℝ)*S*R := hHigh.trans_eq (by ring)
  have hX : 1 ≤ X := hLarge hShape.short hNlo hQ₂ hp.mPos hp.nPos hp.qPos hNM hHigh
  obtain ⟨_,hZ,hZlo,hZhi⟩ := pascadi_cutoff_choice hx.le hδ.le hX
  have hSwap : baseModulus Q S R = baseModulus Q R S := by unfold baseModulus; ring
  have hShort (i : ℕ) (hi : i ∈ Icc N (2*N)) :
      ‖shortWeight N F i‖ ≤ (log x)^4*(i.divisors.card:ℝ)^(J+4) := by
    by_cases hi' : i ∈ Ioc N (2*N)
    · have hip : i ≠ 0 := by have := (mem_Ioc.mp hi').1; omega
      have hdiv : (1:ℝ) ≤ i.divisors.card := by
        exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hip⟩⟩)
      rw [shortWeight,ite_eq_left hi',Complex.norm_real,Real.norm_eq_abs]
      refine (hF.size i hi').trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hdiv (by omega)) (by positivity)
    · simp [shortWeight,hi']
      positivity
  have hBoth (W : ℕ) (hW : 1 ≤ W) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ (n.divisors.card:ℝ)^J) :
      ∀ n ∈ Icc W (2*W), ‖f n‖ ≤ (n.divisors.card:ℝ)^(J+4) := by
    intro n hn
    have hp : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    have hdiv : (1:ℝ) ≤ n.divisors.card := by
      exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hp⟩⟩)
    exact (hf n).trans (pow_le_pow_right₀ hdiv (by omega))
  have hZhi' : (2:ℝ)^j ≤ 2*x^δ*baseModulus Q S R/M := by
    rw [hSwap]
    exact hZhi
  have hβ := hSpec (j := j) hTlo ht hShape hNlo hNhi hNMlo hNM hQ₂ hS₂ hR₂ hHigh'
    (by have := hR4.short; have := hR4.order; omega)
    (by have := hR4.short; omega) hp.qPos hp.sPos hp.rPos hZhi'
    hShort (hBoth S hp.sPos c hc) (hBoth R hp.rPos b hb) hoc hob
  have hPower' : C*x^(-(μ/80)) ≤ (log x)^(-(A:ℝ)) := by simpa [x] using hPower
  have hβ' :
      ‖rawCut (shortWeight N F) (Geometry.merged R S b c) M N Q R S
          (freqs (2*Z)) (cutoffWeight Z)‖ ≤ (N:ℝ)^2/(Q*log H^A) := by
    have hRawSwap :
      rawCut (shortWeight N F) (splitWeight S R (fun s r => c s*b r)) M N Q S R
          (freqs (2*Z)) (cutoffWeight Z) =
        rawCut (shortWeight N F) (Geometry.merged R S b c) M N Q R S
          (freqs (2*Z)) (cutoffWeight Z) := by
      rw [merged_swap R S b c]
      simp only [rawCut,pairSum,bulkT,mul_comm S R]
    rw [← hRawSwap]
    refine hβ.trans ?_
    rw [mul_comm C, mul_assoc]
    calc
      _ ≤ ((N:ℝ)^2/Q)*(log x)^(-(A:ℝ)) :=
        mul_le_mul_of_nonneg_left hPower' (by positivity)
      _ = _ := by rw [rpow_neg hlog.le,rpow_natCast,← div_eq_mul_inv,div_div]
  exact hVar hp hZ hZlo hcol hF hβ'

theorem eventually_pascadi_dyadic_pairs (P A J K : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ {M N i j k : ℕ} {q r s u : ℝ}
      {B F : ℕ → ℝ} {b c : ℕ → ℂ},
      Geometry.Physical H M N (2^i) (2^j) (2^k) → R4Physical H P M N B F →
      log N/log H ≤ 44/100 → s = 0 → ChenTriangle.TripleShape (1/10^8) (log N/log H) q s r →
      ((2^i:ℕ):ℝ) ≤ (H:ℝ)^q → ((2^j:ℕ):ℝ) ≤ (H:ℝ)^r → ((2^k:ℕ):ℝ) ≤ (H:ℝ)^s →
      (∀ n, ‖b n‖ ≤ (n.divisors.card:ℝ)^J) →
      (∀ n, ‖c n‖ ≤ (n.divisors.card:ℝ)^J) →
      (∀ n, b n ≠ 0 → dyadCut (Weight.cutoff H r) j n) →
      (∀ n, c n ≠ 0 → dyadCut (Weight.cutoff H s) k n) →
      ColumnWeight H (2^j) (2^k) (2*J+1) u (Geometry.merged (2^j) (2^k) b c) →
      (∑ e ∈ aux 1, ‖weightedPairs N (2^i) (bulkT (2^j) (2^k))
          (Geometry.merged (2^j) (2^k) b c) F e (pairCount M) -
        weightedPairs N (2^i) (bulkT (2^j) (2^k)) (Geometry.merged (2^j) (2^k) b c) F e
          (fun q t u _ _ => jointZero M q t u)‖) ≤ 2*((M:ℝ)*N^2/((2^i:ℕ)*log H^A)) := by
  filter_upwards [eventually_pascadi_physical P A J, eventually_shortWeight_of_physical K] with H hh hf
  intro M N i j k q r s u B F b c hp hR4 ht _hs hShape hQ hR hS hb hc hb' hc' hcol
  exact hh hp hR4 ht hShape hQ hR hS hb hc
    (fun n hn => not_not.mp fun h => hn (hb' n h).2.2)
    (fun n hn => not_not.mp fun h => hn (hc' n h).2.2) hcol (hf P M N B F hR4)

theorem eventually_pascadi_variance (P A J : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
      ∀ {M N i j k : ℕ} {q r s : ℝ} {B F : ℕ → ℝ} {b c : ℕ → ℂ},
      Geometry.Physical H M N (2^i) (2^j) (2^k) → R4Physical H P M N B F →
      log N/log H ≤ 44/100 → s = 0 → ChenTriangle.TripleShape (1/10^8) (log N/log H) q s r →
      ((2^i:ℕ):ℝ) ≤ (H:ℝ)^q → ((2^j:ℕ):ℝ) ≤ (H:ℝ)^r → ((2^k:ℕ):ℝ) ≤ (H:ℝ)^s →
      (∀ n, ‖b n‖ ≤ (n.divisors.card:ℝ)^J) →
      (∀ n, ‖c n‖ ≤ (n.divisors.card:ℝ)^J) →
      (∀ n, b n ≠ 0 → dyadCut (Weight.cutoff H r) j n) →
      (∀ n, c n ≠ 0 → dyadCut (Weight.cutoff H s) k n) →
      ColumnWeight H (2^j) (2^k) (2*J+1) u (Geometry.merged (2^j) (2^k) b c) →
      R4BDHAt H N 12 1 (A+1+2*2^(2*J+1)+1) (1/(2*10^7):ℝ) (fun n => (F n:ℂ)) →
      (∑ e ∈ aux 1, smoothVariance M N (2^i) (bulkT (2^j) (2^k))
        (Geometry.merged (2^j) (2^k) b c) F e) ≤ (M:ℝ)*N^2/((2^i:ℕ)*log H^A) := by
  obtain ⟨K₀,hVar⟩ := variance_of_pairs A (2*J+1) hu
  refine ⟨K₀,?_⟩
  intro K hK
  filter_upwards [hVar K hK, eventually_pascadi_dyadic_pairs P (A+1) J K,
    eventually_shortWeight_of_physical K] with H hVar hPairs hShort
  intro M N i j k q r s B F b c hp hR4 ht h₀ hShape hQ hR hS hb hc hb' hc' hcol hBD
  have hH : (1:ℝ) ≤ H := by exact_mod_cast hp.mPos.trans hp.mLe
  have h₁ : ((1:ℕ):ℝ) ≤ (H:ℝ)^(1/10^9:ℝ) := by
    simpa only [Nat.cast_one] using one_le_rpow hH (by norm_num : (0:ℝ) ≤ 1/10^9)
  exact hVar M N (2^i) (2^j) (2^k) 1 hp hR4.upper (by decide) h₁
    _ F hcol (hShort P M N B F hR4) hBD
    (hPairs hp hR4 ht h₀ hShape hQ hR hS hb hc hb' hc' hcol)

end
end Chen1715.Pascadi
