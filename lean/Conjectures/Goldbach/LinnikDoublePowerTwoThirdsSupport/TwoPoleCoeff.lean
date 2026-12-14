import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoMaskLemmas
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoWFourier
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoScale
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTilt
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ArcSteps

/- TwoPrimeDiff -/
section

/-! The logarithmic weight on the odd primes may be replaced in mean square
by half of the von Mangoldt function. The small initial range includes 2.
Chebyshev's difference between psi and theta controls the proper prime powers. -/

namespace Lin2
open Finset Filter
open scoped Topology Classical

noncomputable section

def proxy (N n : ℕ) : ℝ :=
  if n ≤ N then ArithmeticFunction.vonMangoldt n / 2 else 0

theorem proxy_small (N : ℕ) : Small N (proxy N) := by
  exact ⟨by simp [proxy], fun n hn => ite_eq_right (not_le.mpr hn)⟩

private theorem prime_point {n N : ℕ} (hn : n ∈ Ioc 0 N)
    (hcut : 2 ≤ (N:ℝ) / Real.log N ^ 4) (hL : 0 < Real.log N) :
    (prime N n - proxy N n)^2 ≤
      (if (n:ℝ) ≤ (N:ℝ) / Real.log N ^ 4 then Real.log N ^ 2 else 0) +
      (if n.Prime then 4 * Real.log (Real.log N) ^ 2 else 0) +
      (if ¬n.Prime then Real.log N * ArithmeticFunction.vonMangoldt n else 0) := by
  obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn₁
  have hlog := Real.log_le_log hn' (Nat.cast_le.mpr hn₂)
  have hΛ := (ArithmeticFunction.vonMangoldt_le_log (n := n)).trans hlog
  have hΛ₀ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  rw [proxy, ite_eq_left hn₂]
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, ite_eq_right (not_not.mpr hp), add_zero,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    by_cases hc : (n:ℝ) ≤ (N:ℝ) / Real.log N ^ 4
    · rw [ite_eq_left hc]
      have h₁ : 0 ≤ prime N n ∧ prime N n ≤ Real.log N / 2 := by
        unfold prime
        split <;> constructor <;> linarith
      have h₂ := Real.log_natCast_nonneg n
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rw [sq_le_sq, abs_of_pos hL, abs_le]
      constructor <;> linarith
    · have hne : n ≠ 2 := by
        intro he
        apply hc
        rw [he,Nat.cast_ofNat]
        exact hcut
      rw [ite_eq_right hc, zero_add, prime, ite_eq_left ⟨hn₂,hp.odd_of_ne_two hne,hp⟩]
      have hN' : 0 < (N:ℝ) := hn'.trans_le (Nat.cast_le.mpr hn₂)
      have hd := Real.log_le_log (div_pos hN' (pow_pos hL 4)) (not_le.mp hc).le
      rw [Real.log_div hN'.ne' (by positivity),Real.log_pow] at hd
      push_cast at hd
      calc
        _ ≤ (2*Real.log (Real.log N))^2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = _ := by ring
  · rw [ite_eq_right hp, ite_eq_left hp, prime, ite_eq_right (fun h => hp h.2.2),
      zero_sub, neg_sq, add_zero]
    refine le_trans ?_ (le_add_of_nonneg_left (by split <;> positivity))
    nlinarith [mul_le_mul_of_nonneg_right hΛ hΛ₀]

private theorem small_count (N : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    (∑ n ∈ Ioc 0 N, if (n:ℝ) ≤ R then Real.log N ^ 2 else 0) ≤ R * Real.log N ^ 2 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsub : ((Ioc 0 N).filter fun n : ℕ => (n:ℝ) ≤ R) ⊆ Ioc 0 ⌊R⌋₊ := by
    intro n hn
    obtain ⟨hn,hR'⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,Nat.le_floor hR'⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [Nat.card_Ioc, Nat.sub_zero]
  exact Nat.floor_le hR

private theorem proxy_sum {N : ℕ} (hN : 0 < N)
    (hcut : 2 ≤ (N:ℝ) / Real.log N ^ 4) (hL : 0 < Real.log N)
    (hπ : (N.primeCounting:ℝ) ≤ (Real.log 4+1)*N/Real.log N) :
    (∑ n ∈ Icc 1 N, (prime N n - proxy N n)^2) ≤
      (N:ℝ) / Real.log N ^ 4 * Real.log N ^ 2 +
      (Real.log 4+1)*N/Real.log N * (4 * Real.log (Real.log N)^2) +
      Real.log N * (2*Real.sqrt N * Real.log N) := by
  have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hSet : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc,mem_Ioc]; omega
  rw [hSet]
  refine (sum_le_sum fun n hn => prime_point hn hcut hL).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  refine add_le_add (add_le_add (small_count N _ (by positivity)) ?_) ?_
  · rw [← sum_filter,sum_const,nsmul_eq_mul,← Nat.primesLE_eq_filter_Ioc_zero,
      Nat.primesLE_card_eq_primeCounting]
    exact mul_le_mul_of_nonneg_right hπ (by positivity)
  · rw [← sum_filter, ← mul_sum]
    have hp := Chebyshev.psi_sub_theta_le h1
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at hp
    exact mul_le_mul_of_nonneg_left hp hL.le

private theorem log_lim (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ => (Real.log x)^k / x^r) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (k:ℝ) hr).tendsto_div_nhds_zero

theorem proxy_diff : Tendsto (fun N => mass N N (fun n => prime N n - proxy N n))
    atTop (𝓝 0) := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp hn
  have hcut : Tendsto (fun N : ℕ => Real.log N ^ 4 / (N:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      (log_lim 4 (by norm_num : (0:ℝ)<1)).comp hn
  have hA : Tendsto (fun N : ℕ => 2 / Real.log N ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hl).const_div_atTop 2
  have hB : Tendsto (fun N : ℕ => 8*(Real.log 4+1) *
      (Real.log (Real.log N)^2 / Real.log N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one,mul_zero] using
      ((log_lim 2 (by norm_num : (0:ℝ)<1)).comp hl).const_mul (8*(Real.log 4+1))
  have hC : Tendsto (fun N : ℕ => 4 * (Real.log N^2 / Real.sqrt N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow,mul_zero] using
      ((log_lim 2 (by norm_num : (0:ℝ)<1/2)).comp hn).const_mul 4
  have hall := (hA.add hB).add hC
  rw [zero_add,zero_add] at hall
  refine squeeze_zero' (Eventually.of_forall ?_) ?_ hall
  · intro N
    unfold mass mean
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  filter_upwards [eventually_gt_atTop (0:ℕ), hl.eventually (eventually_gt_atTop 0),
    hcut.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hn.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))]
    with N hN hL hc hπ
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hN
  change 0 < Real.log N at hL
  rw [Nat.floor_natCast] at hπ
  have hcut' : 2 ≤ (N:ℝ) / Real.log N ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hn').mp hc]
  refine (mul_le_mul_of_nonneg_left (proxy_sum hN hcut' hL hπ)
    (by positivity : 0 ≤ 2 / (N:ℝ))).trans_eq ?_
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hn'
  field_simp
  linear_combination (4 * Real.log N ^ 4) * (Real.sq_sqrt hn'.le)

end
end Lin2

end

/- TwoPoleDefs -/
section

/-! Non-reduced centers of common denominator H*d. The normalized Fourier
coefficient uses the progression model of BlueLinnikSubpowerTripleVariance.ArcSteps.
The radius depends only on d and hence is unchanged by shifts of period 1/H. -/

namespace Lin2.Pole
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

def nums (H d : ℕ) : Finset ℕ := (range (H*d)).filter (fun a => a.Coprime d)

def center (H d a : ℕ) : ℝ := (a:ℝ) / ((H*d:ℕ):ℝ)

def radius (N d : ℕ) : ℝ := 1 / ((d:ℝ)*Real.sqrt N)

def window (N d : ℕ) : Set ℝ := Set.Icc (-radius N d) (radius N d)

def coeff (q : ℕ) (x : ℝ) : ℂ :=
  (q:ℂ)⁻¹ * ∑ n ∈ range q, (model q n:ℂ) * phase ((n:ℝ)*x)

def kernel (N : ℕ) : ℝ → ℂ := sharpSum N (fun _ => 1)

def mult (b : Bool) (L : ℕ) (x : ℝ) : ℂ :=
  if b then tilt (1/50) L x else 1

def ampli (H L : ℕ) (W : ℕ → ℝ) (b : Bool) (d : ℕ) (x : ℝ) : ℂ :=
  mult b L x * ∑ j ∈ range H, wCoeff H W j *
    (z L (x+(j:ℝ)/H) * coeff (H*d) (x+(j:ℝ)/H))

def score (H N : ℕ) (W : ℕ → ℝ) (b : Bool) : ℝ :=
  1/2 * ∑ d ∈ Icc 1 (cutoff N), ∑ a ∈ nums H d,
    ‖ampli H (len N) W b d (center H d a)‖^2

end
end Lin2.Pole

end

/- TwoPoleGammaDefs -/
section

/-! The finite wheel amplitudes obtained after taking the Fourier transform
over the H translations of a primitive frequency. -/

namespace Lin2.Pole
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

def tau (d : ℕ) : ℝ := (ArithmeticFunction.moebius d:ℝ) / (d.totient:ℝ)

variable {H : ℕ} [NeZero H]

def shift (L d a : ℕ) (f : ZMod H → ℂ) (x : ZMod H) : ℂ :=
  (L:ℂ)⁻¹ * ∑ i ∈ Icc 1 L, phase ((jump i:ℝ) * ((a:ℝ)/d)) * f (x - jump i)

def gamma (L : ℕ) (W : ℕ → ℝ) (d a : ℕ) (x : ZMod H) : ℂ :=
  (W x.val:ℂ) * shift L d a (fun y : ZMod H => (model H y.val:ℂ)) x

def out (L : ℕ) (W : ℕ → ℝ) (b : Bool) (d a : ℕ) (x : ZMod H) : ℂ :=
  if b then (1+(1/50:ℂ)) * shift L d a (gamma L W d a) x - (1/50:ℂ) * gamma L W d a x
  else gamma L W d a x

def wheel (H : ℕ) [NeZero H] (N : ℕ) (W : ℕ → ℝ) (b : Bool) : ℝ :=
  1/2 * ∑ d ∈ (Icc 1 (cutoff N)).filter (fun d => d.Coprime H),
    tau d ^ 2 * ∑ a ∈ (range d).filter (fun a => a.Coprime d), (H:ℝ)⁻¹ * ∑ x : ZMod H, ‖out (len N) W b d a x‖^2

end
end Lin2.Pole

end

/- TwoPoleMainDefs -/
section

/-! Energy at one effective denominator, including the factor 1/2. -/

namespace Lin2.Pole
open Finset
noncomputable section

def row (H : ℕ) [NeZero H] (L : ℕ) (W : ℕ → ℝ) (b : Bool) (d : ℕ) : ℝ :=
  1/2 * (tau d ^ 2 * ∑ a ∈ (range d).filter (fun a => a.Coprime d),
    (H:ℝ)⁻¹ * ∑ x : ZMod H, ‖out L W b d a x‖^2)

end
end Lin2.Pole

end

/- TwoPoleCoeff -/
section

/-! Exact Fourier coefficients at unreduced centers. The unit-group averaging
argument adapts Droll et al., goldbach-frontier (Apache-2.0), as in
AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5LocalFourierAuxUnitMean.
The phase conversion follows the #2753 team's BlueLinnikSubpowerTripleVariance.AliasNodes
and the primitive sum is from their ArcSteps. -/

namespace Lin2.Pole
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

def poleTau (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)

theorem phase_rat {q : ℕ} [NeZero q] (a r : ℕ) :
    phase ((r:ℝ)*((a:ℝ)/q)) = ZMod.stdAddChar ((a : ZMod q) * (r : ZMod q)) := by
  rw [show (a : ZMod q) * (r : ZMod q) = (((a : ℤ) * r : ℤ) : ZMod q) by
    push_cast; rfl, ZMod.stdAddChar_coe]
  unfold phase
  push_cast
  congr 1
  ring

private theorem mean_map_surjective {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (F : H → ℂ) :
    (∑ x : G, F (f x)) / (Fintype.card G : ℂ) = (∑ y : H, F y) / (Fintype.card H : ℂ) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  have hH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := H)).ne'
  have hleft (y : H) : (∑ x : G, F (y * f x)) = ∑ x : G, F (f x) := by
    obtain ⟨x₀, rfl⟩ := hf y
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft x₀) (fun x => F (f x))
  have hright (x : G) : (∑ y : H, F (y * f x)) = ∑ y : H, F y :=
    Equiv.sum_comp (Equiv.mulRight (f x)) F
  apply (div_eq_div_iff hG hH).mpr
  calc
    _ = ∑ y : H, ∑ x : G, F (y * f x) := by simp only [hleft, sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ x : G, ∑ y : H, F (y * f x) := sum_comm
    _ = _ := by simp only [hright, sum_const, card_univ, nsmul_eq_mul, mul_comm]

private theorem coeff_units {q : ℕ} [NeZero q] (x : ℝ) :
    coeff q x =
      (∑ u : (ZMod q)ˣ, phase (((u : ZMod q).val : ℝ) * x)) / (q.totient : ℂ) := by
  have hs : (∑ u : (ZMod q)ˣ, phase (((u : ZMod q).val : ℝ) * x)) =
      ∑ n ∈ (range q).filter (fun n => n.Coprime q), phase ((n:ℝ) * x) := by
    refine sum_bij (fun u _ => (u : ZMod q).val)
      (fun u _ => mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩)
      ?_ ?_ (fun _ _ => rfl)
    · intro u _ v _ h
      exact Units.ext (ZMod.val_injective q h)
    · intro n hn
      obtain ⟨hr, hc⟩ := mem_filter.mp hn
      refine ⟨ZMod.unitOfCoprime n hc, mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hr)]
  rw [hs, coeff, sum_filter, mul_sum, sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [model]
  split_ifs
  · have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    push_cast
    field_simp
  · simp

/-- The unit average projects to any quotient modulus supporting the character. -/
theorem coeff_project {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (h : r ∣ q) (a : ℕ) :
    coeff q ((a : ℝ) / r) = coeff r ((a : ℝ) / r) := by
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero r := ⟨hr.ne'⟩
  let F (u : (ZMod r)ˣ) := ZMod.stdAddChar ((a : ZMod r) * (u : ZMod r))
  have hp (u : (ZMod q)ˣ) :
      phase (((u : ZMod q).val : ℝ) * ((a:ℝ)/r)) = F (ZMod.unitsMap h u) := by
    unfold F
    rw [phase_rat, ZMod.unitsMap_val, ZMod.cast_eq_val]
  have hp' (u : (ZMod r)ˣ) :
      phase (((u : ZMod r).val : ℝ) * ((a:ℝ)/r)) = F u := by
    rw [phase_rat, ZMod.natCast_zmod_val]
  rw [coeff_units, coeff_units]
  simp_rw [hp, hp']
  simpa only [ZMod.card_units_eq_totient] using
    mean_map_surjective (ZMod.unitsMap h) (ZMod.unitsMap_surjective h) F

theorem coeff_primitive {d a : ℕ} (hd : 0 < d) (ha : a.Coprime d) :
    coeff d ((a:ℝ)/d) = poleTau d := by
  have hs := GBLin.Arc.model_period_sum d hd a (by simpa using ha)
  rw [Int.cast_natCast] at hs
  rw [coeff, hs, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne')]
  rfl

theorem coeff_center {H d a : ℕ} (hH : 0 < H) (hd : 0 < d) (ha : a.Coprime d) :
    coeff (H*d) (center H d a) = poleTau ((H / a.gcd H) * d) := by
  let g := a.gcd H
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hH
  have hgH : g ∣ H := Nat.gcd_dvd_right _ _
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hu : 0 < H / g := Nat.div_pos (Nat.le_of_dvd hH hgH) hg
  have hp : (a / g).Coprime ((H / g) * d) :=
    (Nat.coprime_div_gcd_div_gcd hg).mul_right
      (ha.coprime_dvd_left (show a / g ∣ a from ⟨g, (Nat.div_mul_cancel hga).symm⟩))
  have hq : (H / g) * d ∣ H*d :=
    Nat.mul_dvd_mul_right (show H / g ∣ H from ⟨g, (Nat.div_mul_cancel hgH).symm⟩) d
  have he : center H d a = ((a / g : ℕ) : ℝ) / (((H / g) * d : ℕ) : ℝ) := by
    have hHr : (H:ℝ) = (H / g : ℕ) * (g:ℝ) := by exact_mod_cast (Nat.div_mul_cancel hgH).symm
    have har : (a:ℝ) = (a / g : ℕ) * (g:ℝ) := by exact_mod_cast (Nat.div_mul_cancel hga).symm
    rw [center, Nat.cast_mul, har, hHr, Nat.cast_mul]
    field_simp
  rw [he, coeff_project (Nat.mul_pos hH hd) (Nat.mul_pos hu hd) hq,
    coeff_primitive (Nat.mul_pos hu hd) hp]

theorem center_add {H d : ℕ} (hH : 0 < H) (hd : 0 < d) (a j : ℕ) :
    center H d a + (j:ℝ)/H = center H d (a + j*d) := by
  unfold center
  push_cast
  field_simp

theorem coeff_le {H d a : ℕ} (hH : 0 < H) (hd : 0 < d) (ha : a ∈ nums H d) (j : ℕ) :
    ‖coeff (H*d) (center H d a+(j:ℝ)/H)‖ ≤ 1 / (d.totient:ℝ) := by
  have hc : (a + j*d).Coprime d := (Nat.coprime_add_mul_right_left _ _ _).mpr
    (mem_filter.mp ha).2
  rw [center_add hH hd, coeff_center hH hd hc, poleTau, norm_div, Complex.norm_natCast]
  let r := H / (a + j*d).gcd H * d
  have hr : 0 < r := Nat.mul_pos (Nat.div_pos
    (Nat.le_of_dvd hH (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hH)) hd
  have hu : ‖(ArithmeticFunction.moebius r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
  have ht : d.totient ≤ r.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hr)
    (Nat.totient_dvd_of_dvd (dvd_mul_left d _))
  exact div_le_div₀ (by norm_num) hu (by exact_mod_cast Nat.totient_pos.mpr hd)
    (by exact_mod_cast ht)

theorem coeff_zero {H d a : ℕ} (hH : 0 < H) (hd : 0 < d) (ha : a.Coprime d)
    (hn : ¬d.Coprime H) : coeff (H*d) (center H d a) = 0 := by
  have hns : ¬Squarefree ((H / a.gcd H) * d) := by
    intro hs
    have hg := ha.coprime_dvd_left (Nat.gcd_dvd_left a H)
    have hu := hg.mul_left (Nat.coprime_of_squarefree_mul hs)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a H)] at hu
    exact hn hu.symm
  rw [coeff_center hH hd ha, poleTau, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns,
    Int.cast_zero, zero_div]

end
end Lin2.Pole

end
