import Conjectures.TwinPrimes.CofactorTwoLinearSieve
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale
import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack018
import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack006
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartTailCofactor

open Finset Filter Real
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337

namespace Chen1715.Tail

private theorem endpoint_scales :
    ∀ᶠ n : ℕ in atTop, ∃ y : ℕ, 2≤y ∧ y ≤ n ∧
       Real.log (n:ℝ) ≤ 18*Real.log ((y:ℝ)+1) ∧
       (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 + 2*(y:ℝ)) * (Real.log n)^2 ≤ 18*n := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [TwinSwitch.RChenDisp.log_le_power 6 (1/9) (by norm_num),
    hlog.eventually_ge_atTop (1:ℝ), eventually_ge_atTop (2^18:ℕ)] with n hlogp hl hn
  change 1 ≤ Real.log (n:ℝ) at hl
  have hn₂ : (2:ℝ)^18 ≤ n := by exact_mod_cast hn
  have hn₁ : 1 ≤ (n:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by positivity
  let u := (n:ℝ)^(1/18:ℝ)
  let y := ⌊u⌋₊
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu18 : u^18 = n := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
  have hy₂ : 2 ≤ y := by
    apply Nat.le_floor
    by_contra! h
    have hp := pow_lt_pow_left₀ h hu (by decide : 18 ≠ 0)
    rw [hu18] at hp
    exact hp.not_ge hn₂
  have hyp : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hyr : (1:ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  have hyu : (y:ℝ) ≤ u := Nat.floor_le hu
  have hy18 : (y:ℝ)^18 ≤ n := (pow_le_pow_left₀ hyp.le hyu _).trans_eq hu18
  have hyn : y ≤ n := by
    exact_mod_cast (le_self_pow₀ hyr (by decide : 18 ≠ 0)).trans hy18
  have hhigh := (pow_le_pow_left₀ hu (Nat.lt_floor_add_one u).le 18)
  have hly : Real.log (n:ℝ) ≤ 18*Real.log ((y:ℝ)+1) := by
    rw [hu18] at hhigh
    have hh := Real.log_le_log hn₀ hhigh
    simpa only [Real.log_pow, Nat.cast_ofNat, y] using hh
  have hy16 : (y:ℝ)^16 ≤ (n:ℝ)^(8/9:ℝ) := by
    refine (pow_le_pow_left₀ hyp.le hyu _).trans_eq ?_
    dsimp [u]
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
  have hy1 := (le_self_pow₀ hyr (by decide : 16 ≠ 0)).trans hy16
  have hlogy : Real.log ((y^8:ℕ):ℝ) ≤ Real.log n := by
    apply Real.log_le_log (by positivity)
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ hyr (by decide : 8≤18)).trans hy18
  have hlogz : 0 ≤ Real.log ((y^8:ℕ):ℝ) := Real.log_natCast_nonneg _
  have hp4 : (1+Real.log ((y^8:ℕ):ℝ))^4 ≤ (2*Real.log n)^4 :=
    pow_le_pow_left₀ (by linarith only [hlogz]) (by linarith only [hl,hlogy]) _
  have hpow : (Real.log (n:ℝ))^6 ≤ (n:ℝ)^(1/9:ℝ) := by
    simpa only [Real.rpow_ofNat] using hlogp
  have hmain : (n:ℝ)^(8/9:ℝ)*(Real.log n)^6 ≤ n := by
    refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hn₀]
    norm_num
  have hminor : (n:ℝ)^(8/9:ℝ)*(Real.log n)^2 ≤ n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2≤6)) (by positivity)).trans hmain
  refine ⟨y,hy₂,hyn,hly,?_⟩
  push_cast at hp4 ⊢
  calc
    _ ≤ ((n:ℝ)^(8/9:ℝ)*(2*Real.log n)^4 + 2*(n:ℝ)^(8/9:ℝ))*(Real.log n)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply add_le_add _ (by linarith only [hy1])
      apply mul_le_mul (by convert hy16 using 1 <;> ring) hp4 (by positivity) (by positivity)
    _ ≤ _ := by linarith only [hmain,hminor]

theorem cofactor_endpoint_upper :
    ∀ᶠ Y : ℕ in atTop, ∀ r : ℕ, r.Prime → 100 ≤ r →
      ((((Ioc Y (2*Y)).filter (fun s => s.Prime ∧ (r*s-2).Prime)).card:ℕ):ℝ) ≤
        1400*(Y:ℝ)/(Real.log Y)^2 := by
  filter_upwards [endpoint_scales, eventually_ge_atTop 3] with Y hYsc hY
  intro r hrp hr100
  have hr2 : 2 < r := by omega
  have hY1 : 1 ≤ Y := by omega
  have hlogYpos : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hr2le : 2 ≤ r := by omega
  have hro : Odd r := hrp.odd_of_ne_two (by omega)
  rw [le_div_iff₀ (pow_pos hlogYpos 2)]
  obtain ⟨y, hy2, hyn, hlog, herr⟩ := hYsc
  have hzpos : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  have hsing : CentralSelberg.singular (2*r) ≤ 51/50 := by
    rw [singular_two_mul r hrp hr2]
    have hr₁ : (100:ℝ) ≤ r := by exact_mod_cast hr100
    have hden : 0 < (r:ℝ)-2 := by linarith
    have hh : (1:ℝ)/((r:ℝ)-2) ≤ 1/50 := (div_le_iff₀ hden).mpr (by linarith)
    linarith
  have hone := CentralSelberg.singular_one_le (2*r)
  have hEu := CentralSelberg.euler_mass (2*r) y ⟨r, rfl⟩ (by omega)
  have hcut := CentralSelberg.retained (2*r) y ⟨r, rfl⟩ hy2
  change _ ≤ 2*CentralSelberg.singular (2*r)*CentralSelberg.mass (2*r) y at hEu
  change CentralSelberg.mass (2*r) y ≤ 2*_ at hcut
  have hmass0 : (0:ℝ) ≤ CentralSelberg.mass (2*r) y := by
    apply Finset.prod_nonneg
    intro p hp
    have := CentralSelberg.wgt_pos (2*r) ⟨r, rfl⟩ p (Nat.prime_of_mem_primesLE hp)
    linarith
  have h1 : (Real.log ((y:ℝ)+1))^2 ≤
      4 * CentralSelberg.singular (2*r) * GoldbachSelberg.denominator (2*r) (primorial y) (y^8) := by
    calc _ ≤ 2*CentralSelberg.singular (2*r)*CentralSelberg.mass (2*r) y := hEu
      _ ≤ 2*CentralSelberg.singular (2*r)*(2*GoldbachSelberg.denominator (2*r) (primorial y) (y^8)) := by
          apply mul_le_mul_of_nonneg_left hcut
          nlinarith [hone]
      _ = _ := by ring
  have hDpos : 0 < GoldbachSelberg.denominator (2*r) (primorial y) (y^8) :=
    cof_denominator_pos Y r _ (squarefree_primorial y) hzpos
  have h2 : (Real.log ((y:ℝ)+1))^2 ≤
      (102/25) * GoldbachSelberg.denominator (2*r) (primorial y) (y^8) := by
    calc _ ≤ 4*CentralSelberg.singular (2*r)*GoldbachSelberg.denominator (2*r) (primorial y) (y^8) := h1
      _ ≤ 4*(51/50)*GoldbachSelberg.denominator (2*r) (primorial y) (y^8) := by
          apply mul_le_mul_of_nonneg_right _ hDpos.le
          nlinarith [hsing]
      _ = _ := by ring
  have hsq : (Real.log Y)^2 ≤ (18*Real.log ((y:ℝ)+1))^2 :=
    pow_le_pow_left₀ hlogYpos.le hlog 2
  have hDen : (Real.log Y)^2 ≤
      1380 * GoldbachSelberg.denominator (2*r) (primorial y) (y^8) := by
    have hh := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 324 by norm_num)
    linarith only [hh,hsq,hDpos]
  have hD0 : GoldbachSelberg.denominator (2*r) (primorial y) (y^8) ≠ 0 := hDpos.ne'
  have hfirst : ((Y:ℝ)/GoldbachSelberg.denominator (2*r) (primorial y) (y^8))*(Real.log Y)^2
      ≤ 1380*(Y:ℝ) := by
    calc _ ≤ ((Y:ℝ)/GoldbachSelberg.denominator (2*r) (primorial y) (y^8)) *
          (1380*GoldbachSelberg.denominator (2*r) (primorial y) (y^8)) := by
          exact mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = _ := by field_simp
  have herr' : (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 + 2*(y:ℝ)) * (Real.log Y)^2 ≤
      18*(Y:ℝ) := by
    have hthis := herr
    push_cast at hthis ⊢
    exact hthis
  have herr2 : ((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4*(Real.log Y)^2 ≤ 18*(Y:ℝ) := by
    have h0 : (0:ℝ) ≤ 2*(y:ℝ)*(Real.log Y)^2 := by positivity
    nlinarith [herr']
  have hsub : (Finset.Ioc Y (2*Y)).filter (fun s => s.Prime ∧ (r*s-2).Prime) ⊆
      (Finset.Ioc Y (2*Y)).filter
        (fun s => (primorial y).Coprime (s * (r*s - 2))) := by
    intro s hs
    obtain ⟨hsI, hsP, hsQ⟩ := Finset.mem_filter.mp hs
    have hsY : Y < s := (Finset.mem_Ioc.mp hsI).1
    have hsy : ¬ (s ∣ primorial y) := by
      intro hd
      have hmem : s ∈ (primorial y).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hsP, hd, primorial_ne_zero y⟩
      rw [primeFactors_primorial] at hmem
      have := (Nat.mem_primesLE.mp hmem).1
      omega
    have hq : y < r*s - 2 := by
      have h3 : 3 ≤ r := by omega
      have hs1 : Y + 1 ≤ s := by omega
      have hmul : 3*(Y+1) ≤ r*s := Nat.mul_le_mul h3 hs1
      omega
    have hqy : ¬ ((r*s - 2) ∣ primorial y) := by
      intro hd
      have hmem : r*s - 2 ∈ (primorial y).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hsQ, hd, primorial_ne_zero y⟩
      rw [primeFactors_primorial] at hmem
      have := (Nat.mem_primesLE.mp hmem).1
      omega
    refine Finset.mem_filter.mpr ⟨hsI, ?_⟩
    exact ((hsP.coprime_iff_not_dvd.mpr hsy).symm).mul_right
      ((hsQ.coprime_iff_not_dvd.mpr hqy).symm)
  have hcardle : ((((Finset.Ioc Y (2*Y)).filter
      (fun s => s.Prime ∧ (r*s-2).Prime)).card : ℕ) : ℝ) ≤
      (Y:ℝ)/GoldbachSelberg.denominator (2*r) (primorial y) (y^8) +
        ((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 := by
    calc _ ≤ ((((Finset.Ioc Y (2*Y)).filter
            (fun s => (primorial y).Coprime (s * (r*s - 2)))).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := cof_card_le_sifted Y r (primorial y) hY1 hr2le hro
            (squarefree_primorial y) hzpos
  have hmul := mul_le_mul_of_nonneg_right hcardle (sq_nonneg (Real.log Y))
  calc _ ≤ ((Y:ℝ)/GoldbachSelberg.denominator (2*r) (primorial y) (y^8) +
        ((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4) * (Real.log Y)^2 := hmul
    _ = ((Y:ℝ)/GoldbachSelberg.denominator (2*r) (primorial y) (y^8)) *
          (Real.log Y)^2 +
        ((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 * (Real.log Y)^2 := by ring
    _ ≤ 1380*(Y:ℝ) + 18*(Y:ℝ) := add_le_add hfirst herr2
    _ ≤ 1400*(Y:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) Y]

end Chen1715.Tail

end PartTailCofactor

section PartTailEndpoint

open Finset Filter Real ChenCore TwinSwitch.Finish
open scoped Classical

namespace Chen1715.Tail

private theorem eventually_endpoint_row :
    ∀ᶠ X : ℕ in atTop, ∀ (r : ℕ) (J : Finset ℕ),
      WideShort X (99999997/200000000) (1/2) r →
      (∀ q ∈ J, r ≤ q ∧ Pair X (r,q)) →
      (J.card : ℝ) ≤ 3000*(X:ℝ)/((r:ℝ)*(log X)^2) + 1 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp cofactor_endpoint_upper
  have hpow {a : ℝ} (ha : 0 < a) :
      Tendsto (fun X : ℕ => (X:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, (hpow (by norm_num : (0:ℝ)<1/100)).eventually_ge_atTop (4:ℝ),
    (hpow (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop (4:ℝ),
    (hpow (by norm_num : (0:ℝ)<49/100)).eventually_ge_atTop ((max T 100 : ℕ):ℝ)]
    with X hX h4 hs4 hbig
  intro r J hr hJ
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hr.1.pos
  have hrlarge : 100 ≤ r := by
    have h₀ : (X:ℝ)^(49/100:ℝ) ≤ r := by
      apply (log_le_log_iff (rpow_pos_of_pos hx₀ _) hr₀).mp
      rw [log_rpow hx₀]
      linarith only [hr.2.1,hl]
    have hb := hbig.trans h₀
    exact le_trans (le_max_right _ _) (by exact_mod_cast hb)
  have hrsqrt : (r:ℝ) ≤ (X:ℝ)^(1/2:ℝ) := by
    apply (log_le_log_iff hr₀ (rpow_pos_of_pos hx₀ _)).mp
    rw [log_rpow hx₀]
    exact hr.2.2
  let y : ℝ := (X:ℝ)/(2*(r:ℝ))
  let Y := ⌊y⌋₊
  have hypos : 0 < y := by unfold y; positivity
  have hYle : (Y:ℝ) ≤ y := Nat.floor_le hypos.le
  have hYadd : y < (Y:ℝ)+1 := Nat.lt_floor_add_one _
  have hysqrt : (X:ℝ)^(1/2:ℝ)/2 ≤ y := by
    dsimp only [y]
    rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<2) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hrsqrt (show 0 ≤ (X:ℝ)^(1/2:ℝ) by positivity)
    have hsq : (X:ℝ)^(1/2:ℝ) * (X:ℝ)^(1/2:ℝ) = X := by
      rw [← Real.rpow_add hx₀]
      norm_num
    nlinarith only [h,hsq]
  have hYbig : (X:ℝ)^(49/100:ℝ) ≤ Y := by
    have hh := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (X:ℝ)^(49/100:ℝ) by positivity)
    have he : (X:ℝ)^(1/100:ℝ) * (X:ℝ)^(49/100:ℝ) = (X:ℝ)^(1/2:ℝ) := by
      rw [← Real.rpow_add hx₀]
      norm_num
    rw [he] at hh
    linarith only [hh,hYadd,hysqrt,hs4]
  have hY₀ : 0 < (Y:ℝ) := (rpow_pos_of_pos hx₀ _).trans_le hYbig
  have hlogY := log_le_log (rpow_pos_of_pos hx₀ _) hYbig
  rw [log_rpow hx₀] at hlogY
  have hlogY₀ : 0 < log (Y:ℝ) := by linarith only [hlogY,hl]
  have hTY : T ≤ Y := le_trans (le_max_left _ _) (by exact_mod_cast hbig.trans hYbig)
  let V := (Ioc Y (2*Y)).filter fun s => s.Prime ∧ (r*s-2).Prime
  have hsub : J ⊆ V ∪ {2*Y+1} := by
    intro q hq
    obtain ⟨_,hqp,hp,hlo,hhi⟩ := hJ q hq
    have hqlower : y < (q:ℝ) := by
      apply (div_lt_iff₀ (by positivity : 0 < 2*(r:ℝ))).mpr
      have h' : (X:ℝ) < 2*((r:ℝ)*q) := by exact_mod_cast hlo
      nlinarith only [h']
    have hqupper : (q:ℝ) ≤ 2*y := by
      unfold y
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 2*(r:ℝ))]
      have h' : (r:ℝ)*q ≤ X := by exact_mod_cast hhi
      nlinarith only [h']
    have hqY : Y < q := by exact_mod_cast hYle.trans_lt hqlower
    have hqY' : q < 2*Y+2 := by
      have h' : (q:ℝ) < 2*(Y:ℝ)+2 := by linarith only [hqupper,hYadd]
      exact_mod_cast h'
    by_cases hh : q ≤ 2*Y
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqY,hh⟩,hqp,hp⟩)
    · exact mem_union_right _ (mem_singleton.mpr (by omega))
  have hcard : (J.card : ℝ) ≤ V.card + 1 := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at h
    exact_mod_cast h
  have hv : (V.card : ℝ) ≤ 1400*(Y:ℝ)/(log Y)^2 := hT Y hTY r hr.1 hrlarge
  refine hcard.trans (add_le_add_left (hv.trans ?_) _)
  have hη : (0:ℝ) < 49/100 * log X := by positivity
  calc
    _ ≤ 1400*y/(49/100 * log X)^2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hYle (by norm_num))
        (sq_pos_of_pos hη) (pow_le_pow_left₀ hη.le hlogY _)
    _ = ((1400:ℝ)/(2*(49/100)^2))*(X:ℝ)/((r:ℝ)*(log X)^2) := by
      dsimp only [y]
      field_simp [hr₀.ne',hl.ne']
    _ ≤ _ := by gcongr <;> norm_num

private theorem endpoint_harmonic :
    ∀ᶠ X : ℕ in atTop, ∀ I : Finset ℕ,
      (∀ r ∈ I, WideShort X (99999997/200000000) (1/2) r) →
      (∑ r ∈ I, (r:ℝ)⁻¹) ≤ 1/31000000 := by
  let a : ℝ := 99999997/200000000
  filter_upwards [wide_windowMass (a := a) (b := 1/2) (by norm_num [a]) (by norm_num [a]) le_rfl,
    eventually_ge_atTop 2] with X hw hX
  intro I hI
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hl := log_pos hx
  have hcalc (r : ℕ) (hr : r ∈ I) :
      (r:ℝ)⁻¹ ≤ (1-a)*TwinSwitch.Finish.mass X r := by
    have hrp := hI r hr
    have h₁ := (le_div_iff₀ hl).mpr hrp.2.1
    change a ≤ log r / log X at h₁
    have h₂ := (div_le_iff₀ hl).mpr hrp.2.2
    have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hrp.1.pos
    have hdiff : 0 < 1 - (log r / log X) := by linarith only [h₂]
    unfold TwinSwitch.Finish.mass kernel
    rw [← mul_assoc]
    calc
      _ = (r:ℝ)⁻¹ * ((1-(log r/log X))*(1-(log r/log X))⁻¹) := by
        rw [mul_inv_cancel₀ hdiff.ne',mul_one]
      _ = (1-(log r/log X)) * (r:ℝ)⁻¹ * (1-(log r/log X))⁻¹ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hdiff.le)
        exact mul_le_mul_of_nonneg_right (by linarith only [h₁]) (inv_nonneg.mpr hr₀.le)
  refine (sum_le_sum hcalc).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hw I hI) (by norm_num [a])).trans ?_
  norm_num [a,wideMassBound]

private theorem endpoint_count_error :
    ∀ᶠ X : ℕ in atTop, ((⌊(X:ℝ)^(1/2:ℝ)⌋₊ : ℕ) : ℝ)+1 ≤ TwinSwitch.Finish.scale X/100000 := by
  have hpow {a : ℝ} (ha : 0 < a) :
      Tendsto (fun X : ℕ => (X:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, TwinSwitch.RChenDisp.log_le_power 2 (1/4) (by norm_num),
    (hpow (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop (400000:ℝ)] with X hX hlog hbig
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hx₀ := zero_lt_one.trans hx
  have hh := Real.one_le_rpow hx.le (by norm_num : (0:ℝ) ≤ 1/2)
  have hfloor := Nat.floor_le (show 0 ≤ (X:ℝ)^(1/2:ℝ) by positivity)
  rw [Real.rpow_two] at hlog
  have hm : (((⌊(X:ℝ)^(1/2:ℝ)⌋₊ : ℕ):ℝ)+1) * (log X)^2 ≤ (X:ℝ)/200000 := by
    calc
      _ ≤ 2*(X:ℝ)^(1/2:ℝ) * (X:ℝ)^(1/4:ℝ) :=
        mul_le_mul (by linarith only [hh,hfloor]) hlog (sq_nonneg _) (by positivity)
      _ = 2*(X:ℝ)^(3/4:ℝ) := by rw [mul_assoc, ← Real.rpow_add hx₀]; norm_num
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_right hbig (show 0 ≤ (X:ℝ)^(3/4:ℝ) by positivity)
        rw [← Real.rpow_add hx₀,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one] at hm
        linarith only [hm]
  unfold TwinSwitch.Finish.scale
  rw [div_right_comm, le_div_iff₀ (sq_pos_of_pos (log_pos hx))]
  have ht := mul_le_mul_of_nonneg_right twinConst_ge_half (show (0:ℝ) ≤ X by positivity)
  linarith only [ht,hm]

theorem endpoint_band_count :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset (ℕ × ℕ),
      (∀ z ∈ T, WideShort X (99999997/200000000) (1/2) z.1 ∧ Pair X z ∧ z.1 ≤ z.2) →
      (T.card : ℝ) ≤ (21/100000 : ℝ) * TwinSwitch.Finish.scale X := by
  filter_upwards [eventually_endpoint_row, endpoint_harmonic, endpoint_count_error, eventually_ge_atTop 2] with
    X hrow hh he hX
  intro T hT
  let I := T.image Prod.fst
  let J := fun r => (T.filter fun z => z.1 = r).image Prod.snd
  have hx : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hl := log_pos hx
  have hin (r : ℕ) (hr : r ∈ I) : WideShort X (99999997/200000000) (1/2) r := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    exact (hT v hv).1
  have hs : (T.card : ℝ) = ∑ r ∈ I, ((J r).card : ℝ) := by
    rw [← Nat.cast_sum, Nat.cast_inj, card_eq_sum_card_image Prod.fst T]
    refine sum_congr rfl fun r _ => ?_
    rw [card_image_of_injOn]
    intro z hz w hw heq
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) heq
  have hsize : (I.card : ℝ) ≤ ((⌊(X:ℝ)^(1/2:ℝ)⌋₊ : ℕ):ℝ)+1 := by
    have hh : I ⊆ range (⌊(X:ℝ)^(1/2:ℝ)⌋₊+1) := by
      intro r hr
      have hshort := hin r hr
      have hp : 0 < (r:ℝ) := by exact_mod_cast hshort.1.pos
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [← log_le_log_iff hp (by positivity), log_rpow (zero_lt_one.trans hx)]
      exact hshort.2.2
    simpa only [card_range, Nat.cast_add, Nat.cast_one] using
      (Nat.cast_le.mpr (card_le_card hh) :
        (I.card:ℝ) ≤ ((range (⌊(X:ℝ)^(1/2:ℝ)⌋₊+1)).card:ℝ))
  have hR : ∀ r ∈ I, ((J r).card:ℝ) ≤
      (3000*(X:ℝ)/(log X)^2)*(r:ℝ)⁻¹+1 := by
    intro r hr
    rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div]
    refine hrow r _ (hin r hr) ?_
    intro q hq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    have hs : v.1 = r := (mem_filter.mp hv).2
    have htv := hT v (mem_filter.mp hv).1
    rw [← hs]
    exact ⟨htv.2.2,htv.2.1⟩
  have hmass := hh I hin
  have hcoeff : 0 ≤ 3000*(X:ℝ)/(log X)^2 := by positivity
  have hu := mul_le_mul_of_nonneg_left hmass hcoeff
  have herr := hsize.trans he
  have hmain : (3000*(X:ℝ)/(log X)^2)*(1/31000000:ℝ) ≤
      (20/100000:ℝ)*TwinSwitch.Finish.scale X := by
    unfold TwinSwitch.Finish.scale
    rw [mul_comm _ (1/31000000:ℝ), ← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have ht := mul_le_mul_of_nonneg_right twinConst_ge_half (show (0:ℝ) ≤ X by positivity)
    linarith only [ht, Nat.cast_nonneg (α := ℝ) X]
  rw [hs]
  refine (sum_le_sum hR).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  linarith only [hu,hmain,herr]

end Chen1715.Tail

end PartTailEndpoint

section PartTailFinal

open Finset Filter Real
open scoped Classical

namespace Chen1715.Tail

private theorem scale_eq (X : ℕ) : scale X / 2 = TwinSwitch.Finish.scale X := by
  unfold scale TwinSwitch.Finish.scale
  change (2*ChenCore.twinConst*(X:ℝ)/(log X)^2)/2 =
    ChenCore.twinConst*(X:ℝ)/(log X)^2
  ring

theorem bad_window_upper :
    ∀ᶠ X : ℕ in atTop, ((badWindow X).card : ℝ) ≤ (5731/5000 : ℝ) / 2 * scale X := by
  let a : ℝ := 41697/100000
  let b : ℝ := 99999997/200000000
  have ha : a < 357609/857609 := by norm_num [a]
  filter_upwards [badWindow_card_le_pairs ha, wide_band_count, endpoint_band_count,
    eventually_ge_atTop 2] with X hA hM hE hX
  let T := windowPairs a (1/2) X
  let U := T.filter (fun z => log z.1 ≤ b * log X)
  let V := T.filter (fun z => b * log X ≤ log z.1)
  have hcover : T ⊆ U ∪ V := by
    intro z hz
    rcases le_total (log z.1) (b*log X) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
  have hcount : ((badWindow X).card : ℝ) ≤ U.card + V.card := by
    exact_mod_cast hA.trans ((card_le_card hcover).trans (card_union_le _ _))
  have hu := hM U (fun z hz => by
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨_,hr,hq,_,hp,hl,hu,ha,_⟩ := mem_filter.mp hz
    exact ⟨⟨hr,ha,hb⟩, hq,hp,hl,hu⟩)
  have hv := hE V (fun z hz => by
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨_,hr,hq,hrq,hp,hl,hu,_,hh⟩ := mem_filter.mp hz
    exact ⟨⟨hr,hb,hh⟩,⟨hq,hp,hl,hu⟩,hrq⟩)
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hs := (TwinSwitch.Finish.scale_pos hx).le
  rw [div_mul_eq_mul_div, mul_div_assoc, scale_eq]
  linarith only [hcount,hu,hv,
    mul_nonneg hs (by norm_num : (0:ℝ) ≤ 5731/5000 - 57298/50000 - 21/100000)]

theorem bad_card_upper :
    ∀ᶠ X : ℕ in atTop, ((bad X).card : ℝ) ≤ (11463/10000 : ℝ) * scale X :=
  bad_card_of_window (by norm_num) (by norm_num) bad_window_upper

end Chen1715.Tail

end PartTailFinal
