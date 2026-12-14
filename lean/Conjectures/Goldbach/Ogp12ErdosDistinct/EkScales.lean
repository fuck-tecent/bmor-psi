import Conjectures.Goldbach.Ogp12ErdosDistinct.EkSample
import Conjectures.Goldbach.Ogp12ErdosDistinct.EkModel

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux
open Real Finset Filter ErdosStraus.PrimeEstimates.Mertens
noncomputable section

def base (h : ℤ) := h.natAbs + 20
def band (h : ℤ) (x : ℝ) := (⌊x⌋₊).primesLE \ (base h).primesLE
def cutoff (X : ℕ) (u : ℝ) := (X : ℝ)^(1/(2000*u))
def depth (u : ℝ) := ⌈64*u⌉₊
def slow (X : ℕ) := log (level X)
def mainPrimes (h : ℤ) (X : ℕ) := band h (cutoff X (level X))
def midPrimes (h : ℤ) (X : ℕ) := band h (cutoff X (slow X)) \ mainPrimes h X

lemma mem_band {h : ℤ} {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ band h x ↔ p.Prime ∧ base h < p ∧ (p : ℝ) ≤ x := by
  rw [band,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_floor_iff hx]
  grind

lemma slow_top : Tendsto slow atTop atTop := tendsto_log_atTop.comp level_top

lemma cutoff_le {X : ℕ} {u : ℝ} (hx : 1 ≤ (X:ℝ)) (hu : 1 ≤ u) : cutoff X u ≤ X := by
  have hp : 0 < 2000*u := by linarith
  exact (Real.rpow_le_rpow_of_exponent_le hx (show 1/(2000*u) ≤ 1 from
    (div_le_one hp).mpr (by linarith))).trans_eq (Real.rpow_one _)

lemma depth_le {u : ℝ} (hu : 1 ≤ u) : (depth u : ℝ) ≤ 65*u := by
  unfold depth
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 64*u by linarith)]

lemma depth_pow {u : ℝ} (hu : 1 ≤ u) :
    exp (32*u) ≤ (2:ℝ)^depth u ∧ (2:ℝ)^depth u ≤ exp (65*u) := by
  have hl : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hh : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rw [← log_le_log_iff (exp_pos _) (by positivity : (0:ℝ) < 2^depth u),
    ← log_le_log_iff (by positivity : (0:ℝ) < 2^depth u) (exp_pos _), log_exp,log_exp,log_pow]
  have hk : 64*u ≤ (depth u : ℝ) := Nat.le_ceil _
  constructor <;> nlinarith [depth_le hu]

lemma cutoff_pow {X : ℕ} {u : ℝ} (hx : 1 ≤ (X:ℝ)) (hu : 1 ≤ u) :
    (cutoff X u ^ depth u)^2 ≤ (X:ℝ)^(1/10 : ℝ) := by
  have hpos : 0 < 2000*u := by linarith
  have hx0 := zero_le_one.trans hx
  rw [cutoff,← Real.rpow_mul_natCast hx0,← Real.rpow_mul_natCast hx0]
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hpos]
  linarith [depth_le hu]

lemma loglog_cutoff {X : ℕ} (hx : 1 < (X:ℝ)) {u : ℝ} (hu : 0 < u) :
    log (log (cutoff X u)) = level X - log 2000 - log u := by
  rw [cutoff,log_rpow (by linarith : (0:ℝ) < X),one_div,inv_mul_eq_div,
    log_div (log_pos hx).ne' (by positivity),log_mul (by norm_num) hu.ne',level]
  ring

lemma cutoff_top : Tendsto (fun X => cutoff X (level X)) atTop atTop := by
  have ht : Tendsto (fun X => level X - log 2000 - slow X) atTop atTop := by
    refine tendsto_atTop.2 fun c => ?_
    filter_upwards [level_top.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/2)),
      level_top.eventually (eventually_ge_atTop 1),
      level_top.eventually (eventually_ge_atTop (2*(c+log 2000)))] with X hx hy hz
    rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_nonneg (log_nonneg hy),abs_of_pos (by linarith : 0 < level X)] at hx
    unfold slow; linarith
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop 2,level_top.eventually (eventually_gt_atTop 0)] with X hx hl
  have hx' : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hc : 1 < cutoff X (level X) := Real.one_lt_rpow hx' (by positivity)
  dsimp only [slow]
  rw [← loglog_cutoff hx' hl]
  linarith [log_le_sub_one_of_pos (log_pos hc), log_le_sub_one_of_pos (zero_lt_one.trans hc)]

lemma band_prime {h : ℤ} {X c : ℕ} (hh : h ≠ 0) (hc : congruent X h c)
    {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) {p : ℕ} (hp : p ∈ band h x) :
    0 ≤ law c p ∧ law c p ≤ 1 ∧ |law c p - 1/(p : ℝ)| ≤ 16*(1/(p:ℝ)^2) ∧
      law c p ^ 2 ≤ 4*(1/(p : ℝ)^2) := by
  obtain ⟨hp,hl,hu⟩ := (mem_band hx).mp hp
  have hcop : c.Coprime p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have hd' : (p:ℤ) ∣ h := by
      have hd₁ := hc p hp.pos (Nat.cast_le.mp (hu.trans hX))
      simpa using hd₁.sub (Int.natCast_dvd_natCast.mpr hd)
    have hd₂ : p ∣ h.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd'
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hh) hd₂
    unfold base at hl; omega
  have hp20 : 20 ≤ p := by unfold base at hl; omega
  have hp' : (20:ℝ) ≤ p := by exact_mod_cast hp20
  have hb := law_prime hp (by omega) hcop
  have hn := law_nonneg c hp.pos
  have hp0 : (0:ℝ) < p := by linarith
  have hle : law c p ≤ 2 / (p:ℝ) := by
    have he : 16*(1/(p:ℝ)^2) ≤ 1/(p:ℝ) := by field_simp; linarith
    rw [show (2:ℝ)/p = 1/p+1/p by ring]
    linarith [(abs_le.mp hb).2]
  refine ⟨hn,hle.trans ((div_le_one hp0).mpr (by linarith)),hb,?_⟩
  exact (pow_le_pow_left₀ hn hle 2).trans_eq (by rw [div_pow]; ring)

theorem band_mass (h : ℤ) (hh : h ≠ 0) : ∃ B : ℝ, 0 < B ∧ ∀ (X c : ℕ), congruent X h c →
    ∀ x : ℝ, (base h : ℝ) ≤ x → x ≤ X → good (band h x) (law c) ∧
    |mu (band h x) (law c) - log (log x)| ≤ B ∧ squareSum (band h x) (law c) ≤ B := by
  obtain ⟨C,hc,hm⟩ := mertensSecond
  let R := ∑' n : ℕ, 1 / (n : ℝ)^2
  have hr : 0 ≤ R := tsum_nonneg fun _ => by positivity
  let A := primeReciprocalSum (base h)
  have htwo := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨16*R+C/log 2+|mertensSecondConstant|+|A|,by positivity,fun X c hcon x hl hu => ?_⟩
  have hx : 2 ≤ x := le_trans (by exact_mod_cast (show 2 ≤ base h by unfold base; omega)) hl
  have hp {p : ℕ} (hq : p ∈ band h x) := band_prime hh hcon (by linarith : 0 ≤ x) hu hq
  have hi : (∑ p ∈ band h x, 1/(p:ℝ)^2) ≤ R :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).sum_le_tsum _ (fun _ _ => by positivity)
  refine ⟨fun p hq => ⟨(hp hq).1,(hp hq).2.1⟩,?_,?_⟩
  · have he : |mu (band h x) (law c) - (primeReciprocalSum ⌊x⌋₊ - A)| ≤ 16*R := by
      change |mu (band h x) (law c) - ((∑ p ∈ (⌊x⌋₊).primesLE, 1/(p:ℝ)) -
        ∑ p ∈ (base h).primesLE, 1/(p:ℝ))| ≤ _
      rw [← sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.le_floor hl)),mu,band,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 16)))
      rw [mul_sum]; exact sum_le_sum fun p hq => (hp hq).2.2.1
    have hm' := (hm x hx).trans (div_le_div_of_nonneg_left hc.le htwo (log_le_log (by norm_num) hx))
    rw [abs_le] at he hm' ⊢
    constructor <;> linarith [le_abs_self A,neg_le_abs A,le_abs_self mertensSecondConstant,neg_le_abs mertensSecondConstant]
  · have he : squareSum (band h x) (law c) ≤ 4 * R := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4))
      rw [mul_sum]; exact sum_le_sum fun p hq => (hp hq).2.2.2
    linarith [abs_nonneg A, abs_nonneg mertensSecondConstant, div_pos hc htwo]

structure Regime (X : ℕ) (h : ℤ) : Prop where
  big : 1 < (X:ℝ)
  shift_le : h.natAbs ≤ X
  one : 1 ≤ slow X
  small : 4 * slow X ≤ √(level X)
  size : 4 * slow X ≤ level X
  start : (base h : ℝ) ≤ cutoff X (level X)

lemma regime (h : ℤ) : ∀ᶠ X : ℕ in atTop, Regime X h := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    eventually_ge_atTop h.natAbs,slow_top.eventually (eventually_ge_atTop 1),
    level_top.eventually (eventually_ge_atTop 1),cutoff_top.eventually (eventually_ge_atTop (base h:ℝ)),
    level_top.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound
      (by norm_num : (0:ℝ)<1/4))] with X hx hs ho hl hc hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,abs_of_nonneg (sqrt_nonneg _)] at hb
  have hh : 4 * slow X ≤ √(level X) := by unfold slow; linarith [le_abs_self (log (level X))]
  exact ⟨hx,hs,ho,hh,hh.trans (Real.sqrt_le_self_iff.mpr (Or.inr hl)),hc⟩

lemma Regime.large {X : ℕ} {h : ℤ} (hr : Regime X h) : 1 ≤ level X := by linarith [hr.one,hr.size]
lemma Regime.order {X : ℕ} {h : ℤ} (hr : Regime X h) : cutoff X (level X) ≤ cutoff X (slow X) := by
  apply Real.rpow_le_rpow_of_exponent_le hr.big.le
  exact one_div_le_one_div_of_le (by linarith [hr.one]) (by linarith [hr.one,hr.size])

set_option maxHeartbeats 1500000 in
theorem windows (h : ℤ) (hh : h ≠ 0) : ∀ᶠ X : ℕ in atTop, ∀ c, congruent X h c →
    good (mainPrimes h X) (law c) ∧ good (midPrimes h X) (law c) ∧
    |mu (mainPrimes h X) (law c) - level X| ≤ 4 * slow X ∧ squareSum (mainPrimes h X) (law c) ≤ 4*slow X ∧
    mu (mainPrimes h X) (law c) ≤ 4*level X ∧ mu (midPrimes h X) (law c) ≤ 4*slow X := by
  obtain ⟨B,hb,hbnd⟩ := band_mass h hh
  filter_upwards [regime h,slow_top.eventually (eventually_ge_atTop B),
    slow_top.eventually (eventually_ge_atTop (log 2000))] with X hr hs hk c hc
  have h₁ := hr.large
  have h₂ := hr.one
  obtain ⟨hm,ha,hv⟩ := hbnd X c hc _ hr.start (cutoff_le hr.big.le h₁)
  obtain ⟨hn,hd,_⟩ := hbnd X c hc _ (hr.start.trans hr.order) (cutoff_le hr.big.le h₂)
  rw [loglog_cutoff hr.big (by linarith : 0 < level X),abs_le] at ha
  rw [loglog_cutoff hr.big (by linarith : 0 < slow X),abs_le] at hd
  have hu : mainPrimes h X ⊆ band h (cutoff X (slow X)) :=
    sdiff_subset_sdiff (Nat.primesLE_mono (Nat.floor_mono hr.order)) Subset.rfl
  have hk0 := log_nonneg (show (1:ℝ) ≤ 2000 by norm_num)
  refine ⟨hm,hn.sub sdiff_subset,?_,?_,?_,?_⟩
  · unfold mainPrimes; rw [abs_le]; constructor <;> linarith [show log (level X) = slow X from rfl]
  · exact hv.trans (by linarith)
  · unfold mainPrimes; linarith [show log (level X) = slow X from rfl,hr.size]
  · rw [midPrimes,mu,sum_sdiff_eq_sub hu]
    change mu (band h (cutoff X (slow X))) (law c) - mu (mainPrimes h X) (law c) ≤ _
    unfold mainPrimes; linarith [log_nonneg h₂,show log (level X) = slow X from rfl]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_aux
