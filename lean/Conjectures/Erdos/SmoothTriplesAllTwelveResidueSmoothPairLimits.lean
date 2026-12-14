import Mathlib
import Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Phase
import Conjectures.Erdos.SmoothTriplesDilationPairDecayWeakShortWindow
import Conjectures.Erdos.SmoothTriplesProgressionByMultiplicativeRatioPhases

open Real Filter Finset MeasureTheory Topology
noncomputable section

namespace SmoothResidue

def primes (X : ℝ) := (Ioc ⌊√X⌋₊ ⌊X⌋₊).filter Nat.Prime

def count (t : ℝ) : ℝ := Nat.primeCounting ⌊t⌋₊

lemma count_sum (t : ℝ) :
    (∑ p ∈ Icc 0 ⌊t⌋₊, if p.Prime then (1 : ℝ) else 0) = count t := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, count,
    ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
  simp [Nat.range_succ_eq_Icc_zero]

lemma pnt : Tendsto (fun t => count t * log t / t) atTop (𝓝 1) := by
  have h := Nat.isEquivalent_primeCounting
  rw [Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_ne_zero (by linarith) (log_pos ht).ne')] at h
  exact h.congr fun t => by simp [count, div_div_eq_mul_div]

lemma count_small : Tendsto (fun t => count t / t) atTop (𝓝 0) := by
  refine (pnt.div_atTop tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have := log_pos ht
  have : 0 < t := by linarith
  field_simp

def weight (t : ℝ) := t⁻¹ / log t

lemma weight_int {X : ℝ} (hx : 1 < X) :
    IntegrableOn weight (Set.Icc (√X) X) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have hl : 1 < t := lt_of_lt_of_le (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hx) ht.1
  have ht' : t ≠ 0 := by linarith
  exact ((continuousAt_id.inv₀ ht').div (Real.continuousAt_log ht') (log_pos hl).ne').continuousWithinAt

lemma sqrt_le {X : ℝ} (hx : 1 < X) : √X ≤ X :=
  (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)

lemma weight_eval {X : ℝ} (hx : 1 < X) :
    (∫ t in Set.Ioc (√X) X, weight t) = log 2 := by
  rw [← intervalIntegral.integral_of_le (sqrt_le hx)]
  have hd : ∀ t ∈ Set.uIcc (√X) X, HasDerivAt (fun t => log (log t)) (weight t) t := by
    rw [Set.uIcc_of_le (sqrt_le hx)]
    intro t ht
    have hl : 1 < t := lt_of_lt_of_le (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hx) ht.1
    exact (Real.hasDerivAt_log (by linarith : t ≠ 0)).log (log_pos hl).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (sqrt_le hx)).mpr (weight_int hx))]
  rw [log_sqrt (by linarith), log_div (log_pos hx).ne' (by norm_num)]
  ring

def density (t : ℝ) := (t ^ 2)⁻¹ * count t

lemma inv_int {X : ℝ} (hx : 1 < X) : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Icc (√X) X) := by
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have h : 0 < t := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith : 0 < X)) ht.1
  exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 h.ne')).continuousWithinAt

lemma density_int {X : ℝ} (hx : 1 < X) : IntegrableOn density (Set.Ioc (√X) X) := by
  have h := integrableOn_mul_sum_Icc (m := 0) (fun p => if p.Prime then (1 : ℝ) else 0)
    (Real.sqrt_nonneg X) (inv_int hx)
  simp only [count_sum] at h
  exact h.mono_set Set.Ioc_subset_Icc_self

lemma density_limit : Tendsto (fun X => ∫ t in Set.Ioc (√X) X, density t) atTop (𝓝 (log 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl : 0 < log 2 := log_pos (by norm_num)
  let δ := ε / (2 * log 2)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A, hA⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp pnt δ hd)
  filter_upwards [tendsto_sqrt_atTop.eventually (eventually_ge_atTop A),
    eventually_gt_atTop (1 : ℝ)] with X ha hx
  have H : ∀ t ∈ Set.Ioc (√X) X,
      (1 - δ) * weight t ≤ density t ∧ density t ≤ (1 + δ) * weight t := by
    intro t ht
    have h := hA t (ha.trans ht.1.le)
    rw [Real.dist_eq, abs_lt] at h
    have hl' : 1 < t := lt_trans (by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hx) ht.1
    have ht' : 0 < t := by linarith
    have hw : 0 ≤ weight t := div_nonneg (by positivity) (log_pos hl').le
    rw [show density t = count t * log t / t * weight t by
      have := log_pos hl'
      unfold density weight
      field_simp]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hw, mul_le_mul_of_nonneg_right (by linarith) hw⟩
  have hw := (weight_int hx).mono_set Set.Ioc_subset_Icc_self
  have lo := setIntegral_mono_on (hw.const_mul (1 - δ)) (density_int hx) measurableSet_Ioc
    (fun t ht => (H t ht).1)
  have hi := setIntegral_mono_on (density_int hx) (hw.const_mul (1 + δ)) measurableSet_Ioc
    (fun t ht => (H t ht).2)
  rw [integral_const_mul, weight_eval hx] at lo hi
  have he : δ * log 2 = ε / 2 := by unfold δ; field_simp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma reciprocal : Tendsto (fun X => ∑ p ∈ primes X, (p : ℝ)⁻¹) atTop (𝓝 (log 2)) := by
  have h := (count_small.sub (count_small.comp tendsto_sqrt_atTop)).add density_limit
  rw [sub_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hx
  have hd : IntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Icc (√X) X) := by
    simp only [funext (fun x : ℝ => deriv_inv (x := x))]
    exact (inv_int hx).neg
  have hAb := sum_mul_eq_sub_sub_integral_mul (fun p => if p.Prime then (1 : ℝ) else 0)
    (Real.sqrt_nonneg X) (sqrt_le hx) (fun t ht =>
      (hasDerivAt_inv (lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith : 0 < X)) ht.1).ne').differentiableAt) hd
  simp only [count_sum] at hAb
  simp only [deriv_inv, neg_mul, integral_neg, sub_neg_eq_add, mul_ite,
    mul_one, mul_zero, ← sum_filter] at hAb
  simp only [Function.comp_apply, primes, hAb, div_eq_inv_mul, density]

lemma progression {X : ℝ} (hx : 0 ≤ X) {d : ℕ} (hd : 0 < d) (a : ℕ) :
    |(#{n ∈ Icc 1 ⌊X⌋₊ | n ≡ a [MOD d]} : ℝ) - X / d| ≤ 2 := by
  let N := ⌊X⌋₊
  let F := {n ∈ Icc 1 N | n ≡ a [MOD d]}
  have h₁ : #F ≤ N / d + 1 := by
    rw [← card_range (N / d + 1)]
    apply card_le_card_of_injOn (fun n => n / d)
    · intro n hn
      have hn' := (mem_Icc.mp (mem_filter.mp hn).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn'))
    · intro m hm n hn h
      have hm' : m % d = a % d := (mem_filter.mp hm).2
      have hn' : n % d = a % d := (mem_filter.mp hn).2
      change m / d = n / d at h
      exact (Nat.mod_add_div m d).symm.trans
        (by rw [hm', ← hn', h, Nat.mod_add_div])
  have h₂ : N / d - 1 ≤ #F := by
    rw [← Nat.card_Ico 1 (N / d)]
    apply card_le_card_of_injOn (fun k => a % d + d * k)
    · intro k hk
      obtain ⟨hk₁,hk₂⟩ := mem_Ico.mp hk
      have h := (Nat.le_div_iff_mul_le hd).mp (show k + 1 ≤ N / d from hk₂)
      rw [mul_comm, Nat.mul_add, Nat.mul_one] at h
      have := Nat.mod_lt a hd
      have hpos := Nat.mul_pos hd hk₁
      change a % d + d * k ∈ F
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by
        simp [Nat.ModEq, Nat.add_mul_mod_self_left]⟩
    · intro j _ k _ h
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  have h₃ : (N / d : ℕ) ≤ #F + 1 := by omega
  have h₄ : ((N / d : ℕ) : ℝ) ≤ X / d := by
    rw [le_div_iff₀ (by positivity)]
    exact (show ((N / d : ℕ) : ℝ) * d ≤ (N : ℝ) by exact_mod_cast Nat.div_mul_le_self N d).trans (Nat.floor_le hx)
  have h₅ : X / d < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (Nat.lt_floor_add_one X).trans_le (by exact_mod_cast Nat.lt_mul_div_succ N hd)
  change |(#F : ℝ) - X / d| ≤ 2
  have h₆ : (#F : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by exact_mod_cast h₁
  have h₇ : ((N / d : ℕ) : ℝ) ≤ (#F : ℝ) + 1 := by exact_mod_cast h₃
  rw [abs_le]
  constructor <;> linarith

def multiples (X : ℝ) (r p : ℕ) : ℝ :=
  #{n ∈ Icc 1 ⌊X⌋₊ | n % 12 = r ∧ p ∣ n}

lemma multiples_error {X : ℝ} (hx : 144 ≤ X) {r : ℕ} (hr : r < 12)
    {p : ℕ} (hp : p ∈ primes X) :
    |multiples X r p - X / 12 * (p : ℝ)⁻¹| ≤ 2 := by
  obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
  have hlarge : 12 < p := by
    have h := (Nat.floor_lt (Real.sqrt_nonneg X)).mp (mem_Ioc.mp hp₁).1
    have h' : 12 ≤ √X := Real.le_sqrt (by norm_num) (by linarith) |>.mpr (by linarith)
    exact_mod_cast h'.trans_lt h
  have hc : Nat.Coprime 12 p := (hp₂.coprime_iff_not_dvd.mpr
    (fun h => hlarge.not_ge (Nat.le_of_dvd (by norm_num) h))).symm
  obtain ⟨a, ha, ha'⟩ := Nat.chineseRemainder hc r 0
  have he : ∀ n : ℕ, (n % 12 = r ∧ p ∣ n) ↔ n ≡ a [MOD 12 * p] := by
    intro n
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc, ← Nat.modEq_zero_iff_dvd]
    unfold Nat.ModEq at *
    rw [ha, ha', Nat.mod_eq_of_lt hr]
  unfold multiples
  simp_rw [he]
  rw [← div_eq_mul_inv, div_div]
  have h := progression (by linarith : 0 ≤ X) (Nat.mul_pos (by decide : 0 < 12) hp₂.pos) a
  push_cast at h
  exact h


open scoped Classical

def smooth (X : ℝ) (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X

def x (X : ℝ) (n : ℕ) : ℤ := if 0 < n ∧ smooth X n then 1 else 0

def s : ℝ := 1 - log 2

def mask (r n : ℕ) : ℝ := if n % 12 = r then 1 else 0

lemma x_binary (X : ℝ) (n : ℕ) : (x X n : ℝ) = 0 ∨ (x X n : ℝ) = 1 := by
  unfold x
  split <;> simp

lemma large_prime {X : ℝ} (hx : 0 ≤ X) {p : ℕ} (hp : p ∈ primes X) :
    X < (p : ℝ)^2 := by
  exact (Real.sqrt_lt hx (by positivity)).mp
    ((Nat.floor_lt (Real.sqrt_nonneg X)).mp (mem_Ioc.mp (mem_filter.mp hp).1).1)

lemma unique_large {X : ℝ} (hx : 0 ≤ X) {n : ℕ} (hn : n ∈ Icc 1 ⌊X⌋₊)
    {p q : ℕ} (hp : p ∈ primes X) (hq : q ∈ primes X) (hdp : p ∣ n) (hdq : q ∣ n) : p = q := by
  by_contra h
  have hc := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr h
  have hm := Nat.le_of_dvd (mem_Icc.mp hn).1 (hc.mul_dvd_of_dvd_of_dvd hdp hdq)
  have hh := (Nat.le_floor_iff hx).mp (hm.trans (mem_Icc.mp hn).2)
  push_cast at hh
  rcases le_total (p : ℝ) (q : ℝ) with hl | hl
  · nlinarith [large_prime hx hp, Nat.cast_nonneg (α := ℝ) p]
  · nlinarith [large_prime hx hq, Nat.cast_nonneg (α := ℝ) q]

lemma expand {X : ℝ} (hx : 0 ≤ X) {n : ℕ} (hn : n ∈ Icc 1 ⌊X⌋₊) :
    (x X n : ℝ) = 1 - ∑ p ∈ primes X, if p ∣ n then (1 : ℝ) else 0 := by
  have hn' : 0 < n := (mem_Icc.mp hn).1
  by_cases hs : smooth X n
  · have hz : ∀ p ∈ primes X, (if p ∣ n then (1 : ℝ) else 0) = 0 := by
      intro p hp
      apply ite_eq_right
      intro hd
      have := hs p (mem_filter.mp hp).2 hd
      push_cast at this
      exact (large_prime hx hp).not_ge this
    rw [sum_eq_zero hz]
    simp [x, hs, hn']
  · have hns := hs
    unfold smooth at hns
    push Not at hns
    obtain ⟨p, hp, hdp, hlarge⟩ := hns
    push_cast at hlarge
    have hp' : p ∈ primes X := mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.floor_lt (Real.sqrt_nonneg X)).mpr ((Real.sqrt_lt hx (by positivity)).mpr hlarge),
       (Nat.le_of_dvd hn' hdp).trans (mem_Icc.mp hn).2⟩, hp⟩
    rw [sum_eq_single_of_mem p hp']
    · simp [x, hs, hdp]
    · intro q hq hne
      exact ite_eq_right (fun hd => hne (unique_large hx hn hq hp' hd hdp))

def site (r : ℕ) (X : ℝ) := (∑ n ∈ Icc 1 ⌊X⌋₊, mask r n * (x X n : ℝ)) / X

lemma site_formula {X : ℝ} (hx : 0 ≤ X) {r : ℕ} (hr : r < 12) :
    site r X = ((#{n ∈ Icc 1 ⌊X⌋₊ | n ≡ r [MOD 12]} : ℝ) -
      ∑ p ∈ primes X, multiples X r p) / X := by
  unfold site
  congr 1
  calc
    _ = ∑ n ∈ Icc 1 ⌊X⌋₊, ((if n ≡ r [MOD 12] then (1:ℝ) else 0) -
        ∑ p ∈ primes X, if n % 12 = r ∧ p ∣ n then (1:ℝ) else 0) := by
      refine sum_congr rfl fun n hn => ?_
      rw [expand hx hn, mul_sub, mul_one, mul_sum]
      by_cases h : n % 12 = r <;> simp [mask, Nat.ModEq, Nat.mod_eq_of_lt hr, h]
    _ = _ := by
      rw [sum_sub_distrib, sum_comm (s := Icc 1 ⌊X⌋₊) (t := primes X)]
      simp [multiples]

lemma primes_card_le (X : ℝ) : (#(primes X) : ℝ) ≤ count X := by
  unfold count
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩


lemma transfer {f g b : ℝ → ℝ} {a : ℝ} (hg : Tendsto g atTop (𝓝 a))
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ᶠ X in atTop, |f X - g X| ≤ b X) :
    Tendsto f atTop (𝓝 a) := by
  have h' : Tendsto (fun X => f X - g X) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h hb
  simpa using h'.add hg

lemma site_limit {r : ℕ} (hr : r < 12) : Tendsto (site r) atTop (𝓝 (s / 12)) := by
  have hg := (tendsto_const_nhds (x := (1:ℝ)) |>.sub reciprocal).div_const 12
  have hb : Tendsto (fun X => 2 / X + 2 * (count X / X)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_id).add
      (count_small.const_mul 2)
  refine transfer hg hb ?_
  filter_upwards [eventually_ge_atTop (144 : ℝ)] with X hx
  have hx' : 0 < X := by linarith
  have h₁ := progression hx'.le (by decide : 0 < 12) r
  push_cast at h₁
  have h₂ : |(∑ p ∈ primes X, multiples X r p) -
      X / 12 * ∑ p ∈ primes X, (p : ℝ)⁻¹| ≤ 2 * count X := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p hp => multiples_error hx hr hp)).trans ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (primes_card_le X) (by norm_num)
  rw [site_formula hx'.le hr]
  generalize (#{n ∈ Icc 1 ⌊X⌋₊ | n ≡ r [MOD 12]} : ℝ) = A at *
  generalize (∑ p ∈ primes X, multiples X r p) = B at *
  generalize (∑ p ∈ primes X, (p : ℝ)⁻¹) = C at *
  rw [show (A - B) / X - (1 - C) / 12 = ((A - X / 12) - (B - X / 12 * C)) / X by
      field_simp
      ring, abs_div, abs_of_pos hx', ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂)) hx'.le


lemma shift_error (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (N h : ℕ) :
    |(∑ n ∈ Icc 1 N, f (n+h)) - ∑ n ∈ Icc 1 N, f n| ≤ 2 * h := by
  have hi : Icc 1 N = Ico 1 (N + 1) := by ext; simp
  have he (a : ℕ) : |∑ n ∈ Ico a (a + h), f n| ≤ h := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hf i)).trans ?_)
    simp [Nat.card_Ico]
  rw [hi, sum_Ico_add']
  have hc := sum_Ico_consecutive f (by omega : 1 ≤ 1 + h) (by omega : 1 + h ≤ N + 1 + h)
  have hd := sum_Ico_consecutive f (by omega : 1 ≤ N + 1) (by omega : N + 1 ≤ N + 1 + h)
  rw [show (∑ n ∈ Ico (1+h) (N+1+h), f n) - ∑ n ∈ Ico 1 (N+1), f n =
      (∑ n ∈ Ico (N+1) (N+1+h), f n) - ∑ n ∈ Ico 1 (1+h), f n by linarith, two_mul]
  exact (abs_sub _ _).trans (add_le_add (he _) (he _))

def shifted (r h : ℕ) (X : ℝ) :=
  (∑ n ∈ Icc 1 ⌊X⌋₊, mask r n * (x X (n+h) : ℝ)) / X

lemma shifted_limit {r : ℕ} (hr : r < 12) (h : ℕ) :
    Tendsto (shifted r h) atTop (𝓝 (s / 12)) := by
  refine transfer (site_limit (Nat.mod_lt (r+h) (by decide : 0 < 12)))
    ((tendsto_const_nhds (x := 2 * (h : ℝ))).div_atTop tendsto_id) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
  let f := fun n => mask ((r+h) % 12) n * (x X n : ℝ)
  have hf (n : ℕ) : |f n| ≤ 1 := by
    rcases x_binary X n with hz | hz <;> simp [f, mask, hz]
    split <;> norm_num
  have he (n : ℕ) : mask r n * (x X (n+h) : ℝ) = f (n+h) := by
    have hm : (n+h) % 12 = (r+h) % 12 ↔ n % 12 = r := by
      constructor
      · intro H
        have HH : n ≡ r [MOD 12] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl h) H
        exact Eq.trans HH (Nat.mod_eq_of_lt hr)
      · intro H
        rw [Nat.add_mod, H, Nat.add_mod r h, Nat.mod_eq_of_lt hr]
    simp only [f, mask, hm]
  unfold shifted site
  simp_rw [he]
  rw [← sub_div, abs_div, abs_of_pos hx]
  exact div_le_div_of_nonneg_right (shift_error f hf _ h) hx.le

def pair (r h : ℕ) (X : ℝ) :=
  ((∑ n ∈ Icc 1 ⌊X⌋₊, if n % 12 = r then x X n * x X (n+h) else 0 : ℤ) : ℝ) / X

def centered (h : ℕ) (X : ℝ) (n : ℕ) := ((x X n : ℝ) - s) * (x X (n+h) : ℝ)

def correlation (r h : ℕ) (X : ℝ) :=
  (∑ n ∈ Icc 1 ⌊X⌋₊, mask r n * centered h X n) / X

lemma pair_zero {r : ℕ} (hr : r < 12) :
    Tendsto (pair r 0) atTop (𝓝 (s / 12)) := by
  apply (site_limit hr).congr
  intro X
  unfold site pair
  rw [Int.cast_sum]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  simp only [Nat.add_zero, apply_ite Int.cast, Int.cast_mul, Int.cast_zero]
  rcases x_binary X n with hz | hz <;> simp [mask, hz]

lemma pair_identity (r h : ℕ) (X : ℝ) :
    pair r h X = correlation r h X + s * shifted r h X := by
  unfold pair correlation shifted
  rw [Int.cast_sum, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n % 12 = r <;> simp [mask, centered, hn]
  ring

lemma pair_positive {r h : ℕ} (hr : r < 12)
    (hc : Tendsto (correlation r h) atTop (𝓝 0)) :
    Tendsto (pair r h) atTop (𝓝 (s^2 / 12)) := by
  have hg := hc.add ((shifted_limit hr h).const_mul s)
  rw [show 0 + s * (s / 12) = s ^ 2 / 12 by ring] at hg
  exact hg.congr fun X => (pair_identity r h X).symm


lemma centered_bound (h : ℕ) (X : ℝ) (n : ℕ) : |centered h X n| ≤ 1 := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hu := Real.log_two_lt_d9
  unfold centered s
  rw [abs_le]
  rcases x_binary X n with hn | hn <;> rcases x_binary X (n+h) with hm | hm <;>
    rw [hn, hm] <;> constructor <;> linarith

lemma smooth_mul_iff {d : ℕ} {X : ℝ} (hd : 0 < d) (hx : (d:ℝ)^2 ≤ X) (n : ℕ) :
    smooth X (d*n) ↔ smooth X n := by
  constructor
  · exact fun hs p hp hdv => hs p hp (dvd_mul_of_dvd_right hdv _)
  · intro hs p hp hdv
    rcases hp.dvd_mul.mp hdv with h | h
    · have hle := Nat.le_of_dvd hd h
      push_cast
      exact le_trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hle) 2) hx
    · exact hs p hp h

lemma x_mul {d : ℕ} {X : ℝ} (hd : 0 < d) (hx : (d:ℝ)^2 ≤ X) (n : ℕ) :
    x X (d*n) = x X n := by
  simp [x, Nat.mul_pos_iff_of_pos_left hd, smooth_mul_iff hd hx]

def Decay : Prop := by
  classical
  exact ∃ (A : ℕ) (ζ : ℝ), 10000 ≤ A ∧ 0 < ζ ∧
    ∀ h : ℕ, 0 < h → ∀ B : ℝ, 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ X : ℝ, Real.exp (L ^ A) ≤ X →
    ∀ f g : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
    (∀ k : ℕ, 0 < k → (k : ℝ) ≤ Real.exp (102 * L) →
      ∀ m n : ℕ, 0 < m → 0 < n → f (k*m) * g (k*n) = f m * g n) →
    (∀ (Y : ℝ) (D : ℕ), X/2 ≤ Y → Y ≤ X * Real.exp (200*L) →
      Real.exp (L ^ (199/200 : ℝ)) / 2 ≤ (D : ℝ) → (D : ℝ) ≤ Real.exp (2*L) →
      ∀ α : ℝ, (∑ v ∈ Finset.Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Finset.Icc 1 D,
        f (v+m) * Complex.exp (((2*Real.pi*α*(m : ℝ) : ℝ) : ℂ)*Complex.I)‖) ≤
        B * Y * (D : ℝ) * L ^ (-2/25 : ℝ)) →
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * g (n+h)‖ ≤ C * X * L ^ (-ζ)
def PhaseBound : Prop := by
  classical
  exact let allowed : (ℕ → ℂ) → Prop := fun u =>
      (∀ n : ℕ, 0 < n → ‖u n‖ = 1) ∧
      (∀ a b : ℕ, 0 < a → 0 < b → u (a*b) = u a * u b) ∧
      ∃ M : ℕ, 0 < M ∧ ∀ a b : ℕ, Nat.Coprime a 6 → Nat.Coprime b 6 →
        a % M = b % M → u a = u b
    ∀ u : ℕ → ℂ, allowed u →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in Filter.atTop,
    ∀ X Y : ℝ, Real.exp (L ^ (10000 : ℕ)) ≤ X → X/2 ≤ Y → Y ≤ X * Real.exp (200*L) →
    ∀ D : ℕ, Real.exp (L ^ (199/200 : ℝ)) / 2 ≤ (D : ℝ) →
      (D : ℝ) ≤ Real.exp (2*L) → ∀ α : ℝ,
    let s : ℝ := 1 - Real.log 2
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0
    let e : ℝ → ℂ := fun t => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    (∑ v ∈ Finset.Icc 1 ⌊Y⌋₊, ‖∑ m ∈ Finset.Icc 1 D,
      ((f (v+m) - s : ℝ) : ℂ) * u (v+m) * e (α * (m : ℝ))‖) ≤
       C * Y * (D : ℝ) * L ^ (-2/25 : ℝ)

def Allowed (u : ℕ → ℂ) : Prop :=
  (∀ n : ℕ, 0 < n → ‖u n‖ = 1) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → u (a*b) = u a * u b) ∧
  ∃ M : ℕ, 0 < M ∧ ∀ a b : ℕ, Nat.Coprime a 6 → Nat.Coprime b 6 →
    a % M = b % M → u a = u b

def twisted (h : ℕ) (u : ℕ → ℂ) (X : ℝ) :=
  (∑ n ∈ Icc 1 ⌊X⌋₊, u n * star (u (n+h)) * (centered h X n : ℂ)) / (X : ℂ)

lemma smooth_label {X : ℝ} (hx : 0 ≤ X) {n : ℕ} (hn : 0 < n) :
    (x X n : ℝ) = if n ∈ Nat.smoothNumbers (⌊√X⌋₊ + 1) then 1 else 0 := by
  have h : n ∈ Nat.smoothNumbers (⌊√X⌋₊ + 1) ↔ smooth X n := by
    simp only [Nat.mem_smoothNumbers', Nat.lt_succ_iff, Nat.le_floor_iff (sqrt_nonneg _), smooth,
      Real.le_sqrt (Nat.cast_nonneg _) hx,Nat.cast_pow]
  simp [x,hn,h]

set_option maxHeartbeats 1600000 in
lemma twisted_decay (d : Decay) (p : PhaseBound) {h : ℕ} (hh : 0 < h)
    {u : ℕ → ℂ} (hu : Allowed u) : Tendsto (twisted h u) atTop (𝓝 0) := by
  obtain ⟨A,ζ,hA,hζ,hd⟩ := d
  obtain ⟨B,hB,hp⟩ := p u hu
  obtain ⟨C,hC,hL⟩ := hd h hh B hB
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have small := (tendsto_rpow_neg_atTop hζ).eventually (gt_mem_nhds (div_pos hε hC))
  obtain ⟨L,hL1,hpL,hdec,hsmall⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hp.and (hL.and small))).exists
  filter_upwards [eventually_ge_atTop (exp (L ^ A)), eventually_ge_atTop (exp (102 * L) ^ 2)]
    with X hx hx'
  have xpos := (exp_pos _).trans_le hx
  let f := fun n : ℕ => if n = 0 then (0 : ℂ) else (((x X n : ℝ) - s : ℝ) : ℂ) * u n
  let g := fun n : ℕ => ((x X n : ℝ) : ℂ) * star (u n)
  have normf (n) : ‖f n‖ ≤ 1 := by
    by_cases hn : n = 0
    · simp [f,hn]
    simp only [f, ite_eq_right hn,norm_mul, hu.1 n (Nat.pos_of_ne_zero hn),mul_one,Complex.norm_real,
      Real.norm_eq_abs,s]
    apply abs_le.mpr
    rcases x_binary X n with h|h <;> constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
  have normg (n) : ‖g n‖ ≤ 1 := by
    by_cases hn : n = 0
    · simp [g,hn,x]
    rcases x_binary X n with h|h <;> simp [g,h,hu.1 n (Nat.pos_of_ne_zero hn)]
  have scale (k : ℕ) (hk : 0 < k) (hk' : (k : ℝ) ≤ exp (102*L)) (m n : ℕ)
      (hm : 0 < m) (hn : 0 < n) : f (k*m) * g (k*n) = f m * g n := by
    have hkx := (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' 2).trans hx'
    have norm : u k * star (u k) = 1 := by
      rw [Complex.star_def,Complex.mul_conj, Complex.normSq_eq_norm_sq, hu.1 k hk]
      simp
    simp only [f,g,ite_eq_right (Nat.mul_pos hk hm).ne',ite_eq_right hm.ne',x_mul hk hkx,hu.2.1 k m hk hm,
      hu.2.1 k n hk hn, star_mul]
    linear_combination (norm) * ((((x X m : ℝ) - s : ℝ) : ℂ) * u m * ((x X n : ℝ) : ℂ) * star (u n))
  have hx0 : exp (L ^ (10000 : ℕ)) ≤ X :=
    (Real.exp_le_exp.mpr (pow_le_pow_right₀ hL1 hA)).trans hx
  have bound := hdec X hx f g normf normg scale (by
    intro Y D hY hY' hD hD' α
    specialize hpL X Y hx0 hY hY' D hD hD' α
    refine le_trans ?_ hpL
    refine le_of_eq (sum_congr rfl fun v hv => congrArg norm (sum_congr rfl fun m hm => ?_))
    have hv' : 0 < v+m := by have := (mem_Icc.mp hv).1; omega
    simp only [f, ite_eq_right hv'.ne',smooth_label xpos.le hv',s,mul_assoc])
  have eq : ∑ n ∈ Icc 1 ⌊X⌋₊, u n * star (u (n+h)) * (centered h X n : ℂ) =
      ∑ n ∈ Icc 1 ⌊X⌋₊, f n * g (n+h) := by
    apply sum_congr rfl
    intro n hn
    have hpos : 0 < n := (mem_Icc.mp hn).1
    simp only [f,g,ite_eq_right hpos.ne',centered,Complex.ofReal_mul]
    ring
  rw [dist_zero_right,twisted,eq,norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos xpos,div_lt_iff₀ xpos]
  refine lt_of_le_of_lt bound ?_
  have hh' : L ^ (-ζ) * C < ε := (lt_div_iff₀ hC).mp hsmall
  convert mul_lt_mul_of_pos_right hh' xpos using 1 <;> ring

set_option maxHeartbeats 1200000 in
lemma corr_decay (d : Decay) (p : PhaseBound) {h r : ℕ} (hh : 0 < h) (hr : r < 12) :
    Tendsto (correlation r h) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,z,u,hu,ha⟩ := Conjectures.Erdos.SmoothTriplesProgressionByMultiplicativeRatioPhases
    h r hh hr (ε/2) (by positivity)
  let T := fun X : ℝ => ∑ i : Fin k, z i * twisted h (u i) X
  have hz : Tendsto T atTop (𝓝 0) := by
    have H := tendsto_finsetSum (f := fun i X => z i * twisted h (u i) X)
      (a := fun _ => (0 : ℂ)) univ (fun i _ => by
        simpa using (twisted_decay d p hh (hu i)).const_mul (z i))
    simpa only [sum_const_zero] using H
  filter_upwards [ha, Metric.tendsto_nhds.mp hz (ε/2) (by positivity),eventually_gt_atTop (0:ℝ)]
    with X hx hT hpos
  let w := fun n => ∑ i, z i * u i n * star (u i (n+h))
  have he : T X = (∑ n ∈ Icc 1 ⌊X⌋₊, w n * (centered h X n : ℂ)) / (X : ℂ) := by
    unfold T twisted w
    simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    ring
  have diff : ‖(correlation r h X : ℂ) - T X‖ ≤ ε / 2 := by
    rw [he,correlation,Complex.ofReal_div,Complex.ofReal_sum,← sub_div,← sum_sub_distrib,
      norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,div_le_iff₀ hpos]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hx)
    intro n _
    rw [Complex.ofReal_mul,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (centered_bound h X n)).trans
      (by simp [mask,w,apply_ite Complex.ofReal])
  rw [dist_zero_right, ← Complex.norm_real]
  rw [dist_zero_right] at hT
  have := norm_le_norm_sub_add (correlation r h X : ℂ) (T X)
  linarith
end SmoothResidue
open SmoothResidue
theorem Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits : (by
  classical
  exact let s : ℝ := 1 - Real.log 2
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let x : ℝ → ℕ → ℤ := fun X n => if 0 < n ∧ S X n then 1 else 0
    ∀ r h : ℕ, r < 12 →
      Filter.Tendsto (fun X : ℝ =>
        ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          if n % 12 = r then x X n * x X (n + h) else 0 : ℤ) : ℝ) / X)
        Filter.atTop (nhds ((if h = 0 then s else s^2) / 12))) := by
  have d : Decay := Conjectures.Erdos.SmoothTriplesDilationPairDecayWeakShortWindow
  have p : PhaseBound := Conjectures.Erdos.SmoothTriplesAllTwelveResidueSmoothPairLimits.Phase
  change ∀ r h : ℕ, r < 12 → Tendsto (pair r h) atTop
    (𝓝 ((if h = 0 then SmoothResidue.s else SmoothResidue.s ^ 2) / 12))
  intro r h hr
  by_cases hh : h = 0
  · subst h
    rw [ite_eq_left rfl]
    exact pair_zero hr
  · rw [ite_eq_right hh]
    exact pair_positive hr (corr_decay d p (Nat.pos_of_ne_zero hh) hr)
