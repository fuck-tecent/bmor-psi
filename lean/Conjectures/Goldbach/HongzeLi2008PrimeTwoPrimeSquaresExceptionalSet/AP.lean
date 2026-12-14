import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.Defs

/-! Extraction of the progression averages from the truncated Ramanujan model.
We also keep the non-unit classes. Each one contains at most one prime,
since such a prime divides the modulus.
-/

namespace HLi

open Finset
open scoped Classical

noncomputable section

namespace AP

def fiber (Y d a : ℕ) : Finset ℕ :=
  (Pr Y).filter (fun p => p % d = a)

def mass (Y d a : ℕ) : ℝ :=
  ∑ p ∈ fiber Y d a, Real.log (p : ℝ)

def mean (Y d a : ℕ) : ℝ :=
  if Nat.Coprime a d then (Y : ℝ) / (d.totient : ℝ) else 0

def matchPair (d n a b : ℕ) : ℝ :=
  if (a ^ 2 + b ^ 2) % d = n % d then 1 else 0

def hit (d m : ℕ) : ℝ :=
  if d ∣ m then 1 else 0

theorem abs_sum_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ) (B : ℝ)
    (h : ∀ i ∈ s, |f i| ≤ B) : |∑ i ∈ s, f i| ≤ (s.card : ℝ) * B := by
  calc
    _ ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, B := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem fiber_eq_of_nonunit {Y d a p : ℕ} (hd : 1 ≤ d)
    (ha : ¬ Nat.Coprime a d) (hp : p ∈ fiber Y d a) :
    p = if a = 0 then d else a := by
  obtain ⟨hpY, he⟩ := mem_filter.mp hp
  have hprime := (mem_filter.mp hpY).2
  have hpd : p ∣ d := by
    by_contra h
    exact ha (he ▸ (ZMod.coprime_mod_iff_coprime p d).2 (hprime.coprime_iff_not_dvd.2 h))
  have hle := Nat.le_of_dvd hd hpd
  rcases hle.lt_or_eq with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at he
    subst a
    rw [ite_eq_right hprime.ne_zero]
  · subst p
    rw [Nat.mod_self] at he
    rw [← he, ite_eq_left rfl]

theorem mass_nonunit {Y d a : ℕ} (hY : 1 ≤ Y) (hd : 1 ≤ d)
    (ha : ¬ Nat.Coprime a d) : |mass Y d a| ≤ Real.log (Y : ℝ) := by
  unfold mass
  rcases (fiber Y d a).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, sum_empty, abs_zero]
    exact Real.log_nonneg (by exact_mod_cast hY)
  · rw [sum_eq_single_of_mem p hp]
    · have hpY := (mem_filter.mp hp).1
      have hle := (mem_Icc.mp (mem_filter.mp hpY).1).2
      have hpos : 1 ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hpY).2.one_lt.le
      rw [abs_of_nonneg (Real.log_nonneg hpos)]
      exact Real.log_le_log (by linarith) (by exact_mod_cast hle)
    · intro b hb hne
      exact (hne ((fiber_eq_of_nonunit hd ha hb).trans
        (fiber_eq_of_nonunit hd ha hp).symm)).elim

theorem mean_bound {Y d : ℕ} (hd : 1 ≤ d) (a : ℕ) : |mean Y d a| ≤ (Y : ℝ) := by
  unfold mean
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by exact_mod_cast (Nat.totient_pos.mpr hd : 1 ≤ d.totient))
  · rw [abs_zero]
    positivity

theorem mass_bounds {Y d : ℕ} {E : ℝ} (hY : 1 ≤ Y) (hd : 1 ≤ d)
    (hE : 1 ≤ E) (heY : E ≤ (Y : ℝ))
    (hap : ∀ a ∈ res d, |mass Y d a - (Y : ℝ) / (d.totient : ℝ)| ≤ E)
    {a : ℕ} (ha : a ∈ range d) :
    |mass Y d a - mean Y d a| ≤ E + Real.log (Y : ℝ) ∧ |mass Y d a| ≤ 2 * (Y : ℝ) := by
  have hY' : 1 ≤ (Y : ℝ) := by exact_mod_cast hY
  by_cases hac : Nat.Coprime a d
  · have e : |mass Y d a - mean Y d a| ≤ E := by
      rw [mean, ite_eq_left hac]
      exact hap a (mem_filter.mpr ⟨ha, hac⟩)
    refine ⟨e.trans (le_add_of_nonneg_right (Real.log_nonneg hY')), ?_⟩
    have h := abs_add_le (mass Y d a - mean Y d a) (mean Y d a)
    rw [sub_add_cancel] at h
    linarith [mean_bound (Y := Y) hd a]
  · have b := mass_nonunit hY hd hac
    rw [mean, ite_eq_right hac, sub_zero]
    constructor
    · linarith
    · linarith [Real.log_le_sub_one_of_pos (show 0 < (Y : ℝ) by linarith)]


theorem regroup (Y : ℕ) {d : ℕ} (hd : 1 ≤ d) (f : ℕ → ℝ) :
    (∑ p ∈ Pr Y, Real.log (p : ℝ) * f (p % d)) =
      ∑ a ∈ range d, mass Y d a * f a := by
  have hm : ∀ p ∈ Pr Y, p % d ∈ range d :=
    fun p _ => mem_range.mpr (Nat.mod_lt p hd)
  rw [← sum_fiberwise_of_maps_to (g := fun p => p % d) hm]
  refine sum_congr rfl fun a _ => ?_
  rw [mass, fiber, sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem hit_eq {p r d n : ℕ} (h : p ^ 2 + r ^ 2 ≤ n) :
    hit d (n - (p ^ 2 + r ^ 2)) = matchPair d n (p % d) (r % d) := by
  have e : ((p % d) ^ 2 + (r % d) ^ 2) % d = (p ^ 2 + r ^ 2) % d :=
    ((Nat.mod_modEq p d).pow 2).add ((Nat.mod_modEq r d).pow 2)
  unfold hit matchPair
  simp only [e, ← Nat.modEq_iff_dvd' h, Nat.ModEq]

theorem corr_hit {Y n d : ℕ} (hd : 1 ≤ d) (hn : 2 * Y ^ 2 < n) :
    corr Y n (hit d) =
      ∑ a ∈ range d, ∑ b ∈ range d, mass Y d a * mass Y d b * matchPair d n a b := by
  let f := fun a => ∑ b ∈ range d, mass Y d b * matchPair d n a b
  have row (p : ℕ) (hp : p ∈ Pr Y) :
      (∑ r ∈ Pr Y, Real.log (p : ℝ) * Real.log (r : ℝ) * hit d (n - (p ^ 2 + r ^ 2))) =
        Real.log (p : ℝ) * f (p % d) := by
    dsimp only [f]
    rw [← regroup Y hd (matchPair d n (p % d)), mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have pp := Nat.pow_le_pow_left (mem_Icc.mp (mem_filter.mp hp).1).2 2
    have rr := Nat.pow_le_pow_left (mem_Icc.mp (mem_filter.mp hr).1).2 2
    rw [hit_eq (p := p) (r := r) (by omega), mul_assoc]
  unfold corr
  rw [sum_congr rfl row, regroup Y hd f]
  exact sum_congr rfl fun a _ => by simp only [f, mul_sum, mul_assoc]

theorem mean_pair (Y n d : ℕ) :
    (∑ a ∈ range d, ∑ b ∈ range d, mean Y d a * mean Y d b * matchPair d n a b) =
    (Y : ℝ)^2 * (rho d n / (d.totient : ℝ)^2) := by
  have hr : rho d n = ∑ a ∈ res d, ∑ b ∈ res d, matchPair d n a b := by
    unfold rho
    rw [← sum_boole, sum_product]
    rfl
  rw [hr, ← mul_div_assoc]
  let C := (Y : ℝ)^2 / (d.totient : ℝ)^2
  have he (x : ℝ) : (Y : ℝ)^2 * x / (d.totient : ℝ)^2 = C * x := by
    dsimp only [C]
    ring
  rw [he, mul_sum]
  unfold res
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : Nat.Coprime a d
  · rw [ite_eq_left ha, mul_sum, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : Nat.Coprime b d
    · simp only [mean, ite_eq_left ha, ite_eq_left hb, C]
      ring
    · simp [mean, hb]
  · simp [mean, ha]


theorem pair_bound {Y d : ℕ} {E : ℝ} (n : ℕ) (hY : 1 ≤ Y) (hd : 1 ≤ d)
    (hE : 1 ≤ E) (heY : E ≤ (Y : ℝ))
    (hap : ∀ a ∈ res d, |mass Y d a - (Y : ℝ) / (d.totient : ℝ)| ≤ E)
    {a b : ℕ} (ha : a ∈ range d) (hb : b ∈ range d) :
    |mass Y d a * mass Y d b * matchPair d n a b -
        mean Y d a * mean Y d b * matchPair d n a b| ≤
      3 * (Y : ℝ) * (E + Real.log (Y : ℝ)) := by
  have ea := (mass_bounds hY hd hE heY hap ha).1
  obtain ⟨eb, mb⟩ := mass_bounds hY hd hE heY hap hb
  have ma := mean_bound (Y := Y) hd a
  have epos := (abs_nonneg _).trans ea
  have nonneg : 0 ≤ 3 * (Y : ℝ) * (E + Real.log (Y : ℝ)) := by positivity
  unfold matchPair
  split
  · rw [mul_one, mul_one]
    refine (abs_sub_le _ (mean Y d a * mass Y d b) _).trans ?_
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    calc
      _ ≤ (E + Real.log (Y : ℝ)) * (2 * (Y : ℝ)) + (Y : ℝ) * (E + Real.log (Y : ℝ)) := add_le_add (mul_le_mul ea mb (abs_nonneg _) epos)
          (mul_le_mul ma eb (abs_nonneg _) (by positivity))
      _ = _ := by ring
  · simpa only [mul_zero, sub_zero, abs_zero] using nonneg

theorem corr_hit_bound {Y n d : ℕ} {E : ℝ} (hY : 1 ≤ Y) (hd : 1 ≤ d)
    (hn : 2 * Y ^ 2 < n) (hE : 1 ≤ E) (heY : E ≤ (Y : ℝ))
    (hap : ∀ a ∈ res d, |mass Y d a - (Y : ℝ) / (d.totient : ℝ)| ≤ E) :
    |corr Y n (hit d) - (Y : ℝ)^2 * (rho d n / (d.totient : ℝ)^2)| ≤
      (d : ℝ)^2 * (3 * (Y : ℝ) * (E + Real.log (Y : ℝ))) := by
  rw [corr_hit hd hn, ← mean_pair, ← sum_sub_distrib, sq, mul_assoc]
  have step (f : ℕ → ℝ) (B : ℝ) (hf : ∀ i ∈ range d, |f i| ≤ B) :
      |∑ i ∈ range d, f i| ≤ (d : ℝ) * B := by
    simpa only [card_range] using abs_sum_bound (range d) f B hf
  apply step
  intro a ha
  rw [← sum_sub_distrib]
  apply step
  intro b hb
  exact pair_bound n hY hd hE heY hap ha hb

theorem corr_linear {ι : Type*} (Y n : ℕ) (s : Finset ι)
    (c : ι → ℝ) (w : ι → ℕ → ℝ) :
    corr Y n (fun m => ∑ i ∈ s, c i * w i m) =
    ∑ i ∈ s, c i * corr Y n (w i) := by
  unfold corr
  rw [show (∑ i ∈ s, c i * ∑ a ∈ Pr Y, ∑ b ∈ Pr Y,
      Real.log (a : ℝ) * Real.log (b : ℝ) * w i (n - (a ^ 2 + b ^ 2))) =
      ∑ a ∈ Pr Y, ∑ i ∈ s, c i * ∑ b ∈ Pr Y,
      Real.log (a : ℝ) * Real.log (b : ℝ) * w i (n - (a ^ 2 + b ^ 2)) from by
        simp only [mul_sum]
        exact sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring


theorem corr_model_expansion (Y n R : ℕ) :
    corr Y n (model R) =
      ∑ q ∈ Icc 1 R, mu q / (q.totient : ℝ) *
        ∑ d ∈ q.divisors, (d : ℝ) * mu (q / d) * corr Y n (hit d) := by
  let w := fun q m : ℕ => ∑ d ∈ q.divisors, (d : ℝ) * mu (q / d) * hit d m
  have h : corr Y n (model R) =
      ∑ q ∈ Icc 1 R, mu q / (q.totient : ℝ) * corr Y n (w q) :=
    corr_linear Y n (Icc 1 R) (fun q => mu q / (q.totient : ℝ)) w
  rw [h]
  refine sum_congr rfl fun q _ => congrArg (fun z => mu q / (q.totient : ℝ) * z) ?_
  exact corr_linear Y n q.divisors (fun d => (d : ℝ) * mu (q / d)) hit

def remainder (Y n d : ℕ) : ℝ :=
  corr Y n (hit d) - (Y : ℝ)^2 * (rho d n / (d.totient : ℝ)^2)

theorem corr_error (Y n R : ℕ) :
    corr Y n (model R) - (Y : ℝ)^2 * (∑ q ∈ Icc 1 R, term q n) =
      ∑ q ∈ Icc 1 R, mu q / (q.totient : ℝ) *
        ∑ d ∈ q.divisors, (d : ℝ) * mu (q / d) * remainder Y n d := by
  rw [corr_model_expansion, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [term, mul_left_comm ((Y : ℝ)^2) (mu q / (q.totient : ℝ)), ← mul_sub, mul_sum,
    ← sum_sub_distrib]
  refine congrArg (fun z => mu q / (q.totient : ℝ) * z) ?_
  refine sum_congr rfl fun d _ => ?_
  dsimp only [remainder]
  ring

theorem abs_mu_le (q : ℕ) : |mu q| ≤ 1 := by
  unfold mu
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))

theorem coeff_bound {q : ℕ} (hq : 1 ≤ q) : |mu q / (q.totient : ℝ)| ≤ 1 := by
  have ht : 1 ≤ (q.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq : 1 ≤ q.totient)
  rw [abs_div, abs_of_nonneg (show 0 ≤ (q.totient : ℝ) by positivity)]
  exact (div_le_self (abs_nonneg _) ht).trans (abs_mu_le q)

theorem sum_over_divisors {Y n R q : ℕ} {B : ℝ} (hq : q ∈ Icc 1 R) (hB : 0 ≤ B)
    (h : ∀ d ∈ Icc 1 R, |remainder Y n d| ≤ (d : ℝ)^2 * B) :
    |mu q / (q.totient : ℝ) *
        ∑ d ∈ q.divisors, (d : ℝ) * mu (q / d) * remainder Y n d| ≤ (R : ℝ)^4 * B := by
  have hq1 := (mem_Icc.mp hq).1
  have hqR := (mem_Icc.mp hq).2
  have sub : q.divisors ⊆ Icc 1 R := by
    intro d hd
    have hdiv := (Nat.mem_divisors.mp hd).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdiv hq1, (Nat.le_of_dvd hq1 hdiv).trans hqR⟩
  have hc : (q.divisors.card : ℝ) ≤ (R : ℝ) := by
    have hcard : q.divisors.card ≤ R := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card sub
    exact_mod_cast hcard
  have hd (d : ℕ) (hmem : d ∈ q.divisors) :
      |(d : ℝ) * mu (q / d) * remainder Y n d| ≤ (R : ℝ)^3 * B := by
    have hdr : (d : ℝ) ≤ (R : ℝ) := by exact_mod_cast (mem_Icc.mp (sub hmem)).2
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (d : ℝ) by positivity)]
    calc
      _ ≤ (R : ℝ) * 1 * ((R : ℝ)^2 * B) :=
        mul_le_mul (mul_le_mul hdr (abs_mu_le _) (abs_nonneg _) (by positivity))
          ((h d (sub hmem)).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hdr 2) hB))
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [abs_mul]
  calc
    _ ≤ 1 * ((q.divisors.card : ℝ) * ((R : ℝ)^3 * B)) :=
      mul_le_mul (coeff_bound hq1) (abs_sum_bound q.divisors _ _ hd) (abs_nonneg _) (by norm_num)
    _ ≤ 1 * ((R : ℝ) * ((R : ℝ)^3 * B)) := by gcongr
    _ = _ := by ring

end AP


theorem corr_model_bound {Y R n : ℕ} {E : ℝ} (hY : 1 ≤ Y) (hR : 1 ≤ R)
    (hn : 2 * Y^2 < n) (hE : 1 ≤ E) (heY : E ≤ (Y : ℝ))
    (hap : ∀ d ∈ Finset.Icc 1 R, ∀ a ∈ res d,
      |(∑ p ∈ (Pr Y).filter (fun p => p % d = a), Real.log (p : ℝ)) -
        (Y : ℝ) / (d.totient : ℝ)| ≤ E) :
    |corr Y n (model R) - (Y : ℝ)^2 * (∑ q ∈ Finset.Icc 1 R, term q n)| ≤
      20 * (R : ℝ)^6 * (Y : ℝ) * (E + Real.log Y) := by
  have hR' : 1 ≤ (R : ℝ) := by exact_mod_cast hR
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  let B := 3 * (Y : ℝ) * (E + Real.log (Y : ℝ))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hrem : ∀ d ∈ Icc 1 R, |AP.remainder Y n d| ≤ (d : ℝ)^2 * B := by
    intro d hd
    exact AP.corr_hit_bound hY (mem_Icc.mp hd).1 hn hE heY (hap d hd)
  rw [AP.corr_error]
  calc
    _ ≤ ((Icc 1 R).card : ℝ) * ((R : ℝ)^4 * B) :=
      AP.abs_sum_bound _ _ _ fun _ hq => AP.sum_over_divisors hq hB hrem
    _ = 3 * (R : ℝ)^5 * (Y : ℝ) * (E + Real.log Y) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      dsimp only [B]
      ring
    _ ≤ _ := by
      have hp : (R : ℝ)^5 ≤ (R : ℝ)^6 := pow_le_pow_right₀ hR' (by decide)
      have ha : 0 ≤ E + Real.log (Y : ℝ) := by positivity
      gcongr
      norm_num

end
end HLi
