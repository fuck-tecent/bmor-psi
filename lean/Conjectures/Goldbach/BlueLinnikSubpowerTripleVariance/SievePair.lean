import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftedForms
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.SieveMoment
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.HarmonicSquarefree

/- ShiftSelDefs -/
section

/-! Divisor form of the smooth Selberg weight. The finite CRT average
can be taken on any period divisible by the first L positive integers. -/

noncomputable section
open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel

def G (u : ℝ → ℝ) (R j : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 R, (ArithmeticFunction.moebius q : ℝ)^2 *
    u (log q / log R)^j / (q.totient : ℝ)

def F (u : ℝ → ℝ) (R : ℕ) (n : ℤ) : ℝ := (Bsum u R n.natAbs)^2 / G u R 2

def divwt (d : ℕ) : ℝ :=
  (ArithmeticFunction.moebius d : ℝ) * d / (d.totient : ℝ)

def factor (s : ℕ) : ℝ :=
  (ArithmeticFunction.moebius s : ℝ)^2 / (s.totient : ℝ)

def coef (u : ℝ → ℝ) (R d : ℕ) : ℝ :=
  divwt d * ∑ s ∈ Icc 1 R,
    if s.Coprime d then factor s * u (log ((d:ℝ)*s) / log R) else 0

def sqCoef (u : ℝ → ℝ) (R q : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R,
    if a.lcm b = q then coef u R a * coef u R b else 0

def series (L : ℕ) (α : ℕ → ℝ) (n : ℤ) : ℝ :=
  ∑ q ∈ Icc 1 L, if (q:ℤ) ∣ n then α q else 0

def bilinear (L : ℕ) (α β : ℕ → ℝ) (P : ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ Icc 1 L, ∑ v ∈ Icc 1 L, (α q:ℂ) * (β v:ℂ) * P q v

def left (u : ℝ → ℝ) (R s : ℕ) (t : ℝ) (a : ℕ) : ℂ :=
  (coef u R a:ℂ) * ∑ g ∈ a.divisors,
    if s.Coprime g then (divwt g:ℂ) * ee (t * (log g / log R)) else 0

def right (R s : ℕ) (t : ℝ) (l : ℕ) : ℂ :=
  if s.Coprime l then (divwt l:ℂ) * ee (t * (log l / log R)) else 0

end GBLin.ShiftSel

end

end

/- ShiftSelCost -/
section

/-!
Uniform cost of the Selberg coefficients in the shifted form. One bound
covers the harmonic sum up to R and the divisor counts up to R².
A pair whose lcm is q lies in the square of the divisor set of q.
-/

noncomputable section
open Finset Real GBLin.ShiftDisp
namespace GBLin.ShiftSel

private theorem mu_le (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

private theorem totient_le_cost {n : ℕ} (hn : 0 < n) :
    (n:ℝ) / n.totient ≤ (n.divisors.card:ℝ) := by
  have ht := Nat.totient_pos.mpr hn
  rw [div_le_iff₀ (by positivity)]
  have h : n ≤ n.divisors.card * n.totient := calc
    _ = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      exact sum_le_sum fun d hd =>
        Nat.le_of_dvd ht (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = _ := by rw [sum_const, smul_eq_mul]
  exact_mod_cast h

private theorem cost_divwt {n : ℕ} (hn : 0 < n) :
    |divwt n| ≤ (n.divisors.card:ℝ) := by
  rw [divwt, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
  exact (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (mu_le n)) (by positivity)).trans
      (totient_le_cost hn)

private theorem cost_factor {n : ℕ} (hn : 0 < n) :
    |factor n| ≤ (n.divisors.card:ℝ) * (1 / (n:ℝ)) := by
  rw [factor, abs_div, abs_pow, Nat.abs_cast]
  have hm := pow_le_one₀ (abs_nonneg _) (mu_le n) (n := 2)
  calc
    _ ≤ (1:ℝ) / n.totient := div_le_div_of_nonneg_right hm (by positivity)
    _ = (n:ℝ) / n.totient * (1/n) := by
      have ht := Nat.totient_pos.mpr hn
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (totient_le_cost hn) (by positivity)

private theorem cost_phase (R s : ℕ) (t : ℝ) {l : ℕ} (hl : 0 < l) :
    ‖right R s t l‖ ≤ (l.divisors.card:ℝ) := by
  unfold right
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖ee (t * (log l / log R))‖ = 1 from
        Dwork.Tau.Mean.Geom.norm_expo _, mul_one]
    exact cost_divwt hl
  · rw [norm_zero]
    positivity

private structure Budget (R : ℕ) (B : ℝ) : Prop where
  one : 1 ≤ B
  div : ∀ n ∈ Icc 1 (R^2), (n.divisors.card : ℝ) ≤ B
  harmonic : (∑ n ∈ Icc 1 R, 1/(n:ℝ)) ≤ B

private theorem Budget.short {R : ℕ} {B : ℝ} (H : Budget R B)
    {n : ℕ} (hn : n ∈ Icc 1 R) : (n.divisors.card : ℝ) ≤ B :=
  H.div n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans (Nat.le_self_pow
    (by decide : 2 ≠ 0) R)⟩)

private theorem Budget.mass {R : ℕ} {B : ℝ} (H : Budget R B) :
    (∑ s ∈ Icc 1 R, |factor s|) ≤ B^2 := by
  have hB := zero_le_one.trans H.one
  calc
    _ ≤ ∑ s ∈ Icc 1 R, B * (1/(s:ℝ)) := by
      refine sum_le_sum fun s hs => (cost_factor (mem_Icc.mp hs).1).trans ?_
      exact mul_le_mul_of_nonneg_right (H.short hs) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sq]
      exact mul_le_mul_of_nonneg_left H.harmonic hB

private theorem Budget.coefficient {R : ℕ} {B : ℝ} (H : Budget R B)
    {u : ℝ → ℝ} (hu : ∀ x, |u x| ≤ 1) {n : ℕ} (hn : n ∈ Icc 1 R) :
    |coef u R n| ≤ B^3 := by
  have hB := zero_le_one.trans H.one
  rw [coef, abs_mul, pow_succ']
  apply mul_le_mul ((cost_divwt (mem_Icc.mp hn).1).trans (H.short hn)) _
    (abs_nonneg _) hB
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ H.mass)
  refine sum_le_sum fun s _ => ?_
  split
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu _)
  · rw [abs_zero]
    exact abs_nonneg _

private theorem Budget.left_cost {R : ℕ} {B : ℝ} (H : Budget R B)
    {u : ℝ → ℝ} (hu : ∀ x, |u x| ≤ 1) (s : ℕ) (t : ℝ) {a : ℕ} (ha : a ∈ Icc 1 R) :
    ‖left u R s t a‖ ≤ B^5 := by
  have hB := zero_le_one.trans H.one
  have he : (∑ g ∈ a.divisors, ‖right R s t g‖) ≤ B^2 := calc
    _ ≤ ∑ _g ∈ a.divisors, B := by
      apply sum_le_sum
      intro g hg
      have hd := Nat.dvd_of_mem_divisors hg
      have hp := (mem_Icc.mp ha).1
      have hg' := Nat.pos_of_dvd_of_pos hd hp
      exact (cost_phase _ _ _ hg').trans
        (H.short (mem_Icc.mpr ⟨hg', (Nat.le_of_dvd hp hd).trans (mem_Icc.mp ha).2⟩))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (H.short ha) hB
  change ‖(coef u R a : ℂ) * ∑ g ∈ a.divisors, right R s t g‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show (5:ℕ) = 3+2 from rfl, pow_add]
  exact mul_le_mul (H.coefficient hu ha) ((norm_sum_le _ _).trans he)
    (norm_nonneg _) (by positivity)

private theorem Budget.square_cost {R : ℕ} {B : ℝ} (H : Budget R B)
    {u : ℝ → ℝ} (hu : ∀ x, |u x| ≤ 1) {q : ℕ} (hq : q ∈ Icc 1 (R^2)) :
    |sqCoef u R q| ≤ B^8 := by
  have hB := zero_le_one.trans H.one
  let f (a : ℕ) : ℝ := if a ∣ q then B^3 else 0
  have hf (a : ℕ) : 0 ≤ f a := by unfold f; split <;> positivity
  have hsum : (∑ a ∈ Icc 1 R, f a) ≤ B^4 := by
    have hs : (Icc 1 R).filter (· ∣ q) ⊆ q.divisors := fun _ h =>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, (show 0 < q from (mem_Icc.mp hq).1).ne'⟩
    have hc : (((Icc 1 R).filter (· ∣ q)).card:ℝ) ≤ B :=
      (Nat.cast_le.mpr (card_le_card hs)).trans (H.div _ hq)
    unfold f
    rw [← sum_filter, sum_const, nsmul_eq_mul, pow_succ' B 3]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  unfold sqCoef
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, f a * f b := by
      refine sum_le_sum fun a ha => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun b hb => ?_)
      split
      next he =>
        have h₁ := he ▸ Nat.dvd_lcm_left a b
        have h₂ := he ▸ Nat.dvd_lcm_right a b
        rw [abs_mul]
        simp only [f, h₁, h₂, ite_true]
        exact mul_le_mul (H.coefficient hu ha) (H.coefficient hu hb)
          (abs_nonneg _) (by positivity)
      next => rw [abs_zero]; exact mul_nonneg (hf a) (hf b)
    _ ≤ _ := by
      simp_rw [← mul_sum, ← sum_mul]
      rw [show (8:ℕ) = 4+4 from rfl, pow_add]
      exact mul_le_mul hsum hsum (sum_nonneg fun a _ => hf a) (by positivity)

private theorem budget_exists (η : ℝ) (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ R : ℕ, 2 ≤ R → Budget R (M * (R:ℝ)^η) := by
  obtain ⟨D, hD, hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow (η / 2)
    (by positivity)
  let M := max D (1 + η⁻¹)
  have hM : 1 ≤ M := hD.trans (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  intro R hR
  have h₁ : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have h₂ := Real.one_le_rpow h₁ hη.le
  refine ⟨one_le_mul_of_one_le_of_one_le hM h₂, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    refine (hdiv n hn₁).trans (mul_le_mul (le_max_left _ _) ?_ (by positivity)
      (zero_le_one.trans hM))
    have hn' : (n:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hn₂
    refine (Real.rpow_le_rpow (by positivity) hn' (by positivity : 0 ≤ η / 2)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by positivity), show ((2 : ℕ):ℝ) * (η / 2) = η by
      push_cast; ring]
  have hh := harmonic_le_one_add_log R
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  simp only [one_div]
  refine hh.trans ?_
  calc
    _ ≤ (1 + η⁻¹) * (R:ℝ)^η :=
      (add_le_add h₂ (Real.log_le_rpow_div (Nat.cast_nonneg R) hη)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem coefficient_cost (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : ℝ → ℝ) (R : ℕ), 2 ≤ R →
      (∀ x : ℝ, |u x| ≤ 1) →
      (∀ q ∈ Icc 1 (R^2), |sqCoef u R q| ≤ C*(R:ℝ)^ε) ∧
      (∀ (s : ℕ) (t : ℝ), ∀ a ∈ Icc 1 R, ‖left u R s t a‖ ≤ C*(R:ℝ)^ε) ∧
      (∀ (s : ℕ) (t : ℝ), ∀ l ∈ Icc 1 R, ‖right R s t l‖ ≤ C*(R:ℝ)^ε) ∧
      (∑ s ∈ Icc 1 R, |factor s|) ≤ C*(R:ℝ)^ε := by
  obtain ⟨M, hM, hm⟩ := budget_exists (ε / 8) (by positivity)
  refine ⟨M^8, one_le_pow₀ hM, ?_⟩
  intro u R hR hu
  let B := M * (R:ℝ)^(ε / 8)
  have H : Budget R B := hm R hR
  have he : B^8 = M^8 * (R:ℝ)^ε := by
    unfold B
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      show ε / 8 * ((8:ℕ):ℝ) = ε by push_cast; ring]
  rw [← he]
  refine ⟨fun _ hq => H.square_cost hu hq, ?_, ?_, ?_⟩
  · exact fun s t a ha => (H.left_cost hu s t ha).trans (pow_le_pow_right₀ H.one (by decide))
  · intro s t l hl
    exact ((cost_phase R s t (mem_Icc.mp hl).1).trans (H.short hl)).trans
      (le_self_pow₀ H.one (by decide : (8:ℕ) ≠ 0))
  · exact H.mass.trans (pow_le_pow_right₀ H.one (by decide))

end GBLin.ShiftSel

end

end

/- ShiftSelBasic -/
section

/-! Ramanujan expansion into Selberg coefficients. A divisor d of (q,n)
amounts to a divisor of n and the complementary factor s = q/d. -/
noncomputable section
namespace GBLin.ShiftSel
open Finset ArithmeticFunction ShiftDisp

private theorem gcd_divisors_switch (R n : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ q ∈ Icc 1 R, ∑ d ∈ (q.gcd n).divisors, f q d =
    ∑ d ∈ (Icc 1 R).filter (· ∣ n), ∑ s ∈ Icc 1 (R/d), f (d*s) d := by
  have hdiv (q : ℕ) (hq : q ∈ Icc 1 R) :
      (q.gcd n).divisors = ((Icc 1 R).filter (· ∣ n)).filter (· ∣ q) := by
    obtain ⟨hq, hqR⟩ := mem_Icc.mp hq
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdq,hdn⟩,_⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdq hq, (Nat.le_of_dvd hq hdq).trans hqR⟩,hdn⟩,hdq⟩
    · rintro ⟨⟨_,hdn⟩,hdq⟩
      exact ⟨⟨hdq,hdn⟩,(Nat.gcd_pos_of_pos_left n hq).ne'⟩
  calc
    _ = ∑ q ∈ Icc 1 R, ∑ d ∈ (Icc 1 R).filter (· ∣ n), if d ∣ q then f q d else 0 := by
      refine sum_congr rfl fun q hq => ?_
      rw [hdiv q hq, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hd0 := (mem_Icc.mp (mem_filter.mp hd).1).1
      rw [← sum_filter]
      symm
      refine sum_nbij' (fun s => d*s) (fun q => q/d) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro s hs
        obtain ⟨hs,hsR⟩ := mem_Icc.mp hs
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd0 hs, ?_⟩, dvd_mul_right _ _⟩
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd0).mp hsR
      · intro q hq
        obtain ⟨hq,hdq⟩ := mem_filter.mp hq
        obtain ⟨hq,hqR⟩ := mem_Icc.mp hq
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq hdq) hd0, Nat.div_le_div_right hqR⟩
      · exact fun s _ => Nat.mul_div_cancel_left s hd0
      · exact fun _ hq => Nat.mul_div_cancel' (mem_filter.mp hq).2

private theorem Bsum_expand (u : ℝ → ℝ) (R n : ℕ) :
    Bsum u R n =
    ∑ d ∈ (Icc 1 R).filter (· ∣ n), ∑ s ∈ Icc 1 (R/d),
      (moebius (d*s):ℝ) * ((moebius s:ℝ)*d) * u (Real.log (d*s:ℕ) / Real.log R) /
        ((d*s).totient:ℝ) := by
  simp only [Bsum,ramSum,Int.cast_sum,Int.cast_mul,Int.cast_natCast, mul_sum, sum_mul, sum_div]
  rw [gcd_divisors_switch]
  refine sum_congr rfl fun d hd => ?_
  simp only [Nat.mul_div_cancel_left _ (show 0 < d from (mem_Icc.mp (mem_filter.mp hd).1).1)]

private theorem divisor_factor (d s : ℕ) (y : ℝ) :
    (moebius (d*s):ℝ) * ((moebius s:ℝ)*d) * y / ((d*s).totient:ℝ) =
      divwt d * (if s.Coprime d then factor s * y else 0) := by
  by_cases hc : s.Coprime d
  · rw [ite_eq_left hc, isMultiplicative_moebius.map_mul_of_coprime hc.symm,
      Nat.totient_mul hc.symm, Int.cast_mul, Nat.cast_mul, divwt, factor, div_mul_eq_div_div]
    ring
  · have hs : ¬ Squarefree (d*s) := fun h => hc (Nat.coprime_of_squarefree_mul h).symm
    rw [ite_eq_right hc, moebius_eq_zero_of_not_squarefree hs]
    simp

private theorem cutoff_zero {R d s : ℕ} {u : ℝ → ℝ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hd : R ≤ d*s) :
    u (Real.log ((d:ℝ)*s) / Real.log R) = 0 := by
  have hR1 : (1:ℝ) < R := by exact_mod_cast hR
  apply hu
  exact (one_le_div (Real.log_pos hR1)).mpr
    (Real.log_le_log (by positivity) (by exact_mod_cast hd))

private theorem coef_shorten {R d : ℕ} {u : ℝ → ℝ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (hd : 1 ≤ d) :
    coef u R d = ∑ s ∈ Icc 1 (R/d), (moebius (d*s):ℝ) *
      ((moebius s:ℝ)*d) * u (Real.log (d*s:ℕ) / Real.log R) / ((d*s).totient:ℝ) := by
  rw [coef, mul_sum]
  symm
  simp only [divisor_factor, Nat.cast_mul]
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_self R d)) ?_
  intro s hs hnot
  have hbad : ¬ s ≤ R/d := fun he => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,he⟩)
  rw [Nat.le_div_iff_mul_le hd, mul_comm] at hbad
  rw [cutoff_zero hR hu (le_of_not_ge hbad)]
  simp

theorem Bsum_coef_nat {R : ℕ} {u : ℝ → ℝ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (n : ℕ) :
    Bsum u R n = ∑ d ∈ (Icc 1 R).filter (· ∣ n), coef u R d := by
  rw [Bsum_expand]
  exact sum_congr rfl fun _ hd => (coef_shorten hR hu (mem_Icc.mp (mem_filter.mp hd).1).1).symm

theorem divwt_mul {g l : ℕ} (hc : g.Coprime l) :
    divwt (g*l) = divwt g * divwt l := by
  rw [divwt, divwt, divwt, isMultiplicative_moebius.map_mul_of_coprime hc,
    Nat.totient_mul hc, Int.cast_mul, Nat.cast_mul, Nat.cast_mul, div_mul_eq_div_div]
  ring

theorem coef_of_not_squarefree (u : ℝ → ℝ) (R : ℕ) {d : ℕ} (hd : ¬ Squarefree d) :
    coef u R d = 0 := by
  simp [coef, divwt, moebius_eq_zero_of_not_squarefree hd]

theorem coef_of_large {R : ℕ} {u : ℝ → ℝ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) {d : ℕ} (hd : R ≤ d) : coef u R d = 0 := by
  rw [coef, sum_eq_zero, mul_zero]
  intro s hs
  have he : R ≤ d*s := hd.trans (Nat.le_mul_of_pos_right d (mem_Icc.mp hs).1)
  rw [cutoff_zero hR hu he]
  simp

theorem bsum_series (u : ℝ → ℝ) {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (n : ℤ) :
    Bsum u R n.natAbs = series R (coef u R) n := by
  rw [Bsum_coef_nat hR hu, sum_filter, series]
  refine sum_congr rfl fun d _ => ?_
  simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

theorem coef_zero (u : ℝ → ℝ) {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) {d : ℕ} (hd : R < d) :
    coef u R d = 0 := coef_of_large hR hu hd.le

theorem coef_mul (u : ℝ → ℝ) (R : ℕ) {g l : ℕ} (hc : g.Coprime l) :
    coef u R (g*l) = divwt g * divwt l * ∑ s ∈ Icc 1 R,
      if s.Coprime g ∧ s.Coprime l then
        factor s * u (Real.log ((g:ℝ)*l*s) / Real.log R) else 0 := by
  simp only [coef, divwt_mul hc, Nat.coprime_mul_iff_right, Nat.cast_mul]

end GBLin.ShiftSel

end

end

/- ShiftSelPhase -/
section

/-! Splitting the smooth cutoff in the product g l s. The auxiliary index
s remains in a finite sum; the Fourier variable is common to both factors. -/

noncomputable section
open Finset Real MeasureTheory GBLin.ShiftDisp
namespace GBLin.ShiftSel

theorem ee_norm (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  convert Complex.norm_exp_ofReal_mul_I (2*π*t) using 2
  push_cast
  ring_nf

private theorem ee_mul (s t : ℝ) : ee (s+t) = ee s * ee t := by
  unfold ee
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem phase_decomp {g l s : ℕ} (hg : 0 < g) (hl : 0 < l) (hs : 0 < s)
    (R : ℕ) (t : ℝ) :
    ee (t * (log ((g:ℝ)*l*s) / log R)) =
      ee (t * (log s / log R)) * ee (t * (log g / log R)) * ee (t * (log l / log R)) := by
  rw [← ee_mul,← ee_mul,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
  congr 1
  ring

private def active (R s g l : ℕ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if s.Coprime g ∧ s.Coprime l then
    (divwt g:ℂ) * divwt l * (ψ t * ee (t * (log ((g:ℝ)*l*s) / log R)))
  else 0

private theorem active_int {ψ : ℝ → ℂ} (hp : Integrable ψ) (R s g l : ℕ) :
    Integrable (active R s g l ψ) := by
  unfold active
  split_ifs with h
  · apply Integrable.const_mul
    apply hp.mul_bdd (c := 1)
    · exact Continuous.aestronglyMeasurable (by unfold ee; fun_prop)
    · exact Filter.Eventually.of_forall (fun _ => (ee_norm _).le)
  · exact integrable_zero _ _ _

private theorem active_inverse {u : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hi : ∀ x : ℝ, (u x : ℂ) = ∫ t : ℝ, ψ t * ee (t*x)) (R s g l : ℕ) :
    (∫ t, active R s g l ψ t) = (divwt g:ℂ)*divwt l *
      (if s.Coprime g ∧ s.Coprime l then (u (log ((g:ℝ)*l*s) / log R):ℂ) else 0) := by
  unfold active
  split_ifs with h
  · rw [hi,integral_const_mul]
  · simp

def paired (u : ℝ → ℝ) (R s a l : ℕ) (ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (ψ t * ee (t * (log s / log R))) * (left u R s t a * right R s t l)

private theorem paired_eq (u : ℝ → ℝ) (R a : ℕ) {s l : ℕ} (ψ : ℝ → ℂ)
    (hs : 0 < s) (hl : 0 < l) (t : ℝ) :
    paired u R s a l ψ t = (coef u R a:ℂ) * ∑ g ∈ a.divisors, active R s g l ψ t := by
  unfold paired left right
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun g hg => ?_
  unfold active
  rw [phase_decomp (Nat.pos_of_mem_divisors hg) hl hs]
  split_ifs <;> first | ring1 | tauto

theorem paired_integrable (u : ℝ → ℝ) (R a : ℕ) {s l : ℕ} {ψ : ℝ → ℂ}
    (hp : Integrable ψ) (hs : 0 < s) (hl : 0 < l) :
    Integrable (paired u R s a l ψ) := by
  rw [show paired u R s a l ψ = _ from funext (paired_eq u R a ψ hs hl)]
  exact (integrable_finsetSum _ (fun g _ => active_int hp R s g l)).const_mul _

theorem paired_inverse {u : ℝ → ℝ} {ψ : ℝ → ℂ}
    (hp : Integrable ψ) (hi : ∀ x : ℝ, (u x : ℂ) = ∫ t : ℝ, ψ t * ee (t*x))
    (R : ℕ) {a l : ℕ} (hl : 0 < l) (hc : a.Coprime l) :
    (∑ s ∈ Icc 1 R, (factor s:ℂ) * ∫ t, paired u R s a l ψ t) =
      (coef u R a:ℂ) * ∑ g ∈ a.divisors, (coef u R (g*l):ℂ) := by
  calc
    _ = ∑ s ∈ Icc 1 R, ∑ g ∈ a.divisors,
          (coef u R a:ℂ) * ((factor s:ℂ) * ∫ t, active R s g l ψ t) := by
      refine sum_congr rfl fun s hs => ?_
      have hs' : 0 < s := (mem_Icc.mp hs).1
      simp only [paired_eq u R a ψ hs' hl,integral_const_mul]
      rw [integral_finsetSum _ (fun g _ => active_int hp R s g l)]
      simp only [mul_sum]
      exact sum_congr rfl fun g _ => by ring
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun g hg => ?_
      rw [coef_mul u R (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors hg) hc)]
      push_cast
      simp only [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [active_inverse hi]
      split <;> push_cast <;> ring

end GBLin.ShiftSel

end

end

/- ShiftSelReindex -/
section

/-! LCM grouping for the square of a Selberg divisor sum, and separation of
the common factor using the squarefree support of the second coefficient. -/

noncomputable section
namespace GBLin.ShiftSel
open Finset

private theorem lcm_pairing {K : Type} [Semiring K] (R : ℕ) (f P : ℕ → K) :
    (∑ v ∈ Icc 1 (R^2),
      (∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R,
        if a.lcm b = v then f a * f b else 0) * P v) =
      ∑ a ∈ Icc 1 R, ∑ b ∈ Icc 1 R, f a * f b * P (a.lcm b) := by
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨ha, ha'⟩ := mem_Icc.mp ha
  obtain ⟨hb, hb'⟩ := mem_Icc.mp hb
  have hm : a.lcm b ∈ Icc 1 (R^2) := mem_Icc.mpr
    ⟨Nat.lcm_pos ha hb, (Nat.lcm_le_mul ha hb).trans (by rw [sq]; exact Nat.mul_le_mul ha' hb')⟩
  rw [sum_ite_eq, ite_eq_left hm]

theorem sq_series (u : ℝ → ℝ) {R : ℕ} (_hR : 2 ≤ R) (n : ℤ) :
    series (R^2) (sqCoef u R) n = (series R (coef u R) n)^2 := by
  calc
    _ = ∑ v ∈ Icc 1 (R^2), sqCoef u R v * (if (v:ℤ) ∣ n then (1:ℝ) else 0) := by
      simp only [series, mul_ite, mul_one, mul_zero]
    _ = _ := by
      unfold sqCoef
      rw [lcm_pairing, series, sq, sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]
      by_cases ha : a ∣ n.natAbs <;> by_cases hb : b ∣ n.natAbs <;> simp [ha, hb]

private theorem gcd_recover {a g l : ℕ} (hg : g ∈ a.divisors) (hc : a.Coprime l) :
    (g*l).gcd a = g := by
  rw [Nat.Coprime.gcd_mul_right_cancel _ hc.symm, Nat.gcd_eq_left (Nat.mem_divisors.mp hg).1]

private theorem lcm_recover {a b : ℕ} (ha : 0 < a) :
    a.lcm b = a * (b / b.gcd a) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right b ha)
  rw [Nat.gcd_comm b a, Nat.gcd_mul_lcm, mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

private theorem reindex_row {a R : ℕ} (ha : 0 < a) (f P : ℕ → ℂ)
    (hz : ∀ d : ℕ, R < d → f d = 0)
    (hs : ∀ d : ℕ, ¬ Squarefree d → f d = 0) :
    (∑ b ∈ Icc 1 R, f a * f b * P (a.lcm b)) =
      ∑ l ∈ Icc 1 R, if a.Coprime l then f a * (∑ g ∈ a.divisors, f (g*l)) * P (a*l)
        else 0 := by
  rw [← sum_filter]
  simp only [mul_sum, sum_mul]
  rw [← sum_product']
  refine sum_bij_ne_zero (fun b _ _ => (b / b.gcd a, b.gcd a)) ?_ ?_ ?_ ?_
  · intro b hb hne
    obtain ⟨hb, hb'⟩ := mem_Icc.mp hb
    have hsf : Squarefree b := by
      by_contra h
      exact hne (by rw [hs b h, mul_zero, zero_mul])
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.div_pos (Nat.gcd_le_left a hb) (Nat.gcd_pos_of_pos_right b ha),
        (Nat.div_le_self _ _).trans hb'⟩, (Nat.coprime_div_gcd_of_squarefree hsf).symm⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, ha.ne'⟩⟩
  · intro b _ _ b' _ _ heq
    have h := congrArg (fun p : ℕ × ℕ => p.2*p.1) heq
    simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] using h
  · rintro ⟨l,g⟩ hlg hne
    obtain ⟨hl, hg⟩ := mem_product.mp hlg
    obtain ⟨hl, hc⟩ := mem_filter.mp hl
    have hgc := gcd_recover hg hc
    have hgl : g * l ∈ Icc 1 R := by
      refine mem_Icc.mpr ⟨Nat.mul_pos (Nat.pos_of_mem_divisors hg) (mem_Icc.mp hl).1, ?_⟩
      by_contra! h
      exact hne (by simp only [hz _ h, mul_zero, zero_mul])
    refine ⟨g*l, hgl, ?_, ?_⟩
    · rw [lcm_recover ha, hgc, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hg)]
      exact hne
    · rw [hgc, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hg)]
  · intro b _ _
    simp only [lcm_recover ha, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

theorem sq_reindex (u : ℝ → ℝ) {R : ℕ} (_hR : 2 ≤ R)
    (hz : ∀ d : ℕ, R < d → coef u R d = 0)
    (hs : ∀ d : ℕ, ¬ Squarefree d → coef u R d = 0) (P : ℕ → ℂ) :
    (∑ v ∈ Icc 1 (R^2), (sqCoef u R v:ℂ) * P v) =
      ∑ a ∈ Icc 1 R, ∑ l ∈ Icc 1 R,
        if a.Coprime l then
          (coef u R a:ℂ) * (∑ g ∈ a.divisors, (coef u R (g*l):ℂ)) * P (a*l)
        else 0 := by
  simp only [sqCoef, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Complex.ofReal_mul]
  rw [lcm_pairing]
  refine sum_congr rfl fun a ha => reindex_row (R := R) (mem_Icc.mp ha).1 (fun d => (coef u R d : ℂ)) P ?_ ?_
  · intro d hd
    rw [hz d hd, Complex.ofReal_zero]
  · intro d hd
    rw [hs d hd, Complex.ofReal_zero]

end GBLin.ShiftSel

end

end

/- ShiftSelSplit -/
section

/-! Exact separation for a completely arbitrary two-variable test. -/

noncomputable section
open Finset Real MeasureTheory GBLin.ShiftDisp
namespace GBLin.ShiftSel

private def triples (R : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 (R^2) ×ˢ Icc 1 R ×ˢ Icc 1 R

private def weight (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) (z : ℕ × ℕ × ℕ) : ℂ :=
  if z.2.1.Coprime z.2.2 then (α z.1:ℂ) * P z.1 (z.2.1*z.2.2) else 0

private theorem reindex_test (u : ℝ → ℝ) {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    bilinear (R^2) α (sqCoef u R) P =
      ∑ z ∈ triples R, weight α P z *
        ((coef u R z.2.1:ℂ) * ∑ g ∈ z.2.1.divisors, (coef u R (g*z.2.2):ℂ)) := by
  unfold bilinear triples weight
  simp only [sum_product]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_assoc (α q:ℂ), ← mul_sum]
  rw [sq_reindex u hR (fun _ hd => coef_zero u hR hu hd)
    (fun _ hd => coef_of_not_squarefree u R hd) (P q)]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  split <;> ring

def separated (u : ℝ → ℝ) (R s : ℕ) (ψ : ℝ → ℂ) (α : ℕ → ℝ)
    (P : ℕ → ℕ → ℂ) (t : ℝ) : ℂ :=
  ψ t * ee (t * (log s / log R)) *
    ShiftSum.restricted P (R^2) R (fun q => (α q:ℂ)) (left u R s t) (right R s t)

private theorem separate_integral (u : ℝ → ℝ) (R : ℕ) {s : ℕ}
    (hs : 0 < s) {ψ : ℝ → ℂ} (hp : Integrable ψ)
    (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    (∫ t, separated u R s ψ α P t) =
      ∑ z ∈ triples R, weight α P z * ∫ t, paired u R s z.2.1 z.2.2 ψ t := by
  have hf (z) (hz : z ∈ triples R) :
      Integrable (fun t => weight α P z * paired u R s z.2.1 z.2.2 ψ t) := by
    have hl := (mem_Icc.mp (mem_product.mp (mem_product.mp hz).2).2).1
    exact (paired_integrable u R z.2.1 hp hs hl).const_mul _
  rw [← show (∫ t, ∑ z ∈ triples R, weight α P z * paired u R s z.2.1 z.2.2 ψ t) =
      ∑ z ∈ triples R, weight α P z * ∫ t, paired u R s z.2.1 z.2.2 ψ t by
    rw [integral_finsetSum _ hf]
    exact sum_congr rfl fun _ _ => integral_const_mul _ _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  unfold triples weight paired separated ShiftSum.restricted
  simp only [sum_product,mul_sum]
  refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_congr rfl fun l _ => ?_
  split <;> ring

theorem split_test {u : ℝ → ℝ} {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0)
    {ψ : ℝ → ℂ} (hp : Integrable ψ)
    (hi : ∀ x : ℝ, (u x : ℂ) = ∫ t : ℝ, ψ t * ee (t*x))
    (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    bilinear (R^2) α (sqCoef u R) P =
      ∑ s ∈ Icc 1 R, (factor s:ℂ) * ∫ t, separated u R s ψ α P t := by
  rw [reindex_test u hR hu]
  calc
    _ = ∑ z ∈ triples R, ∑ s ∈ Icc 1 R,
        (factor s:ℂ) * (weight α P z * ∫ t, paired u R s z.2.1 z.2.2 ψ t) := by
      refine sum_congr rfl fun z hz => ?_
      by_cases h : z.2.1.Coprime z.2.2
      · have hl := (mem_Icc.mp (mem_product.mp (mem_product.mp hz).2).2).1
        rw [← paired_inverse hp hi R hl h,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      · have hw : weight α P z = 0 := by simp [weight,h]
        simp only [hw,zero_mul,mul_zero,sum_const_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      rw [separate_integral u R (mem_Icc.mp hs).1 hp,mul_sum]

end GBLin.ShiftSel

end

end

/- ShiftSelLift -/
section

/-! Two divisor series on the integers. The finite mean over a common
period is exactly the main term of the shifted progression sum. -/

noncomputable section
open Finset MeasureTheory
open scoped SchwartzMap
namespace GBLin.ShiftSel

private theorem count_class {m : ℕ} (hm : 0 < m) (r : ℤ) (u : ℕ) :
    (∑ j ∈ range (m * u), if (m:ℤ) ∣ (j:ℤ) - r then (1:ℝ) else 0) = u := by
  let s := (r % (m:ℤ)).toNat
  have hr0 := Int.emod_nonneg r (by positivity : (m:ℤ) ≠ 0)
  have hrs := Int.emod_lt_of_pos r (by positivity : (0:ℤ) < m)
  have hs : s < m := by unfold s; omega
  have he : ∀ j : ℕ, ((m:ℤ) ∣ (j:ℤ) - r) ↔ j % m = s := by
    intro j
    rw [← Int.modEq_iff_dvd, Int.ModEq, ← Int.natCast_emod]
    unfold s
    omega
  simp only [he]
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.cast_succ]
    congr 1
    simp only [Nat.mul_add_mod]
    rw [sum_eq_single_of_mem s (mem_range.mpr hs)]
    · simp [Nat.mod_eq_of_lt hs]
    · intro j hj hne
      rw [Nat.mod_eq_of_lt (mem_range.mp hj), ite_eq_right hne]

private theorem crt_loc {q v : ℕ} {h : ℤ} (hgh : (q.gcd v:ℤ) ∣ h) :
    ∃ r : ℤ, ∀ n : ℤ, ((q:ℤ) ∣ n ∧ (v:ℤ) ∣ n + h) ↔ (q.lcm v:ℤ) ∣ n - r := by
  obtain ⟨k, rfl⟩ := hgh
  let r := (q:ℤ) * (-(q.gcdA v) * k)
  have hq : (q:ℤ) ∣ r := dvd_mul_right _ _
  have hv : (v:ℤ) ∣ r + (q.gcd v:ℤ) * k := by
    refine ⟨q.gcdB v * k, ?_⟩
    unfold r
    rw [Nat.gcd_eq_gcd_ab]
    ring
  refine ⟨r, fun n => ?_⟩
  rw [← dvd_sub_left hq, ← dvd_sub_left hv, add_sub_add_right_eq_sub]
  simp only [Int.natCast_dvd, Nat.lcm_dvd_iff]

theorem density_eq {q v T : ℕ} (hq : 1 ≤ q) (hv : 1 ≤ v)
    (hT : 1 ≤ T) (hqt : q ∣ T) (hvt : v ∣ T) (h : ℤ) :
    ShiftSum.density h q v =
      (∑ j ∈ range T, if (q:ℤ) ∣ j ∧ (v:ℤ) ∣ (j:ℤ) + h then (1:ℝ) else 0) / T := by
  unfold ShiftSum.density
  split_ifs with hgh
  · obtain ⟨r, hr⟩ := crt_loc hgh
    simp only [hr]
    obtain ⟨u, rfl⟩ := Nat.lcm_dvd hqt hvt
    rw [count_class (Nat.lcm_pos hq hv)]
    have hqt' : (0:ℝ) < q := by positivity
    have hvt' : (0:ℝ) < v := by positivity
    have ht' : (0:ℝ) < (↑(q.lcm v * u:ℕ):ℝ) := by exact_mod_cast hT
    apply (div_eq_div_iff (by positivity) ht'.ne').mpr
    push_cast
    rw [← mul_assoc, ← Nat.cast_mul, Nat.gcd_mul_lcm]
    push_cast
    ring
  · have hn : ∀ j : ℕ, ¬ ((q:ℤ) ∣ j ∧ (v:ℤ) ∣ (j:ℤ) + h) := by
      rintro j ⟨hj, hj'⟩
      apply hgh
      have h1 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q v)).trans hj
      have h2 := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q v)).trans hj'
      simpa only [add_sub_cancel_left] using dvd_sub h2 h1
    simp [hn]


private theorem finite_lift {ι : Type} (S : Finset ι) (n : ι → ℤ) (W : ι → ℂ)
    (L : ℕ) (h : ℤ) (α β : ℕ → ℝ) :
    bilinear L α β (fun q v => ∑ i ∈ S,
      if (q:ℤ) ∣ n i ∧ (v:ℤ) ∣ n i + h then W i else 0) =
      ∑ i ∈ S, W i * (series L α (n i) : ℂ) * (series L β (n i + h) : ℂ) := by
  unfold bilinear series
  simp only [Complex.ofReal_sum, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := S)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => ?_
  by_cases hq : (q:ℤ) ∣ n i <;> by_cases hv : (v:ℤ) ∣ n i + h <;>
    simp [hq, hv]
  ring

private theorem actual_lift (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    {X L : ℕ} (hX : 1 ≤ X) (h : ℤ) (α β : ℕ → ℝ) :
    bilinear L α β (ShiftSum.actual w X h) =
      ∑' n : ℤ, w ((n:ℝ)/X) * (series L α n : ℂ) * (series L β (n+h):ℂ) := by
  let S := Icc (-(2*(X:ℤ))) (2*X)
  have hw' : ∀ n : ℤ, n ∉ S → w ((n:ℝ)/X) = 0 := by
    intro n hn
    by_contra hne
    have hz : 0 < (X:ℝ) := by positivity
    have hb := hw _ hne
    rw [abs_div, abs_of_pos hz, div_le_iff₀ hz] at hb
    have hbn : |n| ≤ 2*(X:ℤ) := by exact_mod_cast hb
    exact hn (mem_Icc.mpr (abs_le.mp hbn))
  rw [tsum_eq_sum (s := S) (fun n hn => by rw [hw' n hn, zero_mul, zero_mul])]
  rw [← finite_lift S (fun n : ℤ => n) (fun n => w ((n:ℝ)/X)) L h α β]
  congr 1
  funext q v
  apply tsum_eq_sum
  intro n hn
  simp [hw' n hn]

private theorem main_lift {L T : ℕ} (hT : 1 ≤ T)
    (hm : ∀ d ∈ Icc 1 L, d ∣ T) (h : ℤ) (α β : ℕ → ℝ) (C : ℂ) :
    bilinear L α β (fun q v => C * (ShiftSum.density h q v:ℂ)) =
      C * ((∑ j ∈ range T, series L α j * series L β ((j:ℤ)+h):ℝ) / T : ℝ) := by
  calc
    _ = bilinear L α β (fun q v => ∑ j ∈ range T,
        if (q:ℤ) ∣ j ∧ (v:ℤ) ∣ (j:ℤ) + h then C / T else 0) := by
        unfold bilinear
        refine sum_congr rfl fun q hq => sum_congr rfl fun v hv => ?_
        dsimp only
        apply congrArg ((α q:ℂ) * (β v:ℂ) * ·)
        rw [density_eq (mem_Icc.mp hq).1 (mem_Icc.mp hv).1 hT (hm q hq) (hm v hv)]
        simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
          sum_div, mul_sum]
        apply sum_congr rfl
        intro j _
        split <;> simp [div_eq_mul_inv]
    _ = _ := by
        rw [finite_lift (range T) (fun j : ℕ => (j:ℤ)) (fun _ => C / T) L h α β]
        simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
          Complex.ofReal_mul, sum_div, mul_sum]
        exact sum_congr rfl fun _ _ => by ring

theorem lift (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    {X L T : ℕ} (hX : 1 ≤ X) (hT : 1 ≤ T)
    (hm : ∀ d ∈ Icc 1 L, d ∣ T) (h : ℤ) (α β : ℕ → ℝ) :
    bilinear L α β (ShiftSum.err w X h) =
      (∑' n : ℤ, w ((n:ℝ)/X) * (series L α n : ℂ) * (series L β (n+h):ℂ)) -
        (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
          series L α j * series L β ((j:ℤ)+h):ℝ) / T : ℝ) := by
  rw [← actual_lift (L := L) w hw hX h α β,
    ← main_lift hT hm h α β ((X:ℂ) * (∫ t:ℝ, w t))]
  unfold bilinear ShiftSum.err
  simp only [mul_sub, sum_sub_distrib, mul_right_comm (X:ℂ) _ (∫ t : ℝ, w t)]

end GBLin.ShiftSel

end

end

/- ShiftSelTransfer -/
section

/-! Transfer of a uniform bound on the separated model to the smooth
square, paying only the Fourier mass and the coefficient bounds. -/

noncomputable section
open Filter Finset Real MeasureTheory GBLin.ShiftDisp
open scoped SchwartzMap
namespace GBLin.ShiftSel

theorem transfer {u : ℝ → ℝ} {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0)
    {ψ : ℝ → ℂ} (hp : Integrable ψ)
    (hi : ∀ x : ℝ, (u x : ℂ) = ∫ t : ℝ, ψ t * ee (t*x))
    {α : ℕ → ℝ} {P : ℕ → ℕ → ℂ} {D Y : ℝ} (hd : 0 ≤ D) (hy : 0 ≤ Y)
    (hα : ∀ q ∈ Icc 1 (R^2), |α q| ≤ D)
    (hl : ∀ (s : ℕ) (t : ℝ), ∀ a ∈ Icc 1 R, ‖left u R s t a‖ ≤ D)
    (hr : ∀ (s : ℕ) (t : ℝ), ∀ l ∈ Icc 1 R, ‖right R s t l‖ ≤ D)
    (hf : (∑ s ∈ Icc 1 R, |factor s|) ≤ D)
    (hs : ∀ α β γ : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) →
      ‖ShiftSum.restricted P (R^2) R α β γ‖ ≤ Y) :
    ‖bilinear (R^2) α (sqCoef u R) P‖ ≤ (∫ t, ‖ψ t‖) * D^4 * Y := by
  have hα' (q : ℕ) (hq : q ∈ Icc 1 (R^2)) : ‖(α q:ℂ)‖ ≤ D := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hα q hq
  have step (s : ℕ) : ‖∫ t, separated u R s ψ α P t‖ ≤
      (∫ t, ‖ψ t‖) * (D*D*D*Y) := by
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hp.norm.mul_const _)
    refine Eventually.of_forall fun t => ?_
    rw [separated,norm_mul,norm_mul,ee_norm,mul_one]
    exact mul_le_mul_of_nonneg_left
      (ShiftSum.amplify hs hd hd hd _ _ _ hα' (hl s t) (hr s t)) (norm_nonneg _)
  rw [split_test hR hu hp hi]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ Icc 1 R, |factor s| * ((∫ t, ‖ψ t‖) * (D*D*D*Y)) := by
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (step s) (abs_nonneg _)
    _ ≤ D * ((∫ t, ‖ψ t‖) * (D*D*D*Y)) := by
      rw [← sum_mul]
      have h : 0 ≤ ∫ t, ‖ψ t‖ := integral_nonneg (fun _ => norm_nonneg _)
      exact mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by ring

theorem series_eq (u : ℝ → ℝ) {R : ℕ} (hR : 2 ≤ R)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (n : ℤ) :
    series (R^2) (sqCoef u R) n = (Bsum u R n.natAbs)^2 := by
  rw [sq_series u hR, bsum_series u hR hu]

theorem raw_identity (u : ℝ → ℝ) (hu : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    {X R T : ℕ} (hX : 1 ≤ X) (hR : 2 ≤ R) (hT : 1 ≤ T)
    (hm : ∀ d ∈ Icc 1 (R^2), d ∣ T) (h : ℤ) :
    bilinear (R^2) (sqCoef u R) (sqCoef u R) (ShiftSum.err w X h) =
      (∑' n : ℤ, w ((n:ℝ)/X) * ((Bsum u R n.natAbs)^2:ℝ) *
        ((Bsum u R (n+h).natAbs)^2:ℝ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        (Bsum u R j)^2 * (Bsum u R ((j:ℤ)+h).natAbs)^2:ℝ) / T : ℝ) := by
  rw [lift w hw hX hT hm]
  simp only [series_eq u hR hu,Int.natAbs_natCast]

theorem normalized_identity (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (X R T : ℕ) (h : ℤ) :
    (∑' n : ℤ, w ((n:ℝ)/X) * (F u R n:ℂ) * F u R (n+h)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        F u R j * F u R ((j:ℤ)+h):ℝ) / T : ℝ) =
    ((∑' n : ℤ, w ((n:ℝ)/X) * ((Bsum u R n.natAbs)^2:ℝ) *
        ((Bsum u R (n+h).natAbs)^2:ℝ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        (Bsum u R j)^2 * (Bsum u R ((j:ℤ)+h).natAbs)^2:ℝ) / T : ℝ)) /
          (G u R 2:ℂ)^2 := by
  unfold F
  simp only [Int.natAbs_natCast,Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [sub_div]
  congr 1
  · rw [div_eq_mul_inv, ← tsum_mul_right]
    exact tsum_congr fun n => by ring
  · simp only [div_eq_mul_inv, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring

end GBLin.ShiftSel

end

end

/- ShiftSel -/
section

/-! The shifted Selberg square on a smooth window. The period may be any
positive common multiple of the integers up to the square of the level. -/

noncomputable section
open Filter Finset Real MeasureTheory GBLin.ShiftDisp
open scoped SchwartzMap ContDiff
namespace GBLin.ShiftSel

private theorem powers {M D K X R : ℝ}
    (hm : 0 ≤ M) (hd : 1 ≤ D) (hk : 0 < K) (hx : 1 ≤ X) (hr : 0 ≤ R)
    (hrx : R ≤ X^(0.2857:ℝ)) :
    M * (D * R^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) ≤
      ((M+1)*D^4*K)*X^(0.999998:ℝ) := by
  have hxp : 0 < X := by linarith
  have hr' := hrx.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  have hp : R^(0.00000025:ℝ) ≤ X^(0.00000025:ℝ) :=
    Real.rpow_le_rpow hr hr' (by norm_num)
  have hpow : (X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ) = X^(0.999998:ℝ) := by
    rw [← Real.rpow_mul_natCast hxp.le, ← Real.rpow_add hxp]
    norm_num
  calc
    _ ≤ (M+1) * (D * X^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) := by
      gcongr
      linarith
    _ = ((M+1)*D^4*K)*((X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ)) := by ring
    _ = _ := by rw [hpow]

theorem raw_shifted (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hu : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R T : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      2 ≤ R → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 (R^2), d ∣ T) →
      ‖(∑' n : ℤ, w ((n:ℝ)/X) * ((Bsum u R n.natAbs)^2:ℝ) *
        ((Bsum u R (n+h).natAbs)^2:ℝ)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        (Bsum u R j)^2 * (Bsum u R ((j:ℤ)+h).natAbs)^2:ℝ) / T : ℝ)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨ψ,hψ,hp,hi⟩ := pieceC u hs hc
  have hint : Integrable ψ := (integrable_norm_iff hψ.aestronglyMeasurable).mp
    (by simpa using hp 0)
  obtain ⟨D,hD,hd⟩ := coefficient_cost 0.00000025 (by norm_num)
  obtain ⟨K,hK,hk⟩ := ShiftSum.shifted w hw
  have hd' := zero_lt_one.trans_le hD
  have hm : 0 ≤ ∫ t, ‖ψ t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨((∫ t, ‖ψ t‖)+1)*D^4*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hb hX
  intro h R T hh hhx hR hRx hT hmul
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hL : ((R^2:ℕ):ℝ) ≤ (X:ℝ)^(0.5714:ℝ) := by
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hRx 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  obtain ⟨hα,hl,hr,hf⟩ := hd u R hR hu
  rw [← raw_identity u hz w hw hX hR hT hmul]
  have hc' := transfer hR hz hint hi (by positivity) (by positivity) hα hl hr hf
    (hb hh hhx hL hRx)
  exact hc'.trans (powers hm hD hK hx (by positivity) hRx)

theorem shifted (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hu : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R T : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      2 ≤ R → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 (R^2), d ∣ T) → 1 ≤ G u R 2 →
      ‖(∑' n : ℤ, w ((n:ℝ)/X) * (F u R n:ℂ) * F u R (n+h)) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        F u R j * F u R ((j:ℤ)+h):ℝ) / T : ℝ)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨C,hC,hc'⟩ := raw_shifted u hs hc hz hu w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc'] with X hxr
  intro h R T hh hhx hR hRx hT hmul hg
  rw [normalized_identity, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hg)]
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ hg)).trans (hxr hh hhx hR hRx hT hmul)

end GBLin.ShiftSel

end

end

/- ShiftSelLevel -/
section

/-! Keep the initial squarefree harmonic sum on the plateau of a smooth
cutoff. Each of the two floors costs at most one unit on the log scale. -/
noncomputable section
open Filter Finset Real ArithmeticFunction
open scoped ContDiff
namespace GBLin.ShiftSel

private theorem log_floor_lower {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 1 ≤ Real.log (⌊x⌋₊ : ℝ) := by
  have hf : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr hx)
  have hp : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith only [hf, Nat.lt_floor_add_one x]
  have hl := Real.log_le_log (zero_lt_one.trans_le hx) hp
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  linarith only [hl, Real.log_two_lt_d9]

theorem G_two_le_one {u : ℝ → ℝ} (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (R : ℕ) :
    G u R 2 ≤ G u R 1 := by
  unfold G
  refine sum_le_sum fun q _ => ?_
  have h := hu (Real.log q / Real.log R)
  rw [pow_one]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_left h.1 h.2) (sq_nonneg _)) (Nat.cast_nonneg _)

theorem sqfHarmonic_le_G {u : ℝ → ℝ} {α : ℝ} (ha : α ≤ 1)
    (hp : ∀ x : ℝ, 0 ≤ x → x ≤ α → u x = 1) {R : ℕ} (hR : 2 ≤ R) :
    TZPS.sqfHarmonic 1 ⌊(R:ℝ)^α⌋₊ ≤ G u R 2 := by
  have hr : (1:ℝ) < R := by exact_mod_cast hR
  have hlog := Real.log_pos hr
  have hle := (Nat.floor_le (show 0 ≤ (R:ℝ)^α by positivity)).trans
    (Real.rpow_le_self_of_one_le hr.le ha)
  let s := (Icc 1 ⌊(R:ℝ)^α⌋₊).filter (fun d => Squarefree d ∧ d.Coprime 1)
  have hs : s ⊆ Icc 1 R :=
    (filter_subset _ _).trans (Icc_subset_Icc le_rfl (by exact_mod_cast hle))
  unfold G
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq,hsq,_⟩ := mem_filter.mp hq
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq₁
  have hql : (q:ℝ) ≤ (R:ℝ)^α := (Nat.cast_le.mpr hq₂).trans (Nat.floor_le (by positivity))
  have hn := Real.log_le_log (zero_lt_one.trans_le hq') hql
  rw [Real.log_rpow (by positivity)] at hn
  have hu := hp _ (div_nonneg (Real.log_nonneg hq') hlog.le) ((div_le_iff₀ hlog).mpr hn)
  rw [hu, ← Int.cast_pow, moebius_sq_eq_one_of_squarefree hsq, Int.cast_one, one_pow, one_mul]

theorem level_gain {u : ℝ → ℝ} (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hp : ∀ x, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → u x = 1) :
    ∀ᶠ N : ℕ in atTop, let R := ⌊(N:ℝ)^(0.2857:ℝ)⌋₊
      (0.28566:ℝ)*Real.log N ≤ G u R 2 ∧ G u R 2 ≤ G u R 1 ∧ 1 ≤ G u R 2 := by
  obtain ⟨C,hC,harm⟩ := TZPS.sqfHarmonic_approx (W := 1) le_rfl
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.2857)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hpow.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (100000*(C+2))] with N hN hn hl
  change (2:ℝ) ≤ (N:ℝ)^(0.2857:ℝ) at hn
  change 100000*(C+2) ≤ Real.log N at hl
  let R := ⌊(N:ℝ)^(0.2857:ℝ)⌋₊
  have hR : 2 ≤ R := Nat.le_floor (by simpa using hn)
  have hr : (1:ℝ) < R := by exact_mod_cast hR
  have h₁ := log_floor_lower (show (1:ℝ) ≤ (N:ℝ)^(0.2857:ℝ) by linarith only [hn])
  rw [Real.log_rpow (by positivity)] at h₁
  change (0.2857:ℝ)*Real.log N - 1 ≤ Real.log R at h₁
  have hx := Real.one_le_rpow hr.le (by norm_num : (0:ℝ) ≤ (0.28568:ℝ)/0.2857)
  have h₂ := log_floor_lower hx
  rw [Real.log_rpow (by positivity)] at h₂
  have h₃ := (abs_le.mp (harm _ (Nat.floor_pos.mpr hx))).1
  rw [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h₃
  have h₄ := sqfHarmonic_le_G (by norm_num : (0.28568:ℝ)/0.2857 ≤ 1) hp hR
  have hb : (0.28566:ℝ)*Real.log N ≤ G u R 2 := by
    linarith only [h₁,h₂,h₃,h₄,hC,hl]
  exact ⟨hb,G_two_le_one hu R, le_trans (by linarith only [hl,hC]) hb⟩

theorem exists_level :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ (∀ x, 1 ≤ x → u x = 0) ∧
      (∀ x, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → u x = 1) ∧
      ∀ᶠ N : ℕ in atTop, let R := ⌊(N:ℝ)^(0.2857:ℝ)⌋₊
        (0.28566:ℝ)*Real.log N ≤ G u R 2 ∧ G u R 2 ≤ G u R 1 ∧ 1 ≤ G u R 2 := by
  let f : ContDiffBump (0:ℝ) := ⟨0.28568/0.2857,1,by norm_num,by norm_num⟩
  have hu : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun _ => ⟨f.nonneg, f.le_one⟩
  have hp : ∀ x, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → f x = 1 := by
    intro x hx h
    apply f.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hx]
    exact h
  refine ⟨f,f.contDiff,f.hasCompactSupport,hu,?_,hp,level_gain hu hp⟩
  intro x hx
  apply f.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (zero_le_one.trans hx)]
  exact hx

end GBLin.ShiftSel

end

end

/- ShiftSelPrime -/
section

/-! Evaluation of the Selberg majorant at a prime above the level. -/

noncomputable section
open Finset GBLin.ShiftDisp
namespace GBLin.ShiftSel

theorem prime_value (u : ℝ → ℝ) {R p : ℕ} (hp : p.Prime) (hr : R < p) :
    Bsum u R p = G u R 1 := by
  unfold Bsum G
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
  have hc : q.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (hq₂.trans_lt hr).not_ge (Nat.le_of_dvd hq₁ h))).symm
  have he : ramSum q p = (ArithmeticFunction.moebius q : ℤ) := by
    simp [ramSum,hc.gcd_eq_one]
  rw [he,pow_one,sq]

theorem G_nonneg (u : ℝ → ℝ) (R : ℕ) : 0 ≤ G u R 2 :=
  sum_nonneg fun _ _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)

theorem F_nonneg (u : ℝ → ℝ) (R : ℕ) (n : ℤ) : 0 ≤ F u R n :=
  div_nonneg (sq_nonneg _) (G_nonneg u R)

theorem prime_lower (u : ℝ → ℝ) {R p : ℕ}
    (hg : G u R 2 ≤ G u R 1) (hG : 1 ≤ G u R 2)
    (hp : p.Prime) (hr : R < p) : G u R 2 ≤ F u R p := by
  rw [F,Int.natAbs_natCast,prime_value u hp hr]
  have hh := zero_lt_one.trans_le hG
  rw [le_div_iff₀ hh, ← sq]
  exact pow_le_pow_left₀ hh.le hg _

theorem prime_pointwise (u : ℝ → ℝ) {N R p : ℕ}
    (hl : 0.28566 * Real.log N ≤ G u R 2)
    (hg : G u R 2 ≤ G u R 1) (hG : 1 ≤ G u R 2)
    (hp : p.Prime) (hr : R < p) (hn : p ≤ N) :
    Real.log p ≤ 3.501 * F u R p := by
  have hm : Real.log p ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  have hf := prime_lower u hg hG hp hr
  linarith only [hm,hl,hf,hG]

end GBLin.ShiftSel

end

end
