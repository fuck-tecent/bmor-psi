import Mathlib
noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology
namespace FAWeight

def wt (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)
def bell (D b t : ℝ) : ℝ := Real.exp (-(D ^ 2 * (Real.log t - b) ^ 2) / 2)

private lemma ppBoxCard (T : Finset ℕ) (D : ℝ) (hD : 0 ≤ D) (r : ℕ) (hr : 0 < r)
    (hpow : ∀ n ∈ T, ∃ p : ℕ, p ^ r = n)
    (hspan : ∀ a b : ℕ, a ^ r ∈ T → b ^ r ∈ T → a ≤ b → ((b - a : ℕ) : ℝ) ≤ D) :
    (T.card : ℝ) ≤ D + 1 := by
  classical
  by_cases ht : T.Nonempty
  · obtain ⟨a, ha⟩ := hpow _ (Finset.min'_mem T ht)
    have haT : a ^ r ∈ T := ha.symm ▸ Finset.min'_mem T ht
    have hsub : T ⊆ (Finset.Icc a (a + ⌊D⌋₊)).image (fun b => b ^ r) := by
      intro n hn
      obtain ⟨b, rfl⟩ := hpow n hn
      have hab : a ≤ b := by
        apply (pow_le_pow_iff_left₀ (Nat.zero_le a) (Nat.zero_le b) hr.ne').mp
        rw [ha]
        exact Finset.min'_le T _ hn
      have hdiff := Nat.le_floor (hspan a b haT hn hab)
      exact Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨hab, by omega⟩, rfl⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Nat.card_Icc] at hc
    have hc' : (T.card : ℝ) ≤ (⌊D⌋₊ : ℝ) + 1 := by
      exact_mod_cast (show T.card ≤ ⌊D⌋₊ + 1 by omega)
    exact hc'.trans (add_le_add (Nat.floor_le hD) le_rfl)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.card_empty, Nat.cast_zero]
    linarith

private lemma ppGap {a b r : ℕ} (hab : a ≤ b) (hr : 2 ≤ r) :
    a ^ r + (b - a) ^ 2 ≤ b ^ r := by
  have hr0 : r ≠ 0 := by omega
  have h : (b - a) ^ 2 ≤ (b - a) ^ r := by
    by_cases h : b - a = 0
    · simp [h, hr0]
    exact pow_le_pow_right₀ (by omega : 1 ≤ b - a) hr
  have ha := pow_add_pow_le (Nat.zero_le a) (Nat.zero_le (b - a)) hr0
  rw [Nat.add_sub_of_le hab] at ha
  exact (add_le_add le_rfl h).trans ha

lemma massAux (L y : ℝ) (hL : 1 ≤ L) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ y < (n : ℝ) ∧ (n : ℝ) ≤ y + L ∧ ¬ Nat.Prime n) :
    (∑ n ∈ S, wt n) ≤ 4 * L / Real.sqrt (Real.sqrt L) := by
  classical
  let R := Real.sqrt (Real.sqrt L)
  have hL0 : 0 < L := by linarith
  have hR : 0 < R := by unfold R; positivity
  have hspan : ∀ a ∈ S, ∀ b ∈ S, (b : ℝ) ≤ (a : ℝ) + L := by
    intro a ha b hb
    linarith only [(hS a ha).2.1, (hS b hb).2.2.1]
  have hc : (S.card : ℝ) ≤ L + 1 := by
    apply ppBoxCard S L hL0.le 1 (by decide) (fun n _ => ⟨n, pow_one n⟩)
    intro a b ha hb hab
    rw [pow_one] at ha hb
    rw [Nat.cast_sub hab]
    linarith only [hspan a ha b hb]
  let I := Finset.Icc 2 ⌊R⌋₊
  let P := fun r : ℕ => S.filter (fun n => ∃ p : ℕ, p ^ r = n)
  let U := I.biUnion P
  have hcP : ∀ r ∈ I, ((P r).card : ℝ) ≤ Real.sqrt L + 1 := by
    intro r hr
    have hr2 := (Finset.mem_Icc.mp hr).1
    apply ppBoxCard (P r) _ (Real.sqrt_nonneg _) r (by omega)
      (fun _ hn => (Finset.mem_filter.mp hn).2)
    intro a b ha hb hab
    have hbr := hspan _ (Finset.mem_filter.mp ha).1 _ (Finset.mem_filter.mp hb).1
    have hgap : ((a ^ r : ℕ) : ℝ) + ((b - a : ℕ) : ℝ) ^ 2 ≤ ((b ^ r : ℕ) : ℝ) := by
      exact_mod_cast ppGap hab hr2
    exact Real.le_sqrt_of_sq_le (by linarith only [hgap, hbr])
  have hcI : (I.card : ℝ) ≤ R := by
    have h : I.card ≤ ⌊R⌋₊ := by unfold I; rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hR.le)
  have hcU : (U.card : ℝ) ≤ R * (Real.sqrt L + 1) := by
    calc
      (U.card : ℝ) ≤ ((∑ r ∈ I, (P r).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_biUnion_le (s := I) (t := P))
      _ = ∑ r ∈ I, ((P r).card : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _r ∈ I, (Real.sqrt L + 1) := Finset.sum_le_sum hcP
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcI (by positivity)
  have hw : ∀ n ∈ S, wt n ≤ (if n ∈ U then 1 else 0) + 1 / R := by
    intro n hn
    obtain ⟨hn2, _, _, hnp⟩ := hS n hn
    by_cases hnu : n ∈ U
    · rw [ite_eq_left hnu]
      have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hw1 : wt n ≤ 1 :=
        (div_le_one (Real.log_pos hn')).mpr ArithmeticFunction.vonMangoldt_le_log
      exact hw1.trans (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right hnu, zero_add]
    by_cases hpp : IsPrimePow n
    · obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have hr2 : 2 ≤ r := by
        by_contra h
        rw [show r = 1 by omega, pow_one] at hnp
        exact hnp hp
      have hlarge : R < (r : ℝ) := by
        apply (Nat.floor_lt hR.le).mp
        by_contra! h
        apply hnu
        exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr2, h⟩,
          Finset.mem_filter.mpr ⟨hn, p, rfl⟩⟩
      have hp' : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      rw [wt, ArithmeticFunction.vonMangoldt_apply_pow hr.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
      apply (div_le_div_iff₀ (mul_pos (by positivity) hp') hR).mpr
      linarith only [mul_lt_mul_of_pos_right hlarge hp']
    · rw [wt, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
      positivity
  have hs : (∑ n ∈ S, wt n) ≤ (U.card : ℝ) + S.card * (1 / R) := by
    refine (Finset.sum_le_sum hw).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add (Nat.cast_le.mpr (Finset.card_le_card fun n hn =>
      (Finset.mem_filter.mp hn).2)) le_rfl
  have hu : (U.card : ℝ) * R ≤ 2 * L := by
    calc
      _ ≤ R * (Real.sqrt L + 1) * R := mul_le_mul_of_nonneg_right hcU hR.le
      _ = R^2 * (Real.sqrt L + 1) := by ring
      _ ≤ 2 * L := by
        rw [show R^2 = Real.sqrt L from Real.sq_sqrt (Real.sqrt_nonneg _)]
        nlinarith only [Real.sq_sqrt hL0.le,
          mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hL) (Real.sqrt_nonneg L)]
  apply hs.trans
  apply (le_div_iff₀ hR).mpr
  rw [add_mul, mul_assoc, one_div, inv_mul_cancel₀ hR.ne', mul_one]
  linarith only [hu, hc, hL]

lemma massBT (h L : ℝ) (hh : 2 ≤ h) (hL : 2 * h ≤ L)
    (hslack : 4 * Real.log L ^ 2 ≤ 2 * Real.log 2 * Real.sqrt (Real.sqrt L))
    (bt : ∀ y z : ℝ, 1 ≤ y → 1 < z →
      ((Nat.primeCounting ⌊y + z⌋₊ : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ)) ≤
        2 * z / Real.log z)
    (y : ℝ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 ≤ n ∧ y < (n : ℝ) ∧ (n : ℝ) ≤ y + L) :
    (∑ n ∈ S, wt n) ≤ 2 * L / Real.log h := by
  have hh0 : 0 < h := by linarith
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  let b := max y 1
  have hb : 1 ≤ b := le_max_right _ _
  have hb0 : 0 ≤ b := by linarith
  have hinc : Nat.primesLE ⌊b⌋₊ ⊆ Nat.primesLE ⌊b + L⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (le_add_of_nonneg_right hL0.le))
  have hsub : S.filter Nat.Prime ⊆ Nat.primesLE ⌊b + L⌋₊ \ Nat.primesLE ⌊b⌋₊ := by
    intro n hn
    obtain ⟨hnS, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨_, hy, hu⟩ := hS n hnS
    have hn1 : (1:ℝ) < n := by exact_mod_cast hp.one_lt
    have hbn : b < n := max_lt hy hn1
    have hnu : (n:ℝ) ≤ b + L := hu.trans (add_le_add_left (le_max_left y 1) L)
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hnu, hp⟩,
      fun hmem => ((Nat.floor_lt hb0).mpr hbn).not_ge (Nat.le_of_mem_primesLE hmem)⟩
  have hpr : (∑ n ∈ S.filter Nat.Prime, wt n) ≤ 2 * L / Real.log L := by
    calc
      _ = ∑ _n ∈ S.filter Nat.Prime, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hp := (Finset.mem_filter.mp hn).2
        have hn1 : (1:ℝ) < n := by exact_mod_cast hp.one_lt
        rw [wt, ArithmeticFunction.vonMangoldt_apply_prime hp,
          div_self (Real.log_pos hn1).ne']
      _ = ((S.filter Nat.Prime).card:ℝ) := by simp
      _ ≤ ((Nat.primesLE ⌊b + L⌋₊ \ Nat.primesLE ⌊b⌋₊).card:ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (Nat.primeCounting ⌊b + L⌋₊ : ℝ) - (Nat.primeCounting ⌊b⌋₊ : ℝ) := by
        rw [Finset.card_sdiff_of_subset hinc, Nat.cast_sub (Finset.card_le_card hinc),
          Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
      _ ≤ _ := bt b L hb hL1
  have hpp : (∑ n ∈ S.filter (fun n => ¬ Nat.Prime n), wt n) ≤
      4 * L / Real.sqrt (Real.sqrt L) := by
    refine massAux L y hL1.le _ ?_
    intro n hn
    obtain ⟨hnS, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨ha, hc, hd⟩ := hS n hnS
    exact ⟨ha, hc, hd, hp⟩
  have hlh := Real.log_pos (show 1 < h by linarith)
  have hll := Real.log_pos hL1
  have hlog := Real.log_le_log (show 0 < 2 * h by positivity) hL
  rw [Real.log_mul (by norm_num) hh0.ne'] at hlog
  have hmon : Real.log h ≤ Real.log L := Real.log_le_log hh0 (by linarith)
  have hs : 4 * L / Real.sqrt (Real.sqrt L) ≤
      2 * L * (Real.log L - Real.log h) / (Real.log L * Real.log h) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have ha := mul_le_mul_of_nonneg_left hmon (show 0 ≤ 4 * L * Real.log L by positivity)
    have hb' := mul_le_mul_of_nonneg_left hslack hL0.le
    have hc := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 2 * L * Real.sqrt (Real.sqrt L) by positivity)
    linarith only [ha, hb', hc]
  rw [← Finset.sum_filter_add_sum_filter_not S Nat.Prime wt]
  refine (add_le_add hpr (hpp.trans hs)).trans ?_
  apply le_of_eq
  field_simp
  ring

lemma bellInt {D : ℝ} (hD : 0 < D) (b : ℝ) :
    (∫ t in Ioi (0 : ℝ), bell D b t) =
      Real.exp (b + 1 / (2 * D ^ 2)) * Real.sqrt (2 * Real.pi) / D := by
  have hp (u : ℝ) : Real.exp u • bell D b (Real.exp u) =
      Real.exp (b + 1 / (2 * D ^ 2)) *
        Real.exp (-(D ^ 2 / 2) * (u - (b + 1 / D ^ 2)) ^ 2) := by
    rw [smul_eq_mul, bell, Real.log_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [← MeasureTheory.integral_comp_exp (bell D b)]
  simp_rw [hp]
  rw [integral_const_mul,
    integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ => Real.exp (-(D ^ 2 / 2) * y ^ 2)) (b + 1 / D ^ 2),
    integral_gaussian, show Real.pi / (D ^ 2 / 2) = 2 * Real.pi / D ^ 2 by
      field_simp,
    Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hD.le]
  exact (mul_div_assoc _ _ _).symm

lemma termBound {D s : ℝ} (hD : 0 < D) (hs : 1 ≤ s) (n : ℕ) (hn : 2 ≤ n) :
    let a := 1 / Real.log (2 * Real.exp s) - 1 / 2
    (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
      |Real.sqrt (2 * Real.pi) * Real.exp (-((D * (s - Real.log (n : ℝ))) ^ 2) / 2)| ≤
      (Real.sqrt (2 * Real.pi) * Real.log (2 * Real.exp s) / Real.sqrt (Real.exp s) *
        Real.exp (a ^ 2 / (2 * D ^ 2))) * (wt n * bell D (s + a / D ^ 2) (n : ℝ)) := by
  intro a
  let u := Real.log (n : ℝ)
  let L := Real.log (2 * Real.exp s)
  let r := Real.sqrt (2 * Real.pi)
  let E := Real.exp (-((D * (s - u)) ^ 2) / 2)
  have h1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hu : 0 < u := Real.log_pos h1
  have hLs : s ≤ L := by
    dsimp only [L]
    rw [Real.log_mul (by norm_num) (Real.exp_pos s).ne', Real.log_exp]
    exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
  have hL : 0 < L := zero_lt_one.trans_le (hs.trans hLs)
  have hlog : u ≤ L * Real.exp ((u - s) / L) := by
    calc
      u ≤ L * ((u - s) / L + 1) := by
        rw [mul_add, mul_div_cancel₀ _ hL.ne', mul_one]
        linarith only [hLs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hL.le
  have hw : 0 ≤ wt n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg hu.le
  have hv : ArithmeticFunction.vonMangoldt n = wt n * u :=
    (div_mul_cancel₀ _ hu.ne').symm
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : 0 ≤ E := (Real.exp_pos _).le
  have hninv : (Real.sqrt (n : ℝ))⁻¹ = Real.exp (-(u / 2)) := by
    dsimp only [u]
    rw [Real.exp_neg, Real.exp_half, Real.exp_log (zero_lt_one.trans h1)]
  have hsinv : (Real.sqrt (Real.exp s))⁻¹ = Real.exp (-(s / 2)) := by
    rw [Real.exp_neg, Real.exp_half]
  have hsq : Real.exp ((u - s) / L) * (Real.exp (-(u / 2)) * E) =
      Real.exp (-(s / 2)) *
        (Real.exp (a ^ 2 / (2 * D ^ 2)) * bell D (s + a / D ^ 2) (n : ℝ)) := by
    dsimp only [E, bell, u, a, L]
    simp only [← Real.exp_add]
    congr 1
    field_simp [show Real.log (2 * Real.exp s) ≠ 0 from hL.ne']
    ring
  change (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) * |r * E| ≤
      (r * L / Real.sqrt (Real.exp s) * Real.exp (a ^ 2 / (2 * D ^ 2))) *
        (wt n * bell D (s + a / D ^ 2) (n : ℝ))
  calc
    _ = r * wt n * u * (Real.exp (-(u / 2)) * E) := by
      rw [abs_of_nonneg (mul_nonneg hr he), hv, div_eq_mul_inv (wt n * u), hninv]
      ring
    _ ≤ r * wt n * (L * Real.exp ((u - s) / L)) * (Real.exp (-(u / 2)) * E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (mul_nonneg hr hw))
        (mul_nonneg (Real.exp_pos _).le he)
    _ = r * wt n * L * (Real.exp ((u - s) / L) * (Real.exp (-(u / 2)) * E)) := by ring
    _ = _ := by
      rw [hsq, div_eq_mul_inv (r * L) (Real.sqrt (Real.exp s)), hsinv]
      ring

lemma margin : ∃ K : ℝ, 1 ≤ K ∧ ∀ L : ℝ, K ≤ L →
    4 * Real.log L ^ 2 ≤ 2 * Real.log 2 * Real.sqrt (Real.sqrt L) := by
  have ev := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 4 by norm_num)).bound
    (show 0 < Real.log 2 / 2 from half_pos (Real.log_pos (by norm_num)))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ev.and (eventually_ge_atTop 1))
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro L hL
  obtain ⟨hs,h1⟩ := hK L ((le_max_right _ _).trans hL)
  have h0 : 0 ≤ L := by linarith
  have hsqrt : Real.sqrt (Real.sqrt L) = L ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
    norm_num
  change ‖Real.log L ^ (2 : ℝ)‖ ≤ Real.log 2 / 2 * ‖L ^ ((1 : ℝ) / 4)‖ at hs
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg h0 _)] at hs
  rw [hsqrt]
  linarith

def cover (D b L t : ℝ) : ℝ :=
  (Ioc 0 (Real.exp b)).indicator (bell D b) t +
  (Ioi (Real.exp b)).indicator (bell D b) (t-L) +
  (Ioc (Real.exp b) (Real.exp b + L)).indicator (fun _ => (1:ℝ)) t

lemma coverInt {D b L : ℝ} (hL : 0 < L) (hi : IntegrableOn (bell D b) (Ioi 0)) :
    Integrable (cover D b L) ∧
    (∫ t, cover D b L t) = (∫ t in Ioi (0 : ℝ), bell D b t) + L := by
  have hb := Real.exp_pos b
  have hl := hi.mono_set (show Ioc 0 (Real.exp b) ⊆ Ioi 0 from fun _ ht => ht.1)
  have hr := hi.mono_set (show Ioi (Real.exp b) ⊆ Ioi 0 from fun _ ht => hb.trans ht)
  have il := (integrable_indicator_iff measurableSet_Ioc).2 hl
  have ir := ((integrable_indicator_iff measurableSet_Ioi).2 hr).comp_sub_right L
  have im : Integrable ((Ioc (Real.exp b) (Real.exp b + L)).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp [Real.volume_Ioc]))
  refine ⟨(il.add ir).add im, ?_⟩
  have ij : Integrable (fun t => (Ioc 0 (exp b)).indicator (bell D b) t +
      (Ioi (exp b)).indicator (bell D b) (t-L)) := il.add ir
  unfold cover
  rw [integral_add ij im, integral_add il ir, integral_sub_right_eq_self,
    integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi,
    integral_indicator_const 1 measurableSet_Ioc, Real.volume_real_Ioc, add_sub_cancel_left,
    max_eq_left hL.le, smul_eq_mul, mul_one]
  rw [← setIntegral_union (show Disjoint (Ioc 0 (Real.exp b)) (Ioi (Real.exp b)) from
    Set.disjoint_left.2 fun _ ht hu => (not_lt_of_ge ht.2) hu) measurableSet_Ioi hl hr,
    Ioc_union_Ioi_eq_Ioi hb.le]

lemma coverPos (D b L t : ℝ) : 0 ≤ cover D b L t := by
  unfold cover
  apply add_nonneg
  · apply add_nonneg <;> apply Set.indicator_nonneg <;> intro x hx <;> exact (exp_pos _).le
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma underCover {u t L : ℝ} (D b : ℝ) (hu : 0 < u) (ht : t ∈ Ico u (u+L)) :
    bell D b u ≤ cover D b L t := by
  obtain ⟨hut,htu⟩ := ht
  have ht0 := hu.trans_le hut
  have h1 : 0 ≤ (Ioc 0 (exp b)).indicator (bell D b) t :=
    Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have h2 : 0 ≤ (Ioi (exp b)).indicator (bell D b) (t-L) :=
    Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have h3 : 0 ≤ (Ioc (exp b) (exp b + L)).indicator (fun _ => (1:ℝ)) t :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  unfold cover
  rcases le_or_gt t (exp b) with he|he
  · refine le_trans ?_ ((le_add_of_nonneg_right h2).trans (le_add_of_nonneg_right h3))
    rw [indicator_of_mem (show t ∈ Ioc 0 (exp b) from ⟨ht0,he⟩)]
    have ha := Real.log_le_log hu hut
    have hb := (Real.log_le_iff_le_exp ht0).2 he
    have hc : (log t - b)^2 ≤ (log u - b)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2*b - log u - log t by linarith)]
    exact Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg D)])
  rcases le_or_gt t (exp b + L) with hm|hm
  · refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg h1 h2))
    rw [indicator_of_mem (show t ∈ Ioc (exp b) (exp b + L) from ⟨he,hm⟩)]
    exact Real.exp_le_one_iff.2 (by have := mul_nonneg (sq_nonneg D) (sq_nonneg (log u-b)); linarith)
  · refine le_trans ?_ ((le_add_of_nonneg_left h1).trans (le_add_of_nonneg_right h3))
    have hx : exp b < t-L := by linarith
    rw [indicator_of_mem (show t-L ∈ Ioi (exp b) from hx)]
    have hp := (exp_pos b).trans hx
    have ha := Real.log_le_log hp (show t - L ≤ u by linarith)
    have hb := (Real.le_log_iff_exp_le hp).2 hx.le
    have hc : (log (t-L) - b)^2 ≤ (log u - b)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ log u + log (t-L) - 2*b by linarith)]
    exact Real.exp_le_exp.2 (by linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg D)])

lemma slide {D b L h : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hm : ∀ (y : ℝ) (T : Finset ℕ), (∀ n ∈ T, 2 ≤ n ∧ y < (n : ℝ) ∧ (n : ℝ) ≤ y + L) →
      (∑ n ∈ T, wt n) ≤ 2 * L / log h)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 2 ≤ n) :
    (∑ n ∈ S, wt n * bell D b (n : ℝ)) ≤
      (2 / log h) * (exp (b + 1 / (2 * D ^ 2)) * √(2 * π) / D + L) := by
  classical
  have hi : IntegrableOn (bell D b) (Ioi 0) := by
    by_contra hz
    have hj := bellInt hD b
    rw [integral_undef hz] at hj
    exact (ne_of_gt (show 0 < exp (b + 1 / (2 * D ^ 2)) * √(2 * π) / D by positivity)) hj.symm
  obtain ⟨hic, hval⟩ := coverInt hL hi
  let box (n : ℕ) := Ico (n:ℝ) ((n:ℝ)+L)
  let f (n : ℕ) := (box n).indicator (fun _ => wt n * bell D b n)
  have hfi (n : ℕ) (_ : n ∈ S) : Integrable (f n) := by
    apply (integrable_indicator_iff measurableSet_Ico).2
    exact integrableOn_const (by simp [Real.volume_Ico])
  have hbound (t : ℝ) : ∑ n ∈ S, f n t ≤ (2 * L / log h) * cover D b L t := by
    let T := S.filter fun n => t ∈ box n
    have ht : ∀ n ∈ T, 2 ≤ n ∧ t-L < (n:ℝ) ∧ (n:ℝ) ≤ t-L+L := by
      intro n hn
      obtain ⟨hs,hl,hr⟩ := Finset.mem_filter.1 hn
      exact ⟨hS n hs, by linarith, by linarith⟩
    calc
      _ = ∑ n ∈ T, wt n * bell D b n := by
        unfold T
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hx : t ∈ box n <;> simp [f, hx]
      _ ≤ ∑ n ∈ T, wt n * cover D b L t := by
        apply Finset.sum_le_sum
        intro n hn
        have hu : (1:ℝ) < n := by exact_mod_cast (show 1 < n from (ht n hn).1)
        exact mul_le_mul_of_nonneg_left
          (underCover D b (zero_lt_one.trans hu) (Finset.mem_filter.mp hn).2)
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg hu.le))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hm (t-L) T ht) (coverPos _ _ _ _)
  have j := integral_mono (integrable_finsetSum _ hfi) (hic.const_mul (2 * L / log h)) hbound
  have hf (n : ℕ) : ∫ t, f n t = L * (wt n * bell D b n) := by
    unfold f box
    rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, add_sub_cancel_left,
      max_eq_left hL.le, smul_eq_mul]
  rw [integral_finsetSum S hfi, integral_const_mul, hval, bellInt hD] at j
  simp_rw [hf] at j
  rw [← Finset.mul_sum] at j
  apply le_of_mul_le_mul_left _ hL
  exact j.trans_eq (by ring)

lemma expCap {η u : ℝ} (hp : 0 < η) (he : η ≤ 1) (hu : u ≤ η / 2) :
    exp u ≤ 1 + η := by
  have ht : 0 < 1 + η := by positivity
  have hq : 1 ≤ (1 + η) * exp (-u) := by
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) ht.le
    nlinarith only [hm, mul_le_mul_of_nonneg_left hu ht.le, mul_le_mul_of_nonneg_left he hp.le]
  rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)] at hq
  exact hq

lemma tilt {D η s : ℝ} (hD : 0 < D) (hp : 0 < η) (he : η ≤ 1) (hs : 1 ≤ s)
    (ht : 16 ≤ η * D ^ 2) :
    let a := 1 / log (2 * exp s) - 1 / 2
    exp (a ^ 2 / (2 * D ^ 2)) ≤ 2 ∧
    exp (a ^ 2 / (2 * D ^ 2)) * exp (s + a / D ^ 2 + 1 / (2 * D ^ 2)) ≤ exp s * (1 + η) := by
  intro a
  have hlog : 1 ≤ log (2 * exp s) := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos s).ne',Real.log_exp]
    linarith only [hs, Real.log_two_gt_d9]
  have hl := zero_lt_one.trans_le hlog
  have ha : -(1 / 2:ℝ) ≤ a := by
    unfold a
    linarith only [one_div_pos.mpr hl]
  have hb : a ≤ 1 / 2 := by
    unfold a
    linarith only [(div_le_one hl).2 hlog]
  have hc : a ^ 2 ≤ 1 / 4 := by nlinarith only [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]
  constructor
  · refine (expCap hp he ?_).trans (by linarith)
    rw [div_le_iff₀ (by positivity : 0 < 2 * D ^ 2)]
    linarith only [ht,hc]
  · rw [← Real.exp_add, show a ^ 2 / (2 * D ^ 2) + (s + a / D ^ 2 + 1 / (2 * D ^ 2)) =
        s + (a ^ 2 + 2 * a + 1) / (2 * D ^ 2) by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (expCap hp he ?_) (exp_pos _).le
    rw [div_le_iff₀ (by positivity : 0 < 2 * D ^ 2)]
    linarith only [ht,hc,hb]

lemma constants {D η x u K J s E F R h : ℝ}
    (hD : 0 < D) (hp : 0 < η) (hx : 0 < x) (hu : 0 < u) (hsq : u ^ 2 = x)
    (hK : 1 ≤ K) (hJ : 0 < J) (hJs : J ≤ 2 * s) (hs : 1 ≤ s)
    (hE : E ≤ 2) (hEF : E * F ≤ x * (1 + η)) (hR : 1 ≤ R)
    (hh : h = η * x / D) (hlog : 1 / 2 ≤ log h) :
    D / R ^ 2 * (R * J / u * E * (2 / log h * (F * R / D + (2*h+K)))) ≤
    2 * u * (J / log h) * (1 + (5+16*K) * η) +
    (5+16*K) * (D * s / u + s) := by
  have hr : 0 < R := by linarith
  have ht : 0 < log h := by linarith
  have hk : 0 < K := by linarith
  have hh0 : 0 < h := by rw [hh]; positivity
  have hm : E / R ≤ 2 := (div_le_iff₀ hr).2 (by linarith)
  have hJr : J / log h ≤ 4 * s := by
    rw [div_le_iff₀ ht]
    linarith only [hJs, mul_le_mul_of_nonneg_left hlog (show 0 ≤ s by linarith)]
  have HD : D * h = η * x := by rw [hh, mul_div_cancel₀ _ hD.ne']
  have HU : x / u = u := by rw [← hsq, sq, mul_div_cancel_right₀ _ hu.ne']
  calc
    _ = 2 * (J / log h) / u * (E * F + E / R * (D * (2*h+K))) := by
      field_simp
    _ ≤ 2 * (J / log h) / u * (x * (1 + η) + 2 * (D * (2*h+K))) :=
      mul_le_mul_of_nonneg_left (add_le_add hEF (mul_le_mul_of_nonneg_right hm (by positivity)))
        (by positivity)
    _ = 2 * u * (J / log h) * (1 + 5 * η) + 4 * (J / log h) * K * D / u := by
      rw [show D * (2*h+K) = 2 * (D*h) + D*K by ring, HD]
      calc
        _ = 2 * (x/u) * (J / log h) * (1 + 5 * η) + 4 * (J / log h) * K * D / u := by ring
        _ = _ := by rw [HU]
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_pos hp hk]) (by positivity)
      · calc
          _ ≤ 4 * (4 * s) * K * D / u := by gcongr
          _ = 16 * K * (D * s / u) := by ring
          _ ≤ _ := by
            have hs0 : 0 < s := by linarith
            gcongr <;> linarith

lemma fullSum {D s L h : ℝ} (hD : 0 < D) (hs : 1 ≤ s) (hL : 0 < L)
    (hm : ∀ (y : ℝ) (T : Finset ℕ), (∀ n ∈ T, 2 ≤ n ∧ y < (n : ℝ) ∧ (n : ℝ) ≤ y + L) →
      (∑ n ∈ T, wt n) ≤ 2 * L / log h) :
    let a := 1 / log (2 * exp s) - 1 / 2
    (∑' n : ℕ, if 2 ≤ n then
      (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
        |Real.sqrt (2 * Real.pi) * Real.exp (-((D * (s - Real.log (n : ℝ))) ^ 2) / 2)| else 0) ≤
    (√(2 * π) * log (2 * exp s) / √(exp s) * exp (a ^ 2 / (2 * D ^ 2))) *
      (2 / log h * (exp (s + a / D ^ 2 + 1 / (2 * D ^ 2)) * √(2 * π) / D + L)) := by
  intro a
  have lpos : 0 < log (2 * exp s) := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos s).ne', Real.log_exp]
    linarith only [hs,Real.log_two_gt_d9]
  apply Real.tsum_le_of_sum_le
  · intro n
    simp only [Pi.zero_apply]
    split
    · exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sqrt_nonneg _))
        (abs_nonneg _)
    · exact le_rfl
  intro S
  rw [← Finset.sum_filter]
  have hz := slide (b := s + a / D ^ 2) hD hL hm (S.filter (fun n => 2 ≤ n))
    (fun _ hn => (Finset.mem_filter.1 hn).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun n hn => termBound hD hs n (Finset.mem_filter.1 hn).2)

end FAWeight
end


theorem Conjectures.TriangleLogSaving.Fa07V2 : (∃ C : ℝ, 0 < C ∧
  ∀ (Δ η s : ℝ),
    0 < Δ → 0 < η → η ≤ 1 → 1 ≤ s →
    16 ≤ η * Δ ^ 2 →
    2 ≤ η * Real.exp s / Δ →
    (∀ y z : ℝ, 1 ≤ y → 1 < z →
      ((Nat.primeCounting ⌊y + z⌋₊ : ℝ) - (Nat.primeCounting ⌊y⌋₊ : ℝ)) ≤
        2 * z / Real.log z) →
      let x : ℝ := Real.exp s
      let Ψ : ℝ → ℝ := fun u => Real.sqrt (2 * Real.pi) * Real.exp (-(u ^ 2) / 2)
      let B : ℝ := (Δ / (2 * Real.pi)) *
        (∑' n : ℕ, if 2 ≤ n then
          (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
            |Ψ (Δ * (s - Real.log (n : ℝ)))| else 0)
      B ≤ 2 * Real.sqrt x * (Real.log (2 * x) / Real.log (η * x / Δ)) * (1 + C * η) +
        C * (Δ * Real.log x / Real.sqrt x + Real.log x)) := by
  obtain ⟨K,hK,marginK⟩ := FAWeight.margin
  refine ⟨5 + 16*K, by linarith, ?_⟩
  intro D η s hD hp he hs ht hh bt
  dsimp only
  let h := η * Real.exp s / D
  have hh0 : 0 < h := by unfold h; positivity
  have hh2 : 2 ≤ h := hh
  have hlog : 1 / 2 ≤ Real.log h := by
    linarith only [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ) < 2) hh2]
  have hl : 0 < 2*h + K := by linarith
  have hj : Real.log (2 * Real.exp s) = Real.log 2 + s := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos s).ne',Real.log_exp]
  have hJ : 0 < Real.log (2 * Real.exp s) := by linarith only [hj,hs,Real.log_two_gt_d9]
  have hJs : Real.log (2 * Real.exp s) ≤ 2*s := by linarith only [hj,hs,Real.log_two_lt_d9]
  have hR : 1 ≤ Real.sqrt (2 * Real.pi) := by
    exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hm := FAWeight.massBT h (2*h+K) hh2 (by linarith) (marginK _ (by linarith)) bt
  have hsum := FAWeight.fullSum hD hs hl hm
  obtain ⟨hE,hEF⟩ := FAWeight.tilt hD hp he hs ht
  have hu := Real.sqrt_pos.2 (Real.exp_pos s)
  have hw := FAWeight.constants hD hp (Real.exp_pos s) hu (Real.sq_sqrt (Real.exp_pos s).le)
    hK hJ hJs hs hE hEF hR (show h = η * Real.exp s / D from rfl) hlog
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)] at hw
  rw [Real.log_exp]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ D / (2 * Real.pi))).trans hw
