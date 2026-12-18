import Conjectures.MathEncyclopedia.BuchiSquareUniform.GlobalFieldHelpers

noncomputable section

open MeasureTheory Module Filter
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence

namespace BuchiSquareUniform

section CaseDimOne

variable {K V : Type} [Field K] [CharZero K] [MeasurableSpace V]

private lemma der_eq_zero_of_isAlgebraic (D : Derivation ℚ K K) {z : K}
    (hz : IsAlgebraic ℚ z) : D z = 0 := by
  have h1 : KaehlerDifferential.D ℚ K z = 0 := Fields.D_eq_zero.mpr hz
  rw [← GloballyValuedField.pair_D D z, h1, map_zero]

private lemma heightG_sub_alg (G : GloballyValuedField K V) (T c : K)
    (hc : IsAlgebraic ℚ c) : heightG G (T - c) = heightG G T := by
  unfold heightG
  refine integral_congr_ae ?_
  filter_upwards [G.ae_rat] with v hrat
  have hc1 : G.abs v c ≤ 1 := abs_le_one_of_isAlgebraic G hrat hc
  rw [logPos_eq_log_max, logPos_eq_log_max]
  rcases le_or_gt (G.abs v T) 1 with hT | hT
  · have hsub : G.abs v (T - c) ≤ 1 :=
      (abs_sub_le_max G v T c).trans (max_le hT hc1)
    rw [max_eq_left hsub, max_eq_left hT]
  · have hsub : G.abs v (T - c) = G.abs v T := by
      have hneg : G.abs v (-c) < G.abs v T := by
        rw [AbsoluteValue.map_neg]; exact lt_of_le_of_lt hc1 hT
      simpa [sub_eq_add_neg] using abs_add_eq_left_of_lt G hneg
    rw [hsub]

private lemma contradiction_five_sqrt_roots
    {G : GloballyValuedField K V} {τ : V → ℝ}
    {m : AdelicMetric G (Derivation ℚ K K)}
    [FiniteDimensional K (Derivation ℚ K K)]
    (hm : m.Good) (hmin : m.MinGE 0)
    (hball : ∀ᵐ v ∂G.μ, ∀ D c, m v D ≤ c ↔
      ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c)
    (b : Basis (Fin 1) K (Derivation ℚ K K))
    (T : K) (hDT : b 0 T = 1) (hTpos : 0 < heightG G T)
    (α r y : Fin 5 → K)
    (hα_alg : ∀ k, IsAlgebraic ℚ (α k)) (hα_ne : ∀ k, α k ≠ 0)
    (hr_alg : ∀ k, IsAlgebraic ℚ (r k))
    (hr_inj : Function.Injective r)
    (hy : ∀ k, y k ^ 2 = α k * (T - r k)) :
    False := by
  set D : Derivation ℚ K K := b 0
  have hD_ne : D ≠ 0 := b.ne_zero 0
  have hTr_ne : ∀ k, T - r k ≠ 0 := by
    intro k h0
    have hTeq : T = r k := sub_eq_zero.mp h0
    have hD0 : D T = 0 := hTeq ▸ der_eq_zero_of_isAlgebraic D (hr_alg k)
    rw [hDT] at hD0
    exact one_ne_zero hD0
  have hy_ne : ∀ k, y k ≠ 0 := by
    intro k h0
    have h1 := hy k
    rw [h0, zero_pow (by decide)] at h1
    exact mul_ne_zero (hα_ne k) (hTr_ne k) h1.symm
  have hDy : ∀ k, 2 * y k * D (y k) = α k := by
    intro k
    have h1 : D (y k ^ 2) = D (α k * (T - r k)) := congrArg D (hy k)
    have hlhs : D (y k ^ 2) = 2 * y k * D (y k) := by
      rw [sq, Derivation.leibniz, smul_eq_mul]; ring
    have hrhs : D (α k * (T - r k)) = α k := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        der_eq_zero_of_isAlgebraic D (hα_alg k), mul_zero, add_zero,
        map_sub, hDT, der_eq_zero_of_isAlgebraic D (hr_alg k), sub_zero, mul_one]
    exact hlhs.symm.trans (h1.trans hrhs)
  have hpt : ∀ᵐ v ∂G.μ,
      -2 * logPos G T v + (1 / 2 : ℝ) * ∑ k : Fin 5, logNeg G (T - r k) v ≤
        Real.log (m v D) := by
    filter_upwards [G.ae_rat, hball, hm.ae_nd] with v hrat hv hnd
    have hmpos : 0 < m v D := hnd.pos hD_ne
    have hα1 : ∀ k, G.abs v (α k) = 1 := fun k =>
      abs_eq_one_of_isAlgebraic G hrat (hα_alg k) (hα_ne k)
    have hr1 : ∀ k, G.abs v (r k) ≤ 1 := fun k =>
      abs_le_one_of_isAlgebraic G hrat (hr_alg k)
    have hdiff1 : ∀ j k, j ≠ k → G.abs v (r j - r k) = 1 := by
      intro j k hjk
      refine abs_eq_one_of_isAlgebraic G hrat ((hr_alg j).sub (hr_alg k)) ?_
      exact sub_ne_zero.mpr (fun h => hjk (hr_inj h))
    rcases le_or_gt (G.abs v T) 1 with hT | hT
    · have hlogT : logPos G T v = 0 := by
        rw [logPos_eq_log_max, max_eq_left hT, Real.log_one]
      rw [hlogT, mul_zero, zero_add]
      by_cases hex : ∃ k₀ : Fin 5, G.abs v (T - r k₀) < 1
      · obtain ⟨k₀, hk₀⟩ := hex
        have hother : ∀ k : Fin 5, k ≠ k₀ → logNeg G (T - r k) v = 0 := by
          intro k hne
          apply logNeg_eq_zero_of_one_le
          by_contra hlt
          push Not at hlt
          have h1 : G.abs v (r k₀ - r k) = 1 := hdiff1 k₀ k hne.symm
          have h2 : r k₀ - r k = (T - r k) - (T - r k₀) := by ring
          rw [h2] at h1
          have h3 := (abs_sub_le_max G v (T - r k) (T - r k₀)).trans_lt (max_lt hlt hk₀)
          linarith
        have hsum : ∑ k : Fin 5, logNeg G (T - r k) v = logNeg G (T - r k₀) v := by
          rw [Finset.sum_eq_single k₀]
          · intro k _ hne; exact hother k hne
          · intro h; exact absurd (Finset.mem_univ k₀) h
        rw [hsum, logNeg_eq_neg_log_of_lt_one G hk₀]
        have hysq : G.abs v (y k₀) ^ 2 = G.abs v (T - r k₀) := by
          rw [← map_pow, hy k₀, map_mul, hα1 k₀, one_mul]
        have hyle : G.abs v (y k₀) ≤ 1 := by
          nlinarith [(G.abs v).nonneg (y k₀)]
        have hDyle : G.abs v (D (y k₀)) ≤ m v D := abs_der_le_of_le_one G hv D hyle
        have h2 : G.abs v ((2 : ℚ) : K) = 1 := hrat 2 (by norm_num)
        have hprod1 : 1 = G.abs v (y k₀) * G.abs v (D (y k₀)) := by
          have h := congrArg (G.abs v) (hDy k₀)
          rw [hα1 k₀, map_mul, map_mul] at h
          have h2' : G.abs v (2 : K) = 1 := by simpa using h2
          rw [h2', one_mul] at h
          exact h.symm
        have hmul_ge : 1 ≤ G.abs v (y k₀) * m v D := by
          rw [hprod1]
          exact mul_le_mul_of_nonneg_left hDyle ((G.abs v).nonneg _)
        have hsq_ge : 1 ≤ G.abs v (T - r k₀) * (m v D) ^ 2 := by
          rw [← hysq, ← mul_pow]
          exact one_le_pow₀ hmul_ge
        have hpos_tr : 0 < G.abs v (T - r k₀) := (G.abs v).pos (hTr_ne k₀)
        have hlog_ge : 0 ≤ Real.log (G.abs v (T - r k₀) * (m v D) ^ 2) :=
          Real.log_nonneg hsq_ge
        rw [Real.log_mul hpos_tr.ne' (pow_pos hmpos 2).ne', Real.log_pow, Nat.cast_ofNat] at hlog_ge
        linarith
      · push Not at hex
        have hsum0 : ∑ k : Fin 5, logNeg G (T - r k) v = 0 :=
          Finset.sum_eq_zero fun k _ => logNeg_eq_zero_of_one_le G (hex k)
        rw [hsum0, mul_zero]
        have h1 : 1 ≤ m v D := by
          have := abs_der_le_of_le_one G hv D hT
          rwa [hDT, map_one] at this
        exact Real.log_nonneg h1
    · have hsum0 : ∑ k : Fin 5, logNeg G (T - r k) v = 0 := by
        refine Finset.sum_eq_zero fun k _ => logNeg_eq_zero_of_one_le G ?_
        have hneg : G.abs v (-r k) < G.abs v T := by
          rw [AbsoluteValue.map_neg]; exact lt_of_le_of_lt (hr1 k) hT
        have heq : G.abs v (T - r k) = G.abs v T := by
          simpa [sub_eq_add_neg] using abs_add_eq_left_of_lt G hneg
        rw [heq]; exact hT.le
      rw [hsum0, mul_zero, add_zero, logPos_eq_log_max, max_eq_right hT.le]
      have hbd := abs_der_le_max_sq G hv D T
      rw [hDT, map_one, max_eq_right hT.le] at hbd
      have hTpos_v : 0 < G.abs v T := zero_lt_one.trans hT
      have hlog := Real.log_nonneg hbd
      rw [Real.log_mul (pow_pos hTpos_v 2).ne' hmpos.ne', Real.log_pow, Nat.cast_ofNat] at hlog
      linarith
  have hint_lhs : Integrable (fun v =>
      -2 * logPos G T v + (1 / 2 : ℝ) * ∑ k : Fin 5, logNeg G (T - r k) v) G.μ :=
    ((integrable_logPos G T).const_mul (-2)).add
      ((integrable_finsetSum _ fun k _ => integrable_logNeg G (T - r k)).const_mul (1 / 2))
  have hint_rhs : Integrable (fun v => Real.log (m v D)) G.μ := hm.integrable D
  have hint := integral_mono_ae hint_lhs hint_rhs hpt
  have hdeg : ∫ v, Real.log (m v D) ∂G.μ ≤ 0 := integral_log_der_le_zero hm hmin b
  have hlhs_eq : ∫ v, (-2 * logPos G T v + (1 / 2 : ℝ) * ∑ k : Fin 5, logNeg G (T - r k) v) ∂G.μ =
      (1 / 2 : ℝ) * heightG G T := by
    rw [integral_add ((integrable_logPos G T).const_mul (-2))
        ((integrable_finsetSum _ fun k _ => integrable_logNeg G (T - r k)).const_mul (1 / 2)),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ (fun k _ => integrable_logNeg G (T - r k))]
    have hsum_eq : ∑ k : Fin 5, ∫ v, logNeg G (T - r k) v ∂G.μ = 5 * heightG G T := by
      have hterm : ∀ k : Fin 5, ∫ v, logNeg G (T - r k) v ∂G.μ = heightG G T := fun k => by
        rw [integral_logNeg_eq_heightG, heightG_sub_alg G T (r k) (hr_alg k)]
      simp_rw [hterm]
      norm_num
    rw [hsum_eq]
    change -2 * heightG G T + 1 / 2 * (5 * heightG G T) = 1 / 2 * heightG G T
    ring
  linarith

theorem contradiction_dimOne_X_alg
    {G : GloballyValuedField K V} {τ : V → ℝ}
    {m : AdelicMetric G (Derivation ℚ K K)}
    [FiniteDimensional K (Derivation ℚ K K)]
    (hm : m.Good) (hmin : m.MinGE 0)
    (hball : ∀ᵐ v ∂G.μ, ∀ D c, m v D ≤ c ↔
      ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c)
    {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A)
    (hXalg : IsAlgebraic ℚ X)
    (htb : IsTranscendenceBasis ℚ ![A])
    {n₀ : Fin 26} (hpos : 0 < heightG G (Y n₀)) :
    False := by
  classical
  let b : Basis (Fin 1) K (Derivation ℚ K K) := derivationBasisOfTranscendenceBasis htb
  have hDA : b 0 A = 1 := by
    simpa using derivationBasisOfTranscendenceBasis_apply htb 0 0
  let c : Fin 26 → K := fun n => -((X + (n : K)) ^ 2)
  have hc_alg : ∀ n, IsAlgebraic ℚ (c n) := fun n =>
    ((hXalg.add (isAlgebraic_natCast (R := ℚ) n.val)).pow 2).neg
  have hApos : 0 < heightG G A := by
    have h1 : heightG G (Y n₀ ^ 2) = heightG G (A - c n₀) := by
      congr 1; rw [hY n₀]; simp only [c]; ring
    rw [heightG_sq, heightG_sub_alg G A (c n₀) (hc_alg n₀)] at h1
    linarith
  have hfib : ∀ w : K, (Finset.univ.filter fun n : Fin 26 => c n = w).card ≤ 2 := by
    intro w
    by_contra hgt
    push Not at hgt
    obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hgt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hi hj hk
    have h1 : (X + (i : K)) ^ 2 = (X + (j : K)) ^ 2 := by linear_combination -hi + hj
    have h2 : (X + (i : K)) ^ 2 = (X + (k : K)) ^ 2 := by linear_combination -hi + hk
    have h1' : ((i : K) - (j : K)) * (2 * X + (i : K) + (j : K)) = 0 := by linear_combination h1
    have h2' : ((i : K) - (k : K)) * (2 * X + (i : K) + (k : K)) = 0 := by linear_combination h2
    have hij' : (i : K) - (j : K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)
    have hik' : (i : K) - (k : K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hik)
    have h3 : 2 * X + (i : K) + (j : K) = 0 := (mul_eq_zero.mp h1').resolve_left hij'
    have h4 : 2 * X + (i : K) + (k : K) = 0 := (mul_eq_zero.mp h2').resolve_left hik'
    have hjk' : (j : K) = (k : K) := by linear_combination h3 - h4
    exact hjk (Fin.ext (by exact_mod_cast hjk'))
  let img := Finset.univ.image c
  have himg_card : 5 ≤ img.card := by
    have hsum : 26 = ∑ w ∈ img, (Finset.univ.filter fun n : Fin 26 => c n = w).card := by
      have := Finset.card_eq_sum_card_image c (Finset.univ : Finset (Fin 26))
      simpa [img] using this
    have hle : ∑ w ∈ img, (Finset.univ.filter fun n : Fin 26 => c n = w).card ≤ 2 * img.card := by
      calc ∑ w ∈ img, (Finset.univ.filter fun n : Fin 26 => c n = w).card
          ≤ ∑ _w ∈ img, 2 := Finset.sum_le_sum fun w _ => hfib w
        _ = 2 * img.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq himg_card
  let e : Fin 5 ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  have hmem : ∀ k : Fin 5, ∃ n : Fin 26, c n = (e k).val := fun k =>
    Finset.mem_image.mp (hSsub (e k).prop) |>.imp fun n hn => hn.2
  choose idx hidx using hmem
  have hr_inj : Function.Injective (fun k : Fin 5 => c (idx k)) := by
    intro k₁ k₂ heq
    dsimp only at heq
    rw [hidx k₁, hidx k₂] at heq
    exact e.injective (Subtype.ext heq)
  refine contradiction_five_sqrt_roots hm hmin hball b A hDA hApos
    (fun _ => 1) (fun k => c (idx k)) (fun k => Y (idx k))
    (fun _ => isAlgebraic_one) (fun _ => one_ne_zero)
    (fun k => hc_alg (idx k)) hr_inj (fun k => ?_)
  rw [hY (idx k), one_mul]
  simp only [c]
  ring

private lemma contradiction_dimOne_X_transc_phi_zero
    {G : GloballyValuedField K V} {τ : V → ℝ}
    {m : AdelicMetric G (Derivation ℚ K K)}
    [FiniteDimensional K (Derivation ℚ K K)]
    (hm : m.Good) (hmin : m.MinGE 0)
    (hball : ∀ᵐ v ∂G.μ, ∀ D c, m v D ≤ c ↔
      ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c)
    {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A)
    (hA0 : A ≠ 0)
    (htb : IsTranscendenceBasis ℚ ![X])
    {n₀ : Fin 26} (hpos : 0 < heightG G (Y n₀))
    (hΦ : (derivationBasisOfTranscendenceBasis htb 0 A) ^ 2 + 4 * A = 0) :
    False := by
  classical
  let b : Basis (Fin 1) K (Derivation ℚ K K) := derivationBasisOfTranscendenceBasis htb
  set D : Derivation ℚ K K := b 0
  have hDX : D X = 1 := by
    simpa [b, D] using derivationBasisOfTranscendenceBasis_apply htb 0 0
  have hDA_ne : D A ≠ 0 := by
    intro h0
    have : 4 * A = 0 := by linear_combination hΦ - (D A) * h0
    exact hA0 ((mul_eq_zero.mp this).resolve_left (by norm_num))
  have hD2A : D (D A) + 2 = 0 := by
    have hd : D ((D A) ^ 2 + 4 * A) = 0 := by rw [hΦ, map_zero]
    have h4A : D ((4 : K) * A) = 4 * D A := by
      rw [show (4 : K) * A = (A + A) + (A + A) by ring, map_add, map_add]; ring
    have hexp : D ((D A) ^ 2 + 4 * A) = 2 * D A * (D (D A) + 2) := by
      rw [map_add, sq, Derivation.leibniz, smul_eq_mul, h4A]; ring
    rw [hexp] at hd
    exact (mul_eq_zero.mp hd).resolve_left (mul_ne_zero (by norm_num) hDA_ne)
  set c : K := -(D A + 2 * X) / 2
  have hc_alg : IsAlgebraic ℚ c := by
    rw [← der_eq_zero_iff_isAlgebraic htb]
    change D (-(D A + 2 * X) / 2) = 0
    have h2mul : ∀ z : K, D (2 * z) = 2 * D z := fun z => by
      rw [show (2 : K) * z = z + z by ring, map_add]; ring
    have h2c : 2 * c = -(D A + 2 * X) := by simp only [c]; ring
    have hD2c : D (2 * c) = 0 := by
      rw [h2c, map_neg, map_add, h2mul X, hDX]
      linear_combination -hD2A
    rw [h2mul c] at hD2c
    exact (mul_eq_zero.mp hD2c).resolve_left (by norm_num)
  have hDA_eq : D A = -2 * (X + c) := by simp only [c]; ring
  have hA_eq : A = -(X + c) ^ 2 := by
    have : 4 * (A + (X + c) ^ 2) = (D A) ^ 2 + 4 * A := by rw [hDA_eq]; ring
    have h0 : 4 * (A + (X + c) ^ 2) = 0 := this.trans hΦ
    have h1 : A + (X + c) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
    linear_combination h1
  have hY_fac : ∀ n : Fin 26, Y n ^ 2 = (2 * ((n : K) - c)) * (X - (-((n : K) + c) / 2)) := by
    intro n
    rw [hY n, hA_eq]
    ring
  have hXpos : 0 < heightG G X := by
    have hn₀_ne : (n₀ : K) - c ≠ 0 := by
      intro h0
      have hY0 : Y n₀ ^ 2 = 0 := by rw [hY_fac n₀, h0, mul_zero, zero_mul]
      have hYn0 : Y n₀ = 0 := eq_zero_of_pow_eq_zero hY0
      have hht0 : heightG G (Y n₀) = 0 := by
        simp [heightG, logPos, hYn0]
      linarith
    have hα_alg : IsAlgebraic ℚ (2 * ((n₀ : K) - c)) :=
      (isAlgebraic_natCast (R := ℚ) 2).mul ((isAlgebraic_natCast (R := ℚ) n₀.val).sub hc_alg)
    have hα_ne : 2 * ((n₀ : K) - c) ≠ 0 := mul_ne_zero (by norm_num) hn₀_ne
    have hr_alg : IsAlgebraic ℚ (-((n₀ : K) + c) / 2) := by
      rw [div_eq_mul_inv]
      exact (((isAlgebraic_natCast (R := ℚ) n₀.val).add hc_alg).neg).mul
        (isAlgebraic_natCast (R := ℚ) 2).inv
    have heq : heightG G (Y n₀ ^ 2) = heightG G (X - (-((n₀ : K) + c) / 2)) := by
      unfold heightG
      refine integral_congr_ae ?_
      filter_upwards [G.ae_rat] with v hrat
      rw [hY_fac n₀, logPos_eq_log_max, logPos_eq_log_max, map_mul,
        abs_eq_one_of_isAlgebraic G hrat hα_alg hα_ne, one_mul]
    rw [heightG_sq, heightG_sub_alg G X _ hr_alg] at heq
    linarith
  let good := Finset.univ.filter fun n : Fin 26 => (n : K) ≠ c
  have hgood_card : 5 ≤ good.card := by
    have hbad : (Finset.univ.filter fun n : Fin 26 => ¬ ((n : K) ≠ c)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hj
      exact Fin.ext (by exact_mod_cast hi.trans hj.symm)
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 26))) (p := fun n : Fin 26 => (n : K) ≠ c)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change good.card + _ = 26 at hsum
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgood_card
  let e : Fin 5 ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let idx : Fin 5 → Fin 26 := fun k => (e k).val
  have hidx_inj : Function.Injective idx := fun k₁ k₂ h => e.injective (Subtype.ext h)
  have hidx_ne : ∀ k : Fin 5, (idx k : K) ≠ c := fun k =>
    (Finset.mem_filter.mp (hSsub (e k).prop)).2
  refine contradiction_five_sqrt_roots hm hmin hball b X hDX hXpos
    (fun k => 2 * ((idx k : K) - c))
    (fun k => -((idx k : K) + c) / 2)
    (fun k => Y (idx k))
    (fun k => (isAlgebraic_natCast (R := ℚ) 2).mul
      ((isAlgebraic_natCast (R := ℚ) (idx k).val).sub hc_alg))
    (fun k => mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hidx_ne k)))
    (fun k => by
      rw [div_eq_mul_inv]
      exact (((isAlgebraic_natCast (R := ℚ) (idx k).val).add hc_alg).neg).mul
        (isAlgebraic_natCast (R := ℚ) 2).inv)
    (fun k₁ k₂ heq => by
      have h1 : (idx k₁ : K) = (idx k₂ : K) := by linear_combination -2 * heq
      exact hidx_inj (Fin.ext (by exact_mod_cast h1)))
    (fun k => hY_fac (idx k))

theorem contradiction_dimOne_X_transc
    {G : GloballyValuedField K V} {τ : V → ℝ}
    {m : AdelicMetric G (Derivation ℚ K K)}
    [FiniteDimensional K (Derivation ℚ K K)]
    (hm : m.Good) (hmin : m.MinGE 0)
    (hball : ∀ᵐ v ∂G.μ, ∀ D c, m v D ≤ c ↔
      ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (D x / x) ≤ c)
    {X A : K} {Y : Fin 26 → K}
    (hY : ∀ n : Fin 26, Y n ^ 2 = (X + (n : K)) ^ 2 + A)
    (hA0 : A ≠ 0)
    (htb : IsTranscendenceBasis ℚ ![X])
    {n₀ : Fin 26} (hpos : 0 < heightG G (Y n₀)) :
    False := by
  classical
  let b : Basis (Fin 1) K (Derivation ℚ K K) := derivationBasisOfTranscendenceBasis htb
  set D : Derivation ℚ K K := b 0
  set Φ : K := (D A) ^ 2 + 4 * A
  by_cases hΦ : Φ = 0
  · exact contradiction_dimOne_X_transc_phi_zero hm hmin hball hY hA0 htb hpos hΦ
  have hDX : D X = 1 := by
    simpa [b, D] using derivationBasisOfTranscendenceBasis_apply htb 0 0
  have hD_ne : D ≠ 0 := b.ne_zero 0
  have hDY_sq : ∀ n : Fin 26, 2 * Y n * D (Y n) = 2 * (X + (n : K)) + D A := by
    intro n
    have h1 : D (Y n ^ 2) = D ((X + (n : K)) ^ 2 + A) := congrArg D (hY n)
    have hlhs : D (Y n ^ 2) = 2 * Y n * D (Y n) := by
      rw [sq, Derivation.leibniz, smul_eq_mul]; ring
    have hrhs : D ((X + (n : K)) ^ 2 + A) = 2 * (X + (n : K)) + D A := by
      rw [map_add, sq, Derivation.leibniz, smul_eq_mul,
        map_add, hDX, der_eq_zero_of_isAlgebraic D (isAlgebraic_natCast (R := ℚ) n.val), add_zero]
      ring
    exact hlhs.symm.trans (h1.trans hrhs)
  have hY_ne : ∀ n : Fin 26, Y n ≠ 0 := by
    intro n h0
    have h1 := hY n
    rw [h0, zero_pow (by decide)] at h1
    have h2 := hDY_sq n
    rw [h0, mul_zero, zero_mul] at h2
    have hAeq : A = -((X + (n : K)) ^ 2) := by linear_combination -h1
    have hDAeq : D A = -2 * (X + (n : K)) := by linear_combination -h2
    apply hΦ
    simp only [Φ]
    rw [hDAeq, hAeq]
    ring
  have hΦ_L0 : Φ = (D (X ^ 2 + A)) ^ 2 - 4 * X * D (X ^ 2 + A) + 4 * (X ^ 2 + A) := by
    have hDL0 : D (X ^ 2 + A) = 2 * X + D A := by
      rw [map_add, sq, Derivation.leibniz, smul_eq_mul, hDX]; ring
    rw [hDL0]; simp only [Φ]; ring
  have hΦ_Yn : ∀ n : Fin 26,
      Φ = 4 * Y n * (Y n * (D (Y n)) ^ 2 - 2 * (X + (n : K)) * D (Y n) + Y n) := by
    intro n
    have h1 := hY n
    have h2 := hDY_sq n
    have h3 : (2 * Y n * D (Y n)) ^ 2 - 4 * (X + (n : K)) * (2 * Y n * D (Y n)) + 4 * (Y n ^ 2) =
        (2 * (X + (n : K)) + D A) ^ 2 - 4 * (X + (n : K)) * (2 * (X + (n : K)) + D A) +
        4 * ((X + (n : K)) ^ 2 + A) := by
      rw [h1, h2]
    linear_combination -h3
  have hup_pt : ∀ᵐ v ∂G.μ,
      logPos G Φ v ≤ 5 * logM G X A v + 2 * Real.log (m v D) := by
    filter_upwards [G.ae_rat, hball, hm.ae_nd] with v hrat hv hnd
    have hmpos : 0 < m v D := hnd.pos hD_ne
    set M := Mval G X A v
    have hM1 : 1 ≤ M := Mval_ge_one G X A v
    have hMpos : 0 < M := Mval_pos G X A v
    have hM2m : 1 ≤ M ^ 2 * m v D := by
      have h1 := abs_der_le_max_sq G hv D X
      rw [hDX, map_one] at h1
      have h2 : max 1 (G.abs v X) ≤ M := max_le hM1 (abs_X_le_Mval G X A v)
      calc (1 : ℝ) ≤ max 1 (G.abs v X) ^ 2 * m v D := h1
        _ ≤ M ^ 2 * m v D := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) h2 2) hmpos.le
    have hDL0 : G.abs v (D (X ^ 2 + A)) ≤ M ^ 2 * m v D := by
      have h1 := abs_der_le_max_sq G hv D (X ^ 2 + A)
      have h2 : max 1 (G.abs v (X ^ 2 + A)) ≤ M := max_le hM1 (abs_X2A_le_Mval G X A v)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) h2 2) hmpos.le)
    have h4 : G.abs v (4 : K) = 1 := by simpa using hrat 4 (by norm_num)
    have ht1 : G.abs v ((D (X ^ 2 + A)) ^ 2) ≤ M ^ 5 * (m v D) ^ 2 := by
      rw [map_pow]
      have hsq : G.abs v (D (X ^ 2 + A)) ^ 2 ≤ M ^ 4 * (m v D) ^ 2 := by
        calc G.abs v (D (X ^ 2 + A)) ^ 2 ≤ (M ^ 2 * m v D) ^ 2 :=
              pow_le_pow_left₀ ((G.abs v).nonneg _) hDL0 2
          _ = M ^ 4 * (m v D) ^ 2 := by ring
      have hM45 : M ^ 4 ≤ M ^ 5 := pow_le_pow_right₀ hM1 (by decide)
      exact hsq.trans (mul_le_mul_of_nonneg_right hM45 (pow_nonneg hmpos.le 2))
    have ht2 : G.abs v (4 * X * D (X ^ 2 + A)) ≤ M ^ 5 * (m v D) ^ 2 := by
      rw [map_mul, map_mul, h4, one_mul]
      calc G.abs v X * G.abs v (D (X ^ 2 + A))
          ≤ M * (M ^ 2 * m v D) := mul_le_mul (abs_X_le_Mval G X A v) hDL0
              ((G.abs v).nonneg _) hMpos.le
        _ ≤ M * (M ^ 2 * m v D) * (M ^ 2 * m v D) := le_mul_of_one_le_right (by positivity) hM2m
        _ = M ^ 5 * (m v D) ^ 2 := by ring
    have ht3 : G.abs v (4 * (X ^ 2 + A)) ≤ M ^ 5 * (m v D) ^ 2 := by
      rw [map_mul, h4, one_mul]
      calc G.abs v (X ^ 2 + A) ≤ M := abs_X2A_le_Mval G X A v
        _ ≤ M * (M ^ 2 * m v D) ^ 2 := le_mul_of_one_le_right hMpos.le (one_le_pow₀ hM2m)
        _ = M ^ 5 * (m v D) ^ 2 := by ring
    have h1le : 1 ≤ M ^ 5 * (m v D) ^ 2 := by
      calc (1 : ℝ) ≤ (M ^ 2 * m v D) ^ 2 := one_le_pow₀ hM2m
        _ = M ^ 4 * (m v D) ^ 2 := by ring
        _ ≤ M ^ 5 * (m v D) ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hM1 (by decide)) (pow_nonneg hmpos.le 2)
    have hΦ_le : G.abs v Φ ≤ M ^ 5 * (m v D) ^ 2 := by
      rw [hΦ_L0]
      exact (G.nonarch v _ _).trans (max_le ((abs_sub_le_max G v _ _).trans (max_le ht1 ht2)) ht3)
    rw [logPos_eq_log_max, logM_eq_log_Mval]
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le h1le hΦ_le)
    rw [Real.log_mul (pow_pos hMpos 5).ne' (pow_pos hmpos 2).ne',
      Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog
    exact hlog
  have hlo_pt : ∀ᵐ v ∂G.μ,
      ∑ n : Fin 26, logNeg G (Y n) v ≤
        logNeg G Φ v + 6 * logM G X A v + 3 * Real.log (m v D) := by
    filter_upwards [G.ae_rat, hball, hm.ae_nd] with v hrat hv hnd
    have hmpos : 0 < m v D := hnd.pos hD_ne
    set M := Mval G X A v
    have hM1 : 1 ≤ M := Mval_ge_one G X A v
    have hMpos : 0 < M := Mval_pos G X A v
    have hM2m : 1 ≤ M ^ 2 * m v D := by
      have h1 := abs_der_le_max_sq G hv D X
      rw [hDX, map_one] at h1
      have h2 : max 1 (G.abs v X) ≤ M := max_le hM1 (abs_X_le_Mval G X A v)
      calc (1 : ℝ) ≤ max 1 (G.abs v X) ^ 2 * m v D := h1
        _ ≤ M ^ 2 * m v D := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) h2 2) hmpos.le
    have h2m_nonneg : 0 ≤ 2 * logM G X A v + Real.log (m v D) := by
      rw [logM_eq_log_Mval]
      have hlog := Real.log_nonneg hM2m
      rw [Real.log_mul (pow_pos hMpos 2).ne' hmpos.ne', Real.log_pow, Nat.cast_ofNat] at hlog
      exact hlog
    have hsingle : ∀ n : Fin 26, G.abs v (Y n) < 1 →
        logNeg G (Y n) v ≤ logNeg G Φ v + 4 * logM G X A v + 2 * Real.log (m v D) := by
      intro n hlt
      have hDY : G.abs v (D (Y n)) ≤ m v D := abs_der_le_of_le_one G hv D hlt.le
      have hXn : G.abs v (X + (n : K)) ≤ M := by
        refine (G.nonarch v _ _).trans (max_le (abs_X_le_Mval G X A v) ?_)
        simpa using (abs_rat_le_one G hrat n.val).trans hM1
      have h2 : G.abs v (2 : K) = 1 := by simpa using hrat 2 (by norm_num)
      have h4 : G.abs v (4 : K) = 1 := by simpa using hrat 4 (by norm_num)
      have hp1 : G.abs v (Y n * (D (Y n)) ^ 2) ≤ M ^ 4 * (m v D) ^ 2 := by
        rw [map_mul, map_pow]
        calc G.abs v (Y n) * G.abs v (D (Y n)) ^ 2
            ≤ 1 * (m v D) ^ 2 := mul_le_mul hlt.le
                (pow_le_pow_left₀ ((G.abs v).nonneg _) hDY 2)
                (pow_nonneg ((G.abs v).nonneg _) 2) zero_le_one
          _ = 1 * (m v D) ^ 2 := rfl
          _ ≤ M ^ 4 * (m v D) ^ 2 := mul_le_mul_of_nonneg_right
              (one_le_pow₀ hM1) (pow_nonneg hmpos.le 2)
      have hp2 : G.abs v (2 * (X + (n : K)) * D (Y n)) ≤ M ^ 4 * (m v D) ^ 2 := by
        rw [map_mul, map_mul, h2, one_mul]
        calc G.abs v (X + (n : K)) * G.abs v (D (Y n))
            ≤ M * m v D := mul_le_mul hXn hDY ((G.abs v).nonneg _) hMpos.le
          _ ≤ M * m v D * (M ^ 2 * m v D) := le_mul_of_one_le_right (by positivity) hM2m
          _ = M ^ 3 * (m v D) ^ 2 := by ring
          _ ≤ M ^ 4 * (m v D) ^ 2 := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hM1 (by decide)) (pow_nonneg hmpos.le 2)
      have hp3 : G.abs v (Y n) ≤ M ^ 4 * (m v D) ^ 2 := by
        calc G.abs v (Y n) ≤ 1 := hlt.le
          _ ≤ (M ^ 2 * m v D) ^ 2 := one_le_pow₀ hM2m
          _ = M ^ 4 * (m v D) ^ 2 := by ring
      have hΦ_bd : G.abs v Φ ≤ G.abs v (Y n) * (M ^ 4 * (m v D) ^ 2) := by
        rw [hΦ_Yn n, map_mul, map_mul, h4, one_mul]
        exact mul_le_mul_of_nonneg_left
          ((G.nonarch v _ _).trans (max_le ((abs_sub_le_max G v _ _).trans (max_le hp1 hp2)) hp3))
          ((G.abs v).nonneg _)
      have hΦpos : 0 < G.abs v Φ := (G.abs v).pos hΦ
      have hYpos : 0 < G.abs v (Y n) := (G.abs v).pos (hY_ne n)
      have hlog := Real.log_le_log hΦpos hΦ_bd
      rw [Real.log_mul hYpos.ne' (by positivity),
        Real.log_mul (pow_pos hMpos 4).ne' (pow_pos hmpos 2).ne',
        Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog
      rw [logNeg_eq_neg_log_of_lt_one G hlt, logM_eq_log_Mval]
      have hnegΦ : -Real.log (G.abs v Φ) ≤ logNeg G Φ v := by
        rw [logNeg_eq_max]; exact le_max_right _ _
      linarith
    let S := Finset.univ.filter fun n : Fin 26 => G.abs v (Y n) < 1
    have hsum_eq : ∑ n : Fin 26, logNeg G (Y n) v = ∑ n ∈ S, logNeg G (Y n) v := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun n _ hn => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hn
      exact logNeg_eq_zero_of_one_le G hn
    rw [hsum_eq]
    have hcard : S.card ≤ 2 := card_lt_one_le_two G hY hrat
    have hS_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hS_cases with hc0 | hc1 | hc2
    · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty]
      linarith [logNeg_nonneg G Φ v, h2m_nonneg]
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc1
      have hrlt : G.abs v (Y r) < 1 := by
        have : r ∈ S := by rw [hr]; exact Finset.mem_singleton_self r
        exact (Finset.mem_filter.mp this).2
      rw [hr, Finset.sum_singleton]
      linarith [hsingle r hrlt, h2m_nonneg]
    · obtain ⟨r, s, hrs, hSrs⟩ := Finset.card_eq_two.mp hc2
      have hrm : r ∈ S := by rw [hSrs]; simp
      have hsm : s ∈ S := by rw [hSrs]; simp
      have hrlt : G.abs v (Y r) < 1 := (Finset.mem_filter.mp hrm).2
      have hslt : G.abs v (Y s) < 1 := (Finset.mem_filter.mp hsm).2
      rw [hSrs, Finset.sum_pair hrs]
      have hdiff : 2 * Y r * D (Y r) - 2 * Y s * D (Y s) = ((2 * ((r.val : ℚ) - (s.val : ℚ)) : ℚ) : K) := by
        rw [hDY_sq r, hDY_sq s]; push_cast; ring
      have hdiff1 : G.abs v (2 * Y r * D (Y r) - 2 * Y s * D (Y s)) = 1 := by
        rw [hdiff]
        refine hrat _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr ?_))
        exact_mod_cast Fin.val_ne_of_ne hrs
      have h2 : G.abs v (2 : K) = 1 := by simpa using hrat 2 (by norm_num)
      have hmax1 : 1 ≤ max (G.abs v (Y r) * m v D) (G.abs v (Y s) * m v D) := by
        rw [← hdiff1]
        refine (abs_sub_le_max G v _ _).trans (max_le_max ?_ ?_)
        · rw [map_mul, map_mul, h2, one_mul]
          exact mul_le_mul_of_nonneg_left (abs_der_le_of_le_one G hv D hrlt.le) ((G.abs v).nonneg _)
        · rw [map_mul, map_mul, h2, one_mul]
          exact mul_le_mul_of_nonneg_left (abs_der_le_of_le_one G hv D hslt.le) ((G.abs v).nonneg _)
      rcases le_max_iff.mp hmax1 with h1r | h1s
      · have hlogr : logNeg G (Y r) v ≤ Real.log (m v D) := by
          rw [logNeg_eq_neg_log_of_lt_one G hrlt]
          have hlog := Real.log_nonneg h1r
          rw [Real.log_mul ((G.abs v).pos (hY_ne r)).ne' hmpos.ne'] at hlog
          linarith
        linarith [hlogr, hsingle s hslt, logM_nonneg G X A v]
      · have hlogs : logNeg G (Y s) v ≤ Real.log (m v D) := by
          rw [logNeg_eq_neg_log_of_lt_one G hslt]
          have hlog := Real.log_nonneg h1s
          rw [Real.log_mul ((G.abs v).pos (hY_ne s)).ne' hmpos.ne'] at hlog
          linarith
        linarith [hlogs, hsingle r hrlt, logM_nonneg G X A v]
  have hdeg : ∫ v, Real.log (m v D) ∂G.μ ≤ 0 := integral_log_der_le_zero hm hmin b
  have hup_int : heightG G Φ ≤ 5 * ∫ v, logM G X A v ∂G.μ + 2 * ∫ v, Real.log (m v D) ∂G.μ := by
    have hint := integral_mono_ae (integrable_logPos G Φ)
      (((integrable_logM G X A).const_mul 5).add ((hm.integrable D).const_mul 2)) hup_pt
    simp only [Pi.add_apply] at hint
    rw [integral_add ((integrable_logM G X A).const_mul 5) ((hm.integrable D).const_mul 2),
      integral_const_mul, integral_const_mul] at hint
    exact hint
  have hlo_int : ∑ n : Fin 26, ∫ v, logNeg G (Y n) v ∂G.μ ≤
      heightG G Φ + 6 * ∫ v, logM G X A v ∂G.μ + 3 * ∫ v, Real.log (m v D) ∂G.μ := by
    have h12 : Integrable (fun v => logNeg G Φ v + 6 * logM G X A v) G.μ :=
      (integrable_logNeg G Φ).add ((integrable_logM G X A).const_mul 6)
    have hint := integral_mono_ae
      (integrable_finsetSum _ fun n _ => integrable_logNeg G (Y n))
      (h12.add ((hm.integrable D).const_mul 3)) hlo_pt
    simp only [Pi.add_apply] at hint
    rw [integral_finsetSum _ (fun n _ => integrable_logNeg G (Y n)),
      integral_add h12 ((hm.integrable D).const_mul 3),
      integral_add (integrable_logNeg G Φ) ((integrable_logM G X A).const_mul 6),
      integral_const_mul, integral_const_mul, integral_logNeg_eq_heightG] at hint
    exact hint
  have hsum_ge := twelve_mul_integral_logM_le_sum_logNeg G hY
  have hMpos := integral_logM_pos G hY hpos
  linarith

end CaseDimOne

end BuchiSquareUniform
