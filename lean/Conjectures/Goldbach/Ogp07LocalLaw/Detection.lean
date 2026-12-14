import Conjectures.Goldbach.Ogp02GowersShort.Compare
import Conjectures.Goldbach.Ogp02GowersShort.Scale
import Conjectures.Goldbach.Ogp02GowersShort.DualDFT
import Conjectures.Goldbach.Ogp02GowersShort.Global
import Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

/- Adapted from lovelytoady, Ogp02GowersShort, b14514ddf.
   We stop the descent at detection of a progression so that both
   polynomial classes can use the same linear cancellation input. -/

/- Progressions -/
noncomputable section
namespace OGPWindow
open Finset
open scoped Classical

def LargeAP (X : ℕ) (f : ℕ → ℂ) (Y : ℝ) : Prop :=
  ∃ u d k : ℕ, 1 ≤ u ∧ 0 < d ∧ 0 < k ∧ u+(k-1)*d ≤ X ∧
    (X : ℝ)/Y ≤ ‖∑ i ∈ range k, f (u+i*d)‖

theorem LargeAP.mono {X : ℕ} {f : ℕ → ℂ} {Y Z : ℝ} (h : LargeAP X f Y)
    (hY : 0 < Y) (hYZ : Y ≤ Z) : LargeAP X f Z := by
  obtain ⟨u,d,k,hu,hd,hk,hle,hs⟩ := h
  exact ⟨u,d,k,hu,hd,hk,hle,(div_le_div_of_nonneg_left (by positivity) hY hYZ).trans hs⟩

theorem LargeAP.ext {X : ℕ} {f : ℕ → ℂ} {Y : ℝ} (h : LargeAP X f Y) :
    LargeAP X (extZero f) Y := by
  obtain ⟨u,d,k,hu,hd,hk,hle,hs⟩ := h
  refine ⟨u,d,k,hu,hd,hk,hle,?_⟩
  have he : ∑ i ∈ range k, extZero f (u+i*d) = ∑ i ∈ range k, f (u+i*d) := by
    exact sum_congr rfl fun i _ => ext_pos (by omega) _
  rwa [he]

def height (η : ℝ) : ℝ := 1 - Real.log η

theorem height_one {η : ℝ} (hp : 0 < η) (hl : η ≤ 1) : 1 ≤ height η := by
  unfold height
  linarith [Real.log_nonpos hp.le hl]

def Detection (s : ℕ) (E : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (X : ℕ) (f : ℕ → ℂ), 16 ≤ X → B f → f 1 = 1 →
    ∀ η : ℝ, 0 < η → η ≤ U s X f →
      Real.log (Real.log X) ≤ K * height η ^ E ∨
        LargeAP X f (Real.exp (K * height η ^ E))

end OGPWindow

end

/- Band -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

/- The range of primes has adjustable lower and upper cutoffs. -/
def initialPrimes (t : ℝ) : Finset ℕ := (Icc 2 ⌊Real.exp t⌋₊).filter Nat.Prime

def band (D : ℝ) := initialPrimes (D ^ 24) \ initialPrimes D

def mass (D : ℝ) := ∑ p ∈ band D, 1 / (p : ℝ)

theorem band_mem {D : ℝ} {p : ℕ} (hp : p ∈ band D) :
    p.Prime ∧ Real.exp D < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (D ^ 24) := by
  obtain ⟨ht, hb⟩ := mem_sdiff.mp hp
  obtain ⟨ht, hp'⟩ := mem_filter.mp ht
  obtain ⟨h₂, hu⟩ := mem_Icc.mp ht
  refine ⟨hp', ?_, (Nat.le_floor_iff (Real.exp_pos _).le).mp hu⟩
  by_contra! hn
  exact hb (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂, Nat.le_floor hn⟩, hp'⟩)

theorem band_size (D : ℝ) : ((band D).card : ℝ) ≤ Real.exp (D ^ 24) := by
  have h : band D ⊆ Ioc 0 ⌊Real.exp (D ^ 24)⌋₊ := by
    intro p hp
    obtain ⟨h, -, hu⟩ := band_mem hp
    exact mem_Ioc.mpr ⟨h.pos, Nat.le_floor hu⟩
  have hc := card_le_card h
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)

theorem mass_estimate : ∃ d : ℝ, 128 ≤ d ∧ ∀ D : ℝ, d ≤ D →
    12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2 := by
  obtain ⟨M, _, C, hC, _, h⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.main inferInstance
  refine ⟨max 128 (2*C+4), le_max_left _ _, ?_⟩
  intro D hD
  obtain ⟨hd, hc⟩ := max_le_iff.mp hD
  have h1 : 1 ≤ D := by linarith
  have hl : 1 ≤ Real.log D := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_three])
  have hm : ∀ t : ℝ, D ≤ t →
      |(∑ p ∈ initialPrimes t, 1 / (p : ℝ)) - Real.log t - M| ≤ 2 := by
    intro t ht
    let n := ⌊Real.exp t⌋₊
    have h3 : 3 ≤ n := Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp t])
    have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hle : Real.log (n:ℝ) ≤ t :=
      (Real.log_le_iff_le_exp hpos).mpr (Nat.floor_le (Real.exp_pos _).le)
    have hlo : t / 2 ≤ Real.log (n:ℝ) := by
      rw [Real.le_log_iff_exp_le hpos]
      have he : 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t/2)]
      have he' : Real.exp t = Real.exp (t/2) * Real.exp (t/2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hn : Real.exp t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
      nlinarith only [hn, he', he]
    have hlp : 0 < Real.log (n:ℝ) := by linarith
    have hh := ((h n h3).2.1).trans ((div_le_one hlp).mpr (by linarith))
    change |(∑ p ∈ initialPrimes t, 1 / (p : ℝ)) - (Real.log (Real.log (n:ℝ)) + M)| ≤ 1 at hh
    have htl := Real.log_le_log (by linarith : 0 < t) (show t ≤ 2 * Real.log (n:ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hlp.ne'] at htl
    rw [abs_le] at hh ⊢
    constructor <;> linarith [Real.log_le_log hlp hle, Real.log_two_lt_d9]
  have h24 := le_self_pow₀ h1 (by decide : (24 : ℕ) ≠ 0)
  have hsub : initialPrimes D ⊆ initialPrimes (D ^ 24) :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr h24)))
  have hL := abs_le.mp (hm D le_rfl)
  have hR := hm _ h24
  rw [Real.log_pow] at hR
  norm_num only at hR
  have hR' := abs_le.mp hR
  unfold mass band
  rw [sum_sdiff_eq_sub hsub]
  constructor
  · linarith
  · nlinarith [Real.log_le_self (by linarith : 0 ≤ D)]

theorem mass_nonneg (D : ℝ) : 0 ≤ mass D := by
  unfold mass
  exact sum_nonneg fun _ _ => by positivity

theorem sieve_product {D : ℝ} (hd : 128 ≤ D) (h : 12 * Real.log D ≤ mass D) :
    (∏ p ∈ band D, (1 - 1 / (p : ℝ))) ≤ 1 / D ^ 12 := by
  calc
    _ ≤ ∏ p ∈ band D, Real.exp (-(1 / (p : ℝ))) := by
      apply prod_le_prod₀
      · intro p hp
        have hf : (2 : ℝ) ≤ p := by exact_mod_cast (band_mem hp).1.two_le
        exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < p)).mpr (by linarith))
      · intro p _
        linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    _ = Real.exp (-(mass D)) := by rw [← Real.exp_sum, sum_neg_distrib]; rfl
    _ ≤ Real.exp (-(Real.log (D ^ 12))) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, Real.log_pow]
      norm_num
      exact h
    _ = _ := by
      have : 0 < D := by linarith
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

theorem reserve {D : ℝ} (hd : 128 ≤ D) {i j : ℕ} (hij : i < j) :
    128 * D ^ i ≤ D ^ j := by
  have h : 1 ≤ D := by linarith
  calc
    _ ≤ D ^ i * D := by rw [mul_comm]; gcongr
    _ = D ^ (i + 1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h hij

theorem sieve_tail {D : ℝ} (hd : 128 ≤ D) {m : ℕ} (hm : D ^ 3 ≤ (m : ℝ))
    (hmass : mass D ≤ D ^ 2) :
    ∑ j ∈ Ioc (2 * m) (band D).card, mass D ^ j / (j.factorial : ℝ) ≤ 1 / D ^ 12 := by
  have h0 : 0 < D := by linarith
  have h1 : 1 ≤ D := by linarith
  have hs := mass_nonneg D
  have he : (2 : ℝ) ^ (2 * m) *
      ∑ j ∈ Ioc (2 * m) (band D).card, mass D ^ j / (j.factorial : ℝ)
        ≤ Real.exp (2 * mass D) := by
    rw [mul_sum]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * mass D)
      ((band D).card + 1))
    refine le_trans (b := ∑ j ∈ Ioc (2 * m) (band D).card,
        (2 * mass D) ^ j / (j.factorial : ℝ)) (sum_le_sum fun j hj => ?_) ?_
    · rw [mul_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (mem_Ioc.mp hj).1.le)
        (by positivity)) (by positivity)
    · refine sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr
        (Nat.lt_succ_of_le (mem_Ioc.mp hj).2)) (fun _ _ _ => by positivity)
  have ht : Real.exp (2 * mass D) * D ^ 12 ≤ (2 : ℝ) ^ (2 * m) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < D ^ 12), ← Real.exp_add,
      ← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (2 * m)), Real.exp_le_exp,
      Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_le_self h0.le, le_self_pow₀ h1 (by decide : (2 : ℕ) ≠ 0),
      reserve hd (by decide : (2 : ℕ) < 3),
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) m)]
  exact (le_div_iff₀' (by positivity : 0 < (2 : ℝ) ^ (2 * m))).mpr he |>.trans
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rwa [one_mul]))

theorem sieve_rounding {D X : ℝ} (hd : 128 ≤ D) (hx : 0 < X) (hl : D ^ 50 ≤ Real.log X)
    {m : ℕ} (hm : (m : ℝ) ≤ D ^ 4) :
    ∑ j ∈ Icc 0 (2 * m), ((band D).card.choose j : ℝ) ≤ X / D ^ 12 := by
  have h0 : 0 < D := by linarith
  have hr : ∀ j ∈ Icc 0 (2 * m), ((band D).card.choose j : ℝ) ≤ Real.exp (D ^ 29) := by
    intro j hj
    have hjm : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (mem_Icc.mp hj).2
    calc
      _ ≤ ((band D).card : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow _ _
      _ ≤ Real.exp (D ^ 24) ^ j := pow_le_pow_left₀ (by positivity) (band_size _) _
      _ = Real.exp (j * D ^ 24) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ 2 * D ^ 4 by linarith)
          (show (0 : ℝ) ≤ D ^ 24 by positivity), reserve hd (by decide : (28 : ℕ) < 29),
          (show 0 ≤ D ^ 28 by positivity)]
  calc
    _ ≤ ∑ _j ∈ Icc 0 (2 * m), Real.exp (D ^ 29) := sum_le_sum hr
    _ = (2 * (m : ℝ) + 1) * Real.exp (D ^ 29) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.sub_zero]
      push_cast
      rfl
    _ ≤ Real.exp (D ^ 5) * Real.exp (D ^ 29) := by
      gcongr
      linarith [reserve hd (by decide : (4 : ℕ) < 5), Real.add_one_le_exp (D ^ 5)]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity), ← Real.exp_add,
        ← Real.exp_log (by positivity : (0 : ℝ) < D ^ 12), ← Real.exp_add,
        ← Real.le_log_iff_exp_le hx, Real.log_pow]
      push_cast
      linarith [reserve hd (by decide : (29 : ℕ) < 50), reserve hd (by decide : (5 : ℕ) < 29),
        reserve hd (by decide : (1 : ℕ) < 5), Real.log_le_self h0.le]

end OGPWindow.High

end

/- Sieve -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem sum_multiples {M : Type} [AddCommMonoid M] (Z : ℕ) {p : ℕ} (hp : 0 < p)
    (F : ℕ → M) :
    ∑ n ∈ (Ioc Z (2 * Z)).filter (fun n => p ∣ n), F n =
      ∑ b ∈ Ioc (Z / p) (2 * Z / p), F (p * b) := by
  symm
  refine sum_bij (fun b _ => p * b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hb
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ?_, dvd_mul_right _ _⟩
    rw [mul_comm p b]
    exact ⟨(Nat.div_lt_iff_lt_mul hp).mp hl, (Nat.le_div_iff_mul_le hp).mp hu⟩
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    refine ⟨n / p, mem_Ioc.mpr ?_, Nat.mul_div_cancel' hd⟩
    rw [Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp, Nat.div_mul_cancel hd]
    exact mem_Ioc.mp hn

theorem square_error {X Z : ℕ} (hz : 2 * Z ≤ X)
    {D : ℝ} (hd : 128 ≤ D) (hmass : mass D ≤ D ^ 2) (he : D ^ 14 ≤ Real.exp D) :
    (∑ p ∈ band D, (((Ioc Z (2 * Z)).filter (fun n => p ^ 2 ∣ n)).card : ℝ)) ≤
      (X : ℝ) / D ^ 12 := by
  have h0 : 0 < D := by linarith
  calc
    _ ≤ ∑ p ∈ band D, ((X : ℝ) / Real.exp D) * (1 / (p : ℝ)) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp', he', -⟩ := band_mem hp
      have hpos := hp'.pos
      have hs := sum_multiples Z (pow_pos hpos 2) (fun _ => (1 : ℝ))
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc] at hs
      rw [hs]
      calc
        _ ≤ ((X / p ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.sub_le _ _).trans (Nat.div_le_div_right hz)
        _ ≤ (X : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        _ ≤ _ := by
          rw [Nat.cast_pow, sq, div_mul_div_comm, mul_one]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right he'.le (by positivity))
    _ = ((X : ℝ) / Real.exp D) * mass D := by rw [← mul_sum]; rfl
    _ ≤ ((X : ℝ) / D ^ 14) * D ^ 2 := by gcongr; exact mass_nonneg D
    _ = _ := by field_simp

theorem choose_sieve {D : ℝ} (hd : 128 ≤ D) :
    ∃ m : ℕ, D ^ 3 ≤ (m : ℝ) ∧ (m : ℝ) ≤ D ^ 4 := by
  have h1 : 1 ≤ D := by linarith
  refine ⟨⌈D ^ 3⌉₊, Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ D ^ 3),
    reserve hd (by decide : (3 : ℕ) < 4), one_le_pow₀ h1 (n := 3)]

def rweight (P : Finset ℕ) (f : ℕ → ℂ) (b : ℕ) : ℂ :=
  f b / ((1 + (P.filter (fun p => p ∣ b)).card : ℕ) : ℂ)

theorem rweight_one {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (P : Finset ℕ) (b : ℕ) :
    ‖rweight P f b‖ ≤ 1 := by
  rw [rweight, norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.le_add_right 1 _)).trans (hf b)

def lifted (P : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P.filter (fun p => p ∣ n), f p * rweight P f (n / p)

theorem combined_error {X Z : ℕ} (hz : 2 * Z ≤ X) (hz' : 1 ≤ Z)
    {D : ℝ} (hd : 128 ≤ D) (hl : D ^ 50 ≤ Real.log X) (he : D ^ 14 ≤ Real.exp D)
    (hmass : 12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2)
    {f F : ℕ → ℂ} (hf : B f) (hF : ∀ n, ‖F n‖ ≤ 1) :
    ‖(∑ n ∈ Ioc Z (2 * Z), f n * F n) -
      ∑ n ∈ Ioc Z (2 * Z), lifted (band D) f n * F n‖ ≤ 5 * ((X : ℝ) / D ^ 12) := by
  obtain ⟨m, hm, hm'⟩ := choose_sieve hd
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h := Conjectures.Goldbach.Ms02AdaptiveBandBonferroniAndRamareSplit Z m (band D) hz'
    (fun _ hp => (band_mem hp).1)
  dsimp only at h
  have hr := h.2 f F hf.2 (fun n hn => ⟨hf.1 n hn, hF n⟩)
  have ha := h.1
  have hs := sieve_product hd hmass.1
  have ht := sieve_tail hd hm hmass.2
  have hc := sieve_rounding hd hx hl hm'
  have hq := square_error hz hd hmass.2 he
  have hzX : (Z : ℝ) ≤ X := by exact_mod_cast (show Z ≤ X by omega)
  have ha' : (Z : ℝ) * ((∏ p ∈ band D, (1 - 1 / (p : ℝ))) +
      ∑ j ∈ Ioc (2 * m) (band D).card, mass D ^ j / (j.factorial : ℝ))
      ≤ 2 * ((X : ℝ) / D ^ 12) := by
    calc
      _ ≤ (Z : ℝ) * (1 / D ^ 12 + 1 / D ^ 12) :=
        mul_le_mul_of_nonneg_left (add_le_add hs ht) (by positivity)
      _ ≤ (X : ℝ) * (1 / D ^ 12 + 1 / D ^ 12) := by gcongr
      _ = _ := by ring
  have hv := ha.trans (add_le_add ha' hc)
  refine le_trans (le_of_eq ?_) (hr.trans ?_)
  · apply congrArg norm
    apply congrArg (fun v => (∑ n ∈ Ioc Z (2 * Z), f n * F n) - v)
    refine sum_congr rfl fun n _ => ?_
    apply congrArg (fun v => v * F n)
    unfold lifted
    refine sum_congr (by ext p; simp only [mem_filter]) fun p _ => ?_
    unfold rweight
    apply congrArg (fun s : Finset ℕ => f p * (f (n / p) / ((1 + s.card : ℕ) : ℂ)))
    ext q
    simp only [mem_filter]
  · refine le_trans (add_le_add hv (mul_le_mul_of_nonneg_left
        (le_trans (le_of_eq ?_) hq) (by norm_num))) ?_
    · apply sum_congr rfl
      intro p _
      apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
      ext n
      simp only [mem_filter]
    · exact le_of_eq (by ring)

def rowSum (Z : ℕ) (β F : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∑ b ∈ Ioc (Z / p) (2 * Z / p), β b * F (p * b)

theorem lifted_sum (D : ℝ) (Z : ℕ) (f F : ℕ → ℂ) :
    ∑ n ∈ Ioc Z (2 * Z), lifted (band D) f n * F n =
      ∑ p ∈ band D, f p * rowSum Z (rweight (band D) f) F p := by
  simp only [lifted, sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter, sum_multiples Z (band_mem hp).1.pos, rowSum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.mul_div_cancel_left _ (band_mem hp).1.pos, mul_assoc]

theorem rows_large {X Z : ℕ} (hz : 2 * Z ≤ X) (hz' : 1 ≤ Z)
    {D : ℝ} (hd : 128 ≤ D) (hl : D ^ 50 ≤ Real.log X) (he : D ^ 14 ≤ Real.exp D)
    (hmass : 12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2)
    {f F : ℕ → ℂ} (hf : B f) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hc : (X : ℝ) / D ^ 4 ≤ ‖∑ n ∈ Ioc Z (2 * Z), f n * F n‖) :
    (X : ℝ) / D ^ 6 ≤ ∑ p ∈ band D, ‖rowSum Z (rweight (band D) f) F p‖ := by
  have h0 : 0 < D := by linarith
  have h1 : 1 ≤ D := by linarith
  have hr := combined_error hz hz' hd hl he hmass hf hF
  have hsub := (norm_sub_norm_le _ _).trans hr
  rw [lifted_sum] at hsub
  have hs : (X : ℝ) / D ^ 6 + 5 * ((X : ℝ) / D ^ 12) ≤ (X : ℝ) / D ^ 4 := by
    have hh : D ^ 6 + 5 ≤ D ^ 8 := by
      linarith [reserve hd (by decide : (6 : ℕ) < 8), one_le_pow₀ h1 (n := 6)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) X)]
  refine le_trans (b := ‖∑ p ∈ band D, f p * rowSum Z (rweight (band D) f) F p‖)
    (by linarith only [hsub, hc, hs]) ((norm_sum_le _ _).trans <| sum_le_sum fun p hp => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf.1 p (band_mem hp).1.pos)

end OGPWindow.High

end

/- Blocks -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem block_index {D : ℝ} {p : ℕ} (hp : p ∈ band D) :
    Nat.log 2 p ∈ Icc 0 ⌊2 * D ^ 24⌋₊ := by
  obtain ⟨hp', -, hu⟩ := band_mem hp
  have h : (2 : ℝ) ^ Nat.log 2 p ≤ (p : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hp'.ne_zero
  have he := Real.log_le_log (by positivity) (h.trans hu)
  rw [Real.log_exp, Real.log_pow] at he
  refine mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor ?_⟩
  have hj := Nat.cast_nonneg (α := ℝ) (Nat.log 2 p)
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hj]

theorem prime_block {p : ℕ} (hp : p.Prime) : mark (2 ^ Nat.log 2 p) p := by
  refine ⟨hp, Nat.pow_log_le_self 2 hp.ne_zero, ?_⟩
  rw [mul_comm, ← pow_succ]
  exact Nat.lt_pow_succ_log_self (by decide) p

theorem block_choice {D X : ℝ} (hd : 128 ≤ D) (hx : 0 < X) (v : ℕ → ℝ)
    (hv : ∀ p, 0 ≤ v p) (hs : X / D ^ 6 ≤ ∑ p ∈ band D, v p) :
    ∃ A : ℕ, 0 < A ∧ Real.exp D < 2 * (A : ℝ) ∧ (A : ℝ) ≤ Real.exp (D ^ 24) ∧
      X / D ^ 32 ≤ ∑ p ∈ (range (2 * A)).filter (mark A), v p := by
  let J := Icc 0 ⌊2 * D ^ 24⌋₊
  let S := fun j => (band D).filter (fun p => Nat.log 2 p = j)
  let V := fun j => ∑ p ∈ S j, v p
  have h0 : 0 < D := by linarith
  have hc : (J.card : ℝ) ≤ D ^ 26 := by
    unfold J
    rw [Nat.card_Icc, Nat.sub_zero]
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2 * D ^ 24), reserve hd (by decide : (24 : ℕ) < 26),
      one_le_pow₀ (show 1 ≤ D by linarith) (n := 24)]
  obtain ⟨j, _, hm⟩ := exists_max_image J V ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  have hsum : ∑ j ∈ J, V j = ∑ p ∈ band D, v p :=
    sum_fiberwise_of_maps_to (g := Nat.log 2) (fun _ hp => block_index hp) v
  have hxv : X / D ^ 6 ≤ D ^ 26 * V j := by
    rw [← hsum] at hs
    refine hs.trans ((sum_le_card_nsmul J V (V j) hm).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sum_nonneg fun p _ => hv p)
  have hlow : X / D ^ 32 ≤ V j := by
    rw [show X / D ^ 32 = X / D ^ 6 / D ^ 26 by field_simp]
    exact (div_le_iff₀' (by positivity)).mpr hxv
  obtain ⟨p, hp⟩ : (S j).Nonempty := by
    by_contra hn
    have hz : V j = 0 := by simp [V, not_nonempty_iff_eq_empty.mp hn]
    exact (show 0 < X / D ^ 32 by positivity).not_ge (hlow.trans hz.le)
  have hm' : ∀ q ∈ S j, mark (2 ^ j) q := by
    intro q hq
    obtain ⟨hq, he⟩ := mem_filter.mp hq
    rw [← he]
    exact prime_block (band_mem hq).1
  obtain ⟨_, hA, hA'⟩ := hm' p hp
  obtain ⟨_, hlo, hup⟩ := band_mem (mem_filter.mp hp).1
  refine ⟨2 ^ j, by positivity, hlo.trans (by exact_mod_cast hA'),
    le_trans (by exact_mod_cast hA : ((2 ^ j : ℕ) : ℝ) ≤ p) hup, hlow.trans ?_⟩
  exact sum_le_sum_of_subset_of_nonneg
    (fun q hq => mem_filter.mpr ⟨mem_range.mpr (hm' q hq).2.2, hm' q hq⟩)
    (fun q _ _ => hv q)

end OGPWindow.High

end

/- Ends -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

def partialSum (g : ℕ → ℂ) (c : ℕ) := ∑ b ∈ range c, g b

theorem partial_sq {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (c : ℕ) :
    ‖partialSum g c‖ ^ 2 + ‖partialSum g c‖ ≤
      2 * ∑ i ∈ range c, ‖partialSum g (i + 1)‖ := by
  induction c with
  | zero => simp [partialSum]
  | succ c ih =>
    have hd : ‖partialSum g (c + 1)‖ - ‖partialSum g c‖ ≤ 1 := by
      unfold partialSum
      rw [sum_range_succ]
      linarith [hg c, norm_add_le (∑ b ∈ range c, g b) (g c)]
    rw [sum_range_succ]
    linarith [mul_le_mul_of_nonneg_right hd (add_nonneg (norm_nonneg (partialSum g (c + 1)))
      (norm_nonneg (partialSum g c)))]

theorem partial_bound {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {c M : ℕ} (h : c ≤ M) :
    ‖partialSum g c‖ ^ 2 ≤ 2 * ∑ i ∈ range M, ‖partialSum g (i + 1)‖ := by
  refine (le_add_of_nonneg_right (norm_nonneg _)).trans ((partial_sq hg c).trans ?_)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => norm_nonneg _)) (by norm_num)

theorem variable_ends {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {a b M : ℕ} (hab : a ≤ b) (hb : b < M) :
    ‖∑ i ∈ Ioc a b, g i‖ ^ 2 ≤ 8 * ∑ i ∈ range M, ‖partialSum g (i + 1)‖ := by
  have he : Ioc a b = Ico (a + 1) (b + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [he, sum_Ico_eq_sub g (by omega : a + 1 ≤ b + 1)]
  change ‖partialSum g (b + 1) - partialSum g (a + 1)‖ ^ 2 ≤ _
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2) ?_
  linarith [partial_bound hg (show a + 1 ≤ M by omega), partial_bound hg (show b + 1 ≤ M by omega),
    sq_nonneg (‖partialSum g (b + 1)‖ - ‖partialSum g (a + 1)‖)]

end OGPWindow.High

end

/- Interval -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem last_half {g : ℕ → ℂ} (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) {y Z : ℕ} (hz : Z = y / 2) :
    ‖∑ n ∈ Ioc Z y, g n‖ ≤ ‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1 := by
  rcases (show y = 2 * Z ∨ y = 2 * Z + 1 by omega) with h | h
  · rw [h]; linarith
  · rw [h, sum_Ioc_succ_top (by omega : Z ≤ 2 * Z)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hg _ (by omega)))

/- Maximize a penalized initial sum and compare with the sum at half the length. -/
theorem find_interval {g : ℕ → ℂ} (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    {D : ℝ} {X : ℕ} (hd : 128 ≤ D) (hl : D ^ 50 ≤ Real.log X)
    (hh : (X : ℝ) / D ≤ ‖∑ n ∈ Ioc 0 X, g n‖) :
    ∃ Z : ℕ, 1 ≤ Z ∧ 2 * Z ≤ X ∧ (X : ℝ) / D ^ 4 ≤ ‖∑ n ∈ Ioc Z (2 * Z), g n‖ := by
  have h0 : 0 < D := by linarith
  have hX : 16 * D ^ 2 ≤ (X : ℝ) := by
    linarith [reserve hd (by decide : (2 : ℕ) < 50), Real.log_le_self (Nat.cast_nonneg (α := ℝ) X),
      sq_nonneg D]
  let S := fun t => ∑ n ∈ Ioc 0 t, g n
  obtain ⟨y, hy, hmax⟩ := exists_max_image (Icc 0 X) (fun t => 2 * D * ‖S t‖ - (t : ℝ))
    ⟨X, mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩
  have hys : ‖S y‖ ≤ (y : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hv := sum_le_card_nsmul (Ioc 0 y) (fun n => ‖g n‖) 1
      (fun n hn => hg n (mem_Ioc.mp hn).1)
    simpa only [Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] using hv
  have hxy : (X : ℝ) ≤ 2 * D * y := by
    have hmx := hmax X (mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)
    change (X : ℝ) / D ≤ ‖S X‖ at hh
    have hw := (div_le_iff₀ h0).mp hh
    linarith [mul_le_mul_of_nonneg_left hys (by positivity : 0 ≤ 2 * D), Nat.cast_nonneg (α := ℝ) y]
  let Z := y / 2
  have hy2 : 2 ≤ y := by
    by_contra! hy'
    have h : (y : ℝ) ≤ 1 := by exact_mod_cast (show y ≤ 1 by omega)
    nlinarith
  have hyX := (mem_Icc.mp hy).2
  have hz : 2 * Z ≤ y := by unfold Z; omega
  refine ⟨Z, (by unfold Z; omega), hz.trans hyX, ?_⟩
  have hmy := hmax Z (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hsplit : S y = S Z + ∑ n ∈ Ioc Z y, g n :=
    (sum_Ioc_consecutive g (Nat.zero_le _) (by omega : Z ≤ y)).symm
  have hdif : (y : ℝ) ≤ 4 * D * (‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1) := by
    have hnorm : ‖S y‖ ≤ ‖S Z‖ + (‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (last_half hg rfl))
    linarith only [hmy, mul_le_mul_of_nonneg_left hnorm h0.le,
      (show 2 * (Z : ℝ) ≤ y by exact_mod_cast hz)]
  have hlarge : (X : ℝ) / (8 * D ^ 2) ≤ ‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hxy, mul_le_mul_of_nonneg_left hdif h0.le]
  have hsmall := (one_le_div (by positivity : 0 < 16 * D ^ 2)).mpr hX
  have hnum : (X : ℝ) / D ^ 4 ≤ (X : ℝ) / (16 * D ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [reserve hd (by decide : (2 : ℕ) < 4), sq_nonneg D])
  rw [show (X : ℝ) / (8 * D ^ 2) = 2 * ((X : ℝ) / (16 * D ^ 2)) by ring] at hlarge
  linarith only [hsmall, hnum, hlarge]

end OGPWindow.High

end

/- Anchor -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

def cut (β : ℕ → ℂ) (i b : ℕ) : ℂ := if b < i + 1 then β b else 0

theorem cut_one {β : ℕ → ℂ} (h : ∀ b, ‖β b‖ ≤ 1) (i b : ℕ) : ‖cut β i b‖ ≤ 1 := by
  by_cases hb : b < i + 1
  · simpa [cut, hb] using h b
  · simp [cut, hb]

variable {N : ℕ} [NeZero N]

def sampled (s : ℕ) (g : ZMod N → ℂ) (n : ℕ) : ℂ := dual s g (n : ZMod N)

theorem inner_cut {M i : ℕ} (hi : i < M) (s p : ℕ) (g : ZMod N → ℂ) (β : ℕ → ℂ) :
    ‖innerBi M s p g (cut β i)‖ =
      ‖partialSum (fun b => β b * sampled s g (p * b)) (i + 1)‖ / M := by
  rw [innerBi, expect_eq_sum_div_card, card_range, norm_div, Complex.norm_natCast]
  congr 2
  simp only [cut, ite_mul, zero_mul, ← sum_filter, partialSum, sampled, Nat.cast_mul]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext b
  simp only [mem_filter, mem_range]
  omega

theorem single_row {M Z p : ℕ} (h : 2 * Z / p < M)
    (s : ℕ) {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) :
    (‖rowSum Z β (sampled s g) p‖ / (M : ℝ)) ^ 2 ≤
      8 * 𝔼 i ∈ range M, ‖innerBi M s p g (cut β i)‖ := by
  let v := fun b => β b * sampled s g (p * b)
  have hv : ∀ b, ‖v b‖ ≤ 1 := fun _ => bound_mul (hb _) (dual_one hg _ _)
  have hw := variable_ends hv (Nat.div_le_div_right (by omega : Z ≤ 2 * Z)) h
  have he : (𝔼 i ∈ range M, ‖innerBi M s p g (cut β i)‖) =
      (∑ i ∈ range M, ‖partialSum v (i + 1)‖) / (M : ℝ) ^ 2 := by
    rw [expect_eq_sum_div_card, card_range, sq, ← div_div]
    apply congrArg (· / (M : ℝ))
    rw [sum_div]
    exact sum_congr rfl (fun i hi => inner_cut (mem_range.mp hi) _ _ _ _)
  rw [he, div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hw (by positivity)

theorem rows_norm {D X : ℝ} (hd : 128 ≤ D) (hx : 0 < X)
    {A M : ℕ} (hA : 0 < A) (hM : 0 < M) (hm : (A : ℝ) * M ≤ 2 * X)
    (v : ℕ → ℝ) (hs : X / D ^ 32 ≤ ∑ p ∈ (range (2 * A)).filter (mark A), v p) :
    1 / D ^ 34 ≤ meanA A (fun p => v p / (M : ℝ)) := by
  have h0 : 0 < D := by linarith
  rw [meanA, expect_eq_sum_div_card, card_range, ← sum_filter, ← sum_div, Nat.cast_mul,
    Nat.cast_ofNat]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hs (by positivity)) (by positivity))
  have ht : 4 ≤ D ^ 2 := by nlinarith
  field_simp
  linarith [mul_le_mul_of_nonneg_left ht hx.le]

theorem choose_end {D : ℝ} (hd : 128 ≤ D) {A M Z : ℕ} (hM : 0 < M)
    (hL : ∀ p, mark A p → 2 * Z / p < M) (s : ℕ)
    {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1)
    (hs : 1 / D ^ 34 ≤ meanA A (fun p => ‖rowSum Z β (sampled s g) p‖ / M)) :
    ∃ γ : ℕ → ℂ, (∀ b, ‖γ b‖ ≤ 1) ∧ 1 / D ^ 70 ≤ bi A M s (fun _ => g) γ := by
  have h0 : 0 < D := by linarith
  have he : (1 / D ^ 34) ^ 2 ≤ 8 * 𝔼 i ∈ range M, bi A M s (fun _ => g) (cut β i) := by
    refine (pow_le_pow_left₀ (by positivity) hs 2).trans ((meanA_sq _ _).trans ?_)
    have heq := meanA_comm A (range M) (fun p i => ‖innerBi M s p g (cut β i)‖)
    unfold bi
    rw [← heq, ← meanA_mul]
    exact meanA_mono (fun p hp => single_row (hL p hp) s hg hb)
  have hv : 8 * (1 / D ^ 70) ≤ (1 / D ^ 34) ^ 2 := by
    field_simp
    nlinarith
  obtain ⟨i, _, hi⟩ := exists_le_of_le_expect (nonempty_range_iff.mpr hM.ne')
    (le_of_mul_le_mul_left (hv.trans he) (by norm_num : (0 : ℝ) < 8))
  exact ⟨cut β i, cut_one hb i, hi⟩

theorem rectangle {A X : ℕ} (ha : 0 < A) (hX : A ≤ X) :
    X ≤ A * (X / A + 1) ∧ A * (X / A + 1) ≤ 2 * X := by
  have he := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (X / A))
  rw [mul_comm A, add_mul, one_mul]
  rw [Nat.succ_mul] at he
  have := Nat.div_mul_le_self X A
  exact ⟨he.le, by omega⟩

theorem anchored {D : ℝ} {X : ℕ} (hd : 128 ≤ D) (hX : 1 ≤ X) (hl : D ^ 50 ≤ Real.log X)
    (he : D ^ 14 ≤ Real.exp D) (hmass : 12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2)
    (s : ℕ) {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {f : ℕ → ℂ} (hf : B f) (hf' : ∀ n, ‖f n‖ ≤ 1)
    (hc : (X : ℝ) / D ≤ ‖∑ n ∈ Ioc 0 X, f n * sampled s g n‖) :
    ∃ (A M : ℕ) (γ : ℕ → ℂ), 0 < M ∧ X ≤ A * M ∧ Real.exp D < 2 * (A : ℝ) ∧
      (A : ℝ) ≤ Real.exp (D ^ 24) ∧ (∀ b, ‖γ b‖ ≤ 1) ∧
      1 / D ^ 70 ≤ bi A M s (fun _ => g) γ := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hF : ∀ n, ‖sampled s g n‖ ≤ 1 := fun _ => dual_one hg _ _
  obtain ⟨Z, hz, hzX, ht⟩ := find_interval (fun n _ => bound_mul (hf' n) (hF n)) hd hl hc
  have hs := rows_large hzX hz hd hl he hmass hf hF ht
  obtain ⟨A, ha, hlow, hup, hv⟩ := block_choice hd hx _ (fun _ => norm_nonneg _) hs
  have hax : A ≤ X := by
    have hsmall := pow_le_pow_right₀ (by linarith : 1 ≤ D) (by decide : (24 : ℕ) ≤ 50)
    exact_mod_cast hup.trans ((Real.le_log_iff_exp_le hx).mp (hsmall.trans hl))
  let M := X / A + 1
  have hm : 0 < M := Nat.succ_pos _
  have hr := rectangle ha hax
  have hL : ∀ p, mark A p → 2 * Z / p < M := by
    intro p hp
    exact Nat.lt_succ_of_le ((Nat.div_le_div_right hzX).trans (Nat.div_le_div_left hp.2.1 ha))
  have hv' := rows_norm hd hx ha hm (by exact_mod_cast hr.2) _ hv
  obtain ⟨γ, hγ, hh⟩ := choose_end hd hm hL s hg (rweight_one hf' _) hv'
  exact ⟨A, M, γ, hm, hr.1, hlow, hup, hγ, hh⟩

end OGPWindow.High

end

/- Major -/
noncomputable section
namespace OGPWindow.Arc
open Finset
open scoped Classical

theorem phase_int (a : ℤ) : addPhase (a:ℝ) = 1 := by
  unfold addPhase
  have h := Complex.exp_int_mul_two_pi_mul_I a
  rw [← h]
  congr 1
  push_cast
  ring

theorem phase_diff (x y : ℝ) : ‖addPhase (x+y) - addPhase x‖ ≤ 16 * |y| := by
  rw [phase_add, ← mul_sub_one, norm_mul, phase_norm, one_mul]
  let z : ℂ := ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ ≤ 8 * |y| := by
    unfold z
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  rcases le_or_gt ‖z‖ 1 with hl | hl
  · apply (Complex.norm_exp_sub_one_le hl).trans
    linarith
  · apply (norm_sub_le _ _).trans
    rw [phase_norm,norm_one]
    linarith

theorem rat_phase (a : ℤ) {q : ℕ} (hq : 0 < q) (u i : ℕ) :
    addPhase ((a:ℝ)/q * ((u+i*q : ℕ):ℝ)) = addPhase ((a:ℝ)/q * u) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h : (a:ℝ)/q * ((u+i*q:ℕ):ℝ) = a/q * u + ((a*i:ℤ):ℝ) := by
    push_cast
    field_simp
  rw [h,phase_add,phase_int,mul_one]

theorem fiber_sum (f : ℕ → ℂ) (a : ℤ) {q N j : ℕ}
    (hq : 0 < q) (hj : j < q) (hN : j < N) :
    let k := (N-1-j)/q + 1
    (∑ n ∈ (range N).filter (fun n => Nat.mod n q = j),
      f (n+1) * addPhase ((a:ℝ)/q * ((n+1:ℕ):ℝ))) =
      (∑ i ∈ range k, f (j+1+i*q)) * addPhase ((a:ℝ)/q * ((j+1:ℕ):ℝ)) := by
  intro k
  rw [sum_mul]
  symm
  refine sum_nbij' (fun i => j+i*q) (fun n => n/q) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hle : i ≤ (N-1-j)/q := Nat.le_of_lt_succ (mem_range.mp hi)
    have hh := (Nat.le_div_iff_mul_le hq).mp hle
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    exact (Nat.add_mul_mod_self_right j i q).trans (Nat.mod_eq_of_lt hj)
  · intro n hn
    obtain ⟨hn,hj'⟩ := mem_filter.mp hn
    have := mem_range.mp hn
    have hdiv := Nat.div_add_mod n q
    change n % q = j at hj'
    rw [hj', mul_comm] at hdiv
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq).mpr (by omega)))
  · intro i _
    rw [mul_comm i q, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hj, zero_add]
  · intro n hn
    obtain ⟨_,hm⟩ := mem_filter.mp hn
    rw [← hm,mul_comm (n/q)]
    exact Nat.mod_add_div n q
  · intro i _
    rw [show j+i*q+1 = j+1+i*q by omega,rat_phase a hq]

theorem rational_bound {X : ℕ} {Y : ℝ} {f : ℕ → ℂ} (hY : 0 < Y)
    (hsmall : ¬ LargeAP X f Y) (a : ℤ) {q : ℕ} (hq : 1 ≤ q) {N : ℕ} (hN : N ≤ X) :
    ‖∑ n ∈ range N, f (n+1) * addPhase ((a:ℝ)/q * ((n+1:ℕ):ℝ))‖ ≤ q * ((X:ℝ)/Y) := by
  have hmap : ∀ i ∈ range N, Nat.mod i q ∈ range q :=
    fun i _ => mem_range.mpr (Nat.mod_lt i hq)
  rw [← sum_fiberwise_of_maps_to hmap]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range q, (X:ℝ)/Y := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      by_cases hjN : j < N
      · rw [fiber_sum f a hq hj' hjN, norm_mul, phase_norm, mul_one]
        apply le_of_not_gt
        intro hbig
        apply hsmall
        refine ⟨j+1,q,(N-1-j)/q+1, Nat.succ_pos _,hq,Nat.succ_pos _,?_,hbig.le⟩
        rw [Nat.add_sub_cancel, mul_comm _ q]
        have hv := Nat.mul_div_le (N-1-j) q
        omega
      · have he : (range N).filter (fun i => Nat.mod i q = j) = ∅ := by
          refine eq_empty_of_forall_notMem fun i hi => ?_
          obtain ⟨hi,he⟩ := mem_filter.mp hi
          have hh := mem_range.mp hi
          have hl : Nat.mod i q < N := (Nat.mod_le i q).trans_lt hh
          rw [he] at hl
          exact hjN hl
        rw [he,sum_empty,norm_zero]
        positivity
    _ = _ := by simp

theorem major_bound {X : ℕ} {Y : ℝ} {f : ℕ → ℂ} (hY : 0 < Y)
    (hsmall : ¬ LargeAP X f Y) (a : ℤ) {q : ℕ} (hq : 1 ≤ q) (α : ℝ) :
    ‖linearSum X f α‖ ≤ (1 + X * (16 * |α - (a:ℝ)/q|)) * (q * ((X:ℝ)/Y)) := by
  let β := α - (a:ℝ)/q
  let A := fun j : ℕ => addPhase (β * (j+1:ℕ))
  let g := fun j : ℕ => f (j+1) * addPhase ((a:ℝ)/q * ((j+1:ℕ):ℝ))
  have hsum : linearSum X f α = ∑ j ∈ range X, A j * g j := by
    unfold linearSum
    rw [reindex]
    refine sum_congr rfl fun j _ => ?_
    have he : α * ((j+1:ℕ):ℝ) = β * ((j+1:ℕ):ℝ) + (a:ℝ)/q * ((j+1:ℕ):ℝ) := by
      unfold β
      ring
    unfold A g
    rw [he,phase_add]
    ring
  rw [hsum]
  refine block_abel_bound A g X (by norm_num) (by positivity) (by positivity)
    (phase_norm _).le ?_ (fun _ hn => rational_bound hY hsmall a hq hn)
  intro i _
  unfold A
  rw [Nat.cast_succ (i+1), mul_add, mul_one]
  exact phase_diff _ β

theorem major_at_scale {X : ℕ} {f : ℕ → ℂ} {α R : ℝ} (hx : 16 ≤ X) (hr : 10000 ≤ R)
    (hlarge : 17 * X / R < ‖linearSum X f α‖) {q : ℕ} (hq : 1 ≤ q) (hqR : (q:ℝ) ≤ R^5)
    (a : ℤ) (hb : |α - (a:ℝ)/q| ≤ R^5 / ((X:ℝ)/R)) :
    LargeAP X f (R^12) := by
  have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hR0 : 0 < R := by linarith
  have hr1 : 1 ≤ R^6 := one_le_pow₀ (by linarith)
  by_contra hs
  have hh : 1 + X * (16 * |α - (a:ℝ)/q|) ≤ 17 * R^6 := by
    have he := mul_le_mul_of_nonneg_left hb hX0.le
    have heq : (X:ℝ) * (R^5 / ((X:ℝ)/R)) = R^6 := by field_simp
    rw [heq] at he
    linarith
  apply hlarge.not_ge
  apply (major_bound (by positivity) hs a hq α).trans
  calc
    _ ≤ 17 * R^6 * (R^5 * ((X:ℝ)/R^12)) := by
      exact mul_le_mul hh (mul_le_mul_of_nonneg_right hqR (by positivity)) (by positivity) (by positivity)
    _ = _ := by field_simp

end OGPWindow.Arc

end

/- Dirichlet -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

open OGPWindow.Arc

theorem phase_conj (t : ℝ) : addPhase (-t) = star (addPhase t) := by
  simp only [addPhase,Complex.star_def,← Complex.exp_conj,Complex.ofReal_neg,
    mul_neg,neg_mul,map_mul,Complex.conj_ofReal,Complex.conj_I]

theorem phase_nat_pow (t : ℝ) (b : ℕ) : addPhase (t*b) = (addPhase t)^b := by
  induction b with
  | zero => simp [addPhase]
  | succ b ih => rw [Nat.cast_succ,mul_add,mul_one,phase_add,ih,pow_succ]

theorem round_phase (t : ℝ) :
    4*|t - round t| ≤ ‖addPhase t - 1‖ := by
  let u := t - round t
  have hx : addPhase t = addPhase u := by
    have he : t = u + round t := (sub_add_cancel t _).symm
    exact (congrArg addPhase he).trans (by rw [phase_add,phase_int,mul_one])
  have hur : |u| ≤ 1/2 := abs_sub_round t
  have hp := Real.pi_pos
  have hπ : |Real.pi * u| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left hur hp.le]
  have hs := Real.mul_abs_le_abs_sin hπ
  rw [abs_mul,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hs
  rw [hx,addPhase,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    show 2 * Real.pi * u / 2 = Real.pi*u by ring]
  change 4*|u| ≤ _
  linarith

theorem geom_near {B : ℕ} {D t : ℝ} (hb : 0 < B) (hd : 0 < D)
    (h : 1/D ≤ ‖𝔼 b ∈ range B, addPhase (t*b)‖) :
    near t (D/B) := by
  have hB : 0 < (B:ℝ) := by exact_mod_cast hb
  let S := ∑ b ∈ range B, (addPhase t)^b
  have hu : ‖S‖ * ‖addPhase t - 1‖ ≤ 2 := by
    rw [← norm_mul]
    unfold S
    rw [geom_sum_mul]
    simpa [norm_pow,phase_norm,one_add_one_eq_two] using norm_sub_le ((addPhase t)^B) (1:ℂ)
  simp only [phase_nat_pow,expect_eq_sum_div_card,card_range,norm_div,Complex.norm_natCast] at h
  have hh : (B:ℝ)/D ≤ ‖S‖ := by
    rw [le_div_iff₀ hB] at h
    simpa only [S,one_div,mul_comm (D⁻¹),← div_eq_mul_inv] using h
  have hhi : (B:ℝ)/D * (4*|t-round t|) ≤ 2 :=
    (mul_le_mul hh (round_phase t) (by positivity) (norm_nonneg S)).trans hu
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hhi
  exact ⟨round t,by rw [le_div_iff₀ hB]; linarith⟩

theorem near_multiple {t e : ℝ} (h : near t e) (n : ℕ) :
    ‖addPhase (t*n)-1‖ ≤ 16 * e * n := by
  obtain ⟨p,hp⟩ := h
  have hh := phase_diff ((p*n:ℤ):ℝ) ((t-(p:ℝ))*n)
  rw [phase_int,Int.cast_mul,Int.cast_natCast,
    show (p:ℝ)*n + (t-p)*n = t*n by ring,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hh
  refine hh.trans ?_
  rw [← mul_assoc]
  gcongr

variable {N : ℕ} [NeZero N]

theorem character_rep (k : ZMod N) (n : ℕ) :
    character k n = addPhase (fraction k * n) := by
  have h : k*n = (((k.val:ℤ) * n:ℤ) : ZMod N) := by
    simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [character,h,ZMod.stdAddChar_coe,addPhase,fraction]
  congr 1
  push_cast
  ring

theorem dilate_rep (k : ZMod N) (a b : ℕ) :
    character ((a:ZMod N)*k) b = addPhase (a * fraction k * b) := by
  have h := character_rep k (a*b)
  rw [Nat.cast_mul,Nat.cast_mul] at h
  rw [show (a:ℝ) * fraction k * b = fraction k * (a*b) by ring,← h]
  unfold character
  ring_nf

end OGPWindow.High

end

/- Coincide -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

open OGPWindow.Arc

variable {N : ℕ} [NeZero N]

theorem common_test {A B : ℕ} {D : ℝ} {V : ℕ → ZMod N → ℂ}
    (hA : 0 < A) (hV : ∀ a x, ‖V a x‖ ≤ 1) (hD : 0 < D)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) (h : 1/D ≤ bi A B 2 V β) :
    ∃ (k : ℕ → ZMod N) (ψ : ℝ),
      (1/D)^2 ≤ meanA A (fun a => ‖coeff (V a) (k a)‖ *
        ‖𝔼 b ∈ range B, addPhase ((a*fraction (k a)-ψ)*b)‖) := by
  choose k hk using fun a => bi_coeff B a (hV a) β
  let c := fun a => if mark A a then coeff (V a) (k a) else 0
  let F := fun a => c a * spec B β ((a:ZMod N)*k a)
  let S := range (2*A)
  obtain ⟨u,hu,he⟩ := abs_mean S F
  have h₀ : 1/D ≤ 𝔼 a ∈ S, ‖F a‖ := by
    refine h.trans (expect_le_expect ?_)
    intro a _
    by_cases hm : mark A a
    · simpa only [F,c,ite_eq_left hm,norm_mul] using hk a
    · simp [F,c,hm]
  let v := fun a => u a * c a
  have hv (a : ℕ) : ‖v a‖ ≤ 1 := by
    refine bound_mul (hu _) ?_
    unfold c
    split
    · exact coeff_bound (hV _) _
    · simp
  let w := fun a b : ℕ => v a * addPhase (a*fraction (k a)*b)
  have h₁ : 1/D ≤ ‖𝔼 a ∈ S, 𝔼 b ∈ range B, β b * w a b‖ := by
    refine h₀.trans (le_of_eq (he.trans ?_))
    congr 1
    refine expect_congr rfl (fun a _ => ?_)
    unfold F spec
    rw [mul_expect,mul_expect]
    exact expect_congr rfl (fun b _ => by rw [dilate_rep]; unfold w v; ring)
  have hp := (pow_le_pow_left₀ (by positivity : 0 ≤ 1/D) h₁ 2).trans
    (av_pair (range B) S β w (fun _ _ => hb _))
  rw [expect_comm] at hp
  obtain ⟨a₀,_,hz⟩ := exists_le_of_le_expect (nonempty_range_iff.mpr (by omega : 2*A ≠ 0)) hp
  let ψ := (a₀:ℝ)*fraction (k a₀)
  refine ⟨k,ψ,hz.trans (expect_le_expect ?_)⟩
  intro a _
  have hw (b : ℕ) : w a b * star (w a₀ b) =
      v a * star (v a₀) * addPhase ((a*fraction (k a)-ψ)*b) := by
    unfold w ψ
    rw [sub_mul,sub_eq_add_neg,phase_add,phase_conj,star_mul]
    ring
  simp_rw [hw]
  rw [← mul_expect,norm_mul,norm_mul,norm_star]
  by_cases hm : mark A a
  · rw [ite_eq_left hm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_of_le_one_right (norm_nonneg _) (hv a₀)).trans ?_
    unfold v c
    rw [ite_eq_left hm,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu a)
  · simp [hm,v,c]

theorem select_test {A B : ℕ} {D : ℝ} {V : ℕ → ZMod N → ℂ}
    (hA : 0 < A) (hB : 0 < B) (hV : ∀ a x, ‖V a x‖ ≤ 1) (hD : 0 < D)
    {β : ℕ → ℂ} (hb : ∀ b, ‖β b‖ ≤ 1) (h : 1/D ≤ bi A B 2 V β) :
    ∃ (k : ℕ → ZMod N) (ψ : ℝ) (P : ℕ → Prop) (j : ℕ → ℤ),
      (∀ a, P a → mark A a) ∧
      (∀ a, P a → 1/(4*D^2) ≤ ‖coeff (V a) (k a)‖) ∧
      (∀ a, P a → |fraction (k a) - ((j a:ℝ)/a + ψ*recip a)| ≤ 4*D^2/(A*B:ℝ)) ∧
      1/(4*D^2) ≤ size A (fun a x => V a x * wave P k a x) := by
  obtain ⟨k,ψ,h₀⟩ := common_test hA hV hD hb h
  let R := 4*D^2
  let c := fun a => ‖coeff (V a) (k a)‖
  let g := fun a : ℕ => ‖𝔼 b ∈ range B, addPhase ((a*fraction (k a)-ψ)*b)‖
  let P := fun a => mark A a ∧ 1/R ≤ c a ∧ 1/R ≤ g a
  have hp : 0 < R := by unfold R; positivity
  have h₁ (a) (ha : P a) : near (a*fraction (k a)-ψ) (R/B) :=
    geom_near hB hp ha.2.2
  choose! j hj using h₁
  refine ⟨k,ψ,P,j,(fun _ ha => ha.1),(fun _ ha => ha.2.1),?_,?_⟩
  · intro a ha
    have ha₀ : (0:ℝ) < a := by exact_mod_cast ha.1.1.pos
    have h₂ : 0 < (A:ℝ) := by exact_mod_cast hA
    have h₃ : (A:ℝ) ≤ a := by exact_mod_cast ha.1.2.1
    have eq : fraction (k a) - ((j a:ℝ)/a + ψ*recip a) =
        ((a:ℝ)*fraction (k a) - ψ - j a) / a := by unfold recip; field_simp; ring
    rw [eq,abs_div,abs_of_pos ha₀]
    refine (div_le_div_of_nonneg_right (hj a ha) ha₀.le).trans ?_
    rw [div_div,mul_comm (B:ℝ) (a:ℝ)]
    exact div_le_div_of_nonneg_left hp.le (by positivity) (by gcongr)
  · let W := fun a x => V a x * wave P k a x
    have hpiece (a) : (if mark A a then c a * g a else 0) ≤ ‖𝔼 x, W a x‖ + 1/R := by
      have hg : g a ≤ 1 := av_one (fun _ _ => (phase_norm _).le)
      have hc : c a ≤ 1 := coeff_bound (hV a) _
      have hp₁ : 0 ≤ 1/R := by positivity
      by_cases hm : mark A a
      · rw [ite_eq_left hm]
        by_cases hP : P a
        · have hv : ‖𝔼 x, W a x‖ = c a := by simp only [W,wave,ite_eq_left hP,c,coeff]
          rw [hv]
          exact le_trans (mul_le_of_le_one_right (norm_nonneg _) hg) (le_add_of_nonneg_right hp₁)
        have hcg : c a * g a ≤ 1/R := by
          by_cases hca : 1/R ≤ c a
          · have hga : g a < 1/R := lt_of_not_ge (fun hh => hP ⟨hm,hca,hh⟩)
            exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hga.le
          · exact (mul_le_of_le_one_right (norm_nonneg _) hg).trans (le_of_not_ge hca)
        exact hcg.trans (le_add_of_nonneg_left (norm_nonneg _))
      · rw [ite_eq_right hm]
        positivity
    have he : (1/D)^2 ≤ size A W + 1/R := by
      refine h₀.trans ((expect_le_expect (s:=range (2*A)) (fun i _ => hpiece i)).trans ?_)
      rw [expect_add_distrib,expect_const (nonempty_range_iff.mpr (by omega : 2*A ≠ 0))]
      exact le_rfl
    have hid : (1/D)^2 = 4*(1/R) := by unfold R; field_simp
    change 1/R ≤ size A W
    linarith [show 0 ≤ 1/R by positivity]

end OGPWindow.High

end

/- Energy -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def smooth (H q : ℕ) (g : ZMod N → ℂ) (x : ZMod N) :=
  𝔼 t ∈ range H, g (x + q*t)

def energy (H q : ℕ) (g : ZMod N → ℂ) : ℝ :=
  𝔼 x, ‖smooth H q g x‖^2

def profile (A s H q : ℕ) (V : ℕ → ZMod N → ℂ) :=
  𝔼 h : Fin s → ZMod N, meanA A (fun a => energy H q (fun x => full s (V a) x h))

theorem energy_nonneg (H q : ℕ) (g : ZMod N → ℂ) : 0 ≤ energy H q g :=
  expect_nonneg (fun _ _ => sq_nonneg _)

theorem energy_one (H q : ℕ) {g : ZMod N → ℂ} (h : ∀ x, ‖g x‖ ≤ 1) :
    energy H q g ≤ 1 := by
  apply expect_le univ_nonempty
  intro x _
  have hm : ‖smooth H q g x‖ ≤ 1 := av_one fun _ _ => h _
  simpa using pow_le_pow_left₀ (norm_nonneg _) hm 2

theorem energy_zero (A H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    profile A 0 H q V = meanA A (fun a => energy H q (V a)) := by
  simp only [profile,full,Fintype.expect_const]

theorem energy_shift (H : ℕ) {f w : ZMod N → ℂ} (hw : ∀ x, ‖w x‖ ≤ 1) :
    ‖𝔼 x, f x * shortAv H w x‖^2 ≤ energy H 1 f := by
  refine (smooth_corr hw).trans (le_of_eq ?_)
  unfold energy
  refine Fintype.expect_equiv (Equiv.addRight (-(H:ZMod N)+1)) _ _ ?_
  intro x
  simp only [smooth,shortAv,Nat.cast_one,one_mul,Equiv.coe_addRight,sub_eq_add_neg,add_assoc]

theorem coeff_shift (g : ZMod N → ℂ) (k t : ZMod N) :
    coeff (fun x => g (x+t)) k = coeff g k * star (character k t) := by
  rw [coeff,coeff,expect_mul]
  refine Fintype.expect_equiv (Equiv.addRight t) _ _ (fun x => ?_)
  rw [Equiv.coe_addRight,character_add,mul_assoc,mul_assoc,← square,character_norm]
  simp

theorem coeff_smooth (H q : ℕ) (g : ZMod N → ℂ) (k : ZMod N) :
    coeff (smooth H q g) k =
      coeff g k * star (𝔼 t ∈ range H, OGPWindow.Arc.addPhase (q*fraction k*t)) := by
  rw [coeff,star_av,mul_expect]
  simp only [smooth,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl (fun t _ => ?_)
  have h := coeff_shift g k ((q:ZMod N)*t)
  have he : character k ((q:ZMod N)*t) = character ((q:ZMod N)*k) t := by
    unfold character
    ring_nf
  rw [he,dilate_rep] at h
  exact h

theorem energy_atom {e : ℝ} {q H : ℕ} (hh : 0 < H) (he : 0 ≤ e)
    (hs : 32*e*H ≤ 1) {g : ZMod N → ℂ} {k : ZMod N} (hn : near (q*fraction k) e) :
    (‖coeff g k‖/2)^2 ≤ energy H q g := by
  let P := fun t : ℕ => OGPWindow.Arc.addPhase (q*fraction k*t)
  have h₀ : ‖(𝔼 t ∈ range H, P t) - 1‖ ≤ 1/2 := by
    conv_lhs => rhs; rw [← expect_const (nonempty_range_iff.mpr hh.ne') (1:ℂ)]
    rw [← expect_sub_distrib]
    refine av_le (nonempty_range_iff.mpr hh.ne') ?_
    intro t ht
    refine (near_multiple hn t).trans ?_
    have h' : (t:ℝ) ≤ H := by exact_mod_cast (mem_range.mp ht).le
    linarith [mul_le_mul_of_nonneg_left h' he]
  have h₁ : 1/2 ≤ ‖𝔼 t ∈ range H, P t‖ := by
    have := norm_le_norm_add_norm_sub (𝔼 t ∈ range H, P t) (1:ℂ)
    rw [norm_one] at this
    linarith
  have h₂ : ‖coeff g k‖/2 ≤ ‖coeff (smooth H q g) k‖ := by
    rw [coeff_smooth,norm_mul,norm_star]
    convert mul_le_mul_of_nonneg_left h₁ (norm_nonneg (coeff g k)) using 1
    ring
  refine (pow_le_pow_left₀ (by positivity) h₂ 2).trans ?_
  have h₃ := cs univ (fun x => smooth H q g x * character k x)
  simpa only [coeff,energy,norm_mul,character_norm,mul_one] using h₃

end OGPWindow.High

end

/- Profile -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def jump (N q i j : ℕ) : ZMod N := (q:ZMod N) * (j-i : ZMod N)

omit [NeZero N] in
theorem jump_inj {q H : ℕ} (hq : 0 < q) (hN : q*H ≤ N) (i : ℕ) :
    Set.InjOn (jump N q i) (range H) := by
  intro a ha b hb he
  have h₁ := (Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hq).trans_le hN
  have h₂ := (Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hq).trans_le hN
  unfold jump at he
  rw [mul_sub,mul_sub,sub_left_inj,← Nat.cast_mul,← Nat.cast_mul] at he
  have h₃ := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at h₃
  exact Nat.eq_of_mul_eq_mul_left hq h₃

theorem jump_extend {q H : ℕ} (hq : 0 < q) (hN : q*H ≤ N) (i : ℕ)
    (f : ZMod N → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (𝔼 j ∈ range H, f (jump N q i j)) ≤ ((N:ℝ)/H) * 𝔼 y, f y := by
  have h : ∑ j ∈ range H, f (jump N q i j) ≤ ∑ y, f y := by
    rw [← sum_image (jump_inj hq hN i)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hf x)
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_range,card_univ,ZMod.card]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  rw [div_mul_div_comm,mul_comm (N:ℝ) _,mul_div_mul_right _ _ hn.ne']

omit [NeZero N] in
theorem delta_comm (g : ZMod N → ℂ) (a b : ZMod N) :
    delta a (delta b g) = delta b (delta a g) := by
  funext x
  simp only [delta,star_mul',star_star]
  rw [add_right_comm x a b]
  ring

theorem expand_energy (H q : ℕ) (f : ZMod N → ℂ) :
    (energy H q f:ℂ) =
      𝔼 i ∈ range H, 𝔼 j ∈ range H, 𝔼 x, delta (jump N q i j) f x := by
  rw [energy,Complex.ofReal_expect]
  simp_rw [smooth,expand_sq]
  rw [expect_comm]
  refine expect_congr rfl (fun i _ => ?_)
  rw [expect_comm]
  refine expect_congr rfl (fun j _ => ?_)
  refine Fintype.expect_equiv (Equiv.addRight ((q:ZMod N)*i)) _ _ ?_
  intro x
  rw [Equiv.coe_addRight,delta,jump,mul_sub,show x+q*i+(q*j-q*i) = x+q*j by abel]

theorem expansion (s H q : ℕ) (f : ZMod N → ℂ) :
    ((𝔼 h : Fin s → ZMod N, energy H q (fun x => full s f x h) : ℝ) : ℂ) =
      𝔼 i ∈ range H, 𝔼 j ∈ range H, cube s (delta (jump N q i j) f) := by
  rw [Complex.ofReal_expect]
  simp_rw [expand_energy]
  rw [expect_comm]
  refine expect_congr rfl (fun _ _ => ?_)
  rw [expect_comm]
  refine expect_congr rfl (fun j _ => ?_)
  rw [expect_comm]
  simp only [cube,full_delta,delta]

theorem profile_top {s q H : ℕ} (hs : 1 ≤ s) (hh : 0 < H) (hq : 0 < q)
    (hN : q*H ≤ N) (A : ℕ) (f : ZMod N → ℂ) :
    profile A s H q (fun _ => f) ≤ ((N:ℝ)/H)*‖cube (s+1) f‖ := by
  have hle : profile A s H q (fun _ => f) ≤
      𝔼 h : Fin s → ZMod N, energy H q (fun x => full s f x h) :=
    expect_le_expect fun _ _ => meanA_le (energy_nonneg _ _ _) (fun _ _ => le_rfl)
  refine hle.trans ?_
  have hh₀ : 0 ≤ 𝔼 h : Fin s → ZMod N, energy H q (fun x => full s f x h) :=
    expect_nonneg fun _ _ => energy_nonneg _ _ _
  rw [← Complex.norm_of_nonneg hh₀,expansion,cube_norm_delta hs]
  refine (tri _ _).trans (expect_le (nonempty_range_iff.mpr hh.ne') (fun i _ => ?_))
  exact (tri _ _).trans (jump_extend hq hN i (fun y => ‖cube s (delta y f)‖)
    (fun y => norm_nonneg _))

def row (B a : ℕ) (g : ZMod N → ℂ) (x : ZMod N) :=
  𝔼 r ∈ range (2*B), star (g (x + a • stepB N B r))

omit [NeZero N] in
theorem row_bound (B a : ℕ) {g : ZMod N → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (x : ZMod N) :
    ‖row B a g x‖ ≤ 1 := av_one fun _ _ => by rw [norm_star]; exact hg _

omit [NeZero N] in
theorem row_mild {B : ℕ} (hB : 0 < B) (a : ℕ) {g : ZMod N → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) : mild a (1/(B:ℝ)) (row B a g) := by
  intro x
  let F := fun r => star (g (x+a • stepB N B r))
  have hF (r : ℕ) : star (g (x+a + a • stepB N B r)) = F (r+1) := by
    unfold F stepB
    rw [Nat.cast_succ,nsmul_eq_mul,nsmul_eq_mul]
    congr 2
    ring
  simp_rw [row,hF]
  have ht : ∑ r ∈ range (2*B), F (r+1) - ∑ r ∈ range (2*B), F r = F (2*B) - F 0 := by
    have h₁ := sum_range_succ F (2*B)
    have h₂ := sum_range_succ' F (2*B)
    linear_combination (norm := abel) h₁ - h₂
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← sub_div,ht,norm_div,Complex.norm_natCast,
    card_range,Nat.cast_mul,Nat.cast_ofNat]
  have hf (t) : ‖F t‖ ≤ 1 := by unfold F; rw [norm_star]; exact hg _
  refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hf _) (hf _)))
    (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

theorem energy_expand_avg (B H q a : ℕ) (g : ZMod N → ℂ) :
    (𝔼 r ∈ range (2*B), energy H q (delta (a • stepB N B r) g)) ≤
    𝔼 i ∈ range H, 𝔼 j ∈ range H,
      ‖𝔼 x, delta (jump N q i j) g x * row B a (delta (jump N q i j) g) x‖ := by
  have hp : 0 ≤ 𝔼 r ∈ range (2*B), energy H q (delta (a • stepB N B r) g) :=
    expect_nonneg fun _ _ => energy_nonneg _ _ _
  rw [← Complex.norm_of_nonneg hp,Complex.ofReal_expect]
  simp_rw [expand_energy]
  rw [expect_comm]
  refine (tri _ _).trans (expect_le_expect fun i _ => ?_)
  rw [expect_comm]
  refine (tri _ _).trans (expect_le_expect fun j _ => le_of_eq ?_)
  rw [expect_comm]
  simp_rw [delta_comm g (jump N q i j)]
  simp only [delta,row,mul_expect]

def rowSize (A B : ℕ) (V : ℕ → ZMod N → ℂ) :=
  meanA A (fun a => ‖𝔼 x, V a x * row B a (V a) x‖)

theorem rowSize_bound {A B H l : ℕ} {V : ℕ → ZMod N → ℂ} {D : ℝ}
    (hV : Lines (ZMod N) l V) (hB : 0 < B) (hh : 0 < H)
    (hd : 16 ≤ D) (hA : D^(4^l) ≤ A)
    (hc : crtLoss l A H (1/(B:ℝ)) < 1 / D^(4^l)) :
    (rowSize A B V)^2 ≤ 8/D^2 + 2 * meanA A (fun a => energy H 1 (V a)) := by
  let w := fun a : ℕ => if mark A a then row B a (V a) else fun _ => (0:ℂ)
  have hD : 0 < D := by linarith
  have hs : boxSupport A w := by
    constructor
    · intro a x
      unfold w
      split
      · exact row_bound _ _ (hV.bound a) _
      · simp
    · intro a ha x
      have hn : ¬mark A a := fun h => by have := h.2; omega
      simp [w,hn]
  have hm (a : ℕ) : mild a (1/(B:ℝ)) (w a) := by
    unfold w
    split
    · exact row_mild hB a (hV.bound a)
    · intro x; simp
  have hp (a : ℕ) (hn : ¬a.Prime) (x : ZMod N) : w a x = 0 := by simp [w,mark,hn]
  have hu := split_high hV (by positivity) hh hs hm hp hd hA hc
  let T := meanA A fun a => ‖𝔼 x, V a x * shortAv H (w a) x‖
  have ht : T^2 ≤ meanA A (fun a => energy H 1 (V a)) :=
    (meanA_sq _ _).trans (meanA_mono fun a _ => energy_shift H (hs.1 a))
  let P := fun a => ‖𝔼 x, V a x * highPart H (w a) x‖
  have hhigh : meanA A P ≤ 1/D := by
    refine le_trans ?_ hu.le
    unfold meanA size
    refine expect_le_expect (fun i _ => ?_)
    split
    · exact le_rfl
    · exact norm_nonneg _
  have hsum : rowSize A B V ≤ 2 * meanA A P + T := by
    unfold rowSize T
    rw [← meanA_mul,← meanA_add]
    refine meanA_mono (fun a ha => ?_)
    have he (x : ZMod N) : V a x * row B a (V a) x =
        2 * (V a x * highPart H (w a) x) + V a x * shortAv H (w a) x := by
      have hw : w a = row B a (V a) := ite_eq_left ha
      rw [← hw,highPart]
      ring
    simp_rw [he]
    rw [expect_add_distrib,← mul_expect]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have hl : 0 ≤ rowSize A B V := meanA_nonneg (fun _ => norm_nonneg _)
  have hi : rowSize A B V ≤ 2/D + T := by
    rw [show (2:ℝ)/D = 2*(1/D) by ring]
    linarith
  apply (pow_le_pow_left₀ hl hi 2).trans
  rw [show (8:ℝ)/D^2 = 2*(2/D)^2 by ring]
  nlinarith [sq_nonneg (2/D-T)]

end OGPWindow.High

end

/- Pass -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def advanced (V : ℕ → ZMod N → ℂ) (B r : ℕ) :=
  fun a => delta (a • stepB N B r) (V a)

def insert (V : ℕ → ZMod N → ℂ) {m : ℕ} (y : Fin m → ZMod N) (z : ZMod N) :=
  fun a => delta z (fun x => full m (V a) x y)

theorem profile_nonneg (A m H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    0 ≤ profile A m H q V :=
  expect_nonneg (fun _ _ => meanA_nonneg (fun _ => energy_nonneg _ _ _))

theorem profile_le_one (A m H q : ℕ) {V : ℕ → ZMod N → ℂ} (hv : ∀ a x, ‖V a x‖ ≤ 1) :
    profile A m H q V ≤ 1 :=
  expect_le univ_nonempty fun _ _ => meanA_le zero_le_one fun a _ =>
    energy_one _ _ (fun _ => full_one (hv a) _ _ _)

theorem profile_succ (A m H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    profile A (m+1) H q V =
      𝔼 y : Fin m → ZMod N, 𝔼 z, meanA A (fun a => energy H q (insert V y z a)) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => ZMod N)
  let F := fun h : Fin (m+1) → ZMod N =>
    meanA A (fun a => energy H q (fun x => full (m+1) (V a) x h))
  have he : profile A (m+1) H q V = 𝔼 p, F (e p) :=
    (Fintype.expect_equiv e _ F (fun _ => rfl)).symm
  rw [he,← univ_product_univ,expect_product,expect_comm]
  simp only [F,e,Fin.consEquiv_apply,full,Fin.tail_cons,Fin.cons_zero,insert]
  rfl

theorem averaged_rows (A B m H q : ℕ) (V : ℕ → ZMod N → ℂ) :
    (𝔼 r ∈ range (2*B), profile A m H q (advanced V B r)) ≤
    𝔼 y : Fin m → ZMod N, 𝔼 i ∈ range H, 𝔼 j ∈ range H,
      rowSize A B (insert V y (jump N q i j)) := by
  unfold profile
  rw [expect_comm]
  refine expect_le_expect (fun y _ => ?_)
  rw [← meanA_comm]
  unfold rowSize
  simp_rw [← meanA_comm]
  refine meanA_mono (fun a _ => ?_)
  have hv (r : ℕ) : (fun x => full m (advanced V B r a) x y) =
      delta (a • stepB N B r) (fun x => full m (V a) x y) := by
    funext x
    exact full_delta m _ _ _ _
  simp_rw [hv]
  exact energy_expand_avg B H q a _

theorem averaged_square {A B m H q : ℕ} (V : ℕ → ZMod N → ℂ) :
    (𝔼 r ∈ range (2*B), profile A m H q (advanced V B r))^2 ≤
    𝔼 y : Fin m → ZMod N, 𝔼 i ∈ range H, 𝔼 j ∈ range H,
      (rowSize A B (insert V y (jump N q i j)))^2 := by
  have h0 : 0 ≤ 𝔼 r ∈ range (2*B), profile A m H q (advanced V B r) :=
    expect_nonneg (fun _ _ => profile_nonneg ..)
  apply (pow_le_pow_left₀ h0 (averaged_rows _ _ _ _ _ V) 2).trans
  refine (sq_av _ _).trans (expect_le_expect fun y _ => ?_)
  refine (sq_av _ _).trans (expect_le_expect fun i _ => ?_)
  exact sq_av _ _

theorem profile_step {A B m l H q H' : ℕ} {V : ℕ → ZMod N → ℂ} {D : ℝ}
    (hV : Lines (ZMod N) l V) (hB : 0 < B) (hh : 0 < H) (hq : 0 < q) (hN : q*H ≤ N)
    (hh' : 0 < H') (hd : 16 ≤ D) (hA : D^(4^(2*(2^m*l))) ≤ A)
    (hc : crtLoss (2*(2^m*l)) A H' (1/(B:ℝ)) < 1 / D^(4^(2*(2^m*l)))) :
    (𝔼 r ∈ range (2*B), profile A m H q (advanced V B r))^2 ≤
      8/D^2 + 2 * (((N:ℝ)/H) * profile A (m+1) H' 1 V) := by
  let F := fun (y : Fin m → ZMod N) z => meanA A (fun a => energy H' 1 (insert V y z a))
  have hF (y : Fin m → ZMod N) (z : ZMod N) : 0 ≤ F y z :=
    meanA_nonneg (fun _ => energy_nonneg _ _ _)
  have he : profile A (m+1) H' 1 V = 𝔼 y, 𝔼 z, F y z := profile_succ ..
  refine (averaged_square V).trans ?_
  rw [he,mul_expect,mul_expect]
  rw [← expect_const (univ_nonempty (α:=Fin m → ZMod N)) (8/D^2),← expect_add_distrib]
  refine expect_le_expect (fun y _ => expect_le (nonempty_range_iff.mpr hh.ne') ?_)
  intro i _
  calc
    _ ≤ 𝔼 j ∈ range H, (8/D^2 + 2 * F y (jump N q i j)) := by
      refine expect_le_expect (fun j _ => ?_)
      exact rowSize_bound ((hV.derive m y).delta _) hB hh' hd hA hc
    _ ≤ _ := by
      rw [expect_add_distrib,expect_const (nonempty_range_iff.mpr hh.ne'),← mul_expect]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (jump_extend hq hN i (F y) (hF y))
        (by norm_num))

end OGPWindow.High

end

/- Seed -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

def Law (m l : ℕ) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧
    ∀ {D : ℝ} {A B N : ℕ} [NeZero N], 16 ≤ D → 0 < B → (N:ℝ) ≤ 16*(A*B:ℝ) →
      D^K ≤ A → (A:ℝ)^K ≤ N →
      ∃ H : ℕ, 0 < H ∧ (N:ℝ) ≤ D^K * H ∧
        ∀ (V : ℕ → ZMod N → ℂ) (β : ℕ → ℂ), Lines (ZMod N) l V →
          (∀ b, ‖β b‖ ≤ 1) → 1/D ≤ bi A B (m+2) V β →
          ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ (q:ℝ) ≤ D^K ∧
            1/D^K ≤ profile A m H q V

theorem density_energy {A N H q : ℕ} [NeZero N] {V : ℕ → ZMod N → ℂ}
    {P : ℕ → Prop} {k : ℕ → ZMod N} {T U R e : ℝ}
    (hp : many A U P) (ha : ∀ a, P a → mark A a)
    (hk : ∀ a, P a → 1/T ≤ ‖coeff (V a) (k a)‖)
    (hn : ∀ a, P a → near (q*fraction (k a)) e)
    (ht : 0 < T) (hu : 0 < U) (hT : T ≤ R) (hU : U ≤ R) (hr : 16 ≤ R)
    (hh : 0 < H) (he : 0 ≤ e) (hs : 32*e*H ≤ 1) :
    1/R^4 ≤ profile A 0 H q V := by
  have hR : 0 < R := by linarith
  have h₁ : 1/R^4 ≤ (1/T/2)^2 * (1/U) := by
    have ht₁ := one_div_le_one_div_of_le ht hT
    have hu₁ := one_div_le_one_div_of_le hu hU
    refine le_trans (b:=(1/R/2)^2 * (1/R)) ?_ (by gcongr)
    field_simp
    linarith
  rw [energy_zero]
  refine h₁.trans ((mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans ?_)
  rw [mul_expect]
  refine expect_le_expect ?_
  intro a _
  by_cases h : P a
  · rw [ite_eq_left h,ite_eq_left (ha a h),mul_one]
    refine le_trans ?_ (energy_atom (g:=V a) hh he hs (hn a h))
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hk _ h) (by norm_num)) _
  · rw [ite_eq_right h,mul_zero]
    split
    · exact energy_nonneg ..
    · exact le_rfl

theorem law_zero (l : ℕ) : Law 0 l := by
  let K := (l+1)*3*4^l*rankCost l*9 + (2*(2*(2^l)+4)*6+5)
  have hK : 1 ≤ K := by unfold K; omega
  refine ⟨K,hK,?_⟩
  intro D A B N _ hd hb hab ha hN
  let F := D^(l+1)
  let T := 4*F^2
  let U := T^(4^l)
  let R := U^rankCost l
  have hp : 1 ≤ D := by linarith
  have hD : 0 < D := by linarith
  have hF : D ≤ F := le_self_pow₀ hp (by positivity)
  have hf : 16 ≤ F := hd.trans hF
  have hf₀ : 0 < F := by linarith
  have ht : F ≤ T := by unfold T; nlinarith
  have ht' : 16 ≤ T := hf.trans ht
  have hu : T ≤ U := le_self_pow₀ (by linarith) (by positivity)
  have hUR : U ≤ R := (rank_facts (l:=l) (ht'.trans hu)).2.2.2
  have hTR := hu.trans hUR
  have hr := ht'.trans hTR
  have hR : 0 < R := by linarith
  have hR₉ : R^9 ≤ D^K := by
    have h₁ : T ≤ F^3 := by
      unfold T
      linarith [mul_le_mul_of_nonneg_right hf (sq_nonneg F)]
    calc
      _ ≤ ((F^3)^(4^l))^(rankCost l*9) := by
        unfold R U
        rw [pow_mul]
        gcongr
      _ = D^((l+1)*3*4^l*rankCost l*9) := by
        unfold F
        simp only [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hp (Nat.le_add_right ..)
  have hR₈ := (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 8 ≤ 9)).trans hR₉
  have hR₁ := (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num : (8:ℕ) ≠ 0)).trans hR₈
  have hra := hR₁.trans ha
  have ha₁ : (16:ℝ) ≤ A := hr.trans hra
  have ha₀ : 0 < A := by exact_mod_cast (show (0:ℝ) < A by linarith)
  have han : (A:ℝ) ≤ N :=
    (le_self_pow₀ (by linarith) (by omega : K ≠ 0)).trans hN
  obtain ⟨H,hh,hh₁,hh₂⟩ := choose_length (by linarith : 2 ≤ R) ((hR₈.trans ha).trans han)
  refine ⟨H,hh,hh₂.trans (mul_le_mul_of_nonneg_right hR₉ (by positivity)),?_⟩
  intro V β hv hβ h
  have hf' := (one_div_le_one_div_of_le hD hF).trans h
  obtain ⟨k,ψ,P,j,hmark,hbig,hnear,hcorr⟩ := select_test ha₀ hb hv.bound hf₀ hβ hf'
  have hm : (2:ℝ)^l ≤ T := by
    apply le_trans _ ht
    unfold F
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ D) _).trans
      (pow_le_pow_right₀ hp (Nat.le_succ _))
  have hl : (l:ℝ) ≤ T := (show (l:ℝ) ≤ 2^l by exact_mod_cast (Nat.lt_two_pow_self (n:=l)).le).trans hm
  have he : 0 ≤ T/(A*B:ℝ) := by positivity
  have he' := small_enough (l:=l) ha₁ hb hab hN (Nat.le_add_left ..) (hTR.trans hra)
  obtain ⟨q,hq,hqr,hgood⟩ := squeeze_character k j hv hmark ht' hl hm hra he he' hnear hcorr
  have hqH : q*H ≤ N := by
    have hq₈ : (q:ℝ) ≤ R^8 :=
      hqr.trans (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num))
    exact_mod_cast (mul_le_mul_of_nonneg_right hq₈ (Nat.cast_nonneg (α:=ℝ) H)).trans hh₁
  refine ⟨q,hq,hqH,hqr.trans hR₁,?_⟩
  have hs := atom_length ha₀ hb hab hr hTR hh₁
  have h₄ := (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by decide : 4 ≤ 9)).trans hR₉
  refine (one_div_le_one_div_of_le (by positivity) h₄).trans ?_
  exact density_energy (k:=k) hgood (fun a hg => hmark a hg.1) (fun a hg => hbig a hg.1)
    (fun _ hg => hg.2) (by positivity) (by positivity) hTR hUR hr hh (by positivity) hs

end OGPWindow.High

end

/- Raise -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem pick_q {D R : ℝ} {B H N : ℕ} (hD : 16 ≤ D) (hr : D^3 ≤ R) (hb : 0 < B)
    (F : ℕ → ℕ → ℝ) (hF : ∀ r q, 0 ≤ F r q)
    (Z : ℕ → ℝ) (hz : ∀ r, Z r ≤ 1) (h : (1/D)^2 ≤ 2 * 𝔼 r ∈ range (2*B), Z r)
    (hgood : ∀ r, 1/D^3 ≤ Z r →
      ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ (q:ℝ) ≤ R ∧ 1/R ≤ F r q) :
    ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧
      1/R^3 ≤ 𝔼 r ∈ range (2*B), F r q := by
  have hd : 0 < D := by linarith
  have hp : 0 < R := lt_of_lt_of_le (by positivity) hr
  let I := range (2*B)
  let S := (Icc 1 ⌊R⌋₊).filter (fun q => q*H ≤ N)
  have hcard : (S.card : ℝ) ≤ R := by
    apply le_trans _ (Nat.floor_le hp.le)
    exact_mod_cast (show S.card ≤ ⌊R⌋₊ by
      unfold S
      apply le_trans (card_filter_le _ _)
      rw [Nat.card_Icc]
      omega)
  have he (r : ℕ) : Z r ≤ 1/D^3 + R * ∑ q ∈ S, F r q := by
    by_cases h₀ : 1/D^3 ≤ Z r
    · obtain ⟨q,hq,hqN,hqR,hqF⟩ := hgood r h₀
      have hqs : q ∈ S := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hqR⟩,hqN⟩
      have hf := hqF.trans (single_le_sum (f:=F r) (fun q _ => hF _ q) hqs)
      rw [div_le_iff₀ hp,mul_comm] at hf
      exact (hz r).trans (hf.trans (le_add_of_nonneg_left (by positivity)))
    · exact (le_of_not_ge h₀).trans (le_add_of_nonneg_right
        (mul_nonneg hp.le (sum_nonneg fun q _ => hF _ q)))
  by_contra! hn
  have hsum : (𝔼 r ∈ I, ∑ q ∈ S, F r q) ≤ R * (1/R^3) := by
    have hq (q : ℕ) (hq : q ∈ S) : (𝔼 r ∈ I, F r q) ≤ 1/R^3 :=
      (hn q (mem_Icc.mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2).le
    have hs := sum_le_sum hq
    simp only [expect_eq_sum_div_card,← sum_div,sum_const,nsmul_eq_mul] at hs
    rw [expect_eq_sum_div_card,sum_comm]
    rw [mul_div_assoc] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 1/R^3))
  have hh : (𝔼 r ∈ I, Z r) ≤ 1/D^3 + 1/R := by
    apply le_trans (expect_le_expect (s:=I) (fun r _ => he r))
    rw [expect_add_distrib,expect_const (nonempty_range_iff.mpr (by omega : 2*B ≠ 0)),
      ← mul_expect]
    apply add_le_add le_rfl
    exact (mul_le_mul_of_nonneg_left hsum hp.le).trans (le_of_eq (by field_simp))
  have hx := one_div_le_one_div_of_le (by positivity) hr
  have hl : (1/D)^2 ≤ 4/D^3 := by
    have hu : (1/D)^2 ≤ 2*(1/D^3 + 1/R) :=
      h.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
    rw [show (4:ℝ)/D^3 = 4*(1/D^3) by ring]
    linarith
  field_simp at hl
  linarith

theorem profile_gain {R X P Z : ℝ} (hr : 16 ≤ R) (hp : 0 ≤ P)
    (hZ : 1/R^3 ≤ Z) (hX : X ≤ R)
    (h : Z^2 ≤ 8/(R^4)^2 + 2 * (X * P)) : 1/R^8 ≤ P := by
  have hR : 0 < R := by linarith
  have ht := (pow_le_pow_left₀ (by positivity) hZ 2).trans h
  by_contra! hn
  have h₁ := (mul_le_mul_of_nonneg_right hX hp).trans
    (mul_le_mul_of_nonneg_left hn.le hR.le)
  have h₂ : (1/R^3)^2 ≤ 8/(R^4)^2 + 2*(R * (1/R^8)) := by linarith
  field_simp at h₂
  nlinarith

theorem bi_one {A B s N : ℕ} [NeZero N] {V : ℕ → ZMod N → ℂ} {β : ℕ → ℂ}
    (hv : ∀ a x, ‖V a x‖ ≤ 1) (hb : ∀ b, ‖β b‖ ≤ 1) : bi A B s V β ≤ 1 := by
  exact meanA_le zero_le_one (fun a _ =>
    av_one fun b _ => bound_mul (hb b) (dual_one (hv a) _ _))

theorem lift_profile {A B m l N H : ℕ} [NeZero N] {D R : ℝ}
    (hD : 16 ≤ D) (hr : D^3 ≤ R) (hb : 0 < B)
    (ih : ∀ (V : ℕ → ZMod N → ℂ) (β : ℕ → ℂ), Lines (ZMod N) (2*l) V →
      (∀ b, ‖β b‖ ≤ 1) → 1/D^3 ≤ bi A B (m+2) V β →
      ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ (q:ℝ) ≤ R ∧ 1/R ≤ profile A m H q V)
    {V : ℕ → ZMod N → ℂ} {β : ℕ → ℂ} (hv : Lines (ZMod N) l V) (hβ : ∀ b, ‖β b‖ ≤ 1)
    (h : 1/D ≤ bi A B (m+1+2) V β) :
    ∃ q : ℕ, 0 < q ∧ q*H ≤ N ∧ 1/R^3 ≤
      𝔼 r ∈ range (2*B), profile A m H q (advanced V B r) := by
  have hpos : 0 < D := by linarith
  let Y := fun r => advanced V B r
  let Z := fun r => bi A B (m+2) (Y r) (nextB B β r)
  have hline (r) : Lines (ZMod N) (2*l) (Y r) := hv.dilated (stepB N B r)
  have hstep : (1/D)^2 ≤ 2 * 𝔼 r ∈ range (2*B), Z r :=
    (pow_le_pow_left₀ (by positivity) h 2).trans (bi_step A B (m+2) hv.bound β)
  exact pick_q hD hr hb (fun r q => profile A m H q (Y r))
    (fun _ _ => profile_nonneg ..) Z
    (fun r => bi_one (hline r).bound (nextB_one hβ B r))
    hstep (fun r => ih _ _ (hline r) (nextB_one hβ B r))

theorem law_succ {m l : ℕ} (hi : Law m (2*l)) : Law (m+1) l := by
  obtain ⟨k,hk,ih⟩ := hi
  let L := 2*(2^m*l)
  let J := 3*k*4*4^L*5 + 2*(2^L) + 8 + 3*k*8
  have hk' : 1 ≤ J := by unfold J; omega
  refine ⟨J,hk',?_⟩
  intro D A B N _ hd hb hab ha hN
  let R := (D^3)^k
  let E := (R^4)^(4^L)
  have hp : 1 ≤ D := by linarith
  have hD : 16 ≤ D^3 := hd.trans (le_self_pow₀ hp (by norm_num))
  have h₁ : D^3 ≤ R := le_self_pow₀ (by linarith) (by omega)
  have hr := hD.trans h₁
  have hr' : 16 ≤ R^4 := hr.trans (le_self_pow₀ (by linarith) (by norm_num))
  have he := hr'.trans (le_self_pow₀ (by linarith : 1 ≤ R^4) (by positivity : 4^L ≠ (0:ℕ)))
  have he₅ : E^5 ≤ D^J := by
    rw [show E^5 = D^(3*k*4*4^L*5) by unfold E R; simp only [pow_mul]]
    exact pow_le_pow_right₀ hp (by unfold J; omega)
  have hr₈ : R^8 ≤ D^J := by
    rw [show R^8 = D^(3*k*8) by unfold R; simp only [pow_mul]]
    exact pow_le_pow_right₀ hp (by unfold J; omega)
  have hE : E ≤ D^J := (le_self_pow₀ (by linarith : 1 ≤ E) (by norm_num)).trans he₅
  have hR : R ≤ D^J := (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num)).trans hr₈
  have hea := hE.trans ha
  have ha₁ : (16:ℝ) ≤ A := he.trans hea
  have ha' : (A:ℝ) ≤ N := (le_self_pow₀ (by linarith) (by omega : J ≠ 0)).trans hN
  have hk₁ : (A:ℝ)^k ≤ N :=
    (pow_le_pow_right₀ (by linarith) (by unfold J; omega : k ≤ J)).trans hN
  obtain ⟨H,hH,hHR,hh⟩ := ih hD hb hab (hR.trans ha) hk₁
  have he₄ : E^4 ≤ D^J := (pow_le_pow_right₀ (by linarith : 1 ≤ E) (by decide : 4 ≤ 5)).trans he₅
  obtain ⟨H',hH',h₄,h₅⟩ := choose_length (by linarith : 2 ≤ E) ((he₄.trans ha).trans ha')
  refine ⟨H',hH',h₅.trans (mul_le_mul_of_nonneg_right he₅ (by positivity)),?_⟩
  intro V β hv hβ h
  obtain ⟨q,hq,hqN,hprof⟩ := lift_profile hd h₁ hb hh hv hβ h
  have hL : (2:ℝ)^L ≤ E := by
    have hsmall : L ≤ 4^L := (Nat.lt_two_pow_self (n:=L)).le.trans
      (Nat.pow_le_pow_left (by norm_num) _)
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ R^4) L).trans
      (pow_le_pow_right₀ (by linarith) hsmall)
  have hc := crt_enough hea he hL hb hab hN (by unfold J; omega) h₄
  have ht := profile_step hv hb hH hq hqN hH' hr' hea hc
  have hX : (N:ℝ)/H ≤ R := (div_le_iff₀ (by positivity)).mpr hHR
  have hH'N : H' ≤ N := by
    have hle : (1:ℝ) ≤ E^4 := one_le_pow₀ (by linarith)
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) H') hle).trans h₄
  refine ⟨1,by norm_num,by simpa,by simp; exact one_le_pow₀ hp,?_⟩
  have hr₀ : 0 < R := by linarith
  exact (one_div_le_one_div_of_le (by positivity) hr₈).trans
    (profile_gain hr (profile_nonneg ..) hprof hX ht)

theorem all_laws (m l : ℕ) : Law m l := by
  induction m generalizing l with
  | zero => exact law_zero l
  | succ m ih => exact law_succ (ih (2*l))

theorem bilinear_lower (s : ℕ) (hs : 2 ≤ s) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {D : ℝ} {A B N : ℕ} [NeZero N],
      16 ≤ D → 0 < B → (N:ℝ) ≤ 16*(A*B:ℝ) →
      D^K ≤ A → (A:ℝ)^K ≤ N → ∀ (g : ZMod N → ℂ) (β : ℕ → ℂ),
      (∀ x, ‖g x‖ ≤ 1) → (∀ b, ‖β b‖ ≤ 1) →
      1/D ≤ bi A B (s+1) (fun _ => g) β →
      1/D^(2*K) ≤ ‖cube s g‖ := by
  obtain ⟨m,rfl⟩ : ∃ m, s = m+1 := ⟨s-1,by omega⟩
  obtain ⟨K,hK,h⟩ := all_laws m 1
  refine ⟨K,hK,?_⟩
  intro D A B N _ hd hb hab ha hn g β hg hβ hbi
  have hp : 0 < D := by linarith
  obtain ⟨H,hH,hH₁,hw⟩ := h hd hb hab ha hn
  obtain ⟨q,hq,hqN,_,hc⟩ := hw _ β (Lines.constant hg) hβ hbi
  have h₁ := hc.trans (profile_top (by omega : 1 ≤ m) hH hq hqN A g)
  have hh : (N:ℝ)/H ≤ D^K := (div_le_iff₀ (by positivity)).mpr hH₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  rw [two_mul,pow_add,← div_div,div_le_iff₀ (by positivity),mul_comm _ (D^K)]
  exact h₂

end OGPWindow.High

end

/- Threshold -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem threshold {K : ℕ} (hk : 1 ≤ K) :
    ∃ d : ℝ, 128 ≤ d ∧ ∀ D : ℝ, d ≤ D → (K : ℝ) ≤ D ∧
      (12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2) ∧
      D ^ 14 ≤ Real.exp D ∧ 2 * (D ^ 70) ^ K ≤ Real.exp D := by
  obtain ⟨d, hd, hm⟩ := mass_estimate
  obtain ⟨d', ht⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop (70 * K)).eventually_ge_atTop 2)
  refine ⟨max d (max d' K), hd.trans (le_max_left _ _), ?_⟩
  intro D hD
  obtain ⟨hd1, hd2⟩ := max_le_iff.mp hD
  obtain ⟨he, hk'⟩ := max_le_iff.mp hd2
  have h1 : 1 ≤ D := by linarith
  have h := (le_div_iff₀ (by positivity : 0 < D ^ (70 * K))).mp (ht D he)
  refine ⟨hk', hm D hd1, ?_, ?_⟩
  · have hh := pow_le_pow_right₀ h1 (by omega : 14 ≤ 70 * K)
    linarith [show 0 ≤ D ^ (70 * K) by positivity]
  · rw [← pow_mul]
    exact h

theorem shape {K A M X : ℕ} {D : ℝ} (hd : 128 ≤ D)
    (hX : 1 ≤ X) (hl : D ^ 50 ≤ Real.log X)
    (hk : (K : ℝ) ≤ D) (he : 2 * (D ^ 70) ^ K ≤ Real.exp D)
    (hm : X ≤ A * M) (ha : Real.exp D < 2 * (A : ℝ)) (hu : (A : ℝ) ≤ Real.exp (D ^ 24)) :
    ((5 * X : ℕ) : ℝ) ≤ 16 * ((A : ℝ) * M) ∧ (D ^ 70) ^ K ≤ A ∧
      (A : ℝ) ^ K ≤ ((5 * X : ℕ) : ℝ) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : 1 ≤ D := by linarith
  refine ⟨?_, by linarith, ?_⟩
  · exact_mod_cast (by omega : 5 * X ≤ 16 * (A * M))
  calc
    _ ≤ Real.exp (D ^ 24) ^ K := pow_le_pow_left₀ (by positivity) hu _
    _ = Real.exp ((K : ℝ) * D ^ 24) := (Real.exp_nat_mul _ _).symm
    _ ≤ (X : ℝ) := by
      rw [← Real.le_log_iff_exp_le hx]
      refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ D ^ 24)).trans ?_
      rw [← pow_succ']
      exact (pow_le_pow_right₀ h1 (by decide : (24 + 1 : ℕ) ≤ 50)).trans hl
    _ ≤ _ := by exact_mod_cast (by omega : X ≤ 5 * X)

end OGPWindow.High

end

/- Descent -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

/- Each step replaces the lower bound by a fixed power. -/
theorem drop_degree (s : ℕ) (hs : 2 ≤ s) :
    ∃ (d : ℝ) (L : ℕ), 128 ≤ d ∧ ∀ {X : ℕ} [NeZero (5 * X)] {f : ℕ → ℂ} {D : ℝ},
      1 ≤ X → B f → d ≤ D → D ^ 50 ≤ Real.log X →
      1 / D ≤ ‖cube (s + 1) (zeroMod (R := 5 * X) X f)‖ →
      1 / D ^ L ≤ U s X f := by
  obtain ⟨K, hk, hK⟩ := bilinear_lower s hs
  obtain ⟨d, hd, ht⟩ := threshold hk
  refine ⟨d, 70 * (2 * K), hd, ?_⟩
  intro X _ f D hx hf hD hl hc
  have hd' := hd.trans hD
  have hp : 0 < D := by linarith
  have hR : 4 * X < 5 * X := by omega
  let g := zeroMod (R := 5 * X) X f
  have hg : ∀ x, ‖g x‖ ≤ 1 := zeroMod_bound hf
  have hext : B (extZero f) := ⟨fun n _ => hf.ext_bound n, fun a b _ _ => hf.ext_mul a b⟩
  obtain ⟨hkD, hm, he14, he⟩ := ht D hD
  have hv := cube_sum (by omega : X < 5 * X) hp hc
  obtain ⟨A, M, γ, hM, hAM, ha, hu, hγ, hbi⟩ :=
    anchored hd' hx hl he14 hm (s + 1) hg hext hf.ext_bound hv
  obtain ⟨hn, hr, hl'⟩ := shape hd' hx hl hkD he hAM ha hu
  have h70 : 16 ≤ D ^ 70 := by
    have h1 : 1 ≤ D := by linarith
    exact (by linarith : 16 ≤ D).trans (le_self_pow₀ h1 (by decide : (70 : ℕ) ≠ 0))
  have hlow := hK h70 hM hn hr hl' g γ hg hγ hbi
  rw [pow_mul]
  exact hlow.trans (cube_small hs hx hR hf)

theorem eta_step (s : ℕ) (hs : 2 ≤ s) :
    ∃ (d : ℝ) (L : ℕ), 128 ≤ d ∧ ∀ {X : ℕ} {f : ℕ → ℂ} {η : ℝ},
      1 ≤ X → B f → 0 < η → η ≤ U (s + 1) X f →
      let D := d / η ^ (2 ^ (s + 1) : ℕ)
      128 ≤ D ∧ (Real.log X ≤ D ^ 50 ∨ 1 / D ^ L ≤ U s X f) := by
  obtain ⟨d, L, hd, h⟩ := drop_degree s hs
  let a : ℝ := (5 * (((s + 1 : ℕ) : ℝ) + 1)) ^ (s + 1 + 1)
  refine ⟨max d a, L, hd.trans (le_max_left _ _), ?_⟩
  intro X f η hx hf hp hh D
  have : NeZero (5 * X) := ⟨by omega⟩
  have hη := hh.trans (U_le_one hx hf)
  have hD : d ≤ D := by
    apply (le_div_iff₀ (by positivity : 0 < η ^ (2 ^ (s + 1) : ℕ))).mpr
    exact (mul_le_of_le_one_right (by linarith : 0 ≤ d)
      (pow_le_one₀ hp.le hη)).trans (le_max_left _ _)
  refine ⟨hd.trans hD, ?_⟩
  rcases le_total (Real.log X) (D ^ 50) with hL | hL
  · exact Or.inl hL
  · exact Or.inr (h hx hf hD hL (cube_large (by omega) hx hp hh (le_max_right d a)))

end OGPWindow.High

end

/- OrderTwo -/
noncomputable section
namespace OGPWindow
open Finset
open scoped Classical

theorem linear_inverse {X : ℕ} {f : ℕ → ℂ} (hx : 16 ≤ X) (hf : B f) {η : ℝ}
    (hη : 0 < η) (h1 : η ≤ 1) (α : ℝ) (hlarge : η^2 * X / 16 ≤ ‖Arc.linearSum X f α‖) :
    Real.log (Real.log X) ≤ 100000000 * height η ∨
      LargeAP X f (Real.exp (100000000 * height η)) := by
  let Z := 1000000 / η^2
  let R := Z^2
  have hx' : (16:ℝ) ≤ X := by exact_mod_cast hx
  have hx0 : (0:ℝ) < X := by linarith
  have hz0 : 0 < Z := by unfold Z; positivity
  have hz : 1000000 ≤ Z := by
    unfold Z
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hη.le h1 2]
  have hr : 10000 ≤ R := by unfold R; nlinarith
  have hr0 : 0 < R := by linarith
  have he : η^2 * Z = 1000000 := by unfold Z; field_simp
  have hzlog : Real.log Z ≤ 1000000 - 2 * Real.log η := by
    unfold Z
    rw [Real.log_div (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000)]
  have hrlog : Real.log R ≤ 2000000 - 4 * Real.log η := by
    unfold R
    rw [Real.log_pow]
    norm_num
    linarith
  have heta := Real.log_nonpos hη.le h1
  rcases le_or_gt (Real.log X) (2 * R) with hl | hl
  · left
    have h := Real.log_le_log (by linarith [log_one hx'] : 0 < Real.log X) hl
    rw [Real.log_mul (by norm_num) hr0.ne'] at h
    unfold height
    linarith [Real.log_two_lt_d9]
  have hlog : Real.log R ≤ 2 * Z := by
    unfold R
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hz0]
  have hid : η^2 * R = 1000000 * Z := by
    calc
      _ = η^2 * Z * Z := by unfold R; ring
      _ = _ := by rw [he]
  have hsave : 10000 * X * (Real.log R / R) < η^2 * X / 16 := by
    rw [← mul_div_assoc,div_lt_div_iff₀ hr0 (by norm_num)]
    have h : 10000 * Real.log R * 16 < η^2 * R := by linarith
    linarith only [mul_lt_mul_of_pos_right h hx0]
  have hbig : 17 * X / R < ‖Arc.linearSum X f α‖ := by
    apply lt_of_lt_of_le _ hlarge
    rw [div_lt_div_iff₀ hr0 (by norm_num)]
    have h : 17 * 16 < η^2 * R := by linarith
    linarith only [mul_lt_mul_of_pos_right h hx0]
  have hmajor : ∃ q : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ R^5 ∧ ∃ a : ℤ,
      |α - (a:ℝ)/q| ≤ R^5 / ((X:ℝ)/R) := by
    by_contra hn
    push Not at hn
    exact hsave.not_ge (hlarge.trans (Arc.phase_minor X f hf α R hr hx hl.le hn))
  obtain ⟨q,hq,hqR,a,ha⟩ := hmajor
  right
  refine (Arc.major_at_scale hx hr hbig hq hqR a ha).mono (by positivity) ?_
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  unfold height
  norm_num
  linarith

theorem detect_two : Detection 2 1 := by
  refine ⟨100000000, by norm_num, ?_⟩
  intro X f hx hf _ η hp hη
  have hx1 : 1 ≤ X := by omega
  have : NeZero (5*X) := ⟨by omega⟩
  obtain ⟨α,ha⟩ := fourier_extract hx1 hf hp hη (transfer le_rfl hx1 (by omega) f)
  rw [Real.rpow_one]
  exact linear_inverse hx hf hp (hη.trans (U_le_one hx1 hf)) α ha

end OGPWindow

end

/- Detect -/
noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem log_budget {d η : ℝ} (hd : 128 ≤ d) (hp : 0 < η) (hu : η ≤ 1) (n : ℕ) :
    Real.log (d / η ^ n) ≤ (Real.log d + (n : ℝ)) * height η := by
  have hd' : 1 ≤ d := by linarith
  have hh := mul_le_mul_of_nonneg_left (height_one hp hu) (Real.log_nonneg hd')
  rw [Real.log_div (by linarith) (by positivity), Real.log_pow]
  unfold height at *
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem height_budget {D H c : ℝ} (hp : 0 < D) (hH : 1 ≤ H) (hc : Real.log D ≤ c * H)
    (L : ℕ) : height (1 / D ^ L) ≤ (1 + (L : ℝ) * c) * H := by
  rw [height, Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) L)]

theorem detect_next (s : ℕ) (hs : 2 ≤ s) (h : Detection s 1) : Detection (s + 1) 1 := by
  obtain ⟨d, L, hd, hstep⟩ := eta_step s hs
  obtain ⟨K, hk, hdet⟩ := h
  let n := (2 ^ (s + 1) : ℕ)
  let c := Real.log d + (n : ℝ)
  have hc : 0 ≤ c := add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  let T := max (50 * c) (K * (1 + (L : ℝ) * c))
  have hT : 0 < T := lt_of_lt_of_le (by positivity : 0 < K * (1 + (L : ℝ) * c))
    (le_max_right _ _)
  refine ⟨T, hT, ?_⟩
  intro X f hx hf hf1 η hp hu
  rw [Real.rpow_one]
  have hx' : 1 ≤ X := by omega
  have hxR : (16 : ℝ) ≤ X := by exact_mod_cast hx
  have hη := hu.trans (U_le_one hx' hf)
  have hh := height_one hp hη
  have hh0 : 0 ≤ height η := by linarith
  let D := d / η ^ n
  have hlog : Real.log D ≤ c * height η := log_budget hd hp hη n
  obtain ⟨hD, hor⟩ := hstep hx' hf hp hu
  change 128 ≤ D at hD
  have hD' : 0 < D := by linarith
  rcases hor with hsmall | hlarge
  · left
    have hll := Real.log_le_log (by linarith [log_one hxR] : 0 < Real.log X)
      (show Real.log X ≤ D ^ 50 from hsmall)
    rw [Real.log_pow] at hll
    push_cast at hll
    have ht : 50 * c ≤ T := le_max_left _ _
    linarith only [hll, hlog, mul_le_mul_of_nonneg_right ht hh0]
  have hxη := height_budget hD' hh hlog L
  have ht : K * (1 + (L : ℝ) * c) ≤ T := le_max_right _ _
  have hK : K * height (1 / D ^ L) ≤ T * height η := by
    linarith only [mul_le_mul_of_nonneg_left hxη hk.le, mul_le_mul_of_nonneg_right ht hh0]
  have prev := hdet X f hx hf hf1 (1 / D ^ L) (by positivity) hlarge
  rw [Real.rpow_one] at prev
  exact prev.imp (fun h' => h'.trans hK) (fun h' => h'.mono (Real.exp_pos _) (Real.exp_le_exp.mpr hK))

theorem detect (s : ℕ) (hs : 2 ≤ s) : Detection s 1 := by
  induction s, hs using Nat.le_induction with
  | base => exact detect_two
  | succ s hs ih => exact detect_next s hs ih

end OGPWindow.High

end
