import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

-- Complex conjugation in the geometric sum follows the Goldbach Proofs contributors, Apache-2.0,
-- MauduitRivat2010SumOfDigitsPrimesGelfond/FourierDigits.lean, star_eAdd.

open Finset

theorem urCauchy (I J : Finset ℕ) (F : ℕ → ℕ → ℂ) (u v : ℕ → ℂ)
    (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1) :
    ‖∑ a ∈ I, ∑ b ∈ J, u a * v b * F a b‖ ^ 2 ≤
      (J.card : ℝ) * ∑ a ∈ I, ∑ c ∈ I, ‖∑ b ∈ J, F a b * star (F c b)‖ := by
  let W (b : ℕ) := ∑ a ∈ I, u a * F a b
  have ht : ‖∑ a ∈ I, ∑ b ∈ J, u a * v b * F a b‖ ≤ ∑ b ∈ J, ‖W b‖ := by
    rw [sum_comm]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun b _ => ?_
    have h : (∑ a ∈ I, u a * v b * F a b) = v b * W b := by
      simp only [W, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      ring
    rw [h, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hv b)
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  apply (sq_sum_le_card_mul_sum_sq (s := J) (f := fun b => ‖W b‖)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hEq : ((∑ b ∈ J, ‖W b‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ I, ∑ c ∈ I, (u a * star (u c)) * ∑ b ∈ J, F a b * star (F c b) := by
    rw [Complex.ofReal_sum]
    have hex (b : ℕ) : ((‖W b‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ I, ∑ c ∈ I, u a * star (u c) * (F a b * star (F c b)) := by
      have hh : ((‖W b‖ ^ 2 : ℝ) : ℂ) = W b * star (W b) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hh]
      dsimp only [W]
      rw [star_sum, sum_mul]
      simp only [mul_sum, star_mul]
      refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
      ring
    simp_rw [hex]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    simp only [mul_sum]
  calc
    _ = ‖((∑ b ∈ J, ‖W b‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ _ := by
      rw [hEq]
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun c _ => ?_
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (hu a)).trans (hu c))

theorem urMany (I : Finset ℕ) (G : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Prop) [DecidableRel P]
    (B D : ℝ) (hB : 0 ≤ B) (hG : ∀ a ∈ I, ∀ c ∈ I, G a c ≤ B)
    (hD : ∀ a ∈ I, ∀ c ∈ I, ¬ P a c → G a c ≤ D)
    (M : ℝ) (hm : ∀ a ∈ I, ((I.filter (P a)).card : ℝ) ≤ M) :
    (∑ a ∈ I, ∑ c ∈ I, G a c) ≤ (I.card : ℝ) * (M * B + I.card * max D 0) := by
  calc
    _ ≤ ∑ _a ∈ I, (M * B + I.card * max D 0) := by
      refine sum_le_sum fun a ha => ?_
      calc
        _ ≤ ∑ c ∈ I, ((if P a c then B else 0) + max D 0) := by
          refine sum_le_sum fun c hc => ?_
          split
          · exact (hG a ha c hc).trans (le_add_of_nonneg_right (le_max_right _ _))
          · rename_i hn
            rw [zero_add]
            exact (hD a ha c hc hn).trans (le_max_left _ _)
        _ ≤ _ := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
          exact add_le_add_left (mul_le_mul_of_nonneg_right (hm a ha) hB) _
    _ = _ := by rw [sum_const, nsmul_eq_mul]

open Finset

private lemma urSep (r D : ℝ) (h : ¬ ∃ z : ℤ, |r - z| ≤ D) :
    let e := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
    4 * D ≤ ‖e r - 1‖ := by
  intro e
  let z := round r
  let t : ℝ := r-z
  have hD : D < |t| := lt_of_not_ge fun a => h ⟨z, a⟩
  have ht : |t| ≤ 1 / 2 := abs_sub_round r
  have hu (t : ℝ) : ‖e t‖ = 1 := by
    unfold e
    rw [show (2 : ℂ) * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hadd (x y : ℝ) : e (x+y) = e x * e y := by
    simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hz : e z = 1 := by
    unfold e
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((z : ℝ) : ℂ) =
      (z : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I z
  have he : e r = e t := by
    rw [show r = t + z by simp [t], hadd, hz, mul_one]
  rw [he]
  have hs : e (t / 2) - e (-(t / 2)) =
      2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    unfold e
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ) =
          ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show (2 : ℂ) * Real.pi * Complex.I * ((-(t / 2) : ℝ) : ℂ) =
          -((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    generalize Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) = x
    generalize Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) = y
    linear_combination (y - x) * Complex.I_sq
  have hfac : e t - 1 = e (t / 2) * (e (t / 2) - e (-(t / 2))) := by
    rw [mul_sub, ← hadd, ← hadd, add_halves, add_neg_cancel]
    simp [e]
  rw [hfac, norm_mul, hu, one_mul, hs, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hp : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  have hb := Real.mul_abs_le_abs_sin hp
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hb
  linarith

theorem urGeom (x H B a c : ℕ) (α D : ℝ) (hD : 0 < D)
    (h : ¬ ∃ z : ℤ, |((a : ℝ) - c)*α-z| ≤ D) :
    let e := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
    let F := fun i b : ℕ => if x < i*b ∧ i*b ≤ x+H then e (α*(i*b : ℕ)) else 0
    ‖∑ b ∈ Finset.Icc 1 B, F a b * star (F c b)‖ ≤ 1 / D := by
  intro e F
  let r := ((a : ℝ) - c) * α
  have hu : ‖e r‖ = 1 := by
    unfold e
    rw [show (2 : ℂ) * Real.pi * Complex.I * r = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hc (t : ℝ) : star (e t) = e (-t) := by
    simp only [e, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_ofNat, Complex.conj_ofReal, mul_comm, mul_left_comm]
  have hprod (b : ℕ) : e (α*(a*b : ℕ)) * star (e (α*(c*b : ℕ))) = (e r)^b := by
    rw [hc]
    unfold e r
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  let T := (Icc 1 B).filter fun b =>
      (x < a*b ∧ a*b ≤ x+H) ∧ (x < c*b ∧ c*b ≤ x+H)
  have ht : ∑ b ∈ Icc 1 B, F a b * star (F c b) = ∑ b ∈ T, (e r) ^ b := by
    unfold T
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : x < a*b ∧ a*b ≤ x+H
    · by_cases hb : x < c*b ∧ c*b ≤ x+H
      · simp only [F, ha, hb, ite_true, and_self, hprod]
      · simp [F, hb]
    · simp [F, ha]
  rw [ht]
  rcases T.eq_empty_or_nonempty with hT | hT
  · rw [hT, sum_empty, norm_zero]
    positivity
  let m := T.min' hT
  let n := T.max' hT
  have teq : T = Ico m (n+1) := by
    rw [Ico_add_one_right_eq_Icc]
    ext b
    rw [mem_Icc]
    constructor
    · exact fun hb => ⟨T.min'_le b hb, T.le_max' b hb⟩
    rintro ⟨hl,hr⟩
    have hlm : m ∈ T := T.min'_mem hT
    have hrn : n ∈ T := T.max'_mem hT
    simp only [T, mem_filter, mem_Icc] at hlm hrn ⊢
    exact ⟨⟨hlm.1.1.trans hl, hr.trans hrn.1.2⟩,
      ⟨hlm.2.1.1.trans_le (Nat.mul_le_mul_left a hl), (Nat.mul_le_mul_left a hr).trans hrn.2.1.2⟩,
      hlm.2.2.1.trans_le (Nat.mul_le_mul_left c hl), (Nat.mul_le_mul_left c hr).trans hrn.2.2.2⟩
  have hden : 4 * D ≤ ‖e r - 1‖ := urSep r D h
  have hne : e r ≠ 1 := by
    intro hh
    rw [hh, sub_self, norm_zero] at hden
    linarith
  have hnum : ‖(e r) ^ (n+1) - (e r) ^ m‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow, norm_pow, hu, one_pow, one_pow]
    norm_num
  have hmn : m ≤ n+1 := (T.min'_le_max' hT).trans (Nat.le_succ _)
  rw [teq, geom_sum_Ico hne hmn, norm_div]
  have hd : 0 < ‖e r - 1‖ := lt_of_lt_of_le (by positivity) hden
  rw [div_le_div_iff₀ hd hD]
  linarith [mul_le_mul_of_nonneg_right hnum hD.le]

theorem urGap (T : Finset ℕ) (A : ℕ) (_hs : T ⊆ Finset.Ioc A (2*A)) (ht : 2 ≤ T.card) :
    ∃ a b c d : ℕ, a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ d ∈ T ∧ a < b ∧ c < d ∧
      (T.card - 1) * (b-a) ≤ d-c := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp ht
  have hT : T.Nonempty := ⟨x,hx⟩
  let c := T.min' hT
  let d := T.max' hT
  have hc : c ∈ T := T.min'_mem hT
  have hd : d ∈ T := T.max'_mem hT
  have hmin (i : ℕ) (hi : i ∈ T) : c ≤ i := T.min'_le i hi
  have hmax (i : ℕ) (hi : i ∈ T) : i ≤ d := T.le_max' i hi
  have hcd : c < d := by
    have := hmin x hx
    have := hmin y hy
    have := hmax x hx
    have := hmax y hy
    omega
  let P := (T ×ˢ T).filter (fun z => z.1 < z.2)
  have hP : P.Nonempty := ⟨(c,d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,hd⟩,hcd⟩⟩
  obtain ⟨⟨a,b⟩, hab, hleast⟩ := Finset.exists_min_image P (fun z => z.2 - z.1) hP
  obtain ⟨hh, h⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hh
  change a < b at h
  refine ⟨a,b,c,d,ha,hb,hc,hd,h,hcd,?_⟩
  let q := b-a
  have hq : 0 < q := Nat.sub_pos_of_lt h
  let F := fun z : ℕ => (z-c)/q
  have hlt (i j : ℕ) (hi : i ∈ T) (hj : j ∈ T) (hij : i < j) : F i < F j := by
    have hgap : q ≤ j - i := hleast (i,j)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hij⟩)
    have hi' := hmin i hi
    have hsum : i-c + q ≤ j-c := by omega
    have hstep : (i-c+q)/q ≤ (j-c)/q := Nat.div_le_div_right hsum
    rw [Nat.add_div_right _ hq] at hstep
    exact hstep
  have hcard : T.card ≤ (Finset.range ((d-c)/q + 1)).card := by
    refine Finset.card_le_card_of_injOn F ?_ ?_
    · intro z hz
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.sub_le_sub_right (hmax z hz) c)))
    · intro i hi j hj he
      rcases lt_trichotomy i j with hlt' | hEq | hgt
      · exact ((hlt i j hi hj hlt').ne he).elim
      · exact hEq
      · exact ((hlt j i hj hi hgt).ne he.symm).elim
  rw [Finset.card_range] at hcard
  exact (Nat.le_div_iff_mul_le hq).mp (by omega : T.card - 1 ≤ (d-c)/q)

theorem urReal (A X Y J : ℝ) (ha : 0 < A) (hx : 0 < X) (hy : 100 ≤ Y) (hj : 0 ≤ J)
    (h : J ≤ 3*X/A) :
    J * (A * (A / Y^24 * J + A * max (1 / (Y^25 * A / X)) 0)) < (X / Y^11)^2 := by
  have hy' : 0 < Y := by linarith
  rw [max_eq_left (by positivity : (0 : ℝ) ≤ 1 / (Y^25 * A / X))]
  have hsmall : 9 * Y + 3 < Y ^ 3 := by
    have h2 : 10000 ≤ Y^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hy'.le]
  calc
    _ ≤ 3*X/A * (A * (A / Y^24 * (3*X/A) + A * (1/(Y^25 * A/X)))) := by gcongr
    _ = X^2 / Y^25 * (9 * Y + 3) := by field_simp; ring
    _ < X^2 / Y^25 * Y^3 := mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = (X / Y^11)^2 := by field_simp <;> ring

open Finset
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem urRat (A X Y : ℕ) (hy : (100 : ℝ) ≤ Y)
    (hay : (Y : ℝ)^190 ≤ A) (hax : (A : ℝ)^3 ≤ X) (α : ℝ)
    (i : ℕ) (T : Finset ℕ) (hs : T ⊆ Ioc A (2*A))
    (hT : (A : ℝ) / (Y : ℝ)^24 < T.card)
    (hg : ∀ a ∈ T, ∃ z : ℤ, |((i : ℝ) - a)*α-z| ≤ (Y : ℝ)^25 * A / X) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Y^60 ∧ ∃ z : ℤ, |(q : ℝ)*α-z| ≤ (Y : ℝ)^60 / X := by
  have hy1 : (1 : ℝ) ≤ Y := by linarith only [hy]
  have hy0 : (0 : ℝ) < Y := by linarith only [hy]
  have ha : (Y : ℝ)^26 ≤ A := (pow_le_pow_right₀ hy1 (by decide : 26 ≤ 190)).trans hay
  have ha0 : (0 : ℝ) < A := lt_of_lt_of_le (by positivity) ha
  have hx0 : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hax
  have ha' : (Y : ℝ)^25 ≤ A := (pow_le_pow_right₀ hy1 (by decide : 25 ≤ 26)).trans ha
  have ht' : (Y : ℝ) < T.card := by
    apply lt_of_le_of_lt _ hT
    rw [le_div_iff₀ (by positivity), ← pow_succ']
    exact ha'
  have ht : 2 ≤ T.card := by exact_mod_cast (show (2 : ℝ) ≤ T.card by linarith only [ht',hy])
  have hl : (A : ℝ) ≤ ((T.card : ℝ)-1) * (Y : ℝ)^25 := by
    have h := (div_lt_iff₀ (by positivity)).mp hT
    have h' : (T.card : ℝ) ≤ ((T.card : ℝ)-1) * (Y : ℝ) := by nlinarith only [hy,ht']
    apply h.le.trans
    rw [pow_succ' (Y : ℝ) 24, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  obtain ⟨a,b,c,d,haT,hbT,hcT,hdT,hab,hcd,hgap⟩ := urGap T A hs ht
  let q := b-a
  let r := d-c
  have hq : 1 ≤ q := by unfold q; omega
  have hr : 1 ≤ r := by unfold r; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrA : (r : ℝ) ≤ A := by
    have hc := mem_Ioc.mp (hs hcT)
    have hd := mem_Ioc.mp (hs hdT)
    exact_mod_cast (show r ≤ A by unfold r; omega)
  have hqA : (q : ℝ) ≤ A := by
    have h1 := mem_Ioc.mp (hs haT)
    have h2 := mem_Ioc.mp (hs hbT)
    exact_mod_cast (show q ≤ A by unfold q; omega)
  have hqr : (q : ℝ) * A ≤ (r : ℝ) * (Y : ℝ)^25 := by
    have hrr : ((T.card : ℝ)-1) * (q : ℝ) ≤ (r : ℝ) := by
      have ht1 : 1 ≤ T.card := by omega
      have h : (((T.card - 1 : ℕ) : ℝ)) * (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hgap
      simpa only [Nat.cast_sub ht1, Nat.cast_one] using h
    calc
      _ ≤ (q : ℝ) * (((T.card : ℝ)-1) * (Y : ℝ)^25) := mul_le_mul_of_nonneg_left hl hq0.le
      _ = ((T.card : ℝ)-1) * q * (Y : ℝ)^25 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrr (by positivity)
  have hqY : (q : ℝ) ≤ (Y : ℝ)^25 := by
    apply le_of_mul_le_mul_right _ ha0
    exact hqr.trans (by rw [mul_comm (r : ℝ)]; gcongr)
  let D := (Y : ℝ)^25 * A / X
  have hD : 0 < D := by unfold D; positivity
  have diff (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) :
      ∃ z : ℤ, |((b-a : ℕ) : ℝ)*α-z| ≤ 2*D := by
    obtain ⟨u,hu⟩ := hg a ha
    obtain ⟨v,hv⟩ := hg b hb
    refine ⟨u-v, ?_⟩
    rw [Nat.cast_sub hab.le, Int.cast_sub]
    unfold D
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hu).1, (abs_le.mp hu).2,
      (abs_le.mp hv).1, (abs_le.mp hv).2]
  obtain ⟨z,hz⟩ := diff a b haT hbT hab
  obtain ⟨w,hw⟩ := diff c d hcT hdT hcd
  have small : 4 * (A : ℝ) * D < 1 := by
    unfold D
    rw [← mul_div_assoc, div_lt_iff₀ hx0, one_mul]
    have hh : 4 * (Y : ℝ)^25 < A := by
      apply lt_of_lt_of_le _ ha
      rw [pow_succ' (Y : ℝ) 25]
      exact mul_lt_mul_of_pos_right (by linarith only [hy]) (by positivity)
    apply lt_of_lt_of_le _ hax
    convert mul_lt_mul_of_pos_right hh (show 0 < (A : ℝ)^2 by positivity) using 1 <;> ring
  have det : (r : ℝ)*z = (q : ℝ)*w := by
    have hh : |(((r : ℤ)*z - (q : ℤ)*w : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [show (r : ℝ)*z - (q : ℝ)*w =
          q * ((r : ℝ)*α-w) - r * ((q : ℝ)*α-z) by ring]
      apply lt_of_le_of_lt (abs_sub _ _) 
      rw [abs_mul, abs_mul, abs_of_pos hq0, abs_of_pos hr0]
      have h1 := mul_le_mul hqA hw (abs_nonneg _) ha0.le
      have h2 := mul_le_mul hrA hz (abs_nonneg _) ha0.le
      linarith only [h1,h2,small]
    have hi : |(r : ℤ)*z - (q : ℤ)*w| < 1 := by exact_mod_cast hh
    have hii := abs_lt.mp hi
    have he : (r : ℤ)*z = (q : ℤ)*w := by omega
    exact_mod_cast he
  refine ⟨q,hq,?_,z,?_⟩
  · exact_mod_cast hqY.trans (pow_le_pow_right₀ hy1 (by decide : 25 ≤ 60))
  · apply le_of_mul_le_mul_left _ hr0
    rw [← abs_of_pos hr0, ← abs_mul, abs_of_pos hr0,
      show (r : ℝ)*((q : ℝ)*α-z) = q*((r : ℝ)*α-w) by linear_combination -det,
      abs_mul, abs_of_pos hq0]
    apply (mul_le_mul_of_nonneg_left hw hq0.le).trans
    unfold D
    have hpow : 2 * (Y : ℝ)^50 ≤ (Y : ℝ)^60 := by
      apply le_trans _ (pow_le_pow_right₀ hy1 (by decide : 51 ≤ 60))
      rw [pow_succ' (Y : ℝ) 50]
      exact mul_le_mul_of_nonneg_right (by linarith only [hy]) (by positivity)
    calc
      _ = ((q : ℝ) * A) * (2 * (Y : ℝ)^25) / X := by ring
      _ ≤ ((r : ℝ) * (Y : ℝ)^25) * (2 * (Y : ℝ)^25) / X := by gcongr
      _ = (r : ℝ) * (2 * (Y : ℝ)^50 / X) := by ring
      _ ≤ _ := by gcongr

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.U2BilinearRational : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t)
    ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧ ∀ X Y : ℕ, Y₀ ≤ Y → 2^(Y^100 : ℕ) ≤ X →
    ∀ x H : ℕ, X ≤ x → x ≤ 2*X → 1 ≤ H → H ≤ X →
    ∀ (A : ℕ) (α : ℝ) (u v : ℕ → ℂ), Y^190 ≤ A → A^3 ≤ X →
    (∀ a, ‖u a‖ ≤ 1) → (∀ b, ‖v b‖ ≤ 1) →
    (X : ℝ) / (Y : ℝ)^11 ≤
      ‖∑ a ∈ Finset.Ioc A (2*A), ∑ b ∈ Finset.Icc 1 (3*X/A),
        if x < a*b ∧ a*b ≤ x+H then u a * v b * e (α*(a*b : ℕ)) else 0‖ →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Y^60 ∧ ∃ z : ℤ, |(q : ℝ)*α-z| ≤ (Y : ℝ)^60 / X) := by
  classical
  intro e
  refine ⟨100,by decide,?_⟩
  intro X Y hY _ x H _ _ hH hHX A α u v hAY hAX hu hv hsum
  have hy : (100 : ℝ) ≤ Y := by exact_mod_cast hY
  have hy0 : (0 : ℝ) < Y := by linarith only [hy]
  have hay : (Y : ℝ)^190 ≤ A := by exact_mod_cast hAY
  have ha : (0 : ℝ) < A := lt_of_lt_of_le (by positivity) hay
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  let B := 3*X/A
  let I := Ioc A (2*A)
  let J := Icc 1 B
  let F := fun i b : ℕ => if x < i*b ∧ i*b ≤ x+H then e (α*(i*b : ℕ)) else 0
  let G := fun a c : ℕ => ‖∑ b ∈ J, F a b * star (F c b)‖
  let D : ℝ := (Y : ℝ)^25 * A / X
  have hD : 0 < D := by unfold D; positivity
  let P := fun a c : ℕ => ∃ z : ℤ, |((a : ℝ) - c)*α-z| ≤ D
  have hi : I.card = A := by unfold I; rw [Nat.card_Ioc]; omega
  have hj : (J.card : ℝ) ≤ 3*X/(A : ℝ) := by
    rw [le_div_iff₀ ha]
    have hj' : J.card = B := by simp [J, Nat.card_Icc]
    rw [hj']
    exact_mod_cast Nat.div_mul_le_self (3*X) A
  have hf (a b : ℕ) : ‖F a b‖ ≤ 1 := by
    unfold F
    split
    · have he (t : ℝ) : ‖e t‖ = 1 := by
        unfold e
        rw [show (2 : ℂ) * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      exact (he _).le
    · simp
  have hG (a : ℕ) (_ : a ∈ I) (c : ℕ) (_ : c ∈ I) : G a c ≤ J.card := by
    unfold G
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _b ∈ J, (1 : ℝ) := by
        apply sum_le_sum
        intro b _
        rw [norm_mul, norm_star]
        exact mul_le_one₀ (hf _ _) (norm_nonneg _) (hf _ _)
      _ = _ := by simp
  have hbad (a : ℕ) (_ : a ∈ I) (c : ℕ) (_ : c ∈ I) (hh : ¬ P a c) : G a c ≤ 1 / D :=
    urGeom x H B a c α D hD hh
  by_contra hno
  have hm (a : ℕ) (_ : a ∈ I) : ((I.filter (P a)).card : ℝ) ≤ A / (Y : ℝ)^24 := by
    apply le_of_not_gt
    intro h
    exact hno (urRat A X Y hy hay (by exact_mod_cast hAX) α a _
      (filter_subset (P a) I) h (fun _ hc => (mem_filter.mp hc).2))
  have upper := urMany I G P J.card (1/D) (by positivity) hG hbad _ hm
  rw [hi] at upper
  have lower : (X : ℝ) / (Y : ℝ)^11 ≤ ‖∑ a ∈ I, ∑ b ∈ J, u a * v b * F a b‖ := by
    simpa only [I, J, B, F, mul_ite, mul_zero] using hsum
  have h := (pow_le_pow_left₀ (by positivity) lower 2).trans (urCauchy I J F u v hu hv)
  exact (not_lt_of_ge (h.trans (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _))))
    (urReal A X Y J.card ha hx hy (by positivity) hj)
