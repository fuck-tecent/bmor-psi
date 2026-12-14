import Mathlib

open Finset Complex
noncomputable section
namespace VdpTransfer

def e (x : ℝ) := exp (↑(Real.pi * x) * I)
def K (b : ℕ) (u : ℝ) := (b : ℂ)⁻¹ * ∑ d ∈ range b, e (2 * d * u)
def g (b : ℕ) (u : ℝ) := ‖K b u‖
def D (b : ℕ) (x : ℝ) := ∑ j ∈ range b, g b ((x + j) / b)
def F (b a : ℕ) (x : ℝ) := ∑ j ∈ range b, g b ((x + j - a) / b) * D b ((x + j) / b)

lemma normE (x : ℝ) : ‖e x‖ = 1 := norm_exp_ofReal_mul_I _
lemma addE (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← exp_add]
  push_cast
  congr 1
  ring
lemma periodE (n : ℕ) : e (2 * n) = 1 := by
  unfold e
  push_cast
  convert exp_nat_mul_two_pi_mul_I n using 2
  ring
lemma powE (x : ℝ) (n : ℕ) : e x ^ n = e (n * x) := by
  unfold e
  rw [← exp_nat_mul]
  push_cast
  congr 1
  ring
lemma gp (b : ℕ) : Function.Periodic (g b) 1 := by
  intro x
  unfold g K
  simp only [mul_add, mul_one, addE, periodE]
lemma dp (b : ℕ) (hb : 0 < b) : Function.Periodic (D b) 1 := by
  intro x
  let f : ℕ → ℝ := fun i => g b ((x + i) / b)
  have h : f b = f 0 := by
    simp only [f, Nat.cast_zero, add_zero]
    rw [add_div, div_self (show (b : ℝ) ≠ 0 by positivity)]
    exact gp b _
  have ht := sum_range_succ f b
  rw [sum_range_succ', h, add_left_inj] at ht
  unfold D
  refine Eq.trans (sum_congr rfl ?_) ht
  intro i _
  simp only [f, Nat.cast_add, Nat.cast_one]
  ring_nf

lemma sinE (x : ℝ) :
    e (2 * x) - 1 = 2 * I * (Real.sin (Real.pi * x) : ℂ) * e x := by
  rw [ofReal_sin, Complex.sin]
  unfold e
  push_cast
  have h1 : exp (-((Real.pi : ℂ) * x) * I) * exp ((Real.pi : ℂ) * x * I) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have h2 : exp ((Real.pi : ℂ) * x * I) * exp ((Real.pi : ℂ) * x * I) =
      exp ((Real.pi : ℂ) * (2 * x) * I) := by
    rw [← exp_add]; congr 1; ring
  rw [← h2]
  generalize exp (-((Real.pi : ℂ) * x) * I) = a, exp ((Real.pi : ℂ) * x * I) = c at *
  linear_combination h1 - (a - c) * c * I_sq

lemma phase {b : ℕ} (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    {j : ℕ} (hj : j < b) :
    e ((x + j) / b) * K b ((x + j) / b) = e x * (g b ((x + j) / b) : ℂ) ∧
    (0 < x → g b ((x + j) / b) =
       Real.sin (Real.pi * x) / (b * Real.sin (Real.pi * ((x + j) / b)))) := by
  let u := (x + j) / b
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : u < 1 := by
    have hh : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
    unfold u
    rw [div_lt_one (by positivity : (0 : ℝ) < b)]
    linarith
  rcases hu.eq_or_lt with h0|h0
  · have hz : x + j = 0 := (div_eq_zero_iff.mp h0.symm).resolve_right (by positivity)
    have h : x = 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [hz, zero_div, h]
    simp [g, K, e, mul_zero, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb.ne' : (b : ℂ) ≠ 0)]
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
    (show Real.pi * u < Real.pi by simpa using mul_lt_mul_of_pos_left hv Real.pi_pos)
  have hsx := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx)
    (show Real.pi * x ≤ Real.pi by simpa using mul_le_mul_of_nonneg_left hx'.le Real.pi_pos.le)
  have hg := geom_sum_mul (e (2 * u)) b
  have he : (b : ℝ) * (2 * u) = 2 * x + 2 * j := by unfold u; field_simp
  rw [powE, he, addE, periodE, mul_one, sinE, sinE] at hg
  have ha : e u * K b u = e x * (↑(Real.sin (Real.pi * x) / (b * Real.sin (Real.pi * u))) : ℂ) := by
    unfold K
    simp only [powE, show ∀ d : ℕ, 2 * (d : ℝ) * u = d * (2 * u) by intro d; ring] at *
    rw [ofReal_div, ofReal_mul, ofReal_natCast]
    have hs0 : (Real.sin (Real.pi * u) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    rw [← mul_div_assoc (e x), eq_div_iff (mul_ne_zero hb0 hs0)]
    rw [← mul_assoc _ (b : ℂ) (↑(Real.sin (Real.pi * u)) : ℂ), mul_assoc (e u) _ (b : ℂ),
      mul_assoc (b : ℂ)⁻¹, mul_comm _ (b : ℂ), inv_mul_cancel_left₀ hb0]
    apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 by simp)
    linear_combination hg
  have hn := congrArg norm ha
  rw [norm_mul, normE, one_mul, norm_mul, normE, one_mul, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hn
  change e u * K b u = e x * (g b u : ℂ) ∧ _
  exact ⟨by unfold g; rw [hn]; exact ha, fun _ => hn⟩

lemma maximum {b : ℕ} (hb : 0 < b) (x : ℝ) : D b x ≤ D b (1 / 2) := by
  have h : D b (Int.fract x) = D b x := by
    simpa only [mul_one, Int.fract_add_floor] using
      ((dp b hb).int_mul ⌊x⌋ (Int.fract x)).symm
  rw [← h]
  let y := Int.fract x
  have hn : 0 ≤ D b y := sum_nonneg fun _ _ => norm_nonneg _
  have hsum : e y * (D b y : ℂ) =
      ∑ d ∈ range b, e ((1 + 2 * d) * y / b) * K b ((1 / 2 + d) / b) := by
    unfold D
    rw [ofReal_sum, mul_sum]
    calc
      _ = ∑ j ∈ range b, e ((y + j) / b) * K b ((y + j) / b) := by
        exact sum_congr rfl fun j hj => (phase hb (Int.fract_nonneg x)
          (Int.fract_lt_one x) (mem_range.mp hj)).1.symm
      _ = _ := by
        simp only [K, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun d _ => sum_congr rfl fun j _ => ?_
        rw [mul_left_comm _ (b : ℂ)⁻¹, mul_left_comm (e _) (b : ℂ)⁻¹,
          ← addE, ← addE]
        congr 2
        ring
  calc
    D b y = ‖e y * (D b y : ℂ)‖ := by
      rw [norm_mul, normE, one_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    _ ≤ _ := by
      rw [hsum]
      apply (norm_sum_le _ _).trans
      simp only [norm_mul, normE, one_mul, D, g, le_refl]

lemma sinSmall (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) :
    Real.pi * v * (1 - v) ≤ Real.sin (Real.pi * v) := by
  have h := (abs_le.mp (Real.abs_sub_sin_le (Real.pi * v))).2
  rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi * v)] at h
  have hp : Real.pi ^ 2 ≤ 12 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hq : Real.pi ^ 2 * v ≤ 6 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ Real.pi * v ^ 2 by positivity)]

lemma sinLower (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    Real.pi * v * (1 - v) ≤ Real.sin (Real.pi * v) := by
  rcases le_total v (1 / 2) with h|h
  · exact sinSmall v hv h
  have t := sinSmall (1 - v) (by linarith) (by linarith)
  rw [show Real.pi * (1 - v) = Real.pi - Real.pi * v by ring, Real.sin_pi_sub] at t
  linarith

def R (n : ℕ) : ℝ := 1 / (1 / 2 + n)
lemma harmonic {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range n, R j) ≤ 2 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [R]
  | succ n hn ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    let u := 1 / (2 * (n : ℝ) + 1)
    have hu : u < 1 := (div_lt_one (by positivity : 0 < 2 * (n : ℝ) + 1)).mpr (by linarith)
    have hl := Real.sum_range_le_log_div (show 0 ≤ u by unfold u; positivity) hu 1
    have he : (1 + u) / (1 - u) = (n + 1 : ℝ) / n := by
      rw [div_eq_div_iff (by linarith) (by positivity)]
      unfold u
      field_simp
      <;> ring
    rw [he, Real.log_div (by positivity) (by positivity)] at hl
    norm_num at hl
    have hr : R n = 2 * u := by unfold R u; field_simp; ring
    linarith

lemma halfBound {b : ℕ} (hb : 0 < b) :
    D b (1 / 2) ≤ 2 / Real.pi * (2 + Real.log b) := by
  calc
    _ ≤ ∑ j ∈ range b, (1 / Real.pi) * (R j + R (b - 1 - j)) := by
      apply sum_le_sum
      intro j hj
      have hjb := mem_range.mp hj
      rw [(phase hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hjb).2 (by norm_num),
        show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      have hj' : (j : ℝ) + 1 ≤ b := by exact_mod_cast hjb
      let a := 1 / 2 + (j : ℝ)
      have ha : 0 < a := by unfold a; positivity
      have ha' : a < b := by unfold a; linarith
      have hu := (div_lt_one hb').mpr ha'
      have hh : 1 / 2 + ((b - 1 - j : ℕ) : ℝ) = b - a := by
        rw [Nat.cast_sub (by omega : j ≤ b - 1), Nat.cast_sub hb, Nat.cast_one]
        unfold a
        ring
      unfold R
      rw [hh]
      apply (one_div_le_one_div_of_le (show 0 < (b : ℝ) * (Real.pi * (a / b) * (1 - a / b))
        from mul_pos hb' (mul_pos (by positivity) (by linarith)))
          (mul_le_mul_of_nonneg_left (sinLower (a / b) (by positivity) hu.le) hb'.le)).trans
      change _ ≤ 1 / Real.pi * (1 / a + 1 / ((b : ℝ) - a))
      have hn := sub_pos.mpr ha'
      rw [one_sub_div hb'.ne']
      apply le_of_eq
      field_simp
      <;> ring
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_range_reflect]
      rw [show (2 : ℝ) / Real.pi = (1 / Real.pi) * 2 by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [harmonic hb]) (by positivity)

lemma blocks (f : ℕ → ℝ) (b t : ℕ) :
    ∑ x ∈ range (b * t), f x =
      ∑ j ∈ range b, ∑ r ∈ range t, f (j * t + r) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ (n := b)]

def T (b n : ℕ) (w : Fin n → ℕ) (x : ℝ) :=
  ∑ j ∈ range (b ^ n), ∏ i : Fin n,
    g b ((b : ℝ) ^ i.val * (x + j) / (b : ℝ) ^ n - (w i : ℝ) / b)

set_option maxHeartbeats 300000 in
lemma step {b : ℕ} (hb : 0 < b) (n : ℕ) (w : Fin (n + 1) → ℕ) (x : ℝ) :
    T b (n + 1) w x = ∑ j ∈ range b, g b ((x + j - w (Fin.last n)) / b) *
      T b n (fun i => w i.castSucc) ((x + j) / b) := by
  unfold T
  rw [pow_succ, blocks, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Fin.prod_univ_castSucc, mul_comm]
  simp only [Nat.cast_add, Nat.cast_mul, Fin.val_last, Fin.val_castSucc]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [show (b : ℝ) ^ n * (x + (r * (b : ℝ) + j)) / (b : ℝ) ^ (n + 1) -
        (w (Fin.last n) : ℝ) / b =
        (x + j - w (Fin.last n)) / b + (r : ℝ) * 1 by rw [pow_succ]; field_simp; ring]
    exact (gp b).nat_mul r _
  · refine prod_congr rfl fun i _ => ?_
    refine congrArg (fun y : ℝ => g b (y - (w i.castSucc : ℝ) / b)) ?_
    rw [pow_succ]
    field_simp
    <;> ring

lemma shiftD {b : ℕ} (hb : 0 < b) (a : ℕ) (x : ℝ) :
    (∑ j ∈ range b, g b ((x + j - a) / b)) = D b x := by
  have h := (dp b hb).nat_mul a (x - a)
  rw [mul_one, sub_add_cancel] at h
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  rw [sub_add_eq_add_sub]

lemma shiftF {b : ℕ} (hb : 0 < b) (a : ℕ) (x : ℝ) :
    F b a x = F b (a % b) x := by
  unfold F
  refine sum_congr rfl fun j _ => ?_
  have h := (gp b).nat_mul (a / b) ((x + j - a) / b)
  have he : (a : ℝ) = (b : ℝ) * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod a b).symm
  rw [show (x + j - (a : ℝ)) / b + ((a / b : ℕ) : ℝ) * 1 =
    (x + j - ((a % b : ℕ) : ℝ)) / b by field_simp; linarith] at h
  rw [h]

lemma nonnegD (b : ℕ) (x : ℝ) : 0 ≤ D b x := sum_nonneg fun _ _ => norm_nonneg _

lemma bound {b : ℕ} (hb : 0 < b) (C : ℝ) (hc : ∀ a < b, ∀ x : ℝ, F b a x ≤ C)
    (n : ℕ) (w : Fin n → ℕ) (x : ℝ) :
    T b n w x ≤ C ^ (n / 2) * D b (1 / 2) ^ (n % 2) := by
  have hc0 : 0 ≤ C := by
    refine le_trans ?_ (hc 0 hb 0)
    unfold F
    exact sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (nonnegD b _)
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [T]
  | one =>
    rw [step hb 0]
    have h0 : ∀ (v : Fin 0 → ℕ) z, T b 0 v z = 1 := by simp [T]
    simp only [h0, mul_one]
    rw [shiftD hb]
    simpa using maximum hb x
  | more n ih _ =>
    let B := C ^ (n / 2) * D b (1 / 2) ^ (n % 2)
    have hB : 0 ≤ B := mul_nonneg (pow_nonneg hc0 _) (pow_nonneg (nonnegD _ _) _)
    let a := w (Fin.last (n + 1))
    have hf : F b a x ≤ C := by rw [shiftF hb]; exact hc _ (Nat.mod_lt _ hb) _
    rw [step hb]
    calc
      _ ≤ F b a x * B := by
        unfold F
        rw [sum_mul]
        apply sum_le_sum
        intro j hj
        rw [mul_assoc, step hb]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [← shiftD hb (w (Fin.last n).castSucc), sum_mul]
        apply sum_le_sum
        intro r _
        exact mul_le_mul_of_nonneg_left (ih _ _) (norm_nonneg _)
      _ ≤ C * B := mul_le_mul_of_nonneg_right hf hB
      _ = _ := by
        unfold B
        rw [show (n + 2) / 2 = n / 2 + 1 by omega, show (n + 2) % 2 = n % 2 by omega,
          pow_succ]
        ring
end VdpTransfer
end

open VdpTransfer
theorem Conjectures.Goldbach.VdpTransferOpAsymptotic : (∀ (b : ℕ) (hb : 2 ≤ b), let g : ℝ → ℝ := fun u => ‖((b : ℂ)⁻¹) * ∑ d ∈ Finset.range b, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (u : ℂ)))‖; let D : ℝ → ℝ := fun x => ∑ j ∈ Finset.range b, g ((x + (j : ℝ)) / (b : ℝ)); let F : ℕ → ℝ → ℝ := fun a x => ∑ j ∈ Finset.range b, g ((x + (j : ℝ) - (a : ℝ)) / (b : ℝ)) * D ((x + (j : ℝ)) / (b : ℝ)); (∀ x : ℝ, D x ≤ D (1 / 2)) ∧ D (1 / 2) ≤ (2 / Real.pi) * (2 + Real.log (b : ℝ)) ∧ ∀ (C : ℝ), (∀ a < b, ∀ x : ℝ, F a x ≤ C) → ∀ (n : ℕ) (w : Fin n → ℕ), (∑ j ∈ Finset.range (b ^ n), ∏ i : Fin n, g ((((b ^ i.1 * j : ℕ) : ℝ) / ((b ^ n : ℕ) : ℝ)) - ((w i : ℝ) / (b : ℝ)))) ≤ C ^ (n / 2) * (D (1 / 2)) ^ (n % 2)) := by
  intro b hb
  have hb0 : 0 < b := by omega
  have h : ∀ u : ℝ, ‖((b : ℂ)⁻¹) * ∑ d ∈ range b,
      exp (2 * (Real.pi : ℂ) * I * ((d : ℂ) * (u : ℂ)))‖ = g b u := by
    intro u
    unfold g K e
    apply congrArg (fun z : ℂ => ‖(b : ℂ)⁻¹ * z‖)
    refine sum_congr rfl fun d _ => ?_
    push_cast
    congr 1
    ring
  dsimp only
  simp only [h]
  refine ⟨maximum hb0, halfBound hb0, ?_⟩
  intro C hc n w
  simpa only [T, D, zero_add, Nat.cast_mul, Nat.cast_pow] using bound hb0 C hc n w 0

