import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime.Basics

namespace LebesgueNagellOddPrime

namespace Case3

/-- The order Z[t] / (t^3 + 3t - 2), represented as c0 + c1*t + c2*t^2. -/
structure ZCubic where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
deriving DecidableEq

namespace ZCubic

lemma ext {x y : ZCubic} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; simp only at h0 h1 h2; subst h0 h1 h2; rfl

def add (x y : ZCubic) : ZCubic := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩
def neg (x : ZCubic) : ZCubic := ⟨-x.c0, -x.c1, -x.c2⟩
def sub (x y : ZCubic) : ZCubic := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩
def mul (x y : ZCubic) : ZCubic :=
  ⟨x.c0 * y.c0 + 2 * (x.c1 * y.c2 + x.c2 * y.c1),
   x.c0 * y.c1 + x.c1 * y.c0 - 3 * (x.c1 * y.c2 + x.c2 * y.c1) + 2 * x.c2 * y.c2,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - 3 * x.c2 * y.c2⟩

instance : Zero ZCubic := ⟨⟨0, 0, 0⟩⟩
instance : One ZCubic := ⟨⟨1, 0, 0⟩⟩
instance : Add ZCubic := ⟨add⟩
instance : Neg ZCubic := ⟨neg⟩
instance : Sub ZCubic := ⟨sub⟩
instance : Mul ZCubic := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : ZCubic).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : ZCubic).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : ZCubic).c2 = 0 := rfl
@[simp] lemma one_c0 : (1 : ZCubic).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : ZCubic).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : ZCubic).c2 = 0 := rfl
@[simp] lemma add_c0 (x y : ZCubic) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : ZCubic) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : ZCubic) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma neg_c0 (x : ZCubic) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : ZCubic) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : ZCubic) : (-x).c2 = -x.c2 := rfl
@[simp] lemma sub_c0 (x y : ZCubic) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : ZCubic) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : ZCubic) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma mul_c0 (x y : ZCubic) :
    (x * y).c0 = x.c0 * y.c0 + 2 * (x.c1 * y.c2 + x.c2 * y.c1) := rfl
@[simp] lemma mul_c1 (x y : ZCubic) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 - 3 * (x.c1 * y.c2 + x.c2 * y.c1) + 2 * x.c2 * y.c2 := rfl
@[simp] lemma mul_c2 (x y : ZCubic) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - 3 * x.c2 * y.c2 := rfl

instance : CommRing ZCubic :=
  { add_assoc := fun a b c => by apply ext <;> simp <;> ring
    zero_add := fun a => by apply ext <;> simp, add_zero := fun a => by apply ext <;> simp
    nsmul := nsmulRec
    zsmul := zsmulRec, add_comm := fun a b => by apply ext <;> simp <;> ring
    neg_add_cancel := fun a => by apply ext <;> simp
    sub_eq_add_neg := fun a b => by apply ext <;> simp <;> ring
    mul_assoc := fun a b c => by apply ext <;> simp <;> ring
    one_mul := fun a => by apply ext <;> simp
    mul_one := fun a => by apply ext <;> simp
    left_distrib := fun a b c => by apply ext <;> simp <;> ring
    right_distrib := fun a b c => by apply ext <;> simp <;> ring
    zero_mul := fun a => by apply ext <;> simp
    mul_zero := fun a => by apply ext <;> simp
    mul_comm := fun a b => by apply ext <;> simp <;> ring }

@[simp] lemma natCast_c0 (n : ℕ) : (n : ZCubic).c0 = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma natCast_c1 (n : ℕ) : (n : ZCubic).c1 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma natCast_c2 (n : ℕ) : (n : ZCubic).c2 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma intCast_c0 (n : ℤ) : (n : ZCubic).c0 = n := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp [Int.cast_negSucc]; omega

@[simp] lemma intCast_c1 (n : ℤ) : (n : ZCubic).c1 = 0 := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp [Int.cast_negSucc]

@[simp] lemma intCast_c2 (n : ℤ) : (n : ZCubic).c2 = 0 := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp [Int.cast_negSucc]

def norm (z : ZCubic) : ℤ :=
  z.c0 * ((z.c0 - 3 * z.c2) ^ 2 - z.c1 * (2 * z.c2 - 3 * z.c1))
  - 2 * z.c2 * (z.c1 * (z.c0 - 3 * z.c2) - z.c2 * (2 * z.c2 - 3 * z.c1))
  + 2 * z.c1 * (z.c1 ^ 2 - z.c2 * (z.c0 - 3 * z.c2))

lemma norm_mul (x y : ZCubic) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_c0, mul_c1, mul_c2]
  ring

lemma norm_one : norm 1 = 1 := by decide

lemma norm_linear (u v : ℤ) : norm ⟨u, -v, 0⟩ = u ^ 3 + 3 * u * v ^ 2 - 2 * v ^ 3 := by
  simp only [norm]
  ring

def eps : ZCubic := ⟨1, -1, -1⟩
def epsInv : ZCubic := ⟨17, 3, 5⟩

lemma eps_mul_epsInv : eps * epsInv = 1 := by decide
lemma epsInv_mul_eps : epsInv * eps = 1 := by decide
lemma norm_eps : norm eps = 1 := by decide
lemma norm_epsInv : norm epsInv = 1 := by decide

def epsUnit : ZCubicˣ := ⟨eps, epsInv, eps_mul_epsInv, epsInv_mul_eps⟩

noncomputable def val (t : ℝ) (z : ZCubic) : ℝ :=
  (z.c0 : ℝ) + (z.c1 : ℝ) * t + (z.c2 : ℝ) * t ^ 2

noncomputable def re2 (t : ℝ) (z : ZCubic) : ℝ :=
  (z.c0 : ℝ) - (t / 2) * (z.c1 : ℝ) + (-(t ^ 2) / 2 - 3) * (z.c2 : ℝ)

noncomputable def im2 (t : ℝ) (z : ZCubic) : ℝ :=
  (z.c1 : ℝ) - t * (z.c2 : ℝ)

lemma val_one (t : ℝ) : val t 1 = 1 := by simp [val]

lemma val_mul {t : ℝ} (ht : t ^ 3 + 3 * t - 2 = 0) (x y : ZCubic) :
    val t (x * y) = val t x * val t y := by
  simp only [val, mul_c0, mul_c1, mul_c2]
  push_cast
  linear_combination -(x.c1 * y.c2 + x.c2 * y.c1 + x.c2 * y.c2 * t) * ht

lemma val_norm_factor {t : ℝ} (ht : t ^ 3 + 3 * t - 2 = 0) (z : ZCubic) :
    val t z * (re2 t z ^ 2 + (3 * t ^ 2 / 4 + 3) * im2 t z ^ 2) = (norm z : ℝ) := by
  simp only [val, re2, im2, norm]
  push_cast
  linear_combination
    ((z.c2 : ℝ) ^ 3 * t ^ 3 + 3 * (z.c2 : ℝ) ^ 3 * t + 2 * (z.c2 : ℝ) ^ 3
      + 3 * (z.c1 : ℝ) * (z.c2 : ℝ) ^ 2 + (z.c1 : ℝ) ^ 3
      - 3 * (z.c0 : ℝ) * (z.c1 : ℝ) * (z.c2 : ℝ)) * ht

private lemma exists_cubic_root :
    ∃ t : ℝ, (596 / 1000 : ℝ) ≤ t ∧ t ≤ 597 / 1000 ∧ t ^ 3 + 3 * t - 2 = 0 := by
  let f : ℝ → ℝ := fun x => x ^ 3 + 3 * x - 2
  have hcont : ContinuousOn f (Set.Icc (596 / 1000) (597 / 1000)) := by
    unfold f; fun_prop
  have hlo : f (596 / 1000) ≤ 0 := by unfold f; norm_num
  have hhi : 0 ≤ f (597 / 1000) := by unfold f; norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (f (596 / 1000)) (f (597 / 1000)) := ⟨hlo, hhi⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by norm_num) hcont h0
  exact ⟨t, ht_mem.1, ht_mem.2, ht_eq⟩

private lemma box_norm_one_check :
    ∀ (a : Fin 23) (b : Fin 4) (c : Fin 6),
      norm ⟨(a.val : ℤ) - 2, (b.val : ℤ), (c.val : ℤ)⟩ = 1 →
      (a.val = 3 ∧ b.val = 0 ∧ c.val = 0) ∨ (a.val = 19 ∧ b.val = 3 ∧ c.val = 5) := by
  decide

private lemma unit_in_fundamental_interval {t : ℝ}
    (ht_lo : (596 / 1000 : ℝ) ≤ t) (ht_hi : t ≤ 597 / 1000) (ht : t ^ 3 + 3 * t - 2 = 0)
    {z : ZCubic} (hn : norm z = 1) (hv1 : 1 ≤ val t z) (hv2 : val t z < val t epsInv) :
    z = 1 := by
  have hv_hi : val t epsInv < 2058 / 100 := by
    simp only [val, epsInv]
    push_cast
    nlinarith
  have hv_lt : val t z < 2058 / 100 := lt_trans hv2 hv_hi
  have hfac := val_norm_factor ht z
  rw [hn, Int.cast_one] at hfac
  have hS : (326 / 100 : ℝ) ≤ 3 * t ^ 2 / 4 + 3 := by nlinarith
  have hquad_le : re2 t z ^ 2 + (3 * t ^ 2 / 4 + 3) * im2 t z ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (re2 t z), sq_nonneg (im2 t z)]
  have hre2_sq : re2 t z ^ 2 ≤ 1 := by nlinarith [sq_nonneg (im2 t z)]
  have hre2_lo : -1 ≤ re2 t z := by nlinarith
  have hre2_hi : re2 t z ≤ 1 := by nlinarith
  have him2_sq : im2 t z ^ 2 ≤ 31 / 100 := by nlinarith [sq_nonneg (re2 t z)]
  have him2_lo : -(56 / 100 : ℝ) ≤ im2 t z := by nlinarith
  have him2_hi : im2 t z ≤ 56 / 100 := by nlinarith
  have hdiff : val t z - re2 t z = (3 * t / 2) * im2 t z + (3 * t ^ 2 + 3) * (z.c2 : ℝ) := by
    simp only [val, re2, im2]; ring
  have hdiff_lo : (0 : ℝ) ≤ val t z - re2 t z := by linarith
  have hdiff_hi : val t z - re2 t z ≤ 2158 / 100 := by linarith
  have hterm_lo : -(51 / 100 : ℝ) ≤ (3 * t / 2) * im2 t z := by nlinarith
  have hterm_hi : (3 * t / 2) * im2 t z ≤ 51 / 100 := by nlinarith
  have hc2_lo_r : -(1 : ℝ) < (z.c2 : ℝ) := by nlinarith
  have hc2_hi_r : (z.c2 : ℝ) < 6 := by nlinarith
  have hc2_lo : 0 ≤ z.c2 := by
    have : (-1 : ℤ) < z.c2 := by exact_mod_cast hc2_lo_r
    omega
  have hc2_hi : z.c2 ≤ 5 := by
    have : z.c2 < 6 := by exact_mod_cast hc2_hi_r
    omega
  have hc1_lo_r : -(1 : ℝ) < (z.c1 : ℝ) := by
    have hc2_nn : (0 : ℝ) ≤ (z.c2 : ℝ) := by exact_mod_cast hc2_lo
    simp only [im2] at him2_lo
    nlinarith
  have hc1_hi_r : (z.c1 : ℝ) < 4 := by
    have hc2_le5 : (z.c2 : ℝ) ≤ 5 := by exact_mod_cast hc2_hi
    simp only [im2] at him2_hi
    nlinarith
  have hc1_lo : 0 ≤ z.c1 := by
    have : (-1 : ℤ) < z.c1 := by exact_mod_cast hc1_lo_r
    omega
  have hc1_hi : z.c1 ≤ 3 := by
    have : z.c1 < 4 := by exact_mod_cast hc1_hi_r
    omega
  have hc0_lo_r : -(3 : ℝ) < (z.c0 : ℝ) := by
    have hc1_le : (z.c1 : ℝ) ≤ 3 := by exact_mod_cast hc1_hi
    have hc2_le : (z.c2 : ℝ) ≤ 5 := by exact_mod_cast hc2_hi
    simp only [val] at hv1
    nlinarith
  have hc0_hi_r : (z.c0 : ℝ) < 21 := by
    have hc1_nn : (0 : ℝ) ≤ (z.c1 : ℝ) := by exact_mod_cast hc1_lo
    have hc2_nn : (0 : ℝ) ≤ (z.c2 : ℝ) := by exact_mod_cast hc2_lo
    simp only [val] at hv_lt
    nlinarith
  have hc0_lo : -2 ≤ z.c0 := by
    have : (-3 : ℤ) < z.c0 := by exact_mod_cast hc0_lo_r
    omega
  have hc0_hi : z.c0 ≤ 20 := by
    have : z.c0 < 21 := by exact_mod_cast hc0_hi_r
    omega
  let a : Fin 23 := ⟨(z.c0 + 2).toNat, by omega⟩
  let b : Fin 4 := ⟨z.c1.toNat, by omega⟩
  let c : Fin 6 := ⟨z.c2.toNat, by omega⟩
  have hz_eq : z = ⟨(a.val : ℤ) - 2, (b.val : ℤ), (c.val : ℤ)⟩ := by
    apply ext <;> dsimp [a, b, c] <;> omega
  rw [hz_eq] at hn
  rcases box_norm_one_check a b c hn with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · rw [hz_eq, ha, hb, hc]; rfl
  · exfalso
    have hz_eps : z = epsInv := by
      rw [hz_eq, ha, hb, hc]; rfl
    rw [hz_eps] at hv2
    exact lt_irrefl _ hv2

private lemma norm_one_eq_zpow_eps {z : ZCubic} (hn : norm z = 1) :
    ∃ n : ℤ, z = ((epsUnit ^ n : ZCubicˣ) : ZCubic) := by
  obtain ⟨t, ht_lo, ht_hi, ht⟩ := exists_cubic_root
  have hv_pos : 0 < val t z := by
    have hfac := val_norm_factor ht z
    rw [hn, Int.cast_one] at hfac
    have hS : (0 : ℝ) < 3 * t ^ 2 / 4 + 3 := by positivity
    have hnn : 0 ≤ re2 t z ^ 2 + (3 * t ^ 2 / 4 + 3) * im2 t z ^ 2 := by positivity
    nlinarith
  have hE_gt : 1 < val t epsInv := by
    simp only [val, epsInv]; push_cast; nlinarith
  have hE_pos : 0 < val t epsInv := by linarith
  have hlogE : 0 < Real.log (val t epsInv) := Real.log_pos hE_gt
  have hval_zpow : ∀ m : ℤ, val t ((epsUnit ^ m : ZCubicˣ) : ZCubic) = (val t epsInv) ^ (-m) := by
    have hval_nat : ∀ k : ℕ, val t (epsInv ^ k) = (val t epsInv) ^ k := by
      intro k
      induction k with
      | zero => simp [val_one]
      | succ k ih => rw [pow_succ, pow_succ, val_mul ht, ih]
    have hval_eps : val t eps * val t epsInv = 1 := by
      rw [← val_mul ht, eps_mul_epsInv, val_one]
    have hval_eps_nat : ∀ k : ℕ, val t (eps ^ k) = (val t epsInv) ^ (-(k : ℤ)) := by
      intro k
      induction k with
      | zero => simp [val_one]
      | succ k ih =>
        rw [pow_succ, val_mul ht, ih, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ]
        field_simp
        nlinarith
    intro m
    cases m with
    | ofNat k =>
      simpa [epsUnit] using hval_eps_nat k
    | negSucc k =>
      have h1 : ((epsUnit ^ Int.negSucc k : ZCubicˣ) : ZCubic) = epsInv ^ (k + 1) := by
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
        rfl
      rw [h1, hval_nat]
      have : -Int.negSucc k = ((k + 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_natCast]
  let k : ℤ := ⌊Real.log (val t z) / Real.log (val t epsInv)⌋
  have hk_le : (k : ℝ) ≤ Real.log (val t z) / Real.log (val t epsInv) := Int.floor_le _
  have hk_lt : Real.log (val t z) / Real.log (val t epsInv) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  let w : ZCubic := z * ((epsUnit ^ k : ZCubicˣ) : ZCubic)
  have hw_norm : norm w = 1 := by
    have hnorm_zpow : ∀ m : ℤ, norm ((epsUnit ^ m : ZCubicˣ) : ZCubic) = 1 := by
      intro m
      have h1 : ((epsUnit ^ m : ZCubicˣ) : ZCubic) * ((epsUnit ^ (-m) : ZCubicˣ) : ZCubic) = 1 := by
        rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      have h2 := congrArg norm h1
      rw [norm_mul, norm_one] at h2
      have h3 : norm ((epsUnit ^ m : ZCubicˣ) : ZCubic) = 1 ∨
                norm ((epsUnit ^ m : ZCubicˣ) : ZCubic) = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp h2 |>.imp And.left And.left
      -- Use val_norm_factor to see norm > 0
      have hv_m : 0 < val t ((epsUnit ^ m : ZCubicˣ) : ZCubic) := by
        rw [hval_zpow]; exact zpow_pos hE_pos (-m)
      have hfm := val_norm_factor ht ((epsUnit ^ m : ZCubicˣ) : ZCubic)
      have hS : (0 : ℝ) < 3 * t ^ 2 / 4 + 3 := by positivity
      have hnn : 0 ≤ re2 t ((epsUnit ^ m : ZCubicˣ) : ZCubic) ^ 2 +
          (3 * t ^ 2 / 4 + 3) * im2 t ((epsUnit ^ m : ZCubicˣ) : ZCubic) ^ 2 := by positivity
      rcases h3 with h3 | h3
      · exact h3
      · exfalso; rw [h3] at hfm; push_cast at hfm; nlinarith
    rw [norm_mul, hn, hnorm_zpow, mul_one]
  have hw_val : val t w = val t z * (val t epsInv) ^ (-k) := by
    rw [val_mul ht, hval_zpow]
  have hw_ge : 1 ≤ val t w := by
    rw [hw_val, zpow_neg, ← div_eq_mul_inv, one_le_div (zpow_pos hE_pos k)]
    rw [← Real.exp_log hv_pos, ← Real.rpow_intCast, Real.rpow_def_of_pos hE_pos]
    apply Real.exp_le_exp.mpr
    have := (le_div_iff₀ hlogE).mp hk_le
    linarith
  have hw_lt : val t w < val t epsInv := by
    rw [hw_val, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ (zpow_pos hE_pos k), mul_comm]
    rw [← Real.exp_log hv_pos, ← Real.rpow_intCast, ← Real.rpow_add_one hE_pos.ne',
        Real.rpow_def_of_pos hE_pos]
    apply Real.exp_lt_exp.mpr
    have := (div_lt_iff₀ hlogE).mp hk_lt
    linarith
  have hw_one : w = 1 := unit_in_fundamental_interval ht_lo ht_hi ht hw_norm hw_ge hw_lt
  refine ⟨-k, ?_⟩
  have hmul : w * ((epsUnit ^ (-k) : ZCubicˣ) : ZCubic) = z := by
    dsimp only [w]
    rw [mul_assoc]
    have : ((epsUnit ^ k : ZCubicˣ) : ZCubic) * ((epsUnit ^ (-k) : ZCubicˣ) : ZCubic) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [this, mul_one]
  rw [hw_one, one_mul] at hmul
  exact hmul.symm

/-! ### 3-adic Skolem lifting lemma on ZCubic -/

private lemma cube_lift {e : ℕ} (he : 1 ≤ e) (w : ZCubic) :
    ∃ w' : ZCubic,
      (1 + ((3 : ℤ) ^ e : ZCubic) * w) ^ 3 = 1 + ((3 : ℤ) ^ (e + 1) : ZCubic) * w' ∧
      w'.c2 % 3 = w.c2 % 3 := by
  let t : ZCubic := ((3 : ℤ) ^ e : ZCubic)
  have hpow : (1 + t * w) ^ 3 = 1 + (3 : ZCubic) * t * w + (3 : ZCubic) * t ^ 2 * w ^ 2 + t ^ 3 * w ^ 3 := by
    ring
  have h1 : (3 : ZCubic) * t = ((3 : ℤ) ^ (e + 1) : ZCubic) := by
    dsimp only [t]; push_cast; rw [pow_succ]; ring
  have h2 : (3 : ZCubic) * t ^ 2 = ((3 : ℤ) ^ (e + 1) : ZCubic) * ((3 : ℤ) ^ e : ZCubic) := by
    dsimp only [t]; push_cast; rw [pow_succ]; ring
  have h3 : t ^ 3 = ((3 : ℤ) ^ (e + 1) : ZCubic) * ((3 : ℤ) ^ (2 * e - 1) : ZCubic) := by
    dsimp only [t]
    rw [← Int.cast_pow, ← Int.cast_pow]
    have hnat' : ((3 : ℤ) ^ e) ^ 3 = (3 : ℤ) ^ (e + 1) * (3 : ℤ) ^ (2 * e - 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hnat', Int.cast_mul, Int.cast_pow, Int.cast_pow]
  let w' : ZCubic := w + ((3 : ℤ) ^ e : ZCubic) * w ^ 2 + ((3 : ℤ) ^ (2 * e - 1) : ZCubic) * w ^ 3
  refine ⟨w', ?_, ?_⟩
  · rw [hpow, h1, h2, h3]
    dsimp only [w']
    ring
  · have hdvd1 : (3 : ℤ) ∣ (3 : ℤ) ^ e := dvd_pow_self 3 (by omega)
    have hdvd2 : (3 : ℤ) ∣ (3 : ℤ) ^ (2 * e - 1) := dvd_pow_self 3 (by omega)
    obtain ⟨k1, hk1⟩ := hdvd1
    obtain ⟨k2, hk2⟩ := hdvd2
    have hc2 : w'.c2 = w.c2 + (3 : ℤ) ^ e * (w ^ 2).c2 + (3 : ℤ) ^ (2 * e - 1) * (w ^ 3).c2 := by
      dsimp only [w']
      rw [← Int.cast_pow, ← Int.cast_pow]
      simp only [add_c2, mul_c2, intCast_c0, intCast_c1, intCast_c2]
      ring
    rw [hc2, hk1, hk2]
    have hrew : w.c2 + 3 * k1 * (w ^ 2).c2 + 3 * k2 * (w ^ 3).c2 =
        w.c2 + 3 * (k1 * (w ^ 2).c2 + k2 * (w ^ 3).c2) := by ring
    rw [hrew, Int.add_mul_emod_self_left]

private lemma pow_coprime_lift {e : ℕ} (_he : 1 ≤ e) (w : ZCubic) (q : ℕ) :
    ∃ r : ZCubic,
      (1 + ((3 : ℤ) ^ e : ZCubic) * w) ^ q =
        1 + ((3 : ℤ) ^ e : ZCubic) * ((q : ZCubic) * w + ((3 : ℤ) ^ e : ZCubic) * r) := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨r, hr⟩ := ih
    let t : ZCubic := ((3 : ℤ) ^ e : ZCubic)
    refine ⟨r + (q : ZCubic) * w ^ 2 + t * r * w, ?_⟩
    rw [pow_succ, hr]
    push_cast
    dsimp only [t]
    ring

private lemma pow_three_pow_lift (d : ZCubic) (k : ℕ) :
    ∃ w : ZCubic,
      (1 + (3 : ZCubic) * d) ^ (3 ^ k) = 1 + ((3 : ℤ) ^ (k + 1) : ZCubic) * w ∧
      w.c2 % 3 = d.c2 % 3 := by
  induction k with
  | zero =>
    exact ⟨d, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, hmod⟩ := ih
    rw [pow_succ, pow_mul, hw]
    obtain ⟨w', hw', hmod'⟩ := cube_lift (by omega : 1 ≤ k + 1) w
    exact ⟨w', hw', hmod'.trans hmod⟩

private lemma pow_pos_c2_ne_zero (d : ZCubic) (hd : d.c2 % 3 ≠ 0) {m : ℕ} (hm : 0 < m) :
    ((1 + (3 : ZCubic) * d) ^ m).c2 ≠ 0 := by
  have hfact : ∃ k q : ℕ, m = 3 ^ k * q ∧ q % 3 ≠ 0 := by
    induction m using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h3 : n % 3 = 0
      · have hn3 : 0 < n / 3 := by omega
        have hlt : n / 3 < n := by omega
        obtain ⟨k, q, hq, hq3⟩ := ih (n / 3) hlt hn3
        refine ⟨k + 1, q, ?_, hq3⟩
        rw [pow_succ', mul_assoc, ← hq]
        omega
      · exact ⟨0, n, by simp, h3⟩
  obtain ⟨k, q, rfl, hq3⟩ := hfact
  rw [pow_mul]
  obtain ⟨w, hw, hmod⟩ := pow_three_pow_lift d k
  rw [hw]
  obtain ⟨r, hr⟩ := pow_coprime_lift (by omega : 1 ≤ k + 1) w q
  rw [hr]
  have hc2 : (1 + ((3 : ℤ) ^ (k + 1) : ZCubic) * ((q : ZCubic) * w + ((3 : ℤ) ^ (k + 1) : ZCubic) * r)).c2 =
      (3 : ℤ) ^ (k + 1) * ((q : ℤ) * w.c2 + (3 : ℤ) ^ (k + 1) * r.c2) := by
    have hqcast : (q : ZCubic) = ((q : ℤ) : ZCubic) := by simp
    rw [hqcast, ← Int.cast_pow]
    simp only [add_c2, one_c2, mul_c2, intCast_c0, intCast_c1, intCast_c2]
    ring
  rw [hc2]
  intro h0
  have h3pow_ne : (3 : ℤ) ^ (k + 1) ≠ 0 := by positivity
  have hinner : (q : ℤ) * w.c2 + (3 : ℤ) ^ (k + 1) * r.c2 = 0 :=
    (mul_eq_zero.mp h0).resolve_left h3pow_ne
  have hdvd3 : (3 : ℤ) ∣ (3 : ℤ) ^ (k + 1) := dvd_pow_self 3 (by omega)
  obtain ⟨t, ht⟩ := hdvd3
  have hmod0 : ((q : ℤ) * w.c2) % 3 = 0 := by
    rw [ht] at hinner
    have : (q : ℤ) * w.c2 = 3 * (-(t * r.c2)) := by linarith
    rw [this]
    omega
  have hq_mod : (q : ℤ) % 3 ≠ 0 := by omega
  have hw_mod : w.c2 % 3 ≠ 0 := by omega
  have hmul_mod : ((q : ℤ) * w.c2) % 3 = (((q : ℤ) % 3) * (w.c2 % 3)) % 3 := Int.mul_emod _ _ _
  rw [hmul_mod] at hmod0
  have h1 : (q : ℤ) % 3 = 1 ∨ (q : ℤ) % 3 = 2 := by omega
  have h2 : w.c2 % 3 = 1 ∨ w.c2 % 3 = 2 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hmod0 <;> norm_num at hmod0

private lemma eps_zpow_c2_eq_zero {n : ℤ} (hc2 : ((epsUnit ^ n : ZCubicˣ) : ZCubic).c2 = 0) :
    n = 0 := by
  have heps3 : eps ^ 3 = 1 + (3 : ZCubic) * ⟨8, -11, -5⟩ := by decide
  have hepsInv3 : epsInv ^ 3 = 1 + (3 : ZCubic) * ⟨2392, 425, 713⟩ := by decide
  -- Check n % 3 = 0 first
  have h3dvd : 3 ∣ n := by
    let q := n / 3
    let r := n % 3
    have hnr : n = 3 * q + r := by omega
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    -- Compute (epsUnit ^ (3*q)) mod 3 = (1, 0, 0)
    have hmod3_pow : ∀ (x : ZCubic) (m : ℕ),
        x.c0 % 3 = 1 → x.c1 % 3 = 0 → x.c2 % 3 = 0 →
        (x ^ m).c0 % 3 = 1 ∧ (x ^ m).c1 % 3 = 0 ∧ (x ^ m).c2 % 3 = 0 := by
      intro x m h0 h1 h2
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        obtain ⟨ih0, ih1, ih2⟩ := ih
        set y := x ^ m
        have hy0 : y.c0 = 3 * (y.c0 / 3) + 1 := by omega
        have hy1 : y.c1 = 3 * (y.c1 / 3) := by omega
        have hy2 : y.c2 = 3 * (y.c2 / 3) := by omega
        have hx0 : x.c0 = 3 * (x.c0 / 3) + 1 := by omega
        have hx1 : x.c1 = 3 * (x.c1 / 3) := by omega
        have hx2 : x.c2 = 3 * (x.c2 / 3) := by omega
        refine ⟨?_, ?_, ?_⟩
        · simp only [mul_c0]
          rw [hy0, hy1, hy2, hx0, hx1, hx2]
          have : (3 * (y.c0 / 3) + 1) * (3 * (x.c0 / 3) + 1) +
              2 * (3 * (y.c1 / 3) * (3 * (x.c2 / 3)) + 3 * (y.c2 / 3) * (3 * (x.c1 / 3))) =
              1 + 3 * (3 * (y.c0 / 3) * (x.c0 / 3) + y.c0 / 3 + x.c0 / 3 +
                6 * (y.c1 / 3) * (x.c2 / 3) + 6 * (y.c2 / 3) * (x.c1 / 3)) := by ring
          rw [this, Int.add_mul_emod_self_left]
          norm_num
        · simp only [mul_c1]
          rw [hy0, hy1, hy2, hx0, hx1, hx2]
          have : (3 * (y.c0 / 3) + 1) * (3 * (x.c1 / 3)) +
              3 * (y.c1 / 3) * (3 * (x.c0 / 3) + 1) -
              3 * (3 * (y.c1 / 3) * (3 * (x.c2 / 3)) + 3 * (y.c2 / 3) * (3 * (x.c1 / 3))) +
              2 * (3 * (y.c2 / 3)) * (3 * (x.c2 / 3)) =
              3 * ((3 * (y.c0 / 3) + 1) * (x.c1 / 3) + (y.c1 / 3) * (3 * (x.c0 / 3) + 1) -
                9 * (y.c1 / 3) * (x.c2 / 3) - 9 * (y.c2 / 3) * (x.c1 / 3) +
                6 * (y.c2 / 3) * (x.c2 / 3)) := by ring
          rw [this]; omega
        · simp only [mul_c2]
          rw [hy0, hy1, hy2, hx0, hx1, hx2]
          have : (3 * (y.c0 / 3) + 1) * (3 * (x.c2 / 3)) +
              3 * (y.c1 / 3) * (3 * (x.c1 / 3)) +
              3 * (y.c2 / 3) * (3 * (x.c0 / 3) + 1) -
              3 * (3 * (y.c2 / 3)) * (3 * (x.c2 / 3)) =
              3 * ((3 * (y.c0 / 3) + 1) * (x.c2 / 3) + 3 * (y.c1 / 3) * (x.c1 / 3) +
                (y.c2 / 3) * (3 * (x.c0 / 3) + 1) - 9 * (y.c2 / 3) * (x.c2 / 3)) := by ring
          rw [this]; omega
    have h3q : (((epsUnit ^ (3 * q) : ZCubicˣ) : ZCubic).c0 % 3 = 1) ∧
               (((epsUnit ^ (3 * q) : ZCubicˣ) : ZCubic).c1 % 3 = 0) ∧
               (((epsUnit ^ (3 * q) : ZCubicˣ) : ZCubic).c2 % 3 = 0) := by
      cases q with
      | ofNat m =>
        have heq : ((epsUnit ^ (3 * Int.ofNat m) : ZCubicˣ) : ZCubic) = (eps ^ 3) ^ m := by
          rw [← pow_mul]
          have : (3 * Int.ofNat m) = ((3 * m : ℕ) : ℤ) := by push_cast; rfl
          rw [this, zpow_natCast]
          rfl
        rw [heq]
        exact hmod3_pow (eps ^ 3) m (by decide) (by decide) (by decide)
      | negSucc m =>
        have heq : ((epsUnit ^ (3 * Int.negSucc m) : ZCubicˣ) : ZCubic) = (epsInv ^ 3) ^ (m + 1) := by
          have h1 : 3 * Int.negSucc m = -((3 * (m + 1) : ℕ) : ℤ) := by omega
          rw [h1, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
          change epsInv ^ (3 * (m + 1)) = (epsInv ^ 3) ^ (m + 1)
          rw [pow_mul]
        rw [heq]
        exact hmod3_pow (epsInv ^ 3) (m + 1) (by decide) (by decide) (by decide)
    rcases hr_cases with hr0 | hr1 | hr2
    · exact ⟨q, by omega⟩
    · exfalso
      have hmul : ((epsUnit ^ n : ZCubicˣ) : ZCubic) =
          ((epsUnit ^ (3 * q) : ZCubicˣ) : ZCubic) * eps := by
        rw [hnr, hr1, zpow_add, zpow_one]; rfl
      rw [hmul, mul_c2] at hc2
      obtain ⟨h0, h1, h2⟩ := h3q
      have he0 : eps.c0 = 1 := rfl
      have he1 : eps.c1 = -1 := rfl
      have he2 : eps.c2 = -1 := rfl
      rw [he0, he1, he2] at hc2
      omega
    · exfalso
      have hmul : ((epsUnit ^ n : ZCubicˣ) : ZCubic) =
          ((epsUnit ^ (3 * q) : ZCubicˣ) : ZCubic) * (eps ^ 2) := by
        rw [hnr, hr2, zpow_add]
        have : ((epsUnit ^ (2 : ℤ) : ZCubicˣ) : ZCubic) = eps ^ 2 := rfl
        rw [Units.val_mul, this]
      rw [hmul, mul_c2] at hc2
      obtain ⟨h0, h1, h2⟩ := h3q
      have he0 : (eps ^ 2).c0 = 5 := by decide
      have he1 : (eps ^ 2).c1 = -6 := by decide
      have he2 : (eps ^ 2).c2 = -4 := by decide
      rw [he0, he1, he2] at hc2
      omega
  obtain ⟨m, rfl⟩ := h3dvd
  cases m with
  | ofNat k =>
    by_cases hk : k = 0
    · simp [hk]
    · exfalso
      have heq : ((epsUnit ^ (3 * Int.ofNat k) : ZCubicˣ) : ZCubic) = (eps ^ 3) ^ k := by
        have : 3 * Int.ofNat k = ((3 * k : ℕ) : ℤ) := by push_cast; rfl
        rw [this, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul]
        rfl
      rw [heq, heps3] at hc2
      exact pow_pos_c2_ne_zero ⟨8, -11, -5⟩ (by decide) (Nat.pos_of_ne_zero hk) hc2
  | negSucc k =>
    exfalso
    have heq : ((epsUnit ^ (3 * Int.negSucc k) : ZCubicˣ) : ZCubic) = (epsInv ^ 3) ^ (k + 1) := by
      have h1 : 3 * Int.negSucc k = -((3 * (k + 1) : ℕ) : ℤ) := by omega
      rw [h1, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
      change epsInv ^ (3 * (k + 1)) = (epsInv ^ 3) ^ (k + 1)
      rw [pow_mul]
    rw [heq, hepsInv3] at hc2
    exact pow_pos_c2_ne_zero ⟨2392, 425, 713⟩ (by decide) (Nat.succ_pos k) hc2

end ZCubic

theorem no_nontrivial_p3 {x y : ℤ} (heq : x ^ 2 - 2 = y ^ 3) (hy : 7 ≤ y) (hodd_y : Odd y) :
    False := by
  obtain ⟨r, hr1, hr2, a, b, hfact, hnorm⟩ :=
    zsqrt2_factorization Nat.prime_three (by decide) heq hy hodd_y
  have hr : r = 1 := by omega
  subst hr
  have him : a ^ 3 + 3 * a ^ 2 * b + 6 * a * b ^ 2 + 2 * b ^ 3 = 1 := by
    rcases hfact with h | h <;> {
      have hi := congrArg Zsqrtd.im h
      simp only [fundUnit, pow_succ, pow_zero, one_mul,
        Zsqrtd.im_mul, Zsqrtd.re_mul] at hi
      linarith
    }
  let u : ℤ := a + b
  let v : ℤ := b
  have hthue : u ^ 3 + 3 * u * v ^ 2 - 2 * v ^ 3 = 1 := by
    dsimp only [u, v]
    linarith
  have hnorm_z : ZCubic.norm ⟨u, -v, 0⟩ = 1 := by
    rw [ZCubic.norm_linear]
    exact hthue
  obtain ⟨n, hn⟩ := ZCubic.norm_one_eq_zpow_eps hnorm_z
  have hc2 : ((ZCubic.epsUnit ^ n : ZCubicˣ) : ZCubic).c2 = 0 := by
    rw [← hn]
  have hn0 : n = 0 := ZCubic.eps_zpow_c2_eq_zero hc2
  rw [hn0, zpow_zero, Units.val_one] at hn
  have hu1 : u = 1 := congrArg ZCubic.c0 hn
  have hv0 : v = 0 := by
    have := congrArg ZCubic.c1 hn
    simp at this
    omega
  have ha1 : a = 1 := by dsimp [u, v] at hu1 hv0; omega
  have hb0 : b = 0 := hv0
  rw [ha1, hb0] at hnorm
  omega

end Case3

end LebesgueNagellOddPrime
