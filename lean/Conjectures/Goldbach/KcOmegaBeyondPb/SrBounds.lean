import Mathlib

/-!
# Elementary Poisson/factorial ratios for `Sr`

Provides standalone definitions `tS`, `Sr` (matching `KcSieve.Sr`) and uniform single-term,
lower-tail, upper-tail, and subcritical-ratio bounds for
`Sr P L2 r = ∑_{h=0}^r w_h P^{-h} L2^{r-h} / (r-h)!`.
-/

namespace KcBeyondPb

noncomputable section

open Finset Real Filter
open scoped BigOperators Classical

/-! ### 0. Standalone definitions of `tS` and `Sr` -/

def tS (P : ℕ) (L2 : ℝ) (m h : ℕ) : ℝ :=
  (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) * ((P : ℝ) ^ h)⁻¹ *
    L2 ^ (m - h) / ((Nat.factorial (m - h) : ℝ))

def Sr (P : ℕ) (L2 : ℝ) (r : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (r + 1), (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) * ((P : ℝ) ^ h)⁻¹ *
    L2 ^ (r - h) / ((Nat.factorial (r - h) : ℝ))

lemma Sr_eq (P : ℕ) (L2 : ℝ) (m : ℕ) : Sr P L2 m = ∑ h ∈ Finset.range (m + 1), tS P L2 m h := rfl

lemma g_ge_one (P : ℕ) (hP : 3 ≤ P) : (1 : ℝ) ≤ ((P : ℝ) - 1) / ((P : ℝ) - 2) := by
  have h3 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  rw [le_div_iff₀ (by linarith)]; linarith

lemma tS_nonneg (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (m h : ℕ) : 0 ≤ tS P L2 m h := by
  unfold tS
  have hg := g_ge_one P hP
  have hw : (0 : ℝ) ≤ (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) := by
    split_ifs <;> linarith
  positivity

lemma Sr_nonneg (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (r : ℕ) : 0 ≤ Sr P L2 r := by
  rw [Sr_eq]
  exact Finset.sum_nonneg (fun h _ => tS_nonneg P hP L2 hL2 r h)

lemma Sr_succ (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (m : ℕ) :
    Sr P L2 m ≤ (P : ℝ) * Sr P L2 (m + 1) := by
  have hg := g_ge_one P hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  rw [Sr_eq, Sr_eq, Finset.sum_range_succ' _ (m + 1)]
  have h0 : 0 ≤ tS P L2 (m + 1) 0 := tS_nonneg P hP L2 hL2 _ _
  have hterm : ∀ h ∈ Finset.range (m + 1), tS P L2 m h ≤ (P : ℝ) * tS P L2 (m + 1) (h + 1) := by
    intro h _
    unfold tS
    rw [if_neg (Nat.succ_ne_zero h), Nat.add_sub_add_right]
    have hw : (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) ≤ ((P : ℝ) - 1) / ((P : ℝ) - 2) := by
      split_ifs <;> linarith
    have hrest : (0 : ℝ) ≤ ((P : ℝ) ^ h)⁻¹ * L2 ^ (m - h) / ((Nat.factorial (m - h) : ℝ)) := by positivity
    calc (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) * ((P : ℝ) ^ h)⁻¹ * L2 ^ (m - h) /
          ((Nat.factorial (m - h) : ℝ))
        = (if h = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) *
            (((P : ℝ) ^ h)⁻¹ * L2 ^ (m - h) / ((Nat.factorial (m - h) : ℝ))) := by ring
      _ ≤ ((P : ℝ) - 1) / ((P : ℝ) - 2) * (((P : ℝ) ^ h)⁻¹ * L2 ^ (m - h) / ((Nat.factorial (m - h) : ℝ))) :=
          mul_le_mul_of_nonneg_right hw hrest
      _ = (P : ℝ) * (((P : ℝ) - 1) / ((P : ℝ) - 2) * ((P : ℝ) ^ (h + 1))⁻¹ * L2 ^ (m - h) /
            ((Nat.factorial (m - h) : ℝ))) := by rw [pow_succ]; field_simp
  calc ∑ h ∈ Finset.range (m + 1), tS P L2 m h
      ≤ ∑ h ∈ Finset.range (m + 1), (P : ℝ) * tS P L2 (m + 1) (h + 1) := Finset.sum_le_sum hterm
    _ = (P : ℝ) * ∑ h ∈ Finset.range (m + 1), tS P L2 (m + 1) (h + 1) := by rw [Finset.mul_sum]
    _ ≤ (P : ℝ) * (∑ h ∈ Finset.range (m + 1), tS P L2 (m + 1) (h + 1) + tS P L2 (m + 1) 0) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0) hPpos.le

lemma Sr_shift (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (i m : ℕ) :
    Sr P L2 m ≤ (P : ℝ) ^ i * Sr P L2 (m + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := Sr_succ P hP L2 hL2 (m + i)
    calc Sr P L2 m ≤ (P : ℝ) ^ i * Sr P L2 (m + i) := ih
      _ ≤ (P : ℝ) ^ i * ((P : ℝ) * Sr P L2 (m + i + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (P : ℝ) ^ (i + 1) * Sr P L2 (m + (i + 1)) := by rw [pow_succ, Nat.add_assoc]; ring

lemma Sr_ge (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (r : ℕ) :
    ((P : ℝ) ^ r)⁻¹ ≤ Sr P L2 r := by
  have hg := g_ge_one P hP
  have h1 : tS P L2 r r ≤ Sr P L2 r := by
    rw [Sr_eq]
    exact Finset.single_le_sum (fun h _ => tS_nonneg P hP L2 hL2 r h)
      (Finset.mem_range.mpr (Nat.lt_succ_self r))
  have h2 : ((P : ℝ) ^ r)⁻¹ ≤ tS P L2 r r := by
    unfold tS
    rw [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    have hw : (1 : ℝ) ≤ (if r = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) := by
      split_ifs <;> linarith
    calc ((P : ℝ) ^ r)⁻¹ = 1 * ((P : ℝ) ^ r)⁻¹ := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)
  exact h2.trans h1

lemma sum_h (P : ℕ) (hP : 3 ≤ P) (L2 : ℝ) (hL2 : 0 ≤ L2) (r i : ℕ) :
    ∑ h ∈ Finset.range (r + 2), (if h + i ≤ r then tS P L2 (r - i) h else 0) ≤
      (P : ℝ) ^ i * Sr P L2 r := by
  by_cases hi : i ≤ r
  · rw [← Finset.sum_filter]
    have hset : (Finset.range (r + 2)).filter (fun h => h + i ≤ r) = Finset.range (r - i + 1) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hset, ← Sr_eq]
    have h1 := Sr_shift P hP L2 hL2 i (r - i)
    rwa [Nat.sub_add_cancel hi] at h1
  · have hz : ∀ h ∈ Finset.range (r + 2), (if h + i ≤ r then tS P L2 (r - i) h else 0) = 0 := by
      intro h _; rw [if_neg (by omega)]
    rw [Finset.sum_eq_zero hz]
    have := Sr_nonneg P hP L2 hL2 r; positivity

/-! ### 1. Monotonicity and geometric decay of `lam^j / j!` -/

lemma pow_div_fac_step_up {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    lam ^ m / (m.factorial : ℝ) = ((m + 1 : ℝ) / lam) * (lam ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hlam.ne', hfac, hm1]

lemma pow_div_fac_step_down {lam : ℝ} (m : ℕ) :
    lam ^ (m + 1) / ((m + 1).factorial : ℝ) = (lam / (m + 1 : ℝ)) * (lam ^ m / (m.factorial : ℝ)) := by
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hfac, hm1]

lemma pow_div_fac_le_of_le {lam : ℝ} (hlam : 0 < lam) {a b : ℕ} (hab : a ≤ b) (hb : (b : ℝ) ≤ lam) :
    lam ^ a / (a.factorial : ℝ) ≤ lam ^ b / (b.factorial : ℝ) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : (b : ℝ) ≤ lam := by push_cast at hb; linarith
      have hstep : lam ^ b / (b.factorial : ℝ) ≤ lam ^ (b + 1) / ((b + 1).factorial : ℝ) := by
        rw [pow_div_fac_step_up hlam b]
        have hrat : ((b : ℝ) + 1) / lam ≤ 1 := (div_le_one hlam).mpr (by exact_mod_cast hb)
        exact mul_le_of_le_one_left (by positivity) hrat
      exact (ih hab' hb').trans hstep

lemma pow_div_fac_le_of_ge {lam : ℝ} (hlam : 0 < lam) {a b : ℕ} (hab : a ≤ b) (ha : lam ≤ (a : ℝ) + 1) :
    lam ^ b / (b.factorial : ℝ) ≤ lam ^ a / (a.factorial : ℝ) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hstep : lam ^ (b + 1) / ((b + 1).factorial : ℝ) ≤ lam ^ b / (b.factorial : ℝ) := by
        rw [pow_div_fac_step_down b]
        have hba : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab'
        have hrat : lam / ((b : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        exact mul_le_of_le_one_left (by positivity) hrat
      exact hstep.trans (ih hab')

lemma pow_div_fac_le_floor_min {lam : ℝ} (hlam : 0 < lam) {r j : ℕ} (hj : j ≤ r) :
    lam ^ j / (j.factorial : ℝ) ≤ lam ^ (min r ⌊lam⌋₊) / ((min r ⌊lam⌋₊).factorial : ℝ) := by
  set m := min r ⌊lam⌋₊
  rcases le_total j m with hjm | hmj
  · refine pow_div_fac_le_of_le hlam hjm ?_
    exact (Nat.cast_le.mpr (min_le_right r ⌊lam⌋₊)).trans (Nat.floor_le hlam.le)
  · rcases le_total r ⌊lam⌋₊ with hrfl | hflr
    · have hmr : m = r := min_eq_left hrfl
      have hjm_eq : j = m := by omega
      rw [hjm_eq]
    · refine pow_div_fac_le_of_ge hlam hmj ?_
      rw [show m = ⌊lam⌋₊ from min_eq_right hflr]
      exact (Nat.lt_floor_add_one lam).le

lemma pow_div_fac_lower_decay {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q)
    {a c : ℕ} (hac : a ≤ c) (hcq : (c : ℝ) ≤ q * lam) :
    lam ^ a / (a.factorial : ℝ) ≤ q ^ (c - a) * (lam ^ c / (c.factorial : ℝ)) := by
  induction c with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ c ih =>
    rcases eq_or_lt_of_le hac with rfl | hlt
    · simp
    · have hac' : a ≤ c := Nat.lt_succ_iff.mp hlt
      have hcq' : (c : ℝ) ≤ q * lam := by push_cast at hcq; linarith
      have hstep : lam ^ c / (c.factorial : ℝ) ≤ q * (lam ^ (c + 1) / ((c + 1).factorial : ℝ)) := by
        rw [pow_div_fac_step_up hlam c]
        have hrat : ((c : ℝ) + 1) / lam ≤ q := (div_le_iff₀ hlam).mpr (by exact_mod_cast hcq)
        exact mul_le_mul_of_nonneg_right hrat (by positivity)
      have hsub : c + 1 - a = (c - a) + 1 := by omega
      rw [hsub, pow_succ]
      calc lam ^ a / (a.factorial : ℝ)
          ≤ q ^ (c - a) * (lam ^ c / (c.factorial : ℝ)) := ih hac' hcq'
        _ ≤ q ^ (c - a) * (q * (lam ^ (c + 1) / ((c + 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hq0 _)
        _ = q ^ (c - a) * q * (lam ^ (c + 1) / ((c + 1).factorial : ℝ)) := by ring

lemma pow_div_fac_upper_decay {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q)
    {c b : ℕ} (hcb : c ≤ b) (hcq : lam ≤ q * ((c : ℝ) + 1)) :
    lam ^ b / (b.factorial : ℝ) ≤ q ^ (b - c) * (lam ^ c / (c.factorial : ℝ)) := by
  induction b with
  | zero =>
    have hc0 : c = 0 := by omega
    subst hc0; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hcb with rfl | hlt
    · simp
    · have hcb' : c ≤ b := Nat.lt_succ_iff.mp hlt
      have hstep : lam ^ (b + 1) / ((b + 1).factorial : ℝ) ≤ q * (lam ^ b / (b.factorial : ℝ)) := by
        rw [pow_div_fac_step_down b]
        have hbc : (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast hcb'
        have hrat : lam / ((b : ℝ) + 1) ≤ q := by
          rw [div_le_iff₀ (by positivity)]
          exact hcq.trans (mul_le_mul_of_nonneg_left (by linarith) hq0)
        exact mul_le_mul_of_nonneg_right hrat (by positivity)
      have hsub : b + 1 - c = (b - c) + 1 := by omega
      rw [hsub, pow_succ]
      calc lam ^ (b + 1) / ((b + 1).factorial : ℝ)
          ≤ q * (lam ^ b / (b.factorial : ℝ)) := hstep
        _ ≤ q * (q ^ (b - c) * (lam ^ c / (c.factorial : ℝ))) := mul_le_mul_of_nonneg_left (ih hcb') hq0
        _ = q ^ (b - c) * q * (lam ^ c / (c.factorial : ℝ)) := by ring

lemma pow_div_fac_lower_ge {lam q : ℝ} (hlam : 0 < lam) (hq0 : 0 ≤ q)
    {a b : ℕ} (hab : a ≤ b) (haq : q * lam ≤ (a : ℝ) + 1) :
    q ^ (b - a) * (lam ^ b / (b.factorial : ℝ)) ≤ lam ^ a / (a.factorial : ℝ) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hstep : q * (lam ^ (b + 1) / ((b + 1).factorial : ℝ)) ≤ lam ^ b / (b.factorial : ℝ) := by
        rw [pow_div_fac_step_up hlam b]
        have hba : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab'
        have hrat : q ≤ ((b : ℝ) + 1) / lam := (le_div_iff₀ hlam).mpr (by linarith)
        exact mul_le_mul_of_nonneg_right hrat (by positivity)
      have hsub : b + 1 - a = (b - a) + 1 := by omega
      rw [hsub, pow_succ]
      calc q ^ (b - a) * q * (lam ^ (b + 1) / ((b + 1).factorial : ℝ))
          = q ^ (b - a) * (q * (lam ^ (b + 1) / ((b + 1).factorial : ℝ))) := by ring
        _ ≤ q ^ (b - a) * (lam ^ b / (b.factorial : ℝ)) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hq0 _)
        _ ≤ lam ^ a / (a.factorial : ℝ) := ih hab'

/-! ### 2. Relating `Sr P L2 r` to `((P : ℝ)^r)⁻¹ * ((P * L2)^j / j!)` -/

lemma Sr_ge_term_j (P : ℕ) (hP : 3 ≤ P) {L2 : ℝ} (hL2 : 0 ≤ L2) {r j : ℕ} (hj : j ≤ r) :
    ((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ j / (j.factorial : ℝ) ≤ Sr P L2 r := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hg := g_ge_one P hP
  have h1 : tS P L2 r (r - j) ≤ Sr P L2 r := by
    rw [Sr_eq]
    exact Finset.single_le_sum (fun h _ => tS_nonneg P hP L2 hL2 r h)
      (Finset.mem_range.mpr (by omega))
  refine le_trans ?_ h1
  unfold tS
  rw [Nat.sub_sub_self hj]
  have hw : (1 : ℝ) ≤ (if r - j = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) := by
    split_ifs <;> linarith
  have hpow : ((P : ℝ) ^ (r - j))⁻¹ * L2 ^ j = ((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ j := by
    rw [mul_pow]
    have hPr : (P : ℝ) ^ r = (P : ℝ) ^ (r - j) * (P : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [hPr]; field_simp [hPpos.ne']
  have hnn : 0 ≤ ((P : ℝ) ^ (r - j))⁻¹ * L2 ^ j / (j.factorial : ℝ) := by positivity
  calc ((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ j / (j.factorial : ℝ)
      = 1 * (((P : ℝ) ^ (r - j))⁻¹ * L2 ^ j / (j.factorial : ℝ)) := by rw [one_mul, hpow]
    _ ≤ (if r - j = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) *
          (((P : ℝ) ^ (r - j))⁻¹ * L2 ^ j / (j.factorial : ℝ)) := mul_le_mul_of_nonneg_right hw hnn
    _ = _ := by ring

lemma Sr_ge_sum_j (P : ℕ) (hP : 3 ≤ P) {L2 : ℝ} (hL2 : 0 ≤ L2) (r : ℕ) (S : Finset ℕ)
    (hS : ∀ j ∈ S, j ≤ r) :
    ∑ j ∈ S, ((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ j / (j.factorial : ℝ) ≤ Sr P L2 r := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hg := g_ge_one P hP
  have hrew : ∑ j ∈ S, ((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ j / (j.factorial : ℝ) =
      ∑ j ∈ S, ((P : ℝ) ^ (r - j))⁻¹ * L2 ^ j / (j.factorial : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr := hS j hj
    have hPr : (P : ℝ) ^ r = (P : ℝ) ^ (r - j) * (P : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hjr]
    rw [mul_pow, hPr]; field_simp [hPpos.ne']
  rw [hrew, Sr_eq]
  calc ∑ j ∈ S, ((P : ℝ) ^ (r - j))⁻¹ * L2 ^ j / (j.factorial : ℝ)
      ≤ ∑ j ∈ S, tS P L2 r (r - j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjr := hS j hj
        unfold tS; rw [Nat.sub_sub_self hjr]
        have hw : (1 : ℝ) ≤ (if r - j = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) := by
          split_ifs <;> linarith
        have hnn : 0 ≤ ((P : ℝ) ^ (r - j))⁻¹ * L2 ^ j / (j.factorial : ℝ) := by positivity
        calc ((P : ℝ) ^ (r - j))⁻¹ * L2 ^ j / (j.factorial : ℝ)
            = 1 * (((P : ℝ) ^ (r - j))⁻¹ * L2 ^ j / (j.factorial : ℝ)) := (one_mul _).symm
          _ ≤ (if r - j = 0 then 1 else ((P : ℝ) - 1) / ((P : ℝ) - 2)) *
                (((P : ℝ) ^ (r - j))⁻¹ * L2 ^ j / (j.factorial : ℝ)) := mul_le_mul_of_nonneg_right hw hnn
          _ = _ := by ring
    _ = ∑ h ∈ S.image (fun j => r - j), tS P L2 r h := by
        symm; refine Finset.sum_image fun a ha b hb hab => ?_
        have := hS a ha; have := hS b hb; omega
    _ ≤ ∑ h ∈ Finset.range (r + 1), tS P L2 r h := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => tS_nonneg P hP L2 hL2 r h)
        intro h hh; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
        exact Finset.mem_range.mpr (by omega)

lemma single_term_le_Sr (P : ℕ) (hP : 3 ≤ P) {η₀ : ℝ} (hη₀ : 0 < η₀) (hη14 : η₀ ≤ 1 / 4) :
    ∃ L2₀ : ℝ, 4 ≤ L2₀ ∧ ∀ L2 : ℝ, L2₀ ≤ L2 →
      ∀ r : ℕ, ((P : ℝ) - η₀) * L2 ≤ (r : ℝ) →
        ∀ j : ℕ, j ≤ r →
          ((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ j / (j.factorial : ℝ) ≤
            (4 * η₀ / (P : ℝ)) * Sr P L2 r := by
  have hP3 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  set H : ℕ := Nat.ceil ((P : ℝ) / η₀)
  set q : ℝ := 1 - 2 * η₀ / (P : ℝ)
  have hq0 : 0 ≤ q := by
    dsimp only [q]; rw [sub_nonneg, div_le_one hPpos]; linarith
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    have hpos : 0 < 2 * η₀ / (P : ℝ) := by positivity
    linarith
  have hqH : q ^ (H + 1) ≤ 1 / 2 := by
    have h1 : q ≤ Real.exp (-(2 * η₀ / (P : ℝ))) := by
      have := Real.add_one_le_exp (-(2 * η₀ / (P : ℝ))); dsimp only [q]; linarith
    have h2 : q ^ (H + 1) ≤ Real.exp (-(((H + 1 : ℕ) : ℝ) * (2 * η₀ / (P : ℝ)))) := by
      calc q ^ (H + 1) ≤ (Real.exp (-(2 * η₀ / (P : ℝ)))) ^ (H + 1) := pow_le_pow_left₀ hq0 h1 _
        _ = Real.exp (((H + 1 : ℕ) : ℝ) * (-(2 * η₀ / (P : ℝ)))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(((H + 1 : ℕ) : ℝ) * (2 * η₀ / (P : ℝ)))) := by congr 1; ring
    have hH2 : (2 : ℝ) ≤ ((H + 1 : ℕ) : ℝ) * (2 * η₀ / (P : ℝ)) := by
      have hceil : (P : ℝ) / η₀ ≤ (H : ℝ) := Nat.le_ceil _
      have h1' : (P : ℝ) / η₀ ≤ ((H + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2' := mul_le_mul_of_nonneg_right h1' (show 0 ≤ 2 * η₀ / (P : ℝ) by positivity)
      have he : ((P : ℝ) / η₀) * (2 * η₀ / (P : ℝ)) = 2 := by field_simp
      linarith
    have he2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hesq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h4 : (2 : ℝ) ≤ Real.exp 2 := by nlinarith
      exact (inv_anti₀ (by norm_num) h4).trans_eq (by norm_num)
    exact h2.trans ((Real.exp_le_exp.mpr (by linarith)).trans he2)
  have hgeom : (P : ℝ) / (4 * η₀) ≤ ∑ t ∈ Finset.range (H + 1), q ^ t := by
    rw [geom_sum_eq hq_lt1.ne]
    have h1mq : 1 - q = 2 * η₀ / (P : ℝ) := by dsimp only [q]; ring
    have hrew : (q ^ (H + 1) - 1) / (q - 1) = (1 - q ^ (H + 1)) / (2 * η₀ / (P : ℝ)) := by
      have hne : q - 1 ≠ 0 := by linarith
      have hne2 : 2 * η₀ / (P : ℝ) ≠ 0 := by positivity
      rw [show q - 1 = -(2 * η₀ / (P : ℝ)) by linarith, div_neg, ← neg_div, neg_sub]
    rw [hrew]
    have hnum : (1 / 2 : ℝ) ≤ 1 - q ^ (H + 1) := by linarith
    calc (P : ℝ) / (4 * η₀) = (1 / 2) / (2 * η₀ / (P : ℝ)) := by field_simp; ring
      _ ≤ (1 - q ^ (H + 1)) / (2 * η₀ / (P : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
  set L2₀ : ℝ := max 4 (((H : ℝ) + 2) / η₀)
  refine ⟨L2₀, le_max_left _ _, fun L2 hL2 r hr j hj => ?_⟩
  have hL2_4 : 4 ≤ L2 := le_trans (le_max_left _ _) hL2
  have hL2_H : ((H : ℝ) + 2) / η₀ ≤ L2 := le_trans (le_max_right _ _) hL2
  have hηL2 : (H : ℝ) + 2 ≤ η₀ * L2 := by
    have := (div_le_iff₀ hη₀).mp hL2_H; linarith
  set lam : ℝ := (P : ℝ) * L2
  have hlam : 0 < lam := by positivity
  set m : ℕ := min r ⌊lam⌋₊
  have hm_ge : ((P : ℝ) - η₀) * L2 - 1 ≤ (m : ℝ) := by
    dsimp only [m]
    rcases le_total r ⌊lam⌋₊ with h1 | h1
    · rw [min_eq_left h1]; linarith
    · rw [min_eq_right h1]
      have hfl := Nat.sub_one_lt_floor lam
      have hnn : 0 ≤ η₀ * L2 := by positivity
      dsimp only [lam] at hfl; linarith
  have hHm : H ≤ m := by
    have h1 : (H : ℝ) ≤ (m : ℝ) := by
      have : (0 : ℝ) ≤ ((P : ℝ) - 2 * η₀) * L2 := by nlinarith
      linarith
    exact_mod_cast h1
  set S : Finset ℕ := (Finset.range (H + 1)).image (fun t => m - t)
  have hS_le : ∀ k ∈ S, k ≤ r := by
    intro k hk; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hk
    have : m ≤ r := min_le_left r ⌊lam⌋₊; omega
  have hSr_lb := Sr_ge_sum_j P hP (show 0 ≤ L2 by linarith) r S hS_le
  have hsum_eq : ∑ k ∈ S, ((P : ℝ) ^ r)⁻¹ * lam ^ k / (k.factorial : ℝ) =
      ∑ t ∈ Finset.range (H + 1), ((P : ℝ) ^ r)⁻¹ * lam ^ (m - t) / ((m - t).factorial : ℝ) := by
    refine Finset.sum_image fun a ha b hb hab => ?_
    have ha' : a ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb' : b ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    omega
  rw [hsum_eq] at hSr_lb
  have hterm_lb : ∀ t ∈ Finset.range (H + 1),
      q ^ t * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ)) ≤
        ((P : ℝ) ^ r)⁻¹ * lam ^ (m - t) / ((m - t).factorial : ℝ) := by
    intro t ht
    have htH : t ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have htm : t ≤ m := htH.trans hHm
    have hmt_ge : q * lam ≤ ((m - t : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub htm]
      have htR : (t : ℝ) ≤ (H : ℝ) := by exact_mod_cast htH
      have hqlam : q * lam = ((P : ℝ) - 2 * η₀) * L2 := by dsimp only [q, lam]; field_simp
      linarith
    have hdec := pow_div_fac_lower_ge hlam hq0 (Nat.sub_le m t) hmt_ge
    rw [Nat.sub_sub_self htm] at hdec
    have hmul := mul_le_mul_of_nonneg_left hdec (show 0 ≤ ((P : ℝ) ^ r)⁻¹ by positivity)
    linarith only [hmul, show q ^ t * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ)) =
      ((P : ℝ) ^ r)⁻¹ * (q ^ t * (lam ^ m / (m.factorial : ℝ))) by ring,
      show ((P : ℝ) ^ r)⁻¹ * (lam ^ (m - t) / ((m - t).factorial : ℝ)) =
      ((P : ℝ) ^ r)⁻¹ * lam ^ (m - t) / ((m - t).factorial : ℝ) by ring]
  have hsum_lb : ((P : ℝ) / (4 * η₀)) * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ)) ≤ Sr P L2 r := by
    calc ((P : ℝ) / (4 * η₀)) * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ))
        ≤ (∑ t ∈ Finset.range (H + 1), q ^ t) * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = ∑ t ∈ Finset.range (H + 1), q ^ t * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ t ∈ Finset.range (H + 1), ((P : ℝ) ^ r)⁻¹ * lam ^ (m - t) / ((m - t).factorial : ℝ) :=
          Finset.sum_le_sum hterm_lb
      _ ≤ Sr P L2 r := hSr_lb
  have hjm : ((P : ℝ) ^ r)⁻¹ * lam ^ j / (j.factorial : ℝ) ≤
      ((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ) := by
    have h1 := pow_div_fac_le_floor_min hlam hj
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((P : ℝ) ^ r)⁻¹ by positivity)
    linarith only [this,
      show ((P : ℝ) ^ r)⁻¹ * (lam ^ j / (j.factorial : ℝ)) = ((P : ℝ) ^ r)⁻¹ * lam ^ j / (j.factorial : ℝ) by ring,
      show ((P : ℝ) ^ r)⁻¹ * (lam ^ m / (m.factorial : ℝ)) = ((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ) by ring]
  have hinv := mul_le_mul_of_nonneg_left hsum_lb (show 0 ≤ 4 * η₀ / (P : ℝ) by positivity)
  have he : 4 * η₀ / (P : ℝ) * ((P : ℝ) / (4 * η₀) * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ))) =
      ((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ) := by field_simp
  linarith only [hjm, hinv, he]

/-! ### 3. Exponentially small lower and upper Poisson tails relative to `Sr` -/

private lemma exists_poly_exp_small {A c ε : ℝ} (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ L0 : ℝ, 4 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → A * (L + 1) * Real.exp (-c * L) ≤ ε := by
  have hlim : Tendsto (fun L : ℝ => (L + 1) * Real.exp (-c * L)) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun L : ℝ => c * L) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hc tendsto_id
    have h3 := (h1.comp h2).const_mul (1 / c)
    have h4 : Tendsto (fun L : ℝ => Real.exp (-c * L)) atTop (nhds 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).congr fun L => by simp [Function.comp, neg_mul]
    have h5 := h3.add h4
    simp only [mul_zero, add_zero] at h5
    refine h5.congr fun L => ?_
    simp only [Function.comp, neg_mul]
    field_simp [hc.ne']
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 (div_pos hε hA)))
  refine ⟨max 4 L0, le_max_left _ _, fun L hL => ?_⟩
  have h1 := hL0 L (le_trans (le_max_right _ _) hL)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have : 4 ≤ L := le_trans (le_max_left _ _) hL; positivity)] at h1
  have := (lt_div_iff₀ hA).mp h1
  linarith

lemma lower_tail_le_Sr (P : ℕ) (hP : 3 ≤ P) {η₀ ε₁ : ℝ} (hη₀ : 0 < η₀) (hη14 : η₀ ≤ 1 / 4)
    (hε₁ : 0 < ε₁) :
    ∃ L2₀ : ℝ, 4 ≤ L2₀ ∧ ∀ L2 : ℝ, L2₀ ≤ L2 →
      ∀ r : ℕ, ((P : ℝ) - η₀) * L2 ≤ (r : ℝ) →
        (∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ => (j : ℝ) < ((P : ℝ) - 2 * η₀) * L2),
          ((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ j / (j.factorial : ℝ)) ≤ ε₁ * Sr P L2 r := by
  have hP3 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  set q : ℝ := ((P : ℝ) - (3 / 2) * η₀) / (P : ℝ)
  have hq0 : 0 < q := by dsimp only [q]; exact div_pos (by linarith) hPpos
  have hq1 : q < 1 := by dsimp only [q]; rw [div_lt_one hPpos]; linarith
  have hlogq : 0 < -Real.log q := by have := Real.log_neg hq0 hq1; linarith
  set c : ℝ := (-Real.log q) * (η₀ / 4)
  have hc : 0 < c := by positivity
  obtain ⟨L0, hL0_4, hL0⟩ := exists_poly_exp_small hPpos hc hε₁
  set L2₀ : ℝ := max L0 (max 4 (8 / η₀))
  refine ⟨L2₀, le_trans (le_max_left _ _) (le_max_right _ _), fun L2 hL2 r hr => ?_⟩
  have hL2_L0 : L0 ≤ L2 := le_trans (le_max_left _ _) hL2
  have hL2_4 : 4 ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2
  have hηL2_8 : 8 ≤ η₀ * L2 := by
    have := (div_le_iff₀ hη₀).mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2)
    linarith
  set lam : ℝ := (P : ℝ) * L2
  have hlam : 0 < lam := by positivity
  set m : ℕ := min r ⌊lam⌋₊
  set c_mid : ℕ := ⌊((P : ℝ) - (3 / 2) * η₀) * L2⌋₊
  have hm_ge : c_mid ≤ m := by
    have h1 : (c_mid : ℝ) ≤ ((P : ℝ) - (3 / 2) * η₀) * L2 := Nat.floor_le (by nlinarith)
    have h2 : c_mid ≤ r := by
      have : (c_mid : ℝ) ≤ (r : ℝ) := by nlinarith
      exact_mod_cast this
    have h3 : c_mid ≤ ⌊lam⌋₊ := Nat.floor_mono (by dsimp only [lam]; nlinarith)
    exact le_min h2 h3
  have hm_le_lam : (m : ℝ) ≤ lam := (Nat.cast_le.mpr (min_le_right r ⌊lam⌋₊)).trans (Nat.floor_le hlam.le)
  have hcm_q : (c_mid : ℝ) ≤ q * lam := by
    have h1 : (c_mid : ℝ) ≤ ((P : ℝ) - (3 / 2) * η₀) * L2 := Nat.floor_le (by nlinarith)
    have he : q * lam = ((P : ℝ) - (3 / 2) * η₀) * L2 := by dsimp only [q, lam]; field_simp
    linarith
  have hSr_m : ((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ) ≤ Sr P L2 r :=
    Sr_ge_term_j P hP (by linarith) (min_le_left r ⌊lam⌋₊)
  set F : Finset ℕ := (Finset.range (r + 1)).filter (fun j : ℕ => (j : ℝ) < ((P : ℝ) - 2 * η₀) * L2)
  have hper : ∀ j ∈ F, ((P : ℝ) ^ r)⁻¹ * lam ^ j / (j.factorial : ℝ) ≤
      Real.exp (-c * L2) * Sr P L2 r := by
    intro j hj
    have hj_lt : (j : ℝ) < ((P : ℝ) - 2 * η₀) * L2 := (Finset.mem_filter.mp hj).2
    have hcm_gt : ((P : ℝ) - (3 / 2) * η₀) * L2 - 1 < (c_mid : ℝ) := Nat.sub_one_lt_floor _
    have hjc : j ≤ c_mid := by
      have : (j : ℝ) < (c_mid : ℝ) := by linarith
      exact_mod_cast this.le
    have hgap : (η₀ / 4) * L2 ≤ ((c_mid - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjc]; linarith
    have hqpow : q ^ (c_mid - j) ≤ Real.exp (-c * L2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0]
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left hgap hlogq.le
      dsimp only [c]; nlinarith
    have hdec := (pow_div_fac_lower_decay hlam hq0.le hjc hcm_q).trans
      (mul_le_mul_of_nonneg_left (pow_div_fac_le_of_le hlam hm_ge hm_le_lam) (pow_nonneg hq0.le _))
    have hmul := mul_le_mul_of_nonneg_left hdec (show 0 ≤ ((P : ℝ) ^ r)⁻¹ by positivity)
    have h2 : ((P : ℝ) ^ r)⁻¹ * lam ^ j / (j.factorial : ℝ) ≤
        q ^ (c_mid - j) * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ)) := by
      linarith only [hmul,
        show ((P : ℝ) ^ r)⁻¹ * (lam ^ j / (j.factorial : ℝ)) = ((P : ℝ) ^ r)⁻¹ * lam ^ j / (j.factorial : ℝ) by ring,
        show ((P : ℝ) ^ r)⁻¹ * (q ^ (c_mid - j) * (lam ^ m / (m.factorial : ℝ))) =
          q ^ (c_mid - j) * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ)) by ring]
    exact h2.trans ((mul_le_mul_of_nonneg_right hqpow (by positivity)).trans
      (mul_le_mul_of_nonneg_left hSr_m (Real.exp_pos _).le))
  have hFcard : (F.card : ℝ) ≤ (P : ℝ) * (L2 + 1) := by
    have hsub : F ⊆ Finset.range (⌊lam⌋₊ + 1) := by
      intro j hj
      have hj_lt : (j : ℝ) < ((P : ℝ) - 2 * η₀) * L2 := (Finset.mem_filter.mp hj).2
      have hle : j ≤ ⌊lam⌋₊ := Nat.le_floor (by dsimp only [lam]; nlinarith)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    have h1 : (F.card : ℝ) ≤ (⌊lam⌋₊ : ℝ) + 1 := by
      have := (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      exact_mod_cast this
    have h2 : (⌊lam⌋₊ : ℝ) ≤ lam := Nat.floor_le hlam.le
    dsimp only [lam] at h2; nlinarith
  calc ∑ j ∈ F, ((P : ℝ) ^ r)⁻¹ * lam ^ j / (j.factorial : ℝ)
      ≤ ∑ _j ∈ F, Real.exp (-c * L2) * Sr P L2 r := Finset.sum_le_sum hper
    _ = (F.card : ℝ) * (Real.exp (-c * L2) * Sr P L2 r) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((P : ℝ) * (L2 + 1)) * (Real.exp (-c * L2) * Sr P L2 r) :=
        mul_le_mul_of_nonneg_right hFcard (mul_nonneg (Real.exp_pos _).le (Sr_nonneg P hP L2 (by linarith) r))
    _ = ((P : ℝ) * (L2 + 1) * Real.exp (-c * L2)) * Sr P L2 r := by ring
    _ ≤ ε₁ * Sr P L2 r :=
        mul_le_mul_of_nonneg_right (hL0 L2 hL2_L0) (Sr_nonneg P hP L2 (by linarith) r)

lemma upper_tail_le_Sr (P : ℕ) (hP : 3 ≤ P) {C η₀ ε₁ : ℝ} (hC : 1 ≤ C) (hη₀ : 0 < η₀)
    (hη14 : η₀ ≤ 1 / 4) (hε₁ : 0 < ε₁) :
    ∃ L2₀ : ℝ, 4 ≤ L2₀ ∧ ∀ L2 : ℝ, L2₀ ≤ L2 →
      ∀ r : ℕ, ((P : ℝ) - η₀) * L2 ≤ (r : ℝ) → (r : ℝ) ≤ C * L2 →
        (∑ j ∈ (Finset.range (r + 1)).filter (fun j : ℕ => ((P : ℝ) + η₀) * L2 < (j : ℝ)),
          ((P : ℝ) ^ r)⁻¹ * ((P : ℝ) * L2) ^ j / (j.factorial : ℝ)) ≤ ε₁ * Sr P L2 r := by
  have hP3 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  set q : ℝ := (P : ℝ) / ((P : ℝ) + η₀ / 2)
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by dsimp only [q]; rw [div_lt_one (by positivity)]; linarith
  have hlogq : 0 < -Real.log q := by have := Real.log_neg hq0 hq1; linarith
  set c : ℝ := (-Real.log q) * (η₀ / 4)
  have hc : 0 < c := by positivity
  obtain ⟨L0, hL0_4, hL0⟩ := exists_poly_exp_small (show 0 < C + 1 by linarith) hc hε₁
  set L2₀ : ℝ := max L0 (max 4 (8 / η₀))
  refine ⟨L2₀, le_trans (le_max_left _ _) (le_max_right _ _), fun L2 hL2 r hr hrC => ?_⟩
  have hL2_L0 : L0 ≤ L2 := le_trans (le_max_left _ _) hL2
  have hL2_4 : 4 ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2
  have hηL2_8 : 8 ≤ η₀ * L2 := by
    have := (div_le_iff₀ hη₀).mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2)
    linarith
  set lam : ℝ := (P : ℝ) * L2
  have hlam : 0 < lam := by positivity
  set F : Finset ℕ := (Finset.range (r + 1)).filter (fun j : ℕ => ((P : ℝ) + η₀) * L2 < (j : ℝ))
  by_cases hFempty : F = ∅
  · rw [hFempty, Finset.sum_empty]
    exact mul_nonneg hε₁.le (Sr_nonneg P hP L2 (by linarith) r)
  obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hFempty
  have hj0_r : j0 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj0).1)
  have hj0_gt : ((P : ℝ) + η₀) * L2 < (j0 : ℝ) := (Finset.mem_filter.mp hj0).2
  have hr_gt_lam : lam < (r : ℝ) := by
    have : (j0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj0_r
    dsimp only [lam]; nlinarith
  set m : ℕ := ⌊lam⌋₊
  have hm_le_r : m ≤ r := Nat.floor_le_of_le hr_gt_lam.le
  set c_mid : ℕ := ⌊((P : ℝ) + η₀ / 2) * L2⌋₊
  have hm_le_c : m ≤ c_mid := Nat.floor_mono (by dsimp only [lam]; nlinarith)
  have hcm_q : lam ≤ q * ((c_mid : ℝ) + 1) := by
    have h1 : ((P : ℝ) + η₀ / 2) * L2 < (c_mid : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : q * (((P : ℝ) + η₀ / 2) * L2) = lam := by dsimp only [q, lam]; field_simp
    have h3 := mul_le_mul_of_nonneg_left h1.le hq0.le
    linarith
  have hSr_m : ((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ) ≤ Sr P L2 r :=
    Sr_ge_term_j P hP (by linarith) hm_le_r
  have hper : ∀ j ∈ F, ((P : ℝ) ^ r)⁻¹ * lam ^ j / (j.factorial : ℝ) ≤
      Real.exp (-c * L2) * Sr P L2 r := by
    intro j hj
    have hj_gt : ((P : ℝ) + η₀) * L2 < (j : ℝ) := (Finset.mem_filter.mp hj).2
    have hcm_le : (c_mid : ℝ) ≤ ((P : ℝ) + η₀ / 2) * L2 := Nat.floor_le (by positivity)
    have hcj : c_mid ≤ j := by
      have : (c_mid : ℝ) < (j : ℝ) := by nlinarith
      exact_mod_cast this.le
    have hgap : (η₀ / 4) * L2 ≤ ((j - c_mid : ℕ) : ℝ) := by
      rw [Nat.cast_sub hcj]; linarith
    have hqpow : q ^ (j - c_mid) ≤ Real.exp (-c * L2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0]
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left hgap hlogq.le
      dsimp only [c]; nlinarith
    have hdec := (pow_div_fac_upper_decay hlam hq0.le hcj hcm_q).trans
      (mul_le_mul_of_nonneg_left (pow_div_fac_le_of_ge hlam hm_le_c (Nat.lt_floor_add_one lam).le) (pow_nonneg hq0.le _))
    have hmul := mul_le_mul_of_nonneg_left hdec (show 0 ≤ ((P : ℝ) ^ r)⁻¹ by positivity)
    have h2 : ((P : ℝ) ^ r)⁻¹ * lam ^ j / (j.factorial : ℝ) ≤
        q ^ (j - c_mid) * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ)) := by
      linarith only [hmul,
        show ((P : ℝ) ^ r)⁻¹ * (lam ^ j / (j.factorial : ℝ)) = ((P : ℝ) ^ r)⁻¹ * lam ^ j / (j.factorial : ℝ) by ring,
        show ((P : ℝ) ^ r)⁻¹ * (q ^ (j - c_mid) * (lam ^ m / (m.factorial : ℝ))) =
          q ^ (j - c_mid) * (((P : ℝ) ^ r)⁻¹ * lam ^ m / (m.factorial : ℝ)) by ring]
    exact h2.trans ((mul_le_mul_of_nonneg_right hqpow (by positivity)).trans
      (mul_le_mul_of_nonneg_left hSr_m (Real.exp_pos _).le))
  have hFcard : (F.card : ℝ) ≤ (C + 1) * (L2 + 1) := by
    have h1 : F.card ≤ r + 1 := (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have h2 : (F.card : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast h1
    nlinarith
  calc ∑ j ∈ F, ((P : ℝ) ^ r)⁻¹ * lam ^ j / (j.factorial : ℝ)
      ≤ ∑ _j ∈ F, Real.exp (-c * L2) * Sr P L2 r := Finset.sum_le_sum hper
    _ = (F.card : ℝ) * (Real.exp (-c * L2) * Sr P L2 r) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((C + 1) * (L2 + 1)) * (Real.exp (-c * L2) * Sr P L2 r) :=
        mul_le_mul_of_nonneg_right hFcard (mul_nonneg (Real.exp_pos _).le (Sr_nonneg P hP L2 (by linarith) r))
    _ = ((C + 1) * (L2 + 1) * Real.exp (-c * L2)) * Sr P L2 r := by ring
    _ ≤ ε₁ * Sr P L2 r :=
        mul_le_mul_of_nonneg_right (hL0 L2 hL2_L0) (Sr_nonneg P hP L2 (by linarith) r)

/-! ### 4. Subcritical `Sr` ratio `Sr P L2 r ≈ (1 + gP * ξ / (P - ξ)) * L2^r / r!` -/

private lemma desc_fac_div_pow_bounds {r : ℕ} (hr : 1 ≤ r) (h : ℕ) (hhr : h ≤ r) :
    1 - (h : ℝ) ^ 2 / (r : ℝ) ≤
      (r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h) ∧
    (r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h) ≤ 1 := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  induction h with
  | zero => simp [Nat.factorial_ne_zero]
  | succ h ih =>
    have hhr' : h ≤ r := by omega
    obtain ⟨hlo, hhi⟩ := ih hhr'
    have hstep : (r.factorial : ℝ) / (((r - (h + 1)).factorial : ℝ) * (r : ℝ) ^ (h + 1)) =
        ((r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h)) * (1 - (h : ℝ) / (r : ℝ)) := by
      have hsub : r - h = (r - (h + 1)) + 1 := by omega
      have hfac1 : (r - h).factorial = (r - h) * (r - (h + 1)).factorial := by
        conv_lhs => rw [hsub, Nat.factorial_succ]; rw [← hsub]
      have hfac_ne : ((r - (h + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hrh_ne : (r : ℝ) - (h : ℝ) ≠ 0 := by
        have hlt : (h : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hhr
        linarith
      have hcast : ((r - h : ℕ) : ℝ) = (r : ℝ) - (h : ℝ) := Nat.cast_sub hhr'
      rw [hfac1, Nat.cast_mul, hcast, pow_succ]
      field_simp [hrpos.ne', hfac_ne, hrh_ne]
    rw [hstep]
    have h1mh0 : 0 ≤ 1 - (h : ℝ) / (r : ℝ) := by
      rw [sub_nonneg, div_le_one hrpos]; exact_mod_cast hhr'
    have h1mh1 : 1 - (h : ℝ) / (r : ℝ) ≤ 1 := by
      have hnn : 0 ≤ (h : ℝ) / (r : ℝ) := by positivity
      linarith
    constructor
    · have hprod : (1 - (h : ℝ) ^ 2 / (r : ℝ)) * (1 - (h : ℝ) / (r : ℝ)) ≤
          ((r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h)) * (1 - (h : ℝ) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hlo h1mh0
      have halg : 1 - ((h + 1 : ℕ) : ℝ) ^ 2 / (r : ℝ) ≤
          (1 - (h : ℝ) ^ 2 / (r : ℝ)) * (1 - (h : ℝ) / (r : ℝ)) := by
        push_cast
        have hsq : 0 ≤ (h : ℝ) ^ 3 / (r : ℝ) ^ 2 := by positivity
        have h1r : (h : ℝ) + 1 ≤ (h : ℝ) * 2 + 1 := by linarith
        have hdiff : (1 - (h : ℝ) ^ 2 / (r : ℝ)) * (1 - (h : ℝ) / (r : ℝ)) -
            (1 - ((h : ℝ) + 1) ^ 2 / (r : ℝ)) =
            ((h : ℝ) + 1) / (r : ℝ) + (h : ℝ) ^ 3 / (r : ℝ) ^ 2 := by field_simp [hrpos.ne']; ring
        have : 0 ≤ ((h : ℝ) + 1) / (r : ℝ) + (h : ℝ) ^ 3 / (r : ℝ) ^ 2 := by positivity
        linarith
      exact halg.trans hprod
    · exact (mul_le_mul_of_nonneg_right hhi h1mh0).trans (by linarith)

lemma subcritical_Sr_ratio (P : ℕ) (hP : 3 ≤ P) {C η₀ δ : ℝ} (hC : 1 ≤ C)
    (hη₀ : 0 < η₀) (hηP : η₀ < (P : ℝ)) (hδ : 0 < δ) :
    ∃ L2₀ : ℝ, 4 ≤ L2₀ ∧ ∀ L2 : ℝ, L2₀ ≤ L2 →
      ∀ r : ℕ, L2 / C ≤ (r : ℝ) → (r : ℝ) ≤ ((P : ℝ) - η₀) * L2 →
        let ξ : ℝ := (r : ℝ) / L2
        |Sr P L2 r - (1 + ((P : ℝ) - 1) * ξ / (((P : ℝ) - 2) * ((P : ℝ) - ξ))) *
            (L2 ^ r / (r.factorial : ℝ))| ≤ δ * (L2 ^ r / (r.factorial : ℝ)) := by
  have hP3 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  set gP : ℝ := ((P : ℝ) - 1) / ((P : ℝ) - 2)
  have hgP_pos : 0 < gP := div_pos (by linarith) (by linarith)
  set q₀ : ℝ := 1 - η₀ / (P : ℝ)
  have hq0_pos : 0 < q₀ := by dsimp only [q₀]; rw [sub_pos, div_lt_one hPpos]; exact hηP
  have hq0_lt1 : q₀ < 1 := by
    dsimp only [q₀]
    have hpos : 0 < η₀ / (P : ℝ) := by positivity
    linarith
  have h1mq0 : 0 < 1 - q₀ := by linarith
  obtain ⟨H, hH_tail⟩ : ∃ H : ℕ, 1 ≤ H ∧ gP * q₀ ^ H / (1 - q₀) ≤ δ / 2 := by
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0_pos.le hq0_lt1).const_mul (gP / (1 - q₀))
    simp only [mul_zero] at hlim
    obtain ⟨H0, hH0⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 (show 0 < δ / 2 by positivity)))
    refine ⟨max H0 1, le_max_right _ _, ?_⟩
    have h1 := hH0 (max H0 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    linarith only [h1, show gP * q₀ ^ max H0 1 / (1 - q₀) = gP / (1 - q₀) * q₀ ^ max H0 1 by ring]
  set L2₀ : ℝ := max 4 (max (C * ((H : ℝ) + 1)) (2 * C * gP * (H : ℝ) ^ 3 / δ))
  refine ⟨L2₀, le_max_left _ _, fun L2 hL2 r hrlo hrhi => ?_⟩
  intro ξ
  have hL2_4 : 4 ≤ L2 := le_trans (le_max_left _ _) hL2
  have hL2pos : 0 < L2 := by linarith
  have hr_ge_H : (H : ℝ) + 1 ≤ (r : ℝ) := by
    have h1 : C * ((H : ℝ) + 1) ≤ L2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2
    have h2 : (H : ℝ) + 1 ≤ L2 / C := (le_div_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by linarith [show (1 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH_tail.1]
    exact_mod_cast this
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hHr : H ≤ r := by exact_mod_cast (show (H : ℝ) ≤ (r : ℝ) by linarith)
  set q : ℝ := ξ / (P : ℝ)
  have hq_nn : 0 ≤ q := by dsimp only [q, ξ]; positivity
  have hq_le : q ≤ q₀ := by
    dsimp only [q, ξ, q₀]
    rw [div_div, div_le_iff₀ (by positivity)]
    have he : (1 - η₀ / (P : ℝ)) * (L2 * (P : ℝ)) = ((P : ℝ) - η₀) * L2 := by field_simp
    linarith
  have h1mq : 0 < 1 - q := by linarith
  have hPhi_eq : 1 + ((P : ℝ) - 1) * ξ / (((P : ℝ) - 2) * ((P : ℝ) - ξ)) = 1 + gP * (q / (1 - q)) := by
    dsimp only [gP, q]
    have hPξ : (P : ℝ) - ξ ≠ 0 := by
      have : ξ ≤ (P : ℝ) - η₀ := (div_le_iff₀ hL2pos).mpr hrhi; linarith
    field_simp [hPpos.ne', hPξ, show (P : ℝ) - 2 ≠ 0 by linarith, h1mq.ne']
  set M0 : ℝ := L2 ^ r / (r.factorial : ℝ)
  have hM0_pos : 0 < M0 := div_pos (pow_pos hL2pos r) (by exact_mod_cast Nat.factorial_pos r)
  have hSr_rew : Sr P L2 r = M0 * (1 + gP * ∑ h ∈ Finset.Icc 1 r,
      ((r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h)) * q ^ h) := by
    rw [Sr_eq, Finset.sum_range_succ']
    have h0 : tS P L2 r 0 = M0 := by unfold tS; simp [M0]
    rw [h0, mul_add, mul_one, add_comm]
    congr 1
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_bij (fun h _ => h + 1) ?_ ?_ ?_ ?_
    · intro h hh; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hh; omega⟩
    · intro a _ b _ hab; omega
    · intro k hk; have hk' := Finset.mem_Icc.mp hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro h hh
      have hhr : h + 1 ≤ r := by have := Finset.mem_range.mp hh; omega
      unfold tS; rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 (Nat.succ_ne_zero h))]
      dsimp only [M0, gP, q, ξ]
      have hL2pow : L2 ^ r = L2 ^ (r - (h + 1)) * L2 ^ (h + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hhr]
      have hfac_ne : ((r - (h + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hrfac_ne : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
      rw [div_pow, div_pow, hL2pow]
      field_simp [hPpos.ne', hL2pos.ne', hrpos.ne', hfac_ne, hrfac_ne]
  have hsum_le : ∑ h ∈ Finset.Icc 1 r,
      ((r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h)) * q ^ h ≤ q / (1 - q) := by
    calc ∑ h ∈ Finset.Icc 1 r, ((r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h)) * q ^ h
        ≤ ∑ h ∈ Finset.Icc 1 r, q ^ h := Finset.sum_le_sum fun h hh => by
          have h1 := (desc_fac_div_pow_bounds hr1 h (Finset.mem_Icc.mp hh).2).2
          exact mul_le_of_le_one_left (pow_nonneg hq_nn h) h1
      _ = q * ∑ k ∈ Finset.range r, q ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun h _ => h - 1) ?_ ?_ ?_ ?_
          · intro h hh; have := Finset.mem_Icc.mp hh; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
          · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro h hh; have := (Finset.mem_Icc.mp hh).1; rw [← pow_succ', Nat.sub_add_cancel this]
      _ ≤ q / (1 - q) := by
          rw [geom_sum_eq (by linarith : q ≠ 1)]
          have hrew : (q ^ r - 1) / (q - 1) = (1 - q ^ r) * (1 - q)⁻¹ := by
            rw [show q - 1 = -(1 - q) by ring, div_neg, ← neg_div, neg_sub, div_eq_mul_inv]
          rw [hrew, div_eq_mul_inv, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr h1mq.le)
          have : 0 ≤ q ^ r := pow_nonneg hq_nn r; nlinarith
  have hsum_ge : q / (1 - q) - (H : ℝ) ^ 3 / (r : ℝ) - q₀ ^ H / (1 - q₀) ≤
      ∑ h ∈ Finset.Icc 1 r, ((r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h)) * q ^ h := by
    have hsub : Finset.Icc 1 H ⊆ Finset.Icc 1 r := Finset.Icc_subset_Icc_right hHr
    have h1 : ∑ h ∈ Finset.Icc 1 H, (1 - (h : ℝ) ^ 2 / (r : ℝ)) * q ^ h ≤
        ∑ h ∈ Finset.Icc 1 r, ((r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h)) * q ^ h := by
      refine (Finset.sum_le_sum fun h hh => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => by positivity)
      exact mul_le_mul_of_nonneg_right
        (desc_fac_div_pow_bounds hr1 h ((Finset.mem_Icc.mp hh).2.trans hHr)).1 (pow_nonneg hq_nn h)
    have h2 : ∑ h ∈ Finset.Icc 1 H, (1 - (h : ℝ) ^ 2 / (r : ℝ)) * q ^ h =
        (∑ h ∈ Finset.Icc 1 H, q ^ h) - ∑ h ∈ Finset.Icc 1 H, ((h : ℝ) ^ 2 / (r : ℝ)) * q ^ h := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun h _ => by ring
    have h3 : ∑ h ∈ Finset.Icc 1 H, ((h : ℝ) ^ 2 / (r : ℝ)) * q ^ h ≤ (H : ℝ) ^ 3 / (r : ℝ) := by
      calc ∑ h ∈ Finset.Icc 1 H, ((h : ℝ) ^ 2 / (r : ℝ)) * q ^ h
          ≤ ∑ _h ∈ Finset.Icc 1 H, (H : ℝ) ^ 2 / (r : ℝ) := Finset.sum_le_sum fun h hh => by
            have hhH : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hh).2
            have hqh1 : q ^ h ≤ 1 := pow_le_one₀ hq_nn (by linarith)
            have hsq : (h : ℝ) ^ 2 / (r : ℝ) ≤ (H : ℝ) ^ 2 / (r : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg h) hhH 2) hrpos.le
            exact (mul_le_of_le_one_right (by positivity) hqh1).trans hsq
        _ = (H : ℝ) * ((H : ℝ) ^ 2 / (r : ℝ)) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ = (H : ℝ) ^ 3 / (r : ℝ) := by ring
    have h4 : ∑ h ∈ Finset.Icc 1 H, q ^ h = q * (1 - q ^ H) / (1 - q) := by
      have hrew : ∑ h ∈ Finset.Icc 1 H, q ^ h = q * ∑ k ∈ Finset.range H, q ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun h _ => h - 1) ?_ ?_ ?_ ?_
        · intro h hh; have := Finset.mem_Icc.mp hh; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
        · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro h hh; have := (Finset.mem_Icc.mp hh).1; rw [← pow_succ', Nat.sub_add_cancel this]
      rw [hrew, geom_sum_eq (by linarith : q ≠ 1), show q - 1 = -(1 - q) by ring, div_neg, ← neg_div, neg_sub]
      ring
    have h5 : q * q ^ H / (1 - q) ≤ q₀ ^ H / (1 - q₀) := by
      have hnum : q * q ^ H ≤ q₀ ^ H := by
        calc q * q ^ H ≤ 1 * q ^ H := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq_nn H)
          _ = q ^ H := one_mul _
          _ ≤ q₀ ^ H := pow_le_pow_left₀ hq_nn hq_le H
      exact div_le_div₀ (pow_nonneg hq0_pos.le H) hnum h1mq0 (by linarith)
    have h6 : q / (1 - q) - q * (1 - q ^ H) / (1 - q) = q * q ^ H / (1 - q) := by ring
    linarith only [h1, h2, h3, h4, h5, h6]
  have hH3_err : gP * ((H : ℝ) ^ 3 / (r : ℝ)) ≤ δ / 2 := by
    have h1 : 2 * C * gP * (H : ℝ) ^ 3 / δ ≤ L2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2
    have h2 : 2 * gP * (H : ℝ) ^ 3 / δ ≤ L2 / C := by
      rw [div_le_div_iff₀ hδ (by linarith : 0 < C)]
      have := (div_le_iff₀ hδ).mp h1; nlinarith
    have h3 : 2 * gP * (H : ℝ) ^ 3 ≤ δ * (r : ℝ) := by
      have := (div_le_iff₀ hδ).mp (h2.trans hrlo); linarith
    rw [← mul_div_assoc, div_le_iff₀ hrpos]; linarith
  rw [hPhi_eq, hSr_rew, abs_le]
  constructor
  · have hdiff : gP * ((H : ℝ) ^ 3 / (r : ℝ)) + gP * q₀ ^ H / (1 - q₀) ≤ δ := by linarith only [hH3_err, hH_tail.2]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg hM0_pos.le hgP_pos.le)
    have hmul2 := mul_le_mul_of_nonneg_right hdiff hM0_pos.le
    linarith only [hmul, hmul2, show M0 * gP * (q / (1 - q) - (H : ℝ) ^ 3 / (r : ℝ) - q₀ ^ H / (1 - q₀)) =
      (1 + gP * (q / (1 - q))) * M0 - M0 * (1 + gP * ((H : ℝ) ^ 3 / (r : ℝ)) + gP * q₀ ^ H / (1 - q₀)) +
        M0 * 0 by ring,
      show M0 * (1 + gP * ∑ h ∈ Finset.Icc 1 r,
        (r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h) * q ^ h) - (1 + gP * (q / (1 - q))) * M0 =
        M0 * gP * (∑ h ∈ Finset.Icc 1 r,
          (r.factorial : ℝ) / (((r - h).factorial : ℝ) * (r : ℝ) ^ h) * q ^ h - q / (1 - q)) by ring]
  · have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hM0_pos.le hgP_pos.le)
    have hpos : 0 ≤ δ * M0 := mul_nonneg hδ.le hM0_pos.le
    linarith only [hmul, hpos]

end

end KcBeyondPb
