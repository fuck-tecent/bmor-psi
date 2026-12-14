import Mathlib
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- Mobile.Basic, Mobile.Machine and Mobile.Scales
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile
open Real (exp log)
structure Config where

  s : ℕ

  k : ℕ

  n : ℕ

  ℓ : ℝ

namespace Config

variable (c : Config)

structure Valid (B : Type) [Fintype B] : Prop where
  b_pos : 0 < Fintype.card B
  b_le : Fintype.card B ≤ c.s
  k_ge : exp ((c.s:ℝ)^1000) ≤ c.k
  n_ge : exp ((c.s:ℝ)^250) ≤ c.n
  n_le : (c.n:ℝ) ≤ exp c.ℓ
  ell_ge : (c.k:ℝ) ^ (Fintype.card B + 10) ≤ c.ℓ

def D (B : Type) [Fintype B] : ℕ :=
  200 * Fintype.card B * c.k

def goodPrec : ℝ := (c.k:ℝ)^1000 * c.ℓ

def stepPrec (H : ℝ) : ℝ := exp ((c.s:ℝ)^10) * H

def rankRatio : ℝ := exp (- ((c.s:ℝ)^50))

def mass : ℝ := exp (- ((c.s:ℝ)^2))

def maxDepth : ℝ := exp (2 * (c.s:ℝ)^2)

def frameBound : ℝ := (c.s:ℝ)^200

def tiny : ℝ := exp (- ((c.s:ℝ)^250))

def planeCount : ℝ := (c.k:ℝ) ^ (1 - (c.s:ℝ)⁻¹)

end Config

structure Layout extends Config where
  B : Type
  J : Type
  [finB : Fintype B]
  [finJ : Fintype J]
  [decB : DecidableEq B]
  [decJ : DecidableEq J]
  [nonemptyJ : Nonempty J]
  valid : toConfig.Valid B
  cardJ : (Fintype.card J : ℝ) ≤ exp ℓ

namespace Layout

instance b14finB (e : Layout) : Fintype e.B := e.finB
instance b14finJ (e : Layout) : Fintype e.J := e.finJ
instance b14decB (e : Layout) : DecidableEq e.B := e.decB
instance b14decJ (e : Layout) : DecidableEq e.J := e.decJ
instance b14nonemptyJ (e : Layout) : Nonempty e.J := e.nonemptyJ

variable (e : Layout)

instance : Nonempty e.B := Fintype.card_pos_iff.mp e.valid.b_pos

instance : NeZero e.n := by
  have hn : 0 < (e.n : ℝ) := (Real.exp_pos _).trans_le e.valid.n_ge
  exact ⟨by exact_mod_cast hn.ne'⟩

instance : Coe Layout Config := ⟨Layout.toConfig⟩

class Big (e : Layout) : Prop where
  large : exp 100 ≤ e.s

variable (e : Layout) [Big e]

lemma large : exp 100 ≤ e.s := Big.large

lemma kScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k :=
  ⟨e.large, e.valid.k_ge⟩

lemma expMajorant (x : ℝ) : x ≤ exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

lemma s100 : 100 ≤ (e.s:ℝ) :=
  (expMajorant _).trans e.large

lemma s1 : 1 ≤ (e.s:ℝ) := (by norm_num : (1:ℝ) ≤ 100).trans e.s100

lemma k_ge_sq : (e.s:ℝ)^2 ≤ e.k :=
  (pow_le_pow_right₀ e.s1 (by decide : 2 ≤ 1000)).trans
    ((expMajorant _).trans e.valid.k_ge)

lemma k_ge_s : (e.s:ℝ) ≤ e.k :=
  (le_self_pow₀ e.s1 (by decide : 2 ≠ 0)).trans e.k_ge_sq

lemma k1 : 1 ≤ (e.k:ℝ) := e.s1.trans e.k_ge_s
lemma kPositive : 0 < (e.k:ℝ) := zero_lt_one.trans_le e.k1
lemma ell_ge_k : (e.k:ℝ) ≤ e.ℓ :=
  (le_self_pow₀ e.k1 (Nat.succ_ne_zero _)).trans e.valid.ell_ge

lemma ellScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ :=
  ⟨e.large, e.valid.k_ge, e.k1.trans e.ell_ge_k⟩

lemma bScale : exp 100 ≤ e.s ∧ exp ((e.s:ℝ)^1000) ≤ e.k ∧ 1 ≤ e.ℓ ∧
    0 < Fintype.card e.B ∧ Fintype.card e.B ≤ e.s :=
  ⟨e.large, e.valid.k_ge, e.ellScale.2.2, e.valid.b_pos, e.valid.b_le⟩

lemma ell_pos : 0 < e.ℓ := zero_lt_one.trans_le e.ellScale.2.2

lemma s_le_ell : 10*(e.s:ℝ) ≤ e.ℓ := by
  apply le_trans _ (e.k_ge_sq.trans e.ell_ge_k)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) e.s100) (Nat.cast_nonneg _)

def quota : ℝ := (e.k:ℝ)^10 * e.ℓ
def cap : ℝ := (e.k:ℝ)^3 * e.ℓ

lemma cap_pos : 0 < e.cap := mul_pos (pow_pos e.kPositive _) e.ell_pos
lemma quota_pos : 0 < e.quota := mul_pos (pow_pos e.kPositive _) e.ell_pos
lemma ell_le_cap : e.ℓ ≤ e.cap :=
  le_mul_of_one_le_left e.ell_pos.le (one_le_pow₀ e.k1)
lemma k_mul_le_cap : (e.k:ℝ) * e.ℓ ≤ e.cap :=
  mul_le_mul_of_nonneg_right (le_self_pow₀ e.k1 (by decide : 3 ≠ 0)) e.ell_pos.le
lemma cap_le_quota : e.cap ≤ e.quota :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.k1 (by decide : 3 ≤ 10)) e.ell_pos.le
lemma one_le_quota : 1 ≤ e.quota :=
  (e.ellScale.2.2.trans e.ell_le_cap).trans e.cap_le_quota
lemma hundred_le_quota : 100 ≤ e.quota :=
  (((e.s100.trans e.k_ge_s).trans e.ell_ge_k).trans e.ell_le_cap).trans e.cap_le_quota
lemma quota_le_goodPrec : e.quota ≤ e.goodPrec :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.k1 (by decide : 10 ≤ 1000)) e.ell_pos.le
lemma bits_room : (e.k:ℝ)^2*e.ℓ ≤ e.quota :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.k1 (by decide : 2 ≤ 10)) e.ell_pos.le
lemma bits_tenth : (e.k:ℝ)^2*e.ℓ ≤ e.quota / 10 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10), mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ e.ell_pos.le
  calc
    _ ≤ (e.k:ℝ)^2 * e.k := mul_le_mul_of_nonneg_left
      ((le_trans (by norm_num : (10:ℝ) ≤ 100) e.s100).trans e.k_ge_s) (sq_nonneg _)
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ e.k1 (by decide)
lemma slack_room :
    100 + (Fintype.card e.B : ℝ) + Fintype.card e.B ≤ (e.s:ℝ)^3 := by
  have h : (Fintype.card e.B:ℝ) ≤ e.s := by exact_mod_cast e.valid.b_le
  apply le_trans _ (pow_le_pow_right₀ e.s1 (by decide : 2 ≤ 3))
  nlinarith only [h, e.s100]
lemma size_room : ((e.s:ℝ)^3)^100 ≤ log e.k := by
  rw [← pow_mul, Real.le_log_iff_exp_le e.kPositive]
  exact (Real.exp_le_exp.mpr (pow_le_pow_right₀ e.s1 (by decide))).trans e.valid.k_ge
lemma frame_room : (e.s:ℝ) ≤ e.frameBound :=
  le_self_pow₀ e.s1 (by decide : 200 ≠ 0)
lemma frame_pow_room : (e.s:ℝ)^50 ≤ e.frameBound :=
  pow_le_pow_right₀ e.s1 (by decide : 50 ≤ 200)
lemma step_room {H : ℝ} (h : e.quota ≤ H) : 100 * e.quota ≤ e.stepPrec H :=
  mul_le_mul ((e.s100.trans (le_self_pow₀ e.s1 (by decide : 10 ≠ 0))).trans
    (expMajorant _)) h e.quota_pos.le (Real.exp_nonneg _)
lemma mass_room : 3 ≤ exp ((e.s:ℝ)^3) * e.mass / 2 := by
  unfold Config.mass
  rw [← Real.exp_add, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (expMajorant _)
  have h := mul_le_mul_of_nonneg_right e.s100 (sq_nonneg (e.s:ℝ))
  nlinarith only [h, e.s100, e.s1, e.s1.trans (le_self_pow₀ e.s1 (by decide : 2 ≠ 0))]
lemma charge_room {d : ℝ} (h : d ≤ exp ((e.s:ℝ)^3)) : e.ℓ*d ≤ e.k*e.ℓ := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((h.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ e.s1 (by decide : 3 ≤ 1000)))).trans
      e.valid.k_ge) e.ell_pos.le
lemma length_room : ((6 * Fintype.card e.B + 4 : ℕ):ℝ) * 2 ≤ (e.s:ℝ)^2 := by
  have h : (Fintype.card e.B:ℝ) ≤ e.s := by exact_mod_cast e.valid.b_le
  push_cast
  nlinarith only [h, e.s100]

lemma s1000 : 1000 ≤ (e.s:ℝ) := by
  refine le_trans ?_ e.large
  linarith only [Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 100 by norm_num)]
lemma b_le_real : (Fintype.card e.B:ℝ) ≤ e.s := by exact_mod_cast e.valid.b_le
lemma k100 : 100 ≤ (e.k:ℝ) := e.s100.trans e.k_ge_s

lemma cube_k : (e.s:ℝ)^3 ≤ e.k :=
  (pow_le_pow_right₀ e.s1 (by decide : 3 ≤ 1000)).trans
    ((expMajorant _).trans e.valid.k_ge)

lemma idle_room :
    (e.n:ℝ)^Fintype.card e.B * (((e.n:ℝ)^Fintype.card e.B)^Fintype.card e.B *
      Fintype.card e.J) ≤ exp (e.k * e.ℓ) := by
  calc
    _ ≤ exp e.ℓ ^ e.s * ((exp e.ℓ ^ e.s) ^ e.s * exp e.ℓ) := by
      have h := e.valid.n_le
      have h1 := Real.one_le_exp e.ell_pos.le
      have h2 := one_le_pow₀ (n := e.s) h1
      have h3 : (e.n:ℝ)^Fintype.card e.B ≤ exp e.ℓ ^ e.s :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) h _).trans (pow_le_pow_right₀ h1 e.valid.b_le)
      have h4 := (pow_le_pow_left₀ (by positivity) h3 (Fintype.card e.B)).trans
        (pow_le_pow_right₀ h2 e.valid.b_le)
      exact mul_le_mul h3 (mul_le_mul h4 e.cardJ (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
        Real.exp_le_exp]
      have h : (e.s:ℝ) + (e.s:ℝ)^2 + 1 ≤ e.k := by
        apply le_trans _ e.cube_k
        nlinarith only [e.s100, mul_le_mul_of_nonneg_right e.s100 (sq_nonneg (e.s:ℝ))]
      convert mul_le_mul_of_nonneg_right h e.ell_pos.le using 1 <;> ring

lemma setup_room {x : ℝ} (h : x ≤ (e.k:ℝ)*e.ℓ) :
    10 * ((e.k:ℝ)^(Fintype.card e.B + 1) + x) ≤ (e.k:ℝ)^10*e.ℓ := by
  have h1 := (pow_le_pow_right₀ e.k1
    (show Fintype.card e.B + 1 ≤ Fintype.card e.B + 10 by omega)).trans e.valid.ell_ge
  have h2 : 10 * (1 + (e.k:ℝ)) ≤ (e.k:ℝ)^10 := by
    apply le_trans _ (pow_le_pow_right₀ e.k1 (by decide : 2 ≤ 10))
    nlinarith only [e.k100]
  linarith only [h1, h, mul_le_mul_of_nonneg_right h2 e.ell_pos.le]

lemma deg_room : ((e.D e.B:ℕ):ℝ) + 1 ≤ (e.s:ℝ)^2 * e.k := by
  unfold Config.D
  push_cast
  have h : 200 * (Fintype.card e.B:ℝ) + 1 ≤ (e.s:ℝ)^2 := by
    nlinarith only [e.b_le_real, e.s1000]
  linarith only [mul_le_mul_of_nonneg_right h e.kPositive.le, e.k1]

lemma format_room (m : ℕ) (hm : m ≤ 3 * e.s) :
    ((e.s:ℝ)^2)^m ≤ exp ((e.s:ℝ)^3 / 2) := by
  calc
    _ ≤ (exp (e.s:ℝ)^2)^m := by gcongr; exact expMajorant _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      have h : (m:ℝ) ≤ 3 * e.s := by exact_mod_cast hm
      nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg e.s),
        mul_le_mul_of_nonneg_right e.s100 (sq_nonneg (e.s:ℝ)), sq_nonneg (e.s:ℝ)]

lemma headroom : 3 * ((e.k:ℝ)*e.ℓ) ≤ e.cap := by
  have h : 3 * (e.k:ℝ) ≤ (e.k:ℝ)^3 := by
    apply le_trans _ (pow_le_pow_right₀ e.k1 (by decide : 2 ≤ 3))
    nlinarith only [e.k100]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h e.ell_pos.le
lemma base_room : e.ℓ ≤ (e.k:ℝ)*e.ℓ :=
  le_mul_of_one_le_left e.ell_pos.le e.k1

lemma nudge_room {x : ℝ} (hx : x ≤ e.s) :
    max (e.k * e.ℓ) ((e.s:ℝ) + -100 * e.frameBound + x) + 1 ≤ e.cap := by
  rw [← max_add_add_right, max_le_iff]
  constructor <;> linarith only [e.headroom, e.base_room, e.s_le_ell, e.frame_room,
    e.s100, hx]
lemma tiny_room : e.tiny ≤ exp (-100 * e.frameBound) := by
  apply Real.exp_le_exp.mpr
  have h : 100 * (e.s:ℝ)^200 ≤ (e.s:ℝ)^250 :=
    calc
      _ ≤ (e.s:ℝ) * (e.s:ℝ)^200 := mul_le_mul_of_nonneg_right e.s100 (by positivity)
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ e.s1 (by decide)
  unfold Config.frameBound
  linarith only [h]

lemma k_width : (e.k:ℝ) * (e.D e.B:ℝ) ≤ e.quota := by
  have hd : (e.D e.B:ℝ) ≤ (e.k:ℝ)^2 := by
    rw [sq]
    exact (le_add_of_nonneg_right zero_le_one).trans
      (e.deg_room.trans (mul_le_mul_of_nonneg_right e.k_ge_sq e.kPositive.le))
  calc
    _ ≤ (e.k:ℝ) * (e.k:ℝ)^2 := mul_le_mul_of_nonneg_left hd e.kPositive.le
    _ ≤ e.cap := by rw [← pow_succ']; exact le_mul_of_one_le_right (by positivity) e.ellScale.2.2
    _ ≤ _ := e.cap_le_quota

lemma shift_room : (e.D e.B:ℝ) * (e.cap + 3) ≤ e.quota := by
  have hd : (e.D e.B:ℝ) ≤ (e.k:ℝ)^2 := by
    rw [sq]
    exact (le_add_of_nonneg_right zero_le_one).trans
      (e.deg_room.trans (mul_le_mul_of_nonneg_right e.k_ge_sq e.kPositive.le))
  have hc : e.cap + 3 ≤ (e.k:ℝ)*e.cap := by
    have h : 100 ≤ e.cap := (e.k100.trans e.ell_ge_k).trans e.ell_le_cap
    linarith only [h, mul_le_mul_of_nonneg_right e.k100 e.cap_pos.le]
  calc
    _ ≤ (e.k:ℝ)^2 * (e.k * e.cap) := mul_le_mul hd hc (by linarith [e.cap_pos]) (sq_nonneg _)
    _ = (e.k:ℝ)^6 * e.ℓ := by unfold cap; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.k1 (by decide : 6 ≤ 10)) e.ell_pos.le

lemma gas_room {a b : ℝ} (hb : b ≤ a) (ha : 2 ≤ a) :
    ((6 * Fintype.card e.B + 4 : ℕ):ℝ) * (a + b + 2) ≤ (e.s:ℝ)^2 * a := by
  calc
    _ ≤ ((6 * Fintype.card e.B + 4 : ℕ):ℝ) * (3*a) :=
      mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      push_cast
      nlinarith only [e.s100,e.b_le_real]

lemma precision_margin : 8 * ((e.k:ℝ)^20 * e.ℓ) ≤ e.goodPrec := by
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ e.ell_pos.le
  calc
    _ ≤ (e.k:ℝ) * (e.k:ℝ)^20 := mul_le_mul_of_nonneg_right
      ((by norm_num : (8:ℝ) ≤ 100).trans e.k100) (by positivity)
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ e.k1 (by decide)
lemma quota_margin : e.quota ≤ (e.k:ℝ)^20 * e.ℓ :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.k1 (by decide : 10 ≤ 20)) e.ell_pos.le
lemma gas_margin : (e.s:ℝ)^2 * e.quota ≤ e.goodPrec/4 := by
  have h : (e.s:ℝ)^2 * e.quota ≤ (e.k:ℝ)^20 * e.ℓ := by
    apply le_trans (mul_le_mul_of_nonneg_right e.k_ge_sq e.quota_pos.le)
    unfold quota
    rw [← mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.k1 (by decide)) e.ell_pos.le
  linarith only [e.precision_margin, h, e.quota_margin, e.quota_pos]

end Layout
end OAI.NumberTheory.Transcendence.Mobile
