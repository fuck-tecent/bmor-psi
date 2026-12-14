import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Budget
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout
open Real (exp log)
variable (e : Layout) [Big e]

lemma pow_gap {m n : ℕ} (h : m < n) : 1000 * (e.s:ℝ)^m ≤ (e.s:ℝ)^n := by
  apply le_trans _ (pow_le_pow_right₀ e.s1 h)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right e.s1000 (by positivity)

lemma length3 : ((6 * Fintype.card e.B + 4 : ℕ):ℝ) ≤ 10 * e.s := by
  push_cast
  linarith only [e.b_le_real, e.s1]

lemma degree_room :
    ((6 * Fintype.card e.B + 4 : ℕ):ℝ) * (e.D e.B:ℝ) ≤ exp ((e.s:ℝ)^3) * e.k := by
  have h : 2000 * (e.s:ℝ)^2 ≤ exp ((e.s:ℝ)^3) := by
    apply le_trans _ (expMajorant _)
    rw [pow_succ' (e.s:ℝ) 2]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply le_trans _ e.large
    linarith only [Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 100 by norm_num)]
  unfold Config.D
  rw [Nat.cast_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ e.kPositive.le
  push_cast
  have a := mul_le_mul e.length3 e.b_le_real (Nat.cast_nonneg _) (by positivity)
  push_cast at a
  linarith only [h, a]

lemma tick_room {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) :
    0 + ((d:ℝ)+1) * exp (-((e.s:ℝ)^3)) ≤ 1 := by
  rw [zero_add, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have h : 1 ≤ e.maxDepth := Real.one_le_exp (by positivity)
  calc
    _ ≤ 2 * e.maxDepth := by linarith only [hd,h]
    _ ≤ exp 1 * exp (2*(e.s:ℝ)^2) := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp 1]) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [e.pow_gap (by decide : 2 < 3), one_le_pow₀ (n := 2) e.s1]

lemma threshold_room :
    (((e.s:ℝ)^3)^10)^101 * (e.quota + e.quota) ≤ (e.k:ℝ)^20*e.ℓ := by
  have h : (((e.s:ℝ)^3)^10)^101 ≤ e.k := by
    rw [← pow_mul, ← pow_mul]
    apply le_trans _ e.valid.k_ge
    calc
      _ ≤ exp (e.s:ℝ) ^ (3*10*101 : ℕ) := by gcongr; exact expMajorant _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        apply le_trans _ (pow_le_pow_right₀ e.s1 (by decide : 2 ≤ 1000))
        rw [sq]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply le_trans _ e.large
        push_cast
        linarith only [Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 100 by norm_num)]
  calc
    _ ≤ (e.k:ℝ) * (e.k * e.quota) := mul_le_mul h
      (by linarith only [mul_le_mul_of_nonneg_right e.k100 e.quota_pos.le,e.quota_pos])
      (add_nonneg e.quota_pos.le e.quota_pos.le) e.kPositive.le
    _ = (e.k:ℝ)^12 * e.ℓ := by unfold quota; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.k1 (by decide)) e.ell_pos.le

lemma bits_cost (x : ℝ) (hx : x ≤ exp (e.k*e.ℓ)) {m : ℕ} (hm : m ≤ 4 * e.s) :
    exp (2 * (e.s:ℝ)^3) * x * (e.k:ℝ)^m ≤ exp ((e.k:ℝ)^2*e.ℓ) := by
  have hm' : (m:ℝ) ≤ 4 * e.s := by exact_mod_cast hm
  have hk : 4 * (e.s:ℝ) + 3 ≤ e.k := by nlinarith only [e.s100, e.k_ge_sq]
  have hc := e.cube_k.trans e.ell_ge_k
  have ha : (m:ℝ) * e.k ≤ 4 * (e.k:ℝ) * e.ℓ := by
    rw [mul_assoc]
    calc
      _ ≤ (4 * e.ℓ) * e.k := mul_le_mul_of_nonneg_right
        (by linarith only [e.s_le_ell,e.s100,hm']) e.kPositive.le
      _ = _ := by ring
  calc
    _ ≤ exp (2 * (e.s:ℝ)^3) * exp (e.k*e.ℓ) * exp (e.k:ℝ)^m := by
      apply mul_le_mul _ (pow_le_pow_left₀ e.kPositive.le (expMajorant _) m)
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_right e.k100 (mul_nonneg e.kPositive.le e.ell_pos.le)
      linarith only [hc, ha, e.base_room, h, e.ell_pos]

lemma mon_cost {m : ℕ} (hm : m ≤ 3 * e.s) :
    exp ((e.s:ℝ)^3) * (e.k:ℝ)^m ≤ exp e.quota := by
  apply le_trans _ (Real.exp_le_exp.mpr e.bits_room)
  have h := e.bits_cost 1 (Real.one_le_exp (mul_nonneg e.kPositive.le e.ell_pos.le))
    (show m ≤ 4 * e.s by omega)
  rw [mul_one] at h
  exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [show 0 ≤ (e.s:ℝ)^3 by positivity])) (by positivity)) h

lemma charge_margin {H g : ℝ} (h : 0 < H)
    (hg : g ≤ (e.s:ℝ)^2 * (H * exp ((e.s:ℝ)^3))) :
    e.stepPrec H/4 + g ≤ e.stepPrec H/2 := by
  have hx : 4 * (e.s:ℝ)^2 ≤ exp ((e.s:ℝ)^3) :=
    le_trans (by linarith only [e.pow_gap (by decide : 2 < 3), sq_nonneg (e.s:ℝ)]) (expMajorant _)
  have he : 4 * (e.s:ℝ)^2 * exp ((e.s:ℝ)^3) ≤ exp ((e.s:ℝ)^10) := by
    apply le_trans (mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _))
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [e.pow_gap (by decide : 3 < 10), show 0 ≤ (e.s:ℝ)^3 by positivity]
  unfold Config.stepPrec
  linarith only [hg,mul_le_mul_of_nonneg_right he h.le]

lemma toll_room :
    (e.D e.B:ℝ) * (e.cap + (e.ℓ + 5*e.s + 2) * 1 + ((3 * Fintype.card e.B:ℕ):ℝ) * 1)
      ≤ e.quota / 10 := by
  have hd : (e.D e.B:ℝ) ≤ (e.k:ℝ)^2 := by
    rw [sq]
    exact (le_add_of_nonneg_right zero_le_one).trans
      (e.deg_room.trans (mul_le_mul_of_nonneg_right e.k_ge_sq e.kPositive.le))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10), mul_assoc]
  calc
    _ ≤ (e.k:ℝ)^2 * (e.k * e.cap) := by
      apply mul_le_mul hd _ _ (sq_nonneg _)
      · push_cast
        linarith only [e.ell_le_cap, e.s_le_ell, e.b_le_real, e.s100,
          mul_le_mul_of_nonneg_right e.k100 e.cap_pos.le]
      · have := e.cap_pos
        have := e.ell_pos
        positivity
    _ = (e.k:ℝ)^6 * e.ℓ := by unfold cap; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.k1 (by decide)) e.ell_pos.le


lemma edge_room {d : ℕ} (hd : d < 20 * Fintype.card e.B * e.k) :
    (Fintype.card e.B:ℝ) * (((d:ℝ)+1) * (2*e.ℓ+3)) ≤ e.quota := by
  have h0 : (d:ℝ)+1 ≤ (e.D e.B:ℝ) := by
    have : d+1 ≤ e.D e.B := by
      unfold Config.D
      exact hd.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
    exact_mod_cast this
  have hc : 2*e.ℓ+3 ≤ 5*e.ℓ := by linarith only [e.ellScale.2.2]
  have hd2 : (e.D e.B:ℝ) ≤ (e.k:ℝ)^2 := by
    rw [sq]
    exact (le_add_of_nonneg_right zero_le_one).trans
      (e.deg_room.trans (mul_le_mul_of_nonneg_right e.k_ge_sq e.kPositive.le))
  have hp := e.ell_pos
  calc
    _ ≤ (e.k:ℝ) * ((e.k:ℝ)^2 * (e.k*e.ℓ)) := by
      apply mul_le_mul (e.b_le_real.trans e.k_ge_s) _ (by positivity) e.kPositive.le
      exact mul_le_mul (h0.trans hd2) (hc.trans (mul_le_mul_of_nonneg_right
        ((by norm_num : (5:ℝ) ≤ 100).trans e.k100) hp.le)) (by positivity) (by positivity)
    _ = (e.k:ℝ)^4 * e.ℓ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ e.k1 (by decide)) hp.le

lemma carry_room :
    let r := ⌈exp (5 * e.s : ℝ)⌉
    (((r + 1 - -r).toNat ^ Fintype.card e.B : ℕ) : ℝ)^2 ≤ exp ((e.s:ℝ)^3/2) := by
  intro r
  have hr : 0 ≤ r := Int.ceil_nonneg (Real.exp_nonneg _)
  have hrr : (r:ℝ) < exp (5*e.s) + 1 := Int.ceil_lt_add_one _
  have hl : ((r+1 - -r).toNat : ℝ) ≤ exp (6 * e.s) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ r + 1 - -r)]
    push_cast
    have he := mul_le_mul_of_nonneg_left
      (e.s100.trans (expMajorant _)) (Real.exp_nonneg (5 * (e.s:ℝ)))
    rw [← Real.exp_add, show 5 * (e.s:ℝ) + e.s = 6*e.s by ring] at he
    linarith only [he,hrr,Real.one_le_exp (show (0:ℝ) ≤ 5*e.s by positivity)]
  rw [Nat.cast_pow]
  apply le_trans (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hl (Fintype.card e.B)) 2)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right e.b_le_real (Nat.cast_nonneg e.s),
    e.pow_gap (by decide : 2 < 3), sq_nonneg (e.s:ℝ)]

lemma rank_room :
    (e.maxDepth + 2) * 4 * ((6 * Fintype.card e.B + 4 : ℕ):ℝ) *
      e.rankRatio * exp (2*(e.s:ℝ)^3) ≤ exp (-(((e.s:ℝ)^3)^12)) := by
  have ht : 1 ≤ e.maxDepth := Real.one_le_exp (by positivity)
  have h : (e.maxDepth + 2) * 4 * ((6 * Fintype.card e.B + 4 : ℕ):ℝ) ≤
      e.maxDepth * exp ((e.s:ℝ)^2) := by
    calc
      _ ≤ (3 * e.maxDepth) * 4 * (10*e.s) := by
        apply mul_le_mul _ e.length3 (by positivity) (by linarith only [ht])
        linarith only [ht]
      _ = e.maxDepth * (120*e.s) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by linarith only [ht])
        apply le_trans _ (expMajorant _)
        nlinarith only [e.s1000]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)) (Real.exp_nonneg _))
  unfold Config.maxDepth
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← pow_mul]
  have h36 := e.pow_gap (by decide : 3 * 12 < 50)
  linarith only [h36, e.pow_gap (by decide : 2 < 50), e.pow_gap (by decide : 3 < 50),
    show (0:ℝ) ≤ (e.s:ℝ)^50 by positivity]

lemma pay_room :
    (((e.s:ℝ)^3)^10)^100 * (1 + (e.s:ℝ)^2*3) ≤
      exp (-((e.s:ℝ)^3)) * (exp ((e.s:ℝ)^10) / 4 * e.mass / 2) := by
  have ha : (((e.s:ℝ)^3)^10)^100 ≤ exp ((e.s:ℝ)^2) := by
    rw [← pow_mul, ← pow_mul]
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (expMajorant _) _)
    rw [← Real.exp_nat_mul,Real.exp_le_exp,sq]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply le_trans _ e.large
    push_cast
    linarith only [Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 100 by norm_num)]
  have hb : (1 + (e.s:ℝ)^2*3) * 8 ≤ exp ((e.s:ℝ)^3) := by
    apply le_trans _ (expMajorant _)
    linarith only [e.pow_gap (by decide : 2 < 3), one_le_pow₀ (n := 2) e.s1]
  have hc : exp ((e.s:ℝ)^2) * exp ((e.s:ℝ)^3) ≤
      exp (-((e.s:ℝ)^3)) * (exp ((e.s:ℝ)^10) * e.mass) := by
    unfold Config.mass
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [e.pow_gap (by decide : 2 < 10), e.pow_gap (by decide : 3 < 10),
      show 0 ≤ (e.s:ℝ)^10 by positivity]
  linarith only [(mul_le_mul ha hb (by positivity) (Real.exp_nonneg _)).trans hc]

lemma tile_room {N : ℕ} (h : (N : ℝ) ≤ exp (((Fintype.card e.B : ℝ)^2 +
    Fintype.card e.B) * (7*e.frameBound+5) + (5 * e.s + 5))) :
    log (((N ^ (6 * Fintype.card e.B + 4) : ℕ) : ℝ)) ^ 4 ≤ log e.k := by
  have ha : (Fintype.card e.B : ℝ)^2 + Fintype.card e.B ≤ (e.s:ℝ)^3 := by
    linarith only [e.b_le_real, pow_le_pow_left₀ (Nat.cast_nonneg _) e.b_le_real 2,
      le_self_pow₀ e.s1 (by decide : 2 ≠ 0),e.pow_gap (by decide : 2 < 3),e.s1]
  have hb : 7*e.frameBound+5 ≤ (e.s:ℝ)^201 := by
    unfold Config.frameBound
    linarith only [one_le_pow₀ (n := 200) e.s1,e.pow_gap (by decide : 200 < 201)]
  have hlog : log N ≤ (e.s:ℝ)^205 := by
    have hs := mul_le_mul ha hb (by unfold Config.frameBound; positivity) (by positivity)
    rw [← pow_add] at hs
    have hx : 5*(e.s:ℝ)+5 ≤ (e.s:ℝ)^(3+201) := by
      have hg := e.pow_gap (by decide : 1 < 3 + 201)
      rw [pow_one] at hg
      linarith only [hg,e.s1]
    rcases Nat.eq_zero_or_pos N with he|he
    · rw [he,Nat.cast_zero,Real.log_zero]
      positivity
    linarith only [(Real.log_le_iff_le_exp (Nat.cast_pos.mpr he)).mpr h, hs,hx,e.pow_gap (by decide : 3+201 < 205),
      show 0 ≤ (e.s:ℝ)^(3+201) by positivity]
  have hlen : ((6 * Fintype.card e.B + 4 : ℕ):ℝ) ≤ (e.s:ℝ)^2 :=
    e.length3.trans (by nlinarith only [e.s100])
  have hs := mul_le_mul hlen hlog (Real.log_natCast_nonneg _) (sq_nonneg _)
  rw [← pow_add] at hs
  apply le_trans _ ((Real.le_log_iff_exp_le e.kPositive).mpr e.valid.k_ge)
  rw [Nat.cast_pow,Real.log_pow]
  apply le_trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N)) hs 4)
  rw [← pow_mul]
  exact pow_le_pow_right₀ e.s1 (by decide)

end OAI.NumberTheory.Transcendence.Mobile.Layout
