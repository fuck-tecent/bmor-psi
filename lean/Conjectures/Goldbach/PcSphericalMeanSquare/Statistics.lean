import Conjectures.Goldbach.PcSphericalMeanSquare.Residual

namespace SphMS.SpherePC
noncomputable section
open Finset Function Real Filter PCSphere PCDist
variable {h b d K : ℕ} {A c m : ℝ}

def logX (b h : ℕ) := log (↑(b^h:ℕ):ℝ)
def tailE (b h : ℕ) (A c : ℝ) := A * exp (-c * sqrt (logX b h))

theorem logX_pos (hb : 100 ≤ b) (hp : 0 < h) : 0 < logX b h :=
  log_pos (Nat.one_lt_cast.mpr (one_lt_pow₀ (show 1 < b by omega) hp.ne'))

theorem tail_small (hb : 100 ≤ b) (ha : 0 < A) (hc : 0 < c) (hm : 0 < m) :
    ∀ᶠ h : ℕ in atTop, tailE b h A c ≤ m/4 := by
  have hl : 0 < log b := log_pos (by exact_mod_cast (show 1 < b by omega))
  obtain ⟨N,hN⟩ := exists_nat_gt (((A/(m/4))/c)^2/log b)
  filter_upwards [eventually_ge_atTop N] with h hh
  have he : ((A/(m/4))/c)^2 ≤ logX b h := by
    rw [logX,Nat.cast_pow,log_pow]
    exact (div_le_iff₀ hl).mp (hN.le.trans (Nat.cast_le.mpr hh))
  have ht : A/(m/4) ≤ c * sqrt (logX b h) := by
    rw [mul_comm,← div_le_iff₀ hc]
    exact le_sqrt_of_sq_le he
  unfold tailE
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm,← div_le_iff₀ (by positivity)]
  linarith [add_one_le_exp (c * sqrt (logX b h))]

def errW (b d : ℕ) {h : ℕ} (hp : 0 < h) (σ : Fin h → ℤ) (l r : Fin h → ℕ) (e : ℤ) :=
  W_of b d σ l r e - sing_of b d hp σ l r e

def errR (b d : ℕ) {h : ℕ} (hp : 0 < h) (σ : Fin h → ℤ) (l r : Fin h → ℕ) (e : ℤ) :=
  logX b h ^ 2 * R_of b d σ l r e / ((box_of b d σ l r).card : ℝ) -
    sing_of b d hp σ l r e * J_of b d σ l r e

def errSq (b d : ℕ) {h : ℕ} (hp : 0 < h) (σ : Fin h → ℤ) (l : Fin h → ℕ) (e : ℤ) (r) :=
  if N_of b d σ l r e = 0 then 0 else (errW b d hp σ l r e)^2 + (errR b d hp σ l r e)^2

def Approx (b d K h : ℕ) (A c : ℝ) :=
  ∀ (hp : 0 < h) (σ : Fin h → ℤ) (l r : Fin h → ℕ) (e : ℤ),
    (∀ i, σ i = 1 ∨ σ i = -1) → (∀ i, r i ≤ K) → (∀ i, Caps b d K (l i)) →
    (e = -1 ∨ e = 1) → N_of b d σ l r e ≠ 0 →
    |errW b d hp σ l r e - D_of b d σ l r e| ≤ tailE b h A c ∧
    |errR b d hp σ l r e - D_w_of b d σ l r e| ≤ tailE b h A c

theorem approximation (hc : Cases b d K) (hm : 0 < m) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ h : ℕ in atTop,
      Approx b d K h A c ∧ tailE b h A c ≤ m/4 := by
  have hb := base_large hc
  obtain ⟨A,c,H,ha,hc',_,hmain⟩ := pointwise_WR_main b hb
  refine ⟨A,c,ha,hc',?_⟩
  filter_upwards [eventually_ge_atTop H,tail_small hb ha hc' hm] with h hh ht
  exact ⟨fun hp σ l r e => hmain d K h hp σ l r e hh hc,ht⟩

theorem sq_close {x y E : ℝ} (he : |x-y| ≤ E) : x^2 ≤ 2*y^2 + 2*E^2 := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at ht
  nlinarith [sq_nonneg (x-2*y)]

theorem err_le (happ : Approx b d K h A c) (hp : 0 < h)
    {σ : Fin h → ℤ} {l r : Fin h → ℕ} {e : ℤ}
    (hs : ∀ i, σ i = 1 ∨ σ i = -1) (hr : ∀ i, r i ≤ K)
    (hl : ∀ i, Caps b d K (l i)) (he : e = -1 ∨ e = 1) :
    errSq b d hp σ l e r ≤ 2*(resid b d σ l e false r + resid b d σ l e true r) +
      4 * tailE b h A c ^ 2 := by
  by_cases hn : N_of b d σ l r e = 0
  · simp only [errSq,resid,ite_eq_left hn,add_zero,mul_zero,zero_add]; positivity
  obtain ⟨hw,hR⟩ := happ hp σ l r e hs hr hl he hn
  simp only [errSq,resid,ite_eq_right hn,Bool.false_eq_true,ite_false,ite_true]
  linarith only [sq_close hw,sq_close hR]

def poorly (b d : ℕ) {h : ℕ} (hp : 0 < h) (σ : Fin h → ℤ) (l : Fin h → ℕ) (e : ℤ)
    (r : Fin h → ℕ) :=
  N_of b d σ l r e = 0 ∨ R_of b d σ l r e <
    (1/2:ℝ) * sing_of b d hp σ l r e * ((box_of b d σ l r).card:ℝ) / logX b h ^ 2

instance decPoorly (b d : ℕ) {h : ℕ} (hp : 0 < h) (σ : Fin h → ℤ) (l : Fin h → ℕ) (e : ℤ) :
    DecidablePred (poorly b d hp σ l e) := fun r => by unfold poorly; infer_instance

theorem cheb_point (hc : Cases b d K) (hm : 0 < m) (happ : Approx b d K h A c)
    (ht : tailE b h A c ≤ m/4) (hp : 0 < h)
    {σ : Fin h → ℤ} {l r : Fin h → ℕ} {e : ℤ}
    (hs : ∀ i, σ i = 1 ∨ σ i = -1) (hr : ∀ i, r i ≤ K)
    (hl : ∀ i, Caps b d K (l i)) (he : e = -1 ∨ e = 1)
    (hlb : N_of b d σ l r e ≠ 0 → m ≤ sing_of b d hp σ l r e) :
    (if poorly b d hp σ l e r then (1:ℝ) else 0) ≤
    (if N_of b d σ l r e = 0 then 1 else 0) + (4/m)^2 * resid b d σ l e false r := by
  by_cases hn : N_of b d σ l r e = 0
  · simp [poorly,hn,resid]
  by_cases hb : poorly b d hp σ l e r
  swap
  · simp only [ite_eq_right hn,ite_eq_right hb,zero_add]
    exact mul_nonneg (sq_nonneg _) (resid_nn ..)
  obtain ⟨hw,_⟩ := happ hp σ l r e hs hr hl he hn
  have hL := logX_pos (base_large hc) hp
  have hB := box_card_pos hc hs hr hl
  have hb' := (lt_div_iff₀ (sq_pos_of_pos hL)).mp (Or.resolve_left hb hn)
  have hu : W_of b d σ l r e < 1/2 * sing_of b d hp σ l r e :=
    (W_le_scaled_R hc hp hs hr hl he).trans_lt
      ((div_lt_iff₀ (Nat.cast_pos.mpr hB)).mpr (by rw [mul_comm]; exact hb'))
  unfold errW at hw
  have hx : m/4 ≤ -D_of b d σ l r e := by linarith only [ht,(abs_le.mp hw).1,hlb hn,hu]
  simp only [ite_eq_left hb,ite_eq_right hn,zero_add,resid,Bool.false_eq_true,ite_false]
  rw [← mul_pow]
  have hy : 1 ≤ (4/m)*(-D_of b d σ l r e) := by
    rw [div_mul_eq_mul_div,one_le_div hm]; linarith
  simpa only [mul_neg,neg_sq] using (one_le_pow₀ hy : 1 ≤ ((4/m)*(-D_of b d σ l r e))^2)

end
end SphMS.SpherePC
