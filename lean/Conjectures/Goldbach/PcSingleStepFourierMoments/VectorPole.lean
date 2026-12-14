import Conjectures.Goldbach.PcSingleStepFourierMoments.Scalar

noncomputable section
namespace PCMom
open Finset Real

structure Two (m : ℕ) (u v : ℝ) (X : ℝ → ℝ) : Prop where
  un : 0 ≤ u
  vn : 0 ≤ v
  low : (m:ℝ) ≤ (m+1:ℝ)*(u^2+v^2)
  high : (m-1:ℝ)*(u^2+v^2) ≤ m
  xn : ∀ x, 0 ≤ X x
  per : ∀ x : ℝ, ∀ k : ℤ, X (x+k) = X x
  upper : ∀ x, X x ≤ G m x*u + G m (x+1/2)*v
  left : ∀ x, G m x*u ≤ X x + G m (x+1/2)*v
  right : ∀ x, G m (x+1/2)*v ≤ X x + G m x*u

variable {b m q r M : ℕ} {u v : ℝ} {X : ℝ → ℝ}
def shiftH (X : ℝ → ℝ) (x : ℝ) : ℝ := X (x+1/2)
theorem gperiod (m : ℕ) (x : ℝ) (k : ℤ) : G m (x+k) = G m x :=
  congrArg norm (Kper _ _ _)
theorem gtwice (m : ℕ) (x : ℝ) : G m (x+1/2+1/2) = G m x := by
  rw [show x+1/2+1/2=x+↑(1:ℤ) by push_cast; ring,gperiod]

theorem Two.swap (h : Two m u v X) : Two m v u (shiftH X) := by
  refine ⟨h.vn,h.un,?_,?_,fun x => h.xn _,?_,?_,?_,?_⟩
  · rw [add_comm (v^2)]
    exact h.low
  · rw [add_comm (v^2)]
    exact h.high
  · intro x k
    rw [shiftH,shiftH,add_right_comm x (k:ℝ),h.per]
  · intro x
    simpa only [shiftH,gtwice,add_comm (G m x*v)] using h.upper (x+1/2)
  · intro x
    simpa only [shiftH,gtwice] using h.right (x+1/2)
  · intro x
    simpa only [shiftH,gtwice] using h.left (x+1/2)

theorem Two.sq (h : Two m u v X) (hm : 99 ≤ m) : u^2+v^2 ≤ 1011/1000 := by
  have hp : (99:ℝ) ≤ m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (m:ℝ)-1)
  exact h.high.trans (by linarith)

theorem Two.near_sq (h : Two m u v X) {x F Z : ℝ}
    (hn : 0 ≤ F) (hf : F ≤ G m x) (hz : 0 ≤ Z) (hg : G m (x+1/2) ≤ Z) :
    F^2*u^2 - F*Z*(u^2+v^2) ≤ X x ^2 := by
  have hu := h.un
  have hv := h.vn
  have hi := (mul_le_mul_of_nonneg_right hf hu).trans ((h.left x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hg hv)))
  have ha := mul_le_mul_of_nonneg_left hi (show 0 ≤ F*u by positivity)
  have hb := sq_nonneg (F*u-X x)
  have hc := mul_nonneg (mul_nonneg hn hz) (sq_nonneg (u-v))
  linarith only [ha,hb,hc]

theorem Two.fall (h : Two m u v X) (hm : 99 ≤ m)
    (hb : 0 < b) (hmb : 24*b ≤ 25*m) (y : ℝ) (hy : |y| ≤ b/2)
    (hx : S (y/b) ≤ S (y/b+1/2)) : X (y/b)*|y| ≤ 11/10 := by
  have h1 := mul_le_mul_of_nonneg_right (PCMom.fall hb hmb hy le_rfl) h.un
  have h2 := mul_le_mul_of_nonneg_right (PCMom.fall hb hmb hy hx) h.vn
  have h3 := mul_le_mul_of_nonneg_right (h.upper (y/b)) (abs_nonneg y)
  have h4 : u+v ≤ 2 := by nlinarith only [h.sq hm,sq_nonneg (u-v)]
  linarith only [h1,h2,h3,h4]

def base (q r : ℕ) : ℝ := if r = 0 then cap (val q) else 0
def decay (r : ℕ) := if r = 0 then 0 else 1320
def side (p : Bool) (q r : ℕ) (X : ℝ → ℝ) (x : ℝ) :=
  if S x < S (x+1/2) ∨ (p = true ∧ S x = S (x+1/2)) then loss (val q) (X x) else base q r

theorem sidePeak (p : Bool) (h : Two m u v X) (hm : Odd m) (hm' : 99 ≤ m)
    (hM : 0 < M) (hM' : M ≤ m) (hq : 0 < q) (r : ℕ) :
    Peak m M q (decay r) (u^2) (u^2+v^2) (side p q r X) := by
  refine ⟨hq,Or.inr ⟨hm,hM'⟩,sq_nonneg _,by positivity,h.sq hm',
    fun he => (hM.ne' he).elim,?_,?_,?_,?_⟩
  · intro x k
    rw [side,side,speriod,add_right_comm x (k:ℝ),speriod,h.per]
  · intro x
    unfold side
    split
    · exact loss_cap (vp hq) (h.xn x)
    unfold base
    split
    · exact le_rfl
    · exact capNN (nn _)
  · intro hd b hb hmb y hy hz
    have hr : r ≠ 0 := fun he => hd (by simp [decay,he])
    rw [decay,ite_eq_right hr,side]
    split
    · rename_i hc
      exact loss_fade (vp hq) (h.xn _) hy
        (h.fall hm' hb hmb y hz (hc.elim (fun hh => hh.le) (fun hh => hh.2.le))) (by norm_num)
    · rw [base,ite_eq_right hr,fade]
      have := nn q
      positivity
  · intro x t F Z hx ht hn hf hz hg
    have hs := (farCos (hx.resolve_left hM.ne')).1
    rw [side,ite_eq_left (Or.inl hs)]
    have hh := mul_le_mul_of_nonneg_left (h.near_sq hn hf hz (hg.resolve_left hM.ne'))
      (sub_nonneg.mpr (Cmono (vp hq) ht))
    have hh' : P (X x) ≤ cap t + C t * X x ^ 2 :=
      young (h.xn x) ((vp hq).trans_le ht)
    unfold loss
    linarith only [hh,hh']

theorem two_sides (h : Two m u v X) (q r : ℕ) (x : ℝ) :
    side true q r X x + side false q r (shiftH X) (x+1/2) =
    loss (val q) (X x) + base q r := by
  have he : x+1/2+1/2 = x+↑(1:ℤ) := by push_cast; ring
  simp only [side,shiftH,he,speriod,h.per,Bool.false_eq_true,false_and,or_false,true_and]
  rcases lt_trichotomy (S x) (S (x+1/2)) with ha|ha|ha
  · rw [ite_eq_left (Or.inl ha),ite_eq_right ha.not_gt]
  · rw [ite_eq_left (Or.inr ha),ite_eq_right (not_lt.mpr ha.le)]
  · rw [ite_eq_left ha,ite_eq_right (not_or.mpr ⟨ha.not_gt,ha.ne'⟩),add_comm]

theorem vector_energy (h : Two m u v X) (hb : 0 < b)
    (t : ℝ) (hE : samples b t (fun x => (X x)^2) = (b:ℝ)/m)
    (q r : ℕ) :
    samples b t (fun x => P (X x)) =
    samples b t (side true q r X) + samples b (t+(b:ℝ)/2) (side false q r (shiftH X)) +
      C (val q)*((b:ℝ)/m) - b*base q r := by
  have he : ∀ j : ℕ, ((j:ℝ)+(t+(b:ℝ)/2))/b = ((j:ℝ)+t)/b+1/2 := by
    intro j
    field_simp
    ring
  unfold samples at *
  simp only [he]
  rw [← sum_add_distrib]
  simp only [two_sides h,loss,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,hE,sum_const,card_range,nsmul_eq_mul]
  ring

end PCMom
