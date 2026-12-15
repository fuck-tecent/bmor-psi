import Conjectures.Goldbach.PcSphericalMeanSquare.Kept

namespace SphMS.SpherePC.Cfg
noncomputable section
open Finset Function CarryGap Real Filter PCSphere
variable {h : ℕ} (a : Cfg h)
variable {D M : ℝ} {W V : ℕ → ℝ} {σ : Fin h → ℤ} {e : ℤ}

theorem poly_pos (D) (hm : 0 < M) : 0 < poly D M 1 := by
  unfold poly keptCost budget
  positivity

theorem poly_le (D) (hm : 0 < M) {x : ℝ} (hx : 1 ≤ x) :
    poly D M x ≤ poly D M 1 * x^9 := by
  have h1 : 1 ≤ x^9 := one_le_pow₀ hx
  have h2 : x ≤ x^9 := le_self_pow₀ hx (by decide)
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg D)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ D^2*M by positivity)
  unfold poly keptCost budget
  linarith only [h1,h3,h4]

def cost (D M c : ℝ) := 3 * poly D M 1 * ((Nat.factorial 10:ℝ) / c^10)

theorem cost_pos (D) {c : ℝ} (hm : 0 < M) (hc : 0 < c) : 0 < cost D M c := by
  have := poly_pos D hm
  unfold cost; positivity

theorem pay_poly (D) (hm : 0 < M) {c x s : ℝ} (hc : 0 < c) (hs : 1 ≤ s) (hx : s ≤ x) :
    (2*s+1) * (exp (-c*x)*poly D M x) ≤ cost D M (c/2) * exp (-(c/2)*s) := by
  have hx1 := hs.trans hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hP : 0 ≤ poly D M x := by unfold poly keptCost budget; positivity
  have hQ := poly_pos D hm
  have hE : x^10 ≤ ((Nat.factorial 10:ℝ) / (c/2)^10) * exp (c/2*x) := by
    have ht := pow_div_factorial_le_exp (c/2*x) (by positivity) 10
    rw [mul_pow,div_le_iff₀ (by positivity)] at ht
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (x^10),mul_comm (Nat.factorial 10:ℝ)]
    exact ht
  calc
    _ ≤ (3*x) * (exp (-c*x)*(poly D M 1 * x^9)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (poly_le D hm hx1)
        (exp_pos _).le) (by positivity) (by positivity)
    _ = 3 * poly D M 1 * (x^10 * exp (-c*x)) := by ring
    _ ≤ 3 * poly D M 1 * (((Nat.factorial 10:ℝ) / (c/2)^10) * exp (c/2*x) * exp (-c*x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE (exp_pos _).le) (by positivity)
    _ = cost D M (c/2) * exp (-(c/2)*x) := by
      rw [mul_assoc _ (exp _) (exp _),← exp_add,show c/2*x + -c*x = -(c/2)*x by ring]
      unfold cost; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hx (by linarith))) (cost_pos _ hm (by positivity)).le

def decay (b K : ℕ) (t : Tune) := mainRate b K t / 2

theorem decay_pos (b K t) : 0 < decay b K t := half_pos (mainRate_pos ..)

theorem shell_estimate (t : Tune) (hc : a.cutoff = t.T) (hd : t.early a.b a.d h)
    (hh : 2*t.k^2 ≤ h) (h4 : 4000000 ≤ h) (hJ : (1-delta)*h ≤ a.J.card)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1)
    (hW : Estimate a.b h D W) (hV : Estimate a.b h D V)
    (hm : a.Pay M) (hf : t.Normal a.b h (fun x => W x - V x))
    {s : ℕ} (hs : 1 ≤ s) (hj : s ≤ a.J.card) (hp : (a.J.card:ℝ)*a.p = s) :
    mean (shell a.K a.J a.o s) (a.lossSq σ e W V) ≤
      cost D M (decay a.b a.K t) * exp (-decay a.b a.K t * s) := by
  obtain ⟨A,B,C,hz⟩ := a.zones h4 hJ
  refine le_trans ?_ ((a.condition hj hp (a.major A B σ e W V D)
    (fun r _ => a.major_nn ..)).trans ?_)
  · refine mean_le fun r hr => a.loss_le hz hσ he hW hV (mem_filter.mp hr).1 ?_
    rw [(mem_filter.mp hr).2.2]; exact hs
  · refine (mul_le_mul_of_nonneg_left (a.major_av t hc hd hh hz hσ e hW hV hm hf)
      (by positivity : 0 ≤ 2*(s:ℝ)+1)).trans ?_
    exact pay_poly D hm.pos (mainRate_pos ..) (Nat.one_le_cast.mpr hs) (hz.ph hp).1

theorem B_box_eq (hs : ∀ i, σ i = 1 ∨ σ i = -1) (he : e = -1 ∨ e = 1)
    {r} (hr : r ∈ grid a.mdl.plans) (W V) :
    a.B σ e r W V = B_box a.b a.d σ a.l r e W V := by
  refine mean_eq (s:=a.box σ r) ?_
  intro x hx
  have hY : 0 ≤ a.Y σ e r x := (mem_box_bounds a.base hs (a.valid hr) a.caps he hx).2.1
  exact congrArg (W (PCDist.value a.b x) * ·) (ite_eq_left hY)

end
end SphMS.SpherePC.Cfg
