import Conjectures.Goldbach.GmxRoughFifthMass.WeightCore

/-! Kernel-checked interval arithmetic for converting the residual mass R
to the required coefficient. The input R is before removing proper powers.
The lower bounds on R in the data are obligations of the Fourier sieve. -/
namespace Conjectures.Goldbach.GmxRoughFifthMass
open Real

noncomputable def loss (L : ℝ) : ℝ :=
  (1387/1000 + 2*L*exp (-(L/6))) * exp (-(L/2)) + L*exp (-L)
noncomputable def coefficient (L R : ℝ) : ℝ := L * (R/(61/50) - loss L)

/-- Rational majorant for the negative exponential. -/
theorem exp_inv_binomial {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    exp (-x) ≤ (1+x/n)⁻¹ ^ n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.exp_neg, inv_pow]
  apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
  calc
    _ ≤ exp (x/n) ^ n := by
      gcongr
      simpa only [add_comm] using Real.add_one_le_exp (x/n)
    _ = _ := by rw [← exp_nat_mul, mul_div_cancel₀ _ hp.ne']

theorem loss_upper {L u E : ℝ} (h0 : 0 ≤ L) (hu : L ≤ u)
    (he : exp (-(L/6)) ≤ E) :
    loss L ≤ (1387/1000 + 2*u*E)*E^3 + u*E^6 := by
  have hp : 0 ≤ E := (exp_pos _).le.trans he
  have hu0 : 0 ≤ u := h0.trans hu
  unfold loss
  have h3 : exp (-(L/2)) = exp (-(L/6))^3 := by rw [← exp_nat_mul]; congr 1; norm_num; ring
  have h6 : exp (-L) = exp (-(L/6))^6 := by rw [← exp_nat_mul]; congr 1; norm_num; ring
  rw [h3,h6]
  gcongr

theorem required_upper {L a b : ℝ} (ha : a ≤ L) (hb : Real.log 2 ≤ b)
    (hba : b < a) : required L ≤ 2*(b*a/(a-b))^2 := by
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hbp := h2.trans_le hb
  have hap := hbp.trans hba
  have hlp := hap.trans_le ha
  have hd : 0 < 1 - Real.log 2/L :=
    sub_pos.mpr ((div_lt_one hlp).mpr (by linarith))
  unfold required
  have h : Real.log 2 / (1-Real.log 2/L) ≤ b*a/(a-b) := by
    rw [div_le_div_iff₀ hd (sub_pos.mpr hba)]
    have hm : Real.log 2 / L ≤ b/a :=
      by gcongr
    calc
      _ ≤ b * (a-b) := mul_le_mul_of_nonneg_right hb (by linarith)
      _ = b*a*(1-b/a) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hm 1) (by positivity)
  gcongr

namespace Grid
def Q : ℕ := 10^24
def J : ℕ := 693147181*10^15
def margin : ℕ := 57*10^21

structure Row where
  a : ℕ
  b : ℕ
  r : ℕ
  e : ℕ
  d : ℕ
  t : ℕ

def Row.ok (z : Row) : Bool :=
  decide (J < z.a ∧ z.a < z.b ∧
    Q*(96*Q)^16 ≤ z.e * (96*Q+z.a)^16 ∧
    1387*z.e^3*Q^4 + 2000*z.b*z.e^4*Q^2 + 1000*z.b*z.e^6 ≤ 1000*z.d*Q^6 ∧
    2*(J*z.a)^2 ≤ z.t*Q*(z.a-J)^2 ∧
    z.a*61*z.d + (z.t+margin)*61*Q ≤ z.a*50*z.r)

def check : ℕ → List Row → Bool
  | a, [] => decide (800*Q ≤ a)
  | a, z :: zs => (a == z.a) && z.ok && check z.b zs

noncomputable def val (n : ℕ) := (n:ℝ) / Q

theorem qpos : (0:ℝ) < Q := by norm_num [Q]
theorem jbound : Real.log 2 ≤ val J := by
  unfold val J Q
  norm_num
  linarith [Real.log_two_lt_d9]

lemma majorize_exp (a e : ℕ) (h : Q*(96*Q)^16 ≤ e * (96*Q+a)^16)
    {L : ℝ} (hl : val a ≤ L) : exp (-(L/6)) ≤ val e := by
  have hq := qpos
  have h' : (Q:ℝ)*(96*(Q:ℝ))^16 ≤ (e:ℝ) * (96*(Q:ℝ)+(a:ℝ))^16 := by exact_mod_cast h
  have ha : 0 ≤ val a := by unfold val; positivity
  calc
    _ ≤ exp (-(val a/6)) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ (1+val a/6/(16:ℕ))⁻¹ ^ (16:ℕ) := exp_inv_binomial (by positivity) _ (by decide)
    _ = (96*(Q:ℝ))^16 / (96*(Q:ℝ)+(a:ℝ))^16 := by
      rw [← div_pow]
      congr 1
      unfold val
      push_cast
      field_simp
      ring
    _ ≤ val e := by
      rw [val, div_le_div_iff₀ (by positivity) hq, mul_comm _ (Q:ℝ)]
      exact h'

lemma majorize_loss (b e d : ℕ)
    (h : 1387*e^3*Q^4 + 2000*b*e^4*Q^2 + 1000*b*e^6 ≤ 1000*d*Q^6) :
    (1387/1000 + 2*val b*val e)*(val e)^3 + val b*(val e)^6 ≤ val d := by
  have hq := qpos
  have h' : 1387*(e:ℝ)^3*(Q:ℝ)^4 + 2000*b*(e:ℝ)^4*(Q:ℝ)^2 +
      1000*b*(e:ℝ)^6 ≤ 1000*d*(Q:ℝ)^6 := by exact_mod_cast h
  unfold val
  field_simp
  linarith only [h']

lemma majorize_required (a t : ℕ) (hJ : J < a)
    (h : 2*(J*a)^2 ≤ t*Q*(a-J)^2) : 2*(val J*val a/(val a-val J))^2 ≤ val t := by
  have hq := qpos
  have h' : 2*((J:ℝ)*(a:ℝ))^2 ≤ (t:ℝ)*(Q:ℝ)*((a-J:ℕ):ℝ)^2 := by exact_mod_cast h
  rw [Nat.cast_sub hJ.le] at h'
  have hp : (J:ℝ) < a := by exact_mod_cast hJ
  have hp' := sub_pos.mpr hp
  have heq : val J*val a/(val a-val J) = (J:ℝ)*a/(Q*((a:ℝ)-J)) := by
    unfold val
    rw [← sub_div]
    field_simp
  rw [heq, val]
  field_simp
  linarith only [h']

lemma close_row (a r d t : ℕ)
    (h : a*61*d + (t+margin)*61*Q ≤ a*50*r) :
    val t + 57/1000 ≤ val a * (val r / (61/50) - val d) := by
  have hq := qpos
  have h' : (a:ℝ)*61*d + ((t:ℝ)+margin)*61*Q ≤ (a:ℝ)*50*r := by exact_mod_cast h
  have hm : (margin:ℝ) = 57/1000 * Q := by norm_num [margin, Q]
  rw [hm] at h'
  unfold val
  field_simp
  linarith only [h']

theorem row_sound {z : Row} (hz : z.ok = true)
    {L R : ℝ} (ha : val z.a ≤ L) (hb : L ≤ val z.b) (hr : val z.r ≤ R) :
    required L + 57/1000 ≤ coefficient L R := by
  obtain ⟨hj,_,he,hd,ht,hm⟩ := of_decide_eq_true hz
  have hq := qpos
  have hja : val J < val z.a := (div_lt_div_iff_of_pos_right hq).mpr (by exact_mod_cast hj)
  have hap : 0 < val z.a := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le jbound |>.trans hja
  have hl := (hap.le.trans ha)
  have ht' := (required_upper ha jbound hja).trans (majorize_required _ _ hj ht)
  have hd' := (loss_upper hl hb (majorize_exp _ _ he ha)).trans (majorize_loss _ _ _ hd)
  have hclose := close_row _ _ _ _ hm
  have hpos : 0 ≤ val z.r / (61/50) - val z.d := by
    have ht0 : 0 ≤ val z.t := by unfold val; positivity
    exact nonneg_of_mul_nonneg_right (by linarith only [ht0, hclose]) hap
  refine (add_le_add_left ht' _).trans (hclose.trans ?_)
  unfold coefficient
  exact mul_le_mul ha (by linarith only [hr,hd']) hpos hl

/-- One residual inequality per logarithmic interval. No conditions on R
outside the half-open interval of the corresponding row. -/
def MassBound (zs : List Row) (L R : ℝ) : Prop :=
  ∀ z ∈ zs, val z.a ≤ L → L < val z.b → val z.r ≤ R

theorem check_sound (zs : List Row) {a : ℕ} (h : check a zs = true)
    {L R : ℝ} (ha : val a ≤ L) (hb : L < 800) (hr : MassBound zs L R) :
    required L + 57/1000 ≤ coefficient L R := by
  induction zs generalizing a with
  | nil =>
    have h' : 800*Q ≤ a := of_decide_eq_true h
    have hq := qpos
    have h'' : 800 ≤ val a := (le_div_iff₀ hq).mpr (by exact_mod_cast h')
    linarith
  | cons z zs ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl,hz⟩,hs⟩
    by_cases he : L < val z.b
    · exact row_sound hz ha he.le (hr z (by simp) ha he)
    · exact ih hs (le_of_not_gt he) (fun y hy => hr y (List.mem_cons_of_mem _ hy))

end Grid
end Conjectures.Goldbach.GmxRoughFifthMass
