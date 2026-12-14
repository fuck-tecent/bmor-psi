import Conjectures.Goldbach.BwSphereMeanSquare.Bracket
import Conjectures.Goldbach.BwSphereMeanSquare.Tail
namespace Sphere
open Finset Real GoldbachDensity
noncomputable section
variable {b m N : ℕ} {C X H o Y A : ℝ}

def root (X : ℝ) := exp (log X/64)
lemma root_one (hx : 1 ≤ X) : 1 ≤ root X :=
  one_le_exp (div_nonneg (log_nonneg hx) (by norm_num))
lemma root_eq (hx : 0 < X) :
    root X ^ 16 = cut X ∧ root X ^ 32 = √X ∧ root X ^ 64 = X := by
  have h1 : root X ^ 16 = cut X := by
    unfold root cut
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring
  have h2 : root X ^ 32 = √X := by
    rw [show (32:ℕ) = 16*2 from rfl,pow_mul,h1,cut_sq hx]
  exact ⟨h1,h2,by rw [show (64:ℕ) = 32*2 from rfl,pow_mul,h2,sq_sqrt hx.le]⟩

def TailBound (A : ℝ) := ∀ (m P : ℕ), 0 < m → Even m → 0 < P →
  |S m - truncatedSingular m P| ≤ A*(m:ℝ)^((1:ℝ)/128)/√P

lemma root_H (v : Scale b C X H) : root X ≤ H := by
  have h := root_one (show 1 ≤ X by linarith [v.hx])
  exact (le_self_pow₀ h (by decide : (32:ℕ) ≠ 0)).trans ((root_eq v.xp).2.1.le.trans v.hH)

lemma root_Q (v : Scale b C X H) :
    0 < SpBWA.Q H ∧ root X ^ 2 ≤ 2 * √(SpBWA.Q H) := by
  have hy : 1 ≤ root X := root_one (by linarith [v.hx])
  have hq : root X ^ 8 ≤ H ^ ((1:ℝ)/4) := by
    unfold root
    rw [← exp_nat_mul,rpow_def_of_pos v.hp,exp_le_exp]
    push_cast
    linarith [v.lh]
  have hQ : 0 < SpBWA.Q H := Nat.floor_pos.mpr ((one_le_pow₀ hy).trans hq)
  have hQ' : 1 ≤ (SpBWA.Q H:ℝ) := by exact_mod_cast hQ
  have ht : root X ^ 8 < (SpBWA.Q H:ℝ)+1 := hq.trans_lt (Nat.lt_floor_add_one _)
  have ht' : root X ^ 4 ≤ root X ^ 8 := pow_le_pow_right₀ hy (by decide)
  refine ⟨hQ,?_⟩
  have he : (root X ^ 2)^2 ≤ (2 * √(SpBWA.Q H))^2 := by
    rw [← pow_mul,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    norm_num
    linarith
  exact le_of_sq_le_sq he (by positivity)

lemma delta_bound (v : Scale b C X H) (g : Good C X m) (ha : 0 < A)
    (hs : TailBound A) (hy : 1 ≤ Y) (hy' : Y ≤ root X) :
    delta H m ≤ 2*A / Y := by
  have hm := v.xp.trans_le g.lo
  have hr : (m:ℝ)^((1:ℝ)/128) ≤ root X := by
    rw [rpow_def_of_pos hm,root,exp_le_exp]
    linarith [v.logUpper hm g.hi]
  obtain ⟨hq,hq'⟩ := root_Q v
  have hp : 0 < Y := by linarith
  have hrp := hp.trans_le hy'
  apply (hs m _ (by exact_mod_cast hm) g.ev hq).trans
  rw [div_le_div_iff₀ (by positivity) hp]
  calc
    _ ≤ A*root X*root X := by gcongr
    _ = A*root X^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hq' ha.le).trans_eq (by ring)

lemma cut_bound (v : Scale b C X H) (hy : 1 ≤ Y) (hy' : Y ≤ root X) :
    cut X*(log X)^2/H ≤ 4096/Y := by
  have hp : 0 < Y := by linarith
  have hs := hy.trans hy'
  have h : log X ≤ 64 * root X := by unfold root; linarith [add_one_le_exp (log X/64)]
  have hl := v.lp
  have h1 : root X^19 ≤ H := (pow_le_pow_right₀ hs (by decide : 19 ≤ (32:ℕ))).trans
    ((root_eq v.xp).2.1.le.trans v.hH)
  rw [div_le_div_iff₀ v.hp hp,← (root_eq v.xp).1]
  calc
    _ ≤ root X ^ 16 * (64 * root X)^2 * root X := by gcongr
    _ = 4096 * root X^19 := by ring
    _ ≤ _ := by gcongr

lemma grid_term (v : Scale b C X H) (hy : 1 ≤ Y) (hy' : Y ≤ root X)
    (hn : Y ≤ N) :
    2*(2*step C H N+1)/H ≤ (16*C+2)/Y := by
  have cp := v.cp
  have hp := v.hp
  have hY : 0 < Y := by linarith
  have hN : 0 < (N:ℝ) := by linarith
  have hs : step C H N ≤ 4*C*H/Y := div_le_div_of_nonneg_left (by positivity) hY hn
  apply le_trans (div_le_div_of_nonneg_right (show 2*(2*step C H N+1) ≤ 2*(2*(4*C*H/Y)+1) by
    linarith) hp.le)
  field_simp
  linarith [hy'.trans (root_H v)]

def coef (C A : ℝ) := 16*C*A+16*C+2
def cost (C A : ℝ) := 8*C*(16+16*coef C A+20*4096)

lemma grid_budget (v : Scale b C X H) (g : Good C X m) (ha : 0 < A)
    (hs : TailBound A) (hy : 1 ≤ Y) (hy' : Y ≤ root X) (hn : Y ≤ N) :
    gridLoss C X H o N m ≤ √(energy C X H o N m) + coef C A/Y := by
  have cp := v.cp
  unfold gridLoss coef
  linarith only [grid_term v hy hy' hn,
    mul_le_mul_of_nonneg_left (delta_bound v g ha hs hy hy') cp.le,
    show (16*C*A+16*C+2)/Y = 8*(C*(2*A/Y))+(16*C+2)/Y by ring]

lemma loss_bound {z : ℤ} (v : Scale b C X H) (hz : Valid C X z)
    (ho : Encloses o C H z.natAbs) (ha : 0 < A) (hs : TailBound A)
    (hy : 1 ≤ Y) (hy' : Y ≤ root X) (hn : Y ≤ N) :
    loss H z ≤ 2*cost C A ^ 2 * (energy C X H o N z.natAbs + (1/Y)^2) := by
  have g := hz.good v.xp
  have hY : 0 < Y := by linarith
  have hN : 0 < N := by exact_mod_cast hY.trans_le hn
  have cp := v.cp
  have hh := remove v g (gridLoss_nn v hN) (grid_control v g ho hN)
  let q := √(energy C X H o N z.natAbs)
  have hq : 0 ≤ q := sqrt_nonneg _
  have hc : 0 < coef C A := by unfold coef; positivity
  have hu : |(G z.natAbs H-S z.natAbs)/D z.natAbs| ≤ cost C A * (q+1/Y) := by
    apply hh.trans
    unfold cost
    rw [mul_assoc (8*C)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hg : gridLoss C X H o N z.natAbs ≤ q + coef C A/Y := grid_budget v g ha hs hy hy' hn
    have hh' := cut_bound v hy hy'
    have hY0 : 0 ≤ 1/Y := by positivity
    rw [div_eq_mul_one_div (coef C A)] at hg
    rw [div_eq_mul_one_div 4096] at hh'
    nlinarith
  have hsq : (q+1/Y)^2 ≤ 2*(energy C X H o N z.natAbs + (1/Y)^2) := by
    have he : q^2 = energy C X H o N z.natAbs := sq_sqrt (energy_nn ..)
    nlinarith [sq_nonneg (q-1/Y)]
  apply (sq_le_sq.mpr (hu.trans (le_abs_self _))).trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by ring)
end
end Sphere
