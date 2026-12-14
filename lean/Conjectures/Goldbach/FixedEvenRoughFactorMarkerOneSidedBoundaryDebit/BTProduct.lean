import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BTFinite
open Finset Filter Real ChenCore
open scoped Classical Topology
noncomputable section
namespace Boundary
variable {x p : ℕ} {S : Finset ℕ}

def euler (p : ℕ) := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def divs (x : ℕ) := (2*x).primeFactors.filter (fun p => 2 < p)
def localF (p : ℕ) := ((p:ℝ)-1)/((p:ℝ)-2)
def constant := ∏' p, euler p
def series (x : ℕ) := 2*constant * ∏ p ∈ divs x, localF p

lemma euler_pos (p : ℕ) : 0 < euler p := by
  unfold euler
  split
  · rename_i hp
    have h : (2:ℝ)<p := by exact_mod_cast hp.2
    exact sub_pos.mpr ((div_lt_one (by nlinarith : 0 < ((p:ℝ)-1)^2)).mpr (by nlinarith))
  norm_num

lemma euler_sum : Summable (fun i => log (euler i)) := by
  have hsum : Summable (fun n : ℕ => (4:ℝ)/(n:ℝ)^2) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4).congr (fun n => by ring)
  have hg : Summable fun n : ℕ => euler n - 1 := by
    apply hsum.of_norm_bounded
    intro p
    rw [Real.norm_eq_abs]
    unfold euler
    split
    · rename_i hp
      have hp' : (2:ℝ) < p := by exact_mod_cast hp.2
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/((p:ℝ)-1)^2)]
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    simp
    positivity
  exact (Real.summable_log_one_add_of_summable hg).congr (fun p => by simp)

lemma const_pos : 0 < constant := by
  rw [constant,(Real.hasProd_of_hasSum_log euler_pos euler_sum.hasSum).tprod_eq]
  exact exp_pos _

lemma F_pos (hp : 2 < p) : 1 ≤ localF p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)

lemma series_lb (x : ℕ) : 2*constant ≤ series x :=
  le_mul_of_one_le_right (mul_pos (by norm_num) const_pos).le
    (one_le_prod₀ fun _ h => F_pos (mem_filter.mp h).2)

lemma series_pos (x : ℕ) : 0 < series x := (mul_pos (by norm_num) const_pos).trans_le (series_lb x)

lemma local_id (hx : 0 < x) (hp : p.Prime) :
    (if ¬p ∣ 2*x then 1-g p else 1) * (1-1/(p:ℝ))⁻¹ =
    (if p=2 then 2 else 1) * euler p * (if p ∈ divs x then localF p else 1) := by
  by_cases h : p=2
  · subst p
    norm_num [divs,euler]
  have h₁ : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h)
  have h₂ : (2:ℝ)<p := by exact_mod_cast h₁
  have hv : p ∈ divs x ↔ p ∣ 2*x := by
    simp [divs,Nat.mem_primeFactors,hp,h₁,hx.ne']
  have h₃ : 0 < (p:ℝ)-1 := by linarith
  have h₄ : 0 < (p:ℝ)-2 := by linarith
  by_cases hd : p ∣ 2*x
  · simp only [hd,not_true_eq_false,ite_false,h,hv,ite_true,euler,hp,h₁,and_self,g,localF,one_mul]
    field_simp
    ring
  · simp only [hd,not_false_eq_true,ite_true,h,hv,ite_false,euler,hp,h₁,and_self,g,one_mul,mul_one]
    field_simp
    ring

def factor (x : ℕ) := ∏ p ∈ Y x, euler p
def left (x : ℕ) := (divs x).filter (fun p => p ∈ Y x)
def right (x : ℕ) := (divs x).filter (fun p => p ∉ Y x)

lemma adapt_eq (hx : 0 < x) (hy : 2 < y x) :
    adapt x = 2 * factor x * ∏ p ∈ left x, localF p := by
  have h : 2 ∈ Y x := mem_Y.mpr ⟨by simpa using hy,Nat.prime_two⟩
  have he : (Y x).filter (fun p => p ∈ divs x) = left x := by
    ext p
    simp [left,and_comm]
  have ht : (∏ p ∈ Y x, if p=2 then (2:ℝ) else 1) = 2 := by simp [h]
  rw [adapt,survive,weight,active,prod_filter,←prod_mul_distrib]
  rw [prod_congr (s₂:=Y x) rfl (fun p hp => local_id hx (mem_Y.mp hp).2)]
  rw [prod_mul_distrib,prod_mul_distrib,ht,← prod_filter,he]
  rfl

lemma tail_id (hx : 0 < x) (hy : 2 < y x) :
    adapt x / series x = factor x / constant * survive g (right x) := by
  have h : (∏ p ∈ left x, localF p) * (∏ p ∈ right x, localF p) =
      ∏ p ∈ divs x, localF p := prod_filter_mul_prod_filter_not _ _ _
  have hh : 0 < ∏ p ∈ left x, localF p :=
    prod_pos fun p hp => zero_lt_one.trans_le (F_pos (mem_filter.mp (mem_filter.mp hp).1).2)
  have he : survive g (right x) = (∏ p ∈ right x, localF p)⁻¹ := by
    rw [survive,← prod_inv_distrib]
    apply prod_congr rfl
    intro p hp
    have hp' : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2
    have h₁ : 0 < (p:ℝ)-1 := by linarith
    rw [localF,g,inv_div]
    field_simp
    ring
  have hv : 0 < ∏ p ∈ right x, localF p :=
    prod_pos fun p hp => zero_lt_one.trans_le (F_pos (mem_filter.mp (mem_filter.mp hp).1).2)
  have hc := const_pos
  rw [adapt_eq hx hy,series,← h,he]
  field_simp

end Boundary
end
