import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.GainTuple
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.GainCoprime

/-!
We start with the product of the one-dimensional measures on all tuples.
A union bound over coordinates controls collisions of prime factors.
The logarithmic first moment controls the mass above the square root.
-/
noncomputable section
namespace FixedCluster.Gain
open Finset Function

variable {K W R X D : ℕ} {M ε : ℝ} {g : ℕ → ℝ} {d : Fin K → ℕ}

theorem prod_pos_of_mem (hd : d ∈ full W R K) : 0 < tprod d :=
  prod_pos fun i _ => (domain (Fintype.mem_piFinset.mp hd i)).1.1

theorem prod_le_of_mem (hd : d ∈ full W R K) (hRX : R ≤ X) : tprod d ≤ X^K := by
  have h : ∀ i ∈ univ, d i ≤ X :=
    fun i _ => (domain (Fintype.mem_piFinset.mp hd i)).1.2.trans hRX
  simpa only [tprod,card_univ,Fintype.card_fin] using prod_le_pow_card _ _ _ h

private def loss (g : ℕ → ℝ) (j : Fin K) (d : Fin K → ℕ) :=
  if ¬ (d j).Coprime (tprod (update d j 1)) then density g d else 0

private theorem loss_nonneg (g : ℕ → ℝ) (j : Fin K) (d : Fin K → ℕ) :
    0 ≤ loss g j d := ite_nonneg (density_nonneg _ _) le_rfl

private theorem loss_le (hg : GeometricPack M K X (primorial D) R g)
    (hR : 1 ≤ R) (hRX : R ≤ X) (h : Tail D K X ε) (j : Fin K) :
    ∑ d ∈ full (primorial D) R K, loss g j d ≤ ε * tau (primorial D) R g ^ K := by
  rw [sum_slot hR _ j,← mass_slot hR _ j hg.one,
    mul_left_comm, sum_mul]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd,hj⟩ := mem_filter.mp hd
  have hanti : Antitone (fun n => (g n)^2) := fun _ _ hab =>
    pow_le_pow_left₀ (hg.nonneg _) (hg.anti hab) _
  have hl := coprime_loss h (prod_pos_of_mem hd).ne' (prod_le_of_mem hd hRX)
    (fun n => sq_nonneg (g n)) hanti R
  rw [sum_filter] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (density_nonneg g d))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [loss,update_self,update_idem,show update d j 1 = d by rw [← hj,update_eq_self],
    density_insert hg.one hj,mul_ite,mul_zero]

private theorem log_slot (hg : GeometricPack M K X W R g) (hR : 1 ≤ R) (j : Fin K) :
    (∑ d ∈ full W R K, density g d * Real.log (d j)) * tau W R g =
      (tau W R g)^K * gMoment W R g := by
  rw [sum_slot hR W j, ← mass_slot hR W j hg.one, mul_right_comm _ (tau W R g) (gMoment W R g)]
  apply congrArg (· * tau W R g)
  rw [sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [gMoment,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [density_insert hg.one (mem_filter.mp hd).2, update_self, mul_assoc]

theorem log_prod_le (hg : GeometricPack M K X W R g) (hR : 1 ≤ R) :
    ∑ d ∈ full W R K, density g d * Real.log (tprod d) ≤
      tau W R g ^ K * Real.log R / 16 := by
  have ht : 0 < tau W R g := lt_of_lt_of_le zero_lt_one hg.tau_ge
  have eq : (∑ d ∈ full W R K, density g d * Real.log (tprod d)) =
      ∑ j : Fin K, ∑ d ∈ full W R K, density g d * Real.log (d j) := by
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [tprod,Nat.cast_prod, Real.log_prod, mul_sum]
    exact fun i _ => Nat.cast_ne_zero.mpr (Nat.ne_of_gt
      (show 0 < d i from (domain (Fintype.mem_piFinset.mp hd i)).1.1))
  apply (mul_le_mul_iff_left₀ ht).mp
  rw [eq,sum_mul]
  simp_rw [log_slot hg hR]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hg.moment (pow_nonneg ht.le K)]

def inner (W R K : ℕ) :=
  (full W R K).filter (fun d => Squarefree (tprod d) ∧ tprod d ^ 2 ≤ R)

private theorem remove_pointwise (hR : 1 ≤ R) (g : ℕ → ℝ) (hd : d ∈ full W R K) :
    density g d * Real.log R ≤
      (if Squarefree (tprod d) ∧ tprod d ^ 2 ≤ R then density g d else 0) * Real.log R +
      (∑ j : Fin K, loss g j d) * Real.log R +
      2 * (density g d * Real.log (tprod d)) := by
  have h0 := density_nonneg g d
  have hlog := Real.log_nonneg (show 1 ≤ (R : ℝ) by exact_mod_cast hR)
  have hpos := prod_pos_of_mem hd
  have hlogs := Real.log_nonneg (show 1 ≤ (tprod d:ℝ) by exact_mod_cast hpos)
  have hlt : 0 ≤ ∑ j : Fin K, loss g j d := sum_nonneg fun j _ => loss_nonneg _ _ _
  have hsq : ∀ i, Squarefree (d i) := fun i => (domain (Fintype.mem_piFinset.mp hd i)).2.1
  split
  · exact le_trans (le_add_of_nonneg_right (mul_nonneg hlt hlog))
      (le_add_of_nonneg_right (by positivity))
  next he =>
    by_cases hs : Squarefree (tprod d)
    · have hgt : R < tprod d ^ 2 := lt_of_not_ge fun le => he ⟨hs,le⟩
      have hl := Real.log_le_log (show 0 < (R:ℝ) by exact_mod_cast hR)
        (show (R:ℝ) ≤ (tprod d:ℝ)^2 by exact_mod_cast hgt.le)
      rw [Real.log_pow,Nat.cast_ofNat] at hl
      nlinarith only [mul_le_mul_of_nonneg_left hl h0,mul_nonneg hlt hlog]
    · obtain ⟨j,hj⟩ := not_forall.mp (mt (sf_total hsq) hs)
      have hcost := single_le_sum (f:=fun i => loss g i d) (fun i _ => loss_nonneg _ _ _)
        (mem_univ j)
      rw [show loss g j d = density g d from ite_eq_left hj] at hcost
      nlinarith only [mul_le_mul_of_nonneg_right hcost hlog,mul_nonneg h0 hlogs]

theorem inner_mass (hg : GeometricPack M K X (primorial D) R g) (hR : 2 ≤ R)
    (hRX : R ≤ X) (h : Tail D K X ε) (he : (K:ℝ)*ε ≤ 1/4) :
    (tau (primorial D) R g)^K / 2 ≤ ∑ d ∈ inner (primorial D) R K, density g d := by
  have hr : 1 ≤ R := by omega
  let W := primorial D
  have ht : 0 ≤ (tau W R g)^K := pow_nonneg (zero_le_one.trans hg.tau_ge) _
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hsum := sum_le_sum (s:=full W R K) fun d hd => remove_pointwise hr g hd
  rw [← sum_mul,mass_full,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_filter,
    ← sum_mul,← mul_sum] at hsum
  have hl : (∑ d ∈ full W R K, ∑ j, loss g j d) ≤ ((tau W R g)^K)/4 := by
    rw [sum_comm]
    refine (sum_le_sum (fun j _ => loss_le hg hr hRX h j)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right he ht]
  apply (mul_le_mul_iff_left₀ hlog).mp
  unfold inner
  nlinarith only [hsum, mul_le_mul_of_nonneg_right hl hlog.le, log_prod_le hg hr,
    mul_nonneg ht hlog.le]

end FixedCluster.Gain
