import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ModulusLift
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SieveEuler

/-! Squarefree indices and the loss of the coprimality restriction.
Deleting one prime of a modulus gives an injection into the full powerset.
The saving is its individual local frequency, even for repeated tuples. -/
open Finset Filter Real Mine41 CMGold
open scoped Classical
noncomputable section
namespace Disc35
namespace Sieve

def density (H : Idl) := (rayIndex H)⁻¹

structure Fixed (B : ℝ) (H : Idl) : Prop where
  nonzero : H ≠ 0
  ram : Disc35.ram ∣ H
  mild : Mild B
  small : ∀ p : Idl, Prime p → ell p ≤ B → p ∣ H
  away : ∀ p : Idl, Prime p → B < ell p → IsCoprime p H

variable {X n : ℕ} {B : ℝ} {H p : Idl} {d : Finset Idl}

theorem density_nn (H : Idl) : 0 ≤ density H := inv_nonneg.mpr (Nat.cast_nonneg _)

theorem Fixed.density_pos (h : Fixed B H) : 0 < density H := by
  rw [density,ray_index h.ram]
  exact inv_pos.mpr (half_pos (phi_pos h.nonzero))

theorem level_inj (B : ℝ) (X : ℕ) :
    Set.InjOn modulus (↑(level B X) : Set (Finset Idl)) :=
  fun _ hd _ he h => (level_primes hd).inj (level_primes he) h

theorem level_mem_moduli (hx : 1 < X) (hd : d ∈ level B X) :
    modulus d ∈ moduli X (4999/10000) := by
  have hp := level_primes hd
  have ht : ell (modulus d) ≤ budget X :=
    hp.norm.le.trans (mem_level.mp hd).2
  rw [moduli,mem_idealBall,Nat.le_floor_iff (by positivity)]
  refine ⟨hp.prod_ne,?_⟩
  have hpos : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [Real.rpow_def_of_pos hpos,mul_comm]
  exact (log_le_iff_le_exp (massN_pos hp.prod_ne)).mp ht

theorem Fixed.coprime (h : Fixed B H) (hd : d ∈ level B X) : IsCoprime H (modulus d) := by
  apply IsCoprime.prod_right
  intro p hp
  obtain ⟨hp,hl,_⟩ := mem_primeBand.mp ((mem_level.mp hd).1 hp)
  exact (h.away p hp hl).symm

theorem coeff_phi (h : Primes d) : coeff freq d = 1 / phi (modulus d) := by
  rw [phi_modulus h,freq_product]; rfl

theorem Fixed.density_mul (h : Fixed B H) (hd : d ∈ level B X) :
    density (H * modulus d) = density H * coeff freq d := by
  rw [density,density,ray_index_product h.ram (h.coprime hd),ray_index h.ram,
    coeff_phi (level_primes hd)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem Fixed.sum (h : Fixed B H) (hl : 1 ≤ log X) :
    ∑ d ∈ level B X, density (H * modulus d) ≤ density H * log X^8 := by
  rw [sum_congr rfl (fun d hd => h.density_mul hd),← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (h.mild.sum hl)) (density_nn _)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun d hd _ =>
    ((band_primes _ _).sub (mem_powerset.mp hd)).coeff_pos.le

theorem erase_bound (h : Mild B) (hl : 1 ≤ log X) (hp : Prime p) :
    ∑ d ∈ level B X with p ∈ d, coeff freq d ≤ freq p * log X^8 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.sum hl) (freq_pos hp).le)
  rw [mul_sum]
  apply sum_le_sum_of_injOn (fun d => d.erase p)
  · intro d hd e he heq
    simpa only [insert_erase (mem_filter.mp hd).2,insert_erase (mem_filter.mp he).2]
      using congrArg (insert p) heq
  · intro d hd
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    exact mem_powerset.mpr ((erase_subset _ _).trans (mem_level.mp (mem_filter.mp he).1).1)
  · intro d hd
    have ht := coeff_insert (s:=d.erase p) freq (notMem_erase p d)
    rw [insert_erase (mem_filter.mp hd).2] at ht
    exact ht.le
  exact fun d hd _ => mul_nonneg (freq_pos hp).le
    ((band_primes _ _).sub (mem_powerset.mp hd)).coeff_pos.le

def saving (H : Idl) (X : ℕ) := density H * (2/(X:ℝ)^(3/64:ℝ)) * log X^8

theorem saving_nn (H : Idl) (X : ℕ) : 0 ≤ saving H X := by
  unfold saving
  have := density_nn H
  positivity

end Sieve
open Sieve

theorem shared_prime_saving {B : ℝ} {X : ℕ} {H p : Idl} (h : Fixed B H)
    (hx : 1 < X) (hl : 1 ≤ log X) (hp : Prime p) (hr : cutoff X < ell p) :
    ∑ d ∈ level B X with p ∈ d, density (H * modulus d) ≤ saving H X := by
  rw [sum_congr rfl (fun d hd => h.density_mul (mem_filter.mp hd).1),← mul_sum,
    saving,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (density_nn _)
  apply (erase_bound h.mild hl hp).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht : (X:ℝ)^(3/64:ℝ) < massN p := by
    rw [← cutoff_eq X hx]
    exact (lt_log_iff_exp_lt (massN_pos hp.ne_zero)).mp hr
  have hz : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  rw [← mul_one_div]
  exact (freq_le_double hp).trans (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) ht.le) (by norm_num))

namespace Sieve
variable {B : ℝ} {H : Idl} {X n : ℕ}

theorem Fixed.tuple_loss (h : Fixed B H) (hx : 1 < X) (hl : 1 ≤ log X) (hb : B ≤ cutoff X)
    (x : Fin n → Idl) (hp : ∀ i, Prime (x i) ∧ cutoff X < ell (x i)) :
    ∑ d ∈ level B X with ¬ IsCoprime (idealProduct x) (H * modulus d),
      density (H * modulus d) ≤ n * saving H X := by
  let f (i : Fin n) (d : Finset Idl) := if x i ∈ d then density (H * modulus d) else 0
  have hf (i) (d) : 0 ≤ f i d := by
    unfold f; split; exact density_nn _; exact le_rfl
  rw [sum_filter]
  refine le_trans (b:=∑ d ∈ level B X, ∑ i, f i d) (sum_le_sum fun d hd => ?_) ?_
  · split
    · rename_i hn
      have hs : ∃ i, x i ∈ d := by
        by_contra! ht
        exact hn (IsCoprime.prod_left fun i _ =>
          (h.away _ (hp i).1 (hb.trans_lt (hp i).2)).mul_right
            (modulus_coprime (level_primes hd) (hp i).1 (ht i)))
      obtain ⟨i,hi⟩ := hs
      exact (show density _ = f i d from (ite_eq_left hi).symm).le.trans
        (single_le_sum (fun j _ => hf j d) (mem_univ i))
    exact sum_nonneg fun i _ => hf i d
  rw [sum_comm]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_filter] using
    (sum_le_sum (s:=univ) fun i _ => shared_prime_saving h hx hl (hp i).1 (hp i).2)

theorem Fixed.total_loss (h : Fixed B H) (hx : 1 < X) (hl : 1 ≤ log X) (hb : B ≤ cutoff X)
    (s : Finset (Fin n → Idl)) (hp : ∀ x ∈ s, ∀ i, Prime (x i) ∧ cutoff X < ell (x i)) :
    ∑ d ∈ level B X, ((s.card:ℝ) -
      (s.filter (fun x => IsCoprime (idealProduct x) (H * modulus d))).card) * density (H * modulus d)
      ≤ s.card * (n * saving H X) := by
  have he (d : Finset Idl) : ((s.card:ℝ) -
      (s.filter (fun x => IsCoprime (idealProduct x) (H * modulus d))).card) * density (H * modulus d) =
      ∑ x ∈ s with ¬IsCoprime (idealProduct x) (H * modulus d), density (H * modulus d) := by
    rw [sum_const,nsmul_eq_mul]
    congr 1
    rw [sub_eq_iff_eq_add,add_comm,← Nat.cast_add,card_filter_add_card_filter_not]
  simp only [he,sum_filter]
  rw [sum_comm]
  simpa only [sum_filter,sum_const,nsmul_eq_mul] using
    sum_le_sum (s:=s) (fun x hx' => h.tuple_loss hx hl hb x (hp x hx'))

end Sieve
end Disc35
end
