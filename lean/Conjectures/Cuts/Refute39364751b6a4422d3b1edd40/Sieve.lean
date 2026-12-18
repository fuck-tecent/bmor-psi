import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Conjectures.Cuts.Refute39364751b6a4422d3b1edd40.Derivations

/- Bounds for finite products over primes. On each dyadic block use the elementary primorial bound. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

def survive (Q : Finset ℕ) (s : ℕ) : ℝ := ∏ p ∈ Q, (1 - (s:ℝ)/p)

def primesTo (m : ℕ) : Finset ℕ := Nat.primesLE (2^m)
def band (a m : ℕ) := primesTo m \ primesTo a

variable {a m p s : ℕ} {Q : Finset ℕ}

theorem primesTo_mono (h : a ≤ m) : primesTo a ⊆ primesTo m :=
  Nat.primesLE_mono (Nat.pow_le_pow_right (by decide) h)

theorem band_props (hp : p ∈ band a m) : 2^a < p ∧ p ≤ 2^m ∧ p.Prime := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hp
  have hu := Nat.mem_primesLE.mp h
  exact ⟨lt_of_not_ge (fun h => h' (Nat.mem_primesLE.mpr ⟨h,hu.2⟩)),hu⟩

theorem band_prod (h : a ≤ m) (s : ℕ) :
    survive (band a m) s * survive (primesTo a) s = survive (primesTo m) s :=
  prod_sdiff (primesTo_mono h)

theorem factor_half (hp : 2 ≤ p) : (1:ℝ)/2 ≤ 1 - 1/(p:ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have := one_div_le_one_div_of_le (by norm_num) h
  linarith

theorem survive_bounds (h : ∀ p ∈ Q, s ≤ p) : 0 ≤ survive Q s ∧ survive Q s ≤ 1 := by
  have he (p) (hp : p ∈ Q) : (s:ℝ)/p ≤ 1 := by
    by_cases hu : p = 0
    · simp [hu]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < p)).mpr (by rw [one_mul];exact_mod_cast h p hp)
  constructor
  · exact prod_nonneg fun p hp => sub_nonneg.mpr (he p hp)
  · exact prod_le_one₀ (fun p hp => sub_nonneg.mpr (he p hp))
      (fun p _ => sub_le_self _ (by positivity))

theorem band_count (m : ℕ) : m*(band m (m+1)).card ≤ 4*2^m := by
  have hh : (2:ℕ)^(m*(band m (m+1)).card) ≤ 2^(4*2^m) := by
    calc
      _ = ∏ _ ∈ band m (m+1), (2:ℕ)^m := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ band m (m+1), p := Finset.prod_le_prod
        (fun _ hp => (band_props hp).1.le)
      _ ≤ ∏ p ∈ primesTo (m+1), p :=
        prod_le_prod_of_subset_of_one_le sdiff_subset
          (fun _ hp _ => (Nat.prime_of_mem_primesLE hp).one_le)
      _ = primorial (2^(m+1)) := (primorial_eq_prod_primesLE _).symm
      _ ≤ 4^(2^(m+1)) := primorial_le_four_pow _
      _ = _ := by
        rw [show (4:ℕ) = 2^2 by decide,←pow_mul,pow_succ]
        congr 1
        ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

theorem band_lower (hm : 8 ≤ m) :
    1-4/(m:ℝ) ≤ survive (band m (m+1)) 1 := by
  have hu : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have ht : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have hh : (1:ℝ)/2^m ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa)
  have hc : ((band m (m+1)).card:ℝ) * (m:ℝ) ≤ 4*2^m := by
    rw [mul_comm]
    exact_mod_cast band_count m
  calc
    _ ≤ 1 - ((band m (m+1)).card:ℝ)/2^m :=
      sub_le_sub_left ((div_le_div_iff₀ (by positivity) hp).mpr hc) _
    _ ≤ (1-(1:ℝ)/2^m)^(band m (m+1)).card := by
      have hv := one_add_mul_le_pow (show -(2:ℝ) ≤ -(1/2^m) by linarith) (band m (m+1)).card
      simpa only [mul_neg,←sub_eq_add_neg,mul_one_div] using hv
    _ = ∏ _ ∈ band m (m+1), (1-(1:ℝ)/2^m) := (prod_const ..).symm
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hh)
      intro p h
      rw [Nat.cast_one]
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (band_props h).1.le)) _

end
end Veto

/- The inverse product is at most polynomial in the number of dyadic blocks. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

theorem primesTo_card (m : ℕ) : (primesTo m).card ≤ 2^m := by
  have hi : primesTo m ⊆ Icc 1 (2^m) := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,Nat.le_of_mem_primesLE hp⟩
  simpa [Nat.card_Icc] using card_le_card hi

theorem primesTo_bounds (m : ℕ) : 0 ≤ survive (primesTo m) 1 ∧ survive (primesTo m) 1 ≤ 1 :=
  survive_bounds fun _ hp => (Nat.prime_of_mem_primesLE hp).one_le

theorem first_block : 1 ≤ (2:ℝ)^256*survive (primesTo 8) 1 := by
  have hp : (1:ℝ)/2 ^ 256 ≤ survive (primesTo 8) 1 := by
    calc
      _ = (1/2:ℝ)^256 := by rw [div_pow,one_pow]
      _ ≤ (1/2:ℝ)^(primesTo 8).card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (primesTo_card 8)
      _ = ∏ _ ∈ primesTo 8, (1/2:ℝ) := (prod_const ..).symm
      _ ≤ _ := by
        apply prod_le_prod₀ (fun _ _ => by norm_num)
        intro p h
        rw [Nat.cast_one]
        exact factor_half (Nat.two_le_of_mem_primesLE h)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hp

theorem block_step {m : ℕ} (hm : 8 ≤ m) :
    (m:ℝ)^8 ≤ (m+1:ℝ)^8 * survive (band m (m+1)) 1 := by
  have h : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hv : 0 ≤ 1-4/(m:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
  have h₁ : 1 ≤ (1+8/(m:ℝ))*(1-4/(m:ℝ)) := by
    field_simp
    nlinarith
  have h₂ : 1 + 8/(m:ℝ) ≤ (1+1/(m:ℝ))^8 := by
    have hu := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/(m:ℝ) by
      exact (by norm_num : -(2:ℝ) ≤ 0).trans (by positivity)) 8
    norm_num [mul_one_div] at hu
    simpa only [div_eq_mul_inv,one_mul] using hu
  calc
    _ = (m:ℝ)^8*1 := (mul_one _).symm
    _ ≤ (m:ℝ)^8*((1+8/(m:ℝ))*(1-4/(m:ℝ))) := by gcongr
    _ ≤ (m:ℝ)^8*((1+1/(m:ℝ))^8 * survive (band m (m+1)) 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₂ (band_lower hm) hv (by positivity)) (by positivity)
    _ = _ := by rw [←mul_assoc,←mul_pow,show (m:ℝ)*(1+1/m) = m+1 by field_simp]

theorem product_lower {m : ℕ} (hm : 8 ≤ m) :
    1 ≤ (2:ℝ)^256*(m:ℝ)^8 * survive (primesTo m) 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    apply first_block.trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num))) (primesTo_bounds _).1
  | succ m hm ih =>
    rw [Nat.cast_succ, ←band_prod (Nat.le_succ m)]
    refine ih.trans ?_
    rw [←mul_assoc, mul_assoc ((2:ℝ)^256) (((m:ℝ)+1)^8)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (block_step hm) (by positivity))
      (primesTo_bounds _).1

theorem band_inverse {a m : ℕ} (ha : a ≤ m) (hm : 8 ≤ m) :
    1 ≤ (2:ℝ)^256*(m:ℝ)^8 * survive (band a m) 1 := by
  apply (product_lower hm).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←band_prod ha]
  exact mul_le_of_le_one_right (survive_bounds (Q := band a m) (s := 1)
    (fun p hp => (band_props hp).2.2.one_le)).1 (primesTo_bounds _).2

end
end Veto

/- Deleting multiples from a finite harmonic sum bounds the Euler product from above. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

def reciprocal (A : Finset ℕ) := ∑ n ∈ A, (1:ℝ)/n
def clean (N : ℕ) (P : Finset ℕ) :=
  (Ioc 0 N).filter fun n => ∀ p ∈ P, ¬p ∣ n

theorem reciprocal_mono {A B : Finset ℕ} (h : A ⊆ B) : reciprocal A ≤ reciprocal B :=
  sum_le_sum_of_subset_of_nonneg h (by intros; positivity)

theorem harmonic_block (m : ℕ) :
    (1:ℝ)/2 ≤ reciprocal (Ioc (2^m) (2^(m+1))) := by
  calc
    _ = (2:ℝ)^m * (1/2^(m+1)) := by rw [pow_succ]; field_simp
    _ = ∑ _ ∈ Ioc ((2:ℕ)^m) (2^(m+1)), (1:ℝ)/2^(m+1) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show (2:ℕ)^(m+1)-2^m=2^m by rw [pow_succ];omega]
      norm_cast
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      have hu := mem_Ioc.mp hn
      exact one_div_le_one_div_of_le (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hu.1)
        (by exact_mod_cast hu.2)

theorem harmonic_lower (m : ℕ) : (m:ℝ)/2 ≤ reciprocal (Ioc 0 (2^m)) := by
  induction m with
  | zero => norm_num [reciprocal]
  | succ m ih =>
    have hd : Disjoint (Ioc (0:ℕ) (2^m)) (Ioc (2^m) (2^(m+1))) :=
      disjoint_left.mpr fun _ h h' => (not_lt.mpr (mem_Ioc.mp h).2) (mem_Ioc.mp h').1
    rw [Nat.cast_succ, add_div,←Ioc_union_Ioc_eq_Ioc (Nat.zero_le (2^m))
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)),reciprocal,sum_union hd]
    exact add_le_add ih (harmonic_block _)

theorem removed_cost (N p : ℕ) (P : Finset ℕ) (hp : 1 < p) :
    reciprocal ((clean N P).filter (fun n => p ∣ n)) ≤ 1/(p:ℝ)*reciprocal (clean N P) := by
  have hpos : 0 < p := by omega
  have hi : (clean N P).filter (fun n => p ∣ n) ⊆ (clean N P).image (fun a => p*a) := by
    intro n hn
    obtain ⟨he,hd⟩ := mem_filter.mp hn
    obtain ⟨hr,hh⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hr
    have hpn := Nat.le_of_dvd ha hd
    refine mem_image.mpr ⟨n/p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos hpn hpos,
      (Nat.div_le_self ..).trans hb⟩,?_⟩,Nat.mul_div_cancel' hd⟩
    intro q hq h
    apply hh q hq
    exact h.trans ⟨p,(Nat.div_mul_cancel hd).symm⟩
  apply (reciprocal_mono hi).trans
  unfold reciprocal
  rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hpos h),mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro n _
  rw [Nat.cast_mul,div_mul_div_comm,one_mul]

theorem clean_step (N p : ℕ) (P : Finset ℕ) (hp : 1 < p) :
    (1-1/(p:ℝ))*reciprocal (clean N P) ≤ reciprocal (clean N (insert p P)) := by
  have he : clean N (insert p P) = (clean N P).filter (fun n => ¬ p ∣ n) := by
    ext n
    simp only [clean,mem_filter,forall_mem_insert]
    tauto
  rw [he]
  have he' : reciprocal ((clean N P).filter fun n => p ∣ n) +
      reciprocal ((clean N P).filter fun n => ¬p ∣ n) = reciprocal (clean N P) :=
    sum_filter_add_sum_filter_not _ _ _
  linarith [removed_cost N p P hp]

theorem clean_lower (N : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, 1 < p) :
    survive P 1 * reciprocal (Ioc 0 N) ≤ reciprocal (clean N P) := by
  induction P using Finset.induction_on with
  | empty => simp [survive,clean]
  | @insert p P he ih =>
    rw [forall_mem_insert] at hp
    obtain ⟨hh,h'⟩ := hp
    refine le_trans ?_ (clean_step N p P hh)
    rw [survive,prod_insert he,Nat.cast_one,mul_assoc]
    apply mul_le_mul_of_nonneg_left (ih h')
    exact (by norm_num : (0:ℝ) ≤ 1/2).trans (factor_half hh)

theorem product_upper (m : ℕ) : survive (primesTo m) 1 * (m:ℝ) ≤ 2 := by
  have hs : clean (2^m) (primesTo m) ⊆ {1} := by
    intro n hn
    obtain ⟨hr,hu⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hr
    apply mem_singleton.mpr
    by_contra hh
    exact hu n.minFac (Nat.mem_primesLE.mpr ⟨(Nat.minFac_le ha).trans hb,
      Nat.minFac_prime hh⟩) (Nat.minFac_dvd _)
  have hh := (mul_le_mul_of_nonneg_left (harmonic_lower m) (primesTo_bounds m).1).trans
    ((clean_lower _ _ (fun _ hp => Nat.one_lt_of_mem_primesLE hp)).trans (reciprocal_mono hs))
  rw [reciprocal,sum_singleton,Nat.cast_one] at hh
  linarith

end
end Veto

/- Two finite products for the main term and the error in the sieve. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

def inflation (P : Finset ℕ) (s : ℕ) : ℝ := ∏ p ∈ P, (1 + 2*(s:ℝ)/p)

theorem inflation_one (P : Finset ℕ) (s : ℕ) : 1 ≤ inflation P s :=
  one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)

variable {a m s : ℕ}

theorem band_allowed (hs : s ≤ 2^a) (m : ℕ) :
    ∀ p ∈ band a m, s ≤ p := fun _ hp => hs.trans (band_props hp).1.le

theorem band_upper (ha : 8 ≤ a) (hm : a ≤ m) :
    survive (band a m) 1 * m ≤ 2*((2:ℝ)^256*(a:ℝ)^8) := by
  have hn := (survive_bounds (band_allowed (Nat.two_pow_pos a) m)).1
  calc
    _ ≤ (survive (band a m) 1 * m)*((2:ℝ)^256*(a:ℝ)^8 * survive (primesTo a) 1) :=
      le_mul_of_one_le_right (by positivity) (product_lower ha)
    _ = (survive (primesTo m) 1 * m)*((2:ℝ)^256*(a:ℝ)^8) := by
      rw [←band_prod hm]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (product_upper _) (by positivity)

theorem band_many (ha : 8 ≤ a) (hm : a ≤ m) (hs : s ≤ 2^a) :
    survive (band a m) s * (m:ℝ)^s ≤ (2*((2:ℝ)^256*(a:ℝ)^8))^s := by
  have hv : survive (band a m) s ≤ (survive (band a m) 1)^s := by
    unfold survive
    rw [←prod_pow]
    apply prod_le_prod₀
    · intro p hp
      have hi := band_props hp
      have ht : (0:ℝ) < p := by exact_mod_cast hi.2.2.pos
      exact sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by rw [one_mul]; exact_mod_cast hs.trans hi.1.le))
    · intro p hp
      rw [Nat.cast_one]
      have hl := factor_half (band_props hp).2.2.two_le
      have hu := one_add_mul_le_pow (show -(2:ℝ) ≤ -(1/(p:ℝ)) by linarith) s
      simpa only [mul_neg,←sub_eq_add_neg,mul_one_div] using hu
  apply (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ (m:ℝ)^s)).trans
  rw [←mul_pow]
  have hn := (survive_bounds (band_allowed (Nat.two_pow_pos a) m)).1
  exact pow_le_pow_left₀ (by positivity) (band_upper ha hm) _

theorem factor_error {p : ℕ} (hp : 2 ≤ p) (hs : s ≤ 8) :
    (1+2*(s:ℝ)/p)*(1-1/(p:ℝ))^16 ≤ 1 := by
  have hh : 0 ≤ 1-1/(p:ℝ) := (by norm_num : (0:ℝ) ≤ 1/2).trans (factor_half hp)
  have hu : 1+2*(s:ℝ)/p ≤ (1+1/(p:ℝ))^16 := by
    have ht := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/(p:ℝ) by
      exact (by norm_num : -(2:ℝ) ≤ 0).trans (by positivity)) 16
    apply le_trans _ ht
    rw [mul_one_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (by exact_mod_cast (show 2*s ≤ 16 by omega)) (by positivity))
  refine (mul_le_mul_of_nonneg_right hu (pow_nonneg hh _)).trans ?_
  rw [←mul_pow]
  exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg (1/(p:ℝ))])

theorem band_error (ha : 8 ≤ a) (hm : a ≤ m) (hs : s ≤ 8) :
    inflation (band a m) s ≤ ((2:ℝ)^256*(m:ℝ)^8)^16 := by
  have hv : inflation (band a m) s * (survive (band a m) 1)^16 ≤ 1 := by
    unfold inflation survive
    rw [←prod_pow,←prod_mul_distrib]
    apply prod_le_one₀
    · intro p hp
      exact mul_nonneg (by positivity) (Even.pow_nonneg (by decide : Even 16) _)
    · intro p hp
      rw [Nat.cast_one]
      exact factor_error (band_props hp).2.2.two_le hs
  have hn := inflation_one (band a m) s
  calc
    _ ≤ inflation (band a m) s * ((2:ℝ)^256*(m:ℝ)^8*survive (band a m) 1)^16 :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ (band_inverse hm (ha.trans hm)))
    _ = inflation (band a m) s * (survive (band a m) 1)^16 * ((2:ℝ)^256*(m:ℝ)^8)^16 := by
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hv

end
end Veto

/- Counting individual residue classes, then separating all the classes removed by one more prime. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

def pool (M : ℕ) (P B : Finset ℕ) (d a : ℕ) : Finset ℕ :=
  (range M).filter fun n => n ≡ a [MOD d] ∧ ∀ p ∈ P, n % p ∉ B

variable {M d p a : ℕ} {P B : Finset ℕ}

theorem pool_mem {n : ℕ} :
    n ∈ pool M P B d a ↔ n < M ∧ n ≡ a [MOD d] ∧ ∀ p ∈ P, n % p ∉ B := by
  simp [pool]

theorem pool_up (M : ℕ) (P B : Finset ℕ) (a : ℕ) (hd : 0 < d) :
    ((pool M P B d a).card:ℝ) ≤ M/(d:ℝ)+1 := by
  have he : (pool M P B d a).card ≤ (range (M/d+1)).card := by
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (pool_mem.mp hn).1.le))
    · intro n hn m hm h
      have hv : n % d = m % d := (pool_mem.mp hn).2.1.trans (pool_mem.mp hm).2.1.symm
      have hd' : n/d = m/d := h
      have ht := Nat.mod_add_div n d
      rw [hv,hd',Nat.mod_add_div] at ht
      exact ht.symm
  rw [card_range] at he
  apply (Nat.cast_le.mpr he).trans
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  exact (le_div_iff₀ (by positivity : (0:ℝ) < d)).mpr (by
    rw [mul_comm]
    exact_mod_cast Nat.mul_div_le M d)

theorem pool_down (M : ℕ) (B : Finset ℕ) (a : ℕ) (hd : 0 < d) :
    M/(d:ℝ) ≤ ((pool M ∅ B d a).card:ℝ)+1 := by
  have he : (range (M/d)).card ≤ (pool M ∅ B d a).card := by
    apply card_le_card_of_injOn (fun i => a % d+d*i)
    · intro i hi
      have h := Nat.mul_le_mul_left d (show i+1 ≤ M/d from mem_range.mp hi)
      have ht := h.trans (Nat.mul_div_le ..)
      rw [Nat.mul_succ] at ht
      refine pool_mem.mpr ⟨?_,?_,by simp⟩
      · have hh := Nat.mod_lt a hd
        change a % d + d*i < M
        omega
      · exact (show (a % d+d*i) % d = a % d by rw [Nat.add_mul_mod_self_left,Nat.mod_mod])
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  rw [card_range] at he
  apply le_trans _ (add_le_add_left (Nat.cast_le.mpr he) _)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ M hd).le

def crt (h : d.Coprime p) (a e : ℕ) : ℕ := Nat.chineseRemainder h a e

theorem pool_fibre (M : ℕ) (P B : Finset ℕ) (a : ℕ) (h : d.Coprime p) {e : ℕ} (he : e < p) :
    (pool M P B d a).filter (fun n => n % p = e) = pool M P B (d*p) (crt h a e) := by
  ext n
  rw [mem_filter,pool_mem,pool_mem]
  constructor
  · rintro ⟨⟨hn,hd,hP⟩,hp⟩
    exact ⟨hn,Nat.chineseRemainder_modEq_unique h hd
      (show n % p = e % p by rwa [Nat.mod_eq_of_lt he]),hP⟩
  · rintro ⟨hn,hu,hP⟩
    have hh := (Nat.chineseRemainder h a e).property
    have hd := (hu.of_dvd (dvd_mul_right d p)).trans hh.1
    have hp : n % p = e % p := (hu.of_dvd (dvd_mul_left p d)).trans hh.2
    exact ⟨⟨hn,hd,hP⟩,by rwa [Nat.mod_eq_of_lt he] at hp⟩

theorem pool_step (M : ℕ) (P : Finset ℕ) (a : ℕ) (h : d.Coprime p) (hb : ∀ e ∈ B, e < p) :
    ((pool M (insert p P) B d a).card:ℝ) =
      ((pool M P B d a).card:ℝ) - ∑ e ∈ B, ((pool M P B (d*p) (crt h a e)).card:ℝ) := by
  have he : pool M (insert p P) B d a = (pool M P B d a).filter (fun n => n % p ∉ B) := by
    ext n
    simp only [pool_mem,mem_filter,forall_mem_insert]
    tauto
  have hf : (∑ e ∈ B, (pool M P B (d*p) (crt h a e)).card) =
      ((pool M P B d a).filter (fun n => n % p ∈ B)).card := by
    refine Eq.trans ?_ (sum_card_fiberwise_eq_card_filter _ _ (fun n => n % p))
    exact sum_congr rfl fun e he => congrArg card (pool_fibre M P B a h (hb _ he)).symm
  rw [he,eq_sub_iff_add_eq,←Nat.cast_sum,hf,←Nat.cast_add,add_comm,card_filter_add_card_filter_not (fun n => n % p ∈ B)]

end
end Veto

/- The main term has an exact recursion and the tolerance has a one-sided recursion. The depth drops on each removed class. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

def discrepancy (M : ℕ) (P B : Finset ℕ) (d a : ℕ) : ℝ :=
  ((pool M P B d a).card:ℝ) - M/(d:ℝ)*survive P B.card

def tolerance (M : ℕ) (P : Finset ℕ) (s d r : ℕ) : ℝ :=
  M/(d:ℝ)*(1/2:ℝ)^r * inflation P s + (1+(s:ℝ)*P.card)^r

variable {d p : ℕ} {P B : Finset ℕ}

theorem disc_step (M a : ℕ) (hp : p ∉ P) (h : d.Coprime p) (hb : ∀ e ∈ B, e < p) :
    discrepancy M (insert p P) B d a =
      discrepancy M P B d a - ∑ e ∈ B, discrepancy M P B (d*p) (crt h a e) := by
  unfold discrepancy
  rw [pool_step _ _ _ h hb,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.cast_mul]
  rw [survive,prod_insert hp]
  unfold survive
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem overhead_step (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (r : ℕ) :
    (1+s*u)^(r+1)+s*(1+s*u)^r ≤ (1+s*(u+1))^(r+1) := by
  rw [pow_succ,pow_succ]
  calc
    _ = (1+s*u)^r*(1+s*(u+1)) := by ring
    _ ≤ _ := by gcongr; linarith

theorem tolerance_step (M d s r : ℕ) (hp : p ∉ P) :
    tolerance M P s d (r+1) + s*tolerance M P s (d*p) r ≤
      tolerance M (insert p P) s d (r+1) := by
  unfold tolerance
  rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  have he : inflation (insert p P) s = (1+2*(s:ℝ)/p)*inflation P s :=
    prod_insert hp
  rw [he]
  have hi := overhead_step (s:ℝ) P.card (by positivity) (by positivity) r
  rw [mul_add,add_add_add_comm]
  apply add_le_add _ hi
  simp only [pow_succ,div_eq_mul_inv,mul_inv_rev]
  ring_nf
  exact le_rfl

theorem disc_empty (M a r : ℕ) (B : Finset ℕ) (hd : 0 < d) :
    |discrepancy M ∅ B d a| ≤ tolerance M ∅ B.card d r := by
  have h : |discrepancy M ∅ B d a| ≤ 1 := by
    simp only [discrepancy,survive,prod_empty,mul_one,abs_sub_le_iff]
    constructor
    · linarith [pool_up M ∅ B a hd]
    · linarith [pool_down M B a hd]
  apply h.trans
  simp only [tolerance,inflation,prod_empty,card_empty,Nat.cast_zero,mul_zero,add_zero,one_pow]
  exact le_add_of_nonneg_left (by positivity)

theorem disc_zero (M a : ℕ) (hd : 0 < d) (hb : ∀ p ∈ P, B.card ≤ p) :
    |discrepancy M P B d a| ≤ tolerance M P B.card d 0 := by
  have ho : (0:ℝ) ≤ M/(d:ℝ) := by positivity
  have hl := mul_nonneg ho (survive_bounds hb).1
  have hh := mul_le_of_le_one_right ho (survive_bounds hb).2
  have hu := pool_up M P B a hd
  have ht : (0:ℝ) ≤ (pool M P B d a).card := by positivity
  have hi := le_mul_of_one_le_right ho (inflation_one P B.card)
  simp only [discrepancy,tolerance,abs_sub_le_iff,pow_zero,mul_one]
  constructor <;> linarith

end
end Veto

/- A finite sieve with explicit errors, proved by induction over the sieving primes. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

structure Allowed (B : Finset ℕ) (d p : ℕ) : Prop where
  prime : p.Prime
  cop : d.Coprime p
  small : ∀ e ∈ B, e < p
  size : B.card ≤ p

theorem disc_bound (M : ℕ) (P B : Finset ℕ) (d a r : ℕ) (hd : 0 < d)
    (hp : ∀ p ∈ P, Allowed B d p) :
    |discrepancy M P B d a| ≤ tolerance M P B.card d r := by
  induction P using Finset.induction_on generalizing d a r with
  | empty => exact disc_empty M a r B hd
  | @insert p P hnew ih =>
    cases r with
    | zero => exact disc_zero _ _ hd fun q hq => (hp q hq).size
    | succ r =>
      rw [forall_mem_insert] at hp
      obtain ⟨he,hh⟩ := hp
      have h₁ := ih d a (r+1) hd hh
      have h₂ (e : ℕ) : |discrepancy M P B (d*p) (crt he.cop a e)| ≤
          tolerance M P B.card (d*p) r := by
        apply ih _ _ _ (Nat.mul_pos hd he.prime.pos)
        intro q hq
        have h' := hh q hq
        have hc : p.Coprime q := (Nat.coprime_primes he.prime h'.prime).mpr (by
          intro heq
          exact hnew (heq.symm ▸ hq))
        exact ⟨h'.prime,h'.cop.mul_left hc,h'.small,h'.size⟩
      rw [disc_step _ _ hnew he.cop he.small]
      apply (abs_sub ..).trans
      apply le_trans _ (tolerance_step M d B.card r hnew)
      apply add_le_add h₁
      apply (abs_sum_le_sum_abs ..).trans
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum fun e _ => h₂ e

theorem sift_upper {a m : ℕ} (M r : ℕ) (B : Finset ℕ)
    (hm : ∀ e ∈ B, e ≤ 2^a) (hs : B.card ≤ 2^a) :
    ((pool M (band a m) B 1 0).card:ℝ) ≤
      M*survive (band a m) B.card + M*(1/2:ℝ)^r*inflation (band a m) B.card +
      (1+(B.card:ℝ)*(band a m).card)^r := by
  have hp : ∀ p ∈ band a m, Allowed B 1 p := by
    intro p h
    have he := band_props h
    exact ⟨he.2.2,Nat.coprime_one_left p,fun _ h' => (hm _ h').trans_lt he.1,hs.trans he.1.le⟩
  have hh := (le_abs_self _).trans (disc_bound M (band a m) B 1 0 r (by decide) hp)
  rw [discrepancy,tolerance,Nat.cast_one,div_one] at hh
  linarith

end
end Veto

/- Sieve with primes between two powers of two. The upper exponent is the input bit length divided by the product of 32768 and the number of rounds. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

def startExp (w : ℕ) := 5*rounds w
def extent (w : ℕ) := 2^(rounds w-(w+15))
def depth (w : ℕ) := 1024*rounds w
def sieving (w : ℕ) := band (startExp w) (extent w)

variable {w : ℕ}

theorem square_le_rounds (hw : 4 ≤ w) : w*w ≤ rounds w := by
  unfold rounds
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ w h ih => rw [pow_succ]; nlinarith

theorem dominates (D : ℕ) : ∀ᶠ w in atTop, D*(w+1) ≤ rounds w := by
  filter_upwards [eventually_ge_atTop (D+4)] with w h
  apply le_trans _ (square_le_rounds (by omega))
  nlinarith

theorem rounds_large (hw : 10 ≤ w) : 1024 ≤ rounds w :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hw

theorem scale_slack (hw : 10 ≤ w) : 2*w+18 ≤ rounds w := by
  apply le_trans _ (square_le_rounds (by omega))
  nlinarith

theorem start_big (hw : 10 ≤ w) : 8 ≤ startExp w := by
  have := rounds_large hw
  unfold startExp
  omega

theorem start_le (hw : 10 ≤ w) : startExp w ≤ extent w := by
  have hh := scale_slack hw
  calc
    _ ≤ 2^(w+3) := by rw [pow_add]; unfold startExp rounds; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show w+3 ≤ rounds w-(w+15) by omega)

theorem extent_identity (hw : 10 ≤ w) : extent w * 2^(w+15) = degree w := by
  have hh := scale_slack hw
  rw [extent,←pow_add,Nat.sub_add_cancel (by omega : w+15 ≤ rounds w)]
  rfl

theorem room (hw : 10 ≤ w) :
    (extent w+5)*depth w+8*rounds w ≤ degree w ∧ extent w+2 ≤ degree w := by
  have hh := (start_big hw).trans (start_le hw)
  have hu := rounds_large hw
  have he : degree w = extent w*(rounds w*32768) := by
    rw [←extent_identity hw,pow_add]; rfl
  rw [he,depth]
  constructor <;> nlinarith

theorem input_gap (hw : 10 ≤ w) : 2^extent w+2^startExp w < bottom w := by
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (start_le hw)
  calc
    _ ≤ 2^(extent w+1) := by rw [pow_succ];omega
    _ < _ := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show extent w+1 < degree w from (room hw).2)

theorem offset_size (w : ℕ) {a : ℕ} (h : a < 2^width w) :
    2*a+1 ≤ 2^startExp w := by
  have hr : 0 < rounds w := Nat.two_pow_pos _
  have he : width w+1 ≤ startExp w := by unfold width startExp;omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [pow_succ]
  omega

theorem eight_le (hw : 10 ≤ w) : 8 ≤ 2^startExp w :=
  (start_big hw).trans Nat.lt_two_pow_self.le

theorem degree_cut (hw : 10 ≤ w) :
    (extent w:ℝ) * 2^(w+15) = 2^rounds w := by
  have he := extent_identity hw
  unfold degree at he
  exact_mod_cast he

end
end Veto

/- Each sieve term is bounded uniformly over the choice of the distinct forbidden residues. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {w s : ℕ}

theorem main_term (hw : 10 ≤ w) (hs : s ≤ 8) :
    survive (sieving w) s * (2:ℝ)^(s*rounds w) ≤ 2^(2368*(w+1)) := by
  have he : (startExp w : ℝ) ≤ (2:ℝ)^(w+3) := by
    exact_mod_cast (show startExp w ≤ 2^(w+3) by rw [pow_add];unfold startExp rounds;omega)
  have hu := band_many (start_big hw) (start_le hw) (hs.trans (eight_le hw))
  rw [mul_comm s,pow_mul,←degree_cut hw,mul_pow,←mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ (2^(w+15))^s))
  calc
    _ ≤ (2*((2:ℝ)^256*((2:ℝ)^(w+3))^8))^s * (2^(w+15))^s := by gcongr
    _ ≤ _ := by
      rw [←mul_pow,←pow_mul,←pow_add,←pow_succ',←pow_add,←pow_mul]
      apply pow_le_pow_right₀ (by norm_num)
      nlinarith

theorem sieve_tail (hw : 10 ≤ w) (hs : s ≤ 8) :
    (1/2:ℝ)^depth w * inflation (sieving w) s * 2^(s*rounds w) ≤ 1 := by
  have he : (extent w:ℝ) ≤ (2:ℝ)^rounds w := by
    unfold extent
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)
  have hu := band_error (start_big hw) (start_le hw) hs
  have ht := rounds_large hw
  rw [div_pow,one_pow,one_div,mul_assoc,inv_mul_le_iff₀ (by positivity),mul_one]
  apply le_trans (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 2^(s*rounds w)))
  calc
    _ ≤ ((2:ℝ)^256*(2^rounds w)^8)^16 * 2^(s*rounds w) := by gcongr
    _ ≤ _ := by
      rw [←pow_mul,←pow_add,←pow_mul,←pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      unfold depth
      have hi := Nat.mul_le_mul_right (rounds w) hs
      omega

theorem rounding_base (w : ℕ) (hs : s ≤ 8) :
    1 + (s:ℝ)*(sieving w).card ≤ 2^(extent w+5) := by
  have hi : (sieving w).card ≤ 2^extent w :=
    (card_le_card sdiff_subset).trans (primesTo_card _)
  have hn : 1+s*(sieving w).card ≤ 2^(extent w+5) := by
    rw [pow_add]
    have := Nat.two_pow_pos (extent w)
    nlinarith
  exact_mod_cast hn

theorem rounding (hw : 10 ≤ w) (hs : s ≤ 8) :
    (1+(s:ℝ)*(sieving w).card)^depth w * 2^(s*rounds w) ≤ (bottom w:ℝ) := by
  calc
    _ ≤ ((2:ℝ)^(extent w+5))^depth w * 2^(s*rounds w) := by
      gcongr
      exact rounding_base w hs
    _ ≤ _ := by
      rw [←pow_mul,←pow_add,bottom,Nat.cast_pow,Nat.cast_ofNat]
      apply pow_le_pow_right₀ (by norm_num)
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _) (room hw).1

end
end Veto

/- Uniform sieve estimate on one fibre. The bound is normalized by the number of even inputs. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {w : ℕ} {B : Finset ℕ}

theorem combine_terms (P N A B C X Y : ℝ)
    (hp : 0 ≤ P) (hn : 0 ≤ N) (hn' : N ≤ 2*P) (hx : 1 ≤ X)
    (ha : A*Y ≤ X) (hb : B*Y ≤ 1) (hc : C*Y ≤ N) :
    (2*N*A + 2*N*B + C)*Y ≤ P*(X*2^4) := by
  have h₁ := mul_le_mul_of_nonneg_left ha hn
  have h₂ := mul_le_mul_of_nonneg_left hb hn
  have h₃ := mul_le_mul_of_nonneg_right hn' (le_trans zero_le_one hx)
  have h₄ := le_mul_of_one_le_right hp hx
  linarith

theorem pool_bound (hw : 10 ≤ w)
    (hm : ∀ e ∈ B, e ≤ 2^startExp w) (hs : B.card ≤ 8) :
    ((pool (2*bottom w) (sieving w) B 1 0).card:ℝ) * 2^(B.card*rounds w) ≤
      pop w * 2^(2400*(w+1)) := by
  have hu := sift_upper (m := extent w) (2*bottom w) (depth w) B hm (hs.trans (eight_le hw))
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc (2*(bottom w:ℝ))] at hu
  apply (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 2^(B.card*rounds w))).trans
  have h₀ : (bottom w:ℝ) ≤ 2*pop w := by
    unfold pop
    exact_mod_cast choices_lower w
  apply (combine_terms _ _ _ _ _ _ _ (pop_pos w).le (by positivity) h₀
    (one_le_pow₀ (by norm_num)) (main_term hw hs) (sieve_tail hw hs) (rounding hw hs)).trans
  apply mul_le_mul_of_nonneg_left _ (pop_pos w).le
  rw [←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def forbidden (S : Seeds) := S.image (fun a => 2*a.toNat+1)

variable {S : Seeds} {n : ℕ}

theorem reduced_bounds {a : ℤ} (h : residue (width w) a = a) :
    0 ≤ a ∧ a.toNat < 2^width w := by
  have hh : 0 ≤ residue (width w) a := Int.emod_nonneg _ (by positivity)
  have hi : (residue (width w) a).toNat < 2^width w := addr_lt ..
  rw [h] at hh hi
  exact ⟨hh,hi⟩

theorem Hits.forbidden_card (h : Hits (w,n) S) : (forbidden S).card = S.card := by
  apply card_image_of_injOn
  intro a ha b hb he
  have h₁ := (reduced_bounds (h a ha).1).1
  have h₂ := (reduced_bounds (h b hb).1).1
  dsimp only at he
  omega

theorem Hits.small (h : Hits (w,n) S) : ∀ e ∈ forbidden S, e ≤ 2^startExp w := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := mem_image.mp he
  exact offset_size w (reduced_bounds (h a ha).1).2

theorem Hits.sifted (h : Hits (w,n) S) (hw : 10 ≤ w) (hn : n ∈ choices w) :
    n ∈ pool (2*bottom w) (sieving w) (forbidden S) 1 0 := by
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp (mem_filter.mp hn).1
  refine pool_mem.mpr ⟨hhi,Nat.modEq_one,?_⟩
  intro p hp he
  obtain ⟨hl,hu,hh⟩ := band_props hp
  have hv := input_gap hw
  have hs := h.small _ he
  obtain ⟨a,ha,he⟩ := mem_image.mp he
  have he' : 2*a.toNat+1 = n % p := he
  apply (h a ha).2 p hh.one_lt (by dsimp only; omega)
  have hm : 2*a.toNat+1 ≡ n [MOD p] := he' ▸ Nat.mod_modEq n p
  exact (Nat.modEq_iff_dvd' (by omega)).mp hm

end
end Veto

/- Every short list of different complementary primes costs essentially one full bit per site and round. Include a flag to ensure the whole counted fibre is valid. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

def marked (S : Ω → Seeds) (ω : Ω) := (S ω,decide (Hits ω (S ω)))

theorem fibre_bound {S : Ω → Seeds} {ω : Ω} {s : ℕ}
    (hw : 10 ≤ ω.1) (h : Hits ω (S ω)) (hc : (S ω).card = s) (hs : s ≤ 8) :
    freq (marked S) ω.1 (marked S ω) * 2^(s*rounds ω.1) ≤
      pop ω.1 * 2^(2400*(ω.1+1)) := by
  have hb : (forbidden (S ω)).card = s := h.forbidden_card.trans hc
  have hi : (choices ω.1).filter (fun n => marked S (ω.1,n) = marked S ω) ⊆
      pool (2*bottom ω.1) (sieving ω.1) (forbidden (S ω)) 1 0 := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    have hl : S (ω.1,n) = S ω := congrArg Prod.fst he
    have hf : decide (Hits (ω.1,n) (S (ω.1,n))) = decide (Hits ω (S ω)) := congrArg Prod.snd he
    rw [hl,decide_eq_true h] at hf
    exact (of_decide_eq_true hf).sifted hw hn
  have ht := pool_bound hw h.small (hb.le.trans hs)
  rw [hb] at ht
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ht
  unfold freq
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  simp only [mem_filter] at hn
  exact hi (mem_filter.mpr hn)

theorem rate_test (u v b : ℕ) (h : u+10000*v < 9999*b) :
    base^u*2^v < (2:ℝ)^b := by
  calc
    _ ≤ base^u*base^(10000*v) :=
      mul_le_mul_of_nonneg_left (pow2_upper v) (pow_nonneg base_pos.le _)
    _ = base^(u+10000*v) := (pow_add ..).symm
    _ < base^(9999*b) := pow_lt_pow_right₀ base_one h
    _ ≤ _ := pow2_lower b

theorem compare_cost {P F : ℝ} {u v b : ℕ} (hp : 0 < P) (h : u+10000*v < 9999*b)
    (hl : P ≤ base^u * F) (hh : F*2^b ≤ P*2^v) : False := by
  apply lt_irrefl (P*2^b)
  calc
    _ ≤ base^u * F * 2^b := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = base^u * (F * 2^b) := mul_assoc _ _ _
    _ ≤ base^u * (P * 2^v) := mul_le_mul_of_nonneg_left hh (pow_nonneg base_pos.le _)
    _ = P * (base^u * 2^v) := mul_left_comm ..
    _ < _ := mul_lt_mul_of_pos_left (rate_test _ _ _ h) hp

theorem scarcity : Sparse := by
  intro s S hs hs' hh ha
  have hc : Cost S (fun ω => 9997*s*rounds ω.1) :=
    Cost.congr ha (hh.mono fun _ he => he.1.recover)
  have hd : Cost (marked S) (fun ω => 9997*s*rounds ω.1) :=
    hc.withTiny (Tiny.bool (fun ω => decide (Hits ω (S ω)))) (fun _ u b => (u,b))
  obtain ⟨C,hC⟩ := hd
  obtain ⟨ω,he,h₁,h₂,h₃⟩ := (hh.and (hC.and
    ((later_ge 10).and (later (dominates (C+24000001)))))).exists
  have hb := fibre_bound h₂ he.1 he.2 hs'
  apply compare_cost (pop_pos ω.1) _ h₁ hb
  have hi := Nat.mul_le_mul_right (rounds ω.1) hs
  rw [add_mul C] at h₃
  simp only [Nat.mul_assoc 9997]
  omega

theorem prime_unsplit {n : ℕ} (h : Nat.Prime n) : Unsplit n := by
  intro p hp hu hd
  rcases (Nat.dvd_prime h).mp hd with h|h <;> omega

end
end Veto
