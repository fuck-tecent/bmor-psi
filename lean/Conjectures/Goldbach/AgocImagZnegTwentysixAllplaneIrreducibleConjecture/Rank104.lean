import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Euler104
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Budgets

/- Adapted for discriminant -104 from andrewli06's proof for discriminant -164,
Goldbach commit 1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac, Apache-2.0.
The changes here are for the six-class bound and the prime above two. -/

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

def bucket (L : ℝ) (p : Idl) := ⌈250 * ell p / L⌉₊ - 1
def poolP (L : ℝ) := band L (6*L)
def mult (I p : Idl) := (normalizedFactors I).count p
def rankOf (L : ℝ) (I : Idl) := ∑ p ∈ poolP L, mult I p * bucket L p

theorem bucket_eq (hl : 0 < L) (hp : L < ell p) (j : ℕ) :
    bucket L p = j ↔ (j:ℝ)/250 * L < ell p ∧ ell p ≤ ((j:ℝ)+1)/250 * L := by
  have hx := Nat.ceil_pos.mpr (show 0 < 250*ell p / L by
    have := hl.trans hp
    positivity)
  have he : bucket L p = j ↔ j < ⌈250*ell p / L⌉₊ ∧ ⌈250*ell p/L⌉₊ ≤ j+1 := by
    unfold bucket
    omega
  rw [he,Nat.lt_ceil,Nat.ceil_le,Nat.cast_add,Nat.cast_one,lt_div_iff₀ hl,div_le_iff₀ hl]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem bucket_min (hl : 0 < L) (hp : L < ell p) : 250 ≤ bucket L p := by
  have hh : 250 < ⌈250*ell p / L⌉₊ := by
    rw [Nat.lt_ceil,lt_div_iff₀ hl]
    push_cast
    linarith
  unfold bucket
  omega

theorem rank_one (L : ℝ) : rankOf L 1 = 0 := by
  simp only [rankOf,mult,normalizedFactors_one,Multiset.count_zero,zero_mul,sum_const_zero]

theorem rank_mul (L : ℝ) (hi : I ≠ 0) (hj : J ≠ 0) :
    rankOf L (I*J) = rankOf L I + rankOf L J := by
  simp only [rankOf,mult,normalizedFactors_mul hi hj,Multiset.count_add,add_mul,sum_add_distrib]

theorem rank_prime (hp : p ∈ poolP L) : rankOf L p = bucket L p := by
  have h := (mem_band.mp hp).1
  simp only [rankOf,mult,normalizedFactors_irreducible h.irreducible,normalize_eq,
    Multiset.count_singleton]
  rw [sum_eq_single_of_mem p hp]
  · simp
  exact fun i _ hi => by simp [hi]

theorem mult_factors {p : Idl} (hi : I ≠ 0) (hn : j ≤ mult I p) : p^j ∣ I := by
  have h := Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp hn)
  rwa [Multiset.prod_replicate,associated_iff_eq.mp (prod_normalizedFactors hi)] at h

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

def Rich (L : ℝ) (I : Idl) : Prop := Rough L I ∧ ell I ≤ 53/10*L

theorem Rich.factors (h : Rich L I) (hl : 0 < L) :
    ∀ p ∈ normalizedFactors I, p ∈ poolP L := by
  intro p hp
  obtain ⟨hp,hd⟩ := (mem_normalizedFactors_iff h.1.1).mp hp
  exact mem_band.mpr ⟨hp,h.1.2 p hp hd,(ell_mono hd h.1.1).trans (by linarith [h.2])⟩

theorem Rich.dvd (h : Rich L I) (hd : J ∣ I) : Rich L J :=
  ⟨⟨ne_zero_of_dvd_ne_zero h.1.1 hd,fun p hp he => h.1.2 p hp (dvd_trans he hd)⟩,
    (ell_mono hd h.1.1).trans h.2⟩

theorem log_multiset (s : Multiset Idl) (t : Finset Idl)
    (ht : ∀ q ∈ t, Prime q) (hs : ∀ q ∈ s, q ∈ t) :
    s.prod ≠ 0 ∧ ell s.prod = ∑ p ∈ t, (s.count p:ℝ) * ell p := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.prod_zero,one_ne_zero,ne_eq,not_false_eq_true,ell_one,
      Multiset.count_zero,Nat.cast_zero,zero_mul,sum_const_zero,and_self]
  | @cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    obtain ⟨hp,he⟩ := ih (fun q hq => hs _ (Multiset.mem_cons_of_mem hq))
    rw [Multiset.prod_cons]
    refine ⟨mul_ne_zero (ht a ha).ne_zero hp,?_⟩
    rw [ell_mul (ht a ha).ne_zero hp,he,add_comm]
    simp only [Multiset.count_cons,Nat.cast_add,add_mul,sum_add_distrib]
    congr 1
    rw [sum_eq_single_of_mem a ha]
    · simp
    exact fun i _ hi => by simp [hi]

theorem Rich.log_eq (h : Rich L I) (hl : 0 < L) :
    ell I = ∑ p ∈ poolP L, (mult I p:ℝ) * ell p := by
  have he := (log_multiset (normalizedFactors I) (poolP L)
    (fun _ h => (mem_band.mp h).1) (h.factors hl)).2
  rwa [associated_iff_eq.mp (prod_normalizedFactors h.1.1)] at he

theorem Rich.card_eq (h : Rich L I) (hl : 0 < L) :
    (normalizedFactors I).card = ∑ p ∈ poolP L, mult I p :=
  (Multiset.sum_count_eq_card (h.factors hl)).symm

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

theorem Rich.card_pos (h : Rich L I) (hne : I ≠ 1) :
    0 < (normalizedFactors I).card := by
  by_contra! hn
  have hz := Multiset.card_eq_zero.mp (by omega : (normalizedFactors I).card = 0)
  have h₁ := associated_iff_eq.mp (prod_normalizedFactors h.1.1)
  rw [hz,Multiset.prod_zero] at h₁
  exact hne h₁.symm

theorem Rich.rank_min (h : Rich L I) (hl : 0 < L) :
    (normalizedFactors I).card * 250 ≤ rankOf L I := by
  rw [h.card_eq hl,sum_mul]
  exact sum_le_sum fun p hp => Nat.mul_le_mul_left _ (bucket_min hl (mem_band.mp hp).2.1)

theorem Rich.rank_ge (h : Rich L I) (hl : 0 < L) (hne : I ≠ 1) : 250 ≤ rankOf L I :=
  le_trans (by have := h.card_pos hne;omega) (h.rank_min hl)

theorem Rich.rank_log (h : Rich L I) (hl : 0 < L) :
    (rankOf L I:ℝ) * L ≤ 250 * ell I ∧
      250 * ell I ≤ ((rankOf L I:ℝ) + (normalizedFactors I).card) * L := by
  rw [h.log_eq hl,h.card_eq hl,rankOf,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib,sum_mul,
    mul_sum,sum_mul]
  constructor
  · apply sum_le_sum
    intro p hp
    rw [Nat.cast_mul]
    have he := ((bucket_eq hl (mem_band.mp hp).2.1 _) |>.mp rfl).1
    linarith only [mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg (α := ℝ) (mult I p))]
  apply sum_le_sum
  intro p hp
  rw [Nat.cast_mul]
  have he := ((bucket_eq hl (mem_band.mp hp).2.1 _) |>.mp rfl).2
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (mult I p))]

theorem Rich.rank_le (h : Rich L I) (hl : 0 < L) : rankOf L I ≤ 1325 := by
  have hu : (rankOf L I:ℝ) * L ≤ 1325 * L := by linarith [(h.rank_log hl).1,h.2]
  exact_mod_cast (mul_le_mul_iff_left₀ hl).mp hu

theorem Rich.card_le (h : Rich L I) (hl : 0 < L) :
    (normalizedFactors I).card ≤ 5 := by
  have := h.rank_le hl
  have := h.rank_min hl
  omega

theorem Rich.log_le (h : Rich L I) (hl : 0 < L) :
    250 * ell I ≤ ((rankOf L I:ℝ) + 5) * L := by
  have hh : ((normalizedFactors I).card:ℝ) ≤ 5 := by exact_mod_cast h.card_le hl
  exact (h.rank_log hl).2.trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hh) hl.le)

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

abbrev Atom := Idl × ℕ
def atoms (L : ℝ) := poolP L ×ˢ ({1,2} : Finset ℕ)
def value (q : Atom) := q.1 ^ q.2

theorem atom_sum (L : ℝ) (f : Atom → ℝ) :
    (∑ q ∈ atoms L, f q) = ∑ p ∈ poolP L, (f (p,1) + f (p,2)) := by
  rw [atoms,sum_product]
  apply sum_congr rfl
  intro p _
  rw [sum_pair (by decide : (1:ℕ) ≠ 2)]

theorem value_one (p : Idl) : value (p,1) = p := pow_one _
theorem value_two (p : Idl) : value (p,2) = p^2 := rfl

theorem atom_nz {q : Atom} (hq : q ∈ atoms L) : value q ≠ 0 :=
  pow_ne_zero _ (mem_band.mp (mem_product.mp hq).1).1.ne_zero

theorem rank_square (hp : p ∈ poolP L) : rankOf L (p^2) = 2 * bucket L p := by
  have hn := (mem_band.mp hp).1.ne_zero
  rw [sq,rank_mul _ hn hn,rank_prime hp,two_mul]

theorem atom_rank_min (hl : 0 < L) {q : Atom} (hq : q ∈ atoms L) :
    250 ≤ rankOf L (value q) := by
  rcases q with ⟨p,k⟩
  simp only [atoms,mem_product,mem_insert,mem_singleton] at hq
  obtain ⟨hp,hk⟩ := hq
  have hh := bucket_min hl (mem_band.mp hp).2.1
  rcases hk with rfl|rfl
  · rwa [value_one,rank_prime hp]
  rw [value_two,rank_square hp]
  omega

theorem cover_mult (hl : 0 < L) (h : Rich L I) (hp : p ∈ poolP L) :
    ((mult I p:ℝ) * (bucket L p:ℝ)) ≤
      (if p ∣ I then (rankOf L p:ℝ) else 0) +
      (if p^2 ∣ I then 2 * (rankOf L (p^2):ℝ) else 0) := by
  have hn : mult I p ≤ 5 := (Multiset.count_le_card _ _).trans (h.card_le hl)
  rw [rank_prime hp,rank_square hp,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h₂ : 2 ≤ mult I p
  · have hd := mult_factors h.1.1 h₂
    rw [ite_eq_left (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd),ite_eq_left hd]
    have hx : (mult I p:ℝ) ≤ 5 := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) (bucket L p))]
  have he : 0 ≤ (if p^2 ∣ I then 2 * (2 * (bucket L p:ℝ)) else 0) := by split <;> positivity
  by_cases h₁ : 1 ≤ mult I p
  · have hd : p ∣ I := by simpa only [pow_one] using mult_factors h.1.1 h₁
    rw [ite_eq_left hd,show mult I p = 1 by omega,Nat.cast_one,one_mul]
    exact le_add_of_nonneg_right he
  rw [show mult I p = 0 by omega,Nat.cast_zero,zero_mul]
  exact add_nonneg (by split <;> positivity) he

theorem rank_cover (hl : 0 < L) (h : Rich L I) :
    (rankOf L I:ℝ) ≤ ∑ q ∈ atoms L, if value q ∣ I then (q.2:ℝ) * (rankOf L (value q):ℝ) else 0 := by
  rw [atom_sum]
  unfold rankOf
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro p hp
  simp only [Nat.cast_mul,value_one,value_two,Nat.cast_one,Nat.cast_ofNat,one_mul]
  exact cover_mult hl h hp

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

def sliceQ (L : ℝ) (j : ℕ) :=
  (atoms L).filter (fun q => rankOf L (value q) = j)

def loadOf (L : ℝ) (j : ℕ) (C : Cl) : ℝ :=
  ∑ q ∈ sliceQ L j with cl (value q) = C, (q.2:ℝ) * (j:ℝ) * invN (value q)

def qBand (L : ℝ) (j : ℕ) := band ((j:ℝ)/250 * L) (((j:ℝ)+1)/250 * L)

theorem prime_estimate (hl : 0 < L) (C : Cl) (j : ℕ) :
    (∑ p ∈ poolP L, if rankOf L p = j ∧ cl p = C then (j:ℝ)*invN p else 0) ≤
      (j:ℝ) * ∑ p ∈ qBand L j with cl p = C, invN p := by
  rw [← sum_filter,mul_sum]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (invN_nonneg _))
  intro p hp
  obtain ⟨ha,hb,hc⟩ := mem_filter.mp hp
  rw [rank_prime ha] at hb
  obtain ⟨hp',hm,_⟩ := mem_band.mp ha
  exact mem_filter.mpr ⟨mem_band.mpr ⟨hp', (bucket_eq hl hm j).mp hb⟩,hc⟩

theorem square_estimate (hp : p ∈ poolP L) :
    invN (p^2) ≤ exp (-L) * invN p := by
  have h := max_g hp
  unfold g at h
  rw [sq,invN_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (invN_nonneg _)

theorem load_bound (hl : 0 < L) (C : Cl) (j : ℕ) :
    loadOf L j C ≤
      (j:ℝ) * (∑ p ∈ qBand L j with cl p = C, invN p) +
      (2*(j:ℝ)) * exp (-L) * (∑ p ∈ poolP L, invN p) := by
  rw [loadOf,sliceQ,filter_filter,sum_filter,atom_sum,sum_add_distrib]
  simp only [value_one,value_two,Nat.cast_one,Nat.cast_ofNat,one_mul]
  refine add_le_add (prime_estimate hl C j) ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  by_cases hx : rankOf L (p^2) = j ∧ cl (p^2) = C
  · erw [ite_eq_left hx,mul_assoc (2*(j:ℝ))]
    exact mul_le_mul_of_nonneg_left (square_estimate hp) (by positivity)
  erw [ite_eq_right hx]
  exact mul_nonneg (by positivity) (invN_nonneg _)

end Disc104.Fine
end

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

theorem q_log (j : ℕ) (hj : 0 < j) :
    (j:ℝ) * (density * log ((((j:ℝ)+1)/250) / ((j:ℝ)/250))) < density := by
  have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  rw [div_div_div_cancel_right₀ (by norm_num : (250:ℝ) ≠ 0),mul_left_comm]
  have h : ((j:ℝ)+1)/j ≠ 1 := ne_of_gt ((one_lt_div hp).mpr (by linarith))
  apply mul_lt_of_lt_one_right density_pos
  have ht := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (by positivity) h) hp
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at ht
  linarith

theorem poolP_limit : Tendsto (fun L => ∑ p ∈ poolP L, invN p) atTop (𝓝 (log 6)) := by
  simpa only [poolP,one_mul,div_one] using
    prime_band (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) ≤ 6)

theorem class_load (C : Cl) (hj : j ∈ Ico 250 1326) :
    ∀ᶠ L in atTop, loadOf L j C ≤ density := by
  obtain ⟨hx,_⟩ := mem_Ico.mp hj
  have hp : 0 < j := by omega
  have ht := (class_band C (by positivity : (0:ℝ) < (j:ℝ)/250)
    (by linarith : (j:ℝ)/250 ≤ ((j:ℝ)+1)/250)).const_mul (j:ℝ)
  have hu := ht.add ((tendsto_exp_neg_atTop_nhds_zero.const_mul (2*(j:ℝ))).mul poolP_limit)
  rw [mul_zero,zero_mul,add_zero] at hu
  filter_upwards [eventually_gt_atTop (0:ℝ),hu.eventually_lt_const (q_log j hp)] with L h₀ h
  exact (load_bound h₀ C j).trans h.le

def squareLoad (L : ℝ) (j : ℕ) :=
  ∑ q ∈ sliceQ L j with q.2 ≠ 1, (q.2:ℝ) * (j:ℝ) * invN (value q)

theorem squares_small (j : ℕ) :
    ∀ᶠ L in atTop, squareLoad L j ≤ 1/100000000000 := by
  have hu := (tendsto_exp_neg_atTop_nhds_zero.const_mul (2*(j:ℝ))).mul poolP_limit
  rw [mul_zero,zero_mul] at hu
  filter_upwards [hu.eventually_lt_const (by norm_num : (0:ℝ) < 1/100000000000)] with L h
  refine le_trans ?_ h.le
  rw [squareLoad,sliceQ,filter_filter,sum_filter,atom_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  simp only [ne_eq,not_true_eq_false,and_false,ite_false,zero_add,value_two,
    Nat.cast_ofNat,show (2:ℕ) = 1 ↔ False by decide,not_false_eq_true,and_true]
  split
  · rw [mul_assoc (2*(j:ℝ))]
    exact mul_le_mul_of_nonneg_left (square_estimate hp) (by positivity)
  exact mul_nonneg (by positivity) (invN_nonneg _)

def Sparse (L : ℝ) : Prop :=
  0 < L ∧ ∀ j ∈ Ico 250 1326, ∀ C, loadOf L j C ≤ density

theorem sparse : ∀ᶠ L in atTop, Sparse L := by
  have he : ∀ᶠ L in atTop, ∀ j ∈ Ico 250 1326, ∀ C : Cl, loadOf L j C ≤ density :=
    (eventually_all_finset _).mpr fun j hj => eventually_all.mpr fun C => class_load C hj
  exact (eventually_gt_atTop (0:ℝ)).and he

end Disc104.Fine
end
