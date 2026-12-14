import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Base104

/- Adapted for discriminant -104 from andrewli06's proof for discriminant -164,
Goldbach commit 1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac, Apache-2.0.
The changes here are for the six-class bound and the prime above two. -/

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

def bucket (L : ℝ) (p : Idl) := ⌈200 * ell p / L⌉₊ - 1
def poolP (L : ℝ) := band L (4*L)
def mult (I p : Idl) := (normalizedFactors I).count p
def rankOf (L : ℝ) (I : Idl) := ∑ p ∈ poolP L, mult I p * bucket L p

theorem bucket_eq (hl : 0 < L) (hp : L < ell p) (j : ℕ) :
    bucket L p = j ↔ (j:ℝ)/200 * L < ell p ∧ ell p ≤ ((j:ℝ)+1)/200 * L := by
  have hx := Nat.ceil_pos.mpr (show 0 < 200*ell p / L by
    have := hl.trans hp
    positivity)
  have he : bucket L p = j ↔ j < ⌈200*ell p / L⌉₊ ∧ ⌈200*ell p/L⌉₊ ≤ j+1 := by
    unfold bucket
    omega
  rw [he,Nat.lt_ceil,Nat.ceil_le,Nat.cast_add,Nat.cast_one,lt_div_iff₀ hl,div_le_iff₀ hl]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem bucket_min (hl : 0 < L) (hp : L < ell p) : 200 ≤ bucket L p := by
  have hh : 200 < ⌈200*ell p / L⌉₊ := by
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

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

def Rich (L : ℝ) (I : Idl) : Prop := Rough L I ∧ ell I ≤ 399/100*L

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

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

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
    (normalizedFactors I).card * 200 ≤ rankOf L I := by
  rw [h.card_eq hl,sum_mul]
  exact sum_le_sum fun p hp => Nat.mul_le_mul_left _ (bucket_min hl (mem_band.mp hp).2.1)

theorem Rich.rank_ge (h : Rich L I) (hl : 0 < L) (hne : I ≠ 1) : 200 ≤ rankOf L I :=
  le_trans (by have := h.card_pos hne;omega) (h.rank_min hl)

theorem Rich.rank_log (h : Rich L I) (hl : 0 < L) :
    (rankOf L I:ℝ) * L ≤ 200 * ell I ∧
      200 * ell I ≤ ((rankOf L I:ℝ) + (normalizedFactors I).card) * L := by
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

theorem Rich.rank_le (h : Rich L I) (hl : 0 < L) : rankOf L I ≤ 798 := by
  have hu : (rankOf L I:ℝ) * L ≤ 798 * L := by linarith [(h.rank_log hl).1,h.2]
  exact_mod_cast (mul_le_mul_iff_left₀ hl).mp hu

theorem Rich.card_le (h : Rich L I) (hl : 0 < L) :
    (normalizedFactors I).card ≤ 3 := by
  have := h.rank_le hl
  have := h.rank_min hl
  omega

theorem Rich.log_le (h : Rich L I) (hl : 0 < L) :
    200 * ell I ≤ ((rankOf L I:ℝ) + 3) * L := by
  have hh : ((normalizedFactors I).card:ℝ) ≤ 3 := by exact_mod_cast h.card_le hl
  exact (h.rank_log hl).2.trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hh) hl.le)

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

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
    200 ≤ rankOf L (value q) := by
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
      (if p^2 ∣ I then (rankOf L (p^2):ℝ) else 0) := by
  have hn : mult I p ≤ 3 := (Multiset.count_le_card _ _).trans (h.card_le hl)
  rw [rank_prime hp,rank_square hp,Nat.cast_mul,Nat.cast_ofNat]
  by_cases h₂ : 2 ≤ mult I p
  · have hd := mult_factors h.1.1 h₂
    rw [ite_eq_left (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd),ite_eq_left hd]
    have hx : (mult I p:ℝ) ≤ 3 := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) (bucket L p))]
  have he : 0 ≤ (if p^2 ∣ I then 2 * (bucket L p:ℝ) else 0) := by split <;> positivity
  by_cases h₁ : 1 ≤ mult I p
  · have hd : p ∣ I := by simpa only [pow_one] using mult_factors h.1.1 h₁
    rw [ite_eq_left hd,show mult I p = 1 by omega,Nat.cast_one,one_mul]
    exact le_add_of_nonneg_right he
  rw [show mult I p = 0 by omega,Nat.cast_zero,zero_mul]
  exact add_nonneg (by split <;> positivity) he

theorem rank_cover (hl : 0 < L) (h : Rich L I) :
    (rankOf L I:ℝ) ≤ ∑ q ∈ atoms L, if value q ∣ I then (rankOf L (value q):ℝ) else 0 := by
  rw [atom_sum]
  unfold rankOf
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro p hp
  rw [Nat.cast_mul,value_one,value_two]
  exact cover_mult hl h hp

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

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
  ∑ q ∈ sliceQ L j with cl (value q) = C, (j:ℝ) * invN (value q)

def qBand (L : ℝ) (j : ℕ) := band ((j:ℝ)/200 * L) (((j:ℝ)+1)/200 * L)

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
      (j:ℝ) * exp (-L) * (∑ p ∈ poolP L, invN p) := by
  rw [loadOf,sliceQ,filter_filter,sum_filter,atom_sum,sum_add_distrib]
  simp only [value_one,value_two]
  refine add_le_add (prime_estimate hl C j) ?_
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  by_cases hx : rankOf L (p^2) = j ∧ cl (p^2) = C
  · erw [ite_eq_left hx,mul_assoc]
    exact mul_le_mul_of_nonneg_left (square_estimate hp) (Nat.cast_nonneg _)
  erw [ite_eq_right hx]
  exact mul_nonneg (by positivity) (invN_nonneg _)

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

theorem q_log (j : ℕ) (hj : 0 < j) :
    (j:ℝ) * (density * log ((((j:ℝ)+1)/200) / ((j:ℝ)/200))) < density := by
  have hp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  rw [div_div_div_cancel_right₀ (by norm_num : (200:ℝ) ≠ 0),mul_left_comm]
  have h : ((j:ℝ)+1)/j ≠ 1 := ne_of_gt ((one_lt_div hp).mpr (by linarith))
  apply mul_lt_of_lt_one_right density_pos
  have ht := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (by positivity) h) hp
  rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at ht
  linarith

theorem poolP_limit : Tendsto (fun L => ∑ p ∈ poolP L, invN p) atTop (𝓝 (log 4)) := by
  simpa only [poolP,one_mul,div_one] using
    prime_band (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) ≤ 4)

theorem class_load (C : Cl) (hj : j ∈ Ico 200 799) :
    ∀ᶠ L in atTop, loadOf L j C ≤ density := by
  obtain ⟨hx,_⟩ := mem_Ico.mp hj
  have hp : 0 < j := by omega
  have ht := (class_band C (by positivity : (0:ℝ) < (j:ℝ)/200)
    (by linarith : (j:ℝ)/200 ≤ ((j:ℝ)+1)/200)).const_mul (j:ℝ)
  have hu := ht.add ((tendsto_exp_neg_atTop_nhds_zero.const_mul (j:ℝ)).mul poolP_limit)
  rw [mul_zero,zero_mul,add_zero] at hu
  filter_upwards [eventually_gt_atTop (0:ℝ),hu.eventually_lt_const (q_log j hp)] with L h₀ h
  exact (load_bound h₀ C j).trans h.le

def Sparse (L : ℝ) : Prop :=
  0 < L ∧ ∀ j ∈ Ico 200 799, ∀ C, loadOf L j C ≤ density

theorem sparse : ∀ᶠ L in atTop, Sparse L := by
  have he : ∀ᶠ L in atTop, ∀ j ∈ Ico 200 799, ∀ C : Cl, loadOf L j C ≤ density :=
    (eventually_all_finset _).mpr fun j hj => eventually_all.mpr fun C => class_load C hj
  exact (eventually_gt_atTop (0:ℝ)).and he

theorem Sparse.all (h : Sparse L) (hj : j ∈ Ico 200 799) :
    (∑ q ∈ sliceQ L j, (j:ℝ) * invN (value q)) ≤ 1 := by
  have ht := sum_le_sum (s := univ) (fun C _ => h.2 j hj C)
  unfold loadOf at ht
  rw [sum_fibers_eq _ _ (fun q => cl (value q)) _ (fun _ _ => mem_univ _),total_density] at ht
  exact ht

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

def lot (L : ℝ) :=
  (ball (exp (399/100*L))).filter (Rough L)

def pile (L : ℝ) (j : ℕ) (C : Cl) :=
  (lot L).filter (fun I => rankOf L I = j ∧ cl I = C)

def massSum (L : ℝ) (j : ℕ) (C : Cl) :=
  ∑ I ∈ pile L j C, invN I

theorem mem_lot : I ∈ lot L ↔ Rich L I := by
  rw [lot,mem_filter,mem_ball (exp_pos _).le]
  exact ⟨fun h => ⟨h.2,(ell_le h.2.1).mpr h.1.2⟩,
    fun h => ⟨⟨h.1.1,(ell_le h.1.1).mp h.2⟩,h.1⟩⟩

theorem mem_pile {C : Cl} : I ∈ pile L j C ↔ Rich L I ∧ rankOf L I = j ∧ cl I = C := by
  rw [pile,mem_filter,mem_lot]

theorem massSum_nonneg (L : ℝ) (j : ℕ) (C : Cl) :
    0 ≤ massSum L j C := sum_nonneg fun _ _ => invN_nonneg _

theorem trivial_rank (hl : 0 < L) (hi : Rich L I) (hj : rankOf L I < 200) :
    I = 1 := by
  by_contra he
  exact hj.not_ge (hi.rank_ge hl he)

theorem tiny_mass (hl : 0 < L) (C : Cl) (hj : 0 < j) (hj' : j < 200) :
    massSum L j C = 0 := by
  have he : pile L j C = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro I hi
    obtain ⟨h₁,h₂,_⟩ := mem_pile.mp hi
    rw [trivial_rank hl h₁ (by omega),rank_one] at h₂
    omega
  rw [massSum,he,sum_empty]

theorem zero_pile (hl : 0 < L) (C : Cl) : pile L 0 C ⊆ {1} := by
  intro I hi
  obtain ⟨h₁,h₂,_⟩ := mem_pile.mp hi
  exact mem_singleton.mpr (trivial_rank hl h₁ (by omega))

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

def pieces (L : ℝ) (j : ℕ) (C : Cl) (I : Idl) :=
  (pile L j C).filter (I ∣ ·)

def contribution (L : ℝ) (j : ℕ) (C : Cl) (q : Atom) : ℝ :=
  (rankOf L (value q):ℝ) * ∑ J ∈ pieces L j C (value q), invN J

variable {C : Cl} {q : Atom} {r : ℕ}

theorem piece_factor (h : J ∈ pieces L j C I) :
    rankOf L I ≤ j ∧ ∃ A ∈ pile L (j-rankOf L I) ((cl I)⁻¹ * C), J = I*A := by
  obtain ⟨h₀,⟨A,rfl⟩⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂,h₃⟩ := mem_pile.mp h₀
  have hA := h₁.dvd (dvd_mul_left A I)
  have hI := h₁.dvd (dvd_mul_right I A)
  rw [rank_mul L hI.1.1 hA.1.1] at h₂
  rw [cl_mul hI.1.1 hA.1.1] at h₃
  exact ⟨by omega,A,mem_pile.mpr ⟨hA,by omega,eq_inv_mul_iff_mul_eq.mpr h₃⟩,rfl⟩

theorem pieces_le (hi : I ≠ 0) :
    (∑ J ∈ pieces L j C I, invN J) ≤
      invN I * massSum L (j-rankOf L I) ((cl I)⁻¹ * C) := by
  let t := pile L (j-rankOf L I) ((cl I)⁻¹ * C)
  have hs : pieces L j C I ⊆ t.image (fun A => I*A) := by
    intro J hJ
    obtain ⟨A,hA,he⟩ := (piece_factor hJ).2
    exact mem_image.mpr ⟨A,hA,he.symm⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs fun J _ _ => invN_nonneg _)
  rw [sum_image (mul_right_injective₀ hi).injOn,massSum,mul_sum]
  exact le_of_eq (sum_congr rfl (fun A _ => invN_mul I A))

theorem pieces_end (hl : 0 < L) (hr : rankOf L I = j) (h : J ∈ pieces L j C I) :
    J = I ∧ cl I = C := by
  obtain ⟨A,hA,rfl⟩ := (piece_factor h).2
  rw [hr,Nat.sub_self] at hA
  have he := mem_singleton.mp (zero_pile hl _ hA)
  have h₃ := (mem_pile.mp (mem_filter.mp h).1).2.2
  rw [he,mul_one] at h₃ ⊢
  exact ⟨rfl,h₃⟩

theorem pieces_cut (hl : 0 < L) (hr : rankOf L I = j) (C : Cl) :
    (∑ J ∈ pieces L j C I, invN J) ≤ if cl I = C then invN I else 0 := by
  split
  · have hu : pieces L j C I ⊆ {I} := fun _ he => mem_singleton.mpr (pieces_end hl hr he).1
    exact le_trans (sum_le_sum_of_subset_of_nonneg hu (fun J _ _ => invN_nonneg J))
      (sum_singleton _ _).le
  next hn =>
    have he : pieces L j C I = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun J hj => hn (pieces_end hl hr hj).2)
    rw [he,sum_empty]

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

theorem atom_total (hl : 0 < L) (C : Cl) (j : ℕ) :
    (j:ℝ) * massSum L j C ≤ ∑ q ∈ atoms L, contribution L j C q := by
  have he (q : Atom) : contribution L j C q =
      ∑ I ∈ pile L j C, (if value q ∣ I then (rankOf L (value q):ℝ) else 0) * invN I := by
    rw [contribution,pieces,mul_sum,sum_filter]
    exact sum_congr rfl fun _ _ => by rw [ite_mul,zero_mul]
  simp_rw [he]
  rw [sum_comm,massSum,mul_sum]
  refine sum_le_sum fun I hi => ?_
  rw [← sum_mul]
  obtain ⟨h₁,h₂,_⟩ := mem_pile.mp hi
  apply mul_le_mul_of_nonneg_right _ (invN_nonneg I)
  rw [← h₂]
  exact rank_cover hl h₁

theorem atom_range (hl : 0 < L) (C : Cl) (j : ℕ) :
    (j:ℝ) * massSum L j C ≤
      ∑ r ∈ Icc 200 j, ∑ q ∈ sliceQ L r, contribution L j C q := by
  unfold sliceQ
  rw [sum_fibers]
  apply (atom_total hl C j).trans
  apply le_of_eq
  symm
  apply sum_subset (filter_subset _ _)
  intro q hq hn
  have hx : pieces L j C (value q) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun I hI => hn (mem_filter.mpr ⟨hq,?_⟩)
    exact mem_Icc.mpr ⟨atom_rank_min hl hq,(piece_factor hI).1⟩
  rw [contribution,hx,sum_empty,mul_zero]

theorem atom_end (h : Sparse L) (C : Cl) (hj : j ∈ Ico 200 799) :
    (∑ q ∈ sliceQ L j, contribution L j C q) ≤ density * G (j-j) := by
  rw [Nat.sub_self,G_one,mul_one]
  apply le_trans _ (h.2 j hj C)
  rw [loadOf,sum_filter]
  refine sum_le_sum fun q hq => ?_
  have he := (mem_filter.mp hq).2
  rw [contribution,he]
  refine le_trans (mul_le_mul_of_nonneg_left (pieces_cut h.1 he C) (Nat.cast_nonneg j)) ?_
  rw [mul_ite,mul_zero]

theorem atom_middle (h : Sparse L) (C : Cl) (hj : j ∈ Ico 200 799)
    {r : ℕ} (hr : 200 ≤ r) (hr' : r < j)
    (hi : ∀ t < j, 0 < t → ∀ D : Cl, massSum L t D ≤ density * G t) :
    (∑ q ∈ sliceQ L r, contribution L j C q) ≤ density * G (j-r) := by
  have hn : r ∈ Ico 200 799 := mem_Ico.mpr ⟨hr,hr'.trans (mem_Ico.mp hj).2⟩
  have hs := mul_le_mul_of_nonneg_right (h.all hn)
    (mul_nonneg density_pos.le (G_nonneg (j-r)))
  rw [sum_mul,one_mul] at hs
  apply le_trans _ hs
  refine sum_le_sum fun q hq => ?_
  obtain ⟨ha,he⟩ := mem_filter.mp hq
  rw [contribution,he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (pieces_le (atom_nz ha)).trans
  rw [he]
  exact mul_le_mul_of_nonneg_left (hi (j-r) (by omega) (by omega) _) (invN_nonneg _)

end Disc104
end

open Finset Filter Topology
noncomputable section
namespace Disc104

open NumberField
open scoped Classical nonZeroDivisors

open Mine41 Real

variable {B L M : ℝ} {p : Idl}

open SieveCertificate

open UniqueFactorizationMonoid
variable {I J : Idl} {j : ℕ}

theorem reverse_g (j : ℕ) :
    (∑ r ∈ Icc 200 j, G (j-r)) = ∑ t ∈ range (j+1-200), G t := by
  apply sum_bij' (fun i _ => j-i) (fun i _ => j-i)
  · intro i hi
    rw [mem_Icc] at hi
    rw [mem_range]
    omega
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i hi
    rw [mem_Icc] at hi
    omega
  · intro i hi
    rw [mem_range] at hi
    omega
  intro i hi
  rfl

theorem Sparse.mass (h : Sparse L) :
    ∀ j ≤ 798, 0 < j → ∀ C : Cl, massSum L j C ≤ density * G j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hj' C
    by_cases he : j < 200
    · rw [tiny_mass h.1 C hj' he]
      exact mul_nonneg density_pos.le (G_nonneg _)
    have hr : j ∈ Ico 200 799 := mem_Ico.mpr ⟨by omega,by omega⟩
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hj' : (0:ℝ) < j)).mp
    calc
      _ ≤ ∑ r ∈ Icc 200 j, ∑ q ∈ sliceQ L r, contribution L j C q := atom_range h.1 _ _
      _ ≤ ∑ r ∈ Icc 200 j, density * G (j-r) := by
        refine sum_le_sum fun r hᵣ => ?_
        obtain ⟨hl,hu⟩ := mem_Icc.mp hᵣ
        rcases hu.eq_or_lt with rfl|hlt
        · exact atom_end h C hr
        exact atom_middle h C hr hl hlt (fun t ht => ih t ht (ht.le.trans hj))
      _ = density * ∑ t ∈ range (j+1-200), G t := by rw [← mul_sum,reverse_g]
      _ ≤ _ := by
        rw [mul_left_comm (j:ℝ)]
        exact mul_le_mul_of_nonneg_left (G_recur hj) density_pos.le

theorem Sparse.cost (h : Sparse L) (C : Cl) :
    (∑ j ∈ Ico 200 799, massSum L j C * price j) ≤ density * (5/2) := by
  calc
    _ ≤ ∑ j ∈ Ico 200 799, density * (G j * price j) := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_assoc]
      obtain ⟨ha,hb⟩ := mem_Ico.mp hj
      exact mul_le_mul_of_nonneg_right (h.mass j (by omega) (by omega) C) (price_pos j).le
    _ = density * ∑ j ∈ Ico 200 799, G j * price j := by rw [mul_sum]
    _ ≤ density * (5/2) := mul_le_mul_of_nonneg_left rough_budget density_pos.le


end Disc104
end
