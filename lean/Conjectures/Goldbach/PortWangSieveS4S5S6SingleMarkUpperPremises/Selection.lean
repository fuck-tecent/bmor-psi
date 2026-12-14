import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve
import Mathlib
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers

section

/-! The marked factor lies in a half-open interval of powers. -/
noncomputable section
namespace WangS4
open Finset WangSieve

def marks (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b

def markWeight (N : ℕ) (a b : ℝ) : ArithmeticFunction ℝ :=
  ∑ q ∈ marks N a b, mark q

def totalLevel (k : ℕ) := ⌊((2^k:ℕ):ℝ) ^ (54525/100000:ℝ)⌋₊

variable {N q : ℕ} {a b : ℝ}

theorem mem_marks : q ∈ marks N a b ↔ q ≤ N ∧ q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^a ≤ q ∧ (q:ℝ) < (N:ℝ)^b := by
  simp only [marks,mem_filter,mem_range,Nat.lt_succ_iff]

theorem markWeight_apply (N : ℕ) (a b : ℝ) (r : ℕ) :
    markWeight N a b r = if r ∈ marks N a b then 1 else 0 := by
  rw [markWeight,arith_sum_apply]
  by_cases h : r ∈ marks N a b
  · have h₀ := (mem_marks.mp h).2.1.ne_zero
    simp [mark_apply,h₀,h]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun q hq => by
      rw [mark_apply,ite_eq_right]
      exact fun he => h (he.1.symm ▸ hq)

theorem markWeight_bound (N : ℕ) (a b : ℝ) (r : ℕ) : |markWeight N a b r| ≤ 1 := by
  rw [markWeight_apply]
  split <;> norm_num

theorem markWeight_mem (h : markWeight N a b q ≠ 0) : q ∈ marks N a b := by
  by_contra hn
  exact h (by rw [markWeight_apply,ite_eq_right hn])

end WangS4

end
end

section

/-! Delete the upper-sieve terms whose ordered prime set reaches an
exceptional initial segment. -/
noncomputable section
namespace WangS4
open Finset WangSieve Dyadic2k.RI
open scoped Classical

def goodUpper (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D : ℕ) :
    ArithmeticFunction ℝ where
  toFun d := if Covered bad d.primeFactors then 0 else rosserArithmeticWeight Q D true d
  map_zero' := by simp

theorem goodUpper_apply (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D d : ℕ) :
    goodUpper bad Q D d =
      if Covered bad d.primeFactors then 0 else rosserArithmeticWeight Q D true d := rfl

theorem goodUpper_ne_zero {bad : Fin 4 → Finset ℕ → Prop} {Q : Finset ℕ} {D d : ℕ}
    (h : goodUpper bad Q D d ≠ 0) : rosserArithmeticWeight Q D true d ≠ 0 := by
  intro he
  simp [goodUpper_apply,he] at h

theorem goodUpper_abs_le_one (bad : Fin 4 → Finset ℕ → Prop) (Q : Finset ℕ) (D d : ℕ) :
    |goodUpper bad Q D d| ≤ 1 := by
  rw [goodUpper_apply]
  split
  · norm_num
  apply rosserArithmeticWeight_abs_le_one

theorem goodUpper_empty (Q : Finset ℕ) (D : ℕ) :
    goodUpper (fun _ _ => False) Q D = rosserArithmeticWeight Q D true := by
  ext d
  simp [goodUpper_apply,Covered]

end WangS4

end
end

section

/-! A single exceptional initial segment of the upper sieve with a fixed prime mark.
The exponent m is the upper endpoint of the cell containing the mark. -/

noncomputable section
namespace WangS4
open Finset
open WangS1 (bin finalPair)

def bad (k : ℕ) (m : ℝ) (s : Finset ℕ) : Prop :=
  s.card = 4 ∧
  (∀ p ∈ s, 607/10000 ≤ bin k p) ∧
  ∃ p q, finalPair s p q ∧
    9994/10000 ≤ 2*(m + ∑ z ∈ s, bin k z) + bin k p ∧
    m + (∑ z ∈ s.erase p, bin k z) + 2*bin k q ≤ 54523/100000

theorem bad_total {k : ℕ} {m : ℝ} {s : Finset ℕ} (h : bad k m s) :
    m + (∑ z ∈ s, bin k z) ≤ 48453/100000 := by
  obtain ⟨_,hlo,p,q,hpq,_,hcut⟩ := h
  have hle := WangSieve.bin_mono k (hpq.2.2.1 q (mem_erase.mp hpq.2.1).2)
  rw [← add_sum_erase _ _ hpq.1]
  linarith only [hlo p hpq.1,hle,hcut]

theorem bad_min_le {k : ℕ} {m : ℝ} {s : Finset ℕ} (h : bad k m s)
    (hm : 25/128 ≤ m) {p : ℕ} (hp : p ∈ s) (hmin : ∀ q ∈ s, p ≤ q) :
    bin k p ≤ 7/100 := by
  obtain ⟨hc,_,p',q,hpq,_,hcut⟩ := h
  have he : p = p' := le_antisymm (hmin p' hpq.1) (hpq.2.2.1 p hp)
  subst p'
  have hle := WangSieve.bin_mono k (hmin q (mem_erase.mp hpq.2.1).2)
  have hsum : 4 * bin k p ≤ ∑ z ∈ s, bin k z := by
    simpa only [sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat] using
      sum_le_sum (fun z hz => WangSieve.bin_mono k (hmin z hz))
  rw [← add_sum_erase _ _ hp] at hsum
  linarith only [hle,hcut,hsum,hm]

end WangS4

end
end

section

/-! For an upper sieve the sign of the pairing is reversed. We apply the
initial segment argument to the negative of the upper weight, removing even prefixes.
The two unweighted identities come from the project's SieveLayers file. -/

noncomputable section
namespace WangS4
open Finset WangSieve Dyadic2k.RI
open scoped Classical
open private Dyadic2k.RI.upperRosserSetWeight_pair_nonneg from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers
open private Dyadic2k.RI.upperRosserWeight_prod_eq_setWeight from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveLayers

variable {B : Fin 4 → Finset ℕ → Prop} {Q : Finset ℕ} {D : ℕ}

theorem upper_mask_data (hQ : ∀ p ∈ Q, p.Prime) (hD : ∀ p ∈ Q, p < D)
    (hb : ∀ i s, B i s → Even s.card) :
    MaskData B Q (fun s => -upperRosserSetWeight D s) where
  pair q hq s _ hmin := by
    rw [← neg_add, neg_nonpos]
    exact Dyadic2k.RI.upperRosserSetWeight_pair_nonneg (fun h => (hmin q h).false)
      (hQ q hq) (hD q hq) (fun p hp => (hmin p hp).le)
  bad_nonpos i s _ h := by
    unfold upperRosserSetWeight
    simp only [ite_eq_left (hb i s h)]
    split <;> norm_num
  le_one s _ := by
    unfold upperRosserSetWeight
    split_ifs <;> norm_num

theorem upper_on_prod {s : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hs : s ⊆ Q) :
    rosserArithmeticWeight Q D true (s.prod id) = upperRosserSetWeight D s := by
  have hsq : Squarefree (Q.prod id) := by
    have h := Nat.squarefree_prod_primeFactors (Q.prod id)
    rwa [primeSet_factors hQ] at h
  exact Dyadic2k.RI.upperRosserWeight_prod_eq_setWeight hsq (by rwa [primeSet_factors hQ])

theorem negative_on_prod {s : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hs : s ⊆ Q) :
    -goodUpper B Q D (s.prod id) = mask B (fun t => -upperRosserSetWeight D t) s := by
  rw [goodUpper_apply, primeSet_factors (fun p hp => hQ p (hs hp)), upper_on_prod hQ hs,mask]
  split <;> simp

theorem negative_on_divisors (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) {m : ℕ} (hm : m ≠ 0) :
    -divisorSum (goodUpper B Q D) m =
      ∑ s ∈ (Q ∩ m.primeFactors).powerset, mask B (fun t => -upperRosserSetWeight D t) s := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hs (d) (hd : goodUpper B Q D d ≠ 0) : d ∈ (Q.prod id).divisors :=
    (rosserArithmeticWeight_support _ _ _ hQ (goodUpper_ne_zero hd)).1
  rw [divisorSum, sum_on_primeSet hp _ hs hm, ← sum_neg_distrib]
  exact sum_congr rfl (fun _ h => negative_on_prod hp ((mem_powerset.mp h).trans inter_subset_left))

theorem upper_mass (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p) (hD : ∀ p ∈ Q, p < D)
    (hb : ∀ i s, B i s → Even s.card) :
    oddTotientMass D (goodUpper B Q D) ≤
      oddTotientMass D (rosserArithmeticWeight Q D true) := by
  have hp (p) (hq : p ∈ Q) := (hQ p hq).1
  have hg (p) (hq : p ∈ Q) : 0 ≤ phiWeight p ∧ phiWeight p ≤ 1 := by
    have h2 : 2 < p := lt_of_le_of_ne (hp p hq).two_le (by
      rintro rfl
      exact (by decide : ¬Odd (2:ℕ)) (hQ 2 hq).2)
    exact phiWeight_bounds h2
  have hs (n) (hn : rosserArithmeticWeight Q D true n ≠ 0) :
      n ∈ (Q.prod id).divisors ∧ Odd n ∧ n ≤ D := by
    obtain ⟨hd,ho,hl,_⟩ := rosserArithmeticWeight_support _ _ _ hQ hn
    exact ⟨hd,ho,hl.le⟩
  rw [oddMass_on_sets hp _ (fun n hn => hs n (goodUpper_ne_zero hn)), oddMass_on_sets hp _ hs]
  apply neg_le_neg_iff.mp
  simp only [← sum_neg_distrib, ← neg_mul]
  refine le_trans ?_ ((upper_mask_data hp hD hb).weighted_le phiWeight hg |>.trans_eq ?_)
  · exact le_of_eq (sum_congr rfl (fun _ h => by rw [upper_on_prod hp (mem_powerset.mp h)]))
  · exact sum_congr rfl (fun _ h => by rw [negative_on_prod hp (mem_powerset.mp h)])

end WangS4

end
end

section

/-! Rational grid and upper levels for the three single-mark intervals. -/
noncomputable section
namespace WangS4

def a (j : ℕ) : ℝ := (625+(j:ℝ))/3200
def b (j : ℕ) : ℝ := (626+(j:ℝ))/3200
def d (j : ℕ) : ℝ := 54522/100000 - b j
def s (j : ℕ) : ℝ := (545218/1000000 - b j)/(9/100)

def upperCut : ℝ := 449/30000
def upperExp : ℝ := 45/1000

theorem a_zero : a 0 = 25/128 := by norm_num [a]
theorem a_end : a 175 = 1/4 := by norm_num [a]
theorem b_end : b 174 = 1/4 := by norm_num [b]

theorem b_next (j : ℕ) : b j = a (j+1) := by
  unfold a b
  push_cast
  ring

theorem a_step (j : ℕ) : b j - a j = 1/3200 := by unfold a b; ring

theorem interval_bounds {j : ℕ} (hj : j < 175) :
    25/128 ≤ a j ∧ a j < b j ∧ b j ≤ 1/4 := by
  have h : (j:ℝ) ≤ 174 := by exact_mod_cast (show j ≤ 174 by omega)
  unfold a b
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) j]
  constructor <;> linarith

theorem bd (j : ℕ) : b j + d j = 54522/100000 := by unfold d; ring

theorem d_bounds {j : ℕ} (hj : j < 175) : 295/1000 ≤ d j ∧ d j ≤ 35/100 := by
  obtain ⟨ha,hb,hc⟩ := interval_bounds hj
  unfold d
  constructor <;> linarith

theorem s_bounds {j : ℕ} (hj : j < 175) : 3 ≤ s j ∧ s j ≤ 4 := by
  obtain ⟨ha,hb,hc⟩ := interval_bounds hj
  unfold s
  constructor <;> linarith

theorem s_gap (j : ℕ) : 9/100 * s j < d j := by
  unfold s d
  linarith

end WangS4

end
end

section

/-! The sieve used to cover a deleted initial segment only involves primes strictly
smaller than every member of the initial segment. The product with the marked
prime is absorbed into the same dyadic upper bound. -/

noncomputable section
namespace WangS4
open Finset WangSieve Dyadic2k.RI
open WangS1 (bin)

def auxQ (η : ℝ) (N : ℕ) := band η upperCut N
def auxD (N : ℕ) := ⌊(N:ℝ)^upperExp⌋₊
def auxW (η : ℝ) (N : ℕ) := rosserArithmeticWeight (auxQ η N) (auxD N) true
def errorD (k : ℕ) (y : ℝ) := ⌊((2^k:ℕ):ℝ)^(48453/100000-y)⌋₊
def errorW (η y : ℝ) (k N : ℕ) :=
  marked (fun _ => bad k y) 0 (largeQ η N)
def restore (η y : ℝ) (k N : ℕ) := errorW η y k N * auxW η N
def pruned (η y z : ℝ) (k N : ℕ) :=
  goodUpper (fun _ => bad k y) (largeQ η N) ⌊(N:ℝ)^z⌋₊
def selectedWeight (η x y z : ℝ) (k N : ℕ) (seed : ArithmeticFunction ℝ) :=
  markWeight N x y * (seed * pruned η y z k N)
def restoreWeight (η x y : ℝ) (k N : ℕ) (seed : ArithmeticFunction ℝ) :=
  markWeight N x y * (seed * restore η y k N)

variable {k N r n p q : ℕ} {η x y z : ℝ}

theorem auxQ_sub (hN : 1 ≤ N) : auxQ η N ⊆ largeQ η N := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨primeSet_mono hN (show upperCut ≤ 9/100 by norm_num [upperCut]) hp,hn⟩

theorem smaller (hk : 1000 ≤ k) (hu : N ≤ 2^k) {S : Finset ℕ}
    (hb : bad k y S) (hp : p ∈ S) (hp0 : p ≠ 0) (hq : q ∈ auxQ η N) :
    q < p := by
  have hpos : 1 < ((2^k:ℕ):ℝ) := by
    exact_mod_cast (Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < 2))
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hkR : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hl := (hb.2.1 p hp).trans (min_le_right _ _)
  rw [le_div_iff₀ (by linarith : (0:ℝ) < k), Nat.cast_add, Nat.cast_one] at hl
  refine (Nat.cast_lt (α := ℝ)).mp ?_
  calc
    (q:ℝ) ≤ (N:ℝ)^upperCut := (band_mem.mp hq).2.2.2.2
    _ ≤ ((2^k:ℕ):ℝ)^upperCut := Real.rpow_le_rpow (by positivity) hn (by norm_num [upperCut])
    _ < ((2^k:ℕ):ℝ)^(59/1000:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hpos (by norm_num [upperCut])
    _ ≤ p := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      calc
        _ ≤ (2:ℝ)^((Nat.log 2 p : ℕ):ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hkR, hl])
        _ ≤ p := by rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 hp0

theorem error_aux_coprime (hk : 1000 ≤ k) (hu : N ≤ 2^k)
    (hn : errorW η y k N n ≠ 0) (hr : auxW η N r ≠ 0) : Nat.Coprime n r := by
  obtain ⟨_,_,_,hb,_⟩ := marked_nonzero (fun _ hp => band_info hp) hn
  obtain ⟨_,_,_,hsub⟩ := rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hr
  apply Nat.coprime_of_dvd
  intro p hp hpn hpr
  have hp' := Nat.mem_primeFactors.mpr ⟨hp,hpn,show n ≠ 0 by rintro rfl; simp at hn⟩
  have hq' := Nat.mem_primeFactors.mpr ⟨hp,hpr,show r ≠ 0 by rintro rfl; simp at hr⟩
  exact (smaller hk hu hb hp' hp.ne_zero (hsub hq')).false

theorem restore_prime (hN : 1 ≤ N) :
    HasPrimeSupport (largeQ η N) (restore η y k N) :=
  prime_support_mul (fun _ h => (marked_nonzero (fun _ hp => band_info hp) h).2.2.1)
    (prime_support_le (fun _ h =>
      (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) h).2.2.2) (auxQ_sub hN))

theorem pruned_prime : HasPrimeSupport (largeQ η N) (pruned η y z k N) :=
  fun _ h => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp)
    (goodUpper_ne_zero h)).2.2.2

theorem pruned_support : Supported ⌊(N:ℝ)^z⌋₊ (pruned η y z k N) := by
  intro n h
  by_contra hn
  exact goodUpper_ne_zero hn (rosser_support (fun _ hp => band_info hp) le_rfl n h)

theorem error_support_ex (hk : 0 < k) (hu : N ≤ 2^k) (hn : errorW η y k N n ≠ 0) :
    n ∈ ((largeQ η N).prod id).divisors ∧ Odd n ∧ n ≤ errorD k y := by
  obtain ⟨hd,ho,_⟩ := marked_nonzero (fun _ h => band_info h) hn
  refine ⟨hd,ho,?_⟩
  obtain ⟨S,hS,rfl⟩ := marked_support hn
  obtain ⟨hsub,hb⟩ := mem_badSets.mp hS
  have hp (p) (h : p ∈ S) : (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ) := by
    have hh := (band_mem.mp (hsub h)).2.2.2.2
    exact hh.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num))
  apply Nat.le_floor
  rw [Nat.cast_prod]
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun p h => cast_le_pow_bin hk (hp p h))) ?_
  rw [← Real.rpow_sum_of_pos (zero_lt_one.trans_le (dyadic_one k))]
  exact Real.rpow_le_rpow_of_exponent_le (dyadic_one k) (by simp only [id_eq]; linarith only [bad_total hb])

theorem error_support (hk : 0 < k) (hu : N ≤ 2^k) : Supported (errorD k y) (errorW η y k N) :=
  fun _ h => Classical.byContradiction (fun hn => h (error_support_ex hk hu hn).2)

theorem error_mass (hk : 0 < k) (hu : N ≤ 2^k) (η y : ℝ) :
    oddTotientMass (errorD k y) (errorW η y k N) =
      ∑ S ∈ badSets (fun _ => bad k y) 0 (largeQ η N), ∏ p ∈ S, phiWeight p := by
  have hp (p) (h : p ∈ largeQ η N) := (band_info h).1
  rw [oddMass_on_sets hp _ (fun _ h => error_support_ex hk hu h), badSets, sum_filter]
  apply sum_congr rfl
  intro S hs
  rw [errorW, marked_prod hp (mem_powerset.mp hs)]
  split <;> simp

end WangS4

end
end

section

/-! The ordinary term is kept separate from the exceptional corrections. -/
noncomputable section
namespace WangS4
open WangSieve Dyadic2k.RI

def upperWeight (η a b d : ℝ) (N : ℕ) (seed : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  markWeight N a b * (seed * rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^d⌋₊ true)

end WangS4

end
end

section

/-!
The marked prime is larger than every sieve prime. Hence the three
totient masses multiply without a diagonal or a coprimality loss.
-/
noncomputable section
namespace WangS4.Ordinary
open Finset WangSieve Dyadic2k.RI

variable {N k q : ℕ} {x y z η : ℝ} {seed : ArithmeticFunction ℝ}

theorem mark_support : Supported ⌊(N:ℝ)^y⌋₊ (markWeight N x y) := by
  intro p hp
  by_contra h
  have hm := mem_marks.mp (markWeight_mem h)
  exact hp ⟨hm.2.2.1,Nat.le_floor hm.2.2.2.2.2.le⟩

theorem mark_mass (N : ℕ) (x y : ℝ) :
    oddTotientMass ⌊(N:ℝ)^y⌋₊ (markWeight N x y) = ∑ q ∈ marks N x y, phiWeight q := by
  unfold oddTotientMass
  trans ∑ q ∈ marks N x y, markWeight N x y q / (q.totient : ℝ)
  · symm
    apply sum_subset
    · intro p hp
      obtain ⟨_,hpr,ho,_,_,hu⟩ := mem_marks.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,Nat.le_floor hu.le⟩,ho⟩
    intro p _ hp
    rw [markWeight_apply,ite_eq_right hp,zero_div]
  refine sum_congr rfl (fun q hq => ?_)
  have hpr := (mem_marks.mp hq).2.1
  rw [markWeight_apply,ite_eq_left hq,Nat.totient_prime hpr,
    Nat.cast_sub hpr.pos,Nat.cast_one,phiWeight]

theorem mark_sum_nonneg (N : ℕ) (x y : ℝ) : 0 ≤ ∑ q ∈ marks N x y, phiWeight q := by
  refine sum_nonneg fun q hq => ?_
  have h := mem_marks.mp hq
  exact (phiWeight_bounds (h.2.1.odd_iff.mp h.2.2.1)).1

theorem upper_budget (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 54522/100000) :
    ⌊(N:ℝ)^y⌋₊ * (smallLevel N * ⌊(N:ℝ)^z⌋₊) ≤ WangS4.totalLevel k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hg (r : ℝ) (hr : 0 ≤ r) : (⌊(N:ℝ)^r⌋₊ : ℝ) ≤ ((2^k:ℕ):ℝ)^r :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr)
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul]
  refine le_trans (mul_le_mul (hg _ hy)
    (mul_le_mul (hg _ (by norm_num : (0:ℝ) ≤ 1/100000)) (hg _ hz)
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add h0, ← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [h])

theorem tail_support (hs : Seed η N seed) (z : ℝ) :
    Supported (smallLevel N * ⌊(N:ℝ)^z⌋₊)
      (seed * rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true) :=
  oddSupport_convolution le_rfl hs.support
    (rosser_support (fun _ h => band_info h) le_rfl)

theorem upper_support (hs : Seed η N seed) (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 54522/100000) :
    Supported (WangS4.totalLevel k) (upperWeight η x y z N seed) :=
  oddSupport_convolution (upper_budget hu hy hz h) mark_support (tail_support hs z)

theorem rosser_large_prime (η : ℝ) (N D : ℕ) :
    HasPrimeSupport (largeQ η N) (rosserArithmeticWeight (largeQ η N) D true) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ h => band_info h) hn).2.2.2

theorem upper_inner_prime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N) (D : ℕ) :
    HasPrimeSupport (primeSet (9/100) N)
      (seed * rosserArithmeticWeight (largeQ η N) D true) := by
  rw [← band_union hN hη]
  exact prime_support_mul (prime_support_le hs.prime subset_union_left)
    (prime_support_le (rosser_large_prime η N D) subset_union_right)

theorem mark_prime_coprime (hN : 1 < N) (hx : 9/100 < x) (hm : q ∈ marks N x y)
    {f : ArithmeticFunction ℝ} (hf : HasPrimeSupport (primeSet (9/100) N) f)
    {r : ℕ} (hr : f r ≠ 0) : q.Coprime r := by
  have hp := (mem_marks.mp hm).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hs := hf _ hr (Nat.mem_primeFactors.mpr ⟨hp,hd,fun h => hr (by simp [h])⟩)
  exact (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN : (1:ℝ) < N) hx).not_ge
    ((mem_marks.mp hm).2.2.2.2.1.trans (primeSet_mem.mp hs).2.2.2)

theorem mass_identity (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 < N)
    (hu : N ≤ 2^k) (hx : 9/100 < x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 54522/100000) :
    oddTotientMass (WangS4.totalLevel k) (upperWeight η x y z N seed) =
      (∑ q ∈ marks N x y, phiWeight q) *
        (oddTotientMass (smallLevel N) seed *
          oddTotientMass ⌊(N:ℝ)^z⌋₊ (rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true)) := by
  rw [upperWeight, oddTotientMass_convolution (upper_budget hu hy hz h)
    mark_support (tail_support hs z)
    (fun _ _ hq hr => mark_prime_coprime hN hx (markWeight_mem hq)
      (upper_inner_prime hs hη hN.le _) hr),
    mark_mass, oddTotientMass_convolution (g := rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true)
      le_rfl hs.support
      (rosser_support (fun _ h => band_info h) le_rfl)
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η (9/100) N)
        hs.prime (rosser_large_prime η N _))]

end WangS4.Ordinary

end
end

section

/-! The three marked odd von Mangoldt sums used in the upper bound. -/
noncomputable section
namespace WangS4
open Finset Filter WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt)

def targetSum (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ Ico 1 N with Odd n, vonMangoldt n *
    (divisorSum (markWeight N x y) (N-n) * sieveSetIndicator (primeSet (9/100) N) (N-n))

def CountBounds : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N →
    targetSum N (25/128) (1/4) ≤ (325923/100000:ℝ)*base N ∧
    targetSum N (1/4) (57/224) ≤ (27/100:ℝ)*base N ∧
    targetSum N (57/224) (29/100) ≤ (229/100:ℝ)*base N

theorem targetSum_add {N : ℕ} (hN : 1 ≤ N) {x y z : ℝ} (h : x ≤ y) (h' : y ≤ z) :
    targetSum N x z = targetSum N x y + targetSum N y z := by
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hx := Real.rpow_le_rpow_of_exponent_le h1 h
  have hy := Real.rpow_le_rpow_of_exponent_le h1 h'
  have hw (q : ℕ) :
      markWeight N x z q = markWeight N x y q + markWeight N y z q := by
    simp only [markWeight_apply,mem_marks]
    by_cases hp : q ≤ N ∧ q.Prime ∧ Odd q ∧ ¬ q ∣ N
    · obtain ⟨hq,hp,ho,hd⟩ := hp
      simp only [hq,hp,ho,hd,not_false_eq_true,true_and]
      split_ifs <;> norm_num <;> grind
    · have hn (r s : ℝ) : ¬(q ≤ N ∧ q.Prime ∧ Odd q ∧ ¬q ∣ N ∧
          (N:ℝ)^r ≤ q ∧ (q:ℝ) < (N:ℝ)^s) := by tauto
      simp only [ite_eq_right (hn _ _),add_zero]
  unfold targetSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold divisorSum
  simp only [hw,sum_add_distrib,add_mul,mul_add]

theorem targetSum_initial {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    targetSum N (a 0) (a r) = ∑ j ∈ range r, targetSum N (a j) (b j) := by
  induction r with
  | zero =>
    have hz (q : ℕ) : markWeight N (a 0) (a 0) q = 0 := by
      rw [markWeight_apply,ite_eq_right]
      intro h
      have ht := (mem_marks.mp h).2.2.2.2
      exact not_lt_of_ge ht.1 ht.2
    simp [targetSum,divisorSum,hz]
  | succ r ih =>
    have hx : a 0 ≤ a r := by unfold a; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
    have hy : a r ≤ b r := by linarith only [a_step r]
    rw [sum_range_succ,← ih,← b_next, targetSum_add hN hx hy]

theorem targetSum_grid (N : ℕ) :
    targetSum N (25/128) (1/4) = ∑ j ∈ range 175, targetSum N (a j) (b j) := by
  by_cases hN : 1 ≤ N
  · rw [← a_zero,← a_end]
    exact targetSum_initial hN 175
  · have hn : N = 0 := by omega
    simp [targetSum,hn]

end WangS4

end
end

section

/-! For the upper sieve the sign in the pairing argument is reversed.
One index suffices for the deleted prefixes, so the restoring term is
charged only once. -/

noncomputable section
namespace WangS4.Point
open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical

variable {k N m : ℕ} {η y z : ℝ}

def singleBad (k : ℕ) (y : ℝ) (i : Fin 4) (S : Finset ℕ) := i = 0 ∧ bad k y S

theorem single_covered {s : Finset ℕ} :
    Covered (fun _ => bad k y) s ↔ Covered (singleBad k y) s := by
  constructor
  · rintro ⟨p,hp,_,hb⟩
    exact ⟨p,hp,0,rfl,hb⟩
  · rintro ⟨p,hp,i,_,hb⟩
    exact ⟨p,hp,i,hb⟩

theorem single_sum (hm : m ≠ 0) :
    -divisorSum (pruned η y z k N) m =
      ∑ s ∈ (largeQ η N ∩ m.primeFactors).powerset,
        mask (singleBad k y) (fun t => -upperRosserSetWeight ⌊(N:ℝ)^z⌋₊ t) s := by
  rw [pruned,negative_on_divisors (Q := largeQ η N) (fun _ h => band_info h) hm]
  refine sum_congr rfl fun s _ => ?_
  exact if_congr single_covered rfl rfl

theorem restore_sum (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hm : m ≠ 0) :
    divisorSum (restore η y k N) m =
      ((badSets (singleBad k y) 0 (largeQ η N ∩ m.primeFactors)).card : ℝ) *
        divisorSum (auxW η N) m := by
  rw [restore,divisorSum_convolution_of_coprime (f := errorW η y k N) (g := auxW η N)
    (fun _ _ => error_aux_coprime hk hu) hm]
  have he : divisorSum (errorW η y k N) m =
      ((badSets (fun _ => bad k y) 0 (largeQ η N ∩ m.primeFactors)).card : ℝ) :=
    sum_marked (Q := largeQ η N) (bad := fun _ => bad k y) (i := 0)
      (fun _ h => (band_info h).1) hm
  have ha : badSets (fun _ => bad k y) 0 (largeQ η N ∩ m.primeFactors) =
      badSets (singleBad k y) 0 (largeQ η N ∩ m.primeFactors) := by
    ext t
    simp only [mem_badSets,singleBad,true_and]
  rw [he,ha]

theorem sieve_nn (Q : Finset ℕ) (m : ℕ) : 0 ≤ sieveSetIndicator Q m := by
  unfold sieveSetIndicator
  split <;> norm_num

theorem upper_deleted (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hN : 1 ≤ N) (hm : m ≠ 0)
    (hD : 1 < ⌊(N:ℝ)^z⌋₊) (hcut : ∀ p ∈ largeQ η N, p < ⌊(N:ℝ)^z⌋₊)
    (haux : sieveSetIndicator (auxQ η N) m ≤ divisorSum (auxW η N) m) :
    sieveSetIndicator (largeQ η N) m ≤
      divisorSum (pruned η y z k N) m + divisorSum (restore η y k N) m := by
  let S := largeQ η N ∩ m.primeFactors
  have hS : S ⊆ largeQ η N := inter_subset_left
  have hEmpty : S = ∅ ↔ ∀ p ∈ largeQ η N, ¬p ∣ m := by
    constructor
    · intro he p hp hd
      have h : p ∈ S := mem_inter.mpr
        ⟨hp,Nat.mem_primeFactors.mpr ⟨(band_info hp).1,hd,hm⟩⟩
      rw [he] at h
      exact notMem_empty _ h
    · intro he
      exact eq_empty_iff_forall_notMem.mpr fun p hp =>
        he p (mem_inter.mp hp).1 (Nat.dvd_of_mem_primeFactors (mem_inter.mp hp).2)
  have hI : sieveSetIndicator (largeQ η N) m = if S = ∅ then 1 else 0 := by
    rw [sieveSetIndicator]
    exact if_congr hEmpty.symm rfl rfl
  have h0 := (sieve_nn _ _).trans haux
  have hmain := single_sum (η := η) (y := y) (z := z) (k := k) (N := N) hm
  have hr := restore_sum (η := η) (y := y) hk hu hm
  rw [hI,hr]
  by_cases h : S = ∅
  · rw [ite_eq_left h]
    have hp : -divisorSum (pruned η y z k N) m = -1 := by
      rw [hmain,show largeQ η N ∩ m.primeFactors = ∅ from h]
      simp [mask,Covered,upperRosserSetWeight,UpperRosserAdmissibleSet,hD]
    refine le_add_of_le_of_nonneg (by linarith only [hp]) (mul_nonneg (Nat.cast_nonneg _) h0)
  rw [ite_eq_right h]
  let C := fun i : Fin 4 => if i = 0 then divisorSum (auxW η N) m else 0
  have hc (i : Fin 4) : 0 ≤ C i := by unfold C; split <;> first | exact h0 | exact le_rfl
  have hcover : ∀ q ∈ S, (∀ p ∈ S, q ≤ p) →
      ∀ i t, t ⊆ S → singleBad k y i t → q ∈ t → 1 ≤ C i := by
    intro q hq hmin i t _ hi hqt
    obtain ⟨rfl,hb⟩ := hi
    have hv : ∀ p ∈ auxQ η N, ¬p ∣ m := by
      intro p hp hpm
      have hpS : p ∈ S := mem_inter.mpr
        ⟨auxQ_sub hN hp,Nat.mem_primeFactors.mpr ⟨(band_info hp).1,hpm,hm⟩⟩
      exact (smaller hk hu hb hqt (band_info (hS hq)).1.ne_zero hp).not_ge (hmin _ hpS)
    rw [sieveSetIndicator,ite_eq_left hv] at haux
    simpa only [C,ite_true] using haux
  have he (i : Fin 4) (t : Finset ℕ) (hb : singleBad k y i t) : Even t.card := by
    rw [hb.2.1]; decide
  have hd := upper_mask_data (fun _ hp => (band_info hp).1) hcut he
  have hw := hd.mask_sum_le hS C hc hcover
  rw [ite_eq_right h,zero_add,Finset.sum_eq_single (0 : Fin 4)] at hw
  · rw [show C 0 = divisorSum (auxW η N) m by simp [C]] at hw
    have ht := hmain.trans_le hw
    unfold S at ht
    linarith only [ht]
  · intro i _ hi; simp [C,hi]
  · simp

end WangS4.Point

end
end

section

/-! Multiply the pointwise upper sieve by its independent seed and then
by the mark. The two later bands do not require a deleted initial segment. -/

noncomputable section
namespace WangS4
open Finset Filter WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt_nonneg)

namespace Point

variable {η e x y z : ℝ} {N k : ℕ} {aL aU : ArithmeticFunction ℝ}

theorem prime_add {P : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport P g) : HasPrimeSupport P (f+g) := by
  intro n hn
  by_cases h : f n = 0
  · exact hg _ (fun h' => hn (by simp [h,h']))
  · exact hf _ h

theorem divisor_add (f g : ArithmeticFunction ℝ) (m : ℕ) :
    divisorSum ((f+g : ArithmeticFunction ℝ) : ℕ → ℝ) m = divisorSum f m + divisorSum g m := by
  simp only [divisorSum,add_apply,sum_add_distrib]

theorem upper_add (N : ℕ) (f g : ArithmeticFunction ℝ) :
    FIGold.upperSum N (f+g) = FIGold.upperSum N f + FIGold.upperSum N g := by
  simp only [FIGold.upperSum,divisor_add,mul_add,sum_add_distrib]

theorem target_le (hN : 1 < N) (hη : η ≤ 9/100) (hs : SeedPair η e N aL aU)
    (hx : 9/100 < x) {f : ArithmeticFunction ℝ} (hf : HasPrimeSupport (largeQ η N) f)
    (hu : ∀ m : ℕ, m ≠ 0 → sieveSetIndicator (largeQ η N) m ≤ divisorSum f m) :
    targetSum N x y ≤ FIGold.upperSum N (markWeight N x y * (aU*f)) := by
  have hp : HasPrimeSupport (primeSet (9/100) N) (aU*f) := by
    rw [← band_union hN.le hη]
    exact prime_support_mul (prime_support_le hs.upper.prime subset_union_left)
      (prime_support_le hf subset_union_right)
  have hzero : HasPrimeSupport (largeQ η N) 0 := fun _ h => False.elim (h rfl)
  unfold targetSum FIGold.upperSum
  refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
  have hm : N-n ≠ 0 := Nat.sub_ne_zero_of_lt (mem_Ico.mp (mem_filter.mp hn).1).2
  have hg : 0 ≤ divisorSum (markWeight N x y) (N-n) :=
    sum_nonneg fun q _ => by rw [markWeight_apply]; split <;> norm_num
  rw [divisorSum_convolution_of_coprime (f := markWeight N x y) (g := aU*f)
    (fun _ _ hq hr => Ordinary.mark_prime_coprime hN hx (markWeight_mem hq) hp hr) hm]
  apply mul_le_mul_of_nonneg_left _ hg
  have hz : divisorSum (0 : ArithmeticFunction ℝ) (N-n) ≤ sieveSetIndicator (largeQ η N) (N-n) :=
    by simpa [divisorSum] using sieve_nn (largeQ η N) (N-n)
  have ht := (presievedRosser_pointwise (band_disjoint η (9/100) N) aL aU 0 f
    hs.lower.prime hs.upper.prime hzero hf hm (hs.pointwise _ hm) ⟨hz,hu _ hm⟩).2
  rw [band_union hN.le hη] at ht
  exact ht

theorem repaired (hN : 1 < N) (hη : η ≤ 9/100) (hs : SeedPair η e N aL aU)
    (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hx : 9/100 < x)
    (hD : 1 < ⌊(N:ℝ)^z⌋₊) (hcut : ∀ p ∈ largeQ η N, p < ⌊(N:ℝ)^z⌋₊)
    (haux : ∀ m ≠ 0, sieveSetIndicator (auxQ η N) m ≤ divisorSum (auxW η N) m) :
    targetSum N x y ≤ FIGold.upperSum N (selectedWeight η x y z k N aU) +
      FIGold.upperSum N (restoreWeight η x y k N aU) := by
  have h := target_le (y := y) (f := pruned η y z k N + restore η y k N)
    hN hη hs hx (prime_add pruned_prime (restore_prime hN.le)) (fun m hm => by
      rw [divisor_add]
      exact upper_deleted hk hu hN.le hm hD hcut (haux m hm))
  rw [mul_add,mul_add,upper_add] at h
  exact h

theorem ordinary (hN : 1 < N) (hη : η ≤ 9/100) (hs : SeedPair η e N aL aU)
    (hx : 9/100 < x) (hD : 1 < ⌊(N:ℝ)^z⌋₊) (hcut : ∀ p ∈ largeQ η N, p < ⌊(N:ℝ)^z⌋₊) :
    targetSum N x y ≤ FIGold.upperSum N (upperWeight η x y z N aU) :=
  target_le hN hη hs hx (Ordinary.rosser_large_prime η N _)
    (fun _ hm => (rosser_divisor_sum_sandwich _ _ hm
      (fun _ h => (band_info h).1) hcut hD).2)

theorem level_ready {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∀ᶠ N : ℕ in atTop, ∀ η z : ℝ, b ≤ z →
      1 < ⌊(N:ℝ)^z⌋₊ ∧ ∀ p ∈ band η a N, p < ⌊(N:ℝ)^z⌋₊ := by
  filter_upwards [cut_level ha zero_lt_one (by simpa using hb : a*1 < b),
    (floor_power_tendsto (ha.trans_lt hb)).eventually_ge_atTop 2,
    eventually_gt_atTop 1] with N hcut h2 hN η z hz
  rw [div_one,Real.rpow_one] at hcut
  have hl := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN.le : (1:ℝ) ≤ N) hz)
  exact ⟨h2.trans hl,fun p hp => lt_of_lt_of_le
    ((Nat.cast_lt (α := ℝ)).mp ((band_mem.mp hp).2.2.2.2.trans_lt hcut)) hl⟩

end Point

theorem eventually_pointwise :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 1000 ≤ k → N ≤ 2^k → ∀ η e : ℝ, η < 1/100000 →
      ∀ aL aU, SeedPair η e N aL aU →
        (∀ j < 175, targetSum N (a j) (b j) ≤
          FIGold.upperSum N (selectedWeight η (a j) (b j) (d j) k N aU) +
          FIGold.upperSum N (restoreWeight η (a j) (b j) k N aU)) ∧
        targetSum N (1/4) (57/224) ≤
          FIGold.upperSum N (upperWeight η (1/4) (57/224) (265/1000) N aU) ∧
        targetSum N (57/224) (29/100) ≤
          FIGold.upperSum N (upperWeight η (57/224) (29/100) (2298/10000) N aU) := by
  filter_upwards [Point.level_ready (by norm_num : (0:ℝ) ≤ 9/100)
      (by norm_num : (9:ℝ)/100 < 1/5),
    Point.level_ready (by norm_num [upperCut] : 0 ≤ upperCut)
      (by norm_num [upperCut,upperExp] : upperCut < upperExp),
    eventually_gt_atTop 1] with N hcut haux hN k hk hu η e hη aL aU hs
  have hη' : η ≤ 9/100 := by linarith
  have ha := haux η upperExp le_rfl
  have hr (m : ℕ) (hm : m ≠ 0) :
      sieveSetIndicator (auxQ η N) m ≤ divisorSum (auxW η N) m :=
    (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) ha.2 ha.1).2
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have h₁ := hcut η (d j) (by linarith only [(d_bounds hj).1])
    exact Point.repaired hN hη' hs hk hu (by linarith only [(interval_bounds hj).1])
      h₁.1 h₁.2 hr
  · have h₁ := hcut η (265/1000) (by norm_num)
    exact Point.ordinary hN hη' hs (by norm_num) h₁.1 h₁.2
  · have h₁ := hcut η (2298/10000) (by norm_num)
    exact Point.ordinary hN hη' hs (by norm_num) h₁.1 h₁.2

end WangS4

end
end

section

/-! Relate the exact count in the question to the odd von Mangoldt sum.
A prime at the upper edge of the small-prime sieve would divide N.
Every larger band contributes at most six distinct prime divisors. -/

noncomputable section
namespace WangS4.Compare
open Finset WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical

def interval (N m : ℕ) (x y : ℝ) : Finset ℕ :=
  m.primeFactors.filter (fun (q : ℕ) => (N:ℝ)^x ≤ q ∧ (q:ℝ) < (N:ℝ)^y)

def score (N p : ℕ) (x y : ℝ) : ℝ :=
  if p ∈ primeInputs N ∧ hasSurvived N (N-p) then ((interval N (N-p) x y).card:ℝ) else 0

def source (N n : ℕ) (x y : ℝ) : ℝ :=
  vonMangoldt n * (divisorSum (markWeight N x y) (N-n) *
    sieveSetIndicator (primeSet (9/100) N) (N-n))

def exponent : ℝ := 999999/1000000

variable {N p q n : ℕ} {x y : ℝ}

theorem endpoint (hp : q.Prime) (hd : ¬ q ∣ N) (hq : (q:ℝ) ≤ (N:ℝ)^(9/100:ℝ)) :
    (q:ℝ) < (N:ℝ)^(9/100:ℝ) := by
  refine lt_of_le_of_ne hq fun h => hd (hp.dvd_of_dvd_pow (n := 9) ?_)
  have he : (q:ℝ)^100 = (N:ℝ)^9 := by
    rw [h, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hn : q^100 = N^9 := by exact_mod_cast he
  rw [← hn]
  exact dvd_pow_self _ (by decide)

theorem survives (hN : 1 < N) (h : hasSurvived N (N-p)) :
    sieveSetIndicator (primeSet (9/100) N) (N-p) = 1 := by
  rw [sieveSetIndicator,ite_eq_left]
  intro q hq
  obtain ⟨hp,ho,hd,hu⟩ := primeSet_mem.mp hq
  have hn : q ≤ N := by
    have hh : (N:ℝ)^(9/100:ℝ) ≤ N :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le : (1:ℝ) ≤ N)
        (by norm_num : (9/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
    exact_mod_cast hu.trans hh
  have h2 : 2 < q := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega
  exact h q (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,h2,hd⟩) (endpoint hp hd hu)

theorem odd_prime (he : Even N) (hp : p.Prime) (hd : ¬ p ∣ N) : Odd p := by
  apply hp.odd_of_ne_two
  intro h
  rw [h] at hd
  exact hd (even_iff_two_dvd.mp he)

theorem divisor_lower (he : Even N) (hp : p ∈ primeInputs N) :
    ((interval N (N-p) x y).card:ℝ) ≤ divisorSum (markWeight N x y) (N-p) := by
  obtain ⟨hp',hpr,hd⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hp'
  have hs : interval N (N-p) x y ⊆ (N-p).divisors := by
    intro q hq
    obtain ⟨_,hdiv,h0⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
    exact Nat.mem_divisors.mpr ⟨hdiv,h0⟩
  calc
    _ = ∑ _q ∈ interval N (N-p) x y, (1:ℝ) := by simp
    _ = ∑ q ∈ interval N (N-p) x y, markWeight N x y q := by
      refine sum_congr rfl fun q hq => ?_
      obtain ⟨hm,hx,hy⟩ := mem_filter.mp hq
      obtain ⟨hpr',hdiv,h0⟩ := Nat.mem_primeFactors.mp hm
      have hn : ¬ q ∣ N := by
        intro h
        have hs := Nat.dvd_sub h hdiv
        rw [Nat.sub_sub_self hlt.le] at hs
        have heq := (Nat.prime_dvd_prime_iff_eq hpr' hpr).mp hs
        exact hd (heq ▸ h)
      have hqN := (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdiv).trans (Nat.sub_le _ _)
      rw [markWeight_apply,ite_eq_left (mem_marks.mpr
        ⟨hqN,hpr',odd_prime he hpr' hn,hn,hx,hy⟩)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun q _ _ => by
      rw [markWeight_apply]; split <;> norm_num

theorem card_bound (hN : 1 < N) (hp : p < N) (hx : 25/128 ≤ x) :
    (interval N (N-p) x y).card ≤ 6 := by
  let S := interval N (N-p) x y
  have hs : S ⊆ (N-p).primeFactors := filter_subset _ _
  have hd : S.prod id ∣ N-p :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _)
  have hu : S.prod id ≤ N := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hd).trans (Nat.sub_le _ _)
  have h1 : (1:ℝ) < N := by exact_mod_cast hN
  have h0 := zero_lt_one.trans h1
  have he : (N:ℝ)^(x*(S.card:ℝ)) ≤ N := by
    rw [Real.rpow_mul_natCast h0.le,← prod_const]
    refine le_trans (prod_le_prod₀ (fun _ _ => by positivity)
      (fun q hq => (mem_filter.mp hq).2.1)) ?_
    rw [← Nat.cast_prod]
    exact_mod_cast hu
  have hle : x*(S.card:ℝ) ≤ 1 := by
    by_contra! hh
    exact not_lt_of_ge he ((Real.rpow_one (N:ℝ)).symm.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt h1 hh))
  by_contra! h
  have hh : (7:ℝ) ≤ S.card := by exact_mod_cast (show 7 ≤ S.card from h)
  linarith only [hle,mul_le_mul hx hh (by norm_num) (by linarith : 0 ≤ x)]

theorem source_nn (N n : ℕ) (x y : ℝ) : 0 ≤ source N n x y := by
  refine mul_nonneg vonMangoldt_nonneg (mul_nonneg ?_ ?_)
  · exact sum_nonneg fun q _ => by rw [markWeight_apply]; split <;> norm_num
  · unfold sieveSetIndicator; split <;> norm_num

theorem single (hN : 1 < N) (he : Even N) (hp : p ∈ range N) (hx : 25/128 ≤ x) :
    exponent * Real.log N * score N p x y ≤
      (if p ∈ (Ico 1 N).filter Odd then source N p x y else 0) +
      if (p:ℝ) ≤ (N:ℝ)^exponent then exponent * Real.log N * 6 else 0 := by
  have hm : 0 ≤ exponent * Real.log N :=
    mul_nonneg (by norm_num [exponent]) (Real.log_natCast_nonneg _)
  have ht : 0 ≤ if p ∈ (Ico 1 N).filter Odd then source N p x y else 0 :=
    by split; exact source_nn _ _ _ _; exact le_rfl
  have hs : 0 ≤ if (p:ℝ) ≤ (N:ℝ)^exponent then exponent * Real.log N * 6 else 0 :=
    by split; exact mul_nonneg hm (by norm_num); exact le_rfl
  unfold score
  split
  next h =>
    by_cases hsmall : (p:ℝ) ≤ (N:ℝ)^exponent
    · rw [ite_eq_left hsmall]
      exact le_add_of_nonneg_of_le ht (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (card_bound (y := y) hN (mem_range.mp hp) hx)) hm)
    obtain ⟨_,hpr,hd⟩ := mem_filter.mp h.1
    have hm' : p ∈ (Ico 1 N).filter Odd :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hpr.pos,mem_range.mp hp⟩,odd_prime he hpr hd⟩
    rw [ite_eq_left hm',ite_eq_right hsmall,add_zero,source,
      vonMangoldt_apply_prime hpr,survives hN h.2,mul_one]
    have h0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hl : exponent * Real.log N ≤ Real.log p := by
      rw [← Real.log_rpow h0]
      exact Real.log_le_log (by positivity) (le_of_not_ge hsmall)
    exact mul_le_mul hl (divisor_lower he h.1) (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  next => rw [mul_zero]; exact add_nonneg ht hs

end WangS4.Compare

end
end

section

/-! The cutoff for discarding the very small input primes is
N^(999999/1000000). This keeps enough slack in each of the three bounds. -/

noncomputable section
namespace WangS4
open Finset Filter WangSieve
open scoped Classical

namespace Compare

def smallCost (N : ℕ) :=
  2*(N:ℝ)^exponent * (exponent * Real.log N * 6)

theorem small_bound {N : ℕ} (hN : 1 < N) :
    (∑ p ∈ range N, if (p:ℝ) ≤ (N:ℝ)^exponent then exponent * Real.log N * 6 else 0)
      ≤ smallCost N := by
  let S : Finset ℕ := (range N).filter fun (p : ℕ) => (p:ℝ) ≤ (N:ℝ)^exponent
  have hsub : S ⊆ range (⌊(N:ℝ)^exponent⌋₊+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hp).2))
  have h1 : (1:ℝ) ≤ (N:ℝ)^exponent :=
    Real.one_le_rpow (by exact_mod_cast hN.le) (by norm_num [exponent])
  have hc : (S.card:ℝ) ≤ 2 * (N:ℝ)^exponent := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
    rw [card_range,Nat.cast_add,Nat.cast_one] at h
    linarith only [h,h1,Nat.floor_le (by positivity : (0:ℝ) ≤ (N:ℝ)^exponent)]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have he : 0 < exponent := by norm_num [exponent]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem compare_sum {N : ℕ} (hN : 1 < N) (he : Even N) {x y : ℝ} (hx : 25/128 ≤ x) :
    exponent * Real.log N * (∑ p ∈ range N, score N p x y) ≤
      targetSum N x y + smallCost N := by
  have hs := sum_le_sum (s := range N) (fun p hp => single (y := y) hN he hp hx)
  rw [← mul_sum,sum_add_distrib] at hs
  refine hs.trans (add_le_add ?_ (small_bound hN))
  have hsub : (Ico 1 N).filter Odd ⊆ range N :=
    fun _ h => mem_range.mpr (mem_Ico.mp (mem_filter.mp h).1).2
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  exact le_rfl

theorem cost_small :
    ∀ᶠ N : ℕ in atTop, smallCost N ≤ 1/100000 * base N := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2
    (by norm_num : (0:ℝ) < 1/1000000)).bound (by norm_num : (0:ℝ) < 1/10000000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,eventually_gt_atTop 1] with N hn hN
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1:ℝ)/1000000))] at hn
  have hsq : Real.log N ^ 2 ≤ 1/10000000 * (N:ℝ)^(1/1000000:ℝ) :=
    (le_abs_self _).trans hn
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have he : 0 < exponent := by norm_num [exponent]
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [smallCost,base,← mul_div_assoc,le_div_iff₀ hl]
  calc
    _ = 12 * exponent * (N:ℝ)^exponent * Real.log N^2 := by ring
    _ ≤ 12 * exponent * (N:ℝ)^exponent * (1/10000000 * (N:ℝ)^(1/1000000:ℝ)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 12 * exponent * (1/10000000) * ((N:ℝ)^exponent * (N:ℝ)^(1/1000000:ℝ)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add hpos,show exponent+1/1000000 = 1 by norm_num [exponent],
        Real.rpow_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold exponent; linarith only [sing_half N]) hpos.le

def upper (x y D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    (∑ p ∈ range N, score N p x y) / H N ≤ D + ε

theorem from_target {x y C D : ℝ} (hx : 25/128 ≤ x)
    (hg : C + 1/100000 ≤ exponent * D)
    (ht : ∀ᶠ N : ℕ in atTop, Even N → targetSum N x y ≤ C * base N) :
    upper x y D := by
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [ht,cost_small,eventually_gt_atTop 1] with N hn hcost hN he
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have he0 : 0 < exponent := by norm_num [exponent]
  have hb := base_pos universal_half hN
  have hH : 0 < H N := by
    have h := hb
    rw [base_eq hN] at h
    exact pos_of_mul_pos_right h hl.le
  refine le_trans ?_ (le_add_of_nonneg_right hε.le)
  rw [div_le_iff₀ hH]
  apply le_of_mul_le_mul_left _ (mul_pos he0 hl)
  refine (compare_sum hN he hx).trans ((add_le_add (hn he) hcost).trans ?_)
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right hg hb.le).trans_eq ?_
  rw [base_eq hN]
  ring

end Compare

theorem upper_frozen (h : CountBounds) : (by
  classical
  exact
    let defect : ℕ → ℝ := fun p =>
        if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
    let universal : ℝ := ∏' p : ℕ, (1 - defect p)
    let divisors : ℕ → ℝ := fun N =>
      ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
    let H : ℕ → ℝ := fun N =>
      universal * divisors N * (N : ℝ) / Real.log (N : ℝ) ^ 2
    let primeInputs : ℕ → Finset ℕ := fun N =>
      (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N)
    let allowed : ℕ → Finset ℕ := fun N =>
      (Finset.range (N + 1)).filter (fun q => q.Prime ∧ 2 < q ∧ ¬ q ∣ N)
    let hasSurvived : ℕ → ℕ → Prop := fun N m =>
      ∀ q ∈ allowed N, (q : ℝ) < (N : ℝ) ^ (9 / 100 : ℝ) → ¬ q ∣ m
    let interval : ℕ → ℕ → ℝ → ℝ → Finset ℕ := fun N m a b =>
      m.primeFactors.filter (fun q => (N : ℝ) ^ a ≤ (q : ℝ) ∧ (q : ℝ) < (N : ℝ) ^ b)
    let normalizedSieve : ℝ → ℝ → ℕ → ℝ := fun a b N =>
      (∑ p ∈ Finset.range N,
        @ite ℝ (p ∈ primeInputs N ∧ hasSurvived N (N - p))
          (@instDecidableAnd _ _ (Finset.decidableMem p (primeInputs N))
            (Classical.propDecidable (hasSurvived N (N - p))))
          ((interval N (N - p) a b).card : ℝ) 0) / H N
    let upper : ℝ → ℝ → ℝ → Prop := fun a b c =>
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → normalizedSieve a b N ≤ c + ε
    show Prop from
      upper (25 / 128) (1 / 4) (3259340659879813 / 1000000000000000) ∧
      upper (1 / 4) (57 / 224) (272399240070581 / 1000000000000000) ∧
      upper (57 / 224) (29 / 100) (459350772621713 / 200000000000000)) := by
  change Compare.upper (25 / 128) (1 / 4) (3259340659879813 / 1000000000000000) ∧
    Compare.upper (1 / 4) (57 / 224) (272399240070581 / 1000000000000000) ∧
    Compare.upper (57 / 224) (29 / 100) (459350772621713 / 200000000000000)
  refine ⟨Compare.from_target (C := 325923/100000) le_rfl (by norm_num [Compare.exponent]) ?_,
    Compare.from_target (C := 27/100) (by norm_num) (by norm_num [Compare.exponent]) ?_,
    Compare.from_target (C := 229/100) (by norm_num) (by norm_num [Compare.exponent]) ?_⟩
  · exact h.mono fun _ hn he => (hn he).1
  · exact h.mono fun _ hn he => (hn he).2.1
  · exact h.mono fun _ hn he => (hn he).2.2

end WangS4

end
end
