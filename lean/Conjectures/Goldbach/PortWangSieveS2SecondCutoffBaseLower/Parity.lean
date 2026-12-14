import Mathlib
import Main
import Conjectures.NegMoments.MertensLiouvilleRhClosure
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Packing
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Sieve

section

/- Adapted from PortWangSieveS7ThirdBandSingleMarkUpper/Price.lean and
PortWangSieveS4S5S6SingleMarkUpperPremises (Goldbach-Proofs,
subfish-zhou/goldbach-lean, revision f600e1b8, Apache-2.0).
Recomputed on [9/100,25/128] with a longer polynomial, a third layer
remainder and a directed-rounding certificate. -/

namespace WangS3
noncomputable def a (j : ℕ) : ℝ := (294912 + 337*(j:ℝ))/3276800
noncomputable def b (j : ℕ) : ℝ := (294912 + 337*((j:ℝ)+1))/3276800
noncomputable def d (j : ℕ) : ℝ := 58249/100000 - b j
noncomputable def s (j : ℕ) : ℝ := (582489/1000000 - b j)/(9/100)

theorem a_zero : a 0 = 9/100 := by norm_num [a]
theorem a_end : a 1024 = 25/128 := by norm_num [a]
theorem b_next (j : ℕ) : b j = a (j+1) := by unfold b a; push_cast; ring
theorem interval_bounds {j : ℕ} (hj : j < 1024) :
    9/100 ≤ a j ∧ a j < b j ∧ b j ≤ 25/128 := by
  have h : (j:ℝ) ≤ 1023 := by exact_mod_cast (show j ≤ 1023 by omega)
  unfold a b
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) j]
  constructor <;> linarith
theorem bd (j : ℕ) : b j + d j = 58249/100000 := by unfold d; ring
theorem d_bounds {j : ℕ} (hj : j < 1024) : 38/100 ≤ d j ∧ d j ≤ 50/100 := by
  obtain ⟨ha,hb,hc⟩ := interval_bounds hj
  unfold d
  constructor <;> linarith
theorem s_bounds {j : ℕ} (hj : j < 1024) : 4 ≤ s j ∧ s j ≤ 11/2 := by
  obtain ⟨ha,hb,hc⟩ := interval_bounds hj
  unfold s
  constructor <;> linarith
theorem s_gap (j : ℕ) : 9/100 * s j < d j := by
  unfold s d
  linarith
end WangS3

end

section

/- The parity test puts twice the ordinary weight on each prime.
The Liouville truncated sum estimate is the public NegMoments closure
from Goldbach-Proofs (Apache-2.0) specialized to a fixed exponent. -/
noncomputable section
namespace WangS3.Parity
open Finset Filter ArithmeticFunction
open scoped Classical Topology

variable {x X : ℝ} {m n : ℕ}

def parity (n : ℕ) := 1 - (liouville n : ℝ)

theorem parity_nonneg (n : ℕ) : 0 ≤ parity n := by
  by_cases hn : n = 0
  · simp [hn,parity]
  have hh : |(liouville n:ℝ)| = 1 := by simp [liouville_apply hn,abs_pow]
  exact sub_nonneg.mpr ((le_abs_self _).trans_eq hh)

theorem parity_prime (hn : n.Prime) : parity n = 2 := by
  norm_num [parity,liouville_apply hn.ne_zero,cardFactors_apply_prime hn]

theorem small_liouville :
    ∀ᶠ x : ℝ in atTop, |∑ n ∈ Icc 1 ⌊x⌋₊, (liouville n:ℝ)| ≤ x^(3/4:ℝ) := by
  obtain ⟨C,K,x₀,hC,hK,_,h⟩ :=
    Conjectures.NegMoments.MertensLiouvilleRhClosure riemannHypothesis
  filter_upwards [eventually_ge_atTop x₀,eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).eventually_ge_atTop K,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (8*C)]
    with x hx₀ hx hk hl hc
  have hx' := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  change 1 ≤ Real.log (Real.log x) at hl
  change 8*C ≤ Real.sqrt (Real.log x) at hc
  have hh : Real.exp (C*Real.sqrt (Real.log x)/Real.log (Real.log x)) ≤ x^(1/8:ℝ) := by
    rw [Real.rpow_def_of_pos hx',Real.exp_le_exp]
    refine (div_le_self (by positivity) hl).trans ?_
    nlinarith only [Real.sq_sqrt hlog.le,
      mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (Real.log x))]
  refine (h x hx₀).2.trans ?_
  rw [Real.sqrt_eq_rpow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) hh
    (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hx',← Real.rpow_add hx']
  norm_num

def multiples (X : ℝ) (m : ℕ) :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, if m ∣ n then parity n else 0

theorem multiples_eq (hx : 0 ≤ X) (hm : 0 < m) :
    multiples X m = (⌊X/m⌋₊:ℝ) -
      (liouville m:ℝ) * ∑ n ∈ Icc 1 ⌊X/m⌋₊, (liouville n:ℝ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have he : multiples X m = ∑ n ∈ Icc 1 ⌊X/m⌋₊, parity (m*n) := by
    rw [multiples,← sum_filter]
    symm
    apply sum_bij (fun n _ => m*n)
    · intro n hn
      obtain ⟨hn,hu⟩ := mem_Icc.mp hn
      have hu' := (Nat.le_floor_iff (by positivity : 0 ≤ X/m)).mp hu
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm hn, Nat.le_floor ?_⟩,dvd_mul_right ..⟩
      rw [Nat.cast_mul,mul_comm]
      exact (le_div_iff₀ hm').mp hu'
    · intro i hi j hj h
      exact Nat.eq_of_mul_eq_mul_left hm h
    · intro n hn
      obtain ⟨hn,⟨q,rfl⟩⟩ := mem_filter.mp hn
      obtain ⟨hv,hu⟩ := mem_Icc.mp hn
      have hu' := (Nat.le_floor_iff hx).mp hu
      rw [Nat.cast_mul,mul_comm] at hu'
      have hq : 0 < q := Nat.pos_of_ne_zero fun hh => by simp [hh] at hv
      exact ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor ((le_div_iff₀ hm').mpr hu')⟩,rfl⟩
    exact fun _ _ => rfl
  rw [he]
  simp only [parity,liouville_apply_mul,Int.cast_mul,sum_sub_distrib,
    ← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one]

theorem discrepancy :
    ∀ᶠ x : ℝ in atTop, ∀ (X : ℝ) (m : ℕ), 0 ≤ X → 0 < m → X/m = x →
      |multiples X m - x| ≤ 2*x^(3/4:ℝ) := by
  filter_upwards [small_liouville,eventually_ge_atTop 1] with x hl hx X m hX hm he
  have hpos := zero_le_one.trans hx
  have ha : |(⌊x⌋₊:ℝ)-x| ≤ x^(3/4:ℝ) := by
    refine (abs_le.mpr ?_).trans (Real.one_le_rpow hx (by norm_num))
    constructor <;> linarith only [Nat.floor_le hpos,Nat.lt_floor_add_one x]
  have hh : |(liouville m:ℝ)| = 1 := by simp [liouville_apply hm.ne',abs_pow]
  rw [multiples_eq hX hm,he,sub_right_comm]
  apply (abs_sub _ _).trans
  rw [abs_mul,hh,one_mul,two_mul]
  exact add_le_add ha hl

end WangS3.Parity
end

end

section

/- The pruning convention follows WangS4 and WangS7. Count only the first
obstructed initial segment, and use a single assigned row if several tests
detect the same segment. -/
noncomputable section
namespace WangS3
open Finset WangSieve Dyadic2k.RI
open WangS4 (goodUpper markWeight marks)
open scoped Classical

abbrev nGrid : ℕ := 1024
abbrev BadFamily := ℕ → ℝ → Fin 4 → Finset ℕ → Prop

def totalLevel (k : ℕ) := ⌊((2^k:ℕ):ℝ) ^ (5825/10000:ℝ)⌋₊

def pruned (B : BadFamily) (η y z : ℝ) (k N : ℕ) :=
  goodUpper (B k y) (largeQ η N) ⌊(N:ℝ)^z⌋₊

def selectedWeight (B : BadFamily) (η x y z : ℝ) (k N : ℕ) (seed : ArithmeticFunction ℝ) :=
  markWeight N x y * (seed * pruned B η y z k N)

def selected (B : BadFamily) (η : ℝ) (k N : ℕ) (seed : ArithmeticFunction ℝ) (j : ℕ) :=
  selectedWeight B η (a j) (b j) (d j) k N seed

def EvenCells (B : BadFamily) (k : ℕ) : Prop :=
  ∀ j < nGrid, ∀ i S, B k (b j) i S → Even S.card

def NonemptyCells (B : BadFamily) (k : ℕ) : Prop :=
  ∀ j < nGrid, ∀ i S, B k (b j) i S → S.Nonempty

def First (B : Fin 4 → Finset ℕ → Prop) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ∀ i, B i (s.filter (fun z => p ≤ z)) → s.filter (fun z => p ≤ z) = s

def live (B : BadFamily) (N : ℕ) : BadFamily := fun k y i S =>
  B k y i S ∧ upperRosserSetWeight ⌊(N:ℝ)^(58249/100000-y)⌋₊ S = 1 ∧ First (B k y) S

structure Tariff where
  d : ℝ
  s : ℝ
  c : ℝ
  row : ℕ → ℝ → Finset ℕ → Prop

def Tariff.charge (t : Tariff) := 4/(3*t.s) - (399/100)/(3*t.c) + 1/10^7

def Tariff.Valid (t : Tariff) : Prop :=
  1/100000 ≤ t.s ∧ t.s ≤ t.c ∧ t.c ≤ 9/100 ∧ 3*t.s < t.d ∧ t.d ≤ 3/10

def Tariff.Fits (t : Tariff) (η : ℝ) (k N : ℕ) : Prop :=
  ∀ j < nGrid, ∀ S, S ⊆ largeQ η N → t.row k (b j) S →
    (∀ p ∈ S, (N:ℝ)^t.c < p) ∧
    (∀ q ∈ largeQ η N, q ∉ band η t.c N → ⌊(N:ℝ)^(WangS3.d j)⌋₊ ≤ S.prod id * q^3) ∧
    S.prod id ≤ ⌊((2^k:ℕ):ℝ)^(58249/100000-b j-t.d)⌋₊

def Tariff.Sharp (t : Tariff) (η : ℝ) (k N : ℕ) : Prop :=
  ∀ j < nGrid, ∀ S, S ⊆ largeQ η N → t.row k (b j) S →
    (⌊(N:ℝ)^(WangS3.d j)⌋₊ : ℝ) ≤ (↑(S.prod id : ℕ):ℝ) * (N:ℝ)^(3*t.c)

variable {ι : Type}

def Covers (B : BadFamily) (T : ι → Tariff) (k : ℕ) : Prop :=
  ∀ j < nGrid, ∀ i S, B k (b j) i S → ∃ l, (T l).row k (b j) S

def uniqueRow (T : ι → Tariff) (B : BadFamily) (N : ℕ) (l : ι) (k : ℕ) (y : ℝ) (S : Finset ℕ) : Prop :=
  (∃ i, live B N k y i S) ∧ ∃ h : ∃ i, (T i).row k y S, h.choose = l

def branch (T : ι → Tariff) (B : BadFamily) (N : ℕ) (l : ι) : BadFamily :=
  fun k y _ => uniqueRow T B N l k y

def aux (t : Tariff) (η : ℝ) (N : ℕ) :=
  rosserArithmeticWeight (band η t.s N) ⌊(N:ℝ)^t.d⌋₊ true

def restore (T : ι → Tariff) (B : BadFamily) (l : ι) (η y : ℝ) (k N : ℕ) :=
  marked (branch T B N l k y) 0 (largeQ η N) * aux (T l) η N

def restored (T : ι → Tariff) (B : BadFamily) (l : ι) (η : ℝ)
    (k N : ℕ) (seed : ArithmeticFunction ℝ) (j : ℕ) :=
  markWeight N (a j) (b j) * (seed * restore T B l η (b j) k N)

def markMass (j N : ℕ) := ∑ q ∈ marks N (a j) (b j), phiWeight q

def rowMass (t : Tariff) (η : ℝ) (k N : ℕ) := ∑ j ∈ range nGrid, markMass j N *
  ∑ S ∈ (largeQ η N).powerset.filter (t.row k (b j)), ∏ p ∈ S, phiWeight p

def bill [Fintype ι] (T : ι → Tariff) (η : ℝ) (k N : ℕ) :=
  ∑ l, (T l).charge * rowMass (T l) η k N

end WangS3
end

end

section

/-! Local research for the preceding single-mark problem supplied the
initial-segment comparison, the product measure argument, and the numerical
bound on Euler's constant. The paired upper weights are those in WangS4.
This file treats all rows of a finite family simultaneously. -/

/-!
Variation on Wang S4, Pairing.MaskData.mask_sum_le.
Charge each exceptional initial segment to an arbitrary member of a finite
cover, independently of the index on which the mask is defined.
-/
noncomputable section
namespace WangSieve.MaskData
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {bad : Fin 4 → Finset ℕ → Prop}
    {Q S : Finset ℕ} {f : Finset ℕ → ℝ} (h : MaskData bad Q f)

include h
theorem mask_sum_tariffs (hS : S ⊆ Q) (rows : ι → Fin 4 → Finset ℕ → Prop)
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hcover : ∀ q ∈ S, (∀ p ∈ S, q ≤ p) →
      ∀ i s, s ⊆ S → bad i s → q ∈ s → ∃ l, rows l 0 s ∧ 1 ≤ C l) :
    ∑ s ∈ S.powerset, mask bad f s ≤ (if S = ∅ then (1:ℝ) else 0) +
      ∑ i, ((badSets (rows i) 0 S).card : ℝ) * C i := by
  let loss := fun s : Finset ℕ => ∑ i, if rows i 0 s then C i else 0
  have hl (s : Finset ℕ) : 0 ≤ loss s := by
    apply sum_nonneg
    intro i _
    split
    · exact hC i
    · exact le_rfl
  have heq : ∑ s ∈ S.powerset, loss s =
      ∑ i, ((badSets (rows i) 0 S).card : ℝ) * C i := by
    unfold loss
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [← heq, ← sub_le_iff_le_add, ← sum_sub_distrib]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [powerset_empty, sum_singleton, ite_true]
    have h0 := h.le_one ∅ (empty_subset _)
    have h1 := hl ∅
    rw [mask, ite_eq_right (by simp [Covered])]
    linarith
  rw [ite_eq_right hne.ne_empty]
  let q := S.min' hne
  have hq : q ∈ S := S.min'_mem hne
  have hqmin : ∀ p ∈ S, q ≤ p := fun p hp => S.min'_le p hp
  rw [← insert_erase hq, sum_powerset_insert (notMem_erase q S), ← sum_add_distrib]
  apply sum_nonpos
  intro s hs
  have hs' := mem_powerset.mp hs
  have hsS := hs'.trans (erase_subset q S)
  have hsQ := hsS.trans hS
  have hmin : ∀ p ∈ s, q < p := by
    intro p hp
    obtain ⟨hnep,hpS⟩ := mem_erase.mp (hs' hp)
    exact lt_of_le_of_ne (hqmin p hpS) hnep.symm
  have ha := hl s
  have hb := hl (insert q s)
  by_cases h₁ : Covered bad s
  · have h₂ := (covered_insert hmin).mpr (Or.inl h₁)
    simp only [mask, ite_eq_left h₁, ite_eq_left h₂]
    linarith only [ha, hb]
  · by_cases h₂ : Covered bad (insert q s)
    · obtain ⟨i,hi⟩ := ((covered_insert hmin).mp h₂).resolve_left h₁
      obtain ⟨l,hlr,hi1⟩ := hcover q hq hqmin i _ (insert_subset hq hsS) hi (mem_insert_self _ _)
      have hi2 : C l ≤ loss (insert q s) := by
        have ht : 0 ≤ (fun i => if rows i 0 (insert q s) then C i else 0) := by
          intro i
          simp only [Pi.zero_apply]
          split
          · exact hC i
          · exact le_rfl
        simpa only [ite_eq_left hlr] using single_le_sum
          (f := fun i => if rows i 0 (insert q s) then C i else 0) (fun i _ => ht i) (mem_univ l)
      simp only [mask, ite_eq_right h₁, ite_eq_left h₂]
      linarith only [ha, hi1, hi2, h.le_one s hsQ]
    · simp only [mask, ite_eq_right h₁, ite_eq_right h₂]
      linarith only [ha, hb, h.pair q (hS hq) s hsQ hmin]

end WangSieve.MaskData
end


/-! A quantitative refinement of Wang Sieve's weight_nonneg.
A gain valid only when a subset misses a fixed set L of primes
survives with the exact factor given by the probability of avoidance. -/
noncomputable section
namespace WangS3.Recovery
open Finset WangSieve Dyadic2k.RI Filter
open scoped Classical
variable {Q L S : Finset ℕ} {p q D : ℕ}


def avg (Q : Finset ℕ) (g : ℕ → ℝ) (f : Finset ℕ → ℝ) :=
  ∑ S ∈ Q.powerset, f S * ∏ p ∈ S, g p

theorem avg_insert (hp : p ∉ Q) (g : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    avg (insert p Q) g f =
      (1-g p)*avg Q g f + g p*avg Q g (fun S => f S + f (insert p S)) := by
  unfold avg
  rw [sum_powerset_insert hp,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  rw [prod_insert (show p ∉ S from fun h => hp (mem_powerset.mp hS h))]
  ring

theorem avoid (g : ℕ → ℝ) (f u : Finset ℕ → ℝ)
    (hl : L ⊆ Q) (hg : ∀ p ∈ Q, 0 ≤ g p ∧ g p ≤ 1)
    (hf : ∀ S ⊆ Q, 0 ≤ ∑ s ∈ S.powerset, f s)
    (hdis : ∀ S ⊆ Q, Disjoint S L → (∑ s ∈ S.powerset, u s) ≤ ∑ s ∈ S.powerset, f s)
    (hu : ∀ s ⊆ Q, u s ≠ 0 → Disjoint s L) :
    (∏ p ∈ L, (1-g p)) * avg Q g u ≤ avg Q g f := by
  induction L using Finset.induction_on generalizing Q with
  | empty =>
    have h := weight_nonneg Q g hg (fun s => f s - u s) (fun S hs => by
      rw [sum_sub_distrib]
      exact sub_nonneg.mpr (hdis S hs (disjoint_empty_right _)))
    simpa only [prod_empty,one_mul,avg,sub_mul,sum_sub_distrib,sub_nonneg] using h
  | @insert p L hp ih =>
    have hpQ := hl (mem_insert_self _ _)
    have hs : L ⊆ Q.erase p := by
      intro q hq
      exact mem_erase.mpr ⟨fun h => hp (h ▸ hq),hl (mem_insert_of_mem hq)⟩
    have he := erase_subset p Q
    have hg' := fun q hq => hg q (he hq)
    have h₁ := ih hs hg' (fun S hS => hf S (hS.trans he)) (by
      intro S hS hd
      exact hdis S (hS.trans he) (disjoint_insert_right.mpr
        ⟨fun h => notMem_erase _ _ (hS h),hd⟩))
      (fun S hS h => (hu S (hS.trans he) h).mono_right (subset_insert _ _))
    have h₂ : 0 ≤ avg (Q.erase p) g (fun S => f S + f (insert p S)) := by
      refine weight_nonneg _ _ hg' _ ?_
      intro S hS
      have h := hf (insert p S) (insert_subset hpQ (hS.trans he))
      rwa [sum_powerset_insert (show p ∉ S from fun h => notMem_erase _ _ (hS h)),
        ← sum_add_distrib] at h
    have h₃ : avg Q g u = avg (Q.erase p) g u := by
      unfold avg
      conv => lhs; rw [← insert_erase hpQ,sum_powerset_insert (notMem_erase p Q)]
      rw [add_eq_left]
      refine sum_eq_zero fun S hS => ?_
      have hz : u (insert p S) = 0 := by
        by_contra h
        have hbad := hu _ (insert_subset hpQ ((mem_powerset.mp hS).trans he)) h
        exact disjoint_left.mp hbad (mem_insert_self _ _) (mem_insert_self _ _)
      rw [hz,zero_mul]
    rw [h₃,prod_insert hp,mul_assoc]
    conv => rhs; rw [← insert_erase hpQ,avg_insert (notMem_erase p Q)]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hg p hpQ).2))
      (mul_nonneg (hg p hpQ).1 h₂)

end WangS3.Recovery
end


/-! Quantitative saving for the first deleted even initial segment. If there is
no small prime, the next odd Rosser initial segment violates the cubic test. -/
noncomputable section
namespace WangS3.Recovery
open Finset WangSieve Dyadic2k.RI Filter
open scoped Classical
variable {Q L S : Finset ℕ} {p q D : ℕ}

variable {B : Fin 4 → Finset ℕ → Prop} {A : Finset (Finset ℕ)}

structure Reserve (Q L : Finset ℕ) (D : ℕ) (B : Fin 4 → Finset ℕ → Prop)
    (A : Finset (Finset ℕ)) : Prop where
  low : L ⊆ Q
  depth : ∀ i s, B i s → s.Nonempty
  sub : ∀ s ∈ A, s ⊆ Q
  omitSmall : ∀ s ∈ A, Disjoint s L
  size : ∀ s ∈ A, Even s.card
  first : ∀ s ∈ A, ∀ p ∈ s, ∀ i, B i (s.filter (fun z => p ≤ z)) → s.filter (fun z => p ≤ z) = s
  deleted : ∀ s ∈ A, ∃ i, B i s
  live : ∀ s ∈ A, upperRosserSetWeight D s = 1
  stop : ∀ s ∈ A, ∀ p ∈ Q, p ∉ L → D ≤ (s.prod id) * p^3

def diff (B : Fin 4 → Finset ℕ → Prop) (D : ℕ) (s : Finset ℕ) :=
  mask B (fun t => -upperRosserSetWeight D t) s - (-upperRosserSetWeight D s)

def grant (A : Finset (Finset ℕ)) (s : Finset ℕ) : ℝ :=
  if s ∈ A then 1 else 0

theorem Reserve.ne (h : Reserve Q L D B A) (hs : S ∈ A) : S.Nonempty := by
  obtain ⟨i,hi⟩ := h.deleted _ hs
  exact h.depth i S hi

theorem Reserve.covered (h : Reserve Q L D B A) (hs : S ∈ A) : Covered B S := by
  obtain ⟨i,hi⟩ := h.deleted _ hs
  have hn := h.ne hs
  refine ⟨S.min' hn,S.min'_mem hn,i,?_⟩
  rwa [filter_eq_self.mpr (fun p hp => S.min'_le p hp)]

theorem Reserve.no_early (h : Reserve Q L D B A) (hs : insert p S ∈ A)
    (hmin : ∀ q ∈ S, p < q) : ¬ Covered B S := by
  rintro ⟨q,hq,i,hb⟩
  have ht := hmin q hq
  have he : (insert p S).filter (fun z => q ≤ z) = S.filter (fun z => q ≤ z) := by
    rw [filter_insert, ite_eq_right ht.not_ge]
  rw [← he] at hb
  have hm : p ∈ (insert p S).filter (fun z => q ≤ z) := by
    rw [h.first _ hs q (mem_insert_of_mem hq) i hb]
    exact mem_insert_self _ _
  exact ht.not_ge (mem_filter.mp hm).2

theorem Reserve.unit (h : Reserve Q L D B A) (hs : S ∈ A) :
    diff B D S = 1 := by
  simp [diff,mask,h.covered hs,h.live S hs]

theorem Reserve.no_next (h : Reserve Q L D B A) (hs : S ∈ A)
    (hp : p ∈ Q) (hL : p ∉ L) (hmin : ∀ q ∈ S, p < q) :
    upperRosserSetWeight D (insert p S) = 0 := by
  have hpn : p ∉ S := fun t => (hmin p t).false
  have he : (insert p S).filter (fun q => p ≤ q) = insert p S := by
    refine filter_eq_self.mpr fun q hq => ?_
    rcases mem_insert.mp hq with rfl|hm
    · exact le_rfl
    · exact (hmin _ hm).le
  have hn : ¬UpperRosserAdmissibleSet D (insert p S) := by
    intro hc
    have hh := hc p (mem_insert_self _ _) (by rw [he,card_insert_of_notMem hpn]; exact Nat.not_even_iff_odd.mpr (h.size S hs).add_one)
    rw [he,prod_insert hpn,id,show p * S.prod id * p^2 = S.prod id * p^3 by ring] at hh
    exact hh.not_ge (h.stop S hs p hp hL)
  simp [upperRosserSetWeight,hn]

theorem Reserve.pair (h : Reserve Q L D B A)
    (hd : MaskData B Q (fun t => -upperRosserSetWeight D t)) (hs : S ⊆ Q)
    (hp : p ∈ Q) (hL : p ∉ L) (hmin : ∀ q ∈ S, p < q) :
    grant A S + grant A (insert p S) ≤ diff B D S + diff B D (insert p S) := by
  by_cases ha : S ∈ A
  · have hb : insert p S ∉ A := by
      intro hb
      exact h.no_early hb hmin (h.covered ha)
    have h₀ := h.no_next ha hp hL hmin
    rw [h.unit ha]
    simp [diff,mask,grant,ha,hb,h₀]
  by_cases hb : insert p S ∈ A
  · have h₀ := h.no_early hb hmin
    rw [h.unit hb]
    simp [grant,ha,hb,diff,mask,h₀]
  simp only [grant,ite_eq_right ha,ite_eq_right hb,diff]
  linarith only [hd.before_le_mask hp hs hmin]

theorem Reserve.gain (h : Reserve Q L D B A)
    (hd : MaskData B Q (fun t => -upperRosserSetWeight D t)) (hs : S ⊆ Q)
    (hl : Disjoint S L) :
    (∑ s ∈ S.powerset, grant A s) ≤ ∑ s ∈ S.powerset, diff B D s := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · have h₀ : ∅ ∉ A := fun h' => not_nonempty_empty (h.ne h')
    simp [diff,mask,grant,h₀,Covered]
  let p := S.min' hne
  have hp : p ∈ S := S.min'_mem hne
  rw [← insert_erase hp,sum_powerset_insert (notMem_erase p S),
    sum_powerset_insert (notMem_erase p S),← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun s hs' => h.pair hd
    ((mem_powerset.mp hs').trans ((erase_subset p S).trans hs))
    (hs hp) (disjoint_left.mp hl hp) ?_
  intro q hq
  obtain ⟨hqp,hqS⟩ := mem_erase.mp (mem_powerset.mp hs' hq)
  exact lt_of_le_of_ne (S.min'_le _ hqS) hqp.symm

end WangS3.Recovery
end


/-! Quantitative version of the Wang S4 upper mass comparison.
The factor in front of the saved harmonic mass is exactly the
density of primes small enough to continue any of these prefixes. -/
noncomputable section
namespace WangS3.Recovery
open Finset WangSieve Dyadic2k.RI Filter
open scoped Classical
variable {Q L S : Finset ℕ} {p q D : ℕ}

open WangS4

variable {B : Fin 4 → Finset ℕ → Prop} {A : Finset (Finset ℕ)}

theorem Reserve.average (h : Reserve Q L D B A)
    (hd : MaskData B Q (fun t => -upperRosserSetWeight D t))
    (hg : ∀ p ∈ Q, 0 ≤ phiWeight p ∧ phiWeight p ≤ 1) :
    rosserDensityProduct L * (∑ S ∈ A, ∏ p ∈ S, phiWeight p) ≤ avg Q phiWeight (diff B D) := by
  have hh : (Q.powerset.filter (· ∈ A)) = A := by
    ext s
    exact ⟨fun ht => (mem_filter.mp ht).2,fun ha =>
      mem_filter.mpr ⟨mem_powerset.mpr (h.sub s ha),ha⟩⟩
  have he : avg Q phiWeight (grant A) = ∑ s ∈ A, ∏ p ∈ s, phiWeight p := by
    simp only [avg,grant,ite_mul,one_mul,zero_mul,← sum_filter,hh]
  rw [← he]
  refine avoid phiWeight (diff B D) (grant A) h.low hg ?_
    (fun _ hs hl => h.gain hd hs hl) ?_
  · intro S hs
    simp only [diff,sum_sub_distrib]
    exact sub_nonneg.mpr (hd.before_sum_le_mask hs)
  · intro s _ hs
    exact h.omitSmall s (by by_contra ha; exact hs (ite_eq_right ha))

theorem Reserve.mass (h : Reserve Q L D B A) (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p)
    (hD : ∀ p ∈ Q, p < D) (hb : ∀ i s, B i s → Even s.card) :
    oddTotientMass D (goodUpper B Q D) +
      rosserDensityProduct L * (∑ S ∈ A, ∏ p ∈ S, phiWeight p) ≤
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
  rw [oddMass_on_sets hp _ (fun n hn => hs n (goodUpper_ne_zero hn)), oddMass_on_sets hp _ hs, add_comm,← le_sub_iff_add_le,← sum_sub_distrib]
  refine (h.average (upper_mask_data hp hD hb) hg).trans_eq (sum_congr rfl ?_)
  intro s hs'
  have hw := mem_powerset.mp hs'
  rw [diff,← negative_on_prod hp hw,upper_on_prod hp hw]
  ring

end WangS3.Recovery
end


/-! Different classes of first deleted prefixes may use different
cutoffs. Each list has at most one such initial segment. -/
noncomputable section
namespace WangS3.Recovery
open Finset WangSieve Dyadic2k.RI Filter
open scoped Classical
variable {Q L S : Finset ℕ} {p q D : ℕ}

variable {ι : Type} {B : Fin 4 → Finset ℕ → Prop}
    {A : ι → Finset (Finset ℕ)} {C : ι → Finset ℕ}

def fee (A : Finset (Finset ℕ)) (_ : Fin 4) (S : Finset ℕ) : Prop := S ∈ A

structure Many (Q : Finset ℕ) (D : ℕ) (B : Fin 4 → Finset ℕ → Prop)
    (A : ι → Finset (Finset ℕ)) (C : ι → Finset ℕ) : Prop where
  rows : ∀ i, Reserve Q (C i) D B (A i)
  separate : ∀ i j s, s ∈ A i → s ∈ A j → i = j

theorem Many.row (h : Many Q D B A C) (i : ι) :
    Reserve Q (C i) D (fee (A i)) (A i) := by
  have r := h.rows i
  refine ⟨r.low,fun _ _ hs => r.ne hs,r.sub,r.omitSmall,r.size,?_,fun _ hs => ⟨0,hs⟩,
    r.live,r.stop⟩
  intro s hs p hp _ hb
  obtain ⟨i,hi⟩ := r.deleted _ hb
  exact r.first s hs p hp i hi

theorem Many.mem (h : Many Q D B A C) {i : ι} (hi : Covered (fee (A i)) S) :
    Covered B S := by
  obtain ⟨p,hp,_,ha⟩ := hi
  obtain ⟨j,hj⟩ := (h.rows i).deleted _ ha
  exact ⟨p,hp,j,hj⟩

theorem Many.compare (h : Many Q D B A C) {i j : ι} (hq : q ∈ S) (hpq : p ≤ q)
    (ha : S.filter (fun z => p ≤ z) ∈ A i) (hb : S.filter (fun z => q ≤ z) ∈ A j) :
    S.filter (fun z => q ≤ z) = S.filter (fun z => p ≤ z) := by
  have he : (S.filter (fun z => p ≤ z)).filter (fun z => q ≤ z) =
      S.filter (fun z => q ≤ z) := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hpq.trans h.2⟩,h.2⟩⟩
  obtain ⟨l,hl⟩ := (h.rows j).deleted _ hb
  rw [← he] at hl ⊢
  exact (h.rows i).first _ ha _ (mem_filter.mpr ⟨hq,hpq⟩) _ hl

theorem Many.unique (h : Many Q D B A C) {i j : ι}
    (hi : Covered (fee (A i)) S) (hj : Covered (fee (A j)) S) : i = j := by
  obtain ⟨p,hp,_,ha⟩ := hi
  obtain ⟨q,hq,_,hb⟩ := hj
  have he : S.filter (fun z => p ≤ z) = S.filter (fun z => q ≤ z) := by
    rcases le_total p q with hpq|hqp
    · exact (h.compare hq hpq ha hb).symm
    · exact h.compare hp hqp hb ha
  exact h.separate i j _ ha (he.symm ▸ show _ ∈ A j from hb)

variable [Fintype ι]

def residual (B : Fin 4 → Finset ℕ → Prop) (D : ℕ) (A : ι → Finset (Finset ℕ)) (s : Finset ℕ) :=
  diff B D s - ∑ i, diff (fee (A i)) D s

theorem Many.zero (h : Many Q D B A C) {i : ι} (hi : Covered (fee (A i)) S) :
    residual B D A S = 0 := by
  unfold residual
  rw [sum_eq_single i]
  · simp [diff,mask,hi,h.mem hi]
  · intro j _ hji
    have hn : ¬Covered (fee (A j)) S := fun hj => hji (h.unique hj hi)
    simp [diff,mask,hn]
  simp

theorem residual_eq (hn : ¬∃ i, Covered (fee (A i)) S) :
    residual B D A S = diff B D S := by
  have hh (i : ι) : ¬ Covered (fee (A i)) S := fun h => hn ⟨i,h⟩
  unfold residual
  rw [sum_eq_zero (fun i _ => show diff (fee (A i)) D S = 0 by simp [diff,mask,hh i]),
    sub_zero]

theorem Many.pair (h : Many Q D B A C)
    (hd : MaskData B Q (fun t => -upperRosserSetWeight D t)) (hs : S ⊆ Q)
    (hp : p ∈ Q) (hmin : ∀ q ∈ S, p < q) :
    0 ≤ residual B D A S + residual B D A (insert p S) := by
  by_cases hi : ∃ i, Covered (fee (A i)) S
  · obtain ⟨i,hi⟩ := hi
    rw [h.zero hi,h.zero ((covered_insert hmin).mpr (Or.inl hi)),zero_add]
  rw [residual_eq hi]
  by_cases hj : ∃ i, Covered (fee (A i)) (insert p S)
  · obtain ⟨i,hj⟩ := hj
    rw [h.zero hj,add_zero]
    obtain ⟨_,ha⟩ := ((covered_insert hmin).mp hj).resolve_left (fun hh => hi ⟨i,hh⟩)
    have h₀ := (h.rows i).no_early ha hmin
    simp [diff,mask,h₀]
  rw [residual_eq hj]
  unfold diff
  linarith only [hd.before_le_mask hp hs hmin]

end WangS3.Recovery
end


/-! Sum the gains from all disjoint classes with their own cutoffs. -/
noncomputable section
namespace WangS3.Recovery
open Finset WangSieve Dyadic2k.RI Filter
open scoped Classical
variable {Q L S : Finset ℕ} {p q D : ℕ}

open WangS4

variable {ι : Type} [Fintype ι] {B : Fin 4 → Finset ℕ → Prop}
    {A : ι → Finset (Finset ℕ)} {C : ι → Finset ℕ}

theorem Many.nonnegative (h : Many Q D B A C)
    (hd : MaskData B Q (fun t => -upperRosserSetWeight D t)) (hs : S ⊆ Q) :
    0 ≤ ∑ s ∈ S.powerset, residual B D A s := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [residual,diff,mask,Covered]
  let p := S.min' hne
  have hp : p ∈ S := S.min'_mem hne
  rw [← insert_erase hp,sum_powerset_insert (notMem_erase p S),← sum_add_distrib]
  refine sum_nonneg fun s hS => h.pair hd
    ((mem_powerset.mp hS).trans ((erase_subset p S).trans hs)) (hs hp) ?_
  intro q hq
  obtain ⟨hqp,hqS⟩ := mem_erase.mp (mem_powerset.mp hS hq)
  exact lt_of_le_of_ne (S.min'_le _ hqS) hqp.symm

theorem Many.average (h : Many Q D B A C) (hp : ∀ p ∈ Q, p.Prime)
    (hd : ∀ p ∈ Q, p < D) (hb : ∀ i s, B i s → Even s.card)
    (hg : ∀ p ∈ Q, 0 ≤ phiWeight p ∧ phiWeight p ≤ 1) :
    (∑ i, rosserDensityProduct (C i) * (∑ S ∈ A i, ∏ p ∈ S, phiWeight p)) ≤
        avg Q phiWeight (diff B D) := by
  have hf (i : ι) (j) (s) (ha : fee (A i) j s) : Even s.card := by
    exact (h.rows i).size _ ha
  refine (sum_le_sum (fun i _ => (h.row i).average (upper_mask_data hp hd (hf i)) hg)).trans ?_
  have hh := weight_nonneg Q phiWeight hg (residual B D A)
    (fun _ hs => h.nonnegative (upper_mask_data hp hd hb) hs)
  simp only [residual,sub_mul,sum_sub_distrib,sum_mul,sub_nonneg] at hh
  unfold avg
  rw [sum_comm]
  exact hh

theorem Many.mass (h : Many Q D B A C) (hQ : ∀ p ∈ Q, p.Prime ∧ Odd p)
    (hD : ∀ p ∈ Q, p < D) (hb : ∀ i s, B i s → Even s.card) :
    oddTotientMass D (goodUpper B Q D) +
      (∑ i, rosserDensityProduct (C i) * (∑ S ∈ A i, ∏ p ∈ S, phiWeight p)) ≤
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
  rw [oddMass_on_sets hp _ (fun n hn => hs n (goodUpper_ne_zero hn)), oddMass_on_sets hp _ hs, add_comm,← le_sub_iff_add_le,← sum_sub_distrib]
  refine (h.average hp hD hb hg).trans_eq (sum_congr rfl ?_)
  intro s hs'
  have hw := mem_powerset.mp hs'
  rw [diff,← negative_on_prod hp hw,upper_on_prod hp hw]
  ring

end WangS3.Recovery
end


/-! A lower bound for the density constant entering the saved mass. -/
noncomputable section
namespace WangS3.Recovery
open Finset

set_option maxRecDepth 4096 in
theorem gamma_upper : Real.eulerMascheroniConstant < 5792/10000 := by
  have hh : harmonic 256 ≤ (612435:ℚ)/100000 := by decide +kernel
  have hl := (Rat.cast_le (K:=ℝ)).mpr hh
  push_cast at hl
  have hlog : Real.log 256 = 8*Real.log 2 := by
    rw [show (256:ℝ) = 2^8 by norm_num, Real.log_pow]
    norm_num
  have hm := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  norm_num only [Real.eulerMascheroniSeq', Nat.cast_ofNat, ite_false] at hm
  linarith only [hlog,hl,hm,Real.log_two_gt_d9]

theorem exp_lower : 112/100 < 2 * Real.exp (-Real.eulerMascheroniConstant) := by
  rw [Real.exp_neg,← div_eq_mul_inv,lt_div_iff₀ (Real.exp_pos _)]
  have h := (Real.exp_lt_exp.mpr gamma_upper).trans_le
    (Real.exp_bound' (show (0:ℝ) ≤ 5792/10000 by norm_num) (by norm_num) (show 0 < 7 by decide))
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [h]

end WangS3.Recovery
end

end

section

/- Reciprocal rather than totient mass in the small-prime Brun sieve.
Adapted from SieveBlocks and UpperBrun of
FouvryIwaniec1983GoldbachUpperBound34over9, by logtrusoul and
Goldbach-Proofs contributors (Apache-2.0). -/
noncomputable section
namespace WangS3.Parity
open Finset Filter WangSieve Dyadic2k.RI
open ErdosStraus.BrunHooley ErdosStraus.RoughEstimates
open private Dyadic2k.RI.sum_brunBlockWeight from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveBlocks
open private Dyadic2k.RI.odd_prod_of_odd from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveBlocks
open private Dyadic2k.RI.block_budget_mono from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.SieveBlocks

def rawMass (U : ℕ) (w : ArithmeticFunction ℝ) :=
  ∑ d ∈ oddModuli U, w d / d

def rawV (S : Finset ℕ) := ∏ p ∈ S, (1 - 1/(p:ℝ))

structure Low (S : Finset ℕ) (U : ℕ) (e : ℝ) (w : ArithmeticFunction ℝ) : Prop where
  support : Supported U w
  abs : ∀ n, |w n| ≤ 1
  prime : ∀ n p, p ∈ n.primeFactors → p ∉ S → w n = 0
  point : ∀ m, m ≠ 0 → sieveSetIndicator S m ≤ divisorSum w m
  mass : rawMass U w ≤ rawV S * Real.exp e

theorem brun_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Finset ℕ) (k : ι → ℕ) (hP : ∀ j p, p ∈ P j → p.Prime ∧ Odd p)
    (hdisj : Pairwise (fun j k => Disjoint (P j) (P k))) (U : ℕ) (B : ι → ℝ)
    (hB : ∀ j, 1 ≤ B j) (hbound : ∀ j p, p ∈ P j → (p : ℝ) ≤ B j)
    (hbudget : (∏ j, B j ^ k j) ≤ U) :
    rawMass U (brunBlockWeight P k) = FareyBrun.box P (fun p => 1 / (p : ℝ)) k := by
  classical
  have hsum := Dyadic2k.RI.sum_brunBlockWeight P k (oddModuli U) (fun n => 1 / (n:ℝ))
    (fun n hn => (by have := (mem_Icc.mp (mem_filter.mp hn).1).1; omega))
  simp only [mul_one_div] at hsum
  rw [rawMass, hsum, FareyBrun.box, prod_truncation_eq_sum_choices]
  apply sum_congr rfl
  intro f hf
  have hodd (p : ℕ) (hp : p ∈ ErdosStraus.BrunHooley.selected f) : Odd p := by
    obtain ⟨j, _, hpf⟩ := mem_biUnion.mp hp
    exact (hP j p ((mem_choices.mp hf j).1 hpf)).2
  have hmem : selectedProduct f ∈ oddModuli U := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨selectedProduct_pos (fun j p hp => (hP j p hp).1) hf,
      by exact_mod_cast (selectedProduct_le_block_budget P hdisj k B hB hbound hf).trans hbudget⟩,
      Dyadic2k.RI.odd_prod_of_odd _ hodd⟩
  rw [ite_eq_left hmem]
  have hdis' : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro j _ k' _ hjk
    exact disjoint_left.mpr (fun p hpj hpk =>
      disjoint_left.mp (hdisj hjk) ((mem_choices.mp hf j).1 hpj) ((mem_choices.mp hf k').1 hpk))
  have hmass : (1 : ℝ) / (selectedProduct f : ℝ) =
      ∏ j, ∏ p ∈ f j, 1 / (p : ℝ) := by
    rw [← prod_biUnion hdis']
    simp only [selectedProduct,ErdosStraus.BrunHooley.selected,Nat.cast_prod,one_div,prod_inv_distrib]
  rw [← mul_one_div, hmass]

private theorem upper_density_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
  have hp3 : (3 : ℕ) ≤ p := by
    by_contra! hlt
    have heq : p = 2 := by have h := hp.two_le; omega
    exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ hodd)
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩


theorem brun (e : ℝ) (he : 0 < e) :
    ∃ M : ℕ, 0 < M ∧ ∀ (z U : ℕ), 2 ≤ z → z ^ M ≤ U →
      ∀ S : Finset ℕ, S ⊆ oddPrimesUpTo z →
      ∃ upper : ArithmeticFunction ℝ, Low S U e upper := by
  classical
  obtain ⟨C, hC, hDensity⟩ := primePresieveBlock_uniform_density
  obtain ⟨L, hL⟩ := brun_tail_arbitrarily_small C e hC he
  refine ⟨8 * (L + 1), by omega, ?_⟩
  intro z U hz hzU S hS
  let P := fun j => primePresieveBlock z j ∩ S
  have hsub (j) : P j ⊆ primePresieveBlock z j := inter_subset_left
  let r : Fin (FareyBrun.blockCount z) → ℕ := fun j => L + j.val
  let B : Fin (FareyBrun.blockCount z) → ℝ := fun j => FareyBrun.edge z j.val
  have hz1 : 1 ≤ z := by omega
  have hpr (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Odd p :=
    (mem_filter.mp (mem_filter.mp (hsub j hp)).1).2
  have hd : Pairwise fun i j => Disjoint (P i) (P j) :=
    fun i j hij => (primePresieveBlock_disjoint hz1 hij).mono (hsub i) (hsub j)
  have hcover : univ.biUnion P = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
      exact (mem_inter.mp hj).2
    · intro hp
      have hpz := hS hp
      rw [← primePresieveBlock_cover hz] at hpz
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hpz
      exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨hpj, hp⟩⟩
  have hDensityS (j) : (∑ p ∈ P j, 1 / ((p : ℝ) - 1)) ≤ C := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (hsub j) ?_) (hDensity z hz j)
    intro p hp _
    have hpp := (mem_filter.mp (mem_filter.mp hp).1).2.1
    exact (upper_density_bounds hpp (mem_filter.mp (mem_filter.mp hp).1).2.2).1
  have hB (j : Fin (FareyBrun.blockCount z)) : 1 ≤ B j := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have hBp (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : (p : ℝ) ≤ B j :=
    (mem_filter.mp (hsub j hp)).2.2
  have hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ (U : ℝ) := by
    calc
      _ ≤ (z : ℝ) ^ (8 * ((L : ℝ) + 1)) :=
        brun_geometric_budget z (by exact_mod_cast hz1) L (FareyBrun.blockCount z)
      _ = ((z ^ (8 * (L + 1)) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ _ := by exact_mod_cast hzU
  let w := fun p : ℕ => 1 / (p:ℝ)
  have hw (j : Fin (FareyBrun.blockCount z)) (p) (hp : p ∈ P j) :
      0 ≤ w p ∧ w p ≤ 1/2 := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hpr j p hp).1.two_le
    exact ⟨by unfold w; positivity,one_div_le_one_div_of_le (by norm_num) hp2⟩
  have hdensity' (j) : (∑ p ∈ P j, w p) ≤ C := by
    refine (sum_le_sum ?_).trans (hDensityS j)
    intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hpr j p hp).1.two_le
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hTail := hL _ P w hw hdensity'
  refine ⟨brunUpperWeight P r, fun n hn =>
    (brunWeights_supported P r hpr hd U B hB hBp hbudget n hn).2,
    brunBlockWeight_abs_le_one P _ (fun j p hp => (hpr j p hp).1) hd,
    fun n p hp hn => (brunWeights_primeSupport P r (fun j p h => (hpr j p h).1)
      hp (fun h => hn (hcover ▸ h))).2,?_,?_⟩
  · intro m hm
    have h := brunWeights_pointwise P r (fun j p hp => (hpr j p hp).1) hm
    have hI : (∀ j p, p ∈ P j → ¬ p ∣ m) ↔ ∀ p ∈ S, ¬ p ∣ m := by
      constructor
      · intro h p hp
        obtain ⟨j, _, hpj⟩ := mem_biUnion.mp (hcover.symm ▸ hp)
        exact h j p hpj
      · intro h j p hp
        exact h p (hcover ▸ mem_biUnion.mpr ⟨j, mem_univ _, hp⟩)
    unfold sieveSetIndicator
    split at h
    · rename_i hzero
      rw [ite_eq_left (hI.mp hzero)]
      exact h.2
    · rename_i hzero
      rw [ite_eq_right (fun x => hzero (hI.mpr x))]
      exact h.2
  · have h' (j) (p) (hp : p ∈ P j) : 0 ≤ w p ∧ w p < 1 :=
      ⟨(hw j p hp).1,(hw j p hp).2.trans_lt (by norm_num)⟩
    have hprod (j) : 0 ≤ ∏ p ∈ P j, (1 - w p) :=
      prod_nonneg (fun p hp => sub_nonneg.mpr (h' j p hp).2.le)
    rw [brunUpperWeight,brun_mass P _ hpr hd U B hB hBp
      ((Dyadic2k.RI.block_budget_mono B hB (fun j => Nat.le_succ (2*r j))).trans hbudget)]
    have hh := (product_truncation_upper P w h' r).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTail) (prod_nonneg (fun j _ => hprod j)))
    rw [← prod_biUnion (fun i _ j _ hne => hd hne),hcover] at hh
    exact hh

end WangS3.Parity
end

end

section

/-! Only the earliest deleted even initial segment is charged. The choice from
overlapping rows uses only the predicates of those rows. -/
noncomputable section
namespace WangS3
open Finset WangSieve Dyadic2k.RI Filter
open WangS4 (goodUpper goodUpper_apply)
open scoped Classical

variable {ι : Type} {B : BadFamily} {T : ι → Tariff}
    {j k N p D : ℕ} {Q : Finset ℕ} {η y : ℝ} {seed : ArithmeticFunction ℝ} {S : Finset ℕ}

theorem live_prefix {n : ℕ} (hn : rosserArithmeticWeight Q D true n ≠ 0)
    (he : Even (n.primeFactors.filter (fun q => p ≤ q)).card) :
    upperRosserSetWeight D (n.primeFactors.filter (fun q => p ≤ q)) = 1 := by
  have ho : n ≠ 0 := fun h => hn (by simp [h])
  change upperRosserWeight (Q.prod id) D n ≠ 0 at hn
  unfold upperRosserWeight at hn
  split at hn
  · next h =>
      have hd : (n.primeFactors.filter (fun q => p ≤ q)).prod id < D :=
        lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero ho)
          (dvd_trans (prod_dvd_prod_of_subset _ _ id (filter_subset _ _))
            (Nat.prod_primeFactors_dvd n))) h.2.1
      have ha : UpperRosserAdmissibleSet D (n.primeFactors.filter (fun q => p ≤ q)) := by
        intro q hq
        obtain ⟨hq,hpq⟩ := mem_filter.mp hq
        have heq : (n.primeFactors.filter (fun a => p ≤ a)).filter (fun a => q ≤ a) =
            n.primeFactors.filter (fun a => q ≤ a) := by
          ext z
          simp only [mem_filter]
          exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hpq.trans h.2⟩,h.2⟩⟩
        rw [heq]
        exact h.2.2 q hq
      rw [upperRosserSetWeight,ite_eq_left ⟨hd,ha⟩,ite_eq_left he]
  simp at hn

theorem first_exists {F : Fin 4 → Finset ℕ → Prop} (h : Covered F S) :
    ∃ p ∈ S, ∃ i, F i (S.filter (fun z => p ≤ z)) ∧ First F (S.filter (fun z => p ≤ z)) := by
  let R := S.filter (fun p => ∃ i, F i (S.filter (fun z => p ≤ z)))
  have hn : R.Nonempty := by
    obtain ⟨p,hp,hi⟩ := h
    exact ⟨p,mem_filter.mpr ⟨hp,hi⟩⟩
  let p := R.max' hn
  obtain ⟨hp,i,hi⟩ := mem_filter.mp (R.max'_mem hn)
  refine ⟨p,hp,i,hi,?_⟩
  intro q hq j hj
  obtain ⟨hq,hpq⟩ := mem_filter.mp hq
  have he : (S.filter (fun z => p ≤ z)).filter (fun z => q ≤ z) =
      S.filter (fun z => q ≤ z) := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hpq.trans h.2⟩,h.2⟩⟩
  rw [he] at hj ⊢
  have hqp : q ≤ p := R.le_max' _ (mem_filter.mpr ⟨hq,j,hj⟩)
  rw [le_antisymm hqp hpq]

theorem live_even (h : EvenCells B k) (N : ℕ) : EvenCells (live B N) k :=
  fun j hj i s hs => h j hj i s hs.1

theorem same (h : EvenCells B k) (hj : j < nGrid) :
    selected (live B N) η k N seed j = selected B η k N seed j := by
  have he : pruned (live B N) η (b j) (d j) k N = pruned B η (b j) (d j) k N := by
    ext n
    rw [pruned,pruned,goodUpper_apply,goodUpper_apply]
    by_cases hn : rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^(d j)⌋₊ true n = 0
    · simp [hn]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨p,hp,i,hi⟩
      exact ⟨p,hp,i,hi.1⟩
    · intro hc
      obtain ⟨p,hp,i,hi,hfirst⟩ := first_exists (show Covered (B k (b j)) n.primeFactors from hc)
      exact ⟨p,hp,i,hi,live_prefix hn (h j hj i _ hi),hfirst⟩
  rw [selected,selected,selectedWeight,selectedWeight,he]

theorem original {l : ι} (h : uniqueRow T B N l k y S) : (T l).row k y S := by
  obtain ⟨_,e,rfl⟩ := h
  exact e.choose_spec

theorem exclusive {l r : ι} (h : uniqueRow T B N l k y S)
    (h' : uniqueRow T B N r k y S) : l = r := by
  obtain ⟨_,e,rfl⟩ := h
  obtain ⟨_,e',rfl⟩ := h'
  rfl

theorem covers (hc : Covers B T k) (hj : j < nGrid) {i : Fin 4}
    (hs : live B N k (b j) i S) :
    ∃ l, uniqueRow T B N l k (b j) S := by
  have h := hc j hj i S hs.1
  exact ⟨h.choose,⟨i,hs⟩,h,rfl⟩

def pieces (T : ι → Tariff) (B : BadFamily) (η : ℝ) (k N j : ℕ) (l : ι) :=
  badSets (branch T B N l k (b j)) 0 (largeQ η N)

def portion (T : ι → Tariff) (B : BadFamily) (η : ℝ) (k N j : ℕ) (l : ι) :=
  markMass j N * ∑ S ∈ pieces T B η k N j l, ∏ p ∈ S, phiWeight p

variable {l : ι}

theorem mem_pieces : S ∈ pieces T B η k N j l ↔
    S ⊆ largeQ η N ∧ uniqueRow T B N l k (b j) S := mem_badSets

theorem portion_nonneg (T : ι → Tariff) (B : BadFamily) (η : ℝ) (k N j : ℕ) (l : ι) :
    0 ≤ portion T B η k N j l := by
  refine mul_nonneg (WangS4.Ordinary.mark_sum_nonneg _ _ _) (sum_nonneg fun S hs => ?_)
  exact prod_nonneg fun _ hp => (phiWeight_bounds (band_gt ((mem_pieces.mp hs).1 hp)).2).1

theorem portion_sum_le (T : ι → Tariff) (B : BadFamily) (η : ℝ) (k N : ℕ) (l : ι) :
    (∑ j ∈ range nGrid, portion T B η k N j l) ≤ rowMass (T l) η k N := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
    (WangS4.Ordinary.mark_sum_nonneg _ _ _)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro S hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (mem_pieces.mp hs).1,original (mem_pieces.mp hs).2⟩
  · intro S hs _
    exact prod_nonneg fun _ hp =>
      (phiWeight_bounds (band_gt ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2).1

theorem band_sub {c : ℝ} (hN : 1 ≤ N) (hc : c ≤ 9/100) : band η c N ⊆ largeQ η N := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨primeSet_mono hN hc ha,hb⟩

theorem many (hN : 1 ≤ N) (hj : j < nGrid) (hev : EvenCells B k)
    (hne : NonemptyCells B k) (ht : ∀ l, (T l).Valid) (hv : ∀ l, (T l).Fits η k N) :
    Recovery.Many (largeQ η N) ⌊(N:ℝ)^(d j)⌋₊ (B k (b j)) (pieces T B η k N j)
      (fun l => band η (T l).c N) := by
  refine ⟨?_,fun _ _ _ hi hl => exclusive (mem_pieces.mp hi).2 (mem_pieces.mp hl).2⟩
  intro i
  have hrow : ∀ s ∈ pieces T B η k N j i, ∃ l, live B N k (b j) l s :=
    fun _ hs => (mem_pieces.mp hs).2.1
  refine ⟨band_sub hN (ht i).2.2.1,hne j hj,fun _ hs => (mem_pieces.mp hs).1,
    ?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨hs',hr⟩ := mem_pieces.mp hs
    exact disjoint_left.mpr fun p hp hp' =>
      ((hv i j hj s hs' (original hr)).1 p hp).not_ge (band_mem.mp hp').2.2.2.2
  · intro s hs
    obtain ⟨l,hl⟩ := hrow s hs
    exact hev j hj l s hl.1
  · intro s hs
    obtain ⟨l,hl⟩ := hrow s hs
    exact hl.2.2
  · intro s hs
    obtain ⟨l,hl⟩ := hrow s hs
    exact ⟨l,hl.1⟩
  · intro s hs
    obtain ⟨l,hl⟩ := hrow s hs
    exact hl.2.1
  · intro s hs
    obtain ⟨hs',hr⟩ := mem_pieces.mp hs
    exact (hv i j hj s hs' (original hr)).2.1

end WangS3
end

end

section

/- The mass normalized by the probability of avoiding all primes
increases when the individual inclusion probabilities increase.
This passes from the divisibility model 1/p to the AP model 1/(p-1). -/
noncomputable section
namespace WangS3.Parity
open Finset Filter WangSieve Dyadic2k.RI
open WangS3.Recovery (avg avg_insert)
open scoped Classical Topology

variable {L S Q A : Finset ℕ} {f : Finset ℕ → ℝ}
  {c e u y X : ℝ} {w : ArithmeticFunction ℝ} {N M U n p q d : ℕ}

def reciprocal (p : ℕ) : ℝ := 1 / (p:ℝ)

structure Stock (L : Finset ℕ) (X : ℝ) (f : Finset ℕ → ℝ) : Prop where
  pos : ∀ s ⊆ L, 0 ≤ ∑ t ∈ s.powerset, f t
  unit : f ∅ = 1
  bounded : ∀ s ⊆ L, |f s| ≤ 1
  extent : ∀ s ⊆ L, f s ≠ 0 → ((s.prod id:ℕ):ℝ) ≤ X

theorem ratio {g h : ℕ → ℝ} (hg : ∀ p ∈ L, 0 ≤ g p ∧ g p ≤ h p ∧ h p ≤ 1)
    (hf : ∀ S ⊆ L, 0 ≤ ∑ s ∈ S.powerset, f s) :
    (∏ p ∈ L, (1-h p)) * avg L g f ≤ (∏ p ∈ L, (1-g p)) * avg L h f := by
  induction L using Finset.induction_on generalizing f with
  | empty => simp [avg]
  | @insert p T hp ih =>
    let u s := f s + f (insert p s)
    have hg' (q : ℕ) (hq : q ∈ T) := hg q (mem_insert_of_mem hq)
    have hf' : ∀ S ⊆ T, 0 ≤ ∑ s ∈ S.powerset, u s := by
      intro S hS
      have hh := hf (insert p S) (insert_subset (mem_insert_self ..) (hS.trans (subset_insert ..)))
      rw [sum_powerset_insert (show p ∉ S from fun h => hp (hS h)),← sum_add_distrib] at hh
      exact hh
    have h₁ := ih hg' (fun S hs => hf S (hs.trans (subset_insert _ _)))
    have h₂ := ih hg' hf'
    have hraw : 0 ≤ avg T h u :=
      weight_nonneg T h (fun q hq =>
        ⟨(hg' q hq).1.trans (hg' q hq).2.1,(hg' q hq).2.2⟩) u hf'
    have hprod : 0 ≤ ∏ q ∈ T, (1-g q) :=
      prod_nonneg fun q hq => sub_nonneg.mpr ((hg' q hq).2.1.trans (hg' q hq).2.2)
    obtain ⟨h₃,h₄,h₅⟩ := hg p (mem_insert_self _ _)
    have hlow := sub_nonneg.mpr (h₄.trans h₅)
    have hhi := sub_nonneg.mpr h₅
    have hmix : (1-h p)*g p ≤ (1-g p)*h p := by linarith only [h₄]
    rw [prod_insert hp,prod_insert hp,avg_insert hp,avg_insert hp]
    change (1-h p)*(∏ q ∈ T, (1-h q))*((1-g p)*avg T g f + g p*avg T g u) ≤
      (1-g p)*(∏ q ∈ T, (1-g q))*((1-h p)*avg T h f + h p*avg T h u)
    have ha := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hlow hhi)
    have hb := (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hhi h₃)).trans
      (mul_le_mul_of_nonneg_right hmix (mul_nonneg hprod hraw))
    linarith only [ha,hb]

theorem rawV_pos (h : ∀ p ∈ L, p.Prime) : 0 < rawV L := by
  apply prod_pos
  intro p hp
  have hp' : 1 < (p:ℝ) := by exact_mod_cast (h p hp).one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp')

theorem odds (h : ∀ p ∈ L, 2 < p) :
    ∀ p ∈ L, 0 ≤ reciprocal p ∧ reciprocal p ≤ phiWeight p ∧ phiWeight p ≤ 1 := by
  intro p hp
  have h2 : (2:ℝ) < p := by exact_mod_cast h p hp
  refine ⟨by unfold reciprocal; positivity,?_,(phiWeight_bounds (h p hp)).2⟩
  unfold reciprocal phiWeight
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem to_totient {K : ℝ} (h : ∀ p ∈ L, p.Prime ∧ 2 < p) (hf : Stock L X f)
    (hraw : K * rawV L ≤ avg L reciprocal f) :
    K * rosserDensityProduct L ≤ avg L phiWeight f := by
  have hV := rawV_pos (fun _ hp => (h _ hp).1)
  have hd : 0 ≤ rosserDensityProduct L :=
    rosserDensityProduct_nonneg L (fun _ hp => (h _ hp).2)
  apply le_of_mul_le_mul_left _ hV
  calc
    _ = rosserDensityProduct L * (K * rawV L) := by ring
    _ ≤ rosserDensityProduct L * avg L reciprocal f := mul_le_mul_of_nonneg_left hraw hd
    _ ≤ _ := ratio (odds fun _ hp => (h _ hp).2) hf.pos

end WangS3.Parity
end

end

section

/- Parity extremality for an arbitrary upper weight. The test keeps
odd numbers with an odd total number of prime factors. Comparing the
sum with the primes will give the required lower estimate. -/
noncomputable section
namespace WangS3.Parity
open Finset Filter WangSieve Dyadic2k.RI
open WangS3.Recovery (avg avg_insert)
open scoped Classical Topology

variable {L S Q A : Finset ℕ} {f : Finset ℕ → ℝ}
  {c e u y X : ℝ} {w : ArithmeticFunction ℝ} {N M U n p q d : ℕ}

def high (L : Finset ℕ) (f : Finset ℕ → ℝ) (n : ℕ) :=
  ∑ s ∈ L.powerset, if (s.prod id : ℕ) ∣ n then f s else 0

theorem high_eq (hL : ∀ p ∈ L, p.Prime) (hn : n ≠ 0) :
    high L f n = ∑ s ∈ (L ∩ n.primeFactors).powerset, f s := by
  rw [high,← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext s
  simp only [mem_filter,mem_powerset,subset_inter_iff]
  refine and_congr_right fun hs => ?_
  rw [primeSet_prod_dvd_iff (fun _ hp => hL _ (hs hp)) hn]
  exact ⟨fun h _ hp => Nat.mem_primeFactors.mpr ⟨hL _ (hs hp),h _ hp,hn⟩,
    fun h _ hp => (Nat.mem_primeFactors.mp (h hp)).2.1⟩

theorem high_prime (hL : ∀ p ∈ L, p.Prime) (hf : Stock L X f) (hp : p.Prime)
    (hn : p ∉ L) : high L f p = 1 := by
  have he : L ∩ p.primeFactors = ∅ := by
    rw [Nat.Prime.primeFactors hp]
    simp [hn]
  rw [high_eq hL hp.ne_zero,he,powerset_empty,sum_singleton,hf.unit]

theorem Low.low_eq (h : Low Q U e w) (hn : n ≠ 0) :
    divisorSum w n = ∑ d ∈ oddModuli U, if d ∣ n then w d else 0 := by
  rw [divisorSum,← sum_filter]
  refine sum_on_support ?_ (fun d hd _ => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn⟩)
  intro d hd hw
  have hm := Classical.byContradiction fun hh => hw (h.support d hh)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,hm.2⟩,hm.1⟩,
    Nat.dvd_of_mem_divisors hd⟩

def probe (w : ArithmeticFunction ℝ) (L : Finset ℕ) (f : Finset ℕ → ℝ) (n : ℕ) :=
  (if Odd n then parity n else 0) * divisorSum w n * high L f n

theorem probe_nn (h : Low Q U e w) (hL : ∀ p ∈ L, p.Prime)
    (hf : Stock L X f) (hn : n ≠ 0) : 0 ≤ probe w L f n := by
  have hw : 0 ≤ divisorSum w n := le_trans
    (show 0 ≤ sieveSetIndicator Q n by unfold sieveSetIndicator; split <;> norm_num)
    (h.point n hn)
  rw [probe,high_eq hL hn]
  exact mul_nonneg (mul_nonneg (by split; exact parity_nonneg _; exact le_rfl) hw)
    (hf.pos _ inter_subset_left)

theorem probe_prime (h : Low Q U e w) (hQ : ∀ p ∈ Q, p.Prime) (hL : ∀ p ∈ L, p.Prime)
    (hf : Stock L X f) (hp : p.Prime) (ho : Odd p) (h₀ : p ∉ Q) (h₁ : p ∉ L) :
    2 ≤ probe w L f p := by
  have he : sieveSetIndicator Q p = 1 := by
    refine ite_eq_left ?_
    intro q hq h
    exact h₀ ((Nat.prime_dvd_prime_iff_eq (hQ _ hq) hp).mp h ▸ hq)
  have hw := h.point _ hp.ne_zero
  rw [he] at hw
  rw [probe,ite_eq_left ho,parity_prime hp,high_prime hL hf hp h₁,mul_one]
  linarith only [hw]

theorem prime_lower (h : Low Q U e w) (hQ : ∀ p ∈ Q, p.Prime ∧ (p:ℝ) ≤ y)
    (hL : ∀ p ∈ L, p.Prime ∧ (p:ℝ) ≤ y) (hf : Stock L X f) (hy : 2 ≤ y) (Y : ℝ) :
    2*((Nat.primeCounting ⌊Y⌋₊:ℝ)-(y+1)) ≤
      ∑ n ∈ Icc 1 ⌊Y⌋₊, probe w L f n := by
  let P := Nat.primesLE ⌊Y⌋₊
  let T := P \ range (⌊y⌋₊+1)
  have hsub : T ⊆ Icc 1 ⌊Y⌋₊ := by
    intro p hp
    obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    exact mem_Icc.mpr ⟨hpr.pos,hu⟩
  have hh : (P.card:ℝ) ≤ T.card + (y+1) := by
    have hi : P ⊆ T ∪ range (⌊y⌋₊+1) :=
      fun p hp => by by_cases hr : p ∈ range (⌊y⌋₊+1) <;> simp [T,hp,hr]
    have hle := (card_le_card hi).trans (card_union_le T (range (⌊y⌋₊+1)))
    rw [card_range] at hle
    have hj := Nat.cast_le (α := ℝ) |>.mpr hle
    push_cast at hj
    linarith only [hj,Nat.floor_le (show 0 ≤ y by linarith)]
  change ((Nat.primesLE ⌊Y⌋₊).card:ℝ) ≤ _ at hh
  rw [Nat.primesLE_card_eq_primeCounting] at hh
  calc
    _ ≤ ∑ _p ∈ T, (2:ℝ) := by rw [sum_const,nsmul_eq_mul]; linarith only [hh]
    _ ≤ ∑ p ∈ T, probe w L f p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hb⟩ := mem_sdiff.mp hp
      obtain ⟨_,hpr⟩ := Nat.mem_primesLE.mp hp
      have ht : y < p := lt_of_not_ge (fun h => hb (mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor h))))
      have hp' : 2 < p := by exact_mod_cast (hy.trans_lt ht)
      exact probe_prime h (fun _ h => (hQ _ h).1) (fun _ h => (hL _ h).1) hf hpr
        (hpr.odd_of_ne_two hp'.ne') (fun h => ht.not_ge (hQ _ h).2)
        (fun h => ht.not_ge (hL _ h).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
      probe_nn h (fun _ h => (hL _ h).1) hf (Nat.ne_of_gt (mem_Icc.mp hn).1)

end WangS3.Parity
end

end

section

/- Separate the parity probe into independent small and large divisors.
The moduli d and the product of the chosen large primes are coprime. -/
noncomputable section
namespace WangS3.Parity
open Finset Filter WangSieve Dyadic2k.RI
open WangS3.Recovery (avg avg_insert)
open scoped Classical Topology

variable {L S Q A : Finset ℕ} {f : Finset ℕ → ℝ}
  {c e u y X : ℝ} {w : ArithmeticFunction ℝ} {N M U n p q d : ℕ}

def pulse (X : ℝ) (m : ℕ) := multiples X m - multiples X (2*m)

theorem pulse_eq {m : ℕ} (hm : Odd m) :
    pulse X m = ∑ n ∈ Icc 1 ⌊X⌋₊, if m ∣ n then (if Odd n then parity n else 0) else 0 := by
  rw [pulse,multiples,multiples,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  have h : 2*m ∣ n ↔ ¬ Odd n ∧ m ∣ n := by
    rw [Nat.not_odd_iff_even,even_iff_two_dvd]
    exact ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,fun h =>
      (Nat.coprime_two_left.mpr hm).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [h]
  by_cases ho : Odd n <;> by_cases hd : m ∣ n <;> simp [ho,hd]

theorem cross (h : Low Q U e w) (hL : ∀ p ∈ L, p.Prime)
    (hdis : Disjoint Q L) (hs : S ⊆ L) (hw : w d ≠ 0) :
    d.Coprime (S.prod id) := by
  refine Nat.Coprime.prod_right ?_
  intro p hp
  have hh := hL p (hs hp)
  refine (hh.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  have hd' : d ≠ 0 := fun he => hw (by simp [he])
  exact hw (h.prime d p (Nat.mem_primeFactors.mpr ⟨hh,hd,hd'⟩)
    fun hq => disjoint_left.mp hdis hq (hs hp))

theorem separate (h : Low Q U e w) (hL : ∀ p ∈ L, p.Prime)
    (hdis : Disjoint Q L) (hn : n ≠ 0) :
    probe w L f n = ∑ d ∈ oddModuli U, ∑ s ∈ L.powerset, w d * f s *
      (if d * s.prod id ∣ n then (if Odd n then parity n else 0) else 0) := by
  rw [probe,h.low_eq hn,high]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun s hs => ?_
  by_cases hw : w d = 0
  · simp [hw]
  have hcop := cross h hL hdis (mem_powerset.mp hs) hw
  have he : d * s.prod id ∣ n ↔ d ∣ n ∧ s.prod id ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
      fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hd : d ∣ n <;> by_cases ha : s.prod id ∣ n <;> simp only [he,hd,ha,and_true,and_false,ite_true,ite_false] <;> ring

theorem odd_product (h : ∀ q ∈ S, Odd q) : Odd (S.prod id) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [prod_insert hp]
    exact (h p (mem_insert_self ..)).mul (ih fun _ hm => h _ (mem_insert_of_mem hm))

theorem probe_sum (h : Low Q U e w) (hL : ∀ p ∈ L, p.Prime ∧ Odd p) (hdis : Disjoint Q L) :
    (∑ n ∈ Icc 1 ⌊X⌋₊, probe w L f n) =
      ∑ d ∈ oddModuli U, ∑ s ∈ L.powerset, w d * f s * pulse X (d * s.prod id) := by
  have he (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) := separate (f:=f) h (fun p hp => (hL p hp).1) hdis
    (Nat.ne_of_gt (mem_Icc.mp hn).1)
  rw [sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hs' : Odd (s.prod id) := odd_product (fun _ hp => (hL _ (mem_powerset.mp hs hp)).2)
  rw [pulse_eq ((mem_filter.mp hd).2.mul hs'),mul_sum]

end WangS3.Parity
end

end

section

/- Uniform error after truncating the total modulus to N^(3c+σ).
The parity sum uses length N^(3c+10σ). -/
noncomputable section
namespace WangS3.Parity
open Finset Filter WangSieve Dyadic2k.RI
open WangS3.Recovery (avg avg_insert)
open scoped Classical Topology

variable {L S Q A : Finset ℕ} {f : Finset ℕ → ℝ}
  {c e u y X : ℝ} {w : ArithmeticFunction ℝ} {N M U n p q d : ℕ}


def σ : ℝ := 1/1000000000

theorem σ_pos : 0 < σ := by norm_num [σ]

def span (c : ℝ) : ℝ := 3*c+10*σ

theorem tiny {N x : ℝ} (hN : 0 < N) (h : N^(4*σ) ≤ x) :
    x^(3/4:ℝ)*N^σ ≤ x := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h
  have he := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_mul hN.le,show 4*σ*(1/4)=σ by ring] at he
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ x^(3/4:ℝ))).trans
  rw [← Real.rpow_add hx,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]

theorem approx :
    ∀ᶠ N : ℕ in atTop, ∀ (c : ℝ) (m : ℕ), 0 < m → (m:ℝ) ≤ (N:ℝ)^(3*c+σ) →
      |pulse ((N:ℝ)^(span c)) m - (N:ℝ)^(span c)/(2*m)| ≤
        4*(N:ℝ)^(span c)/(N:ℝ)^σ / m := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp discrepancy
  have hσ := σ_pos
  filter_upwards [(tendsto_rpow_atTop (by positivity : 0 < 4*σ) |>.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop T,
    (tendsto_rpow_atTop (by positivity : 0 < 5*σ) |>.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    eventually_ge_atTop 1] with N h₁ h₂ hN c m hm he
  change T ≤ (N:ℝ)^(4*σ) at h₁
  change 2 ≤ (N:ℝ)^(5*σ) at h₂
  have hP : (0:ℝ) < N := by exact_mod_cast hN
  let Y := (N:ℝ)^(span c)
  have hy : 0 < Y := by unfold Y; positivity
  have hhalf : (N:ℝ)^(4*σ) ≤ Y/((2*m:ℕ):ℝ) := by
    rw [le_div_iff₀ (by positivity),Nat.cast_mul,Nat.cast_two]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul h₂ he (by positivity) (by positivity))
      (by positivity : 0 ≤ (N:ℝ)^(4*σ))).trans
    unfold Y span
    rw [← Real.rpow_add hP,← Real.rpow_add hP]
    exact le_of_eq (by congr 1; ring)
  have hfull : (N:ℝ)^(4*σ) ≤ Y/m :=
    hhalf.trans (div_le_div_of_nonneg_left hy.le (by positivity) (by push_cast; linarith))
  have h₃ := hT _ (h₁.trans hfull) Y m hy.le hm rfl
  have h₄ := hT _ (h₁.trans hhalf) Y (2*m) hy.le (by positivity) rfl
  have h₅ := tiny hP hfull
  have h₆ := tiny hP hhalf
  have h₇ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (N:ℝ)^σ)
  have h₈ := mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (N:ℝ)^σ)
  change |pulse Y m - Y/(2*m)| ≤ 4*Y/(N:ℝ)^σ / m
  have heq : pulse Y m - Y/(2*m) =
      (multiples Y m-Y/m)-(multiples Y (2*m)-Y/((2*m:ℕ):ℝ)) := by
    unfold pulse
    push_cast
    field_simp
    ring
  rw [heq]
  apply (abs_sub ..).trans
  rw [div_right_comm,le_div_iff₀ (by positivity)]
  have h₉ : Y/((2*m:ℕ):ℝ) ≤ Y/m :=
    div_le_div_of_nonneg_left hy.le (by positivity) (by push_cast; linarith)
  rw [mul_div_assoc]
  linarith only [h₅,h₆,h₇,h₈,h₉]

end WangS3.Parity
end

end

section

/- The moduli error is summed with two harmonic weights. The map
from a set of primes to its product is injective. -/
noncomputable section
namespace WangS3.Parity
open Finset Filter WangSieve Dyadic2k.RI
open WangS3.Recovery (avg avg_insert)
open scoped Classical Topology

variable {L S Q A : Finset ℕ} {f : Finset ℕ → ℝ}
  {c e u y X : ℝ} {w : ArithmeticFunction ℝ} {N M U n p q d : ℕ}


theorem reciprocal_product (S : Finset ℕ) :
    ∏ p ∈ S, reciprocal p = 1/((S.prod id : ℕ):ℝ) := by
  simp [reciprocal,prod_inv_distrib]

theorem telescope (h : S ⊆ Icc 1 N) :
    (∑ d ∈ S, 1 / (d:ℝ)) ≤ 1 + Real.log N := by
  apply (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
    harmonic_le_one_add_log N

theorem high_harmonic (hL : ∀ p ∈ L, p.Prime) (hf : Stock L X f) (hX : X ≤ N) :
    (∑ s ∈ L.powerset, |f s| / ((s.prod id:ℕ):ℝ)) ≤ 1 + Real.log N := by
  let T := L.powerset.filter fun s => f s ≠ 0
  have hT (s) (hs : s ∈ T) : ∀ p ∈ s, p.Prime :=
    fun _ hp => hL _ (mem_powerset.mp (mem_filter.mp hs).1 hp)
  have hi : Set.InjOn (fun s : Finset ℕ => s.prod id) (↑T) := by
    intro s hs t ht h
    exact (primeSet_factors (hT s hs)).symm.trans
      ((congrArg Nat.primeFactors h).trans (primeSet_factors (hT t ht)))
  have hE : T.image (fun s => s.prod id) ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hn
    obtain ⟨hu,hv⟩ := mem_filter.mp hs
    exact mem_Icc.mpr ⟨primeSet_prod_pos (hT s hs),
      Nat.cast_le.mp ((hf.extent _ (mem_powerset.mp hu) hv).trans hX)⟩
  have hh := telescope hE
  rw [sum_image hi] at hh
  refine le_trans ?_ hh
  rw [← sum_subset (show T ⊆ L.powerset from filter_subset ..) (by
    intro s hs ht
    have he : f s = 0 := Classical.byContradiction fun h => ht (mem_filter.mpr ⟨hs,h⟩)
    rw [he,abs_zero,zero_div])]
  exact sum_le_sum fun _ hs => div_le_div_of_nonneg_right
    (hf.bounded _ (mem_powerset.mp (mem_filter.mp hs).1)) (by positivity)

theorem per_pair {Y Δ : ℝ}
    (h : Low Q U e w) (hL : ∀ p ∈ L, p.Prime) (hf : Stock L X f)
    (hd : d ∈ oddModuli U) (hs : S ∈ L.powerset)
    (hp : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ U*X →
      |pulse Y m - Y/(2*m)| ≤ Δ/m) :
    w d * f S * pulse Y (d * S.prod id) ≤
      Y/2 * (w d / d) * (f S * ∏ p ∈ S,reciprocal p) +
      Δ * (1/d) * (|f S| / ((S.prod id:ℕ):ℝ)) := by
  by_cases hz : f S = 0
  · simp [hz]
  have hs' := mem_powerset.mp hs
  have hd' := mem_Icc.mp (mem_filter.mp hd).1
  have hd0 : 0 < d := hd'.1
  have hs0 := primeSet_prod_pos (fun _ hm => hL _ (hs' hm))
  have hp' := hp _ (Nat.mul_pos hd0 hs0) (by
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr hd'.2) (hf.extent _ hs' hz) (by positivity) (by positivity))
  have he : w d * f S * (pulse Y (d*S.prod id) - Y/(2*((d*S.prod id:ℕ):ℝ))) ≤
      1 * |f S| * (Δ/((d*S.prod id:ℕ):ℝ)) := (le_abs_self (w d * f S * (pulse Y (d*S.prod id) - Y/(2*((d*S.prod id:ℕ):ℝ))))).trans
    (by
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (h.abs d) (abs_nonneg _)) hp'
        (abs_nonneg _) (by positivity))
  rw [Nat.cast_mul] at he
  rw [reciprocal_product]
  have heq : Y/2 * (w d / d) * (f S * (1 / ((S.prod id:ℕ):ℝ))) =
      w d*f S*(Y/(2*((d:ℝ)*((S.prod id:ℕ):ℝ)))) := by field_simp
  have hEq : Δ * (1/d) * (|f S| / ((S.prod id:ℕ):ℝ)) =
      1 * |f S| * (Δ/((d:ℝ)*((S.prod id:ℕ):ℝ))) := by field_simp
  rw [heq,hEq]
  linarith only [he]

theorem probe_upper {Y Δ : ℝ}
    (h : Low Q U e w) (hL : ∀ p ∈ L, p.Prime ∧ Odd p)
    (hd : Disjoint Q L) (hf : Stock L X f) (hX : X ≤ N)
    (hu : U ≤ N) (hΔ : 0 ≤ Δ)
    (hp : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ U*X →
      |pulse Y m - Y/(2*m)| ≤ Δ/m) :
    (∑ n ∈ Icc 1 ⌊Y⌋₊, probe w L f n) ≤
      Y/2*rawMass U w*avg L reciprocal f + Δ*(1+Real.log N)^2 := by
  have hu' : oddModuli U ⊆ Icc 1 N := fun _ hd =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,
      (mem_Icc.mp (mem_filter.mp hd).1).2.trans hu⟩
  have hL' := fun p hp => (hL p hp).1
  have hhi := high_harmonic hL' hf hX
  have hlo := telescope hu'
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul hlo hhi
    (sum_nonneg (fun s _ => by positivity)) (by linarith only [Real.log_natCast_nonneg N])) hΔ
  rw [probe_sum h hL hd,sq]
  apply le_trans _ (add_le_add_right hl _)
  rw [rawMass,avg,← mul_assoc Δ,mul_sum (s := oddModuli U),mul_sum (s := oddModuli U),
    sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun d hd' => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun s hs => per_pair h hL' hf hd' hs hp

end WangS3.Parity
end

end

section

/- Prime count and uniform control of the two truncation errors.
For the prime count we follow the PNT argument of SieveCharacter
(Goldbach-Proofs, Apache-2.0), taking the lower side of the estimate. -/
noncomputable section
namespace WangS3.Parity
open Finset Filter WangSieve Dyadic2k.RI
open WangS3.Recovery (avg avg_insert)
open scoped Classical Topology

variable {L S Q A : Finset ℕ} {f : Finset ℕ → ℝ}
  {c e u y X : ℝ} {w : ArithmeticFunction ℝ} {N M U n p q d : ℕ}


theorem pnt :
    ∀ᶠ x : ℝ in atTop, (9999/10000) * (x/Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hd : ∀ᶠ x : ℝ in atTop, x/Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_pos (by linarith : 0 < x) (Real.log_pos hx)).ne'
  have he := (Asymptotics.isEquivalent_iff_tendsto_one hd).mp Nat.isEquivalent_primeCounting
  filter_upwards [he.eventually (eventually_gt_nhds (by norm_num : (9999:ℝ)/10000 < 1)),
    eventually_gt_atTop 1] with x h hx
  exact ((lt_div_iff₀ (div_pos (by linarith : 0 < x) (Real.log_pos hx))).mp h).le

theorem log_tiny :
    ∀ᶠ N : ℕ in atTop, Real.log N^3 ≤ 1/1000000 * (N:ℝ)^σ := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑(3:ℕ):ℝ) σ_pos).bound
    (by norm_num : (0:ℝ) < 1/1000000)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  simp only [Real.rpow_natCast,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) σ)] at hN
  exact (le_abs_self _).trans hN

theorem trim {x Y Z : ℝ} (h : 1 ≤ x) (hY : 1 ≤ Y) (hZ : 0 < Z)
    (ht : x^3 ≤ 1/1000000*Z) (ha : 0 < c) (hb : c ≤ 1) :
    (2*(Y+1)) * (c*x) ≤ 1/5000 * (Y*Z) ∧
    (4/Z * (1+x)^2) * (c*x) ≤ 1/10000 := by
  have hx' : 0 < x := by linarith
  have hx : x ≤ x^3 := by simpa using pow_le_pow_right₀ h (by norm_num : (1:ℕ) ≤ 3)
  have hm := mul_le_mul_of_nonneg_right hb hx'.le
  constructor
  · calc
      _ ≤ (4*Y) * (1/1000000*Z) := mul_le_mul (by linarith)
        (by linarith) (by positivity) (by linarith)
      _ ≤ _ := by nlinarith only [show 0 ≤ Y*Z from mul_nonneg (by linarith) hZ.le]
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hZ]
    apply (mul_le_mul (show 4*(1+x)^2 ≤ 4*(2*x)^2 by gcongr; linarith)
      (show c*x ≤ x by linarith) (by positivity) (by positivity)).trans
    linarith only [ht,hZ]

theorem span_pos (hc : 0 < c) : 0 < span c := by unfold span; linarith only [hc,σ_pos]

theorem span_le (hc : c ≤ 9/100) : span c ≤ 1 := by
  unfold span σ
  linarith only [hc]

theorem scaled {N : ℕ} (hc : 0 < c) (hu : c ≤ 9/100) (hN : 1 < (N:ℝ))
    (hl : 1 ≤ Real.log N) (ht : Real.log N^3 ≤ 1/1000000*(N:ℝ)^σ)
    (hp : 9999/10000 * ((N:ℝ)^span c / Real.log ((N:ℝ)^span c)) ≤
      (Nat.primeCounting ⌊(N:ℝ)^span c⌋₊ : ℝ)) :
    19995/10000 * ((N:ℝ)^span c / Real.log ((N:ℝ)^span c)) +
      4*(N:ℝ)^span c/(N:ℝ)^σ * (1+Real.log N)^2 ≤
        2*((Nat.primeCounting ⌊(N:ℝ)^span c⌋₊:ℝ)-((N:ℝ)^c+1)) := by
  have hn := zero_lt_one.trans hN
  have hspan := span_pos hc
  have hY := Real.one_le_rpow hN.le hc.le
  have hZ : 0 < (N:ℝ)^σ := by positivity
  obtain ⟨h₁,h₂⟩ := trim hl hY hZ ht hspan (span_le hu)
  have ht' : (N:ℝ)^c * (N:ℝ)^σ ≤ (N:ℝ)^span c := by
    rw [← Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le hN.le
    unfold span
    linarith only [hc,σ_pos]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 1/5000))
  have h₄ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (N:ℝ)^span c)
  have h₅ := Real.log_pos hN
  rw [Real.log_rpow hn] at hp ⊢
  have hp' := (div_le_iff₀ (mul_pos hspan h₅)).mp (by
    rw [mul_div_assoc]
    exact hp : 9999/10000 * (N:ℝ)^span c / (span c * Real.log N) ≤
      (Nat.primeCounting ⌊(N:ℝ)^span c⌋₊:ℝ))
  apply le_of_mul_le_mul_right _ (mul_pos hspan h₅)
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ (mul_pos hspan h₅).ne']
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₃,h₄,hp']

end WangS3.Parity
end

/- Mertens' product over odd primes. As in the Goldbach-Proofs module
SieveDensity (Apache-2.0), use GoldbachReflectedMertens, and bound the
omitted large prime divisors with UpperSing. -/
noncomputable section
namespace WangS3.Parity
open Finset Filter WangSieve Dyadic2k.RI
open WangS3.Recovery (avg avg_insert)
open scoped Classical Topology

variable {L S Q A : Finset ℕ} {f : Finset ℕ → ℝ}
  {c e u y X : ℝ} {w : ArithmeticFunction ℝ} {N M U n p q d : ℕ}

open GoldbachReflectedMertens (oddPrimeProduct scaled_limit all_prime_mertens)

def κ : ℝ := 2*Real.exp (-Real.eulerMascheroniConstant)
def K : ℝ := (3995/1000)/(3*κ)
def slack : ℝ := 10001/10000

theorem κ_pos : 0 < κ := by unfold κ; positivity
theorem K_pos : 0 < K := by unfold K κ; positivity
theorem slack_one : 1 < slack := by norm_num [slack]

def allOdd (c : ℝ) (N : ℕ) := oddPrimesUpTo ⌊(N:ℝ)^c⌋₊

theorem allOdd_mem :
    p ∈ allOdd c N ↔ p.Prime ∧ Odd p ∧ (p:ℝ) ≤ (N:ℝ)^c := by
  simp only [allOdd,oddPrimesUpTo,mem_filter,mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff (by positivity : 0 ≤ (N:ℝ)^c)]
  tauto

theorem pass (z : ℕ) : rawV (oddPrimesUpTo z) = oddPrimeProduct z := by
  have hset : ((range (z + 1)).filter Nat.Prime).erase 2 = oddPrimesUpTo z := by
    ext p
    simp only [oddPrimesUpTo,mem_erase,mem_filter,mem_range]
    constructor
    · intro h
      exact ⟨h.2.1,h.2.2,h.2.2.odd_of_ne_two h.1⟩
    · intro h
      exact ⟨fun he => (by decide : ¬Odd (2:ℕ)) (he ▸ h.2.2),h.1,h.2.1⟩
  rw [oddPrimeProduct,hset]
  rfl

theorem raw_bound (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, c*Real.log N * rawV (allOdd c N) ≤ slack*κ := by
  have hh := (scaled_limit all_prime_mertens (K:=1) (by norm_num)).comp
    ((tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hb : κ < slack*κ := lt_mul_of_one_lt_left κ_pos slack_one
  filter_upwards [hh.eventually_le_const hb,eventually_gt_atTop 1] with N h hN
  change Real.log ((N:ℝ)^c) * oddPrimeProduct ⌊1*(N:ℝ)^c⌋₊ ≤ slack*κ at h
  rw [allOdd,pass]
  rwa [one_mul,Real.log_rpow (by positivity : (0:ℝ)<N)] at h

variable {η : ℝ}

theorem separated : Disjoint (allOdd η N) (band η c N) :=
  disjoint_left.mpr fun _ h₁ h₂ =>
    (band_mem.mp h₂).2.2.2.1.not_ge (allOdd_mem.mp h₁).2.2

theorem product_bound (hη : 0 < η) (he : η ≤ c) :
    ∀ᶠ N : ℕ in atTop, rawV (allOdd η N)*rawV (band η c N) ≤
      rawV (allOdd c N)*slack := by
  filter_upwards [floor_power_above_log hη,eventually_gt_atTop 1,
    FIGold.upper_large_divisor_product (by norm_num : (0:ℝ) < 1/10000)] with N hlog hN hu
  let T := allOdd η N ∪ band η c N
  let S := allOdd c N \ T
  have hT : T ⊆ allOdd c N := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨h₁,h₂,h₃⟩ := allOdd_mem.mp h
      exact allOdd_mem.mpr ⟨h₁,h₂,h₃.trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hN.le : (1:ℝ) ≤ N) he)⟩
    · obtain ⟨h₁,h₂,_,_,h₃⟩ := band_mem.mp h
      exact allOdd_mem.mpr ⟨h₁,h₂,h₃⟩
  have hS (p : ℕ) (hp : p ∈ S) :
      p ∈ N.primeFactors ∧ max 3 ⌊Real.log (N:ℝ)⌋₊ < p := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := allOdd_mem.mp hp
    have ht : (N:ℝ)^η < p := lt_of_not_ge fun h =>
      hn (mem_union_left _ (allOdd_mem.mpr ⟨h₁,h₂,h⟩))
    have hd : p ∣ N := Classical.byContradiction fun h =>
      hn (mem_union_right _ (band_mem.mpr ⟨h₁,h₂,h,ht,h₃⟩))
    exact ⟨Nat.mem_primeFactors.mpr ⟨h₁,hd,by omega⟩,
      hlog.trans_lt (Nat.floor_lt (by positivity) |>.mpr ht)⟩
  have hsl := hu S (fun p hp => (hS p hp).1) (fun p hp => (hS p hp).2)
  have hs : 1 ≤ rawV S * slack := by
    have hs' := (rawV_pos (fun p hp => (Nat.mem_primeFactors.mp (hS p hp).1).1)).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hsl.trans_eq (show (1:ℝ)+1/10000=slack by norm_num [slack])) hs')
    rw [rawV,← prod_mul_distrib]
    apply one_le_prod₀
    intro p hp
    have hp' : (3:ℝ) < p := by exact_mod_cast (le_max_left _ _).trans_lt (hS p hp).2
    field_simp [(show 0 < (p:ℝ)-2 by linarith)]
    nlinarith
  have hp : 0 ≤ rawV T := (rawV_pos fun p hp => (allOdd_mem.mp (hT hp)).1).le
  have heq : rawV (allOdd c N) = rawV S * rawV T := (prod_sdiff hT).symm
  rw [heq,mul_comm (rawV S),mul_assoc,rawV,rawV,← prod_union separated]
  exact le_mul_of_one_le_right hp hs

end WangS3.Parity
end

end

section

/- Lower estimate for every upper sieving weight of the given level,
including one obtained by fixing an initial segment of a Rosser weight.
The normalization 3.995 leaves 0.005 for the final density limit. -/
noncomputable section
namespace WangS3.Parity
open Finset Filter WangSieve Dyadic2k.RI
open WangS3.Recovery (avg avg_insert)
open scoped Classical Topology

variable {L S Q A : Finset ℕ} {f : Finset ℕ → ℝ}
  {c e u y X : ℝ} {w : ArithmeticFunction ℝ} {N M U n p q d : ℕ}


theorem margin (hc : 1/100000 ≤ c) :
    span c*slack^3*K*κ ≤ 3999/1000*c := by
  rw [K]
  have hk := κ_pos
  field_simp
  unfold span slack σ
  linarith only [hc]

theorem normalize {x m t q l v : ℝ} (hc : 1/100000 ≤ c) (hx : 0 < x)
    (hq : 0 < q) (ht : 0 ≤ t) (hm : m ≤ q*slack)
    (hql : q*l ≤ v*slack) (hv : c*x*v ≤ slack*κ)
    (hmass : 3999/1000 ≤ span c*x*(m*t)) :
    K*l ≤ t := by
  have hc' : 0 < c := by linarith only [hc]
  have hf := span_pos hc'
  have hs := zero_lt_one.trans slack_one
  have hk := K_pos
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hf hx) (mul_pos hq hs))
  rw [mul_assoc (span c*x) (q*slack),mul_assoc (span c*x) (q*slack)]
  refine le_trans ?_ (hmass.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm ht) (by positivity)))
  apply le_of_mul_le_mul_left _ hc'
  calc
    _ = (span c*slack*K) * (c*x * (q*l)) := by ring
    _ ≤ (span c*slack*K) * (c*x * (v*slack)) := by gcongr
    _ = (span c*slack^2*K) * (c*x*v) := by ring
    _ ≤ (span c*slack^2*K) * (slack*κ) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = span c*slack^3*K*κ := by ring
    _ ≤ _ := (margin hc).trans_eq (by ring)

variable {η : ℝ}

def cutoff (N : ℕ) : ℕ := ⌊(N:ℝ)^σ⌋₊

theorem small :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ᶠ N : ℕ in atTop, ∃ w, Low (allOdd η N) (cutoff N) (Real.log slack) w := by
  obtain ⟨M,hM,h⟩ := brun _ (Real.log_pos slack_one)
  have hσ := σ_pos
  refine ⟨σ/M,by positivity,?_⟩
  intro η hη hu
  filter_upwards [(floor_power_tendsto hη).eventually_ge_atTop 2,
    eventually_gt_atTop 1] with N hz hN
  refine h _ _ hz ?_ _ (Subset.refl _)
  apply Nat.le_floor
  rw [Nat.cast_pow]
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^η)) M).trans
  rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hn.le ((lt_div_iff₀ (by positivity)).mp hu).le

theorem deduce {Y x m t : ℝ} (hy : 0 < Y) (hx : 0 < x)
    (hh : 19995/10000 * (Y/x) ≤ Y/2*m*t) :
    3999/1000 ≤ x*(m*t) := by
  rw [← mul_div_assoc,div_le_iff₀ hx] at hh
  apply le_of_mul_le_mul_left _ hy
  linarith only [hh]

theorem scrutinize (hc : 0 < c) (hu : c ≤ 9/100) (he : η ≤ c) :
    ∀ᶠ N : ℕ in atTop, ∀ w : ArithmeticFunction ℝ,
      Low (allOdd η N) (cutoff N) (Real.log slack) w →
      ∀ f : Finset ℕ → ℝ, Stock (band η c N) ((N:ℝ)^(3*c)) f →
      3999/1000 ≤ span c*Real.log N*(rawMass (cutoff N) w *
        avg (band η c N) reciprocal f) := by
  have hlim := (tendsto_rpow_atTop (span_pos hc)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlim.eventually pnt,log_tiny,approx,
    ((tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_gt_atTop 1] with N hp ht ha hy hl hN w hw f hf
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hn' := zero_lt_one.trans hn
  have hQ : ∀ p ∈ allOdd η N, p.Prime ∧ (p:ℝ) ≤ (N:ℝ)^c := by
    intro p h
    obtain ⟨h₁,_,h₂⟩ := allOdd_mem.mp h
    exact ⟨h₁,h₂.trans (Real.rpow_le_rpow_of_exponent_le hn.le he)⟩
  have hL : ∀ p ∈ band η c N, p.Prime ∧ (p:ℝ) ≤ (N:ℝ)^c :=
    fun _ h => ⟨(band_mem.mp h).1,(band_mem.mp h).2.2.2.2⟩
  have hX : (N:ℝ)^(3*c) ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith : 3*c ≤ 1)).trans_eq (Real.rpow_one _)
  have hU : cutoff N ≤ N := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num [σ] : σ ≤ 1)).trans_eq (Real.rpow_one _))
  let Y := (N:ℝ)^span c
  have hY : 0 < Y := by unfold Y; positivity
  have hlow := (scaled hc hu hn hl ht hp).trans (prime_lower hw hQ hL hf hy Y)
  have hhigh := probe_upper (Y:=Y) (Δ:=4*Y/(N:ℝ)^σ) hw (fun _ h => band_info h)
    separated hf hX hU (by positivity) (fun m hm h => ha c m hm (h.trans (by
      rw [add_comm (3*c),Real.rpow_add hn']
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))))
  have hr := le_of_add_le_add_right (hlow.trans hhigh)
  rw [← Real.log_rpow hn']
  exact deduce hY (Real.log_pos (Real.one_lt_rpow hn (span_pos hc))) hr

theorem lower :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      ∀ c : ℝ, 1/100000 ≤ c → c ≤ 9/100 →
        ∀ᶠ N : ℕ in atTop, ∀ f : Finset ℕ → ℝ,
          Stock (band η c N) ((N:ℝ)^(3*c)) f →
          K * rosserDensityProduct (band η c N) ≤ avg (band η c N) phiWeight f := by
  obtain ⟨η₀,h₀,hh⟩ := small
  refine ⟨min η₀ (1/100000),lt_min h₀ (by norm_num),?_⟩
  intro η hη he c hc hu
  have hc' : 0 < c := by linarith
  have he' := (lt_min_iff.mp he).2.le.trans hc
  filter_upwards [hh η hη (lt_min_iff.mp he).1,product_bound hη he',
    raw_bound hc',scrutinize hc' hu he',eventually_gt_atTop 1] with N hw hp hv hmass hN f hf
  obtain ⟨w,hw⟩ := hw
  have hQ : 0 < rawV (allOdd η N) := rawV_pos fun _ h => (allOdd_mem.mp h).1
  have hL : ∀ p ∈ band η c N, p.Prime ∧ 2 < p := by
    intro p h
    obtain ⟨hpr,ho⟩ := band_info h
    exact ⟨hpr,lt_of_le_of_ne hpr.two_le fun h => (by decide : ¬Odd (2:ℕ)) (h ▸ ho)⟩
  have ha : 0 ≤ avg (band η c N) reciprocal f := by
    apply weight_nonneg _ _ _ _ hf.pos
    intro p h
    obtain ⟨h₁,h₂,h₃⟩ := odds (fun _ h => (hL _ h).2) p h
    exact ⟨h₁,h₂.trans h₃⟩
  have hm := hw.mass
  rw [Real.exp_log (zero_lt_one.trans slack_one)] at hm
  exact to_totient hL hf (normalize hc (Real.log_pos (by exact_mod_cast hN)) hQ ha hm hp hv
    (hmass w hw f hf))

end WangS3.Parity
end

end
