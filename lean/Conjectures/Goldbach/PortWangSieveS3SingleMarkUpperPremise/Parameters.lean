import Mathlib
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Selection
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Mass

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

/-!
A selected Rosser weight can be compared with the ordinary mass before
the distribution argument.  The mark and the two sieve factors have
disjoint prime supports.  The factorization argument follows Wang S4,
with the level and the tail weight made explicit.
-/
noncomputable section
namespace WangS3
open Finset WangSieve Dyadic2k.RI
open WangS4 (marks mem_marks markWeight markWeight_bound markWeight_mem upperWeight
  seeded_prime mark_prime marked_avoids)
open WangS4.Ordinary (mark_support mark_mass mark_sum_nonneg
  rosser_large_prime)

variable {N k q : ℕ} {x y z η e : ℝ} {aL seed f : ArithmeticFunction ℝ}

theorem mark_prime_coprime (hN : 1 < N) (hx : 9/100 ≤ x) (hm : q ∈ marks N x y)
    (hf : HasPrimeSupport (primeSet (9/100) N) f)
    {r : ℕ} (hr : f r ≠ 0) : q.Coprime r := by
  have hp := (mem_marks.mp hm).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hs := hf _ hr (Nat.mem_primeFactors.mpr ⟨hp,hd,fun h => hr (by simp [h])⟩)
  have hq := WangS4.Compare.endpoint hp (mem_marks.mp hm).2.2.2.1 (primeSet_mem.mp hs).2.2.2
  exact hq.not_ge ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le : (1:ℝ) ≤ N)
    hx).trans (mem_marks.mp hm).2.2.2.2.1)

theorem upper_budget (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 58249/100000) :
    ⌊(N:ℝ)^y⌋₊ * (smallLevel N * ⌊(N:ℝ)^z⌋₊) ≤ totalLevel k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hg (r : ℝ) (hr : 0 ≤ r) : (⌊(N:ℝ)^r⌋₊ : ℝ) ≤ ((2^k:ℕ):ℝ)^r :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr)
  unfold totalLevel
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul]
  refine le_trans (mul_le_mul (hg _ hy)
    (mul_le_mul (hg _ (by norm_num : (0:ℝ) ≤ 1/100000)) (hg _ hz)
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add h0, ← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [h])


theorem marked_support (hs : Seed η N seed) (hu : N ≤ 2^k) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 58249/100000) (hf : Supported ⌊(N:ℝ)^z⌋₊ f) :
    Supported (totalLevel k) (markWeight N x y * (seed * f)) :=
  oddSupport_convolution (upper_budget hu hy hz h) mark_support
    (oddSupport_convolution le_rfl hs.support hf)

theorem marked_coprime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N)
    (hf : HasPrimeSupport (largeQ η N) f) {r : ℕ}
    (hr : (markWeight N x y * (seed * f)) r ≠ 0) : N.Coprime r := by
  have hp : HasPrimeSupport (marks N x y ∪ primeSet (9/100) N)
      (markWeight N x y * (seed*f)) :=
    prime_support_mul (prime_support_le mark_prime subset_union_left)
      (prime_support_le (seeded_prime hs hη hN hf) subset_union_right)
  exact prime_support_coprime marked_avoids hp hr

theorem marked_size (hs : Seed η N seed) (x y : ℝ) (hf : ∀ r, |f r| ≤ 1) :
    ∀ r, |(markWeight N x y * (seed * f)) r| ≤ (r.divisors.card:ℝ)^2 := by
  refine convolution_abs_le_divisors_pow (J := 0) (K := 1)
    (fun r => by simpa only [pow_zero] using markWeight_bound N x y r) ?_
  exact convolution_abs_le_divisors_pow (J := 0) (K := 0)
    (fun r => by simpa only [pow_zero] using hs.bounded r)
    (fun r => by simpa only [pow_zero] using hf r)

theorem marked_mass (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 < N)
    (hu : N ≤ 2^k) (hx : 9/100 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 58249/100000) (hf : Supported ⌊(N:ℝ)^z⌋₊ f)
    (hp : HasPrimeSupport (largeQ η N) f) :
    oddTotientMass (totalLevel k) (markWeight N x y * (seed * f)) =
      (∑ q ∈ marks N x y, phiWeight q) *
      (oddTotientMass (smallLevel N) seed * oddTotientMass ⌊(N:ℝ)^z⌋₊ f) := by
  rw [oddTotientMass_convolution (upper_budget hu hy hz h) mark_support
    (oddSupport_convolution le_rfl hs.support hf)
    (fun _ _ hq hr => mark_prime_coprime hN hx (markWeight_mem hq)
      (seeded_prime hs hη hN.le hp) hr),
    mark_mass, oddTotientMass_convolution le_rfl hs.support hf
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η (9/100) N)
        hs.prime hp)]

theorem mass_identity (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 < N)
    (hu : N ≤ 2^k) (hx : 9/100 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 58249/100000) :
    oddTotientMass (totalLevel k) (upperWeight η x y z N seed) =
      (∑ q ∈ marks N x y, phiWeight q) *
        (oddTotientMass (smallLevel N) seed *
          oddTotientMass ⌊(N:ℝ)^z⌋₊ (rosserArithmeticWeight (largeQ η N) ⌊(N:ℝ)^z⌋₊ true)) :=
  marked_mass hs hη hN hu hx hy hz h
    (rosser_support (fun _ h' => band_info h') le_rfl) (rosser_large_prime η N _)

variable {B : BadFamily} {j : ℕ}
open WangS4 (goodUpper_ne_zero goodUpper_abs_le_one)

theorem pruned_prime : HasPrimeSupport (largeQ η N) (pruned B η y z k N) :=
  fun _ h => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp)
    (goodUpper_ne_zero h)).2.2.2

theorem pruned_support : Supported ⌊(N:ℝ)^z⌋₊ (pruned B η y z k N) := by
  intro n h
  by_contra hn
  exact goodUpper_ne_zero hn (rosser_support (fun _ hp => band_info hp) le_rfl n h)

theorem selected_support (hs : Seed η N seed) (hu : N ≤ 2^k) (hj : j < nGrid) :
    Supported (totalLevel k) (selected B η k N seed j) := by
  obtain ⟨ha,hb,_⟩ := interval_bounds hj
  exact marked_support hs hu (by linarith only [ha,hb])
      (by linarith only [(d_bounds hj).1]) (bd j).le pruned_support

theorem selected_coprime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N)
    {r : ℕ} (hr : selected B η k N seed j r ≠ 0) : N.Coprime r :=
  marked_coprime hs hη hN pruned_prime hr

theorem selected_size (hs : Seed η N seed) :
    ∀ r, |selected B η k N seed j r| ≤ (r.divisors.card:ℝ)^2 :=
  marked_size hs (a j) (b j) (goodUpper_abs_le_one _ _ _)

end WangS3
end

end

section

/-! Factor the mass of every repair into the mark, the excluded
initial segment, the small seed and a shorter upper sieve. -/
noncomputable section
namespace WangS3
open Finset WangSieve Dyadic2k.RI
open WangS4 (markWeight markWeight_mem markWeight_bound seeded_prime)
open WangS4.Ordinary (mark_support mark_mass)
open scoped Classical

variable {ι : Type} {T : ι → Tariff} {B : BadFamily} {l : ι}
  {t : Tariff} {η y : ℝ} {k N j m n r : ℕ} {seed : ArithmeticFunction ℝ}

def cutD (t : Tariff) (k : ℕ) (y : ℝ) := ⌊((2^k:ℕ):ℝ)^(58249/100000-y-t.d)⌋₊

theorem aux_prime : HasPrimeSupport (band η t.s N) (aux t η N) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) hn).2.2.2

theorem aux_support : Supported ⌊(N:ℝ)^t.d⌋₊ (aux t η N) :=
  rosser_support (fun _ hp => band_info hp) le_rfl

theorem restore_prime (ht : (T l).Valid) (hN : 1 ≤ N) :
    HasPrimeSupport (largeQ η N) (restore T B l η y k N) :=
  prime_support_mul (fun _ h => (marked_nonzero (fun _ hp => band_info hp) h).2.2.1)
    (prime_support_le aux_prime (band_sub hN (ht.2.1.trans ht.2.2.1)))

theorem below (ht : (T l).Valid) (hv : (T l).Fits η k N) (hj : j < nGrid) (hN : 1 ≤ N)
    {S : Finset ℕ} (hS : S ⊆ largeQ η N) (hb : uniqueRow T B N l k (b j) S)
    {p q : ℕ} (hp : p ∈ S) (hq : q ∈ band η (T l).s N) : q < p := by
  have he := (hv j hj _ hS (original hb)).1 p hp
  exact (Nat.cast_lt (α := ℝ)).mp (((band_mem.mp hq).2.2.2.2.trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) ht.2.1)).trans_lt he)

theorem aux_coprime (ht : (T l).Valid) (hv : (T l).Fits η k N)
    (hj : j < nGrid) (hN : 1 ≤ N)
    (hn : marked (branch T B N l k (b j)) 0 (largeQ η N) n ≠ 0)
    (hr : aux (T l) η N r ≠ 0) : Nat.Coprime n r := by
  obtain ⟨_,_,hS,hb,_⟩ := marked_nonzero (fun _ hp => band_info hp) hn
  apply Nat.coprime_of_dvd
  intro p hp hpn hpr
  have hp' := Nat.mem_primeFactors.mpr ⟨hp,hpn,show n ≠ 0 by rintro rfl; simp at hn⟩
  have hq' := Nat.mem_primeFactors.mpr ⟨hp,hpr,show r ≠ 0 by rintro rfl; simp at hr⟩
  exact (below ht hv hj hN hS hb hp' (aux_prime r hr hq')).false

theorem restore_sum (ht : (T l).Valid) (hv : (T l).Fits η k N) (hj : j < nGrid)
    (hN : 1 ≤ N) (hm : m ≠ 0) :
    divisorSum (restore T B l η (b j) k N) m =
      ((badSets (branch T B N l k (b j)) 0 (largeQ η N ∩ m.primeFactors)).card : ℝ) *
        divisorSum (aux (T l) η N) m := by
  rw [restore,divisorSum_convolution_of_coprime
    (f := marked (branch T B N l k (b j)) 0 (largeQ η N))
    (g := aux (T l) η N) (fun _ _ => aux_coprime ht hv hj hN) hm]
  exact congrArg (· * divisorSum (aux (T l) η N) m)
    (sum_marked (Q := largeQ η N) (bad := branch T B N l k (b j)) (i := 0)
      (fun _ h => (band_info h).1) hm)

theorem error_nz (hv : (T l).Fits η k N) (hj : j < nGrid)
    (hn : marked (branch T B N l k (b j)) 0 (largeQ η N) n ≠ 0) :
    n ∈ ((largeQ η N).prod id).divisors ∧ Odd n ∧ n ≤ cutD (T l) k (b j) := by
  obtain ⟨hd,ho,_⟩ := marked_nonzero (fun _ hp => band_info hp) hn
  refine ⟨hd,ho,?_⟩
  obtain ⟨s,hs,rfl⟩ := WangSieve.marked_support hn
  obtain ⟨hs',hr⟩ := mem_badSets.mp hs
  exact (hv j hj s hs' (original hr)).2.2

theorem error_support (hv : (T l).Fits η k N) (hj : j < nGrid) :
    Supported (cutD (T l) k (b j)) (marked (branch T B N l k (b j)) 0 (largeQ η N)) := by
  intro n hn
  by_contra h
  exact hn (error_nz hv hj h).2

theorem error_mass (hv : (T l).Fits η k N) (hj : j < nGrid) :
    oddTotientMass (cutD (T l) k (b j)) (marked (branch T B N l k (b j)) 0 (largeQ η N)) =
      ∑ S ∈ pieces T B η k N j l, ∏ p ∈ S, phiWeight p := by
  have hp (p) (h : p ∈ largeQ η N) := (band_info h).1
  rw [oddMass_on_sets hp _ (fun _ h => error_nz hv hj h),pieces,badSets,sum_filter]
  apply sum_congr rfl
  intro s hs
  rw [marked_prod hp (mem_powerset.mp hs)]
  split <;> simp

theorem restore_budget (ht : t.Valid) (hu : N ≤ 2^k) (hy : 0 ≤ y) :
    ⌊(N:ℝ)^y⌋₊ * (smallLevel N * (cutD t k y * ⌊(N:ℝ)^t.d⌋₊)) ≤ totalLevel k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hg (r : ℝ) (hr : 0 ≤ r) : (⌊(N:ℝ)^r⌋₊ : ℝ) ≤ ((2^k:ℕ):ℝ)^r :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr)
  have hd : (cutD t k y : ℝ) ≤ ((2^k:ℕ):ℝ)^(58249/100000-y-t.d) :=
    Nat.floor_le (by positivity)
  have htd : 0 ≤ t.d := by linarith only [ht.1,ht.2.2.2.1]
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  refine le_trans (mul_le_mul (hg _ hy)
    (mul_le_mul (hg _ (by norm_num : (0:ℝ) ≤ 1/100000))
      (mul_le_mul hd (hg _ htd) (by positivity) (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

theorem restore_support (hv : (T l).Fits η k N) (hj : j < nGrid) :
    Supported (cutD (T l) k (b j) * ⌊(N:ℝ)^(T l).d⌋₊) (restore T B l η (b j) k N) :=
  oddSupport_convolution le_rfl (error_support hv hj) aux_support

theorem restored_support (ht : (T l).Valid) (hv : (T l).Fits η k N) (hj : j < nGrid)
    (hs : Seed η N seed) (hu : N ≤ 2^k) : Supported (totalLevel k) (restored T B l η k N seed j) := by
  obtain ⟨ha,hb,_⟩ := interval_bounds hj
  exact oddSupport_convolution (restore_budget ht hu (by linarith only [ha,hb] : 0 ≤ b j))
    mark_support (oddSupport_convolution le_rfl hs.support (restore_support hv hj))

theorem restored_coprime (ht : (T l).Valid) (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N)
    (hr : restored T B l η k N seed j r ≠ 0) : N.Coprime r :=
  marked_coprime hs hη hN (restore_prime ht hN) hr

theorem restored_size (hs : Seed η N seed) :
    ∀ r, |restored T B l η k N seed j r| ≤ (r.divisors.card:ℝ)^3 := by
  unfold restored restore
  refine convolution_abs_le_divisors_pow (J := 0) (K := 2)
    (fun r => by simpa only [pow_zero] using markWeight_bound N (a j) (b j) r) ?_
  refine convolution_abs_le_divisors_pow (J := 0) (K := 1)
    (fun r => by simpa only [pow_zero] using hs.bounded r) ?_
  refine convolution_abs_le_divisors_pow (J := 0) (K := 0) ?_ ?_
  · intro n
    rw [pow_zero]
    exact marked_bounded (fun _ hp => band_info hp) n
  · intro n
    rw [pow_zero]
    exact rosserArithmeticWeight_abs_le_one _ _ _ _

theorem restored_mass_eq (ht : (T l).Valid) (hv : (T l).Fits η k N) (hj : j < nGrid)
    (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 < N) (hu : N ≤ 2^k) :
    oddTotientMass (totalLevel k) (restored T B l η k N seed j) =
      portion T B η k N j l * (oddTotientMass (smallLevel N) seed *
        oddTotientMass ⌊(N:ℝ)^(T l).d⌋₊ (aux (T l) η N)) := by
  obtain ⟨ha,hb,_⟩ := interval_bounds hj
  have hy : 0 ≤ b j := by linarith only [ha,hb]
  have hrest := restore_support (B := B) hv hj
  rw [restored, oddTotientMass_convolution (restore_budget ht hu hy) mark_support
    (oddSupport_convolution le_rfl hs.support hrest)
    (fun _ _ hq hr => mark_prime_coprime hN ha (markWeight_mem hq)
      (seeded_prime hs hη hN.le (restore_prime ht hN.le)) hr),
    mark_mass, oddTotientMass_convolution le_rfl hs.support hrest
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η (9/100) N)
        hs.prime (restore_prime ht hN.le)), restore,
    oddTotientMass_convolution le_rfl (error_support (B := B) hv hj)
      (aux_support (t := T l) (η := η) (N := N)) (fun _ _ => aux_coprime ht hv hj hN.le),
    error_mass hv hj,portion,markMass]
  ring

end WangS3
end

end

section

/-! Every deleted initial segment is restored once, using the sieve
below its smallest member. The lower endpoint of the mark is included. -/
noncomputable section
namespace WangS3
open Finset Filter WangSieve Dyadic2k.RI
open ArithmeticFunction (vonMangoldt_nonneg)
open WangS4 (marks markWeight markWeight_mem markWeight_apply targetSum
  upper_mask_data negative_on_divisors)
open WangS4.Point (sieve_nn)
open FIGold (upperSum)
open scoped Classical

variable {η e x y : ℝ} {k N j m : ℕ} {aL aU seed : ArithmeticFunction ℝ}

theorem target_le (hN : 1 < N) (hη : η ≤ 9/100) (hs : SeedPair η e N aL aU)
    (hx : 9/100 ≤ x) {f : ArithmeticFunction ℝ} (hf : HasPrimeSupport (largeQ η N) f)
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
    (fun _ _ hq hr => mark_prime_coprime hN hx (markWeight_mem hq) hp hr) hm]
  apply mul_le_mul_of_nonneg_left _ hg
  have hz : divisorSum (0 : ArithmeticFunction ℝ) (N-n) ≤ sieveSetIndicator (largeQ η N) (N-n) :=
    by simpa [divisorSum] using sieve_nn (largeQ η N) (N-n)
  have ht := (presievedRosser_pointwise (band_disjoint η (9/100) N) aL aU 0 f
    hs.lower.prime hs.upper.prime hzero hf hm (hs.pointwise _ hm) ⟨hz,hu _ hm⟩).2
  rw [band_union hN.le hη] at ht
  exact ht

def Ready (η : ℝ) (N : ℕ) : Prop :=
  ∀ j < nGrid, 1 < ⌊(N:ℝ)^(d j)⌋₊ ∧ ∀ p ∈ largeQ η N, p < ⌊(N:ℝ)^(d j)⌋₊

theorem eventually_ready (η : ℝ) : ∀ᶠ N : ℕ in atTop, Ready η N := by
  filter_upwards [WangS4.Point.level_ready (by norm_num : (0:ℝ) ≤ 9/100)
      (by norm_num : (9:ℝ)/100 < 38/100)] with N hn j hj
  exact hn η _ (d_bounds hj).1

variable {ι : Type} [Fintype ι] {T : ι → Tariff} {B : BadFamily}

def AuxReady (T : ι → Tariff) (η : ℝ) (N : ℕ) : Prop :=
  ∀ i m, m ≠ 0 → sieveSetIndicator (band η (T i).s N) m ≤ divisorSum (aux (T i) η N) m

theorem eventually_aux (ht : ∀ i, (T i).Valid) (η : ℝ) : ∀ᶠ N : ℕ in atTop, AuxReady T η N := by
  apply eventually_all.mpr
  intro i
  have h := ht i
  have hs : 0 ≤ (T i).s := by linarith only [h.1]
  filter_upwards [WangS4.Point.level_ready hs
    (show (T i).s < (T i).d by linarith only [hs,h.2.2.2.1])] with N h m hm
  obtain ⟨hd,hc⟩ := h η _ le_rfl
  exact (rosser_divisor_sum_sandwich _ _ hm (fun _ hp => (band_info hp).1) hc hd).2

theorem deleted (ht : ∀ l, (T l).Valid) (hv : ∀ l, (T l).Fits η k N)
    (hc : Covers B T k) (hj : j < nGrid) (hev : EvenCells B k)
    (hN : 1 ≤ N) (hr : Ready η N) (ha : AuxReady T η N) (hm : m ≠ 0) :
    sieveSetIndicator (largeQ η N) m ≤ divisorSum (pruned (live B N) η (b j) (d j) k N) m +
      ∑ i, divisorSum (restore T B i η (b j) k N) m := by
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
  have h0 (i : ι) : 0 ≤ divisorSum (aux (T i) η N) m :=
    (WangS4.Point.sieve_nn _ _).trans (ha i m hm)
  let C := fun i => divisorSum (aux (T i) η N) m
  have hd := upper_mask_data (fun _ hp => (band_info hp).1) (hr j hj).2 (live_even hev N j hj)
  have hcover : ∀ q ∈ S, (∀ p ∈ S, q ≤ p) →
      ∀ i t, t ⊆ S → live B N k (b j) i t → q ∈ t → ∃ l, branch T B N l k (b j) 0 t ∧ 1 ≤ C l := by
    intro q _ hmin i t hsub hb hqt
    obtain ⟨i,hrl⟩ := covers hc hj hb
    refine ⟨i,hrl,?_⟩
    have hgood : ∀ p ∈ band η (T i).s N, ¬p ∣ m := by
      intro p hp hpm
      have hpS : p ∈ S := mem_inter.mpr
        ⟨band_sub hN ((ht i).2.1.trans (ht i).2.2.1) hp,Nat.mem_primeFactors.mpr ⟨(band_info hp).1,hpm,hm⟩⟩
      exact (below (ht i) (hv i) hj hN (hsub.trans hS) hrl hqt hp).not_ge (hmin p hpS)
    have hi := ha i m hm
    rwa [sieveSetIndicator,ite_eq_left hgood] at hi
  have hw := hd.mask_sum_tariffs hS (fun l => branch T B N l k (b j)) C h0 hcover
  have hmain := negative_on_divisors (Q := largeQ η N) (B := live B N k (b j))
    (D := ⌊(N:ℝ)^(d j)⌋₊) (fun _ h => band_info h) hm
  rw [hI]
  simp_rw [fun i => restore_sum (B := B) (ht i) (hv i) hj hN hm]
  by_cases h : S = ∅
  · rw [ite_eq_left h]
    have hp : -divisorSum (pruned (live B N) η (b j) (d j) k N) m = -1 := by
      rw [pruned,hmain,show largeQ η N ∩ m.primeFactors = ∅ from h]
      simp [mask,Covered,upperRosserSetWeight,UpperRosserAdmissibleSet,(hr j hj).1]
    exact le_add_of_le_of_nonneg (by linarith only [hp])
      (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (h0 i))
  rw [ite_eq_right h,zero_add] at hw
  rw [ite_eq_right h,add_comm,← neg_le_iff_add_nonneg,pruned,hmain]
  exact hw

omit [Fintype ι] in
private theorem upperSum_sum (N : ℕ) (w : ι → ArithmeticFunction ℝ) (s : Finset ι) :
    upperSum N (∑ i ∈ s, w i) = ∑ i ∈ s, upperSum N (w i) := by
  induction s using Finset.induction_on with
  | empty => simp [FIGold.upperSum,divisorSum]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,WangS4.Point.upper_add,ih]

theorem repaired (ht : ∀ l, (T l).Valid) (hv : ∀ l, (T l).Fits η k N)
    (hc : Covers B T k) (hj : j < nGrid) (hev : EvenCells B k)
    (hN : 1 < N) (hr : Ready η N) (ha : AuxReady T η N)
    (hη : η ≤ 9/100) (hs : SeedPair η e N aL seed) :
    targetSum N (a j) (b j) ≤ upperSum N (selected B η k N seed j) +
      ∑ i, upperSum N (restored T B i η k N seed j) := by
  let w := fun i => restore T B i η (b j) k N
  have hp := prime_support_sum univ w (fun i _ => restore_prime (ht i) hN.le)
  have h := target_le (y := b j)
    (f := pruned (live B N) η (b j) (d j) k N + ∑ i, w i)
    hN hη hs (interval_bounds hj).1 (WangS4.Point.prime_add pruned_prime hp) (fun m hm => by
      rw [WangS4.Point.divisor_add]
      have he : divisorSum (∑ i, w i : ArithmeticFunction ℝ) m = ∑ i, divisorSum (w i) m := by
        simp only [divisorSum,arith_sum_apply]
        rw [sum_comm]
      rw [he]
      exact deleted ht hv hc hj hev hN.le hr ha hm)
  rw [mul_add,mul_add,WangS4.Point.upper_add,mul_sum,mul_sum,upperSum_sum] at h
  rw [← same hev hj]
  exact h

end WangS3
end

end
