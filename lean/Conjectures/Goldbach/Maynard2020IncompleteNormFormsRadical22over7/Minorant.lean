import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The complementary-divisor minorant. The level is measured on the log scale.
The signed coefficient is one below the low cut and one half in the middle
(with the corresponding Möbius sign). For middle divisors with at least four
small prime factors we subtract a nonnegative correction. No geometric
hypothesis on the positions of the factors, other than positivity and the
lower bound on the total mass, enters the pointwise inequality.
-/

noncomputable section
open Finset
namespace RadicalSieve

variable {ι : Type*} [DecidableEq ι] {w : ι → ℝ} {L : ℝ} {A T : Finset ι}

def mass (w : ι → ℝ) (A : Finset ι) : ℝ := ∑ x ∈ A, w x

def sign (A : Finset ι) : ℝ := (-1:ℝ) ^ A.card

def small (w : ι → ℝ) (L : ℝ) (A : Finset ι) : Finset ι := A.filter (fun x => w x < L)

def low (w : ι → ℝ) (L : ℝ) (A : Finset ι) : Finset (Finset ι) :=
  A.powerset.filter (fun T => mass w T < L)

def alt (w : ι → ℝ) (L : ℝ) (A : Finset ι) : ℝ := ∑ T ∈ low w L A, sign T

def mid (w : ι → ℝ) (L : ℝ) (A : Finset ι) : Finset (Finset ι) :=
  A.powerset.filter (fun T => L ≤ mass w T ∧ L ≤ mass w (A \ T))

def charge (w : ι → ℝ) (L : ℝ) (T : Finset ι) : ℝ :=
  if 4 ≤ T.card ∧ ∀ x ∈ T, w x < L then max 0 (alt w L T) else 0

def weight (w : ι → ℝ) (L : ℝ) (A T : Finset ι) : ℝ :=
  if mass w T < L then sign T
  else if mass w (A \ T) < L then 0
  else sign T / 2 - charge w L T

theorem mem_low : T ∈ low w L A ↔ T ⊆ A ∧ mass w T < L := by
  simp only [low, mem_filter, mem_powerset]

theorem mem_mid : T ∈ mid w L A ↔ T ⊆ A ∧ L ≤ mass w T ∧ L ≤ mass w (A \ T) := by
  simp only [mid, mem_filter, mem_powerset]

theorem sign_insert {i : ι} (hi : i ∉ T) : sign (insert i T) = -sign T := by
  simp [sign, card_insert_of_notMem hi, pow_succ]

theorem sign_unit (T : Finset ι) : sign T = 1 ∨ sign T = -1 := by
  rcases Nat.even_or_odd T.card with h|h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

theorem mass_mono (hw : ∀ x ∈ A, 0 ≤ w x) (ht : T ⊆ A) : mass w T ≤ mass w A :=
  sum_le_sum_of_subset_of_nonneg ht (fun x hx _ => hw x hx)

theorem mass_sdiff (w : ι → ℝ) (ht : T ⊆ A) :
    mass w (A \ T) + mass w T = mass w A := sum_sdiff ht

theorem charge_nonneg (w : ι → ℝ) (L : ℝ) (T : Finset ι) : 0 ≤ charge w L T := by
  unfold charge
  split
  · exact le_max_left ..
  · exact le_rfl

theorem sign_complement (ht : T ⊆ A) : sign (A \ T) = sign A * sign T := by
  have h : sign (A \ T) * sign T = sign A := by
    unfold sign
    rw [← pow_add, card_sdiff_of_subset ht, Nat.sub_add_cancel (card_le_card ht)]
  rcases sign_unit T with h' | h' <;> rw [h'] at h ⊢ <;> linarith

theorem split_at {x : ι} (hx : x ∈ A) (f : Finset ι → ℝ) :
    ∑ T ∈ A.powerset, f T = ∑ T ∈ (A.erase x).powerset, (f T + f (insert x T)) := by
  have hn : ∀ T ∈ (A.erase x).powerset, x ∉ T :=
    fun _ ht h => notMem_erase _ _ (mem_powerset.mp ht h)
  have hd : Disjoint (A.erase x).powerset ((A.erase x).powerset.image (insert x)) := by
    rw [disjoint_left]
    intro U hu hv
    obtain ⟨T,_,rfl⟩ := mem_image.mp hv
    exact hn _ hu (mem_insert_self ..)
  have hi : Set.InjOn (insert x) ((A.erase x).powerset : Set (Finset ι)) := by
    intro T ht U hu he
    have e := congrArg (fun R : Finset ι => R.erase x) he
    simpa only [erase_insert (hn T ht),erase_insert (hn U hu)] using e
  conv_lhs => rw [← insert_erase hx,powerset_insert, sum_union hd, sum_image hi]
  rw [sum_add_distrib]

theorem sign_total (hA : A.Nonempty) : (∑ T ∈ A.powerset, sign T) = 0 := by
  obtain ⟨x,hx⟩ := hA
  rw [split_at hx]
  apply sum_eq_zero
  intro T ht
  rw [sign_insert (fun h => notMem_erase _ _ (mem_powerset.mp ht h)), add_neg_cancel]

theorem sign_sdiff_low :
    (∑ T ∈ A.powerset, if mass w (A \ T) < L then sign T else 0) =
      sign A * alt w L A := by
  rw [← sum_filter, alt, mul_sum]
  apply sum_bij' (fun T _ => A \ T) (fun T _ => A \ T)
  · intro T ht
    exact mem_low.mpr ⟨sdiff_subset,(mem_filter.mp ht).2⟩
  · intro T ht
    obtain ⟨ha,hb⟩ := mem_low.mp ht
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,by rwa [Finset.sdiff_sdiff_eq_self ha]⟩
  · exact fun _ ht => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp ht).1)
  · exact fun _ ht => Finset.sdiff_sdiff_eq_self (mem_low.mp ht).1
  · intro T ht
    have ha := mem_powerset.mp (mem_filter.mp ht).1
    have he := sign_complement (A := A) (T := A \ T) sdiff_subset
    rwa [Finset.sdiff_sdiff_eq_self ha] at he

theorem weight_total (hA : A.Nonempty) (hL : 2*L ≤ mass w A) :
    (∑ T ∈ A.powerset, weight w L A T) =
      (1 - sign A) / 2 * alt w L A - ∑ T ∈ mid w L A, charge w L T := by
  have hh : (∑ T ∈ A.powerset, weight w L A T) =
      ∑ T ∈ A.powerset, ((sign T +
      (if mass w T < L then sign T else 0) -
      (if mass w (A \ T) < L then sign T else 0))/2 -
      (if L ≤ mass w T ∧ L ≤ mass w (A \ T) then charge w L T else 0)) := by
    refine sum_congr rfl ?_
    intro T ht
    have hm := mass_sdiff w (mem_powerset.mp ht)
    unfold weight
    by_cases hl : mass w T < L
    · have hc : L ≤ mass w (A \ T) := by linarith
      simp only [hl, if_true,not_lt.mpr hc,if_false,not_le.mpr hl,false_and]
      ring
    by_cases hc : mass w (A \ T) < L
    · simp [hl,hc,not_le.mpr hc]
    simp only [hl,hc,if_false,le_of_not_gt hl,le_of_not_gt hc,and_self,if_true]
    ring
  rw [hh, sum_sub_distrib, ← sum_div, sum_sub_distrib, sum_add_distrib, sign_total hA,
      sign_sdiff_low, ← sum_filter, ← sum_filter]
  unfold alt low mid
  ring


end RadicalSieve
end
