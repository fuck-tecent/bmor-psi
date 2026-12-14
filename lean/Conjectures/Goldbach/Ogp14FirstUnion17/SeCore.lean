import Conjectures.Erdos.EllipticArtinSharp17PointDpAnd16Barrier
import Conjectures.Erdos.EllipticArtinExplicit13PointDensity

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace FirstUnion.Seventeen

/-- Subset coefficients for the event that at least thirteen parameters survive. -/
def prize (T : Finset ℤ) : ℚ := if 13 ≤ T.card then 1 else 0

def coeff (T : Finset ℤ) : ℚ :=
  prize T - ∑ U ∈ (T.powerset.erase T).attach, coeff U.val
termination_by T.card
decreasing_by
  obtain ⟨ne,sub⟩ := mem_erase.mp U.property
  exact card_lt_card (lt_of_le_of_ne (mem_powerset.mp sub) ne)

lemma coeff_sum (T : Finset ℤ) : ∑ U ∈ T.powerset, coeff U = prize T := by
  rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl T)), coeff, sum_attach]
  ring

lemma coeff_empty : coeff ∅ = 0 := by
  simpa [prize] using coeff_sum ∅

def labels (T : Finset ℤ) (s : ℕ) := T.image fun z : ℤ => (z : ZMod s)

def value (S : Finset ℕ) (T : Finset ℤ) : ℚ :=
  ∑ U ∈ T.powerset, coeff U * ∏ s ∈ S, Artin188.q s (labels U s).card

lemma sub_indicator {U T : Finset ℤ} (h : U ⊆ T) (f : Finset ℤ → ℚ) :
    ∑ V ∈ U.powerset, f V = ∑ V ∈ T.powerset, if V ⊆ U then f V else 0 := by
  rw [← sum_filter]
  congr 1
  ext V
  simp only [mem_powerset, mem_filter]
  exact ⟨fun a => ⟨a.trans h, a⟩, And.right⟩

def prune (s : ℕ) [Fact s.Prime] (T : Finset ℤ) (a : Fin 6 → ZMod s) :=
  T.filter fun t : ℤ => (∑ k : Fin 6, a k * (t : ZMod s)^k.val) ≠ 0

lemma prune_iff (s : ℕ) [Fact s.Prime] (T U : Finset ℤ) (h : U ⊆ T)
    (a : Fin 6 → ZMod s) :
    U ⊆ prune s T a ↔ a ∈ Artin188.good s (labels U s) := by
  simp only [prune, Artin188.good, labels, mem_filter, mem_univ, true_and, forall_mem_image]
  constructor
  · intro hu t ht
    exact (mem_filter.mp (hu ht)).2
  · intro ha t ht
    exact mem_filter.mpr ⟨h ht, ha ht⟩

lemma sum_prune (s : ℕ) [Fact s.Prime] (S : Finset ℕ) (T : Finset ℤ) :
    ∑ a, value S (prune s T a) =
      ∑ U ∈ T.powerset, ((Artin188.good s (labels U s)).card : ℚ) *
        (coeff U * ∏ l ∈ S, Artin188.q l (labels U l).card) := by
  unfold value
  have hs (a : Fin 6 → ZMod s) := sub_indicator (U := prune s T a) (T := T)
    (filter_subset _ _) (fun V => coeff V * ∏ l ∈ S, Artin188.q l (labels V l).card)
  simp_rw [hs]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  simp_rw [prune_iff s T U (mem_powerset.mp hu)]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

def keepCoef (s : ℕ) := (Artin190.A s - Artin190.c s - 1) / Artin190.A s
def polyCoef (s : ℕ) := Artin190.c s / (Artin190.A s * (s:ℚ)^6)

lemma coef_pos (s : ℕ) (hs : s.Prime) : 0 ≤ keepCoef s ∧ 0 ≤ polyCoef s ∧ 0 < Artin190.A s := by
  have hp : 2 ≤ (s : ℚ) := by exact_mod_cast hs.two_le
  have h2 : 0 ≤ (s : ℚ) - 2 := sub_nonneg.mpr hp
  have hc : 0 ≤ Artin190.c s := by
    rw [show Artin190.c s = ((s : ℚ) - 2) * ((s : ℚ)^2 + 2*s + 2) + 3 by unfold Artin190.c; ring]
    positivity
  have hv : 0 ≤ Artin190.A s - Artin190.c s - 1 := by
    have hsq : 0 ≤ (s : ℚ)^2 - 1 := by nlinarith only [hp]
    rw [show Artin190.A s - Artin190.c s - 1 =
      (s : ℚ) * (((s : ℚ) - 2) * ((s : ℚ)^2 - 1) + 1) by unfold Artin190.A Artin190.c; ring]
    positivity
  have ha : 0 < Artin190.A s := by linarith
  unfold keepCoef polyCoef
  exact ⟨div_nonneg hv ha.le, div_nonneg hc (by positivity), ha⟩

lemma value_insert (s : ℕ) [hs : Fact s.Prime] (S : Finset ℕ) (hne : s ∉ S)
    (T : Finset ℤ) :
    value (insert s S) T =
      keepCoef s * value S T + polyCoef s * ∑ a, value S (prune s T a) := by
  rw [sum_prune]
  unfold value
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  rw [prod_insert hne]
  have good := Artin188.density s (labels U s)
  have sp : 0 < (s : ℚ) := by exact_mod_cast hs.out.pos
  have ha : 0 < Artin188.A s := (coef_pos s hs.out).2.2
  rw [(div_eq_iff (by positivity : (s:ℚ)^6 ≠ 0)).mp good]
  change _ = (Artin188.A s - Artin188.c s - 1) / Artin188.A s * _ +
    Artin188.c s / (Artin188.A s * (s:ℚ)^6) * _
  unfold Artin188.q
  field_simp
  ring

lemma one_loss (s : ℕ) (hs : s.Prime) :
    1 - Artin188.q s 1 ≤ 1 / ((s : ℚ) * (s - 1 : ℚ)) := by
  have h : 1 < (s : ℚ) := by exact_mod_cast hs.one_lt
  have h1 : 0 < (s : ℚ) := by linarith
  have h2 : 0 < (s : ℚ)^2 - 1 := by nlinarith
  have h3 : 0 < (s : ℚ)^2 - s := by nlinarith
  have h4 : 0 < (s : ℚ) - 1 := by linarith
  norm_num [Artin188.q, Artin188.loss, Artin188.A, Artin188.c]
  field_simp
  nlinarith

lemma tail_prod (S : Finset ℕ) (hs : ∀ s ∈ S, Nat.Prime s) :
    0 ≤ ∏ s ∈ S, Artin188.q s 1 ∧ (∏ s ∈ S, Artin188.q s 1) ≤ 1 ∧
    1 - ∏ s ∈ S, Artin188.q s 1 ≤ ∑ s ∈ S, 1 / ((s : ℚ) * (s - 1 : ℚ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S hn ih =>
    have hp := hs s (mem_insert_self _ _)
    obtain ⟨a,b,c⟩ := ih fun t ht => hs t (mem_insert_of_mem ht)
    obtain ⟨d,_,e⟩ := Artin188.monotoneQ s 1 1 hp le_rfl hp.pos
    rw [prod_insert hn,sum_insert hn]
    refine ⟨mul_nonneg d a,(mul_le_mul_of_nonneg_right e a).trans (by simpa only [one_mul] using b),?_⟩
    nlinarith only [one_loss s hp,c,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr b)]

lemma tail_one : (967 : ℚ)/1000 ≤ ∏ s ∈ (Icc 8 3001).filter Nat.Prime, Artin188.q s 1 := by
  have le := (tail_prod ((Icc 8 3001).filter Nat.Prime) (fun _ h => (mem_filter.mp h).2)).2.2
  have sub : (Icc 8 3001).filter Nat.Prime ⊆ (Icc 8 10000).filter Nat.Prime :=
    filter_subset_filter _ (Icc_subset_Icc_right (by decide))
  have bigger := sum_le_sum_of_subset_of_nonneg (f := fun s : ℕ => 1 / ((s:ℚ)*(s-1:ℚ))) sub
    (fun s hs _ => by
      have h : 1 ≤ (s:ℚ) := by exact_mod_cast (mem_filter.mp hs).2.one_lt.le
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (sub_nonneg.mpr h)))
  linarith only [le,bigger,Artin190.reciprocal_bound]
end FirstUnion.Seventeen
end
