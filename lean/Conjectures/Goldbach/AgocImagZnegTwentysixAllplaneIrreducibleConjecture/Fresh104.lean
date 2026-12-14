import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Group104

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

open UniqueFactorizationMonoid

def dual (L : ℝ) (p : Idl) : Prop := ell p ≤ L ∨ cl p = 1
def weight (L : ℝ) (p : Idl) := if dual L p then g p else invN p
def hit (z : R) (L : ℝ) (p : Idl) (a : R) :=
  red p a = 0 ∨ dual L p ∧ red p a = red p z

theorem wt_le (L : ℝ) (p : Idl) : weight L p ≤ g p := by
  unfold weight
  split
  · exact le_rfl
  unfold g
  linarith [invN_nonneg p]

theorem wt_nn (L : ℝ) (p : Idl) : 0 ≤ weight L p := by
  unfold weight g
  split
  · exact mul_nonneg (by norm_num) (invN_nonneg _)
  exact invN_nonneg _

def fresh (L : ℝ) (j : ℕ) :=
  (qBand L j).filter (fun p => j < 310 ∨ cl p ∈ neutral true)

def clean (L : ℝ) (I : Idl) (j : ℕ) := (fresh L j).filter (fun p => ¬ p ∣ I)

def levels (B L : ℝ) (I : Idl) (j : ℕ) :=
  band B L ∪ (Ico 250 j).biUnion (clean L I)

theorem bin_bounds (hl : 0 < L) (hj : j ∈ Ico 250 1325) (hp : p ∈ qBand L j) :
    Prime p ∧ L < ell p ∧ ell p ≤ 53/10*L ∧ bucket L p = j := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hj
  obtain ⟨ht,h₁,h₂⟩ := mem_band.mp hp
  have ha' : (250:ℝ) ≤ j := by exact_mod_cast ha
  have hb' : (j:ℝ)+1 ≤ 1325 := by exact_mod_cast hb
  have hx : L < ell p := by linarith [mul_le_mul_of_nonneg_right ha' hl.le]
  exact ⟨ht,hx,by linarith [mul_le_mul_of_nonneg_right hb' hl.le],
    (bucket_eq hl hx j).mpr ⟨h₁,h₂⟩⟩

theorem bin_pool (hl : 0 < L) (hj : j ∈ Ico 250 1325) (hp : p ∈ qBand L j) :
    p ∈ poolP L := by
  obtain ⟨h₁,h₂,h₃,_⟩ := bin_bounds hl hj hp
  exact mem_band.mpr ⟨h₁,h₂,by linarith⟩

theorem prime_rich (hl : 0 < L) (hj : j ∈ Ico 250 1325) (hp : p ∈ qBand L j) :
    Rich L p := by
  obtain ⟨h₁,h₂,h₃,_⟩ := bin_bounds hl hj hp
  refine ⟨⟨h₁.ne_zero,fun q hq hd => ?_⟩,h₃⟩
  have he : q = p := by
    by_contra hn
    exact hq.not_isUnit ((coprime_distinct hq h₁ hn).isUnit_of_dvd hd)
  rwa [he]

theorem weight_restrict (hp : p ∈ band B L) : weight L p = g p := by
  rw [weight,ite_eq_left (show dual L p from Or.inl (mem_band.mp hp).2.2)]

theorem hit_restrict (hp : p ∈ band B L) (z a : R) : hit z L p a ↔ mark z p a := by
  rw [hit,mark,and_iff_right (show dual L p from Or.inl (mem_band.mp hp).2.2)]

theorem levels_init (B L : ℝ) (I : Idl) : levels B L I 250 = band B L := by
  simp [levels]

theorem levels_succ (B L : ℝ) (I : Idl) (hj : 250 ≤ j) :
    levels B L I (j+1) = levels B L I j ∪ clean L I j := by
  ext p
  simp only [levels,mem_union,mem_biUnion,mem_Ico]
  constructor
  · rintro (h|⟨k,⟨ha,hb⟩,hp⟩)
    · exact Or.inl (Or.inl h)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with ht|rfl
    · exact Or.inl (Or.inr ⟨k,⟨ha,ht⟩,hp⟩)
    exact Or.inr hp
  rintro ((h|⟨k,⟨ha,hb⟩,hp⟩)|h)
  · exact Or.inl h
  · exact Or.inr ⟨k,⟨ha,by omega⟩,hp⟩
  exact Or.inr ⟨j,⟨hj,by omega⟩,h⟩

theorem levels_le {i : ℕ} (hij : i ≤ j) : levels B L I i ⊆ levels B L I j := by
  intro p hp
  simp only [levels,mem_union,mem_biUnion,mem_Ico] at hp ⊢
  rcases hp with h|⟨k,⟨ha,hb⟩,h⟩
  · exact Or.inl h
  exact Or.inr ⟨k,⟨ha,hb.trans_le hij⟩,h⟩

theorem extra_of_mem (hl : 0 < L) (hj : j ≤ 1325) (hp : p ∈ levels B L I j) :
    p ∈ band B L ∨ (p ∈ poolP L ∧ bucket L p < j ∧ ¬p ∣ I) := by
  simp only [levels,mem_union,mem_biUnion] at hp
  rcases hp with h|⟨k,hk,hp⟩
  · exact Or.inl h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  have hq := (mem_filter.mp h₁).1
  obtain ⟨ha,hb⟩ := mem_Ico.mp hk
  have hr := mem_Ico.mpr ⟨ha,hb.trans_le hj⟩
  exact Or.inr ⟨bin_pool hl hr hq,(bin_bounds hl hr hq).2.2.2.trans_lt hb,h₂⟩

theorem levels_sub (hl : 0 < L) (hb : B ≤ L) (hj : j ≤ 1325) :
    levels B L I j ⊆ band B (6*L) := by
  intro p hp
  rcases extra_of_mem hl hj hp with h|h
  · exact band_subset le_rfl (by linarith : L ≤ 6*L) h
  exact band_subset hb le_rfl h.1

theorem levels_disj (B : ℝ) (I : Idl) (hl : 0 < L) (hj : j ∈ Ico 250 1325) :
    Disjoint (levels B L I j) (clean L I j) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨_,ha,_,he⟩ := bin_bounds hl hj (mem_filter.mp (mem_filter.mp hq).1).1
  rcases extra_of_mem hl (mem_Ico.mp hj).2.le hp with h|h
  · exact ha.not_ge (mem_band.mp h).2.2
  exact h.2.1.ne he

theorem clean_coprime (hi : I ≠ 0) (hp : p ∈ clean L I j) : IsCoprime I p := by
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  have hp' := (mem_band.mp (mem_filter.mp hp).1).1
  refine coprime_test hi fun q hq hd hq' => hx ?_
  have he : q = p := by
    by_contra hn
    exact hq.not_isUnit ((coprime_distinct hq hp' hn).isUnit_of_dvd hq')
  rwa [← he]

theorem clean_one (L : ℝ) (j : ℕ) : clean L 1 j = fresh L j := by
  apply filter_true_of_mem
  exact fun p hp h => (mem_band.mp (mem_filter.mp hp).1).1.not_isUnit (isUnit_of_dvd_one h)

end Disc104.Fine
end
