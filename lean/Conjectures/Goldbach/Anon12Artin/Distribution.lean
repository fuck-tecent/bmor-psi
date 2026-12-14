import Conjectures.Goldbach.Anon12Artin.Basic
import Conjectures.Goldbach.Anon12Artin.Annulus
import Conjectures.Goldbach.Ogp12FiWeighted.LocalDensity
import Conjectures.Goldbach.Ogp12FiPrimes

namespace Conjectures.Goldbach.Anon12Artin_aux

open Finset Filter Ogp12FiWeighted_aux

noncomputable section

def values (y : ℝ) (M a : ℕ) :=
  ((pairs y M a).filter fun z => z.1.Prime ∧ (normSq z).Prime).image normSq

lemma mem_values {y : ℝ} {M a p : ℕ} : p ∈ values y M a ↔
    p ≤ ⌊y⌋₊ ∧ represented p ∧ Nat.ModEq M p a := by
  rw [values, mem_image]
  constructor
  · rintro ⟨⟨l,m⟩, hmem, rfl⟩
    obtain ⟨hpairs, hl, hp⟩ := mem_filter.mp hmem
    obtain ⟨_, hle, he⟩ := mem_pairs.mp hpairs
    refine ⟨hle, ⟨hp, l, m, hl, ?_⟩, he⟩
    rw [normSq_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  · rintro ⟨hle, hp, he⟩
    obtain ⟨hprime, l, m, hl, hrep⟩ := (natRepresentation p).mp hp
    have hn : normSq (l,(m : ℤ)) = p := by simp [normSq_eq, hrep]
    refine ⟨(l,m), mem_filter.mpr ⟨mem_pairs.mpr ⟨hl.pos, ?_, ?_⟩, hl, ?_⟩, hn⟩ <;>
      rw [hn] <;> assumption

lemma block_eq (X M a : ℕ) :
    count (block X) (fun p => Nat.ModEq M p a) =
      ((values X M a).card : ℝ) - (values ((X : ℝ)/2) M a).card := by
  have hfloor : ⌊(X : ℝ)/2⌋₊ = X/2 := by
    apply Nat.floor_eq_iff (by positivity : (0 : ℝ) ≤ X/2) |>.mpr
    constructor
    · rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (show X/2 * 2 ≤ X by omega)
    · rw [div_lt_iff₀ (by norm_num)]
      exact_mod_cast (show X < (X/2 + 1) * 2 by omega)
  have hsub : values ((X : ℝ)/2) M a ⊆ values X M a := by
    intro p hp
    rw [mem_values, hfloor] at hp
    rw [mem_values, Nat.floor_natCast]
    exact ⟨hp.1.trans (Nat.div_le_self _ _), hp.2⟩
  have he : select (block X) (fun p => Nat.ModEq M p a) =
      values X M a \ values ((X : ℝ)/2) M a := by
    ext p
    rw [mem_select, mem_block, Finset.mem_sdiff, mem_values, mem_values, hfloor, Nat.floor_natCast]
    have hiff : X < 2*p ↔ ¬ p ≤ X/2 := by omega
    rw [hiff]
    tauto
  rw [count, he, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]

lemma one_class {M : ℕ} (hm : 0 < M) (a : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ y : ℝ, 0 ≤ y → y ≤ X →
      |((values y M a).card : ℝ) - density M a * disk y| ≤ ε * scale X := by
  obtain ⟨cost, start, hcost, hbound⟩ := Ogp12FiPrimes (1/16) 3 0
    (by norm_num) le_rfl (by norm_num) (by norm_num)
  have ht : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/16)).comp ht
  filter_upwards [ht.eventually_ge_atTop start, ht'.eventually_ge_atTop M,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop (cost/ε)] with X hstart hM hlog
  intro y hy hyX
  let modSet := Icc 1 ⌊(X : ℝ)^(1/16 : ℝ)⌋₊
  have hmem : M ∈ modSet := mem_Icc.mpr ⟨hm, Nat.le_floor hM⟩
  have hsum := hbound X hstart (fun _ => a) (fun _ => y) (fun _ _ => ⟨hy, hyX⟩)
  change (∑ q ∈ modSet, (q.divisors.card : ℝ)^(0 : ℝ) *
    |((values y q a).card : ℝ) - density q a * disk y|) ≤ cost * X / Real.log X ^ (3 : ℝ) at hsum
  simp only [Real.rpow_zero, one_mul, show (3 : ℝ) = ↑(3 : ℕ) by norm_num,
    Real.rpow_natCast] at hsum
  have hterm := (single_le_sum (f := fun q =>
    |((values y q a).card : ℝ) - density q a * disk y|) (fun _ _ => abs_nonneg _) hmem).trans hsum
  refine hterm.trans ?_
  change cost/ε ≤ Real.log X at hlog
  have hlogpos := (div_pos hcost he).trans_le hlog
  have hc := (div_le_iff₀ he).mp hlog
  unfold scale
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) X)]

def annulus (X : ℕ) := disk X - disk ((X : ℝ)/2)

def approximates (samples : ℕ → ℝ) (main : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    |samples X - main * annulus X| ≤ ε * scale X

lemma approx_difference {first second : ℕ → ℝ} {left right : ℝ}
    (hl : approximates first left) (hr : approximates second right) :
    approximates (fun X => first X - second X) (left - right) := by
  intro ε he
  filter_upwards [hl (ε/2) (by positivity), hr (ε/2) (by positivity)] with X hx hy
  rw [show first X - second X - (left - right) * annulus X =
    (first X - left * annulus X) - (second X - right * annulus X) by ring]
  exact (abs_sub _ _).trans (by linarith)

lemma approx_class {M : ℕ} (hm : 0 < M) (a : ℕ) :
    approximates (fun X => count (block X) (fun p => Nat.ModEq M p a)) (density M a) := by
  intro ε he
  filter_upwards [one_class hm a (show 0 < ε/2 by positivity)] with X hx
  have hu := hx X (by positivity) le_rfl
  have hv := hx (X/2) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) X])
  rw [block_eq, annulus, mul_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

end

end Conjectures.Goldbach.Anon12Artin_aux
