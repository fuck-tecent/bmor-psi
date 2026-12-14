import Conjectures.LonelyRunner.CoreForbiddenOverlap.Grid
import Mathlib.Data.Nat.ModEq

open scoped Classical BigOperators
open Finset
noncomputable section
namespace CoreOverlap

def residues (n r : ℕ) : Finset ℕ :=
  (range (2*n)).filter fun x => (x + 19*n) % 20 = r

def freq (n r : ℕ) : ℕ := (2*n + 19 - (n+r) % 20) / 20

theorem residues_size (n r : ℕ) (hr : r < 20) :
    (residues n r).card = freq n r := by
  rw [← Finset.card_range (freq n r)]
  refine Finset.card_bij (fun x _ => x / 20) ?_ ?_ ?_
  · intro x hx
    simp only [residues, mem_filter, mem_range, freq] at *
    omega
  · intro x hx y hy h
    simp only [residues, mem_filter, mem_range] at hx hy
    omega
  · intro i hi
    simp only [freq, mem_range] at hi
    refine ⟨20*i + (n+r) % 20, ?_, by omega⟩
    simp only [residues, mem_filter, mem_range]
    omega

def region (a b r : ℕ) : Finset (ℕ × ℕ) :=
  residues a r ×ˢ residues b r

theorem regions_distinct (a b : ℕ) :
    (↑(range 20) : Set ℕ).PairwiseDisjoint (region a b) := by
  intro r _ s _ hne
  apply Finset.disjoint_left.mpr
  intro z hr hs
  have h₁ := (mem_filter.mp (mem_product.mp hr).1).2
  have h₂ := (mem_filter.mp (mem_product.mp hs).1).2
  exact hne (h₁.symm.trans h₂)

def remPoint (n i : ℕ) := (i+n) % (20*n)

theorem rem_eq (n i : ℕ) : remPoint n i + 19*n ≡ i [MOD 20*n] := by
  refine ((Nat.mod_modEq (i+n) (20*n)).add_right (19*n)).trans ?_
  rw [show i+n+19*n=i+20*n by omega]
  simp [Nat.ModEq]

theorem rem_inverse {n i x : ℕ} (hx : x < 2*n)
    (he : i ≡ x + 19*n [MOD 20*n]) : remPoint n i = x := by
  have h := (rem_eq n i).trans he
  exact (Nat.ModEq.add_right_cancel' _ h).eq_of_lt_of_lt
    (Nat.mod_lt _ (by omega)) (by omega)

def pairGrid (a b : ℕ) : Finset ℕ :=
  (range (20*a*b)).filter fun i => remPoint a i < 2*a ∧ remPoint b i < 2*b

theorem pair_card {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : Nat.Coprime a b) :
    (pairGrid a b).card = ∑ r ∈ range 20, freq a r * freq b r := by
  have hg : Nat.gcd (20*a) (20*b) = 20 := by
    rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
  have hl : Nat.lcm (20*a) (20*b) = 20*a*b := by
    have h := Nat.gcd_mul_lcm (20*a) (20*b)
    rw [hg] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 20)
    rw [h]
    ring
  have he : (pairGrid a b).card = ((range 20).biUnion (region a b)).card := by
    refine Finset.card_bij (fun i _ => (remPoint a i, remPoint b i)) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, hx, hy⟩ := mem_filter.mp hi
      refine mem_biUnion.mpr ⟨i % 20, mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_range.mpr hx,(rem_eq a i).of_dvd (dvd_mul_right 20 a)⟩,
         mem_filter.mpr ⟨mem_range.mpr hy,(rem_eq b i).of_dvd (dvd_mul_right 20 b)⟩⟩
    · intro i hi j hj he
      have hx : i ≡ j [MOD 20*a] :=
        Nat.ModEq.add_right_cancel' a (congrArg Prod.fst he)
      have hy : i ≡ j [MOD 20*b] :=
        Nat.ModEq.add_right_cancel' b (congrArg Prod.snd he)
      have hm := Nat.mod_lcm hx hy
      rw [hl] at hm
      exact hm.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1)
    · rintro ⟨x,y⟩ hxy
      obtain ⟨r,_,h⟩ := mem_biUnion.mp hxy
      obtain ⟨h₁,h₂⟩ := mem_product.mp h
      change x ∈ residues a r at h₁
      change y ∈ residues b r at h₂
      simp only [residues,mem_filter,mem_range] at h₁ h₂
      have hm : x+19*a ≡ y+19*b [MOD Nat.gcd (20*a) (20*b)] := by
        rw [hg]
        exact h₁.2.trans h₂.2.symm
      let i := (Nat.chineseRemainder' hm).val
      have hi : i < 20*a*b := by
        rw [← hl]
        exact Nat.chineseRemainder'_lt_lcm hm (by positivity) (by positivity)
      have hx : remPoint a i = x := rem_inverse h₁.1 (Nat.chineseRemainder' hm).property.1
      have hy : remPoint b i = y := rem_inverse h₂.1 (Nat.chineseRemainder' hm).property.2
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,by rw [hx,hy]; exact ⟨h₁.1,h₂.1⟩⟩,
        Prod.ext hx hy⟩
  rw [he, card_biUnion (regions_distinct a b)]
  apply sum_congr rfl
  intro r hr
  rw [region, card_product, residues_size a r (mem_range.mp hr),
    residues_size b r (mem_range.mp hr)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem small_freq :
    (List.range 20).all (fun a =>
      decide (sumTo 20 (freq a) = 2*a) &&
      (List.range 20).all (fun b =>
        decide (20 * sumTo 20 (fun r => freq a r * freq b r) + bump (a+20-b) =
          4*a*b + bump (a+b)))) = true := by
  decide +kernel

theorem freq_sum_small {a : ℕ} (ha : a < 20) :
    (∑ r ∈ range 20, freq a r) = 2*a := by
  have h := List.all_eq_true.mp small_freq a (List.mem_range.mpr ha)
  simpa only [decide_eq_true_eq, sumTo_eq] using (Bool.and_eq_true_iff.mp h).1

theorem freq_mul_small {a b : ℕ} (ha : a < 20) (hb : b < 20) :
    20 * (∑ r ∈ range 20, freq a r * freq b r) + bump (a+20-b) =
      4*a*b + bump (a+b) := by
  have h := List.all_eq_true.mp small_freq a (List.mem_range.mpr ha)
  have h' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 b (List.mem_range.mpr hb)
  simpa only [decide_eq_true_eq, sumTo_eq] using h'

theorem freq_split (n r : ℕ) : freq n r = 2 * (n/20) + freq (n % 20) r := by
  unfold freq
  omega

theorem freq_sum (a b : ℕ) :
    20 * (∑ r ∈ range 20, freq a r * freq b r) = basic a b := by
  have ha := Nat.mod_lt a (show 0 < 20 by decide)
  have hb := Nat.mod_lt b (show 0 < 20 by decide)
  have h := freq_mul_small ha hb
  have he : (∑ r ∈ range 20, freq a r * freq b r) =
      (20 * (2*(a/20)*(2*(b/20))) + 2*(a/20)*(2*(b % 20))) +
      (2*(a % 20)*(2*(b/20)) + ∑ r ∈ range 20, freq (a % 20) r * freq (b % 20) r) := by
    calc
      _ = ∑ r ∈ range 20,
          ((2*(a/20)*(2*(b/20)) + 2*(a/20)*freq (b % 20) r) +
          (freq (a % 20) r*(2*(b/20)) + freq (a % 20) r * freq (b % 20) r)) := by
        apply sum_congr rfl
        intro r _
        rw [freq_split a, freq_split b]
        ring
      _ = _ := by
        simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          sum_const, card_range, smul_eq_mul, freq_sum_small ha, freq_sum_small hb]
        ring
  have hB : bump (a+b) = bump (a % 20+b % 20) := by unfold bump; rw [← Nat.add_mod]
  have he' : 20 * (∑ r ∈ range 20, freq a r * freq b r) +
      bump (a % 20+20-b % 20) = 4*a*b + bump (a+b) := by
    rw [he,hB]
    have ha' : a = 20*(a/20)+a % 20 := by omega
    have hb' : b = 20*(b/20)+b % 20 := by omega
    calc
      _ = 4*(20*(a/20)+a % 20)*(20*(b/20)+b % 20) + bump (a % 20+b % 20) := by
        linear_combination h
      _ = _ := by rw [← ha',← hb']
  unfold basic
  omega

theorem both_basic {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : Nat.Coprime a b) :
    400 * (a:ℝ) * b * both a b = (basic a b : ℝ) := by
  have hn : 0 < 20*a*b := by positivity
  have h : both a b * ((20*a*b : ℕ):ℝ) = ((pairGrid a b).card : ℝ) := by
    refine grid_count hn (bad a ∩ bad b) (Set.inter_subset_left.trans (bad_sub a))
      (fun i => remPoint a i < 2*a ∧ remPoint b i < 2*b) ?_
    intro i hi t ht
    have ht' := strip_sub hn hi ht
    have h₁ := slot_grid_zero (v:=a) hn hb (by ring) ht
    have h₂ := slot_grid_zero (v:=b) hn ha rfl ht
    simp only [Set.mem_inter_iff, bad, spanSet, Set.mem_ofPred_eq, ht', true_and,
      h₁, h₂, slot_nat ha, slot_nat hb, remPoint]
    exact and_comm
  rw [pair_card ha hb hc] at h
  rw [← freq_sum a b]
  push_cast at h ⊢
  linarith

theorem both_scaled {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    400 * (a:ℝ) * b * both a b = (scaled a b : ℝ) := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ea : g * (a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have eb : g * (b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have pa : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg
  have pb : 0 < b/g := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) hg
  have h := both_basic pa pb (Nat.coprime_div_gcd_div_gcd hg)
  have he := both_scale hg (a/g) (b/g)
  rw [ea, eb] at he
  have ea' : (g:ℝ) * ((a/g:ℕ):ℝ) = a := by exact_mod_cast ea
  have eb' : (g:ℝ) * ((b/g:ℕ):ℝ) = b := by exact_mod_cast eb
  change 400 * (a:ℝ) * b * both a b = ((g*g*basic (a/g) (b/g):ℕ):ℝ)
  rw [he, Nat.cast_mul, Nat.cast_mul, ← h]
  conv_lhs =>
    rw [← ea', ← eb']
  ring

end CoreOverlap
