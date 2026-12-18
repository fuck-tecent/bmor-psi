import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Assembly
import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Uniform

namespace SignedDebit
open Finset Filter MidpointWindow MidpointRows
open scoped Classical Topology
noncomputable section

def ends (x : ℝ) := x = c/2

def region (N q : ℕ) := clean N (N*q) ends

theorem region_mem {N q p : ℕ} (hn : 2 ≤ N) :
    p ∈ region N q x₀ yStar ↔
    p.Prime ∧ p.Coprime (N*q) ∧ (N:ℝ)^x₀ ≤ (p:ℝ) ∧ (p:ℝ) < (N:ℝ)^yStar := by
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : ¬ ends x₀ := by norm_num [ends,c,x₀]
  have hy : ¬ ends yStar := by norm_num [ends,c,yStar]
  unfold region clean
  rw [mem_filter,cell_iff,← not_le,cutoff_iff (by positivity),cutoff_iff (by positivity)]
  simp only [hx,hy,and_false,or_false,not_lt]
  tauto

theorem not_zero {N q p : ℕ} [inst : Fact q.Prime] (hc : p.Coprime (N*q)) :
    (p:ZMod q) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact inst.out.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hc).2.symm

def expanded (N q : ℕ) [Fact q.Prime] (f g : ℝ → ℝ) (p : ℕ) :=
  (if modified N p then f (exponent N p) else g (exponent N p)) *
    ((if (p:ℝ) < (N:ℝ)^k then 1 else 1-signq q p) / (p:ℝ))

theorem expand_mass {N q : ℕ} [Fact q.Prime] (hn : 2 ≤ N) (f g : ℝ → ℝ) :
    mass N q f g = ∑ p ∈ region N q x₀ yStar, expanded N q f g p := by
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hsub : outer N q ⊆ region N q x₀ yStar := by
    intro p hp
    obtain ⟨_,hpr,hc,hl,hu⟩ := mem_filter.mp hp
    exact (region_mem hn).mpr ⟨hpr,hc,hl,hu.elim
      (fun h => h.trans_le (Real.rpow_le_rpow_of_exponent_le hN.le
        (by norm_num [k,yStar]))) And.right⟩
  refine Eq.trans (b := ∑ p ∈ outer N q, expanded N q f g p) ?_ (sum_subset hsub ?_)
  · unfold mass
    apply sum_congr rfl
    intro p hp
    unfold expanded weight
    by_cases ht : (p:ℝ) < (N:ℝ)^k
    · simp only [ht,ite_true,Int.cast_one]; ring
    · have hχ := (((mem_filter.mp hp).2.2.2.2).resolve_left ht).1
      simp only [ht,ite_false,signq,hχ,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
      ring
  · intro p hp he
    obtain ⟨hpr,hc,hl,hu⟩ := (region_mem hn).mp hp
    have hpN : p < N+1 := Nat.lt_succ_of_le (by
      exact_mod_cast (show (p:ℝ) ≤ N from hu.le.trans
        ((Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num [yStar] : yStar ≤ 1)).trans_eq
          (Real.rpow_one _))))
    have ht : ¬ (p:ℝ) < (N:ℝ)^k := fun h =>
      he (mem_filter.mpr ⟨mem_range.mpr hpN,hpr,hc,hl,Or.inl h⟩)
    have hχ := (quadraticChar_dichotomy (not_zero hc)).resolve_right fun h =>
      he (mem_filter.mpr ⟨mem_range.mpr hpN,hpr,hc,hl,Or.inr ⟨h,hu⟩⟩)
    simp [expanded,ht,signq,hχ]

theorem below_k {N q p : ℕ} (hn : 2 ≤ N) (hp : p ∈ region N q x₀ k) :
    modified N p ∧ (p:ℝ) < (N:ℝ)^k := by
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hc := (mem_filter.mp hp).1
  have hloc := cell_loc hN hc
  have ht := (cutoff_iff (by positivity : 0 < (N:ℝ)^k) (ends k) p).mp (cell_iff.mp hc).2.2
  exact ⟨⟨hloc.1,hloc.2.trans (by norm_num [k,c])⟩,
    ht.resolve_right (fun h => (by norm_num [ends,k,c] : ¬ends k) h.2)⟩

theorem above_k {N q p : ℕ} (hn : 2 ≤ N) (hp : p ∈ region N q k (c/2)) :
    modified N p ∧ ¬ (p:ℝ) < (N:ℝ)^k := by
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hc := (mem_filter.mp hp).1
  have hloc := cell_loc hN hc
  exact ⟨⟨(by norm_num [k,x₀] : x₀ ≤ k).trans hloc.1,hloc.2⟩,not_lt.mpr (cell_bounds hN hc).1⟩

theorem above_half {N q p : ℕ} (hn : 2 ≤ N) (hp : p ∈ region N q (c/2) yStar) :
    ¬ modified N p ∧ ¬ (p:ℝ) < (N:ℝ)^k := by
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < N := by linarith
  have hc := (mem_filter.mp hp).1
  have ht : (N:ℝ)^(c/2) < p := by
    by_contra! h
    exact (not_le.mpr (cell_iff.mp hc).2.1) ((cutoff_iff (by positivity) _ p).mpr
      (h.lt_or_eq.imp_right (fun e => ⟨e,rfl⟩)))
  have hl := Real.log_lt_log (by positivity) ht
  rw [Real.log_rpow hn₀] at hl
  exact ⟨fun hm => (not_lt.mpr hm.2) ((lt_div_iff₀ (Real.log_pos hN)).mpr hl),
    not_lt.mpr ((Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num [k,c] : k ≤ c/2)).trans ht.le)⟩

theorem mass_parts {N q : ℕ} [Fact q.Prime] (hn : 2 ≤ N) (f g : ℝ → ℝ) :
    mass N q f g =
      ((∑ p ∈ region N q x₀ k, f (exponent N p) * (1/(p:ℝ))) +
       (∑ p ∈ region N q k (c/2), f (exponent N p) * ((1-signq q p)/p))) +
       (∑ p ∈ region N q (c/2) yStar, g (exponent N p) * ((1-signq q p)/p)) := by
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  obtain ⟨h₁,d₁⟩ := clean_split hN (by norm_num [x₀,c] : x₀ < c/2)
    (by norm_num [c,yStar] : c/2 < yStar) (N*q) ends
  obtain ⟨h₂,d₂⟩ := clean_split hN (by norm_num [x₀,k] : x₀ < k)
    (by norm_num [c,k] : k < c/2) (N*q) ends
  rw [expand_mass hn]
  unfold region
  rw [h₁,sum_union d₁,h₂,sum_union d₂]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · apply sum_congr rfl
    intro p hp
    obtain ⟨hm,ht⟩ := below_k hn hp
    simp only [expanded,hm,ht,ite_true]
  · apply sum_congr rfl
    intro p hp
    obtain ⟨hm,ht⟩ := above_k hn hp
    simp only [expanded,hm,ht,ite_true,ite_false]
  · apply sum_congr rfl
    intro p hp
    obtain ⟨hm,ht⟩ := above_half hn hp
    simp only [expanded,hm,ht,ite_false]

end
end SignedDebit
