import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BSSelect
open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace Marker
open PrimeSimplex Debit
variable {x n d k j : ℕ}

lemma zero_mark (x n : ℕ) : Boundary.mark x 0 (fun v => v ≤ Debit.β) n = 1 := by
  rw [Boundary.mark_card,powersetCard_zero]
  rw [filter_singleton]
  norm_num [Debit.β]

lemma mid_mark (x n : ℕ) : Boundary.mark x 2 Boundary.mid n =
    Boundary.mark x 2 (fun v => v ≤ Debit.β) n - Boundary.mark x 2 (fun v => v ≤ ρ) n := by
  unfold Boundary.mark Boundary.mid
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  have hh : ρ < Debit.β := by norm_num [ρ,Debit.β,ν]
  by_cases hc : A.card = 2
  · simp only [hc,true_and]
    by_cases h : ∑ p ∈ A, t x p ≤ ρ
    · simp [h,h.trans hh.le,not_lt.mpr h]
    simp [h,lt_of_not_ge h]
  simp [hc]

def value := main 0 Debit.β - main 1 Debit.β + (main 2 Debit.β - main 2 ρ) - main 3 Debit.β

lemma clean_limit : Tendsto (fun x => (∑ n ∈ clean x, W x n)/PrimeSimplex.Z x)
    atTop (𝓝 value) := by
  have hb : 0 < Debit.β := by norm_num [Debit.β]
  have hr : 0 < ρ := by norm_num [ρ,ν]
  apply (((count_limit 0 hb).sub (count_limit 1 hb)).add
    ((count_limit 2 hb).sub (count_limit 2 hr)) |>.sub (count_limit 3 hb)).congr
  intro x
  unfold counts
  rw [← sub_div,← sub_div,←add_div,←sub_div,←sum_sub_distrib,←sum_sub_distrib,
    ←sum_add_distrib,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [Boundary.expansion,mid_mark,zero_mark]
  rfl

lemma W_bound (h : Context x n) : |W x n| ≤ 193 := by
  have hcard : (n.primeFactors.powerset.card:ℝ) ≤ 64 := by
    rw [card_powerset]
    exact_mod_cast (show 2^n.primeFactors.card ≤ 64 from
      Nat.pow_le_pow_right (by norm_num : 0 < 2) (support h).2)
  have h₁ := abs_le.mp ((Boundary.mark_upper x 1 Boundary.low n).trans hcard)
  have h₂ := abs_le.mp ((Boundary.mark_upper x 2 Boundary.mid n).trans hcard)
  have h₃ := abs_le.mp ((Boundary.mark_upper x 3 Boundary.low n).trans hcard)
  rw [abs_le,Boundary.expansion]
  constructor <;> linarith

def repeated (x : ℕ) := (rough x).filter fun n => ¬ Squarefree n

lemma repeat_count (hx : Boundary.Good x) (hc : ∀ n ∈ rough x, Context x n) :
    ((repeated x).card:ℝ) ≤ 2*x/(x:ℝ)^Boundary.η := by
  let z := ⌊(x:ℝ)^Boundary.η⌋₊
  have hz : (x:ℝ)^Boundary.η ≤ 2*z := by
    have h : (x:ℝ)^Boundary.η < z+ (1:ℝ) := Nat.lt_floor_add_one _
    linarith [hx.hη]
  have hz' : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by linarith [hx.hη])
  have hs : repeated x ⊆ hit x z := by
    intro n hn
    obtain ⟨h,he⟩ := mem_filter.mp hn
    obtain ⟨p,hp,hpd⟩ := not_forall.mp (mt Nat.squarefree_iff_prime_squarefree.mpr he) |>.imp
      (fun p ht => by simpa only [not_imp,not_not] using ht)
    have hv := hc n h
    have h₁ := hv.hn
    have h₂ := (mem_Ioc.mp (mem_filter.mp h).1).2
    have hd := dvd_of_mul_right_dvd hpd
    have hpp := Nat.le_of_dvd (by omega : 0 < n) hd
    have h₃ := Boundary.t_large hx hp (hv.floor _ (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    have h₄ : z < p := Nat.floor_lt (by positivity) |>.mpr (by linarith)
    refine mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    refine mem_image.mpr ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    rwa [Nat.sub_add_cancel hp.one_le,Nat.sub_add_cancel (by omega : 1≤n),sq]
  have ht := (Nat.cast_le.mpr (card_le_card hs)).trans (hit_count hz' x)
  have h₀ := hx.hx
  apply ht.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) x)]

end Marker
end
