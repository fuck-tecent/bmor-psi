import Mathlib

namespace Multiband
open Filter Finset
open scoped Classical
noncomputable section

def ordinary (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun p => p.Prime ∧
    ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r*q

def good (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ Nat.Coprime (N-p) N ∧
    (N-p).primeFactorsList.length ≤ 2

theorem remove (N : ℕ) (hn : 0 < N) :
    (ordinary N).card ≤ (good N).card + N.primeFactors.card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  obtain ⟨_,hpr,r,q,hr,hq,_,he⟩ := mem_filter.mp hp
  by_cases hd : p ∣ N
  · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr,hd,hn.ne'⟩)
  have hrp : 0 < r := hr.elim (fun h => h.symm ▸ Nat.one_pos) Nat.Prime.pos
  have hpos := Nat.mul_pos hrp hq.pos
  refine mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hpr,
    (Nat.coprime_self_sub_left (by omega)).mpr (hpr.coprime_iff_not_dvd.mpr hd),?_⟩)
  rw [show N-p = r*q by omega]
  rcases hr with rfl|hr
  · simp [Nat.primeFactorsList_prime hq]
  rw [(Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero).length_eq,
    Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hq]
  simp

theorem log_bound {N : ℕ} (hn : 0 < N) :
    (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
  have hp : 2^N.primeFactors.card ≤ N := by
    calc
      _ = ∏ _p ∈ N.primeFactors, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
        prod_le_prod fun _ h => (Nat.mem_primeFactors.mp h).1.two_le
      _ ≤ N := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd N)
  have h := Real.log_le_log (by positivity : (0:ℝ) < 2^N.primeFactors.card)
    (show (2:ℝ)^N.primeFactors.card ≤ N by exact_mod_cast hp)
  rwa [Real.log_pow] at h

theorem negligible (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N.primeFactors.card : ℝ) ≤ ε * ((N:ℝ)/2 / Real.log N ^ 2) := by
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hu := ((isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ) < 1)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound
      (show 0 < ε * Real.log 2 / 2 by positivity)
  filter_upwards [hu,eventually_gt_atTop (1:ℕ)] with N h hn
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  simp only [Function.comp_apply,Real.rpow_one,Real.norm_eq_abs,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    abs_of_pos (by positivity : 0 < Real.log N ^ 3),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at h
  have hb := mul_le_mul_of_nonneg_right (log_bound (show 0 < N by omega)) (sq_nonneg (Real.log N))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [hb,h]

theorem from_ordinary (Θ : ℕ → ℝ) (c : ℝ)
    (hs : ∀ᶠ N : ℕ in atTop, (N:ℝ)/2 / Real.log N ^ 2 ≤ Θ N)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (c-ε)*Θ N ≤ ((ordinary N).card : ℝ)) :
    ∀ η : ℝ, 0 < η → ∃ T : ℕ, ∀ N ≥ T, Even N → (c-η)*Θ N ≤ ((good N).card : ℝ) := by
  intro η hη
  have hh := half_pos hη
  apply eventually_atTop.mp
  filter_upwards [hs,hc _ hh,negligible _ hh,eventually_gt_atTop (0:ℕ)] with N hS hC hE hN hev
  have h := remove N hN
  have h' : ((ordinary N).card : ℝ) ≤ (good N).card + (N.primeFactors.card : ℝ) := by exact_mod_cast h
  linarith only [h',hC hev,hE.trans (mul_le_mul_of_nonneg_left hS hh.le)]
end
end Multiband
