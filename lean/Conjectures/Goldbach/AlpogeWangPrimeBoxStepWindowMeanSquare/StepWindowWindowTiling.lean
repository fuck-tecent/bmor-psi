import Mathlib

open Finset
open scoped BigOperators
noncomputable section
namespace StepWindowWindowTiling

def window (a : ℤ →₀ ℂ) (d h : ℕ) (s : ℤ) : ℂ :=
  ∑ j ∈ Finset.range h, a (s+(d : ℤ)*(j : ℤ))

def energy (a : ℤ →₀ ℂ) (d h : ℕ) : ℝ :=
  ∑' s : ℤ, ‖window a d h s‖^2

theorem summable_window (a : ℤ →₀ ℂ) (d h : ℕ) :
    Summable (fun s : ℤ => ‖window a d h s‖^2) := by
  apply summable_of_ne_finset_zero (s := a.support.biUnion (fun n =>
    (Finset.range h).image (fun j : ℕ => n-(d : ℤ)*(j : ℤ))))
  intro s hs
  have hz : window a d h s = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    apply Finsupp.notMem_support_iff.mp
    intro hn
    exact hs (Finset.mem_biUnion.mpr ⟨_,hn,Finset.mem_image.mpr ⟨j,hj,by abel⟩⟩)
  simp [hz]

theorem energy_nonneg (a : ℤ →₀ ℂ) (d h : ℕ) : 0 ≤ energy a d h :=
  tsum_nonneg fun _ => sq_nonneg _

theorem energy_zero (a : ℤ →₀ ℂ) (d : ℕ) : energy a d 0 = 0 := by
  simp [energy,window]

theorem energy_add_le (a : ℤ →₀ ℂ) (d h k : ℕ) :
    energy a d (h+k) ≤ 2*(energy a d h+energy a d k) := by
  have hw (s : ℤ) : window a d (h+k) s = window a d h s +
      window a d k (s+(d : ℤ)*(h : ℤ)) := by
    rw [window,Finset.sum_range_add]
    change _+_ = _+_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring
  let F (s : ℤ) := ‖window a d h s‖^2
  let G (s : ℤ) := ‖window a d k s‖^2
  let c : ℤ := (d : ℤ)*(h : ℤ)
  have hF : Summable F := summable_window a d h
  have hG : Summable G := summable_window a d k
  have hG' : Summable (fun s => G (s+c)) := (Equiv.addRight c).summable_iff.mpr hG
  have hZ : (∑' s : ℤ, G (s+c)) = ∑' s : ℤ, G s := (Equiv.addRight c).tsum_eq G
  have hpt (s : ℤ) : ‖window a d (h+k) s‖^2 ≤ 2*(F s + G (s+c)) := by
    rw [hw]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    dsimp only [F,G,c]
    nlinarith only [sq_nonneg (‖window a d h s‖-‖window a d k (s+(d : ℤ)*(h : ℤ))‖)]
  dsimp only [energy]
  calc
    _ ≤ ∑' s : ℤ, 2*(F s + G (s+c)) :=
      (summable_window a d (h+k)).tsum_le_tsum hpt ((hF.add hG').mul_left 2)
    _ = _ := by rw [tsum_mul_left, hF.tsum_add hG', hZ]

theorem tile (a : ℤ →₀ ℂ) (d K : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hh : ∀ h ≤ K, energy a d h ≤ E) :
    ∀ m h : ℕ, h ≤ m*K → energy a d h ≤ (4 : ℝ)^m*E := by
  intro m
  induction m with
  | zero =>
    intro h he
    have hz : h=0 := by omega
    rw [hz,energy_zero]
    simpa
  | succ m ih =>
    intro h he
    by_cases hv : h ≤ K
    · refine (hh h hv).trans ?_
      exact le_mul_of_one_le_left hE (one_le_pow₀ (by norm_num))
    · have hn : K ≤ h := (lt_of_not_ge hv).le
      have hh' : h-K ≤ m*K := by rw [Nat.succ_mul] at he; omega
      calc
        _ = energy a d (K+(h-K)) := by rw [Nat.add_sub_of_le hn]
        _ ≤ 2*(energy a d K+energy a d (h-K)) := energy_add_le a d K _
        _ ≤ 2*(E+(4 : ℝ)^m*E) := by gcongr; exact hh _ le_rfl; exact ih _ hh'
        _ ≤ _ := by
          have hp : (1 : ℝ) ≤ (4 : ℝ)^m := one_le_pow₀ (by norm_num)
          rw [pow_succ]
          nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hE]

end StepWindowWindowTiling
end
