import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowLocalAbel

open Finset
open scoped BigOperators
noncomputable section
namespace StepWindowWeightedCDF

def delta (G : ℤ → ℂ) (n : ℤ) := G n-G (n-1)

theorem sum_delta (G : ℤ → ℂ) (s : ℤ) (K : ℕ) :
    (∑ j ∈ Finset.range K, delta G (s+(j : ℤ))) = G (s+(K : ℤ)-1)-G (s-1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, delta, Nat.cast_succ]
    have e : s+((K : ℤ)+1)-1 = s+(K : ℤ) := by ring
    rw [e]
    abel

theorem weightedCDF (T : Finset ℤ) (H : ℕ) (G a w : ℤ → ℂ) (M V E : ℝ)
    (hM : 0 ≤ M) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hw : ∀ n, ‖w n‖ ≤ M ∧ ‖w (n+1)-w n‖ ≤ V)
    (hlocal : ∀ n, w n ≠ 0 → a n = delta G n)
    (hs : ∀ s, s ∉ T → ∀ j < H, w (s+(j : ℤ)) = 0)
    (hprefix : ∀ K ≤ H,
      (∑ s ∈ T, ‖G (s+(K : ℤ)-1)-G (s-1)‖^2) ≤ E) :
    (∑' s : ℤ, ‖∑ j ∈ Finset.range H, w (s+(j : ℤ))*a (s+(j : ℤ))‖^2) ≤
      (M+(H : ℝ)*V)^2*E := by
  classical
  have hts : (∑' s : ℤ, ‖∑ j ∈ Finset.range H, w (s+(j : ℤ))*a (s+(j : ℤ))‖^2) =
      ∑ s ∈ T, ‖∑ j ∈ Finset.range H, w (s+(j : ℤ))*a (s+(j : ℤ))‖^2 := by
    refine tsum_eq_sum fun s hs' => ?_
    have hzero : (∑ j ∈ Finset.range H, w (s+(j : ℤ))*a (s+(j : ℤ))) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hs s hs' j (Finset.mem_range.mp hj),zero_mul]
    simp [hzero]
  have he (n : ℤ) : w n*a n = w n*delta G n := by
    by_cases hh : w n=0
    · simp [hh]
    · rw [hlocal n hh]
  rw [hts]
  simp_rw [he]
  have hh := StepWindowLocalAbel.transfer T 1 H (delta G) w M V E hM hV hE
    (by simpa only [Nat.cast_one] using hw)
    (fun K hK => by simpa only [Nat.cast_one,one_mul,sum_delta] using hprefix K hK)
  simpa only [Nat.cast_one,one_mul] using hh

end StepWindowWeightedCDF
end
