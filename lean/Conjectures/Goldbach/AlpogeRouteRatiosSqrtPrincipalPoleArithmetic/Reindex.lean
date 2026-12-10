import Mathlib

open Finset
namespace SqrtPole

set_option maxHeartbeats 1000000 in
theorem regroup (a V T : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d) (hV : ∀ h, 0 ≤ V h)
    (h0 : a 0 = 0)
    (hT : ∀ d > 0, HasSum (fun k : ℕ => V (2*d*(k+1))) (T d))
    (hs : Summable (fun d => a d*T d)) :
    HasSum (fun h : ℕ => if Even h then (∑ d ∈ (h/2).divisors, a d)*V h else 0)
      (∑' d : ℕ, a d*T d) := by
  classical
  let W := fun d h : ℕ => if Even h ∧ d ∈ (h/2).divisors then a d*V h else 0
  have rows (d : ℕ) : HasSum (W d) (a d*T d) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [W,h0]
    let g := fun k : ℕ => 2*d*(k+1)
    have hgd : 0 < 2*d := by omega
    have hinj : Function.Injective g := by
      intro k l he
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hgd he)
    apply (hinj.hasSum_iff (f:=W d) ?_).mp
    · apply ((hT d hd).mul_left (a d)).congr_fun
      intro k
      have he : Even (g k) := by dsimp [g]; rw [mul_assoc]; exact even_two_mul _
      have hh : g k/2 = d*(k+1) := by dsimp [g]; rw [mul_assoc]; omega
      have hm : d ∈ (g k/2).divisors := by
        rw [hh,Nat.mem_divisors]
        exact ⟨dvd_mul_right _ _,(Nat.mul_pos hd (Nat.succ_pos _)).ne'⟩
      exact if_pos (And.intro he hm)
    · intro h hn
      unfold W
      split_ifs with hh
      · exfalso
        have he : 2*(h/2) = h := Nat.mul_div_cancel' (even_iff_two_dvd.mp hh.1)
        obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors hh.2
        cases k with
        | zero => exact (Nat.mem_divisors.mp hh.2).2 (by simpa using hk)
        | succ k =>
          apply hn
          exact ⟨k,by dsimp [g]; rw [mul_assoc,← hk,he]⟩
      · rfl
  let P := Function.uncurry W
  have hwp : ∀ p, 0 ≤ P p := by
    rintro ⟨d,h⟩
    change 0 ≤ W d h
    unfold W
    split_ifs <;> first | exact mul_nonneg (ha _) (hV _) | rfl
  have hp : Summable P := (summable_prod_of_nonneg hwp).2 ⟨fun d => (rows d).summable,by
    simpa only [P,Function.uncurry_apply_pair,(rows _).tsum_eq] using hs⟩
  have cols (h : ℕ) : (∑' d : ℕ, W d h) =
      if Even h then (∑ d ∈ (h/2).divisors, a d)*V h else 0 := by
    by_cases he : Even h
    · rw [if_pos he,tsum_eq_sum (s:=(h/2).divisors),sum_mul]
      · exact sum_congr rfl fun d hd => if_pos (And.intro he hd)
      · intro d hd; exact if_neg (fun h => hd h.2)
    · simp [W,he]
  have outer := (summable_prod_of_nonneg (f:=fun p : ℕ × ℕ => W p.2 p.1)
    (fun p => hwp (p.2,p.1))).1 hp.prod_symm
  have hsum : (∑' h : ℕ, ∑' d : ℕ, W d h) = ∑' d : ℕ, a d*T d := by
    calc
      _ = ∑' d : ℕ, ∑' h : ℕ, W d h := Summable.tsum_comm (f:=W) hp
      _ = _ := tsum_congr fun d => (rows d).tsum_eq
  rw [← hsum]
  exact outer.2.hasSum.congr_fun fun h => (cols h).symm
end SqrtPole
