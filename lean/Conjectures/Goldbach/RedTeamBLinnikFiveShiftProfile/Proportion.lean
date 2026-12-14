import Conjectures.Goldbach.RedTeamBLinnikFiveShiftProfile.Conclusion
import Conjectures.Goldbach.RedTeamBLinnikFiveShiftProfile.Upper

/- The first moment and its dependencies are adapted from our verified
RedTeamBLinnikFiveShortFirstMoment package (ca8226796). -/

/-!
Apply Cauchy-Schwarz only on the set where the convolution exceeds
the threshold. There are at most L^5 distinct shifts, even before
making use of uniqueness of binary expansion.
-/
open Finset
open scoped Classical
namespace ShiftProfile

private theorem many {a K c n l : ℝ} (ha : 0 < a) (hK : 0 < K) (hc : 0 < c)
    (ha' : c ≤ a/2) (hk : c ≤ a^2/(4*K)) (hn : 0 < n) (hl : 0 ≤ l)
    (S : Finset ℕ) (r : ℕ → ℝ) (hs : (S.card:ℝ) ≤ l)
    (h₁ : a*n*l ≤ ∑ d ∈ S, r d) (h₂ : (∑ d ∈ S, (r d)^2) ≤ K*n^2*l) :
    c*l ≤ ((S.filter (fun d => c*n ≤ r d)).card:ℝ) := by
  rcases hl.eq_or_lt with rfl|hl'
  · simp
  let W := S.filter fun d => c*n ≤ r d
  have hw : a/2*n*l ≤ ∑ d ∈ W, r d := by
    have hweak : (∑ d ∈ S, r d) ≤ (∑ d ∈ W, r d) + (S.card:ℝ)*(c*n) := by
      rw [show (∑ d ∈ W, r d) = ∑ d ∈ S, if c*n ≤ r d then r d else 0 by
        rw [← sum_filter]]
      rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact le_add_of_nonneg_right (by positivity)
      · simpa only [zero_add] using le_of_not_ge h
    have hb : (S.card:ℝ)*(c*n) ≤ l*(a/2*n) := by gcongr
    linarith only [hweak,h₁,hb]
  have hle : (a/2*n*l)^2 ≤ (W.card:ℝ)*(K*n^2*l) := by
    calc
      _ ≤ (∑ d ∈ W, r d)^2 := pow_le_pow_left₀ (by positivity) hw 2
      _ ≤ (W.card:ℝ)*(∑ d ∈ W, (r d)^2) := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg (r i))).trans h₂)
        (Nat.cast_nonneg _)
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < K*n^2*l)
  change c*l*(K*n^2*l) ≤ (W.card:ℝ)*(K*n^2*l)
  apply le_trans _ hle
  have hb := (le_div_iff₀ (by positivity)).mp hk
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ n^2*l^2 by positivity)]

theorem profile : (by
  classical
  exact
    let w := fun p : ℕ => if p.Prime then Real.log p else 0
    let R := fun m : ℕ => ∑ k ∈ Finset.range (m+1), w k * w (m-k)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let L := Nat.log 2 n / 20
      let D := ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
      let W := D.filter (fun d => d < n ∧ c*n ≤ R (n-d))
      c*(L:ℝ)^5 ≤ (W.card:ℝ) ∧
        ((¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) →
          R n = 0 ∧ c^3*(n:ℝ)^2*(L:ℝ)^5 ≤ ∑ d ∈ W, (R (n-d) - R n)^2)) := by
  classical
  intro w R
  obtain ⟨a,ha,N,hN,h₁⟩ := Five.Line.first
  obtain ⟨K,hK,M,_,h₂⟩ := upper
  let c := min (a/2) (a^2/(4*K))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,max N M,hN.trans (le_max_left _ _),?_⟩
  intro n hn he L D W
  have hn₁ := (le_max_left N M).trans hn
  have hn₂ := (le_max_right N M).trans hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let S := D.filter fun d => d < n
  have hs : S.card ≤ L^5 := by
    calc
      _ ≤ D.card := card_filter_le _ _
      _ ≤ ((Icc 1 L).powersetCard 5).card := card_image_le
      _ = L.choose 5 := by rw [card_powersetCard]; simp
      _ ≤ _ := Nat.choose_le_pow _ _
  have hw : c*(L:ℝ)^5 ≤ (W.card:ℝ) := by
    have hz := many ha hK hc (min_le_left _ _) (min_le_right _ _) hn'
      (show (0:ℝ) ≤ (L:ℝ)^5 by positivity) S (fun d => R (n-d))
      (by exact_mod_cast hs) (h₁ n hn₁ he) (h₂ n hn₂ he)
    simpa only [S, filter_filter] using hz
  refine ⟨hw,?_⟩
  intro hbad
  have hr : R n = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    by_cases h : k.Prime
    · have h' : ¬(n-k).Prime := fun hq => hbad ⟨k,n-k,h,hq,Nat.add_sub_of_le hk'⟩
      simp [w,h']
    · simp [w,h]
  refine ⟨hr,?_⟩
  calc
    _ = c*(L:ℝ)^5 * (c*(n:ℝ))^2 := by ring
    _ ≤ (W.card:ℝ)*(c*(n:ℝ))^2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = ∑ _d ∈ W, (c*(n:ℝ))^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      rw [hr, sub_zero]
      exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hd).2.2 2

end ShiftProfile
