import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrFourier

open Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
open Finset

namespace Tr

private theorem sm_ch {M k : ℕ} [NeZero M] (r : ZMod M) (h : ℤ)
    (e : (k : ZMod M)*r = (h : ZMod M)) (i : ℕ) :
    ‖ch r (i : ZMod M) - ch r ((k+i : ℕ) : ZMod M)‖ ≤
      2*Real.pi*(h.natAbs:ℝ)/(M:ℝ) := by
  have hx : ch r ((k+i : ℕ) : ZMod M) =
      ZMod.stdAddChar ((-h : ℤ) : ZMod M) * ch r (i : ZMod M) := by
    unfold ch
    rw [← AddChar.map_add_eq_mul, Nat.cast_add, mul_add, neg_add, mul_comm r (k : ZMod M),
      e, Int.cast_neg]
  rw [norm_sub_rev, hx, ← sub_one_mul, norm_mul, cn, mul_one, ZMod.stdAddChar_coe]
  let x := 2*Real.pi*(-(h:ℝ))/(M:ℝ)
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((-h : ℤ) : ℂ) / (M : ℂ) =
      Complex.I * (x : ℂ) := by
    dsimp [x]
    push_cast
    ring
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  dsimp [x]
  rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)), ← Int.cast_abs, ← Int.natCast_natAbs]
  rw [Int.cast_natCast]

private theorem sm_split (M k : ℕ) (hk : 0 < k) (hkM : k ≤ M)
    (f : ℕ → ℝ) (w : ℕ → ℂ) :
    let U := fun n => ∑ i ∈ (range (n+1)).filter (fun i => i % k = n % k), f i
    (∑ i ∈ range M, (f i : ℂ)*w i) =
      (∑ i ∈ range (M-k), (U i : ℂ)*(w i-w (k+i))) +
        ∑ i ∈ range k, (U (M-k+i) : ℂ)*w (M-k+i) := by
  intro U
  let V := fun n => ∑ i ∈ (range n).filter (fun i => i % k = n % k), f i
  have hf (n : ℕ) : (f n : ℂ) = (U n : ℂ) - (V n : ℂ) := by
    have hu : U n = V n + f n := by
      dsimp [U,V]
      rw [range_add_one, filter_insert, ite_eq_left rfl, sum_insert]
      · rw [add_comm]
      · simp
    rw [hu, Complex.ofReal_add]
    ring
  have hv (n : ℕ) (hn : n < k) : V n = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨hi, heq⟩ := mem_filter.mp hi
    have hlt := mem_range.mp hi
    rw [Nat.mod_eq_of_lt (hlt.trans hn), Nat.mod_eq_of_lt hn] at heq
    exact (hlt.ne heq).elim
  have hshift (n : ℕ) : V (k+n) = U n := by
    dsimp [U,V]
    rw [Nat.add_mod_left]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi,heq⟩
      refine ⟨?_,heq⟩
      by_contra! hh
      have hdiv := Nat.ModEq.dvd' (show Nat.ModEq k n i from heq.symm)
      have := Nat.le_of_dvd (by omega : 0 < i-n) hdiv
      omega
    · omega
  have hvsum : (∑ i ∈ range M, (V i : ℂ)*w i) =
      ∑ i ∈ range (M-k), (U i : ℂ)*w (k+i) := by
    have hs := sum_range_add (fun i => (V i : ℂ)*w i) k (M-k)
    rw [Nat.add_sub_of_le hkM] at hs
    rw [hs, sum_eq_zero (s:=range k) (fun i hi => by rw [hv i (mem_range.mp hi)]; simp),
      zero_add]
    simp only [hshift]
  have husum := sum_range_add (fun i => (U i : ℂ)*w i) (M-k) k
  rw [Nat.sub_add_cancel hkM] at husum
  simp only [hf, sub_mul, mul_sub, sum_sub_distrib]
  rw [hvsum, husum]
  abel

theorem sum_bound {M k : ℕ} [NeZero M] (hk : 0 < k) (hkM : k ≤ M) (r : ZMod M)
    (h : ℤ) (e : (k : ZMod M)*r = (h : ZMod M)) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n : ℕ, n ≤ M → ∀ j : ℕ, j < k →
      |∑ i ∈ (Finset.range n).filter (fun i => i % k = j), f i| ≤ B) :
    ‖∑ i ∈ Finset.range M, (f i : ℂ) * ch r (i : ZMod M)‖ ≤
      B * ((k:ℝ) + 2*Real.pi*(h.natAbs:ℝ)) := by
  let U := fun n => ∑ i ∈ (range (n+1)).filter (fun i => i % k = n % k), f i
  have hU (n : ℕ) (hn : n < M) : ‖(U n : ℂ)‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hu (n+1) hn (n % k) (Nat.mod_lt _ hk)
  let T := 2*Real.pi*(h.natAbs:ℝ)
  have hT : 0 ≤ T := by unfold T; positivity
  have hM : (0 : ℝ) < M := by exact_mod_cast (hk.trans_le hkM)
  rw [sm_split M k hk hkM f (fun i => ch r (i : ZMod M))]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (∑ _i ∈ range (M-k), B*(T/(M:ℝ))) + ∑ _i ∈ range k, B := by
      refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum ?_))
        ((norm_sum_le _ _).trans (sum_le_sum ?_))
      · intro i hi
        have hi' := mem_range.mp hi
        rw [norm_mul]
        exact mul_le_mul (hU i (by omega)) (sm_ch r h e i) (norm_nonneg _) hB
      · intro i hi
        have hi' := mem_range.mp hi
        rw [norm_mul, cn, mul_one]
        exact hU _ (by omega)
    _ ≤ (M:ℝ)*(B*(T/(M:ℝ))) + (k:ℝ)*B := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      gcongr
      exact Nat.sub_le _ _
    _ = B * ((k:ℝ) + 2*Real.pi*(h.natAbs:ℝ)) := by
      unfold T
      field_simp
      ring

end Tr
