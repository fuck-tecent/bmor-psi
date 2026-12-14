import Conjectures.Erdos.Ms19PortraitGap.NoInvariant

/-!
Parameter transversality for a marked neutral cycle. Simple poles treat
multiplier 1. Double poles treat any other root of unity. The pairing
with a transported tangent gives the derivative of the multiplier.
-/

namespace Portrait
open Area
variable {K : Type} [Field K] [CharZero K] {x : ℕ → K} {n : ℕ}

def adjoint (x : ℕ → K) (u b : K) : ℕ → K
  | 0 => u
  | i+1 => transport (x i) (adjoint x u b i) b

lemma adjoint_affine (x : ℕ → K) (u b : K) (i : ℕ) :
    adjoint x u b i = adjoint x 0 b i + u / mult x i := by
  induction i with
  | zero => simp [adjoint]
  | succ i ih =>
    rw [adjoint,adjoint,ih,mult_succ]
    unfold transport
    rw [add_div,div_div,mul_comm (mult x i)]
    ring

lemma adjoint_fixed (h : mult x n ≠ 0) (he : mult x n ≠ 1) :
    ∃ u : K, adjoint x u 1 n = u := by
  let d := adjoint x 0 1 n
  refine ⟨d * mult x n / (mult x n - 1),?_⟩
  rw [adjoint_affine]
  dsimp only [d]
  have hn := sub_ne_zero.mpr he
  field_simp
  ring

lemma adjoint_pair {a v : ℕ → K} {b : K} (h : mult x n ≠ 0)
    (ha : a n = a 0) (hv : v n = v 0)
    (rule : ∀ i < n, a (i+1) = transport (x i) (a i) b)
    (tangent : ∀ i < n, v (i+1) = 2*x i*v i+1) :
    ∑ i ∈ Finset.range n, a i = b * ∑ i ∈ Finset.range n, v i / x i := by
  have aux (i : ℕ) (hi : i < n) :
      a (i+1) - b * (v i / x i) = a (i+1)*v (i+1) - a i*v i := by
    have hxi := right_ne_zero_of_mul (factors_ne h i hi)
    rw [rule i hi,tangent i hi,transport]
    field_simp
    ring
  have e := Finset.sum_congr (s₁ := Finset.range n) rfl
    (fun i hi => aux i (Finset.mem_range.mp hi))
  have f : ∑ i ∈ Finset.range n, a (i+1) = ∑ i ∈ Finset.range n, a i := by
    apply add_right_cancel (b := a 0)
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, ha]
  rw [Finset.sum_sub_distrib, f, ← Finset.mul_sum,
    Finset.sum_range_sub (fun i => a i * v i), ha,hv,sub_self,sub_eq_zero] at e
  exact e

theorem parabolic (σ : K →+* ℂ) {c : K} (hn : 0 < n)
    (hc : x n = x 0) (step : ∀ i, x (i+1) = x i^2+c)
    (inj : Set.InjOn x (Set.Iio n)) (h : mult x n = 1) : drive x n ≠ 0 := by
  intro hd
  have h0 : mult x n ≠ 0 := by rw [h]; exact one_ne_zero
  let a := adjoint x 1 0
  have ha : a n = a 0 := by
    have hz (i : ℕ) : adjoint x 0 0 i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => simp [adjoint,transport,ih]
    simp [a,adjoint_affine x 1 0 n,hz,h,show adjoint x 1 0 0 = 1 from rfl]
  have rule : ∀ i < n, a (i+1) = transport (x i) (a i) 0 := fun _ _ => rfl
  apply no_invariant σ hn hc step inj one_pos (by simpa using h) a 0 ha rule (Or.inr one_ne_zero)
  have e := adjoint_pair h0 ha (v := drive x) hd rule (fun _ _ => rfl)
  exact e.trans (zero_mul _)

theorem satellite (σ : K →+* ℂ) {c : K} (hn : 0 < n)
    (hc : x n = x 0) (step : ∀ i, x (i+1) = x i^2+c)
    (inj : Set.InjOn x (Set.Iio n))
    {q : ℕ} (hq : 0 < q) (h : mult x n ^ q = 1) (he : mult x n ≠ 1)
    (v : ℕ → K) (hv : v n = v 0) (ht : ∀ i < n, v (i+1) = 2*x i*v i+1) :
    ∑ i ∈ Finset.range n, v i / x i ≠ 0 := by
  have h0 : mult x n ≠ 0 := fun e => one_ne_zero (h.symm.trans (by rw [e,zero_pow hq.ne']))
  obtain ⟨u,hu⟩ := adjoint_fixed h0 he
  let a := adjoint x u 1
  have rule : ∀ i < n, a (i+1) = transport (x i) (a i) 1 := fun _ _ => rfl
  have ha : a n = a 0 := hu
  have hne := no_invariant σ hn hc step inj hq h a 1 ha rule (Or.inl one_ne_zero)
  rwa [adjoint_pair h0 ha hv rule ht,one_mul] at hne

end Portrait
