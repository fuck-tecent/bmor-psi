import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part047

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
open scoped ComplexConjugate ContDiff
noncomputable section

set_option maxHeartbeats 800000 in
def physicalJetBound {τ : ℝ} (g : WinTest τ (8*τ)) (N : ℕ) (W : ℝ) : Prop :=
  ∀ j ≤ N, ∀ t ∈ Icc (1:ℝ) 8, ‖iteratedDeriv j (intrinsicWeight g) t‖ ≤ W

set_option maxHeartbeats 800000 in
def logJetBound {τ : ℝ} (g : WinTest τ (8*τ)) (M : ℝ) : Prop :=
  ∀ u ∈ Icc (Real.log τ) (Real.log (8*τ)), ∀ j ≤ 6, ‖iteratedDeriv j g.profile u‖ ≤ M

set_option maxHeartbeats 800000 in
/-- The constant is independent of the test. This version applies equally
to an entire family of mixed differences with measured derivative bounds. -/
theorem explicit_window_sieve {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ} (hτ : 0 < τ) (g : WinTest τ (8*τ))
      (v P Q W M₀ : ℝ) (N : ℕ) (J M : Finset ℤ)
      (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0),
      8*τ ≤ 1/100 → 2 ≤ N → physicalJetBound g N W → logJetBound g M₀ →
      0 < P → 0 < Q → 1 ≤ |v*τ| → Real.sqrt (2/τ) ≤ |v*τ|^(N-1) →
      (∀ n ∈ J, (n.natAbs:ℝ) ≤ 2*P) → (∀ m ∈ M, (m.natAbs:ℝ) ≤ 2*Q) →
      let Y := 8*|v*τ|
      ‖∑ m ∈ M.attach, conj (d m) * ∑ n ∈ J.attach, c n *
        modulatedSignedSum hτ g v n m (hJ n n.2).ne' (hM m m.2).ne‖ ≤
      (windowConstant W M₀*(2+Real.log (2/τ))/Y)*
        Real.sqrt (C*(Y^2+Q)*((Q+1)*Y)^ε * ∑ m ∈ M, ‖d m‖^2) *
        Real.sqrt (C*(Y^2+P)*((P+1)*Y)^ε * ∑ n ∈ J, ‖c n‖^2) := by
  obtain ⟨C,hC,H⟩ := geometric_bound_of_multiplier he he'
  refine ⟨C,hC,?_⟩
  intro τ hτ g v P Q W M₀ N J M c d hJ hM hcut hN hW hM₀ hP hQ hz hab hj hm
  let Y := 8*|v*τ|
  have hY : 1 ≤ Y := by dsimp [Y]; linarith
  have hY0 : 0 < Y := by linarith
  have hW0 := (norm_nonneg _).trans (hW 0 (Nat.zero_le N) 1 (by norm_num))
  have hM0 := (norm_nonneg _).trans (hM₀ (Real.log τ)
      (left_mem_Icc.mpr (Real.log_le_log hτ (by linarith))) 0 (by decide))
  have hD := windowConstant_nonneg hW0 hM0
  have hlog : 0 ≤ Real.log (2/τ) := Real.log_nonneg ((le_div_iff₀ hτ).mpr (by linarith))
  have hB : 0 ≤ windowConstant W M₀*(2+Real.log (2/τ))/Y := by positivity
  apply H hτ g v P Q Y _ J M c d hJ hM hP hQ hY hB hj hm
  intro r hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (absorb_window_budget hτ hcut hz hW0 hM0 (by omega) hab) hY0.le) (rho_nonneg hY0.le r))
  have hs := intrinsicWeight_smooth hτ g
  apply uniform_physical_multiplier hτ hcut hz g N hN (fun j => iteratedDeriv j (intrinsicWeight g))
  · funext t; simp [intrinsicWeight]
  · simpa using hs.continuous
  · intro j hj t _
    rw [iteratedDeriv_succ]
    exact (hs.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) t).hasDerivAt
  · intro j _; exact (hs.continuous_iteratedDeriv j (mod_cast le_top)).continuousOn
  · intro j _; exact intrinsicWeight_jets_boundary hτ g j
  · exact hW
  · exact hM₀
  · exact hr
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK Erdos287.KuznetsovRadial
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 1000000 in
def mixedStep (F : ℕ → ℕ → ℝ → ℂ) (a b : ℕ) (t : ℝ) :=
  (F (a+1) (b+1) t - F a (b+1) t) - (F (a+1) b t - F a b t)

set_option maxHeartbeats 1000000 in
lemma delta_range (f : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i+1)-f i) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

set_option maxHeartbeats 1000000 in
lemma double_delta_range (F : ℕ → ℕ → ℝ → ℂ) (n m : ℕ) (t : ℝ) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range m, mixedStep F a b t =
       (F n m t-F 0 m t)-(F n 0 t-F 0 0 t) := by
  have h (a : ℕ) : ∑ b ∈ Finset.range m, mixedStep F a b t =
      (F (a+1) m t-F a m t)-(F (a+1) 0 t-F a 0 t) :=
    delta_range (fun b => F (a+1) b t-F a b t) m
  simp_rw [h]
  rw [Finset.sum_sub_distrib,delta_range (fun a => F a m t),delta_range (fun a => F a 0 t)]

set_option maxHeartbeats 1000000 in
lemma masked_range (f : ℕ → ℂ) {n N : ℕ} (hn : n ≤ N) :
    ∑ a ∈ Finset.range N, (if a < n then f a else 0) = ∑ a ∈ Finset.range n, f a := by
  rw [← Finset.sum_filter]
  congr 1
  ext a; simp only [Finset.mem_filter,Finset.mem_range]; omega

set_option maxHeartbeats 1000000 in
lemma reconstruct_mixed_grid (F : ℕ → ℕ → ℝ → ℂ)
    (h₁ : ∀ m t, F 0 m t = 0) (h₂ : ∀ n t, F n 0 t = 0)
    {n m N M : ℕ} (hn : n ≤ N) (hm : m ≤ M) (t : ℝ) :
    F n m t = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range M,
      if a < n ∧ b < m then mixedStep F a b t else 0 := by
  have hh (a : ℕ) : (∑ b ∈ Finset.range M, if a < n ∧ b < m then mixedStep F a b t else 0) =
      if a < n then ∑ b ∈ Finset.range m, mixedStep F a b t else 0 := by
    by_cases ha : a < n
    · simpa only [ha,true_and,if_true] using masked_range (fun b => mixedStep F a b t) hm
    · simp [ha]
  simp_rw [hh]
  rw [masked_range _ hn,double_delta_range,h₁,h₂,h₁]; ring

set_option maxHeartbeats 1000000 in
/-- The exact modulus sum for an arbitrary physical weight. -/
def rawPhysicalSum {a : ℝ} (ha : 0 < a) (v : ℝ) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (f : ℝ → ℂ) : ℂ :=
  ∑ q ∈ ordinaryPhysicalModuli 1 hn hm ha, conj (signedKl q.val m n) *
    ((1/(q.val:ℝ):ℝ) • (Complex.exp (Complex.I*v*ordinaryPhysicalArgument n m q)*f (ordinaryPhysicalArgument n m q)))

set_option maxHeartbeats 1000000 in
lemma rawPhysicalSum_sum {ι : Type*} {a : ℝ} (ha : 0 < a) (v : ℝ) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0)
    (S : Finset ι) (f : ι → ℝ → ℂ) :
    rawPhysicalSum ha v n m hn hm (fun t => ∑ i ∈ S, f i t) =
    ∑ i ∈ S, rawPhysicalSum ha v n m hn hm (f i) := by
  unfold rawPhysicalSum
  simp only [Finset.mul_sum,Finset.smul_sum]
  rw [Finset.sum_comm]

@[simp] lemma rawPhysicalSum_zero {a : ℝ} (ha : 0 < a) (v : ℝ) (n m : ℤ) (hn : n ≠ 0) (hm : m ≠ 0) :
    rawPhysicalSum ha v n m hn hm (fun _ => 0) = 0 := by simp [rawPhysicalSum]
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Set Complex BlueMod.FI BlueMod.CRK
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 1300000 in
def aboveIndex (a : ℕ) (c : ℤ → ℂ) (n : ℤ) := if a < n.natAbs then c n else 0

set_option maxHeartbeats 1300000 in
def jointModulatedSum {τ : ℝ} (hτ : 0 < τ) (v : ℝ) (J M : Finset ℤ)
    (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0)
    (F : ℕ → ℕ → ℝ → ℂ) :=
  ∑ m ∈ M.attach, conj (d m)*∑ n ∈ J.attach, c n*
    rawPhysicalSum hτ v n m (hJ n n.2).ne' (hM m m.2).ne (F n.val.natAbs m.val.natAbs)

set_option maxHeartbeats 1300000 in
lemma mask_energy_le (a : ℕ) (c : ℤ → ℂ) (J : Finset ℤ) :
    ∑ n ∈ J, ‖aboveIndex a c n‖^2 ≤ ∑ n ∈ J, ‖c n‖^2 := by
  apply Finset.sum_le_sum
  intro n _
  by_cases h : a < n.natAbs <;> simp [aboveIndex,h,sq_nonneg]

set_option maxHeartbeats 1300000 in
theorem jointModulatedSum_decompose {τ : ℝ} (hτ : 0 < τ) (v : ℝ) (J M : Finset ℤ)
    (c d : ℤ → ℂ) (hJ : ∀ n ∈ J, 0 < n) (hM : ∀ m ∈ M, m < 0)
    (F : ℕ → ℕ → ℝ → ℂ) (h₁ : ∀ m t, F 0 m t = 0) (h₂ : ∀ n t, F n 0 t = 0)
    (A B : ℕ) (hA : ∀ n ∈ J, n.natAbs ≤ A) (hB : ∀ m ∈ M, m.natAbs ≤ B)
    (g : ℕ → ℕ → WinTest τ (8*τ))
    (hg : ∀ a < A, ∀ b < B, (g a b).physical = mixedStep F a b) :
    jointModulatedSum hτ v J M c d hJ hM F =
    ∑ a ∈ Finset.range A,∑ b ∈ Finset.range B,
      ∑ m ∈ M.attach, conj (aboveIndex b d m)*∑ n ∈ J.attach, aboveIndex a c n*
        modulatedSignedSum hτ (g a b) v n m (hJ n n.2).ne' (hM m m.2).ne := by
  classical
  let X := M.attach ×ˢ J.attach
  let Y := Finset.range A ×ˢ Finset.range B
  let G (x : ↥M × ↥J) (y : ℕ × ℕ) :=
    conj (aboveIndex y.2 d x.1)*(aboveIndex y.1 c x.2*
      modulatedSignedSum hτ (g y.1 y.2) v x.2 x.1 (hJ _ x.2.2).ne' (hM _ x.1.2).ne)
  have expand (m : ↥M) (n : ↥J) :
      conj (d m)*(c n*rawPhysicalSum hτ v n m (hJ _ n.2).ne' (hM _ m.2).ne (F n.val.natAbs m.val.natAbs)) =
      ∑ y ∈ Y, G (m,n) y := by
    have he : F n.val.natAbs m.val.natAbs = fun t => ∑ y ∈ Y,
        (if y.1 < n.val.natAbs ∧ y.2 < m.val.natAbs then mixedStep F y.1 y.2 t else 0) := by
      funext t; dsimp [Y]; rw [Finset.sum_product]
      exact reconstruct_mixed_grid F h₁ h₂ (hA _ n.2) (hB _ m.2) t
    rw [he,rawPhysicalSum_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    have hidx := Finset.mem_product.mp hy
    have htest := hg y.1 (Finset.mem_range.mp hidx.1) y.2 (Finset.mem_range.mp hidx.2)
    by_cases hn : y.1 < n.val.natAbs <;> by_cases hm : y.2 < m.val.natAbs
    · simp only [hn,hm,and_self,if_true,← htest,G,aboveIndex]; rfl
    · simp [G,aboveIndex,hm]
    · simp [G,aboveIndex,hn]
    · simp [G,aboveIndex,hn]
  calc _ = ∑ x ∈ X, ∑ y ∈ Y,G x y := by
            unfold jointModulatedSum
            dsimp only [X]; rw [Finset.sum_product]
            simp_rw [Finset.mul_sum,expand]
       _ = ∑ y ∈ Y, ∑ x ∈ X,G x y := Finset.sum_comm
       _ = _ := by
            dsimp only [X,Y]; rw [Finset.sum_product]
            simp only [Finset.sum_product,Finset.mul_sum,G]
end
end DiAdditiveResearch.Signed
end
