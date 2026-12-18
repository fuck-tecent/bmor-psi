import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogCutoffPolynomial
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPeriodBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootCellPrimeComparison

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingCutoffPolynomials.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def MovingSlotData.nodeCutoffPolynomials {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → Polynomial ℝ → Polynomial ℝ → List (ℕ × Polynomial ℝ)
  | _, .leaf _ _, _, _ => []
  | n + 1, .node s CL CR u left right, L, R =>
      let P := (MovingSlotData.step s CL CR u left right false).pivotPolynomial value L R
      (n + 1, P) :: (left.nodeCutoffPolynomials value P L ++ right.nodeCutoffPolynomials value P R)

noncomputable def movingRealNodeCutoff {σ : Type*} (value : σ → ℕ) (φ : ℝ → ℝ) (G : ℕ → ℝ) :
    {n : ℕ} → MovingSlotData σ n → ℝ → ℝ → ℂ
  | _, .leaf _ _, _, _ => 1
  | n + 1, .node s CL CR u left right, L, R =>
      let p := (MovingSlotData.step s CL CR u left right false).realPivot value L R
      (positiveLogCutoff φ (G (n + 1)) p : ℂ) *
        movingRealNodeCutoff value φ G left p L * movingRealNodeCutoff value φ G right p R

theorem MovingSlotData.nodeCutoffPolynomials_length {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) :
    (T.nodeCutoffPolynomials value L R).length = 2 ^ n - 1 := by
  induction T generalizing L R with
  | leaf => rfl
  | @node n s CL CR u left right ihL ihR =>
    simp only [nodeCutoffPolynomials, List.length_cons, List.length_append, ihL, ihR, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

theorem MovingSlotData.nodeCutoffPolynomials_degree {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (d : ℕ)
    (hL : L.natDegree ≤ d) (hR : R.natDegree ≤ d) :
    ∀ f ∈ T.nodeCutoffPolynomials value L R, f.2.natDegree ≤ d := by
  induction T generalizing L R with
  | leaf => simp [nodeCutoffPolynomials]
  | node s CL CR u left right ihL ihR =>
    have hp := (MovingSlotData.step s CL CR u left right false).pivotPolynomial_degree value L R d hL hR
    intro f hf
    rcases List.mem_cons.mp hf with h | h
    · subst f; exact hp
    · exact (List.mem_append.mp h).elim (ihL _ _ hp hL f) (ihR _ _ hp hR f)

theorem MovingSlotData.nodeCutoffPolynomials_value {σ : Type*} (value : σ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (z : ℝ) :
    ((T.nodeCutoffPolynomials value L R).map
      (fun f => (positiveLogCutoff φ (G f.1) (f.2.eval z) : ℂ))).prod =
      movingRealNodeCutoff value φ G T (L.eval z) (R.eval z) := by
  induction T generalizing L R with
  | leaf => rfl
  | node s CL CR u left right ihL ihR =>
    simp only [nodeCutoffPolynomials, List.map_cons, List.map_append, List.prod_cons,
      List.prod_append, ihL, ihR, MovingSlotReversal.pivotPolynomial_eval, movingRealNodeCutoff]
    ring

noncomputable def movingNodeCutoffFactors {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    Fin (T.nodeCutoffPolynomials value L R).length → ClippedPolynomialFactor := fun i =>
  let f := (T.nodeCutoffPolynomials value L R)[i]
  logCutoffPolynomialFactor f.2 φ (G f.1) B D hB hD hφ hlip

theorem movingNodeCutoffFactors_value {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (z : ℝ) :
    smoothPolynomialWeight (movingNodeCutoffFactors value T L R φ G B D hB hD hφ hlip) z =
      movingRealNodeCutoff value φ G T (L.eval z) (R.eval z) := by
  unfold smoothPolynomialWeight
  simp only [movingNodeCutoffFactors, logCutoffPolynomialFactor_value _ _ _ _ _ _ _ hφ hlip hout]
  rw [← T.nodeCutoffPolynomials_value value φ G L R z]
  exact (Fin.prod_ofFn _).symm.trans (congrArg List.prod
    (List.ofFn_getElem_eq_map (T.nodeCutoffPolynomials value L R)
      (fun f => (positiveLogCutoff φ (G f.1) (f.2.eval z) : ℂ))))

theorem movingNodeCutoffFactors_budget {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    smoothPolynomialBudget (movingNodeCutoffFactors value T L R φ G B D hB hD hφ hlip) =
      (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1) := by
  unfold smoothPolynomialBudget
  simp only [movingNodeCutoffFactors, logCutoffPolynomialFactor_budget, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, T.nodeCutoffPolynomials_length]


theorem movingNodeCutoffFactors_no_derivative_roots {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ)
    (hL : L.natDegree ≤ 1) (hR : R.natDegree ≤ 1) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (i : Fin (T.nodeCutoffPolynomials value L R).length) :
    ((movingNodeCutoffFactors value T L R φ G B D hB hD hφ hlip i).polynomial.derivative).roots = 0 := by
  have hp := T.nodeCutoffPolynomials_degree value L R 1 hL hR _ (List.getElem_mem i.isLt)
  change (T.nodeCutoffPolynomials value L R)[i].2.natDegree ≤ 1 at hp
  have hd := Polynomial.natDegree_derivative_le (T.nodeCutoffPolynomials value L R)[i].2
  have hc := Polynomial.card_roots' ((T.nodeCutoffPolynomials value L R)[i].2.derivative)
  apply Multiset.card_eq_zero.mp
  change ((T.nodeCutoffPolynomials value L R)[i].2.derivative).roots.card = 0
  omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingNodeCutoffFactor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def movingNaturalNodeCutoff {σ : Type*} (value : σ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) : {n : ℕ} → MovingSlotData σ n → ℕ → ℕ → ℂ
  | _, .leaf _ _, _, _ => 1
  | n + 1, .node s CL CR u left right, L, R =>
      let p := (MovingSlotData.step s CL CR u left right false).naturalPivot value L R
      (positiveLogCutoff φ (G (n + 1)) p : ℂ) *
        movingNaturalNodeCutoff value φ G left p L * movingNaturalNodeCutoff value φ G right p R

theorem movingNaturalNodeCutoff_star {σ : Type*} (value : σ → ℕ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) {n : ℕ} (T : MovingSlotData σ n) (L R : ℕ) :
    star (movingNaturalNodeCutoff value φ G T L R) = movingNaturalNodeCutoff value φ G T L R := by
  have hstar (a : ℝ) : star (a : ℂ) = (a : ℂ) := by simp
  induction T generalizing L R with
  | leaf => simp only [movingNaturalNodeCutoff, star_one]
  | node s CL CR u left right ihL ihR =>
    simp only [movingNaturalNodeCutoff, star_mul, hstar, ihL, ihR]
    ring

noncomputable def movingPhiExtra {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (x : MovingSlotState σ) (s v w : ℤ) : ℝ :=
  extra x s v w * positiveLogCutoff φ (G x.depth)
    ((historyPivot (movingSlotSystem value childBound pivotBound) x s v w / x.compensation value : ℕ) : ℝ)


theorem movingSlotWeight_node_cutoff {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t) (L R : ℕ) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound (movingPhiExtra value childBound pivotBound extra φ G))
        n ⟨n, T, L, R⟩ t =
      recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, L, R⟩ t *
          movingNaturalNodeCutoff value φ G T L R := by
  let sys := movingSlotSystem value childBound pivotBound
  let cut := movingSlotCutoff value childBound pivotBound extra
  let cutφ := movingSlotCutoff value childBound pivotBound (movingPhiExtra value childBound pivotBound extra φ G)
  induction T generalizing L R with
  | leaf s regular => simp only [recursiveTransferWeight, movingNaturalNodeCutoff, mul_one]
  | @node n s CL CR u left right ihL ihR =>
    let x : MovingSlotState σ := ⟨n + 1, .node s CL CR u left right, L, R⟩
    let p := (MovingSlotData.step s CL CR u left right false).naturalPivot value L R
    have hp : historyPivot sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) /
        MovingSlotReversal.naturalProduct value u = p := by
      simp only [historyPivot, sys, movingSlotSystem, MovingSlotState.leftProduct,
        MovingSlotState.rightProduct, x, ← hT.1, ← hT.2.1.root, ← hT.2.2.root,
        p, MovingSlotReversal.naturalPivot, MovingSlotData.step, movingGiantPivot, Nat.mul_one]
    have hc : (cutφ x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) : ℂ) =
        (cut x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) : ℂ) *
          (positiveLogCutoff φ (G (n + 1)) p : ℂ) := by
      dsimp only [cutφ, cut, movingSlotCutoff, movingPhiExtra]
      split_ifs <;> simp only [Complex.ofReal_mul, Complex.ofReal_zero, zero_mul]
      congr 2
      change positiveLogCutoff φ (G (n + 1)) ((historyPivot sys x t.1 _ _ / MovingSlotReversal.naturalProduct value u : ℕ) : ℝ) = _
      rw [hp]
    change recursiveTransferWeight sys F cutφ (n + 1) x t = _
    simp only [recursiveTransferWeight]
    split_ifs
    · change (cutφ x t.1 _ _ : ℂ) *
          recursiveTransferWeight sys F cutφ n ⟨n, left, _, L⟩ t.2.1 *
          star (recursiveTransferWeight sys F cutφ n ⟨n, right, _, R⟩ t.2.2) =
        ((cut x t.1 _ _ : ℂ) * recursiveTransferWeight sys F cut n ⟨n, left, _, L⟩ t.2.1 *
          star (recursiveTransferWeight sys F cut n ⟨n, right, _, R⟩ t.2.2)) * _
      rw [hp, hc, ihL t.2.1 hT.2.1 p L, ihR t.2.2 hT.2.2 p R]
      simp only [star_mul, movingNaturalNodeCutoff_star]
      change _ = _ * ((positiveLogCutoff φ (G (n + 1)) p : ℂ) *
        movingNaturalNodeCutoff value φ G left p L * movingNaturalNodeCutoff value φ G right p R)
      ring
    · exact (zero_mul _).symm

theorem movingNaturalNodeCutoff_eq_real {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (φ : ℝ → ℝ) (G : ℕ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0))
    (L R : ℕ) (hI : T.Integral value L R) :
    movingNaturalNodeCutoff value φ G T L R = movingRealNodeCutoff value φ G T L R := by
  induction T generalizing L R with
  | leaf => rfl
  | node s CL CR u left right ihL ihR =>
    have hp := (MovingSlotData.step s CL CR u left right false).realPivot_eq value L R hf.1
      (MovingSlotReversal.naturalProduct_ne_zero value hvalue u) hI.1
    simp only [movingNaturalNodeCutoff, movingRealNodeCutoff, hp,
      ihL hf.2.1 _ _ hI.2.1, ihR hf.2.2 _ _ hI.2.2]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFourierBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped SchwartzMap


theorem movingFourierVariationBudget_exp (ψ : 𝓢(ℝ, ℂ)) (n : ℕ)
    (A lo hi : ℝ) (hA : 0 ≤ A) (hhi : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 0 ≤ m →
      movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n ≤ Real.exp (C * (m + 1)) := by
  let B := SchwartzMap.seminorm ℝ 0 0 ψ
  let D := SchwartzMap.seminorm ℝ 0 1 ψ
  let W := hi - lo
  let K := 2 * B + B * W + D * W
  let r : ℝ := (2 ^ n : ℕ)
  have hB : 0 ≤ B := (norm_nonneg (ψ 0)).trans (ψ.norm_le_seminorm ℝ 0)
  have hD : 0 ≤ D := schwartz_profile_lip_nonneg ψ
  have hW : 0 ≤ W := sub_nonneg.mpr hhi
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  refine ⟨r * (K + A + 1), by positivity, ?_⟩
  intro m hm
  have hE : 1 ≤ Real.exp (A * m) := Real.one_le_exp_iff.mpr (mul_nonneg hA hm)
  have hpoly : 2 * B + (B + D * Real.exp (A * m)) * W ≤ K * Real.exp (A * m) := by
    have := mul_nonneg (show 0 ≤ 2 * B + B * W by positivity) (sub_nonneg.mpr hE)
    dsimp only [K]
    nlinarith
  have hKe : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have hbase : 2 * B + (B + D * Real.exp (A * m)) * W ≤ Real.exp (K + A * m) := by
    rw [Real.exp_add]
    exact hpoly.trans (mul_le_mul_of_nonneg_right hKe (Real.exp_pos _).le)
  unfold movingFourierVariationBudget
  change (2 * B + (B + D * Real.exp (A * m)) * W) ^ (2 ^ n) ≤ _
  apply (pow_le_pow_left₀ (by positivity) hbase (2 ^ n)).trans
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  change r * (K + A * m) ≤ r * (K + A + 1) * (m + 1)
  have hKm := mul_nonneg hK hm
  nlinarith

theorem movingFourierVariationBudget_exp_window (ψ : 𝓢(ℝ, ℂ)) (n : ℕ)
    (A H : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 0 ≤ m → ∀ lo hi : ℝ, lo ≤ hi →
      hi - lo ≤ Real.exp (H * m) →
      movingFourierVariationBudget ψ (Real.exp (A * m)) lo hi n ≤
        Real.exp (C * (m + 1)) := by
  let B := SchwartzMap.seminorm ℝ 0 0 ψ
  let D := SchwartzMap.seminorm ℝ 0 1 ψ
  let K := 3 * B + D
  let r : ℝ := (2 ^ n : ℕ)
  have hB : 0 ≤ B := (norm_nonneg (ψ 0)).trans (ψ.norm_le_seminorm ℝ 0)
  have hD : 0 ≤ D := schwartz_profile_lip_nonneg ψ
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  refine ⟨r * (K + A + H + 1), by positivity, ?_⟩
  intro m hm lo hi hhi hwidth
  have heA : 1 ≤ Real.exp (A * m) := Real.one_le_exp_iff.mpr (mul_nonneg hA hm)
  have heH : 1 ≤ Real.exp (H * m) := Real.one_le_exp_iff.mpr (mul_nonneg hH hm)
  have heAll : Real.exp (A * m) * Real.exp (H * m) = Real.exp ((A + H) * m) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hproduct : 1 ≤ Real.exp (A * m) * Real.exp (H * m) :=
    heH.trans (le_mul_of_one_le_left (Real.exp_nonneg _) heA)
  have hHproduct : Real.exp (H * m) ≤ Real.exp (A * m) * Real.exp (H * m) :=
    le_mul_of_one_le_left (Real.exp_nonneg _) heA
  have hpoly : 2 * B + (B + D * Real.exp (A * m)) * (hi - lo) ≤
      K * Real.exp ((A + H) * m) := by
    calc
      _ ≤ 2 * B + (B + D * Real.exp (A * m)) * Real.exp (H * m) := by gcongr
      _ ≤ K * (Real.exp (A * m) * Real.exp (H * m)) := by
        dsimp only [K]
        nlinarith [mul_le_mul_of_nonneg_left hproduct hB,
          mul_le_mul_of_nonneg_left hHproduct hB]
      _ = _ := by rw [heAll]
  have hKe : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have hbase : 2 * B + (B + D * Real.exp (A * m)) * (hi - lo) ≤
      Real.exp (K + (A + H) * m) := by
    rw [Real.exp_add]
    exact hpoly.trans (mul_le_mul_of_nonneg_right hKe (Real.exp_nonneg _))
  unfold movingFourierVariationBudget
  change (2 * B + (B + D * Real.exp (A * m)) * (hi - lo)) ^ (2 ^ n) ≤ _
  apply (pow_le_pow_left₀ (by positivity) hbase (2 ^ n)).trans
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  change r * (K + (A + H) * m) ≤ r * (K + A + H + 1) * (m + 1)
  nlinarith [mul_nonneg hK hm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFullFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap


theorem moving_full_fourier_decomposition {σ I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (hextra : ∀ i x s v w, extra x s v w ≠ 0 →
      (historyPivot (movingSlotSystem value childBound pivotBound) x s v w : ZMod (q i)) ≠ 0)
    (g : ∀ i, ZMod (q i) → ℂ) (D : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hfreq : T.Frequencies (· ≠ 0)) (XL XR : ℕ) (L R : Polynomial ℝ) (z : ℝ)
    (hL : L.eval z = (XL : ℝ)) (hR : R.eval z = (XR : ℝ)) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => (movingWindowLeaf value X lo hi F x s * movingFourierLeaf value ψ X x s) *
          ∏ i ∈ S, spectatorHistoryLeaf (movingSlotModulus value) (g i) (D i) x s)
        (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t =
      (recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (movingWindowLeaf value X lo hi F) (movingSlotCutoff value childBound pivotBound extra)
        n ⟨n, T, XL, XR⟩ t *
          smoothPolynomialWeight (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi) z) *
        ∏ i ∈ S, movingSlotSpectator value (g i) (D i) T XL XR := by
  rw [movingSlotWeight_spectator_product q value childBound pivotBound _ extra hextra
    g D S T t hT XL XR]
  rw [moving_windowed_fourier_polynomial value hvalue childBound pivotBound F extra
    ψ X lo hi hlo hhi T t hT hfreq XL XR L R z hL hR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSupportWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


noncomputable def movingUnrestrictedWeight {σ : Type*} (value : σ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ)
    (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ) :
    {n : ℕ} → MovingSlotData σ n → ℕ → ℕ → ℂ
  | _, .leaf s regular, XL, XR => F ⟨0, .leaf s regular, XL, XR⟩ s
  | n + 1, .node s CL CR u left right, XL, XR =>
      let p := (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR
      (extra ⟨n + 1, .node s CL CR u left right, XL, XR⟩ s left.frequency right.frequency : ℂ) *
        movingUnrestrictedWeight value F extra left p XL *
        star (movingUnrestrictedWeight value F extra right p XR)

noncomputable def movingArithmeticIndicator {σ : Type*} (value : σ → ℕ)
    (childBound pivotBound : ℕ → ℕ) {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) : ℂ :=
  if T.ArithmeticSupport value childBound pivotBound XL XR then 1 else 0

theorem movingSlotWeight_arithmeticSupport {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hf : T.Frequencies (· ≠ 0)) (XL XR : ℕ)
    (hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t ≠ 0) :
    T.ArithmeticSupport value childBound pivotBound XL XR := by
  let a := topGiantInput XL XR
  have hL : (HistoryFormula.prime false).value (fun b => (a b : ℚ)) = (XL : ℚ) := by
    simp [a, topGiantInput]
  have hR : (HistoryFormula.prime true).value (fun b => (a b : ℚ)) = (XR : ℚ) := by
    simp [a, topGiantInput]
  exact (T.formulaNodes_iff value hvalue childBound pivotBound hf XL XR _ _ a hL hR).mp
    (movingSlotWeight_formulaNodes value hvalue childBound pivotBound F extra T t hT hf
      XL XR _ _ a hL hR hw)

theorem MovingSlotData.ArithmeticSupport.integral {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ)
    (hsupport : T.ArithmeticSupport value childBound pivotBound XL XR) :
    T.Integral value XL XR := by
  induction T generalizing XL XR with
  | leaf => trivial
  | @node n s CL CR u left right ihL ihR =>
    obtain ⟨Q, hQ, hdiv, hleft, hright⟩ := hsupport
    let U := MovingSlotReversal.naturalProduct value u
    let step := MovingSlotData.step s CL CR u left right false
    have hU : 0 < U := Nat.pos_of_ne_zero (MovingSlotReversal.naturalProduct_ne_zero value hvalue u)
    have hp : step.naturalPivot value XL XR = Q / U := by
      change reconstructedPivot _ s / U = Q / U
      congr 1
      apply reconstructedPivot_of_eq _ _ hQ.root_ne_zero Q
      simpa only [step, MovingSlotData.step, Nat.mul_one, movingSlotSystem,
        MovingSlotState.leftProduct, MovingSlotState.rightProduct] using hQ.relation
    have hQeq : Q = U * (Q / U) := (Nat.mul_div_cancel' hdiv).symm
    change (step.IntegralAt value (XL, XR) ∧ _ ∧ _)
    refine ⟨?_, ?_, ?_⟩
    · change 0 < step.naturalPivot value XL XR ∧ _
      rw [hp]
      refine ⟨Nat.div_pos (Nat.le_of_dvd hQ.pivot_pos hdiv) hU, ?_⟩
      change left.frequency * ((XR * MovingSlotReversal.naturalProduct value CR : ℕ) : ℤ) -
        right.frequency * ((XL * MovingSlotReversal.naturalProduct value CL : ℕ) : ℤ) =
          s * ((U * (Q / U) : ℕ) : ℤ)
      rw [← hQeq]
      exact hQ.relation
    · rw [hp]
      exact ihL _ _ hleft
    · rw [hp]
      exact ihR _ _ hright


theorem movingSlotWeight_eq_unrestricted {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (XL XR : ℕ) (hsupport : T.ArithmeticSupport value childBound pivotBound XL XR) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t =
        movingUnrestrictedWeight value F extra T XL XR := by
  let sys := movingSlotSystem value childBound pivotBound
  let cutoff := movingSlotCutoff value childBound pivotBound extra
  induction T generalizing XL XR with
  | leaf s regular =>
    have hs : s = t := hT
    simp only [recursiveTransferWeight, movingUnrestrictedWeight, hs]
  | @node n s CL CR u left right ihL ihR =>
    obtain ⟨Q, hQ, hdiv, hleft, hright⟩ := hsupport
    let x : MovingSlotState σ := ⟨n + 1, .node s CL CR u left right, XL, XR⟩
    let U := MovingSlotReversal.naturalProduct value u
    let p := (MovingSlotData.step s CL CR u left right false).naturalPivot value XL XR
    have hU : 0 < U := Nat.pos_of_ne_zero (MovingSlotReversal.naturalProduct_ne_zero value hvalue u)
    have hQ' : ValidTransferNode sys x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) Q := by
      simpa only [← hT.1, ← hT.2.1.root, ← hT.2.2.root] using hQ
    have hp : Q / U = p := by
      rw [← hQ'.historyPivot_eq]
      simp only [historyPivot, sys, movingSlotSystem, MovingSlotState.leftProduct,
        MovingSlotState.rightProduct, x, ← hT.1, ← hT.2.1.root, ← hT.2.2.root,
        p, MovingSlotReversal.naturalPivot, MovingSlotData.step, movingGiantPivot, Nat.mul_one, U]
    have hc : cutoff x t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) =
        extra x s left.frequency right.frequency := by
      change (if 0 < U ∧ U ∣ historyPivot sys x t.1 _ _ then _ else 0) = _
      rw [hQ'.historyPivot_eq, ite_eq_left ⟨hU, hdiv⟩]
      simp only [← hT.1, ← hT.2.1.root, ← hT.2.2.root]
    rw [recursiveTransferWeight_node sys F cutoff n x t Q hQ', hc]
    change (extra x s left.frequency right.frequency : ℂ) *
      recursiveTransferWeight sys F cutoff n ⟨n, left, Q / U, XL⟩ t.2.1 *
      star (recursiveTransferWeight sys F cutoff n ⟨n, right, Q / U, XR⟩ t.2.2) = _
    rw [ihL t.2.1 hT.2.1 (Q / U) XL hleft, ihR t.2.2 hT.2.2 (Q / U) XR hright, hp]
    rfl


theorem movingSlotWeight_indicator_factor {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hf : T.Frequencies (· ≠ 0)) (XL XR : ℕ) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound) F
      (movingSlotCutoff value childBound pivotBound extra) n ⟨n, T, XL, XR⟩ t =
        movingArithmeticIndicator value childBound pivotBound T XL XR *
          movingUnrestrictedWeight value F extra T XL XR := by
  by_cases hs : T.ArithmeticSupport value childBound pivotBound XL XR
  · rw [movingArithmeticIndicator, ite_eq_left hs, one_mul]
    exact movingSlotWeight_eq_unrestricted value hvalue childBound pivotBound F extra T t hT XL XR hs
  · rw [movingArithmeticIndicator, ite_eq_right hs, zero_mul]
    by_contra hn
    exact hs (movingSlotWeight_arithmeticSupport value hvalue childBound pivotBound F extra T t hT hf XL XR hn)

theorem movingArithmeticIndicator_cells {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XL YL XR : ℕ)
    (hres : (XL : ℤ) ≡ (YL : ℤ) [ZMOD movingTopPeriod value hvalue childBound pivotBound T hf])
    (hcell : rootCellCode (movingTopRootCuts value hvalue childBound pivotBound T hf XR) (XL : ℝ) =
      rootCellCode (movingTopRootCuts value hvalue childBound pivotBound T hf XR) (YL : ℝ)) :
    movingArithmeticIndicator value childBound pivotBound T XL XR =
      movingArithmeticIndicator value childBound pivotBound T YL XR := by
  unfold movingArithmeticIndicator
  rw [moving_top_support_cells value hvalue childBound pivotBound T hf XL YL XR hres hcell]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingArithmeticCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem rootCellCode_eq_of_subset (S T : Finset ℝ) (hST : S ⊆ T) (x y : ℝ)
    (h : rootCellCode T x = rootCellCode T y) : rootCellCode S x = rootCellCode S y := by
  funext r
  exact congrFun h ⟨r.val, hST r.property⟩


noncomputable def movingArithmeticCellValue {σ : Type*} (value : σ → ℕ)
    (_hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (_hf : T.Frequencies (· ≠ 0)) (XR a M : ℕ)
    (S : Finset ℝ) (code : S → Ordering) : ℂ :=
  if ∃ XL : ℕ,
      (XL : ℤ) ≡ (a : ℤ) [ZMOD M] ∧
      rootCellCode S (XL : ℝ) = code ∧ T.ArithmeticSupport value childBound pivotBound XL XR
    then 1 else 0

theorem movingArithmeticCellValue_norm {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a M : ℕ)
    (S : Finset ℝ) (code : S → Ordering) :
    ‖movingArithmeticCellValue value hvalue childBound pivotBound T hf XR a M S code‖ ≤ 1 := by
  unfold movingArithmeticCellValue
  split_ifs <;> norm_num


theorem movingArithmeticIndicator_eq_cell {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XL XR a M : ℕ)
    (S : Finset ℝ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hS : movingTopRootCuts value hvalue childBound pivotBound T hf XR ⊆ S)
    (hres : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) :
    movingArithmeticIndicator value childBound pivotBound T XL XR =
      movingArithmeticCellValue value hvalue childBound pivotBound T hf XR a M S
        (rootCellCode S (XL : ℝ)) := by
  unfold movingArithmeticIndicator movingArithmeticCellValue
  congr 1
  apply propext
  constructor
  · intro hx
    exact ⟨XL, hres, rfl, hx⟩
  · rintro ⟨YL, hyres, hycode, hysupp⟩
    exact (moving_top_support_cells value hvalue childBound pivotBound T hf YL XL XR
      ((hyres.trans hres.symm).of_dvd (by exact_mod_cast hM)) (rootCellCode_eq_of_subset _ S hS _ _ hycode)).mp hysupp

theorem complexPrimeInterval_congr (q a : ℕ) (u v : ℝ) (w g : ℝ → ℂ)
    (h : ∀ p ∈ Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp v⌋₊,
      p.Prime → Nat.ModEq q p a → w (Real.log p) = g (Real.log p)) :
    complexPrimeInterval q a u v w = complexPrimeInterval q a u v g := by
  unfold complexPrimeInterval
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hc : p.Prime ∧ Nat.ModEq q p a
  · simp only [ite_eq_left hc, h p hp hc.1 hc.2]
  · simp only [ite_eq_right hc]


theorem movingArithmeticPrimeInterval_cells {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a M : ℕ)
    (S : Finset ℝ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hS : movingTopRootCuts value hvalue childBound pivotBound T hf XR ⊆ S)
    (u v : ℝ) (w : ℝ → ℂ) :
    complexPrimeInterval M a u v
      (fun y => movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR * w y) =
    complexPrimeInterval M a u v
      (fun y => movingArithmeticCellValue value hvalue childBound pivotBound T hf XR a M S
        (rootCellCode S (Real.exp y)) * w y) := by
  apply complexPrimeInterval_congr
  intro p hp hprime hpa
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  rw [Real.exp_log hp0, Nat.floor_natCast]
  rw [movingArithmeticIndicator_eq_cell value hvalue childBound pivotBound T hf p XR a M S hM hS
    (Int.natCast_modEq_iff.mpr hpa)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingArithmeticPrimeComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical
open MeasureTheory

noncomputable def movingPrimeRootCuts {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR : ℕ)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor) : Finset ℝ :=
  movingTopRootCuts value hvalue childBound pivotBound T hf XR ∪
    polynomialRootCuts (fun i => (F i).polynomial.derivative)

theorem movingPrimeRootCuts_card {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR : ℕ)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor) :
    (movingPrimeRootCuts value hvalue childBound pivotBound T hf XR F).card ≤
      (movingTopRootCuts value hvalue childBound pivotBound T hf XR).card +
        ∑ i, (F i).polynomial.derivative.natDegree := by
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (polynomialRootCuts_card (fun i => (F i).polynomial.derivative)) _)


theorem PublishedProgressionInput.moving_arithmetic_prime_comparison
    (P : PublishedProgressionInput) {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XR a M Q : ℕ)
    (hM : movingTopPeriod value hvalue childBound pivotBound T hf ∣ M)
    (hQ : 2 ≤ Q) (hq : 1 ≤ M) (hqQ : M ≤ Q) (ha : a.Coprime M)
    (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) (hshort : v ≤ u + 1)
    {k : ℕ} (F : Fin k → ClippedPolynomialFactor) :
    ∃ (s : ℕ → ℝ) (N : ℕ) (d : ℕ → ℂ),
      Monotone s ∧ s 0 = u ∧ s N = v ∧
      N ≤ (movingTopRootCuts value hvalue childBound pivotBound T hf XR).card +
        (∑ i, (F i).polynomial.derivative.natDegree) + 1 ∧ (∀ j, ‖d j‖ ≤ 1) ∧
      ‖complexPrimeInterval M a u v
          (fun y => movingArithmeticIndicator value childBound pivotBound T ⌊Real.exp y⌋₊ XR *
            smoothPolynomialWeight F (Real.exp y)) -
        ∑ j ∈ Finset.range N, ∫ y in Set.Ioc (s j) (s (j + 1)),
          d j * smoothPolynomialWeight F (Real.exp y) *
            (selectedPrimeLogDensity P Q M a y : ℂ)‖ ≤
        ∑ j ∈ Finset.range N,
          (‖d j‖ * smoothPolynomialBudget F *
            (18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt (s j)) +
              Real.exp (-P.kappa * s j / Real.log (4 * (Q : ℝ)))) +
            2 * smoothPolynomialBudget F * Real.exp (-(s j))) := by
  let S := movingPrimeRootCuts value hvalue childBound pivotBound T hf XR F
  have hS : movingTopRootCuts value hvalue childBound pivotBound T hf XR ⊆ S :=
    Finset.subset_union_left
  have hroot : ∀ i r, r ∈ (F i).polynomial.derivative.roots → r ∈ S := by
    intro i r hr
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr hr⟩)
  obtain ⟨s, N, d, hs, hs0, hsN, hN, hd, herr⟩ := P.root_cell_prime_comparison hQ hq hqQ ha
    u v hu huv hshort F S hroot
    (movingArithmeticCellValue value hvalue childBound pivotBound T hf XR a M S) 1
    (by norm_num) (movingArithmeticCellValue_norm value hvalue childBound pivotBound T hf XR a M S)
  refine ⟨s, N, d, hs, hs0, hsN, hN.trans ?_, hd, ?_⟩
  · exact Nat.add_le_add_right (movingPrimeRootCuts_card value hvalue childBound pivotBound T hf XR F) 1
  · rw [movingArithmeticPrimeInterval_cells value hvalue childBound pivotBound T hf XR a M S hM hS]
    simpa only [mul_one] using herr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSmoothPolynomials.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap

noncomputable def movingSmoothPolynomialFactors {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    Fin (2 ^ n + (T.nodeCutoffPolynomials value L R).length) → ClippedPolynomialFactor :=
  Fin.append (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi)
    (movingNodeCutoffFactors value T L R φ G B D hB hD hφ hlip)

theorem movingSmoothPolynomialFactors_value {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (z : ℝ) :
    smoothPolynomialWeight (movingSmoothPolynomialFactors value T L R ψ X lo hi hlo hhi
      φ G B D hB hD hφ hlip) z =
      smoothPolynomialWeight (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi) z *
        movingRealNodeCutoff value φ G T (L.eval z) (R.eval z) := by
  simp only [smoothPolynomialWeight, movingSmoothPolynomialFactors, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right]
  exact congrArg (_ * ·) (movingNodeCutoffFactors_value value T L R φ G B D hB hD hφ hlip hout z)

theorem movingSmoothPolynomialFactors_budget {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V)) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    smoothPolynomialBudget (movingSmoothPolynomialFactors value T L R ψ X lo hi hlo hhi
      φ G B D hB hD hφ hlip) ≤
      movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1) := by
  have he : smoothPolynomialBudget (movingSmoothPolynomialFactors value T L R ψ X lo hi hlo hhi
        φ G B D hB hD hφ hlip) =
      smoothPolynomialBudget (movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi) *
        smoothPolynomialBudget (movingNodeCutoffFactors value T L R φ G B D hB hD hφ hlip) := by
    simp only [smoothPolynomialBudget, movingSmoothPolynomialFactors, Fin.prod_univ_add,
      Fin.append_left, Fin.append_right]
  rw [he, movingNodeCutoffFactors_budget]
  apply mul_le_mul_of_nonneg_right
    (movingFourierPolynomialFactors_budget value T L R ψ X lo hi V hlo hhi hV)
  have he2 : 0 ≤ Real.exp (2 : ℝ) - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  positivity


theorem movingSmoothPolynomialFactors_variation {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (L R : Polynomial ℝ) (ψ : 𝓢(ℝ, ℂ))
    (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hL : L.natDegree ≤ 1) (hR : R.natDegree ≤ 1)
    (hV : T.Frequencies (fun s => |(s : ℝ)| ≤ V)) (φ : ℝ → ℝ)
    (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|) :
    ∃ S : Finset ℝ, S.card ≤ 2 ^ n ∧ ∀ (u : ℕ → ℝ), Monotone u → ∀ N : ℕ,
      rootCellCode S (u 0) = rootCellCode S (u (N - 1)) →
      discreteVariation (fun j => smoothPolynomialWeight
        (movingSmoothPolynomialFactors value T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip) (u j)) N ≤
      movingFourierVariationBudget ψ V lo hi n * (2 * B + D * (Real.exp 2 - 1)) ^ (2 ^ n - 1) := by
  let F := movingFourierPolynomialFactors value T L R ψ X lo hi hlo hhi
  let H := movingSmoothPolynomialFactors value T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip
  let S := polynomialRootCuts (fun i => (F i).polynomial.derivative)
  have hdeg (i : Fin (2 ^ n)) : (F i).polynomial.derivative.natDegree ≤ 1 := by
    have h := movingFourierPolynomialFactors_degree value T L R ψ X lo hi hlo hhi hL hR i
    change (F i).polynomial.natDegree ≤ 2 at h
    exact (Polynomial.natDegree_derivative_le _).trans (by omega)
  refine ⟨S, ?_, ?_⟩
  · exact (polynomialRootCuts_card _).trans (by
      calc
        _ ≤ ∑ _i : Fin (2 ^ n), 1 := Finset.sum_le_sum (fun i _ => hdeg i)
        _ = _ := by simp)
  · intro u hu N hcode
    apply (smoothPolynomialWeight_variation H S ?_ u hu N hcode).trans
      (movingSmoothPolynomialFactors_budget value T L R ψ X lo hi V hlo hhi hV φ G B D hB hD hφ hlip)
    intro i r hr
    revert hr
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [H, movingSmoothPolynomialFactors, Fin.append_left]
      change r ∈ (F j).polynomial.derivative.roots → r ∈ S
      intro h
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Multiset.mem_toFinset.mpr h⟩
    · intro j
      simp only [H, movingSmoothPolynomialFactors, Fin.append_right]
      change r ∈ (movingNodeCutoffFactors value T L R φ G B D hB hD hφ hlip j).polynomial.derivative.roots → r ∈ S
      rw [movingNodeCutoffFactors_no_derivative_roots value T L R hL hR φ G B D hB hD hφ hlip j]
      simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFullSmooth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap


theorem moving_full_smooth_polynomial {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hfreq : T.Frequencies (· ≠ 0)) (XL XR : ℕ) (L R : Polynomial ℝ) (z : ℝ)
    (hL : L.eval z = (XL : ℝ)) (hR : R.eval z = (XR : ℝ)) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => movingWindowLeaf value X lo hi F x s * movingFourierLeaf value ψ X x s)
        (movingSlotCutoff value childBound pivotBound
          (movingPhiExtra value childBound pivotBound extra φ G)) n ⟨n, T, XL, XR⟩ t =
      recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (movingWindowLeaf value X lo hi F) (movingSlotCutoff value childBound pivotBound extra)
        n ⟨n, T, XL, XR⟩ t *
          smoothPolynomialWeight (movingSmoothPolynomialFactors value T L R ψ X lo hi hlo hhi
            φ G B D hB hD hφ hlip) z := by
  rw [movingSlotWeight_node_cutoff value childBound pivotBound _ extra φ G T t hT XL XR,
    moving_windowed_fourier_polynomial value hvalue childBound pivotBound F extra ψ X lo hi
      hlo hhi T t hT hfreq XL XR L R z hL hR]
  by_cases hw : recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
      (movingWindowLeaf value X lo hi F) (movingSlotCutoff value childBound pivotBound extra)
      n ⟨n, T, XL, XR⟩ t = 0
  · simp only [hw, zero_mul]
  · have hI := movingSlotWeight_nonzero_integral value childBound pivotBound
      (movingWindowLeaf value X lo hi F) extra T t hT XL XR hw
    rw [movingNaturalNodeCutoff_eq_real value hvalue φ G T hfreq XL XR hI,
      movingSmoothPolynomialFactors_value value T L R ψ X lo hi hlo hhi φ G B D hB hD hφ hlip hout z,
      hL, hR]
    ring


theorem moving_full_smooth_spectator_decomposition {σ I : Type*}
    (q : I → ℕ) [∀ i, Fact (q i).Prime]
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (F : MovingSlotState σ → ℤ → ℂ) (extra : MovingSlotState σ → ℤ → ℤ → ℤ → ℝ)
    (hextra : ∀ i x s v w, extra x s v w ≠ 0 →
      (historyPivot (movingSlotSystem value childBound pivotBound) x s v w : ZMod (q i)) ≠ 0)
    (g : ∀ i, ZMod (q i) → ℂ) (Dq : ∀ i, (ZMod (q i))ˣ) (S : Finset I)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hφ : ∀ x, |φ x| ≤ B) (hlip : ∀ x y, |φ x - φ y| ≤ D * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0)
    {n : ℕ} (T : MovingSlotData σ n) (t : FrequencyTree ℤ n) (hT : T.Follows t)
    (hfreq : T.Frequencies (· ≠ 0)) (XL XR : ℕ) (L R : Polynomial ℝ) (z : ℝ)
    (hL : L.eval z = (XL : ℝ)) (hR : R.eval z = (XR : ℝ)) :
    recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (fun x s => (movingWindowLeaf value X lo hi F x s * movingFourierLeaf value ψ X x s) *
          ∏ i ∈ S, spectatorHistoryLeaf (movingSlotModulus value) (g i) (Dq i) x s)
        (movingSlotCutoff value childBound pivotBound
          (movingPhiExtra value childBound pivotBound extra φ G)) n ⟨n, T, XL, XR⟩ t =
      (recursiveTransferWeight (movingSlotSystem value childBound pivotBound)
        (movingWindowLeaf value X lo hi F) (movingSlotCutoff value childBound pivotBound extra)
        n ⟨n, T, XL, XR⟩ t *
          smoothPolynomialWeight (movingSmoothPolynomialFactors value T L R ψ X lo hi hlo hhi
            φ G B D hB hD hφ hlip) z) *
        ∏ i ∈ S, movingSlotSpectator value (g i) (Dq i) T XL XR := by
  have hcut : ∀ i x s v w, movingPhiExtra value childBound pivotBound extra φ G x s v w ≠ 0 →
      (historyPivot (movingSlotSystem value childBound pivotBound) x s v w : ZMod (q i)) ≠ 0 := by
    intro i x s v w h
    apply hextra i x s v w
    intro he
    exact h (by simp only [movingPhiExtra, he, zero_mul])
  rw [movingSlotWeight_spectator_product q value childBound pivotBound _ _ hcut g Dq S T t hT XL XR,
    moving_full_smooth_polynomial value hvalue childBound pivotBound F extra ψ X lo hi hlo hhi
      φ G B D hB hD hφ hlip hout T t hT hfreq XL XR L R z hL hR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingScalarWindows.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def movingDataLeaf {σ : Type*}
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ) (x : MovingSlotState σ) (s : ℤ) : ℂ :=
  F x.data s

noncomputable def movingDataExtra {σ : Type*}
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (x : MovingSlotState σ) (s v w : ℤ) : ℝ := E x.data s v w

noncomputable def movingDataWeight {σ : Type*}
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ) :
    {n : ℕ} → MovingSlotData σ n → ℂ
  | _, T@(.leaf s _) => F T s
  | _, T@(.node s _ _ _ left right) =>
      (E T s left.frequency right.frequency : ℂ) * movingDataWeight F E left *
        star (movingDataWeight F E right)

theorem movingUnrestrictedWeight_data {σ : Type*} (value : σ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) :
    movingUnrestrictedWeight value (movingDataLeaf F) (movingDataExtra E) T XL XR =
      movingDataWeight F E T := by
  induction T generalizing XL XR with
  | leaf => rfl
  | node s CL CR U left right ihL ihR =>
    simp only [movingUnrestrictedWeight, movingDataExtra, ihL, ihR, movingDataWeight]


theorem movingUnrestrictedWeight_data_window {σ : Type*} (value : σ → ℕ)
    (F : {n : ℕ} → MovingSlotData σ n → ℤ → ℂ)
    (E : {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℤ → ℝ)
    (X lo hi : ℝ) {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) :
    movingUnrestrictedWeight value (movingWindowLeaf value X lo hi (movingDataLeaf F))
        (movingDataExtra E) T XL XR =
      if ∀ i, (T.leafModuli value XL XR i : ℝ) / X ∈ Set.Icc lo hi
      then movingDataWeight F E T else 0 := by
  induction T generalizing XL XR with
  | leaf s regular =>
    simp only [movingUnrestrictedWeight, movingWindowLeaf, movingSlotModulus,
      movingDataLeaf, movingDataWeight, MovingSlotData.leafModuli, forall_const]
    rfl
  | @node n s CL CR U left right ihL ihR =>
    let p := (MovingSlotData.step s CL CR U left right false).naturalPivot value XL XR
    have hforall : (∀ i, ((MovingSlotData.node s CL CR U left right).leafModuli value XL XR i : ℝ) / X ∈ Set.Icc lo hi) ↔
        (∀ i, (left.leafModuli value p XL i : ℝ) / X ∈ Set.Icc lo hi) ∧
        (∀ i, (right.leafModuli value p XR i : ℝ) / X ∈ Set.Icc lo hi) := by
      constructor
      · intro h
        exact ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
      · rintro ⟨hL, hR⟩ i
        cases i with
        | inl i => exact hL i
        | inr i => exact hR i
    rw [movingUnrestrictedWeight, ihL, ihR]
    simp only [movingDataExtra, movingDataWeight, hforall]
    by_cases hL : ∀ i, (left.leafModuli value p XL i : ℝ) / X ∈ Set.Icc lo hi <;>
      by_cases hR : ∀ i, (right.leafModuli value p XR i : ℝ) / X ∈ Set.Icc lo hi <;>
      simp only [p, hL, hR, forall_const, and_self, and_false, false_and, ite_true, ite_false,
        star_zero, zero_mul, mul_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingWindowCells.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def movingWindowPolynomials {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (L R : Polynomial ℝ) (X lo hi : ℝ)
    (i : TreeLeafIndex n × Bool) : Polynomial ℝ :=
  if i.2 then Polynomial.C hi - movingLeafNormalizedPolynomial value T L R X i.1
  else movingLeafNormalizedPolynomial value T L R X i.1 - Polynomial.C lo

noncomputable def movingWindowRootCuts {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (L R : Polynomial ℝ) (X lo hi : ℝ) : Finset ℝ :=
  polynomialRootCuts (movingWindowPolynomials value T L R X lo hi)

theorem movingWindowPolynomials_mem_iff {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (L R : Polynomial ℝ) (X lo hi z : ℝ) :
    (∀ i, (movingLeafNormalizedPolynomial value T L R X i).eval z ∈ Set.Icc lo hi) ↔
      ∀ i, 0 ≤ (movingWindowPolynomials value T L R X lo hi i).eval z := by
  constructor
  · intro h i
    cases hb : i.2
    · simpa only [movingWindowPolynomials, hb, Bool.false_eq_true, ite_false,
        Polynomial.eval_sub, Polynomial.eval_C, sub_nonneg] using (h i.1).1
    · simpa only [movingWindowPolynomials, hb, ite_true,
        Polynomial.eval_sub, Polynomial.eval_C, sub_nonneg] using (h i.1).2
  · intro h i
    constructor
    · simpa only [movingWindowPolynomials, Bool.false_eq_true, ite_false,
        Polynomial.eval_sub, Polynomial.eval_C, sub_nonneg] using h (i, false)
    · simpa only [movingWindowPolynomials, ite_true,
        Polynomial.eval_sub, Polynomial.eval_C, sub_nonneg] using h (i, true)

theorem movingWindowRootCuts_card {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (L R : Polynomial ℝ) (X lo hi : ℝ)
    (hL : L.natDegree ≤ 1) (hR : R.natDegree ≤ 1) :
    (movingWindowRootCuts value T L R X lo hi).card ≤ 4 * 2 ^ n := by
  have hp (i : TreeLeafIndex n) : (movingLeafNormalizedPolynomial value T L R X i).natDegree ≤ 2 := by
    apply Polynomial.natDegree_mul_le.trans
    simpa only [Polynomial.natDegree_C, zero_add, mul_one] using T.leafPolynomials_degree value L R 1 hL hR i
  have hdeg (i : TreeLeafIndex n × Bool) :
      (movingWindowPolynomials value T L R X lo hi i).natDegree ≤ 2 := by
    unfold movingWindowPolynomials
    split_ifs
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hp i.1))
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hp i.1) (by simp))
  apply (polynomialRootCuts_card _).trans
  calc
    _ ≤ ∑ _i : TreeLeafIndex n × Bool, 2 := Finset.sum_le_sum (fun i _ => hdeg i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, card_treeLeafIndex, smul_eq_mul]; omega

theorem movingPolynomialWindows_of_rootCell {σ : Type*} (value : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (L R : Polynomial ℝ) (X lo hi x y : ℝ)
    (S : Finset ℝ) (hS : movingWindowRootCuts value T L R X lo hi ⊆ S)
    (hcode : rootCellCode S x = rootCellCode S y) :
    (∀ i, (movingLeafNormalizedPolynomial value T L R X i).eval x ∈ Set.Icc lo hi) ↔
      (∀ i, (movingLeafNormalizedPolynomial value T L R X i).eval y ∈ Set.Icc lo hi) := by
  rw [movingWindowPolynomials_mem_iff, movingWindowPolynomials_mem_iff]
  apply forall_congr'
  intro i
  apply polynomial_nonneg_iff_of_root_cell _ S _ hcode
  intro r hr
  exact hS (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr hr⟩)

theorem movingNaturalWindows_of_rootCell {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XR XL YL : ℕ) (X lo hi : ℝ) (S : Finset ℝ)
    (hS : movingWindowRootCuts value T Polynomial.X (Polynomial.C XR) X lo hi ⊆ S)
    (hcode : rootCellCode S (XL : ℝ) = rootCellCode S (YL : ℝ))
    (hX : T.Integral value XL XR) (hY : T.Integral value YL XR) :
    (∀ i, (T.leafModuli value XL XR i : ℝ) / X ∈ Set.Icc lo hi) ↔
      (∀ i, (T.leafModuli value YL XR i : ℝ) / X ∈ Set.Icc lo hi) := by
  have h := movingPolynomialWindows_of_rootCell value T Polynomial.X (Polynomial.C XR)
    X lo hi XL YL S hS hcode
  have hx (i : TreeLeafIndex n) :
      (movingLeafNormalizedPolynomial value T Polynomial.X (Polynomial.C XR) X i).eval (XL : ℝ) =
        (T.leafModuli value XL XR i : ℝ) / X := by
    rw [movingLeafNormalizedPolynomial_eval, T.leafPolynomials_eval value hvalue hf XL XR hX
      _ _ _ (by simp) (by simp)]
  have hy (i : TreeLeafIndex n) :
      (movingLeafNormalizedPolynomial value T Polynomial.X (Polynomial.C XR) X i).eval (YL : ℝ) =
        (T.leafModuli value YL XR i : ℝ) / X := by
    rw [movingLeafNormalizedPolynomial_eval, T.leafPolynomials_eval value hvalue hf YL XR hY
      _ _ _ (by simp) (by simp)]
  simpa only [hx, hy] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSpectatorCongruence.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

def movingSpectatorDenominator {σ : Type*} (value : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → ℤ
  | _, .leaf _ _ => 1
  | _, .node s _ _ U left right =>
      s * (MovingSlotReversal.naturalProduct value U : ℤ) *
        movingSpectatorDenominator value left * movingSpectatorDenominator value right

theorem movingSpectatorDenominator_ne_zero {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) : movingSpectatorDenominator value T ≠ 0 := by
  induction T with
  | leaf => exact one_ne_zero
  | node s CL CR U left right ihL ihR =>
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf.1
      (Nat.cast_ne_zero.mpr (MovingSlotReversal.naturalProduct_ne_zero value hvalue U)))
      (ihL hf.2.1)) (ihR hf.2.2)


theorem MovingSlotReversal.pivot_modEq {σ : Type*} (value : σ → ℕ)
    (hvalue : ∀ i, value i ≠ 0) (s : MovingSlotReversal σ)
    (hs : s.rootFrequency ≠ 0) (XL XR YL YR : ℕ) (m : ℤ)
    (hX : s.IntegralAt value (XL, XR)) (hY : s.IntegralAt value (YL, YR))
    (hL : (XL : ℤ) ≡ (YL : ℤ) [ZMOD
      s.rootFrequency * (naturalProduct value s.compensationSlots : ℤ) * m])
    (hR : (XR : ℤ) ≡ (YR : ℤ) [ZMOD
      s.rootFrequency * (naturalProduct value s.compensationSlots : ℤ) * m]) :
    (s.naturalPivot value XL XR : ℤ) ≡ (s.naturalPivot value YL YR : ℤ) [ZMOD m] := by
  have h := ((hR.mul_right (naturalProduct value s.rightSlots)).mul_left s.leftFrequency).sub
    ((hL.mul_right (naturalProduct value s.leftSlots)).mul_left s.rightFrequency)
  have hx := hX.2
  have hy := hY.2
  simp only [Nat.cast_mul] at hx hy
  rw [hx, hy] at h
  simp only [← mul_assoc] at h
  exact Int.ModEq.mul_left_cancel'
    (mul_ne_zero hs (Nat.cast_ne_zero.mpr (naturalProduct_ne_zero value hvalue _))) h


theorem movingSlotSpectator_modEq {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (g : ZMod q → ℂ) (D : (ZMod q)ˣ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XL XR YL YR : ℕ)
    (hX : T.Integral value XL XR) (hY : T.Integral value YL YR)
    (hL : (XL : ℤ) ≡ (YL : ℤ) [ZMOD (q : ℤ) * movingSpectatorDenominator value T])
    (hR : (XR : ℤ) ≡ (YR : ℤ) [ZMOD (q : ℤ) * movingSpectatorDenominator value T]) :
    movingSlotSpectator value g D T XL XR = movingSlotSpectator value g D T YL YR := by
  induction T generalizing XL XR YL YR with
  | leaf s regular =>
    simp only [movingSpectatorDenominator, mul_one] at hL hR
    have hl : (XL : ZMod q) = (YL : ZMod q) := by
      exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ q).mpr hL
    have hr : (XR : ZMod q) = (YR : ZMod q) := by
      exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ q).mpr hR
    simp only [movingSlotSpectator, Nat.cast_mul, hl, hr]
  | node s CL CR U left right ihL ihR =>
    let c : ℤ := s * (MovingSlotReversal.naturalProduct value U : ℤ)
    let dl := movingSpectatorDenominator value left
    let dr := movingSpectatorDenominator value right
    let step := MovingSlotData.step s CL CR U left right false
    let p := step.naturalPivot value XL XR
    let r := step.naturalPivot value YL YR
    have hL' : (XL : ℤ) ≡ (YL : ℤ) [ZMOD c * ((q : ℤ) * dl * dr)] := by
      convert hL using 1
      dsimp [c, dl, dr, movingSpectatorDenominator]
      ring
    have hR' : (XR : ℤ) ≡ (YR : ℤ) [ZMOD c * ((q : ℤ) * dl * dr)] := by
      convert hR using 1
      dsimp [c, dl, dr, movingSpectatorDenominator]
      ring
    have hp : (p : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ) * dl * dr] :=
      step.pivot_modEq value hvalue hf.1 XL XR YL YR _ hX.1 hY.1 hL' hR'
    have hpq : (p : ZMod q) = (r : ZMod q) := by
      have hp' := hp.of_dvd (show (q : ℤ) ∣ (q : ℤ) * dl * dr from
        ⟨dl * dr, by ring⟩)
      exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ q).mpr hp'
    have hpl : (p : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ) * dl] :=
      hp.of_dvd ⟨dr, rfl⟩
    have hpr : (p : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ) * dr] :=
      hp.of_dvd ⟨dl, by ring⟩
    have hll : (XL : ℤ) ≡ (YL : ℤ) [ZMOD (q : ℤ) * dl] :=
      hL'.of_dvd ⟨c * dr, by ring⟩
    have hrr : (XR : ℤ) ≡ (YR : ℤ) [ZMOD (q : ℤ) * dr] :=
      hR'.of_dvd ⟨c * dl, by ring⟩
    have hl := ihL hf.2.1 p XL r YL hX.2.1 hY.2.1 hpl hll
    have hr := ihR hf.2.2 p XR r YR hX.2.2 hY.2.2 hpr hrr
    change (if (p : ZMod q) = 0 then 0 else
      movingSlotSpectator value g D left p XL * star (movingSlotSpectator value g D right p XR)) =
      (if (r : ZMod q) = 0 then 0 else
      movingSlotSpectator value g D left r YL * star (movingSlotSpectator value g D right r YR))
    rw [hpq, hl, hr]


theorem movingSpectatorDenominator_bound {σ : Type*} (value : σ → ℕ)
    {n : ℕ} (T : MovingSlotData σ n) (B : ℕ)
    (hf : T.Frequencies (fun s => s.natAbs ≤ B))
    (hU : T.CompensationBound value B) :
    (movingSpectatorDenominator value T).natAbs ≤ B ^ (2 * (2 ^ n - 1)) := by
  induction T with
  | leaf => simp [movingSpectatorDenominator]
  | @node n s CL CR U left right ihL ihR =>
    have he : 2 + (2 * (2 ^ n - 1) + 2 * (2 ^ n - 1)) = 2 * (2 ^ (n + 1) - 1) := by
      have hp : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]
      omega
    simp only [movingSpectatorDenominator, Int.natAbs_mul, Int.natAbs_natCast]
    calc
      _ ≤ B * B * B ^ (2 * (2 ^ n - 1)) * B ^ (2 * (2 ^ n - 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hf.1 hU.1)
          (ihL hf.2.1 hU.2.1)) (ihR hf.2.2 hU.2.2)
      _ = B ^ (2 + (2 * (2 ^ n - 1) + 2 * (2 ^ n - 1))) := by
        simp only [pow_add, pow_two]
        ring
      _ = _ := congrArg (B ^ ·) he

theorem movingSlotSpectator_norm {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    (B : ℝ) (hB : 0 ≤ B) (hg : ∀ z, ‖g z‖ ≤ B)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℕ) :
    ‖movingSlotSpectator value g D T XL XR‖ ≤ B ^ (2 ^ n) := by
  induction T generalizing XL XR with
  | leaf s regular => simpa only [movingSlotSpectator, pow_zero, pow_one] using hg _
  | @node n s CL CR U left right ihL ihR =>
    rw [movingSlotSpectator]
    split_ifs
    · simp only [norm_zero]
      exact pow_nonneg hB _
    · rw [norm_mul, norm_star]
      calc
        _ ≤ B ^ (2 ^ n) * B ^ (2 ^ n) :=
          mul_le_mul (ihL _ _) (ihR _ _) (norm_nonneg _) (pow_nonneg hB _)
        _ = B ^ (2 ^ (n + 1)) := by rw [← pow_add, pow_succ]; congr 1; omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSignedSpectator.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


theorem int_modEq_ediv (c m x y : ℤ) (hc : c ≠ 0)
    (h : x ≡ y [ZMOD c * m]) : x / c ≡ y / c [ZMOD m] := by
  have hr : x % c = y % c := h.of_mul_right m
  have hrem : x % c ≡ y % c [ZMOD c * m] := by rw [hr]
  have hx : x - x % c = c * (x / c) := by
    linear_combination -(Int.emod_add_mul_ediv x c)
  have hy : y - y % c = c * (y / c) := by
    linear_combination -(Int.emod_add_mul_ediv y c)
  have hh := h.sub hrem
  rw [hx, hy] at hh
  exact Int.ModEq.mul_left_cancel' hc hh

noncomputable def MovingSlotReversal.signedPivot {σ : Type*} (s : MovingSlotReversal σ)
    (value : σ → ℕ) (XL XR : ℤ) : ℤ :=
  (s.leftFrequency * (XR * (naturalProduct value s.rightSlots : ℤ)) -
    s.rightFrequency * (XL * (naturalProduct value s.leftSlots : ℤ))) /
      (s.rootFrequency * (naturalProduct value s.compensationSlots : ℤ))

theorem MovingSlotReversal.signedPivot_nat {σ : Type*} (s : MovingSlotReversal σ)
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (hs : s.rootFrequency ≠ 0)
    (XL XR : ℕ) (hI : s.IntegralAt value (XL, XR)) :
    s.signedPivot value XL XR = (s.naturalPivot value XL XR : ℤ) := by
  have he := hI.2
  simp only [Nat.cast_mul] at he
  unfold signedPivot
  rw [he, ← mul_assoc]
  exact Int.mul_ediv_cancel_left _
    (mul_ne_zero hs (Nat.cast_ne_zero.mpr (naturalProduct_ne_zero value hvalue _)))

noncomputable def movingSignedSpectator {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (g : ZMod q → ℂ) (D : (ZMod q)ˣ) :
    {n : ℕ} → MovingSlotData σ n → ℤ → ℤ → ℂ
  | _, .leaf s regular, XL, XR =>
      g ((s : ZMod q) / ((D : ZMod q) *
        ((XL * XR * (MovingSlotReversal.naturalProduct value regular : ℤ) : ℤ) : ZMod q)))
  | _, .node s CL CR U left right, XL, XR =>
      let p := (MovingSlotData.step s CL CR U left right false).signedPivot value XL XR
      if (p : ZMod q) = 0 then 0 else
        movingSignedSpectator value g D left p XL * star (movingSignedSpectator value g D right p XR)


theorem movingSignedSpectator_nat {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XL XR : ℕ)
    (hI : T.Integral value XL XR) :
    movingSignedSpectator value g D T XL XR = movingSlotSpectator value g D T XL XR := by
  induction T generalizing XL XR with
  | leaf s regular =>
    simp only [movingSignedSpectator, movingSlotSpectator, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  | node s CL CR U left right ihL ihR =>
    rw [movingSignedSpectator, movingSlotSpectator,
      (MovingSlotData.step s CL CR U left right false).signedPivot_nat value hvalue hf.1 XL XR hI.1]
    simp only [Int.cast_natCast]
    split_ifs
    · rfl
    · rw [ihL hf.2.1 _ _ hI.2.1, ihR hf.2.2 _ _ hI.2.2]

theorem MovingSlotReversal.signedPivot_modEq {σ : Type*} (s : MovingSlotReversal σ)
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (hs : s.rootFrequency ≠ 0)
    (XL XR YL YR m : ℤ)
    (hL : XL ≡ YL [ZMOD s.rootFrequency * (naturalProduct value s.compensationSlots : ℤ) * m])
    (hR : XR ≡ YR [ZMOD s.rootFrequency * (naturalProduct value s.compensationSlots : ℤ) * m]) :
    s.signedPivot value XL XR ≡ s.signedPivot value YL YR [ZMOD m] := by
  unfold signedPivot
  apply int_modEq_ediv _ m _ _
    (mul_ne_zero hs (Nat.cast_ne_zero.mpr (naturalProduct_ne_zero value hvalue _)))
  exact ((hR.mul_right (naturalProduct value s.rightSlots)).mul_left s.leftFrequency).sub
    ((hL.mul_right (naturalProduct value s.leftSlots)).mul_left s.rightFrequency)

theorem movingSignedSpectator_modEq {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0)
    (g : ZMod q → ℂ) (D : (ZMod q)ˣ) {n : ℕ} (T : MovingSlotData σ n)
    (hf : T.Frequencies (· ≠ 0)) (XL XR YL YR : ℤ)
    (hL : (XL : ℤ) ≡ (YL : ℤ) [ZMOD (q : ℤ) * movingSpectatorDenominator value T])
    (hR : (XR : ℤ) ≡ (YR : ℤ) [ZMOD (q : ℤ) * movingSpectatorDenominator value T]) :
    movingSignedSpectator value g D T XL XR = movingSignedSpectator value g D T YL YR := by
  induction T generalizing XL XR YL YR with
  | leaf s regular =>
    simp only [movingSpectatorDenominator, mul_one] at hL hR
    have hl : (XL : ZMod q) = (YL : ZMod q) := by
      exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ q).mpr hL
    have hr : (XR : ZMod q) = (YR : ZMod q) := by
      exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ q).mpr hR
    simp only [movingSignedSpectator, Int.cast_mul, Int.cast_natCast, hl, hr]
  | node s CL CR U left right ihL ihR =>
    let c : ℤ := s * (MovingSlotReversal.naturalProduct value U : ℤ)
    let dl := movingSpectatorDenominator value left
    let dr := movingSpectatorDenominator value right
    let step := MovingSlotData.step s CL CR U left right false
    let p := step.signedPivot value XL XR
    let r := step.signedPivot value YL YR
    have hL' : (XL : ℤ) ≡ (YL : ℤ) [ZMOD c * ((q : ℤ) * dl * dr)] := by
      convert hL using 1
      dsimp [c, dl, dr, movingSpectatorDenominator]
      ring
    have hR' : (XR : ℤ) ≡ (YR : ℤ) [ZMOD c * ((q : ℤ) * dl * dr)] := by
      convert hR using 1
      dsimp [c, dl, dr, movingSpectatorDenominator]
      ring
    have hp : (p : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ) * dl * dr] :=
      step.signedPivot_modEq value hvalue hf.1 XL XR YL YR _ hL' hR'
    have hpq : (p : ZMod q) = (r : ZMod q) := by
      have hp' := hp.of_dvd (show (q : ℤ) ∣ (q : ℤ) * dl * dr from
        ⟨dl * dr, by ring⟩)
      exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ q).mpr hp'
    have hpl : (p : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ) * dl] :=
      hp.of_dvd ⟨dr, rfl⟩
    have hpr : (p : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ) * dr] :=
      hp.of_dvd ⟨dl, by ring⟩
    have hll : (XL : ℤ) ≡ (YL : ℤ) [ZMOD (q : ℤ) * dl] :=
      hL'.of_dvd ⟨c * dr, by ring⟩
    have hrr : (XR : ℤ) ≡ (YR : ℤ) [ZMOD (q : ℤ) * dr] :=
      hR'.of_dvd ⟨c * dl, by ring⟩
    have hl := ihL hf.2.1 p XL r YL hpl hll
    have hr := ihR hf.2.2 p XR r YR hpr hrr
    change (if (p : ZMod q) = 0 then 0 else
      movingSignedSpectator value g D left p XL * star (movingSignedSpectator value g D right p XR)) =
      (if (r : ZMod q) = 0 then 0 else
      movingSignedSpectator value g D left r YL * star (movingSignedSpectator value g D right r YR))
    rw [hpq, hl, hr]

theorem movingSlotSpectator_eq_residue {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (hvalue : ∀ i, value i ≠ 0) (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    {n : ℕ} (T : MovingSlotData σ n) (hf : T.Frequencies (· ≠ 0)) (XL XR a b M : ℕ)
    (hI : T.Integral value XL XR)
    (hM : (q : ℤ) * movingSpectatorDenominator value T ∣ (M : ℤ))
    (hL : (XL : ℤ) ≡ (a : ℤ) [ZMOD M]) (hR : (XR : ℤ) ≡ (b : ℤ) [ZMOD M]) :
    movingSlotSpectator value g D T XL XR = movingSignedSpectator value g D T a b := by
  rw [← movingSignedSpectator_nat value hvalue g D T hf XL XR hI]
  exact movingSignedSpectator_modEq value hvalue g D T hf XL XR a b
    (hL.of_dvd hM) (hR.of_dvd hM)

theorem movingSignedSpectator_norm {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (g : ZMod q → ℂ) (D : (ZMod q)ˣ)
    (B : ℝ) (hB : 0 ≤ B) (hg : ∀ z, ‖g z‖ ≤ B)
    {n : ℕ} (T : MovingSlotData σ n) (XL XR : ℤ) :
    ‖movingSignedSpectator value g D T XL XR‖ ≤ B ^ (2 ^ n) := by
  induction T generalizing XL XR with
  | leaf s regular => simpa only [movingSignedSpectator, pow_zero, pow_one] using hg _
  | @node n s CL CR U left right ihL ihR =>
    rw [movingSignedSpectator]
    split_ifs
    · simpa only [norm_zero] using pow_nonneg hB (2 ^ (n + 1))
    · rw [norm_mul, norm_star]
      calc
        _ ≤ B ^ (2 ^ n) * B ^ (2 ^ n) :=
          mul_le_mul (ihL _ _) (ihR _ _) (norm_nonneg _) (pow_nonneg hB _)
        _ = B ^ (2 ^ (n + 1)) := by rw [← pow_add, pow_succ]; congr 1; omega

end Ostmann

end OAI

end
