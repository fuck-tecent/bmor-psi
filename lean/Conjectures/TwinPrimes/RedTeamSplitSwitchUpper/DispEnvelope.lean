import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispAssembly
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispWeightedMain
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Sum
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkErrors
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwo
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispMainPower

section PartDispCombine

open Finset BigOperators SwitchSqrt
open scoped Classical ComplexConjugate

namespace TwinSwitch.Disp

noncomputable section

lemma commonMain_eq_on_support (β : ℕ → ℂ) (M Q R S : ℕ) (V : ℕ → ℂ) (T : Finset ℕ)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0) :
    commonMain β M Q R S V =
      ∑ q ∈ ETwo.qWindow Q, bumpC ((q : ℝ)/Q) *
        ∑ r ∈ T, ∑ s ∈ T, if r.Coprime s then
          β r * conj (β s) * (jointZero M q r s * V q) else 0 := by
  classical
  unfold commonMain mainFactor
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  simp only [Finset.sum_mul, ite_mul, zero_mul, mul_assoc]
  symm
  calc _ = ∑ r ∈ T, ∑ s ∈ bulkT R S, if r.Coprime s then
      β r * (conj (β s) * (jointZero M q r s * V q)) else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_subset hT
        intro s hs hsT
        simp [hz s hs hsT]
    _ = _ := by
        apply Finset.sum_subset hT
        intro r hr hrT
        simp [hz r hr hrT]

lemma fixedZero1_common (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S L : ℕ)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0) :
    fixedZero1 I T β Q M L = commonMain β M Q R S (s1Energy I L) := by
  rw [commonMain_eq_on_support β M Q R S (s1Energy I L) T hT hz]
  simp only [fixedZero1, jointZero]

lemma fixedZero2_common (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S L : ℕ)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0) :
    fixedZero2 I T β Q M L = commonMain β M Q R S (fun q => ∑ i ∈ I, conj (proj I L q i)) := by
  rw [commonMain_eq_on_support β M Q R S _ T hT hz]
  simp only [fixedZero2, jointZero]

lemma commonMain_cancellation (I T : Finset ℕ) (β : ℕ → ℂ) (M Q R S L : ℕ)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hI : ∀ q ∈ ETwo.qWindow Q, ∀ i ∈ I, i.Coprime q) :
    fixedZero1 I T β Q M L - 2 * fixedZero2 I T β Q M L + zero3full I β M Q R S =
      commonMain β M Q R S (fun q => (highVariance I L q : ℂ)) := by
  rw [fixedZero1_common I T β M Q R S L hT hz, fixedZero2_common I T β M Q R S L hT hz,
    zero3full, commonMain_linear]
  unfold commonMain
  apply Finset.sum_congr rfl
  intro q hq
  congr 2
  dsimp only
  have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
  let : NeZero q := ⟨hq0⟩
  have hg : (∑ i ∈ I, conj (proj I L q i)) =
      ∑ b : ZMod q, classCount I b * conj (classPartial I (· ≤ L) b) := by
    rw [sum_classCount_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [proj_eq]
  rw [s1Energy_eq, hg, ← classCount_pair, highVariance, dite_eq_right hq0]
  exact classMain_variance I L (hI q hq)

lemma highBlock_four_bounds (I J T : Finset ℕ) (α β : ℕ → ℂ) {Q M L R S : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hL : 1 ≤ L) (hJ : J ⊆ Icc M (2*M))
    (hTout : T ⊆ bulkT R S) (hT : ∀ t ∈ T, 0 < t ∧ Odd t)
    (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hI : ∀ q ∈ ETwo.qWindow Q, ∀ i ∈ I, i.Coprime q)
    (e₁ e₂ e₃ eV : ℝ)
    (h₁ : ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤ e₁)
    (h₂ : ‖mixedTwo I T β Q M L - fixedZero2 I T β Q M L‖ ≤ e₂)
    (h₃ : ‖smoothThree I β M Q R S - zero3full I β M Q R S‖ ≤ e₃)
    (hV : ‖commonMain β M Q R S (fun q => (highVariance I L q : ℂ))‖ ≤ eV) :
    ‖highBlock I J T α β Q L‖^2 ≤ (2*(M : ℝ)*(∑ q ∈ (Icc Q (2*Q)).filter Odd, ‖α q‖^2)) *
      (eV+e₁+2*e₂+e₃) := by
  classical
  let F : ℕ → ℕ → ℂ := fun q m => ∑ t ∈ T, β t * countRow I (q*t) m
  let G : ℕ → ℕ → ℂ := fun q m => ∑ t ∈ T, β t * dispLow I L (q*t) m
  have hcs := highBlock_cs I J T α β hQ hM hL hT hJ
  change ‖highBlock I J T α β Q L‖^2 ≤ _ *
    (smoothPair Q M G G - 2*smoothPair Q M F G + smoothPair Q M F F).re at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hF : F = fun q m => ∑ t ∈ bulkT R S, β t * countRow I (q*t) m := by
    funext q m
    apply Finset.sum_subset hTout
    intro t ht htT
    simp [hz t ht htT]
  have hS₁ : smoothPair Q M G G = firstOne I T β Q M L := rfl
  have hS₂ : smoothPair Q M F G = mixedTwo I T β Q M L := rfl
  have hS₃ : smoothPair Q M F F = smoothThree I β M Q R S := by
    rw [hF]; rfl
  rw [hS₁,hS₂,hS₃]
  refine (re_linear_le_errors _ _ _ (fixedZero1 I T β Q M L)
    (fixedZero2 I T β Q M L) (zero3full I β M Q R S)).trans ?_
  rw [commonMain_cancellation I T β M Q R S L hTout hz hI]
  linarith

end
end TwinSwitch.Disp

end PartDispCombine

section PartDispFold

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

/-- All prime divisors of this secondary modulus exceed the prescribed cut. -/
def roughModulus (W t : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p

lemma splitWeight_zero_of_not_rough {R S W t : ℕ} (w : ℕ → ℕ → ℂ)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ roughModulus W (r*s) → w r s = 0)
    (ht : ¬ roughModulus W t) : ETwo.splitWeight R S w t = 0 := by
  classical
  unfold ETwo.splitWeight
  apply Finset.sum_eq_zero
  intro s hs
  apply Finset.sum_eq_zero
  intro r hr
  by_cases h : t = r*s
  · exact ite_eq_left h ▸ hw r hr s hs (h ▸ ht)
  · simp [h]

lemma splitWeight_fold (R S : ℕ) (w : ℕ → ℕ → ℂ) (F : ℕ → ℂ)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ Odd (r*s) → w r s = 0) :
    (∑ t ∈ bulkT R S, ETwo.splitWeight R S w t * F t) =
      ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), w r s * F (r*s) := by
  classical
  unfold ETwo.splitWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hodd : Odd (r*s)
  · rw [Finset.sum_eq_single (r*s)]
    · simp
    · intro t _ h; simp [h]
    · intro hn
      obtain ⟨hr₁,hr₂⟩ := Finset.mem_Icc.mp hr
      obtain ⟨hs₁,hs₂⟩ := Finset.mem_Icc.mp hs
      exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_le_mul hr₁ hs₁,
        (Nat.mul_le_mul hr₂ hs₂).trans_eq (by ring)⟩,hodd⟩)).elim
  · rw [hw r hr s hs hodd, zero_mul]
    apply Finset.sum_eq_zero
    intro t ht
    have hneq : t ≠ r*s := fun h => hodd (h ▸ (Finset.mem_filter.mp ht).2)
    simp [hneq]

lemma highBlock_fold (I J : Finset ℕ) (α : ℕ → ℂ) (w : ℕ → ℕ → ℂ)
    (Q R S L : ℕ) (T : Finset ℕ) (hT : T ⊆ bulkT R S)
    (hz : ∀ t ∈ bulkT R S, t ∉ T → ETwo.splitWeight R S w t = 0)
    (ha : ∀ q ∈ Icc Q (2*Q), ¬ Odd q → α q = 0)
    (hw : ∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ Odd (r*s) → w r s = 0) :
    highBlock I J T α (ETwo.splitWeight R S w) Q L =
      ∑ q ∈ Icc Q (2*Q), ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S),
        α q * w r s * highRect I J (q*r*s) L := by
  classical
  unfold highBlock
  calc
    _ = ∑ q ∈ (Icc Q (2*Q)).filter Odd, α q *
        ∑ t ∈ bulkT R S, ETwo.splitWeight R S w t * highRect I J (q*t) L := by
      apply Finset.sum_congr rfl
      intro q _
      congr 1
      apply Finset.sum_subset hT
      intro t ht htT
      simp [hz t ht htT]
    _ = ∑ q ∈ (Icc Q (2*Q)).filter Odd, α q *
        ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), w r s * highRect I J (q*(r*s)) L := by
      apply Finset.sum_congr rfl
      intro q _
      rw [splitWeight_fold R S w (fun t => highRect I J (q*t) L) hw]
    _ = _ := by
      simp only [Finset.mul_sum, ← mul_assoc]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hq'
      simp [ha q hq (fun ho => hq' (Finset.mem_filter.mpr ⟨hq,ho⟩))]

end
end TwinSwitch.Disp

end PartDispFold

section PartDispEnvelope

open Finset
open scoped Classical

namespace TwinSwitch.Disp

def blockErrorPower (A B : ℕ) : ℕ := 2*A + (2^(2*B)+1)

noncomputable def blockConstant (B : ℕ) : ℝ := 120*(3:ℝ)^(2^(2*B)+1)

lemma blockConstant_pos (B : ℕ) : 0 < blockConstant B := by
  unfold blockConstant
  positivity

private lemma block_sqrt_bound {X N Q M L Z F : ℝ} (A b : ℕ)
    (hx : 0 ≤ X) (hn : 0 ≤ N) (hq : 0 < Q) (hm : 0 ≤ M) (hl : 0 < L)
    (hnm : N*M ≤ 3*X) (hf : F ≤ 4*Q*(3*L)^b)
    (hz : Z^2 ≤ 2*M*F * (5*(M*N^2/Q/L^(2*A+b)))) :
    Z ≤ 120*(3:ℝ)^b*X/L^A := by
  have h₁ : 1 ≤ (3:ℝ)^b := one_le_pow₀ (by norm_num)
  have h₂ : 40*(3:ℝ)^b ≤ (40*(3:ℝ)^b)^2 := by
    have h : 1 ≤ 40*(3:ℝ)^b := by linarith
    nlinarith only [h]
  refine le_of_sq_le_sq (hz.trans ?_) (by positivity)
  calc
    _ ≤ 2*M*(4*Q*(3*L)^b) * (5*(M*N^2/Q/L^(2*A+b))) := by gcongr
    _ = 40*3^b*(N*M)^2/(L^A)^2 := by
      rw [pow_add, mul_comm 2 A, pow_mul, mul_pow]
      field_simp
      ring
    _ ≤ (40*3^b)^2*(3*X)^2/(L^A)^2 := by gcongr
    _ = _ := by ring

/-- The four error bounds consume the same logarithmic budget, with the first
column's divisor moment included before extracting the square root. -/
theorem highBlock_envelope (I J T : Finset ℕ) (α β : ℕ → ℂ) (A B : ℕ)
    {X N Q M L R S : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hL : 1 ≤ L) (hJ : J ⊆ Icc M (2*M))
    (hTout : T ⊆ bulkT R S) (hT : ∀ t ∈ T, 0 < t ∧ Odd t)
    (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hI : ∀ q ∈ ETwo.qWindow Q, ∀ i ∈ I, i.Coprime q)
    (hα : ∀ q, ‖α q‖ ≤ (q.divisors.card : ℝ)^B)
    (hlog : 0 < Real.log (X:ℝ)) (hlogQ : 1+Real.log (2*(Q:ℝ)) ≤ 3*Real.log (X:ℝ))
    (hNM : (N:ℝ)*M ≤ 3*(X:ℝ))
    (h₁ : ‖firstOne I T β Q M L - fixedZero1 I T β Q M L‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q/(Real.log X)^blockErrorPower A B)
    (h₂ : ‖mixedTwo I T β Q M L - fixedZero2 I T β Q M L‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q/(Real.log X)^blockErrorPower A B)
    (h₃ : ‖smoothThree I β M Q R S - zero3full I β M Q R S‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q/(Real.log X)^blockErrorPower A B)
    (hV : ‖commonMain β M Q R S (fun q => (highVariance I L q : ℂ))‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q/(Real.log X)^blockErrorPower A B) :
    ‖highBlock I J T α β Q L‖ ≤ blockConstant B * X / (Real.log X)^A := by
  let E := (M:ℝ)*(N:ℝ)^2/Q/(Real.log X)^blockErrorPower A B
  have h := highBlock_four_bounds I J T α β hQ hM hL hJ hTout hT hz hI E E E E h₁ h₂ h₃ hV
  rw [show E+E+2*E+E = 5*E by ring] at h
  have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hq' := Real.log_nonneg (show 1 ≤ 2*(Q:ℝ) by linarith)
  refine block_sqrt_bound A (2^(2*B)+1) (by positivity) (by positivity) (by positivity)
    (by positivity) hlog hNM ?_ h
  exact (firstWeight_divisors α B hQ hα).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogQ _) (by positivity))


lemma block_remove_cap {K L i j e D : ℕ} {C V x δ : ℝ} {z : ℂ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hx : 1 ≤ x) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hi : i ≤ e) (hj : j ≤ e)
    (h : (K:ℝ)^2 * ‖z‖ ≤ V*C*(1+Real.log x)^i*(L:ℝ)^j*x^(-δ))
    (hep : C*(1+Real.log x)^e*(L:ℝ)^e*x^(-δ) ≤ 1/(Real.log x)^D) :
    ‖z‖ ≤ V/(Real.log x)^D := by
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hlog : 1 ≤ 1 + Real.log x := le_add_of_nonneg_right (Real.log_nonneg hx)
  have hK' : 1 ≤ (K:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hK)
  calc
    _ ≤ (K:ℝ)^2*‖z‖ := le_mul_of_one_le_left (norm_nonneg _) hK'
    _ ≤ _ := h
    _ ≤ V*C*(1+Real.log x)^e*(L:ℝ)^e*x^(-δ) := by gcongr
    _ = V*(C*(1+Real.log x)^e*(L:ℝ)^e*x^(-δ)) := by ring
    _ ≤ V*(1/(Real.log x)^D) := mul_le_mul_of_nonneg_left hep hV
    _ = _ := by ring

end TwinSwitch.Disp

end PartDispEnvelope
