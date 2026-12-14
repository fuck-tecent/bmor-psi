import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedGrhSingleMellinMainTerm
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedContinuousMellinDecay
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedMellinProductRemainder
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowExactEndpoints
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowRectangularMellin

open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace StepWindowPrimeBlock

open StepWindowExactEndpoints StepWindowRectangularMellin

set_option maxHeartbeats 1500000 in
def GRH : Prop := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
  0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

set_option maxHeartbeats 1500000 in
def prime (d : ℕ) (χ : DirichletCharacter ℂ d) (t a b : ℝ) : ℂ :=
  ∑ n ∈ primeIco a b, χ (n : ZMod d)*twist t (n : ℝ)

set_option maxHeartbeats 1500000 in
def model (t a b : ℝ) : ℂ :=
  ∫ y in Set.Ico a b, twist t y/(Real.log y : ℂ)

set_option maxHeartbeats 1500000 in
private theorem twist_unit (t x : ℝ) : ‖twist t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

set_option maxHeartbeats 1500000 in
theorem one_factor (hGRH : GRH) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (X Y a b t : ℝ) (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      2 ≤ X → 2 ≤ Y → Y ≤ 2*X → Y ≤ a → a ≤ b → b ≤ 2*Y →
      (d : ℝ) ≤ X → |t| ≤ 8*X^3 →
      ‖prime d χ t a b - (if χ = 1 then model t a b else 0)‖ ≤
        C * Real.sqrt Y * (1+Real.log (2*X))^3 := by
  classical
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.StepWindowOwnedGrhSingleMellinMainTerm hGRH
  refine ⟨C+2, by linarith, ?_⟩
  intro X Y a b t d _ χ hX hY hYx hYa hab hbY hd ht
  let f (p : ℕ) : ℂ := χ (p : ZMod d)*twist t (p : ℝ)
  have hfa (p : ℕ) : ‖f p‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_mul, twist_unit, mul_one]
    exact χ.norm_le_one _
  have ha : 0 ≤ a := by linarith
  have he := norm_prime_endpoints a b ha hab f hfa
  have h0 := h X Y a b t d χ hX hY hYx hYa hab hbY hd ht
  let m : ℂ := if χ = 1 then model t a b else 0
  have hm :
      m = (if χ = 1 then ∫ y in Set.Ioc a b, twist t y/(Real.log y : ℂ) else 0) := by
    simp only [m,model,integral_Ico_eq_integral_Ioc]
  change ‖(∑ p ∈ primeIoc a b, f p) -
      (if χ = 1 then ∫ y in Set.Ioc a b, twist t y/(Real.log y : ℂ) else 0)‖ ≤ _ at h0
  rw [← hm] at h0
  let L := 1+Real.log (2*X)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hsq : 1 ≤ Real.sqrt Y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hLV : 1 ≤ Real.sqrt Y * L^3 :=
    one_le_mul_of_one_le_of_one_le hsq (one_le_pow₀ hL)
  calc
    _ = ‖((∑ p ∈ primeIco a b, f p)-(∑ p ∈ primeIoc a b, f p))+
        ((∑ p ∈ primeIoc a b, f p)-m)‖ := by
      congr 1
      change (∑ p ∈ primeIco a b, f p)-m = _
      abel
    _ ≤ 2 + C*Real.sqrt Y*L^3 := (norm_add_le _ _).trans (add_le_add he h0)
    _ ≤ _ := by
      change 2 + C*Real.sqrt Y*L^3 ≤ (C+2)*Real.sqrt Y*L^3
      nlinarith only [hLV]

set_option maxHeartbeats 1500000 in
theorem rectangle_bound (hGRH : GRH) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (k d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (X Z t : ℝ) (Y a b : Fin k → ℝ),
      0 < k → 2 ≤ X → 2 ≤ Z → (d : ℝ) ≤ X → |t| ≤ 8*X^3 →
      (∀ i, Z ≤ Y i ∧ Y i ≤ 2*X ∧ Y i ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*Y i) →
      (∏ i, Y i) ≤ X →
      let K := C*(1+Real.log (2*X))^3
      ‖(∏ i, prime d χ t (a i) (b i)) -
          (if χ = 1 then ∏ i, model t (a i) (b i) else 0)‖ ≤
        K^k*Real.sqrt X +
          (if χ = 1 then ((2 : ℝ)^k-1)*K^k*X/(Real.sqrt Z*(1+|t|)) else 0) := by
  classical
  obtain ⟨C,hC,hpr⟩ := one_factor hGRH
  let G := 12/Real.log (2 : ℝ)
  let G' := max (max C G) 1
  have hg : 1 ≤ G' := le_max_right ..
  refine ⟨G',hg,?_⟩
  intro k d _ χ X Z t Y a b hk hX hZ hd ht hy hprod
  let L := 1+Real.log (2*X)
  let K := G'*L^3
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hL' : 1 ≤ L^3 := one_le_pow₀ hL
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hg hL'
  have hCG : C ≤ G' := (le_max_left _ _).trans (le_max_left _ _)
  have hGG : G ≤ G' := (le_max_right _ _).trans (le_max_left _ _)
  have hGK : G' ≤ K := le_mul_of_one_le_right (by linarith) hL'
  let M (i : Fin k) := model t (a i) (b i)
  let p := decide (χ = 1)
  let E (i : Fin k) := prime d χ t (a i) (b i)-(if p then M i else 0)
  have herr (i : Fin k) : ‖E i‖ ≤ K*Real.sqrt (Y i) := by
    obtain ⟨hZi,hYx,hYa,hab,hbY⟩ := hy i
    have hYi : 2 ≤ Y i := hZ.trans hZi
    have hn := hpr X (Y i) (a i) (b i) t d χ hX hYi hYx hYa hab hbY hd ht
    have hrew : E i = prime d χ t (a i) (b i)-(if χ = 1 then M i else 0) := by
      simp only [E,p,decide_eq_true_eq]
    rw [hrew]
    unfold M
    have hh := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCG (Real.sqrt_nonneg (Y i))) (by positivity : 0 ≤ L^3))
    exact (show _ ≤ C*Real.sqrt (Y i)*L^3 from hn).trans (by
      dsimp only [K]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hh)
  have hmod (i : Fin k) : ‖M i‖ ≤ K*Y i/(1+|t|) := by
    obtain ⟨hZi,_,hYa,hab,hbY⟩ := hy i
    have hYi : 2 ≤ Y i := hZ.trans hZi
    have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
    have hly : Real.log (2 : ℝ) ≤ Real.log (Y i) := Real.log_le_log (by norm_num) hYi
    have hdec := Conjectures.Goldbach.StepWindowOwnedContinuousMellinDecay
      (Y i) (a i) (b i) t hYi hYa hab hbY
    change ‖∫ y in Set.Ioc (a i) (b i), twist t y/(Real.log y : ℂ)‖ ≤ _ at hdec
    rw [← integral_Ico_eq_integral_Ioc] at hdec
    refine hdec.trans ?_
    change 12*Y i/((1+|t|)*Real.log (Y i)) ≤ K*Y i/(1+|t|)
    calc
      _ ≤ 12*Y i/((1+|t|)*Real.log 2) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (mul_le_mul_of_nonneg_left hly (by positivity))
      _ = G*Y i/(1+|t|) := by dsimp [G]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hGG.trans hGK) (by linarith)) (by positivity)
  have hi (i : Fin k) : (if p then M i else 0)+E i = prime d χ t (a i) (b i) := by
    dsimp [E]
    abel
  have h := Conjectures.Goldbach.StepWindowOwnedMellinProductRemainder
    k Y M E X Z K K t p hk (by linarith) hK hK (fun i => (hy i).1) hprod herr hmod
  simp_rw [hi, max_self, p, decide_eq_true_eq] at h
  exact h

end StepWindowPrimeBlock
end
