import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowPrimeBlock
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowLogRectangles
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSpectralAssembly
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowAdditiveTransfer

open MeasureTheory Finset Set
open scoped BigOperators FourierTransform
noncomputable section
namespace StepWindowPrimeCellEnergy

open scoped Classical
open StepWindowExactEndpoints StepWindowRectangularMellin StepWindowPrimeBlock StepWindowLogRectangles

set_option maxHeartbeats 2500000 in
def atoms {k : ℕ} (a b : Fin k → ℝ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun i => primeIco (a i) (b i))

set_option maxHeartbeats 2500000 in
def num {k : ℕ} (a b : Fin k → ℝ) : ℕ := Fintype.card (↥(atoms a b))

set_option maxHeartbeats 2500000 in
def atom {k : ℕ} (a b : Fin k → ℝ) (i : Fin (num a b)) : Fin k → ℕ :=
  (Fintype.equivFin (↥(atoms a b))).symm i

set_option maxHeartbeats 2500000 in
theorem sum_enum {k : ℕ} (a b : Fin k → ℝ) (g : (Fin k → ℕ) → ℂ) :
    (∑ i : Fin (num a b), g (atom a b i)) = ∑ p ∈ atoms a b, g p := by
  unfold atom num
  have h := ((Fintype.equivFin (↥(atoms a b))).symm).sum_comp
    (fun p : ↥(atoms a b) => g p)
  exact h.trans (Finset.sum_attach (atoms a b) g)

set_option maxHeartbeats 2500000 in
def rho (k d : ℕ) (χ : DirichletCharacter ℂ d) (a b : Fin (k+1) → ℝ) : ℝ → ℂ :=
  if χ = 1 then StepWindowSumPushforward.productDensity k
    (fun i => coordinateFactor (Ico (a i) (b i))) else 0

set_option maxHeartbeats 2500000 in
theorem rho_int (k d : ℕ) (χ : DirichletCharacter ℂ d) (a b : Fin (k+1) → ℝ)
    (M : ℝ) (hM : 2 ≤ M) (hab : ∀ i, 2 ≤ a i ∧ b i ≤ M) :
    Integrable (rho k d χ a b) := by
  classical
  have hs (i : Fin (k+1)) : Ico (a i) (b i) ⊆ Icc 2 M :=
    fun _ h => ⟨(hab i).1.trans h.1,h.2.le.trans (hab i).2⟩
  unfold rho
  split_ifs
  · exact (StepWindowSumPushforward.productDensity_identity k _
      (fun _ => factor_measurable measurableSet_Ico)
      (fun i => factor_integrable measurableSet_Ico hM (hs i))).1
  · exact integrable_zero ℝ ℂ volume

set_option maxHeartbeats 2500000 in
def node {k : ℕ} (a b : Fin k → ℝ) (i : Fin (num a b)) : ℝ :=
  Real.log (∏ j, (atom a b i j : ℝ))

set_option maxHeartbeats 2500000 in
def coeff {k : ℕ} (d : ℕ) (χ : DirichletCharacter ℂ d) (a b : Fin k → ℝ)
    (i : Fin (num a b)) : ℂ :=
  χ ((∏ j, atom a b i j : ℕ) : ZMod d)

set_option maxHeartbeats 2500000 in
private def normalized := StepWindowSpectralAssembly.phase

set_option maxHeartbeats 2500000 in
private theorem standardized (t z : ℝ) :
    normalized (t*z) = StepWindowLogRectangles.phase (2*Real.pi*t) z := by
  unfold normalized StepWindowSpectralAssembly.phase StepWindowLogRectangles.phase
  ring_nf

set_option maxHeartbeats 2500000 in
private theorem spectrum (k d : ℕ) (χ : DirichletCharacter ℂ d) (a b : Fin (k+1) → ℝ)
    (M : ℝ) (hM : 2 ≤ M) (hab : ∀ i, 2 ≤ a i ∧ a i ≤ b i ∧ b i ≤ M) (t : ℝ) :
    (∑ i, coeff d χ a b i * normalized (t*node a b i)) -
      (∫ u : ℝ, rho k d χ a b u * normalized (t*u)) =
      (∏ i, prime d χ (2*Real.pi*t) (a i) (b i)) -
        (if χ = 1 then ∏ i, model (2*Real.pi*t) (a i) (b i) else 0) := by
  classical
  simp_rw [standardized]
  let τ := 2*Real.pi*t
  have hpos (i : Fin (k+1)) (n : ℕ) (hn : n ∈ primeIco (a i) (b i)) : n ≠ 0 := by
    have hb : 0 ≤ b i := by linarith [(hab i).1,(hab i).2.1]
    exact ((left_mem hb).mp hn).1.ne_zero
  have he1 :
      (∑ i, coeff d χ a b i * StepWindowLogRectangles.phase τ (node a b i)) =
        ∏ i, prime d χ τ (a i) (b i) := by
    unfold coeff node prime
    rw [← atom_product d χ τ _ hpos]
    exact sum_enum a b (fun p => χ ((∏ i, p i : ℕ) : ZMod d) *
      twist τ (∏ i, (p i : ℝ)))
  have he2 :
      (∫ u : ℝ, rho k d χ a b u * StepWindowLogRectangles.phase τ u) =
        if χ = 1 then ∏ i, model τ (a i) (b i) else 0 := by
    unfold rho
    split_ifs
    · exact rect_mellin k (fun i => Ico (a i) (b i)) M
        (fun _ => measurableSet_Ico) hM
        (fun i _ hx => ⟨(hab i).1.trans hx.1,hx.2.le.trans (hab i).2.2⟩) τ
    · simp
  rw [he1,he2]

set_option maxHeartbeats 2500000 in
private theorem prime_trivial (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t a b Y : ℝ)
    (hY : 2 ≤ Y) (hB : b ≤ 2*Y) : ‖prime d χ t a b‖ ≤ 3*Y := by
  unfold prime
  calc
    _ ≤ ∑ n ∈ primeIco a b, ‖χ (n : ZMod d)*twist t n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ primeIco a b, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [norm_mul, show ‖twist t n‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one]
      exact χ.norm_le_one _
    _ = ((primeIco a b).card : ℝ) := by simp
    _ ≤ ((⌊b⌋₊ : ℕ) : ℝ)+1 := by
      have h := Finset.card_filter_le (s := Finset.range (⌊b⌋₊+1))
        (p := fun n : ℕ => n.Prime ∧ a ≤ (n : ℝ) ∧ (n : ℝ)<b)
      rw [Finset.card_range] at h
      exact_mod_cast h
    _ ≤ _ := by
      by_cases hb : 0 ≤ b
      · linarith [Nat.floor_le hb]
      · rw [Nat.floor_of_nonpos (le_of_not_ge hb), Nat.cast_zero]
        linarith

set_option maxHeartbeats 2500000 in
private theorem model_trivial (t a b Y : ℝ)
    (hY : 2 ≤ Y) (hA : Y ≤ a) (hab : a ≤ b) (hB : b ≤ 2*Y) :
    ‖model t a b‖ ≤ (12/Real.log (2 : ℝ))*Y := by
  have h := Conjectures.Goldbach.StepWindowOwnedContinuousMellinDecay Y a b t hY hA hab hB
  change ‖∫ y in Set.Ioc a b, twist t y/(Real.log y : ℂ)‖ ≤ _ at h
  rw [← integral_Ico_eq_integral_Ioc] at h
  refine h.trans ?_
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hly := Real.log_le_log (by norm_num : (0:ℝ) < 2) hY
  have habs := abs_nonneg t
  have hd : Real.log (2 : ℝ) ≤ (1+|t|)*Real.log Y := by
    exact hly.trans (le_mul_of_one_le_left (hl.le.trans hly) (by linarith))
  apply (le_trans (div_le_div_of_nonneg_left (by linarith : 0 ≤ 12*Y) hl hd))
  ring_nf
  rfl

set_option maxHeartbeats 2500000 in
private theorem fourierModel_continuous (ρ : ℝ → ℂ) (hρ : Integrable ρ) :
    Continuous (fun t : ℝ => ∫ y : ℝ, ρ y*normalized (t*y)) := by
  have hh : Continuous (𝓕 ρ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hρ
  convert hh using 1
  funext t
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul, mul_comm, normalized, StepWindowSpectralAssembly.phase,
    show -2*Real.pi*y*t = -2*Real.pi*(t*y) by ring]

set_option maxHeartbeats 2500000 in
theorem grh_log_energy (hGRH : GRH) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (k d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (X Z B : ℝ)
        (Y a b : Fin (k+1) → ℝ), 2 ≤ X → 2 ≤ Z → (d : ℝ) ≤ X → 0 ≤ B →
        (∀ i, Z ≤ Y i ∧ Y i ≤ 2*X ∧ Y i ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*Y i) →
        (∏ i, Y i) ≤ X →
        let W := fun u : ℝ =>
          (∑ i ∈ Finset.univ.filter (fun i : Fin (num a b) => node a b i ∈ Ioc u (u+B)),
            coeff d χ a b i) - ∫ y in Ioc u (u+B), rho k d χ a b y
        let P := (C*(1+Real.log (2*X))^3)^(k+1)
        let D := if χ = 1 then (2 : ℝ)^(k+1)-1 else 0
        let G := 12/Real.log (2 : ℝ)
        let Q := 3^(k+1)+G^(k+1)
        Integrable (fun u => ‖W u‖^2) ∧
          (∫ u : ℝ, ‖W u‖^2) ≤
            2*(P*Real.sqrt X)^2*B + 4*(D*P*X/Real.sqrt Z)^2*B^2 + 2*(Q*X)^2/X^3 := by
  classical
  obtain ⟨C,hC,hrect⟩ := rectangle_bound hGRH
  refine ⟨C,hC,?_⟩
  intro k d _ χ X Z B Y a b hX hZ hd hB hY hProd W P D G Q
  let ρ := rho k d χ a b
  let A := P*Real.sqrt X
  let L := D*P*X/Real.sqrt Z
  have hai (i : Fin (k+1)) : 2 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 4*X := by
    obtain ⟨hzi,hyx,hyai,habi,hbi⟩ := hY i
    exact ⟨hZ.trans (hzi.trans hyai),habi,by linarith⟩
  have hρ : Integrable ρ := rho_int k d χ a b (4*X) (by linarith)
    (fun i => ⟨(hai i).1,(hai i).2.2⟩)
  have hC0 : 0 ≤ C := by linarith
  have hlog : 0 ≤ Real.log (2*X) := Real.log_nonneg (by linarith)
  have hA : 0 ≤ A := by dsimp [A,P]; positivity
  have hD : 0 ≤ D := by
    by_cases hc : χ = 1
    · simp only [D,ite_eq_left hc]
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    · simp only [D,ite_eq_right hc,le_refl]
  have hL : 0 ≤ L := by dsimp [L,P]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hbdd (t : ℝ) :
      ‖(∑ i, coeff d χ a b i*normalized (t*node a b i)) -
        ∫ y : ℝ, ρ y*normalized (t*y)‖ ≤ Q*X := by
    rw [spectrum k d χ a b (4*X) (by linarith) hai t]
    have hb1 :
        ‖∏ i, prime d χ (2*Real.pi*t) (a i) (b i)‖ ≤ (3 : ℝ)^(k+1)*X := by
      rw [norm_prod]
      calc
        _ ≤ ∏ i, (3*Y i) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
          prime_trivial d χ _ _ _ _ (hZ.trans (hY i).1) (hY i).2.2.2.2)
        _ = 3^(k+1)*(∏ i, Y i) := by simp [prod_mul_distrib]
        _ ≤ _ := by gcongr
    have hb2 :
        ‖if χ = 1 then ∏ i, model (2*Real.pi*t) (a i) (b i) else 0‖ ≤ G^(k+1)*X := by
      split_ifs
      · rw [norm_prod]
        calc
          _ ≤ ∏ i, (G*Y i) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
            model_trivial _ _ _ _ (hZ.trans (hY i).1) (hY i).2.2.1
              (hY i).2.2.2.1 (hY i).2.2.2.2)
          _ = G^(k+1)*(∏ i, Y i) := by simp [prod_mul_distrib]
          _ ≤ _ := by gcongr
      · simpa using mul_nonneg (pow_nonneg hG _) (by linarith : 0 ≤ X)
    refine (norm_sub_le _ _).trans ?_
    have haQ : (3 : ℝ)^(k+1)*X+G^(k+1)*X = Q*X := by
      change (3 : ℝ)^(k+1)*X+G^(k+1)*X = (3^(k+1)+G^(k+1))*X
      ring
    rw [← haQ]
    by_cases hc : χ = 1
    · simp only [ite_eq_left hc] at hb2 ⊢
      exact add_le_add hb1 hb2
    · simp only [ite_eq_right hc] at hb2 ⊢
      exact add_le_add hb1 hb2
  have hloc (t : ℝ) (ht : |t| ≤ X^3) :
      ‖(∑ i, coeff d χ a b i*normalized (t*node a b i)) -
        ∫ y : ℝ, ρ y*normalized (t*y)‖ ≤ A+L/(1+|t|) := by
    rw [spectrum k d χ a b (4*X) (by linarith) hai t]
    have hτ : |2*Real.pi*t| = (2*Real.pi)*|t| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have hτmax : |2*Real.pi*t| ≤ 8*X^3 := by
      rw [hτ]
      calc
        _ ≤ (2*Real.pi)*X^3 := mul_le_mul_of_nonneg_left ht (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
    have hτmin : |t| ≤ |2*Real.pi*t| := by
      rw [hτ]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
    have hb := hrect (k+1) d χ X Z (2*Real.pi*t) Y a b (by omega) hX hZ hd hτmax hY hProd
    by_cases hc : χ = 1
    · simp only [ite_eq_left hc] at hb ⊢
      refine hb.trans ?_
      have hDe : D = (2 : ℝ)^(k+1)-1 := by simp only [D,ite_eq_left hc]
      rw [← hDe]
      change A + D*P*X/(Real.sqrt Z*(1+|2*Real.pi*t|)) ≤ A+L/(1+|t|)
      apply add_le_add_right
      rw [← div_div]
      exact div_le_div_of_nonneg_left hL (by positivity) (by linarith)
    · simp only [ite_eq_right hc] at hb ⊢
      refine hb.trans ?_
      change A+0 ≤ A+L/(1+|t|)
      exact add_le_add_right (div_nonneg hL (by positivity)) _
  have hf : Continuous (fun t : ℝ => (∑ i, coeff d χ a b i*normalized (t*node a b i)) -
      ∫ y : ℝ, ρ y*normalized (t*y)) := by
    apply Continuous.sub _ (fourierModel_continuous ρ hρ)
    refine continuous_finsetSum _ fun i _ => ?_
    unfold normalized StepWindowSpectralAssembly.phase
    fun_prop
  exact StepWindowSpectralAssembly.logWindowSquaredBound (num a b) (node a b)
    (coeff d χ a b) ρ B (X^3) A L (Q*X) hB (by positivity) hA hL (by positivity)
    hρ hf hbdd hloc

end StepWindowPrimeCellEnergy
end
