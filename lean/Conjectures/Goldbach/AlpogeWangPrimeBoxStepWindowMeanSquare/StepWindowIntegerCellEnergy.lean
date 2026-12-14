import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowDensityBound
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowIntegerSampling

open MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section
namespace StepWindowIntegerCellEnergy

open StepWindowPrimeCellEnergy StepWindowPrimeAdditiveEnergy StepWindowDensityBound

set_option maxHeartbeats 1500000 in
def evaluate (k d : ℕ) (χ : DirichletCharacter ℂ d) (a b : Fin (k+1) → ℝ) : ℝ → ℂ :=
  cumulative (num a b) (node a b) (coeff d χ a b) (rho k d χ a b) ∘ Real.log

set_option maxHeartbeats 1500000 in
theorem atoms_support {k : ℕ} (a b : Fin k → ℝ) (i : Fin (num a b)) :
    atom a b i ∈ atoms a b := ((Fintype.equivFin (↥(atoms a b))).symm i).property

set_option maxHeartbeats 1500000 in
theorem atoms_positive {k : ℕ} (a b : Fin k → ℝ) (i : Fin (num a b)) :
    (0 : ℝ) < ∏ j, (atom a b i j : ℝ) := by
  apply Finset.prod_pos
  intro j _
  have hh := Fintype.mem_piFinset.mp (atoms_support a b i) j
  have hp := (Finset.mem_filter.mp hh).2.1
  exact_mod_cast hp.pos

set_option maxHeartbeats 1500000 in
private theorem same_atoms (N : ℕ) {x : ℝ} (hx : x ∈ Ico (N : ℝ) ((N : ℝ)+1))
    (hN : 0 < N) {k : ℕ} (a b : Fin k → ℝ) (i : Fin (num a b)) :
    node a b i ≤ Real.log x ↔ node a b i ≤ Real.log (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hx' : 0 < x := hN'.trans_le hx.1
  have hp := atoms_positive a b i
  unfold node
  rw [Real.log_le_log_iff hp hx', Real.log_le_log_iff hp hN']
  let m : ℕ := ∏ j, atom a b i j
  have hcast : (m : ℝ) = ∏ j, (atom a b i j : ℝ) := by simp [m]
  rw [← hcast]
  constructor
  · intro hh
    by_contra! hn
    have hz : N < m := by exact_mod_cast hn
    have hz' : (N : ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hz
    linarith [hx.2]
  · exact fun hm => hm.trans hx.1

set_option maxHeartbeats 1500000 in
theorem sample_difference (k d : ℕ) (χ : DirichletCharacter ℂ d)
    (Y a b : Fin (k+1) → ℝ) (hY : ∀ i, 2 ≤ Y i ∧ Y i ≤ a i ∧ b i ≤ 2*Y i)
    (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : x ∈ Ico (N : ℝ) ((N : ℝ)+1)) :
    ‖evaluate k d χ a b x - evaluate k d χ a b N‖ ≤ 1/Real.log 2 := by
  let ρ := rho k d χ a b
  have h' (i : Fin (k+1)) : 2 ≤ a i ∧ b i ≤ 2*∑ j, Y j := by
    have hsum := Finset.single_le_sum (f:=Y) (fun j _ => (by linarith [(hY j).1] : 0 ≤ Y j))
      (Finset.mem_univ i)
    exact ⟨(hY i).1.trans (hY i).2.1,(hY i).2.2.trans (by linarith)⟩
  have hM : 2 ≤ 2*∑ j, Y j := by
    have hh := Finset.single_le_sum (f:=Y) (fun j _ => (by linarith [(hY j).1] : 0 ≤ Y j))
      (Finset.mem_univ (Fin.last k))
    linarith [(hY (Fin.last k)).1]
  have hρ : Integrable ρ := rho_int k d χ a b _ hM h'
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog := Real.log_le_log hN' hx.1
  have he : (∫ s in Iic (Real.log x),ρ s)-(∫ s in Iic (Real.log N),ρ s) =
      ∫ s in Ioc (Real.log N) (Real.log x),ρ s := by
    rw [intervalIntegral.integral_Iic_sub_Iic hρ.integrableOn hρ.integrableOn,
      intervalIntegral.integral_of_le hlog]
  have hf : Finset.univ.filter (fun i => node a b i ≤ Real.log x) =
      Finset.univ.filter (fun i => node a b i ≤ Real.log N) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact same_atoms N hx hN a b i
  unfold evaluate cumulative
  simp only [Function.comp_apply]
  rw [hf]
  let A := ∑ i ∈ Finset.univ.filter (fun i => node a b i ≤ Real.log N), coeff d χ a b i
  change ‖(A - ∫ s in Iic (Real.log x), ρ s) -
    (A - ∫ s in Iic (Real.log N), ρ s)‖ ≤ _
  rw [show A - (∫ s in Iic (Real.log x), ρ s) -
      (A - ∫ s in Iic (Real.log N), ρ s) =
        -((∫ s in Iic (Real.log x),ρ s)-(∫ s in Iic (Real.log N),ρ s)) by abel,
    norm_neg, he]
  exact (model_increment_norm k d χ Y a b hY _ _ hN' hx.1).trans
    (div_le_div_of_nonneg_right (by linarith [hx.2]) (Real.log_pos one_lt_two).le)

set_option maxHeartbeats 1500000 in
theorem integer_energy (k d : ℕ) (χ : DirichletCharacter ℂ d)
    (Y a b : Fin (k+1) → ℝ) (hY : ∀ i, 2 ≤ Y i ∧ Y i ≤ a i ∧ b i ≤ 2*Y i)
    (R h : ℕ) (hR : 0 < R) :
    let f := evaluate k d χ a b
    (∑ i ∈ Finset.range R, ‖f ((R+i+h : ℕ) : ℝ)-f ((R+i : ℕ) : ℝ)‖^2) ≤
      2*(∫ x in Icc (R : ℝ) (2*(R : ℝ)), ‖f (x+(h : ℝ))-f x‖^2) +
        2*(R : ℝ)*(2/Real.log 2)^2 := by
  intro f
  have h' (i : Fin (k+1)) : 2 ≤ a i ∧ b i ≤ 2*∑ j, Y j := by
    have hsum := Finset.single_le_sum (f:=Y) (fun j _ => (by linarith [(hY j).1] : 0 ≤ Y j))
      (Finset.mem_univ i)
    exact ⟨(hY i).1.trans (hY i).2.1,(hY i).2.2.trans (by linarith)⟩
  have hM : 2 ≤ 2*∑ j, Y j := by
    have hh := Finset.single_le_sum (f:=Y) (fun j _ => (by linarith [(hY j).1] : 0 ≤ Y j))
      (Finset.mem_univ (Fin.last k))
    linarith [(hY (Fin.last k)).1]
  have hρ := rho_int k d χ a b _ hM h'
  have mf : Measurable f :=
    (cumulative_measurable _ _ _ _ hρ).comp Real.measurable_log
  obtain ⟨K,hK,hf⟩ := cumulative_bounded _ _ _ _ hρ
  have hf' (x : ℝ) : ‖f x‖ ≤ K := hf (Real.log x)
  let g (x : ℝ) := f (x+(h : ℝ))-f x
  have hInt : IntegrableOn (fun x => ‖g x‖^2) (Icc (R : ℝ) ((R : ℝ)+(R : ℝ))) := by
    have hgm : Measurable g := (mf.comp (measurable_id.add_const _)).sub mf
    have hgg (x : ℝ) : ‖g x‖ ≤ 2*K := (norm_sub_le _ _).trans (by linarith [hf' x,hf' (x+(h : ℝ))])
    apply (integrableOn_const (C := (2*K)^2) measure_Icc_lt_top.ne).mono'
      (hgm.norm.pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgg x) 2
  let sample (i : ℕ) := f ((R+i+h : ℕ) : ℝ)-f ((R+i : ℕ) : ℝ)
  have hpoint (i : ℕ) (_ : i < R) (x : ℝ) (hx : x ∈ Ico ((R : ℝ)+(i : ℝ)) ((R : ℝ)+(i : ℝ)+1)) :
      ‖sample i-g x‖ ≤ 2/Real.log 2 := by
    have h₁ : x+(h : ℝ) ∈ Ico ((R+i+h : ℕ) : ℝ) (((R+i+h : ℕ) : ℝ)+1) := by
      push_cast
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have h₂ : x ∈ Ico ((R+i : ℕ) : ℝ) (((R+i : ℕ) : ℝ)+1) := by simpa only [Nat.cast_add] using hx
    have hb₁ := sample_difference k d χ Y a b hY (R+i+h) (by omega) _ h₁
    have hb₂ := sample_difference k d χ Y a b hY (R+i) (by omega) _ h₂
    change ‖(f ((R+i+h : ℕ) : ℝ)-f ((R+i : ℕ) : ℝ)) -
          (f (x+(h : ℝ))-f x)‖ ≤ _
    rw [show (f ((R+i+h : ℕ) : ℝ)-f ((R+i : ℕ) : ℝ)) -
        (f (x+(h : ℝ))-f x) =
          (f x-f ((R+i : ℕ) : ℝ)) -
          (f (x+(h : ℝ))-f ((R+i+h : ℕ) : ℝ)) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hb₂ hb₁).trans_eq (by ring))
  have hh := StepWindowIntegerSampling.compare (R : ℝ) (2/Real.log 2) R sample g (by positivity) hInt hpoint
  have hR' : (R : ℝ) ≤ (R : ℝ)+(R : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [show (2 : ℝ)*(R : ℝ) = (R : ℝ)+(R : ℝ) by ring, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR']

  simpa only [sample,g,two_mul] using hh

end StepWindowIntegerCellEnergy
end
