import Mathlib
import Main
import Conjectures.Goldbach.Anon07Local.Smooth333
import Conjectures.Goldbach.Anon07Local.Tail333
import Conjectures.Goldbach.Anon07Local.Minor333
import Conjectures.Goldbach.Anon07Local.Sixth333

/- The additive model and Fourier inversion are from OurGoldbachProofs/anon-manuscript
00 (aeb26a667, Apache-2.0) via Ogp00Joint (5a5d60f9 by cyanseek).
   We include its needed public dependencies here, with adjusted module paths.
   The square shifts range up to X. -/
noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform
namespace Sq333

def empirical (X : ℕ) : Measure (ℤ × ℤ) :=
  ∑ z ∈ rect X, Measure.dirac (val z.1, val (z.1 + z.2^2))

instance (X : ℕ) : IsFiniteMeasure (empirical X) := by unfold empirical; infer_instance

theorem emp_int (X : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : ℤ × ℤ → E) :
    (∫ x, G x ∂empirical X) = ∑ z ∈ rect X, G (val z.1, val (z.1+z.2^2)) := by
  unfold empirical
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac]

theorem emp_mass (X a b : ℕ) : (empirical X).real {((a:ℤ),(b:ℤ))} =
    (((rect X).filter (fun z => z.1.primeFactorsList.length = a ∧
       (z.1+z.2^2).primeFactorsList.length = b)).card : ℝ) := by
  rw [← integral_indicator_one (measurableSet_singleton ((a:ℤ), (b:ℤ))), emp_int]
  simp only [Set.indicator, Set.mem_singleton_iff, Pi.one_apply, Prod.ext_iff,
    val, primeCountVal, bigOmega, Int.natCast_inj, sum_boole]
  rfl

set_option maxHeartbeats 800000 in
theorem joint : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ a b : ℤ,
    |(empirical X).real {(a,b)} - (rect X).card * gaussian2D (U X) a b| ≤
      C * (rect X).card / U X^(4/3:ℝ) := by
  obtain ⟨η,heven,hone,hoff,_⟩ := exists_eps_cutoff
  obtain ⟨B,hB,hf⟩ := minor_pair minor sixth
  obtain ⟨K,hK,hk⟩ := smooth_rect (smooth tail η heven hone hoff)
  let A : ℝ := 1 + ((SchwartzMap.seminorm ℝ 0 0) η)^2
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A*B+K,by positivity,?_⟩
  have rt : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<15/32)).comp Utop
  filter_upwards [hf,hk,rt.eventually_gt_atTop 4,Utop.eventually_ge_atTop 1] with X hfX hkX hr hu
  intro a b
  have hu0 : 0 < U X := by linarith
  have card : (rect X).card = X * X.sqrt := by simp [rect, card_product,Nat.card_Icc]
  have hch (s t : ℝ) (hs : |s| ≤ 1/2) (ht : |t| ≤ 1/2)
      (h : 1 / R X ≤ |s| ∨ 1 / R X ≤ |t|) :
      ‖charFun2D (empirical X) s t‖ ≤ B * (rect X).card / U X^(4/3:ℝ) := by
    unfold charFun2D
    rw [emp_int]
    refine (hfX s t h hs ht).trans ?_
    rw [card,Nat.cast_mul,← mul_assoc]
    have hx := Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (4/3:ℝ) ≤ (↑(4:ℕ):ℝ))
    rw [Real.rpow_natCast] at hx
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hx
  have huns := point_mass_unsmoothing_2D (empirical X) η heven hone hoff hr
    (E := B * (rect X).card / U X^(4/3:ℝ)) (div_nonneg (mul_nonneg hB.le (Nat.cast_nonneg _)) (Real.rpow_nonneg hu0.le _)) hch a b
  have he := hkX a b
  have sm : smoothed2D (empirical X) η (R X) a b =
      ∑ z ∈ rect X, kernel η (R X) a b (val z.1, val (z.1+z.2^2)) := by
    rw [← integral_smoothingKernel2D_eq (empirical X) η (by linarith : 1 ≤ R X) a b, emp_int]
    rfl
  rw [sm] at huns
  have h0 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add huns he)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]
  exact h0.trans_eq (by dsimp [A]; ring)

theorem fac333 {L C m d e : ℝ} (hl : 0 < L) (hd : 0 < d)
    (h : |m-d*(e/(2*π*L))| ≤ C*d/L^(4/3:ℝ)) : |L*m/d-e/(2*π)| ≤ C/L^(1/3:ℝ) := by
  rw [show L*m/d-e/(2*π) = L/d*(m-d*(e/(2*π*L))) by field_simp,
    abs_mul,abs_of_pos (by positivity : 0 < L/d)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L/d)).trans_eq ?_
  rw [show (4/3:ℝ) = 1/3 + 1 by norm_num, Real.rpow_add_one hl.ne']
  field_simp

end Sq333
open Sq333

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.Anon07Local : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let S := (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 (Nat.sqrt X))
    let L := Real.log (Real.log X)
    ∀ a b : ℕ, |L * ((S.filter (fun z => z.1.primeFactorsList.length = a ∧ (z.1+z.2^2).primeFactorsList.length = b)).card : ℝ)/S.card - Real.exp (-(((a : ℝ)-L)^2+((b : ℝ)-L)^2)/(2*L))/(2*Real.pi)| ≤ C/L^(1/3 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := Sq333.joint
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and ((Utop.eventually_gt_atTop 0).and
    (eventually_ge_atTop (1:ℕ))))
  refine ⟨C,hC,N,?_⟩
  intro X hx S L a b
  obtain ⟨ht,hU,hX⟩ := hN X hx
  have hy : 1 ≤ X.sqrt := by rw [Nat.le_sqrt]; omega
  have hc : 0 < ((rect X).card:ℝ) := by
    rw [show (rect X).card = X*X.sqrt by simp [rect,card_product,Nat.card_Icc]]
    positivity
  have ht' := ht a b
  rw [emp_mass, gaussian2D_eq_exp_div hU] at ht'
  push_cast at ht'
  exact fac333 hU hc ht'
end
