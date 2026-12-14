import Conjectures.Legendre.PsiContinuousSquareWindowTransfer.Forcing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace WindowSieve
open Filter Real MeasureTheory

lemma monoPsi : Monotone ψ := by
  intro x y h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h)
  · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma intDef (a b : ℝ) : IntegrableOn (fun x => deficit x ^ 2) (Set.Icc a b) volume := by
  let F := fun x : ℝ => ψ (x+2*√x)
  let G := fun x : ℝ => ψ x + 2*√x
  have hF : Monotone F := fun x y h =>
    monoPsi (add_le_add h (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (by norm_num)))
  have hG : Monotone G := fun x y h => by
    exact add_le_add (monoPsi h) (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (by norm_num))
  have hD : deficit = fun x => F x - G x := by
    ext x
    unfold deficit F G
    ring
  rw [hD]
  let r := |F b - G a| + |F a - G b|
  have hr : IntegrableOn (fun _ => r^2) (Set.Icc a b) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  refine Integrable.mono' hr ((hF.measurable.sub hG.measurable).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  have he : |F x - G x| ≤ r := by
    unfold r
    obtain ⟨ha,hb⟩ := hx
    have h1 := hF ha
    have h2 := hF hb
    have h3 := hG ha
    have h4 := hG hb
    rw [abs_le]
    constructor <;> linarith [neg_le_abs (F a - G b),le_abs_self (F b-G a),
      abs_nonneg (F b-G a),abs_nonneg (F a - G b)]
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) he 2

def region (M : ℕ) := Set.Icc ((M:ℝ)^2) (4*(M:ℝ)^2)

lemma separated {M i j : ℕ} (hi : i ∈ E M) (h : i < j) :
    (i:ℝ)^2 + c*M < (j:ℝ)^2 := by
  have h1 : (M:ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp (memE.mp hi).1).1
  have h2 : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  have h3 := mul_le_mul_of_nonneg_right cle (Nat.cast_nonneg (α := ℝ) M)
  nlinarith [Nat.cast_nonneg (α := ℝ) i,pow_le_pow_left₀ (by positivity) h2 2]

lemma combine (M : ℕ) (h : ∀ n ∈ E M, ∀ x ∈ box M n, (M:ℝ) ≤ |deficit x|) :
    c * (E M).card * (M:ℝ)^3 ≤ ∫ x in region M, (deficit x)^2 := by
  have hs (i : ℕ) (hi : i ∈ E M) : box M i ⊆ region M := by
    intro x hx
    obtain ⟨ha,hb⟩ := hx
    have hh := Finset.mem_Ico.mp (memE.mp hi).1
    refine ⟨(pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hh.1) 2).trans ha,
      hb.trans (separated hi hh.2).le |>.trans ?_⟩
    push_cast
    exact le_of_eq (by ring)
  have hd : Set.PairwiseDisjoint (↑(E M)) (box M) := by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hne with hij|hij
    · exact (separated hi hij).not_ge (hy.1.trans hx.2)
    · exact (separated hj hij).not_ge (hx.1.trans hy.2)
  have hi : IntegrableOn (fun x => (deficit x)^2) (region M) volume := intDef _ _
  have hu : (⋃ i ∈ E M, box M i) ⊆ region M :=
    Set.iUnion₂_subset fun i hi => hs i hi
  have hl (i : ℕ) (hit : i ∈ E M) :
      c*(M:ℝ)^3 ≤ ∫ x in box M i, deficit x ^ 2 := by
    have he : (i:ℝ)^2 ≤ (i:ℝ)^2+c*M :=
      le_add_of_nonneg_right (mul_nonneg cp.le (Nat.cast_nonneg _))
    have hw : IntegrableOn (fun _ => (M:ℝ)^2) (box M i) volume :=
      integrableOn_const isCompact_Icc.measure_ne_top
    refine le_trans ?_ (setIntegral_mono_on hw (hi.mono_set (hs i hit)) measurableSet_Icc ?_)
    · rw [setIntegral_const,box,volume_real_Icc_of_le he,smul_eq_mul]
      exact le_of_eq (by ring)
    · intro x hx
      rw [← sq_abs (deficit x)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h i hit x hx) 2
  have ht := setIntegral_mono_set hi (Eventually.of_forall fun x => sq_nonneg _)
    (Eventually.of_forall (fun _ h => hu h))
  rw [integral_biUnion_finset (s := box M) (E M) (fun _ _ => measurableSet_Icc) hd
    (fun i hit => hi.mono_set (hs i hit))] at ht
  refine le_trans ?_ ((Finset.sum_le_sum hl).trans ht)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end WindowSieve
