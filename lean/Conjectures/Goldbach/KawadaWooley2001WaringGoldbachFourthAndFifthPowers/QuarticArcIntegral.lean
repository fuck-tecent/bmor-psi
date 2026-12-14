import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticArcCover
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDifference

noncomputable section
namespace KawadaWooley.QuarticOuterArcs
open Finset MeasureTheory QuarticDifference QuarticRanges
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical

def outerTail {r : ℕ} (Q : Fin r → ℝ) (x : ℝ) := ∏ i,quarticSum (Q i) x

private theorem kernel_polynomial (P W x : ℝ) : shortKernel P W x =
    genExpSum (fun _ => 1) (fun z : ℕ×ℤ => cubicPhase z.1 z.2) (shifts P W) x := by
  simp [kernel_eq_cubic,genExpSum]

private theorem poly_norm_even {ι : Type*} (φ : ι→ℤ) (S : Finset ι) (x : ℝ) :
    ‖genExpSum (fun _ => 1) φ S (-x)‖ = ‖genExpSum (fun _ => 1) φ S x‖ := by
  rw [←norm_star (genExpSum (fun _ => 1) φ S x),star_genExpSum]
  simp [genExpSum]

private theorem continuous_outerTail {r : ℕ} (Q : Fin r → ℝ) : Continuous (outerTail Q) :=
  continuous_finsetProd _ (fun _ _ => continuous_genExpSum _ _ _)

private theorem outerTail_periodic {r : ℕ} (Q : Fin r → ℝ) (x : ℝ) : outerTail Q (x+1)=outerTail Q x :=
  prod_congr rfl (fun _ _ => periodic_genExpSum _ _ _ x)

private theorem outerTail_even {r : ℕ} (Q : Fin r → ℝ) (x : ℝ) : ‖outerTail Q (-x)‖=‖outerTail Q x‖ := by
  simp only [outerTail,norm_prod]
  exact prod_congr rfl (fun _ _ => poly_norm_even _ _ _)

/-- The exact diagonal plus the norm bound for the truncated shift yields a
one-step mean bound over positive offsets. A smaller local subtraction R is allowed. -/
theorem product_positive_arcs {r : ℕ} (Q : Fin r → ℝ) {P M : ℝ} (hP : 0<P)
    (hQ : ∀ i,0≤Q i ∧ Q i≤M) (J : Finset ℕ) (w : ℕ→ℝ) (l L R : ℝ) (hRL : R≤L)
    (hq : ∀ q∈J,0<q) (hw : ∀ q∈J,0≤w q)
    (hcov : ∀ x∈Set.Icc l (l+1), ‖shortKernel P (r*(2*M)^4) x‖≤L ∨
      ∃ q∈J,∃ a∈coprimeResidues q,x∈Set.Icc ((a:ℝ)/q-w q) ((a:ℝ)/q+w q)) :
    (∫ x in (0:ℝ)..1,‖quarticSum P x*outerTail Q x‖^2) ≤
    (cardinality P+L)*(∫ x in (0:ℝ)..1,‖outerTail Q x‖^2) +
      2*∑ q∈J,∑ a∈coprimeResidues q,∫ β in (0:ℝ)..w q,
        max 0 (‖shortKernel P (r*(2*M)^4) ((a:ℝ)/q+β)‖-R)*‖outerTail Q ((a:ℝ)/q+β)‖^2 := by
  let G := shortKernel P (r*(2*M)^4)
  let T := fun x => ‖outerTail Q x‖^2
  let E := fun (c x : ℝ) => max 0 (‖G x‖-c)*T x
  have hG : Continuous G := by
    dsimp [G]
    simp_rw [show shortKernel P (r*(2*M)^4) = _ from funext (kernel_polynomial P (r*(2*M)^4))]
    exact continuous_genExpSum _ _ _
  have ht : Continuous T := (continuous_outerTail Q).norm.pow 2
  have hE (c : ℝ) : Continuous (E c) := (continuous_const.max (hG.norm.sub continuous_const)).mul ht
  have hEn c x : 0≤E c x := mul_nonneg (le_max_left ..) (sq_nonneg _)
  have hEp : Function.Periodic (E L) 1 := by
    intro x
    dsimp [E,G,T]
    rw [kernel_polynomial,kernel_polynomial,periodic_genExpSum _ _ _ x,outerTail_periodic]
  have hEe x : E L (-x)=E L x := by
    dsimp [E,G,T]
    rw [kernel_polynomial,kernel_polynomial,poly_norm_even,outerTail_even]
  have hEC := QuarticArcCover.positive_cover J w l hq hw (E L) (hE L) (hEn L) hEp hEe
    (fun x hx => (hcov x hx).imp (fun h => by dsimp [E,G];rw [max_eq_left (sub_nonpos.mpr h),zero_mul]) id)
  have hloc : (∫ x in (0:ℝ)..1,E L x) ≤ 2*∑ q∈J,∑ a∈coprimeResidues q,
      ∫ β in (0:ℝ)..w q,E R ((a:ℝ)/q+β) := by
    apply hEC.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum; intro q hq'
    apply sum_le_sum; intro a _
    have hc (c : ℝ) : Continuous (fun β => E c ((a:ℝ)/q+β)) := (hE c).comp (continuous_const.add continuous_id)
    apply intervalIntegral.integral_mono_on (hw q hq') ((hc L).intervalIntegrable ..) ((hc R).intervalIntegrable ..)
    intro β _
    exact mul_le_mul_of_nonneg_right (max_le_max_left _ (sub_le_sub_left hRL _)) (sq_nonneg _)
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun x => G x*(T x:ℂ)) (by norm_num : (0:ℝ)≤1)
  have hreal : (∫ x in (0:ℝ)..1,G x*(T x:ℂ)).re ≤ ∫ x in (0:ℝ)..1,‖G x‖*T x := by
    apply (Complex.re_le_norm _).trans
    simpa only [T,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow,abs_norm] using hnorm
  have hsplit : (∫ x in (0:ℝ)..1,‖G x‖*T x) ≤ L*(∫ x in (0:ℝ)..1,T x)+∫ x in (0:ℝ)..1,E L x := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add (f:=fun x => L*T x) (g:=E L)
      ((continuous_const.mul ht).intervalIntegrable ..) ((hE L).intervalIntegrable ..)]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hG.norm.mul ht).intervalIntegrable ..) (((continuous_const.mul ht).add (hE L)).intervalIntegrable ..)
    intro x _
    change _ ≤ L*T x+max 0 (‖G x‖-L)*T x
    rw [←add_mul]
    have hpoint : ‖G x‖≤L+max 0 (‖G x‖-L) := by linarith only [le_max_right 0 (‖G x‖-L)]
    exact mul_le_mul_of_nonneg_right hpoint (sq_nonneg _)
  rw [show (∫ x in (0:ℝ)..1,‖quarticSum P x*outerTail Q x‖^2)=_ from product_short_shift Q hP hQ]
  change cardinality P*(∫ x in (0:ℝ)..1,T x)+(∫ x in (0:ℝ)..1,G x*(T x:ℂ)).re ≤ _
  rw [add_mul]
  change _ ≤ (cardinality P*(∫ x in (0:ℝ)..1,T x)+L*(∫ x in (0:ℝ)..1,T x))+
    2*∑ q∈J,∑ a∈coprimeResidues q,∫ β in (0:ℝ)..w q,E R ((a:ℝ)/q+β)
  linarith only [hreal,hsplit,hloc]

end KawadaWooley.QuarticOuterArcs
