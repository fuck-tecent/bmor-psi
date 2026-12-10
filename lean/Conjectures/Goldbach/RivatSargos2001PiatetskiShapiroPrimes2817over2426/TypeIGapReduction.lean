import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SmallGap
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.TypeICutoff
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.DiagonalBlock

/-! The mixed small-gap and stationary-mode reduction of the short smooth Type I sum. -/
namespace RivatSargos2001
open Finset
noncomputable section
open scoped Classical

def rsGapBand (D W U v : ℝ) : Prop := D < v ∧ v < W ∧ U ≤ v ∧ v < 2*U
instance (D W U : ℝ) : DecidablePred (rsGapBand D W U) := fun _ => by unfold rsGapBand; infer_instance

private theorem band_indicator (D W v : ℝ) (hD : 0 < D) (z : ℂ) (J : ℕ) :
    (∑ j ∈ range J, if rsGapBand D W (D*2^j) v then z else 0) =
      if D < v ∧ v < W ∧ v < D*2^J then z else 0 := by
  induction J with
  | zero =>
    have h : ¬(D<v ∧ v<W ∧ v<D) := fun h => (not_lt_of_ge h.1.le) h.2.2
    simp [h]
  | succ J ih =>
    rw [sum_range_succ,ih,pow_succ]
    dsimp only [rsGapBand]
    rw [show D*((2:ℝ)^J*2)=2*(D*2^J) by ring]
    have hp : 0 < D*(2:ℝ)^J := by positivity
    have hinc : D*(2:ℝ)^J < 2*(D*2^J) := by linarith
    by_cases h₁ : D < v <;> by_cases h₂ : v < W <;> simp [h₁,h₂]
    by_cases h₃ : v < D*2^J
    · simp [h₃,not_le_of_gt h₃,h₃.trans hinc]
    · simp [h₃,le_of_not_gt h₃]

private theorem bands_abs (K B A : Finset ℕ) (g ξ D W : ℝ) (hD : 0 < D)
    (J : ℕ) (hcover : W ≤ D*2^J) :
    (∑ h ∈ A,∑ k ∈ A, ‖signedGapBlock K B g ξ W h k (fun u => D<u ∧ u<W)‖) ≤
      ∑ j ∈ range J,∑ h ∈ A,∑ k ∈ A,‖signedGapBlock K B g ξ W h k (rsGapBand D W (D*2^j))‖ := by
  have he (h k : ℕ) : signedGapBlock K B g ξ W h k (fun u => D<u ∧ u<W) =
      ∑ j ∈ range J, signedGapBlock K B g ξ W h k (rsGapBand D W (D*2^j)) := by
    unfold signedGapBlock
    rw [sum_comm (s := range J)]
    apply sum_congr rfl
    intro n _
    rw [sum_comm (s := range J)]
    apply sum_congr rfl
    intro r _
    rw [band_indicator _ _ _ hD]
    split_ifs <;> first | rfl | (exfalso; grind)
  simp_rw [he]
  calc
    _ ≤ ∑ h ∈ A,∑ k ∈ A,∑ j ∈ range J,‖signedGapBlock K B g ξ W h k (rsGapBand D W (D*2^j))‖ :=
      sum_le_sum (fun h _ => sum_le_sum (fun k _ => norm_sum_le _ _))
    _ = _ := by rw [sum_comm (s := range J)]; exact sum_congr rfl (fun h _ => sum_comm)

def rsSmallGapCost (g M U : ℝ) :=
  (128+256/(1-g))*(Real.sqrt (2*U)*M^(g/2))+3/(U*g*M^(g-1))

def rsGapCountCost (g U : ℝ) (H N : ℕ) :=
  (4096/g)*(2*U)*H*(N:ℝ)^(2-g)+32*(H:ℝ)*N*logWidth H N

def rsDualBandSum (g ξ D W U : ℝ) (lo hi H N : ℕ) : ℝ :=
  ∑ h ∈ Ico H (2*H),∑ k ∈ Ico H (2*H),
    ‖dualGapBlock (Ioc N (2*N)) lo hi g ξ W h k (rsGapBand D W U)‖

def rsMixedBandCost (g ξ D W U M : ℝ) (lo hi H N : ℕ) : ℝ :=
  if W ≤ U then 0 else if U*(H:ℝ)^2 ≤ (H:ℝ)*(N:ℝ)^g then
    rsGapCountCost g U H N*rsSmallGapCost g M U else
    rsDualBandSum g ξ D W U lo hi H N+rsGapCountCost g U H N*bandTransformError g M U

theorem rsBandTransformError_nonneg {g M U : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hM : 0 < M) (hU : 0 < U) : 0 ≤ bandTransformError g M U := by
  have hC : 0 ≤ transformConstant := by
    unfold transformConstant
    have hh := PSScratch.BProcess.C_sp_nonneg (A2 := 4) (A3 := 8) (A4 := 24) (A5 := 96)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [hh]
  have hx : 1 ≤ 2+(2*U)*M^(g-1) := by
    linarith only [show 0≤(2*U)*M^(g-1) by positivity]
  have hlog := Real.log_nonneg hx
  unfold bandTransformError
  positivity

/-- Treat the positive difference bands according to ΔH² ≤ 1 or ΔH² > 1.
Only the latter retain the sum of stationary modes. -/
theorem rs_typeI_mixed_square {g ξ δ : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) {H N M lo hi : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N)
    (hM : 1 ≤ M) (hlo : M ≤ lo) (hhi : hi ≤ 2*M) (hs : lo < hi) (e : ℕ → ℂ)
    (he : ∀ h ∈ Ico H (2*H), ‖e h‖ ≤ 1) (J : ℕ)
    (hcover : δ*((H:ℝ)*(N:ℝ)^g) ≤ diagonalWidth g H N*2^J) :
    let A := Ico H (2*H)
    let B := Ioc N (2*N)
    let K := Ioc lo hi
    let W := δ*((H:ℝ)*(N:ℝ)^g)
    let D := diagonalWidth g H N
    (∑ m ∈ K, ‖∑ h ∈ A,∑ n ∈ B,e h*typeIPhase ((h:ℝ)*((m:ℝ)*n)^g+(n:ℝ)*ξ)‖)^2 ≤
      (8*(K.card:ℝ)/δ)*((4096/g+32)*(H:ℝ)*N*logWidth H N*K.card+
        2*∑ j ∈ range J,rsMixedBandCost g ξ D W (D*2^j) M lo hi H N) := by
  intro A B K W D
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hw : 0 < W := by dsimp [W]; positivity
  have hD : 0 < D := by
    have ha := Real.log_nonneg (show 1 ≤ 2*(H:ℝ) by linarith)
    have hb := Real.log_nonneg (show 1 ≤ 2*(N:ℝ) by linarith)
    dsimp [D,diagonalWidth,logWidth]
    positivity
  have h := typeI_positive_gap (ξ := ξ) hg hg1.le hδ hδ' hH hN K e he
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply (bands_abs K B A g ξ D W hD J hcover).trans
  apply sum_le_sum
  intro j _
  let U := D*2^j
  have hu : 0 < U := by dsimp [U]; positivity
  let P := rsGapBand D W U
  have hP (u : ℝ) (hp : P u) : U ≤ u ∧ u ≤ 2*U := ⟨hp.2.2.1,hp.2.2.2.le⟩
  change (∑ h ∈ A,∑ k ∈ A,‖signedGapBlock K B g ξ W h k P‖) ≤ rsMixedBandCost g ξ D W U M lo hi H N
  unfold rsMixedBandCost
  split_ifs with hem hsmall
  · have hp (v : ℝ) : ¬P v := fun hv => (not_lt_of_ge (hem.trans hv.2.2.1)) hv.2.1
    simp only [signedGapBlock,ite_eq_right (hp _),sum_const_zero,norm_zero,le_refl]
  · exact small_gap_band_bound hg hg1 hm (by exact_mod_cast hlo) (by exact_mod_cast hhi)
      hs.le hu hw hH hN P hP
  · have hb := dyadic_positive_band_bound (ξ := ξ) (D := D) hg hg1 hm
      (by exact_mod_cast hlo : (M:ℝ) ≤ lo) (by exact_mod_cast hhi : (hi:ℝ) ≤ 2*M)
      (by exact_mod_cast hs : (lo:ℝ)+1 ≤ hi) hw hu H N
    simp only [Nat.floor_natCast] at hb
    apply hb.trans
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right (bandQuadruples_card_le hg hg1.le hu hH hN P hP)
      (rsBandTransformError_nonneg hg hg1 (zero_lt_one.trans_le hm) hu)

end
end RivatSargos2001
