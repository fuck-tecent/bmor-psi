import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle002
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle026
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle037

section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical
noncomputable section

variable {I L M X Y : Type*} [Fintype I] [Fintype L] [Fintype M]
  [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

set_option maxHeartbeats 1500000 in
private theorem cell_mass (T : CellTable μ I L) (p : L) :
    μ.real (T.region p) = T.area := by
  rw [Measure.real,T.volume,ENNReal.toReal_ofReal T.area_pos.le]

set_option maxHeartbeats 1500000 in
private theorem cell_finite (T : CellTable μ I L) (p : L) : μ (T.region p) < ∞ := by
  rw [T.volume]
  exact ENNReal.ofReal_lt_top

set_option maxHeartbeats 1500000 in
theorem cellAverage_error (T : CellTable μ I L) (S : CellTable ν I M)
    (K : X → Y → ℂ) (p : L) (q : M) (k : ℂ) (δ : ℝ)
    (hY : ∀ x, IntegrableOn (K x) (S.region q) ν)
    (hX : IntegrableOn (fun x => ∫ y in S.region q, K x y ∂ν) (T.region p) μ)
    (he : ∀ x ∈ T.region p, ∀ y ∈ S.region q, ‖K x y-k‖ ≤ δ) :
    ‖cellAverage T S K p q-((T.area*S.area:ℝ):ℂ)*k‖ ≤ T.area*S.area*δ := by
  have hh (x : X) (hx : x ∈ T.region p) :
      ‖(∫ y in S.region q, K x y ∂ν)-(S.area:ℂ)*k‖ ≤ δ*S.area := by
    have h := norm_setIntegral_le_of_norm_le_const (cell_finite S q) (he x hx)
    rw [integral_sub (hY x) (integrableOn_const (cell_finite S q).ne),
      setIntegral_const,cell_mass S q,Complex.real_smul] at h
    exact h
  have h := norm_setIntegral_le_of_norm_le_const (cell_finite T p) hh
  rw [integral_sub hX (integrableOn_const (cell_finite T p).ne),
    setIntegral_const,cell_mass T p,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul] at h
  exact h.trans_eq (by ring)

set_option maxHeartbeats 1500000 in
theorem finitePair_sub {H K : L → M → ℂ} (f : L → ℂ) (g : M → ℂ) :
    finitePair (fun p q => H p q-K p q) f g = finitePair H f g-finitePair K f g := by
  simp only [finitePair,mul_sub,sum_sub_distrib]

set_option maxHeartbeats 1500000 in
theorem finitePair_const (z : ℂ) (H : L → M → ℂ) (f : L → ℂ) (g : M → ℂ) :
    finitePair (fun p q => z*H p q) f g = z*finitePair H f g := by
  unfold finitePair
  simp only [mul_sum]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

set_option maxHeartbeats 1500000 in
private theorem sum_norm_bound {P : Type*} [Fintype P] (f : P → ℂ) :
    (∑ p, ‖f p‖) ≤ sqrt (Fintype.card P:ℝ)*sqrt (∑ p, ‖f p‖^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset P)
    (fun p => ‖f p‖) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul] at h
  have hc : (0:ℝ)≤Fintype.card P := by positivity
  have ho : 0 ≤ ∑ p, ‖f p‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow,sq_sqrt hc,sq_sqrt ho,mul_comm]
  exact h

set_option maxHeartbeats 1500000 in
theorem finitePair_error (H : L → M → ℂ) (f : L → ℂ) (g : M → ℂ) (δ : ℝ)
    (hδ : 0≤δ) (hH : ∀ p q, ‖H p q‖≤δ) :
    ‖finitePair H f g‖ ≤
      δ*(sqrt (Fintype.card L:ℝ)*sqrt (Fintype.card M:ℝ))*
        (sqrt (∑ p, ‖f p‖^2)*sqrt (∑ q, ‖g q‖^2)) := by
  unfold finitePair
  refine (norm_sum_le _ _).trans ?_
  have h (p : L) : ‖∑ q, conj (f p)*g q*H p q‖ ≤ δ*‖f p‖ * ∑ q, ‖g q‖ := by
    apply (norm_sum_le _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    simp only [norm_mul,Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_left (hH p q) (by positivity)).trans_eq (by ring)
  refine (sum_le_sum (fun p _ => h p)).trans ?_
  have he : (∑ p, δ*‖f p‖ * ∑ q, ‖g q‖) = δ*(∑ p, ‖f p‖)*(∑ q, ‖g q‖) := by
    calc
      _ = (∑ p, δ*‖f p‖)*(∑ q, ‖g q‖) := (sum_mul ..).symm
      _ = _ := by rw [show (∑ p, δ*‖f p‖) = δ*(∑ p, ‖f p‖) from (mul_sum ..).symm]
  rw [he,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (sum_norm_bound f) (sum_norm_bound g) (by positivity) (by positivity)) hδ).trans_eq
    (by ring)

set_option maxHeartbeats 1500000 in
theorem finitePair_triangle (H H' : L → M → ℂ) (f : L → ℂ) (g : M → ℂ) :
    ‖finitePair H' f g‖ ≤ ‖finitePair H f g‖+‖finitePair (fun p q => H' p q-H p q) f g‖ := by
  rw [finitePair_sub]
  exact norm_le_insert' _ _



end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real SmoothPred.D5
open scoped ENNReal BigOperators Interval Classical
noncomputable section

def correlArg (x y : Real3) : ℝ := x.1*y.2.1-x.2.1*y.1-x.2.2+y.2.2

def realWindow (P : ℝ) (W : Real3 → Real3 → ℂ) (x y : Real3) : ℂ :=
  W x y * (∫ ξ in -P..P, e (ξ*correlArg x y))

theorem wave_lipschitz (x y : ℝ) : ‖e x-e y‖ ≤ (2*Real.pi)*|x-y| := by
  have hfactor : e x-e y = (e (x-y)-1)*e y := by
    rw [sub_mul,one_mul,← e_add,sub_add_cancel]
  rw [hfactor,norm_mul,e_norm,mul_one]
  unfold e
  have hm : ‖Complex.exp (Complex.I * ((2*Real.pi*(x-y) : ℝ) : ℂ)) - 1‖ ≤
      ‖2*Real.pi*(x-y)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
  exact hm.trans_eq (by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2*Real.pi)])

private theorem continuous_wave_mul (a : ℝ) : Continuous (fun ξ : ℝ => e (ξ*a)) := by
  unfold e
  fun_prop

theorem intWave_bound {P a : ℝ} (hP : 0 ≤ P) :
    ‖(∫ ξ in -P..P, e (ξ*a))‖ ≤ 2*P := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (a:= -P) (b:=P) (C:=1) (f:=fun ξ => e (ξ*a)) (fun _ _ => (e_norm _).le)).trans_eq ?_
  rw [one_mul,show P-(-P)=2*P by ring,abs_of_nonneg (show (0:ℝ)≤2*P by positivity)]

theorem intWave_lipschitz {P a b : ℝ} (hP : 0 ≤ P) :
    ‖(∫ ξ in -P..P, e (ξ*a))-(∫ ξ in -P..P, e (ξ*b))‖ ≤ 4*Real.pi*P^2*|a-b| := by
  rw [← intervalIntegral.integral_sub ((continuous_wave_mul a).intervalIntegrable (-P) P)
    ((continuous_wave_mul b).intervalIntegrable (-P) P)]
  have harg (ξ : ℝ) (hξ : ξ ∈ uIoc (-P) P) : ‖e (ξ*a)-e (ξ*b)‖ ≤ 2*Real.pi*P*|a-b| := by
    have hP' : -P ≤ P := by linarith
    have hξ' : |ξ| ≤ P := by
      rw [uIoc_of_le hP'] at hξ
      exact abs_le.mpr ⟨hξ.1.le,hξ.2⟩
    refine (wave_lipschitz _ _).trans ?_
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξ' (abs_nonneg _)) (by positivity)).trans_eq (by ring)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:= -P) (b:=P) (C:=2*Real.pi*P*|a-b|) (f:=fun ξ => e (ξ*a)-e (ξ*b)) harg
  refine h.trans_eq ?_
  rw [show P-(-P)=2*P by ring,abs_of_nonneg (show (0:ℝ)≤2*P by positivity)]
  ring

theorem realWindow_lipschitz {P M Werr Gerr : ℝ} (hP : 0 ≤ P)
    {W : Real3 → Real3 → ℂ} {x y x' y' : Real3}
    (hM : ‖W x' y'‖ ≤ M) (hW : ‖W x y-W x' y'‖ ≤ Werr)
    (harg : |correlArg x y-correlArg x' y'| ≤ Gerr) :
    ‖realWindow P W x y - realWindow P W x' y'‖ ≤ 2*P*Werr+4*Real.pi*P^2*M*Gerr := by
  let A := ∫ ξ in -P..P, e (ξ*correlArg x y)
  let B := ∫ ξ in -P..P, e (ξ*correlArg x' y')
  have heq : realWindow P W x y - realWindow P W x' y' =
      (W x y-W x' y')*A+W x' y'*(A-B) := by dsimp [realWindow,A,B]; ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hwa := mul_le_mul hW (intWave_bound (a:=correlArg x y) hP) (norm_nonneg _) ((norm_nonneg _).trans hW)
  have hwbe := (intWave_lipschitz (a:=correlArg x y) (b:=correlArg x' y') hP).trans
    (mul_le_mul_of_nonneg_left harg (by positivity))
  have hwb := mul_le_mul hM hwbe (norm_nonneg _) ((norm_nonneg _).trans hM)
  change ‖W x y-W x' y'‖*‖A‖+‖W x' y'‖*‖A-B‖ ≤ _
  exact (add_le_add hwa hwb).trans_eq (by ring)

def pointBound (C : ℝ) (x : Real3) : Prop := |x.1| ≤ C ∧ |x.2.1| ≤ C ∧ |x.2.2| ≤ C
def pointDiff (d : ℝ) (x x' : Real3) : Prop :=
  |x.1-x'.1| ≤ d ∧ |x.2.1-x'.2.1| ≤ d ∧ |x.2.2-x'.2.2| ≤ d

private theorem prod_diff {C d a b a' b' : ℝ} (ha : |a|≤C) (hb : |b'|≤C)
    (hx : |a-a'|≤d) (hy : |b-b'|≤d) :
    |a*b-a'*b'|≤2*C*d := by
  rw [show a*b-a'*b' = a*(b-b')+b'*(a-a') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have H₁ := mul_le_mul ha hy (abs_nonneg _) (by linarith [abs_nonneg a])
  have H₂ := mul_le_mul hb hx (abs_nonneg _) (by linarith [abs_nonneg b'])
  linarith

theorem correlArg_diff {C d : ℝ} {x y x' y' : Real3}
    (hx : pointBound C x) (hy : pointBound C y')
    (hxx : pointDiff d x x') (hyy : pointDiff d y y') :
    |correlArg x y-correlArg x' y'| ≤ (4*C+2)*d := by
  unfold correlArg
  rw [show (x.1*y.2.1-x.2.1*y.1-x.2.2+y.2.2) -
      (x'.1*y'.2.1-x'.2.1*y'.1-x'.2.2+y'.2.2) =
      (((x.1*y.2.1-x'.1*y'.2.1)-(x.2.1*y.1-x'.2.1*y'.1)) -
        (x.2.2-x'.2.2))+(y.2.2-y'.2.2) by ring]
  refine (abs_add_le _ _).trans ?_
  have h₁ := prod_diff hx.1 hy.2.1 hxx.1 hyy.2.1
  have h₂ := prod_diff hx.2.1 hy.1 hxx.2.1 hyy.1
  have h₃ := (abs_sub _ _).trans (add_le_add h₁ h₂)
  have h₄ := (abs_sub _ _).trans (add_le_add h₃ hxx.2.2)
  exact (add_le_add h₄ hyy.2.2).trans_eq (by ring)

theorem realWindow_grid_error {R : ℕ} {A C B P M S L : ℝ} (hB : 1≤B)
    (hA : B^((1:ℝ)/10) ≤ A) (hC : B^((1:ℝ)/10)≤C) (hP : 0≤P)
    (W : Real3 → Real3 → ℂ) {p q : Pos3} {x y : Real3}
    (hx : x∈gridCell R A C B p) (hy : y∈gridCell R A C B q)
    (hb1 : pointBound S x) (hb2 : pointBound S (anchor A C B q))
    (hM : ‖W (anchor A C B p) (anchor A C B q)‖≤M)
    (hL : ‖W x y-W (anchor A C B p) (anchor A C B q)‖ ≤ L*((R:ℝ)*B^(-(1:ℝ)/10))) :
    ‖realWindow P W x y-realWindow P W (anchor A C B p) (anchor A C B q)‖ ≤
      (2*P*L+4*Real.pi*P^2*M*(4*S+2))*((R:ℝ)*B^(-(1:ℝ)/10)) := by
  have ha := correlArg_diff hb1 hb2 (gridCell_mesh hB hA hC hx) (gridCell_mesh hB hA hC hy)
  exact (realWindow_lipschitz hP hM hL ha).trans_eq (by ring)



end
end SmoothPred.M3

end


section
namespace SmoothPred.M2GramSupport

open scoped BigOperators
open Finset SmoothPred.M6Elimination

noncomputable section

variable {n m q : ℕ} [NeZero n] [NeZero m] [NeZero q]

def qGate (x y : Row q) : ℝ :=
  if y.2 = x.2 - SmoothPred.M2DetBridge.det x.1 y.1 then 1 else 0

omit [NeZero q] in
private theorem qGate_nonneg (x y : Row q) : 0 ≤ qGate x y := by unfold qGate; positivity

theorem sum_cast_fibre (h : n = m*q) (c : ZMod q) :
    (∑ u : ZMod n, if (ZMod.cast u : ZMod q) = c then (1 : ℝ) else 0) = (m : ℝ) := by
  let E := radixEquiv h
  calc
    _ = ∑ p : ZMod q × ZMod m, if (ZMod.cast (E p) : ZMod q) = c then (1 : ℝ) else 0 :=
      (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
    _ = ∑ a : ZMod q, ∑ _i : ZMod m, if a = c then (1 : ℝ) else 0 := by
      simp only [Fintype.sum_prod_type]
      apply Fintype.sum_congr
      intro a
      apply Fintype.sum_congr
      intro i
      change (if (ZMod.cast (radix (n:=n) a i) : ZMod q) = c then (1 : ℝ) else 0) = _
      rw [cast_radix h]
    _ = _ := by simp [ZMod.card,nsmul_eq_mul,Finset.sum_ite_eq']

private theorem sum_a_qGate (h : n = m*q) (x : Row q) (l : ZMod q × ZMod q) :
    (∑ a : ZMod n, qGate x (l,ZMod.cast a)) = (m : ℝ) :=
  sum_cast_fibre h (x.2-SmoothPred.M2DetBridge.det x.1 l)

private theorem sum_b_qGate (h : n = m*q) (y : Row q) (l : ZMod q × ZMod q) :
    (∑ b : ZMod n, qGate (l,ZMod.cast b) y) = (m : ℝ) := by
  have heq (b : ZMod n) : y.2 = (ZMod.cast b : ZMod q)-SmoothPred.M2DetBridge.det l y.1 ↔
      (ZMod.cast b : ZMod q) = y.2+SmoothPred.M2DetBridge.det l y.1 := by
    rw [eq_sub_iff_add_eq,eq_comm]
  simp_rw [qGate, heq]
  exact sum_cast_fibre h (y.2+SmoothPred.M2DetBridge.det l y.1)

def gateSum (x y : Row q) : ℝ :=
  ∑ s : ZMod n, ∑ t : ZMod n, ∑ a : ZMod n,
    qGate x ((ZMod.cast s,ZMod.cast t),ZMod.cast a) *
      qGate y ((ZMod.cast s,ZMod.cast t),ZMod.cast a)

theorem norm_gram_le_gates (P : Row q → Row q → ℂ)
    (hP : ∀ x y, ‖P x y‖ ≤ qGate x y) (r : ZMod n) (x y : Row n) :
    ‖m2Gram P r x y‖ ≤ (q : ℝ)^2 * gateSum (n:=n) (reduceRow q x) (reduceRow q y) / (n : ℝ)^3 := by
  unfold m2Gram
  rw [norm_div, norm_pow, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs :
      (∑ a : ZMod n, ∑ s : ZMod n, ∑ t : ZMod n,
        ‖m2Kernel P r x ((s,t),a)*star (m2Kernel P r y ((s,t),a))‖) =
      ∑ s : ZMod n, ∑ t : ZMod n, ∑ a : ZMod n,
        ‖m2Kernel P r x ((s,t),a)*star (m2Kernel P r y ((s,t),a))‖ := by
    rw [Finset.sum_comm]
    apply Fintype.sum_congr
    intro s
    exact Finset.sum_comm
  calc
    _ ≤ ∑ a : ZMod n, ‖∑ s : ZMod n, ∑ t : ZMod n,
        m2Kernel P r x ((s,t),a)*star (m2Kernel P r y ((s,t),a))‖ := norm_sum_le _ _
    _ ≤ ∑ a : ZMod n, ∑ s : ZMod n, ‖∑ t : ZMod n,
        m2Kernel P r x ((s,t),a)*star (m2Kernel P r y ((s,t),a))‖ :=
      Finset.sum_le_sum (fun a _ => norm_sum_le _ _)
    _ ≤ ∑ a : ZMod n, ∑ s : ZMod n, ∑ t : ZMod n,
        ‖m2Kernel P r x ((s,t),a)*star (m2Kernel P r y ((s,t),a))‖ :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun s _ => norm_sum_le _ _))
    _ = ∑ s : ZMod n, ∑ t : ZMod n, ∑ a : ZMod n,
        ‖m2Kernel P r x ((s,t),a)*star (m2Kernel P r y ((s,t),a))‖ := hs
    _ ≤ _ := by
      unfold gateSum
      simp_rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ =>
        Finset.sum_le_sum (fun a _ => ?_)))
      let l := reduceRow q ((s,t),a)
      let L := P (reduceRow q x) l
      let K := P (reduceRow q y) l
      have hl : ‖L‖ ≤ qGate (reduceRow q x) l := hP _ _
      have hk : ‖K‖ ≤ qGate (reduceRow q y) l := hP _ _
      change ‖m2Kernel P r x ((s,t),a)*star (m2Kernel P r y ((s,t),a))‖ ≤
        (q : ℝ)^2 * (qGate (reduceRow q x) l*qGate (reduceRow q y) l)
      simp only [m2Kernel, detWave, norm_mul, norm_star, Complex.norm_natCast,
        norm_wave, mul_one]
      calc
        _ = (q : ℝ)^2*(‖L‖*‖K‖) := by dsimp [L,K,l]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul hl hk (norm_nonneg _) (qGate_nonneg _ _)) (by positivity)

theorem sum_gateSum_over_b (h : n = m*q) (x : Row q) (v : ZMod q × ZMod q) :
    (∑ b : ZMod n, gateSum (n:=n) x (v,ZMod.cast b)) = (n : ℝ)^2*(m : ℝ)^2 := by
  let y (s t a b : ZMod n) :=
    qGate x ((ZMod.cast s,ZMod.cast t),ZMod.cast a) *
      qGate (v,ZMod.cast b) ((ZMod.cast s,ZMod.cast t),ZMod.cast a)
  have hswap :
      (∑ b : ZMod n, ∑ s : ZMod n, ∑ t : ZMod n, ∑ a : ZMod n, y s t a b) =
        ∑ s : ZMod n, ∑ t : ZMod n, ∑ a : ZMod n, ∑ b : ZMod n, y s t a b := by
    rw [Finset.sum_comm]
    apply Fintype.sum_congr
    intro s
    rw [Finset.sum_comm]
    apply Fintype.sum_congr
    intro t
    exact Finset.sum_comm
  change (∑ b : ZMod n, ∑ s : ZMod n, ∑ t : ZMod n, ∑ a : ZMod n, y s t a b) = _
  rw [hswap]
  dsimp only [y]
  simp_rw [← Finset.mul_sum, sum_b_qGate h, ← Finset.sum_mul, sum_a_qGate h]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

private def sameVec (x y : ZMod n × ZMod n) : Prop :=
  (ZMod.cast x.1 : ZMod m) = ZMod.cast y.1 ∧
    (ZMod.cast x.2 : ZMod m) = ZMod.cast y.2

private instance (x y : ZMod n × ZMod n) : Decidable (sameVec (m:=m) x y) := by
  unfold sameVec
  infer_instance

omit [NeZero n] [NeZero m] [NeZero q] in
private theorem not_sameVec_diff (h : n = m*q) (x y : ZMod n × ZMod n)
    (hne : ¬ sameVec (m:=m) x y) :
    (ZMod.cast (x.1-y.1) : ZMod m) ≠ 0 ∨ (ZMod.cast (x.2-y.2) : ZMod m) ≠ 0 := by
  have hd : m ∣ n := ⟨q,h⟩
  simpa only [sameVec, not_and_or, ZMod.cast_sub hd, sub_ne_zero] using hne

private theorem sum_sameVec (h : n = m*q) (x : ZMod n × ZMod n) :
    (∑ s : ZMod n, ∑ t : ZMod n, if sameVec (m:=m) x (s,t) then (1 : ℝ) else 0) =
        (q : ℝ)^2 := by
  have he (s t : ZMod n) :
      (if sameVec (m:=m) x (s,t) then (1 : ℝ) else 0) =
      (if (ZMod.cast s : ZMod m) = ZMod.cast x.1 then (1 : ℝ) else 0) *
        (if (ZMod.cast t : ZMod m) = ZMod.cast x.2 then (1 : ℝ) else 0) := by
    by_cases hs : (ZMod.cast s : ZMod m) = ZMod.cast x.1 <;>
      by_cases ht : (ZMod.cast t : ZMod m) = ZMod.cast x.2 <;>
      simp [sameVec,eq_comm,hs,ht]
  have h' : n = q*m := h.trans (Nat.mul_comm _ _)
  simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul, sum_cast_fibre h', pow_two]



theorem m2_gram_abs_row_le (h : n = m*q) (P : Row q → Row q → ℂ)
    (hP : ∀ x y, ‖P x y‖ ≤ qGate x y) (r : ZMod n)
    (hr : IsUnit (ZMod.cast r : ZMod m)) (x : Row n) :
    (∑ s : ZMod n, ∑ t : ZMod n, ∑ b : ZMod n,
      ‖m2Gram P r x ((s,t),b)‖) / (n : ℝ)^3 ≤ ((m : ℝ)⁻¹)^2 := by
  let A := (q : ℝ)^2 / (n : ℝ)^3
  let C := A * ((n : ℝ)^2*(m : ℝ)^2)
  have hpoint (s t : ZMod n) :
      (∑ b : ZMod n, ‖m2Gram P r x ((s,t),b)‖) ≤
      (if sameVec (m:=m) x.1 (s,t) then (1 : ℝ) else 0)*C := by
    by_cases hv : sameVec (m:=m) x.1 (s,t)
    · rw [ite_eq_left hv,one_mul]
      calc
        _ ≤ ∑ b : ZMod n, A * gateSum (n:=n) (reduceRow q x) (reduceRow q ((s,t),b)) := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          exact (norm_gram_le_gates P hP r x ((s,t),b)).trans_eq (by unfold A; ring)
        _ = _ := by
          rw [← Finset.mul_sum]
          unfold C
          exact congrArg (fun z => A*z)
            (sum_gateSum_over_b h (reduceRow q x) (ZMod.cast s,ZMod.cast t))
    · rw [ite_eq_right hv,zero_mul]
      have hz (b : ZMod n) : m2Gram P r x ((s,t),b) = 0 :=
        m2_gram_off_congruence_zero h P r x ((s,t),b) hr (not_sameVec_diff h _ _ hv)
      simp_rw [hz,norm_zero,Finset.sum_const_zero]
      exact le_refl _
  have hsum :
      (∑ s : ZMod n, ∑ t : ZMod n, ∑ b : ZMod n, ‖m2Gram P r x ((s,t),b)‖) ≤
        (q : ℝ)^2*C := by
    calc
      _ ≤ ∑ s : ZMod n, ∑ t : ZMod n,
          (if sameVec (m:=m) x.1 (s,t) then (1 : ℝ) else 0)*C :=
        Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ => hpoint s t))
      _ = _ := by simp_rw [← Finset.sum_mul, sum_sameVec h]
  refine (div_le_div_of_nonneg_right hsum (by positivity)).trans_eq ?_
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  unfold C A
  rw [h, Nat.cast_mul]
  field_simp




end
end SmoothPred.M2GramSupport

end


section
namespace SmoothPred.M2GramSupport

open scoped BigOperators Matrix.Norms.L2Operator
open Finset SmoothPred.M6Elimination

noncomputable section

private theorem row_cauchy {I : Type*} [Fintype I] (k x : I → ℂ) :
    ‖∑ j, k j*x j‖^2 ≤ (∑ j, ‖k j‖) * (∑ j, ‖k j‖*‖x j‖^2) := by
  have h := norm_sum_le (Finset.univ : Finset I) (fun j => k j*x j)
  simp only [norm_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun j _ => norm_nonneg (k j))
    (fun j _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) ?_
  intro j _
  apply le_of_eq
  ring

private theorem schur_matrix_norm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hrow : ∀ i, ∑ j, ‖A i j‖ ≤ a) (hcol : ∀ j, ∑ i, ‖A i j‖ ≤ a) :
    ‖A‖ ≤ a := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  let T : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
    Matrix.toEuclideanCLM (n:=I) (𝕜:=ℂ) A
  change ‖T‖ ≤ a
  refine ContinuousLinearMap.opNorm_le_bound _ ha (fun x => ?_)
  have hp (i : I) : (T x) i = ∑ j, A i j * x j := by
    exact congrArg (fun f : I → ℂ => f i) (Matrix.ofLp_toEuclideanCLM A x)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp_rw [hp]
  calc
    _ ≤ ∑ i, (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖*‖x j‖^2 :=
      Finset.sum_le_sum (fun i _ => row_cauchy (A i) x)
    _ ≤ ∑ i, a * ∑ j, ‖A i j‖*‖x j‖^2 := by
      refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hrow i) ?_)
      exact Finset.sum_nonneg (fun _ _ => by positivity)
    _ = a * ∑ j, (∑ i, ‖A i j‖)*‖x j‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ a * ∑ j, a*‖x j‖^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _))) ha
    _ = _ := by rw [← Finset.mul_sum]; ring

variable {n m q : ℕ} [NeZero n] [NeZero m] [NeZero q]

def normalizedM2Matrix (P : Row q → Row q → ℂ) (r : ZMod n) : Matrix (Row n) (Row n) ℂ :=
  fun x y => m2Kernel P r x y / (n : ℂ)^3

def normalizedM2Gram (P : Row q → Row q → ℂ) (r : ZMod n) : Matrix (Row n) (Row n) ℂ :=
  fun x y => m2Gram P r x y / (n : ℂ)^3

omit [NeZero q] in
theorem matrix_gram_normalized (P : Row q → Row q → ℂ) (r : ZMod n) :
    normalizedM2Matrix P r * (normalizedM2Matrix P r).conjTranspose = normalizedM2Gram P r := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,normalizedM2Matrix,normalizedM2Gram,
    m2Gram,star_div₀,star_pow,star_natCast]
  have he (z : Row n) :
      m2Kernel P r x z / (n : ℂ)^3 * (star (m2Kernel P r y z) / (n : ℂ)^3) =
      (m2Kernel P r x z * star (m2Kernel P r y z)) *
        (((n : ℂ)^3)⁻¹ * ((n : ℂ)^3)⁻¹) := by simp only [div_eq_mul_inv]; ring
  simp_rw [he, ← Finset.sum_mul]
  have hs :
      (∑ z : Row n, m2Kernel P r x z * star (m2Kernel P r y z)) =
      ∑ a : ZMod n, ∑ s : ZMod n, ∑ t : ZMod n,
        m2Kernel P r x ((s,t),a) * star (m2Kernel P r y ((s,t),a)) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Fintype.sum_congr
    intro a
    exact Fintype.sum_prod_type _
  rw [hs]
  simp only [div_eq_mul_inv]
  ring

omit [NeZero q] in
theorem gram_conjugate (P : Row q → Row q → ℂ) (r : ZMod n) (x y : Row n) :
    star (m2Gram P r y x) = m2Gram P r x y := by
  simp only [m2Gram,star_div₀,star_pow,star_natCast,star_sum,star_mul,star_star]

theorem gram_matrix_row (h : n = m*q) (P : Row q → Row q → ℂ)
    (hP : ∀ x y, ‖P x y‖ ≤ qGate x y) (r : ZMod n)
    (hr : IsUnit (ZMod.cast r : ZMod m)) (x : Row n) :
    (∑ y, ‖normalizedM2Gram P r x y‖) ≤ ((m : ℝ)⁻¹)^2 := by
  simp only [normalizedM2Gram,norm_div,norm_pow,Complex.norm_natCast, ← Finset.sum_div,
    Fintype.sum_prod_type]
  exact m2_gram_abs_row_le h P hP r hr x

theorem gram_matrix_column (h : n = m*q) (P : Row q → Row q → ℂ)
    (hP : ∀ x y, ‖P x y‖ ≤ qGate x y) (r : ZMod n)
    (hr : IsUnit (ZMod.cast r : ZMod m)) (y : Row n) :
    (∑ x, ‖normalizedM2Gram P r x y‖) ≤ ((m : ℝ)⁻¹)^2 := by
  have he (x : Row n) : ‖normalizedM2Gram P r x y‖ = ‖normalizedM2Gram P r y x‖ := by
    unfold normalizedM2Gram
    rw [← gram_conjugate P r x y,norm_div,norm_star, ← norm_div]
  simp_rw [he]
  exact gram_matrix_row h P hP r hr y



theorem m2_large_m_norm (h : n = m*q) (P : Row q → Row q → ℂ)
    (hP : ∀ x y, ‖P x y‖ ≤ qGate x y) (r : ZMod n)
    (hr : IsUnit (ZMod.cast r : ZMod m)) :
    ‖normalizedM2Matrix P r‖ ≤ (m : ℝ)⁻¹ := by
  let A := normalizedM2Matrix P r
  have hAA : ‖A*A.conjTranspose‖ = ‖A‖^2 := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose,pow_two] using
      Matrix.l2_opNorm_conjTranspose_mul_self A.conjTranspose
  have hG : ‖normalizedM2Gram P r‖ ≤ ((m : ℝ)⁻¹)^2 :=
    schur_matrix_norm _ _ (by positivity) (gram_matrix_row h P hP r hr) (gram_matrix_column h P hP r hr)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖A‖^2 ≤ _
  rw [← hAA]
  unfold A
  rw [matrix_gram_normalized]
  exact hG

def determinantWeight (c : ZMod q) (x y : Row q) : ℂ := by
  classical
  exact if y.2 = x.2-SmoothPred.M2DetBridge.det x.1 y.1 ∧ IsUnit x.2 ∧ IsUnit y.2 then
    wave (c*(x.1.1*y.1.2*x.2⁻¹-x.1.2*y.1.1*y.2⁻¹)) else 0

theorem determinantWeight_gate (c : ZMod q) (x y : Row q) :
    ‖determinantWeight c x y‖ ≤ qGate x y := by
  classical
  unfold determinantWeight qGate
  by_cases h0 : y.2 = x.2-SmoothPred.M2DetBridge.det x.1 y.1 ∧ IsUnit x.2 ∧ IsUnit y.2
  · rw [ite_eq_left h0, ite_eq_left h0.1, norm_wave]
  · rw [ite_eq_right h0, norm_zero]
    positivity




theorem m2_large_m_determinant_norm (h : n = m*q) (c : ZMod q) (r : ℕ)
    (hr : r.Coprime m) :
    ‖normalizedM2Matrix (determinantWeight c) (r : ZMod n)‖ ≤ (m : ℝ)⁻¹ := by
  apply m2_large_m_norm h _ (determinantWeight_gate c)
  have hd : m ∣ n := ⟨q,h⟩
  rw [ZMod.cast_natCast hd]
  exact (ZMod.isUnit_iff_coprime r m).mpr hr





private theorem norm_diagonal_le_one {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖Matrix.diagonal f‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hf

private theorem norm_diagonal_compress {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (f g : I → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖Matrix.diagonal f*A*Matrix.diagonal g‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖Matrix.diagonal f*A‖ * ‖Matrix.diagonal g‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Matrix.diagonal f‖*‖A‖)*‖Matrix.diagonal g‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1*‖A‖)*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (norm_diagonal_le_one f hf) (norm_nonneg _))
        (norm_diagonal_le_one g hg) (norm_nonneg _) (by positivity)
    _ = _ := by ring

def endpointFactor (keep : Row n → Prop) [DecidablePred keep] (r : ZMod n) (x : Row n) : ℂ :=
  if keep x then wave (r*x.2) else 0

theorem endpointFactor_norm_le (keep : Row n → Prop) [DecidablePred keep] (r : ZMod n) (x : Row n) :
    ‖endpointFactor keep r x‖ ≤ 1 := by
  unfold endpointFactor
  split_ifs <;> simp [norm_wave]




def fullM2Matrix (c : ZMod q) (r : ZMod n) (keepL keepR : Row n → Prop)
    [DecidablePred keepL] [DecidablePred keepR] : Matrix (Row n) (Row n) ℂ :=
  Matrix.diagonal (endpointFactor keepL (-r)) *
    normalizedM2Matrix (determinantWeight c) r *
    Matrix.diagonal (endpointFactor keepR r)

theorem full_m2_entry (c : ZMod q) (r : ZMod n) (keepL keepR : Row n → Prop)
    [DecidablePred keepL] [DecidablePred keepR] (x y : Row n) :
    fullM2Matrix c r keepL keepR x y = if keepL x ∧ keepR y then
      (q : ℂ) * determinantWeight c (reduceRow q x) (reduceRow q y) *
        wave (r*(SmoothPred.M2DetBridge.det x.1 y.1-x.2+y.2)) / (n : ℂ)^3 else 0 := by
  unfold fullM2Matrix
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold endpointFactor
  by_cases hx : keepL x <;> by_cases hy : keepR y
  · simp only [hx,hy,true_and,ite_true,normalizedM2Matrix,m2Kernel,detWave,
      SmoothPred.M2DetBridge.det]
    rw [show r*(x.1.1*y.1.2-x.1.2*y.1.1-x.2+y.2) =
       (-r*x.2)+(r*(x.1.1*y.1.2-x.1.2*y.1.1)+r*y.2) by ring]
    simp only [wave_add]
    ring
  · simp [hx,hy]
  · simp [hx,hy]
  · simp [hx,hy]

theorem full_m2_large_m_norm (h : n = m*q) (c : ZMod q) (r : ℕ) (hr : r.Coprime m)
    (keepL keepR : Row n → Prop) [DecidablePred keepL] [DecidablePred keepR] :
    ‖fullM2Matrix c (r : ZMod n) keepL keepR‖ ≤ (m : ℝ)⁻¹ :=
  (norm_diagonal_compress _ _ _ (endpointFactor_norm_le keepL _)
    (endpointFactor_norm_le keepR _)).trans (m2_large_m_determinant_norm h c r hr)



end
end SmoothPred.M2GramSupport

end


section
namespace SmoothPred.M2BlockAssembly

open scoped BigOperators Matrix.Norms.L2Operator
open Finset SmoothPred.M2DetBridge SmoothPred.M2GateFibre SmoothPred.M2GoodGram
  SmoothPred.M2DetTailNorm SmoothPred.M2OrbitFourier SmoothPred.M2GramSupport SmoothPred.M2GcdTails
  SmoothPred.M6Elimination

noncomputable section

section Blocks

variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S]

def blockSlice (A : Matrix (V×S) (V×S) ℂ) (b a : S) : Matrix V V ℂ :=
  fun h l => (Fintype.card S : ℂ)*A (h,b) (l,a)

set_option maxHeartbeats 450000 in


theorem norm_le_of_blocks [Nonempty S] (A : Matrix (V×S) (V×S) ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hA : ∀ b a, ‖blockSlice A b a‖ ≤ M) :
    ‖A‖ ≤ M := by
  let T : EuclideanSpace ℂ (V×S) →L[ℂ] EuclideanSpace ℂ (V×S) := Matrix.toEuclideanCLM (n:=V×S) (𝕜:=ℂ) A
  let B (b a : S) : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V :=
    Matrix.toEuclideanCLM (n:=V) (𝕜:=ℂ) (blockSlice A b a)
  have hB (b a : S) : ‖B b a‖ ≤ M := by rw [Matrix.l2_opNorm_toEuclideanCLM]; exact hA b a
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  change ‖T‖ ≤ M
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  let fS (a : S) : EuclideanSpace ℂ V := WithLp.toLp 2 (fun l => f (l,a))
  let z (b : S) : EuclideanSpace ℂ V := WithLp.toLp 2 (fun h => (T f) (h,b))
  have hS : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hSc : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hsum (b : S) : z b =
      (Fintype.card S : ℂ)⁻¹ • ∑ a : S, B b a (fS a) := by
    ext h
    have hm (a : S) :
      (B b a (fS a)) h = ∑ l : V, (Fintype.card S : ℂ)*A (h,b) (l,a)*f (l,a) :=
      congrArg (fun g : V → ℂ => g h) (Matrix.ofLp_toEuclideanCLM (blockSlice A b a) (fS a))
    have ht : (T f) (h,b) = ∑ p : V×S, A (h,b) p*f p :=
      congrArg (fun g : V×S → ℂ => g (h,b)) (Matrix.ofLp_toEuclideanCLM A f)
    change (T f) (h,b) = (Fintype.card S : ℂ)⁻¹ * ((∑ a : S, B b a (fS a))).ofLp h
    rw [ht,Fintype.sum_prod_type,Finset.sum_comm]
    simp only [WithLp.ofLp_sum,Finset.sum_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = ((Fintype.card S : ℂ)⁻¹*(Fintype.card S : ℂ))*(A (h,b) (l,a)*f (l,a)) := by
        rw [inv_mul_cancel₀ hSc,one_mul]
      _ = _ := by ring
  have hz (b : S) : ‖z b‖ ≤ (M*(∑ a : S, ‖fS a‖))/(Fintype.card S : ℝ) := by
    rw [hsum,norm_smul,norm_inv,Complex.norm_natCast,div_eq_mul_inv,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hS.le)
    exact (norm_sum_le _ _).trans (by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      exact ((B b a).le_opNorm (fS a)).trans (mul_le_mul_of_nonneg_right (hB b a) (norm_nonneg _)))
  have hnormZ : ‖T f‖^2 = ∑ b : S, ‖z b‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hnormF : ‖f‖^2 = ∑ a : S, ‖fS a‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S)
    (fun _ => (1 : ℝ)) (fun a => ‖fS a‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hCS
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [mul_pow,hnormZ,hnormF]
  calc
    _ ≤ ∑ _ : S, ((M*(∑ a : S, ‖fS a‖))/(Fintype.card S : ℝ))^2 :=
      Finset.sum_le_sum (fun b _ => pow_le_pow_left₀ (norm_nonneg _) (hz b) _)
    _ = M^2*(∑ a : S, ‖fS a‖)^2/(Fintype.card S : ℝ) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ hS).mpr
      rw [mul_assoc,mul_comm (∑ a : S, ‖fS a‖^2)]
      exact mul_le_mul_of_nonneg_left hCS (sq_nonneg M)

theorem contractive_diagonal_right (A : Matrix V V ℂ) (f : V → ℂ)
    (hf : ∀ i, ‖f i‖ ≤ 1) : ‖A*Matrix.diagonal f‖ ≤ ‖A‖ := by
  have hd : ‖Matrix.diagonal f‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hf
  exact (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (mul_one _))

end Blocks

variable {R q m : ℕ} [NeZero R] [NeZero q]

def scalarD (b a : ZMod q) : ZMod q := b-a
def scalarLambda (c b a : ZMod q) : ZMod q := c*(b⁻¹-a⁻¹)

omit [NeZero q] in
theorem scalarLambda_mul_unit (c : (ZMod q)ˣ) (b a : (ZMod q)ˣ) :
    scalarLambda (c : ZMod q) (b : ZMod q) (a : ZMod q) =
    - ((↑(c*b⁻¹*a⁻¹) : ZMod q) * scalarD (b : ZMod q) (a : ZMod q)) := by
  unfold scalarLambda scalarD
  simp only [Units.val_mul,ZMod.inv_coe_unit]
  linear_combination
    (c : ZMod q)*(↑a⁻¹ : ZMod q)*b.inv_mul - (c : ZMod q)*(↑b⁻¹ : ZMod q)*a.inv_mul

theorem scalarLambda_gcd (c b a : (ZMod q)ˣ) :
    (scalarLambda (c : ZMod q) (b : ZMod q) (a : ZMod q)).val.gcd q =
    (scalarD (b : ZMod q) (a : ZMod q)).val.gcd q := by
  rw [scalarLambda_mul_unit]
  let x := (↑(c*b⁻¹*a⁻¹) : ZMod q) * scalarD (b : ZMod q) (a : ZMod q)
  have hx : -x = ((-(x.val : ℤ) : ℤ) : ZMod q) := by simp
  change (-x).val.gcd q = _
  rw [hx,gcd_val_intCast,Int.natAbs_neg,Int.natAbs_natCast]
  exact gcd_val_unit_mul (c*b⁻¹*a⁻¹) _

def rawM2 (q : ℕ) [NeZero q] (c : ZMod q) (r : ZMod R) (x y : Row R) : ℂ :=
  (q : ℂ)*determinantWeight c (reduceRow q x) (reduceRow q y) *
    wave (r*(det x.1 y.1-x.2+y.2))

def blockConstant (c : ZMod q) (r b a : ZMod R) : ℂ :=
  wave (c*scalarD (ZMod.cast b : ZMod q) (ZMod.cast a)*(ZMod.cast b : ZMod q)⁻¹) *
    wave (r*(-b+a))

theorem blockConstant_norm (c : ZMod q) (r b a : ZMod R) :
    ‖blockConstant c r b a‖ = 1 := by rw [blockConstant,norm_mul,norm_wave,norm_wave,one_mul]

set_option maxHeartbeats 700000 in


theorem rawM2_eq_m5 (hR : R = m*q) (c : ZMod q) (r b a : ZMod R) (h l : Vec R)
    (hb : IsUnit (ZMod.cast b : ZMod q)) (ha : IsUnit (ZMod.cast a : ZMod q)) :
    rawM2 q c r (h,b) (l,a) =
      blockConstant c r b a *
        m5Weight (q:=q) r ((m*(scalarLambda c (ZMod.cast b) (ZMod.cast a)).val : ℕ) : ZMod R)
          ((scalarD (ZMod.cast b : ZMod q) (ZMod.cast a)).val : ZMod R) h l := by
  classical
  have hRq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  let d : ZMod q := scalarD (ZMod.cast b : ZMod q) (ZMod.cast a)
  let lam : ZMod q := scalarLambda c (ZMod.cast b) (ZMod.cast a)
  have hcast : (ZMod.cast (d.val : ZMod R) : ZMod q) = d := by
    rw [ZMod.cast_natCast hRq,ZMod.natCast_zmod_val]
  have he : ((ZMod.cast a : ZMod q) = ZMod.cast b - det (red (q:=q) h) (red l)) ↔
      det (red (q:=q) h) (red l) = d := by
    unfold d scalarD
    constructor <;> intro hh <;> linear_combination hh
  let p : ZMod q :=
    c*((ZMod.cast h.1 : ZMod q)*(ZMod.cast l.2 : ZMod q)*(ZMod.cast b : ZMod q)⁻¹ -
      (ZMod.cast h.2 : ZMod q)*(ZMod.cast l.1 : ZMod q)*(ZMod.cast a : ZMod q)⁻¹)
  let B : ZMod R := ((m*lam.val : ℕ) : ZMod R)
  have hraw : determinantWeight c (reduceRow q (h,b)) (reduceRow q (l,a)) =
      if (ZMod.cast a : ZMod q) = ZMod.cast b - det (red (q:=q) h) (red l) ∧
        IsUnit (ZMod.cast b : ZMod q) ∧ IsUnit (ZMod.cast a : ZMod q) then wave p else 0 := rfl
  have hm5 : m5Weight (q:=q) r B (d.val : ZMod R) h l =
      if det (red (q:=q) h) (red l) = d then (q : ℂ)*wave (r*det h l+B*h.2*l.1) else 0 := by
    unfold m5Weight
    rw [hcast]
  change rawM2 q c r (h,b) (l,a) = blockConstant c r b a * m5Weight (q:=q) r B (d.val : ZMod R) h l
  rw [rawM2,hraw,hm5]
  by_cases hd : det (red (q:=q) h) (red l) = d
  · have hgate := he.mpr hd
    have hs :
        (ZMod.cast h.1 : ZMod q)*(ZMod.cast l.2 : ZMod q) =
          (ZMod.cast h.2 : ZMod q)*(ZMod.cast l.1 : ZMod q)+d := by
      simpa only [det,red,sub_eq_iff_eq_add,add_comm d] using hd
    have hphase : p = c*d*(ZMod.cast b : ZMod q)⁻¹+lam*(ZMod.cast (h.2*l.1) : ZMod q) := by
      unfold p
      rw [hs,ZMod.cast_mul hRq]
      unfold lam scalarLambda
      ring
    rw [ite_eq_left (show (ZMod.cast a : ZMod q) = ZMod.cast b - det (red (q:=q) h) (red l) ∧
      IsUnit (ZMod.cast b : ZMod q) ∧ IsUnit (ZMod.cast a : ZMod q) from ⟨hgate,hb,ha⟩),
      ite_eq_left hd]
    rw [hphase,wave_add,wave_cast_product (hR.trans (Nat.mul_comm _ _))]
    have hbphase : r*(det h l-b+a) = r*(-b+a)+r*det h l := by ring
    change (q : ℂ) * (wave (c*d*(ZMod.cast b : ZMod q)⁻¹) * wave (B*(h.2*l.1))) *
      wave (r*(det h l-b+a)) = blockConstant c r b a *
        ((q : ℂ) * wave (r*det h l+B*h.2*l.1))
    rw [hbphase, mul_assoc B, blockConstant]
    simp only [wave_add]
    ring
  · have hgate : ¬(ZMod.cast a : ZMod q) = ZMod.cast b - det (red (q:=q) h) (red l) :=
      fun h' => hd (he.mp h')
    simp [hd,hgate]

def cutM2 (q : ℕ) [NeZero q] (c : ZMod q) (r : ZMod R)
    (P : Row R → Row R → Prop) [DecidableRel P] : Matrix (Row R) (Row R) ℂ :=
  probabilityMatrix (fun x y => if P x y then rawM2 q c r x y else 0)

def gapGcd (q : ℕ) (b a : ZMod R) : ℕ :=
  (scalarD (ZMod.cast b : ZMod q) (ZMod.cast a)).val.gcd q

def retainedPair (q G : ℕ) (x y : Row R) : Prop :=
  rowGood q G x.1 ∧ rowGood q G y.1 ∧ gapGcd q x.2 y.2 ≤ G

instance (q G : ℕ) : DecidableRel (retainedPair (R:=R) q G) := by
  intro x y
  unfold retainedPair
  infer_instance

theorem rawM2_zero_of_nonunit (c : ZMod q) (r b a : ZMod R) (h l : Vec R)
    (hn : ¬ IsUnit (ZMod.cast b : ZMod q) ∨ ¬ IsUnit (ZMod.cast a : ZMod q)) :
    rawM2 q c r (h,b) (l,a) = 0 := by
  classical
  unfold rawM2 determinantWeight
  have he : ¬((reduceRow q (l,a)).2 = (reduceRow q (h,b)).2 -
      det (reduceRow q (h,b)).1 (reduceRow q (l,a)).1 ∧
      IsUnit (reduceRow q (h,b)).2 ∧ IsUnit (reduceRow q (l,a)).2) := by
    intro hs
    exact hn.elim (fun h' => h' hs.2.1) (fun h' => h' hs.2.2)
  simp only [he,ite_false,mul_zero,zero_mul]

theorem retained_block (hR : R = m*q) (c : ZMod q) (r b a : ZMod R) (G : ℕ)
    (hb : IsUnit (ZMod.cast b : ZMod q)) (ha : IsUnit (ZMod.cast a : ZMod q))
    (hd : gapGcd q b a ≤ G) :
    blockSlice (cutM2 q c r (retainedPair q G)) b a =
      m5EndMatrix q G r ((m*(scalarLambda c (ZMod.cast b) (ZMod.cast a)).val : ℕ) : ZMod R)
          ((scalarD (ZMod.cast b : ZMod q) (ZMod.cast a)).val : ZMod R) *
        Matrix.diagonal (fun l => if rowGood q G l then blockConstant c r b a else 0) := by
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne R
  ext h l
  rw [Matrix.mul_diagonal]
  simp only [blockSlice,cutM2,probabilityMatrix,m5EndMatrix,Fintype.card_prod,ZMod.card,Nat.cast_mul,
    retainedPair,hd,and_true]
  by_cases hx : rowGood q G h <;> by_cases hy : rowGood q G l
  · simp only [hx,hy,and_self,ite_true,rawM2_eq_m5 hR c r b a h l hb ha]
    field_simp [hR0]
    push_cast
    ring
  · simp [hx,hy]
  · simp [hx,hy]
  · simp [hx]

theorem retained_block_zero (c : ZMod q) (r b a : ZMod R) (G : ℕ)
    (hn : ¬ IsUnit (ZMod.cast b : ZMod q) ∨ ¬ IsUnit (ZMod.cast a : ZMod q) ∨
      G < gapGcd q b a) :
    blockSlice (cutM2 q c r (retainedPair q G)) b a = 0 := by
  ext h l
  unfold blockSlice cutM2 probabilityMatrix
  change (Fintype.card (ZMod R) : ℂ) *
    ((if retainedPair q G (h,b) (l,a) then rawM2 q c r (h,b) (l,a) else 0) /
      (Fintype.card (Row R) : ℂ)) = 0
  rcases hn with hB | hA | hD
  · simp [rawM2_zero_of_nonunit c r b a h l (Or.inl hB)]
  · simp [rawM2_zero_of_nonunit c r b a h l (Or.inr hA)]
  · have hh : ¬ retainedPair q G (h,b) (l,a) := fun hh => (not_le_of_gt hD) hh.2.2
    simp [hh]




theorem retained_M2_norm :
    ∃ K : ℝ, 0<K ∧ ∀ {R q m : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (_hR : R = m*q) (c : (ZMod q)ˣ) (r : ZMod R) (G : ℕ), 0<G →
      (m : ℝ) ≤ G → (G : ℝ) ≤ (q : ℝ)^((1 : ℝ)/1000) →
      ‖cutM2 q (c : ZMod q) r (retainedPair q G)‖ ≤
      Real.sqrt (K*(q : ℝ)^(-(1 : ℝ)/5)+(q.divisors.card : ℝ)/(G : ℝ)^2) := by
  obtain ⟨K,hK,hM5⟩ := m5_end_norm
  refine ⟨K,hK,?_⟩
  intro R q m iR iq im hR c r G hG hm hGq
  let M := Real.sqrt (K*(q : ℝ)^(-(1 : ℝ)/5)+(q.divisors.card : ℝ)/(G : ℝ)^2)
  refine norm_le_of_blocks _ M (Real.sqrt_nonneg _) (fun b a => ?_)
  by_cases hb : IsUnit (ZMod.cast b : ZMod q)
  · by_cases ha : IsUnit (ZMod.cast a : ZMod q)
    · by_cases hd : gapGcd q b a ≤ G
      · rw [retained_block hR _ r b a G hb ha hd]
        have hD : ∀ l : Vec R, ‖if rowGood q G l then blockConstant (c : ZMod q) r b a else 0‖ ≤ 1 := by
          intro l
          by_cases hl : rowGood q G l <;> simp [hl,blockConstant_norm]
        apply (contractive_diagonal_right _ _ hD).trans
        refine hM5 hR r _ _ G hG hm hGq ?_ hd
        have he := scalarLambda_gcd c hb.unit ha.unit
        rw [hb.unit_spec,ha.unit_spec] at he
        exact he.trans_le hd
      · simpa [retained_block_zero (c : ZMod q) r b a G (Or.inr (Or.inr (lt_of_not_ge hd)))] using
          (show 0 ≤ M from Real.sqrt_nonneg _)
    · simpa [retained_block_zero (c : ZMod q) r b a G (Or.inr (Or.inl ha))] using
        (show 0 ≤ M from Real.sqrt_nonneg _)
  · simpa [retained_block_zero (c : ZMod q) r b a G (Or.inl hb)] using
      (show 0 ≤ M from Real.sqrt_nonneg _)





end
end SmoothPred.M2BlockAssembly

end


section
namespace SmoothPred.M2GlobalCuts

open scoped BigOperators Matrix.Norms.L2Operator
open Finset SmoothPred.M2DetBridge SmoothPred.M2GateFibre SmoothPred.M2GoodGram
  SmoothPred.M2DetTailFibre SmoothPred.M2DetTailNorm SmoothPred.M2OrbitFourier
  SmoothPred.M2GramSupport SmoothPred.M2BlockAssembly SmoothPred.M2GcdTails
  SmoothPred.M6Elimination

noncomputable section

variable {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]

def globalGate (q : ℕ) (x y : Row R) : ℝ := qGate (reduceRow q x) (reduceRow q y)

omit [NeZero R] [NeZero q] [NeZero m] in
theorem globalGate_nonneg (x y : Row R) : 0 ≤ globalGate q x y := by
  unfold globalGate qGate
  split <;> norm_num

omit [NeZero m] in
theorem cutM2_abs (c : ZMod q) (r : ZMod R) (P : Row R → Row R → Prop)
    [DecidableRel P] (x y : Row R) :
    ‖cutM2 q c r P x y‖ ≤
      (q : ℝ)/(R : ℝ)^3*(if P x y then globalGate q x y else 0) := by
  unfold cutM2 probabilityMatrix
  rw [norm_div,Complex.norm_natCast]
  change ‖if P x y then rawM2 q c r x y else 0‖/(Fintype.card (Row R) : ℝ) ≤ _
  by_cases hp : P x y
  · rw [ite_eq_left hp,ite_eq_left hp,rawM2,norm_mul,norm_mul,Complex.norm_natCast,norm_wave,mul_one]
    have h := determinantWeight_gate c (reduceRow q x) (reduceRow q y)
    have hcard : (Fintype.card (Row R) : ℝ) = (R : ℝ)^3 := by
      simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
      ring
    rw [hcard,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (by positivity)
  · simp [hp]

omit [NeZero m] in
theorem cutM2_abs_weaken (c : ZMod q) (r : ZMod R) (P Q : Row R → Row R → Prop)
    [DecidableRel P] [DecidableRel Q] (x y : Row R) (hPQ : P x y → Q x y) :
    ‖cutM2 q c r P x y‖ ≤ (q : ℝ)/(R : ℝ)^3*(if Q x y then globalGate q x y else 0) := by
  apply (cutM2_abs c r P x y).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hp : P x y
  · rw [ite_eq_left hp,ite_eq_left (hPQ hp)]
  · rw [ite_eq_right hp]
    split <;> first | exact globalGate_nonneg _ _ | rfl

theorem sum_scalar_gate_right (hR : R = m*q) (x : Row R) (l : Vec R) :
    (∑ a : ZMod R, globalGate q x (l,a)) = (m : ℝ) := by
  exact sum_cast_fibre hR ((reduceRow q x).2 - det (reduceRow q x).1 (red (q:=q) l))

theorem sum_scalar_gate_left (hR : R = m*q) (y : Row R) (h : Vec R) :
    (∑ b : ZMod R, globalGate q (h,b) y) = (m : ℝ) := by
  have he (b : ZMod R) :
      (reduceRow q y).2 = (ZMod.cast b : ZMod q)-det (red h) (reduceRow q y).1 ↔
      (ZMod.cast b : ZMod q) = (reduceRow q y).2+det (red h) (reduceRow q y).1 := by
    rw [eq_sub_iff_add_eq,eq_comm]
  unfold globalGate qGate
  simp_rw [show ∀ b : ZMod R, (reduceRow q (h,b)).2 = (ZMod.cast b : ZMod q) from fun _ => rfl,
    show ∀ b : ZMod R, (reduceRow q (h,b)).1 = red (q:=q) h from fun _ => rfl, he]
  exact sum_cast_fibre hR ((reduceRow q y).2+det (red h) (reduceRow q y).1)

theorem sum_gate_right (hR : R = m*q) (x : Row R) :
    (∑ y : Row R, globalGate q x y) = (R : ℝ)^2*(m : ℝ) := by
  change (∑ y : Vec R × ZMod R, globalGate q x y) = _
  rw [Fintype.sum_prod_type]
  simp only [sum_scalar_gate_right hR,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    ZMod.card,nsmul_eq_mul,Nat.cast_mul,pow_two]

theorem sum_gate_left (hR : R = m*q) (y : Row R) :
    (∑ x : Row R, globalGate q x y) = (R : ℝ)^2*(m : ℝ) := by
  change (∑ x : Vec R × ZMod R, globalGate q x y) = _
  rw [Fintype.sum_prod_type]
  simp only [sum_scalar_gate_left hR,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    ZMod.card,nsmul_eq_mul,Nat.cast_mul,pow_two]

theorem sum_masked_gate_right (hR : R = m*q) (x : Row R) (P : Vec R → Prop)
    [DecidablePred P] :
    (∑ y : Row R, if P y.1 then globalGate q x y else 0) =
      ((Finset.univ.filter P).card : ℝ)*(m : ℝ) := by
  rw [Fintype.sum_prod_type]
  have h (l : Vec R) : (∑ a : ZMod R, if P l then globalGate q x (l,a) else 0) =
      if P l then (m : ℝ) else 0 := by
    by_cases hP : P l <;> simp [hP,sum_scalar_gate_right hR]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]

theorem sum_masked_gate_left (hR : R = m*q) (y : Row R) (P : Vec R → Prop)
    [DecidablePred P] :
    (∑ x : Row R, if P x.1 then globalGate q x y else 0) =
      ((Finset.univ.filter P).card : ℝ)*(m : ℝ) := by
  rw [Fintype.sum_prod_type]
  have h (l : Vec R) : (∑ b : ZMod R, if P l then globalGate q (l,b) y else 0) =
      if P l then (m : ℝ) else 0 := by
    by_cases hP : P l <;> simp [hP,sum_scalar_gate_left hR]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]

omit [NeZero m] in
theorem red_self (x : Vec q) : red (q:=q) x = x := by
  apply Prod.ext <;> simp only [red,ZMod.cast_eq_val,ZMod.natCast_zmod_val]

omit [NeZero m] in
theorem jointlyCoprime_red_self (h : Vec R) : jointlyCoprime q (red (q:=q) h) ↔ jointlyCoprime q h := by
  rw [jointlyCoprime_red (red (q:=q) h),jointlyCoprime_red (q:=q) h,red_self]

omit [NeZero m] in
theorem coordProductGcd_red_self (h : Vec R) :
    coordProductGcd q (red (q:=q) h) = coordProductGcd q h := by
  rw [coordProductGcd_red (red (q:=q) h),coordProductGcd_red h,red_self]

def endpointBad (q G : ℕ) (h : Vec R) : Prop :=
  jointlyCoprime q h ∧ G < coordProductGcd q h

instance (q G : ℕ) (h : Vec R) : Decidable (endpointBad q G h) := by
  unfold endpointBad jointlyCoprime
  infer_instance

theorem endpointBad_card (hR : R = m*q) (G : ℕ) (hG : 0<G) :
    ((Finset.univ.filter (endpointBad (R:=R) q G)).card : ℝ) ≤
      ((divisorTriples q).card : ℝ)*(R : ℝ)^2/(G : ℝ) := by
  classical
  let hq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  let T := primitiveProductBad q (G : ℝ)
  let F (x : Vec q) := (Finset.univ : Finset (Vec R)).filter (fun y => red y = x)
  have hsub : (Finset.univ.filter (endpointBad (R:=R) q G)) ⊆ T.biUnion F := by
    intro y hy
    obtain ⟨hy₁,hy₂⟩ := (Finset.mem_filter.mp hy).2
    refine Finset.mem_biUnion.mpr ⟨red y, ?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(jointlyCoprime_red_self y).mpr hy₁,?_⟩
    exact_mod_cast ((coordProductGcd_red_self (q:=q) y).symm ▸ hy₂)
  have hcard : (Finset.univ.filter (endpointBad (R:=R) q G)).card ≤ T.card*m^2 := by
    calc
      _ ≤ (T.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ x ∈ T, (F x).card := Finset.card_biUnion_le
      _ = _ := by simp [F,card_vec_fibre hR,smul_eq_mul]
  calc
    _ ≤ (T.card : ℝ)*(m : ℝ)^2 := by exact_mod_cast hcard
    _ ≤ (↑(divisorTriples q).card*((q : ℝ)^2/(G : ℝ)))*(m : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (primitive_product_bad_count q (by exact_mod_cast hG)) (sq_nonneg _)
    _ = _ := by rw [hR,Nat.cast_mul]; ring

omit [NeZero R] in
private theorem full_gate_normalization (hR : R = m*q) :
    (q : ℝ)/(R : ℝ)^3*((R : ℝ)^2*(m : ℝ)) = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [hR,Nat.cast_mul]
  field_simp [hm0,hq0]

omit [NeZero m] in
private theorem sum_cut_le (c : ZMod q) (r : ZMod R)
    (P Q : Row R → Row R → Prop) [DecidableRel P] [DecidableRel Q]
    (hPQ : ∀ x y, P x y → Q x y) (x : Row R) :
    (∑ y : Row R, ‖cutM2 q c r P x y‖) ≤
      (q : ℝ)/(R : ℝ)^3*(∑ y : Row R, if Q x y then globalGate q x y else 0) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun y _ => cutM2_abs_weaken c r P Q x y (hPQ x y))

omit [NeZero m] in
private theorem sum_cut_le_col (c : ZMod q) (r : ZMod R)
    (P Q : Row R → Row R → Prop) [DecidableRel P] [DecidableRel Q]
    (hPQ : ∀ x y, P x y → Q x y) (y : Row R) :
    (∑ x : Row R, ‖cutM2 q c r P x y‖) ≤
      (q : ℝ)/(R : ℝ)^3*(∑ x : Row R, if Q x y then globalGate q x y else 0) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => cutM2_abs_weaken c r P Q x y (hPQ x y))

theorem endpoint_cut_left_norm (hR : R = m*q) (c : ZMod q) (r : ZMod R) (G : ℕ)
    (hG : 0<G) (P : Row R → Row R → Prop) [DecidableRel P]
    (hP : ∀ x y, P x y → endpointBad q G x.1) :
    ‖cutM2 q c r P‖ ≤ Real.sqrt (((divisorTriples q).card : ℝ)/(G : ℝ)) := by
  let D := ((divisorTriples q).card : ℝ)/(G : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  change _ ≤ Real.sqrt D
  rw [← one_mul D]
  refine schur_asymmetric _ 1 D (by norm_num) hD ?_ ?_
  · intro x
    calc
      _ ≤ (q : ℝ)/(R : ℝ)^3*(∑ y : Row R, if True then globalGate q x y else 0) :=
        sum_cut_le c r P (fun _ _ => True) (fun _ _ _ => trivial) x
      _ = _ := by simp only [ite_true,sum_gate_right hR,full_gate_normalization hR]
  · intro y
    calc
      _ ≤ (q : ℝ)/(R : ℝ)^3*(∑ x : Row R, if endpointBad q G x.1 then globalGate q x y else 0) :=
        sum_cut_le_col c r P (fun x _ => endpointBad q G x.1) hP y
      _ = (q : ℝ)/(R : ℝ)^3*(((Finset.univ.filter (endpointBad (R:=R) q G)).card : ℝ)*(m : ℝ)) := by
        rw [sum_masked_gate_left hR y]
      _ ≤ (q : ℝ)/(R : ℝ)^3*((D*(R : ℝ)^2)*(m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        unfold D
        rw [div_mul_eq_mul_div]
        exact endpointBad_card hR G hG
      _ = D := by
        rw [show (q : ℝ)/(R : ℝ)^3*((D*(R : ℝ)^2)*(m : ℝ)) =
          ((q : ℝ)/(R : ℝ)^3*((R : ℝ)^2*(m : ℝ)))*D by ring, full_gate_normalization hR,one_mul]

theorem endpoint_cut_right_norm (hR : R = m*q) (c : ZMod q) (r : ZMod R) (G : ℕ)
    (hG : 0<G) (P : Row R → Row R → Prop) [DecidableRel P]
    (hP : ∀ x y, P x y → endpointBad q G y.1) :
    ‖cutM2 q c r P‖ ≤ Real.sqrt (((divisorTriples q).card : ℝ)/(G : ℝ)) := by
  let D := ((divisorTriples q).card : ℝ)/(G : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  change _ ≤ Real.sqrt D
  rw [← mul_one D]
  refine schur_asymmetric _ D 1 hD (by norm_num) ?_ ?_
  · intro x
    calc
      _ ≤ (q : ℝ)/(R : ℝ)^3*(∑ y : Row R, if endpointBad q G y.1 then globalGate q x y else 0) :=
        sum_cut_le c r P (fun _ y => endpointBad q G y.1) hP x
      _ = (q : ℝ)/(R : ℝ)^3*(((Finset.univ.filter (endpointBad (R:=R) q G)).card : ℝ)*(m : ℝ)) := by
        rw [sum_masked_gate_right hR x]
      _ ≤ (q : ℝ)/(R : ℝ)^3*((D*(R : ℝ)^2)*(m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        unfold D
        rw [div_mul_eq_mul_div]
        exact endpointBad_card hR G hG
      _ = D := by
        rw [show (q : ℝ)/(R : ℝ)^3*((D*(R : ℝ)^2)*(m : ℝ)) =
          ((q : ℝ)/(R : ℝ)^3*((R : ℝ)^2*(m : ℝ)))*D by ring, full_gate_normalization hR,one_mul]
  · intro y
    calc
      _ ≤ (q : ℝ)/(R : ℝ)^3*(∑ x : Row R, if True then globalGate q x y else 0) :=
        sum_cut_le_col c r P (fun _ _ => True) (fun _ _ _ => trivial) y
      _ = _ := by simp only [ite_true,sum_gate_left hR,full_gate_normalization hR]

omit [NeZero R] [NeZero q] [NeZero m] in
theorem globalGate_as_det (x y : Row R) :
    globalGate q x y = if det (red (q:=q) x.1) (red y.1) =
      scalarD (ZMod.cast x.2 : ZMod q) (ZMod.cast y.2) then 1 else 0 := by
  have he : (ZMod.cast y.2 : ZMod q) =
      (ZMod.cast x.2 : ZMod q)-det (red x.1) (red y.1) ↔
      det (red (q:=q) x.1) (red y.1) =
        scalarD (ZMod.cast x.2 : ZMod q) (ZMod.cast y.2) := by
    unfold scalarD
    constructor <;> intro h <;> linear_combination h
  unfold globalGate qGate
  change (if (ZMod.cast y.2 : ZMod q) =
    (ZMod.cast x.2 : ZMod q)-det (red x.1) (red y.1) then (1 : ℝ) else 0) = _
  simp only [he]

omit [NeZero R] [NeZero q] [NeZero m] in
theorem globalGate_symm (x y : Row R) : globalGate q x y = globalGate q y x := by
  rw [globalGate_as_det,globalGate_as_det]
  have he : (det (red (q:=q) x.1) (red y.1) =
      scalarD (ZMod.cast x.2 : ZMod q) (ZMod.cast y.2)) ↔
    (det (red (q:=q) y.1) (red x.1) =
      scalarD (ZMod.cast y.2 : ZMod q) (ZMod.cast x.2)) := by
    unfold det scalarD
    constructor <;> intro h <;> linear_combination -h
  simp only [he]

omit [NeZero R] [NeZero q] [NeZero m] in
theorem gap_cut_gate (G : ℕ) (x y : Row R) :
    (if G < gapGcd q x.2 y.2 then globalGate q x y else 0) =
      if G < detGcd q x.1 y.1 then globalGate q x y else 0 := by
  rw [globalGate_as_det]
  by_cases he : det (red (q:=q) x.1) (red y.1) =
      scalarD (ZMod.cast x.2 : ZMod q) (ZMod.cast y.2)
  · have hGcd : detGcd q x.1 y.1 = gapGcd q x.2 y.2 := by
      unfold detGcd gapGcd
      rw [he]
    rw [hGcd]
  · simp [he]

theorem bad_det_cut_count (hR : R = m*q) (G : ℕ) (x : Vec R)
    (hx : jointlyCoprime q x) :
    ((Finset.univ : Finset (Vec R)).filter (fun l => G < detGcd q x l)).card ≤
      (badGcd q (G : ℝ)).card*(q*m^2) := by
  classical
  let S := (Finset.univ : Finset (Vec R)).filter (fun l => G < detGcd q x l)
  let T := badGcd q (G : ℝ)
  let F (d : ZMod q) := (Finset.univ : Finset (Vec R)).filter
    (fun l => det (red (q:=q) x) (red l) = d)
  have hsub : S ⊆ T.biUnion F := by
    intro l hl
    let z := det (red (q:=q) x) (red l)
    refine Finset.mem_biUnion.mpr ⟨z,?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      exact_mod_cast (Finset.mem_filter.mp hl).2⟩
  calc
    _ ≤ (T.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ T, (F z).card := Finset.card_biUnion_le
    _ = _ := by
      have hc (z : ZMod q) : (F z).card = q*m^2 := by
        have hz := det_first_gate_count hR x z.val hx
        simpa only [F,ZMod.natCast_zmod_val] using hz
      simp [hc,smul_eq_mul,T]

private theorem gap_cut_gate_mass_right (hR : R = m*q) (G : ℕ) (hG : 0<G)
    (x : Row R) (hx : jointlyCoprime q x.1) :
    (q : ℝ)/(R : ℝ)^3*(∑ y : Row R, if G < gapGcd q x.2 y.2 then globalGate q x y else 0) ≤
      (q.divisors.card : ℝ)/(G : ℝ) := by
  let P (l : Vec R) := G < detGcd q x.1 l
  have hGP : (0 : ℝ)<G := by exact_mod_cast hG
  have hbad : ((badGcd q (G : ℝ)).card : ℝ) ≤ (q.divisors.card : ℝ)*((q : ℝ)/(G : ℝ)) :=
    bad_gcd_count q hGP
  have hcard : ((Finset.univ.filter P).card : ℝ) ≤
      ((badGcd q (G : ℝ)).card : ℝ)*((q : ℝ)*(m : ℝ)^2) := by
    exact_mod_cast bad_det_cut_count hR G x.1 hx
  simp_rw [gap_cut_gate]
  rw [sum_masked_gate_right hR x P]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  calc
    _ ≤ (q : ℝ)/(R : ℝ)^3*(((badGcd q (G : ℝ)).card : ℝ)*((q : ℝ)*(m : ℝ)^2)*(m : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)) (by positivity)
    _ = ((badGcd q (G : ℝ)).card : ℝ)/(q : ℝ) := by
      rw [hR,Nat.cast_mul]
      field_simp [hm,hq]
    _ ≤ ((q.divisors.card : ℝ)*((q : ℝ)/(G : ℝ)))/(q : ℝ) :=
      div_le_div_of_nonneg_right hbad (Nat.cast_nonneg _)
    _ = _ := by field_simp [hq,hGP.ne']

omit [NeZero R] [NeZero m] in
theorem gap_cut_gate_symm (G : ℕ) (x y : Row R) :
    (if G < gapGcd q x.2 y.2 then globalGate q x y else 0) =
      if G < gapGcd q y.2 x.2 then globalGate q y x else 0 := by
  rw [gap_cut_gate,gap_cut_gate,detGcd_symm x.1 y.1,globalGate_symm x y]

theorem gap_cut_norm (hR : R = m*q) (c : ZMod q) (r : ZMod R) (G : ℕ)
    (hG : 0<G) (P : Row R → Row R → Prop) [DecidableRel P]
    (hP : ∀ x y, P x y → jointlyCoprime q x.1 ∧ jointlyCoprime q y.1 ∧ G < gapGcd q x.2 y.2) :
    ‖cutM2 q c r P‖ ≤ (q.divisors.card : ℝ)/(G : ℝ) := by
  let D := (q.divisors.card : ℝ)/(G : ℝ)
  have hD : 0 ≤ D := by unfold D; positivity
  change _ ≤ D
  rw [← Real.sqrt_sq hD,pow_two]
  refine schur_asymmetric _ D D hD hD ?_ ?_
  · intro x
    by_cases hx : jointlyCoprime q x.1
    · exact (sum_cut_le c r P (fun x y => G < gapGcd q x.2 y.2)
        (fun x y hxy => (hP x y hxy).2.2) x).trans (gap_cut_gate_mass_right hR G hG x hx)
    · have hz (y : Row R) : cutM2 q c r P x y = 0 := by
        have hn : ¬ P x y := fun hxy => hx (hP x y hxy).1
        simp [cutM2,probabilityMatrix,hn]
      simpa [hz] using hD
  · intro y
    by_cases hy : jointlyCoprime q y.1
    · have he :
        (∑ x : Row R, if G < gapGcd q x.2 y.2 then globalGate q x y else 0) =
        ∑ x : Row R, if G < gapGcd q y.2 x.2 then globalGate q y x else 0 :=
      Finset.sum_congr rfl (fun x _ => gap_cut_gate_symm G x y)
      exact (sum_cut_le_col c r P (fun x y => G < gapGcd q x.2 y.2)
        (fun x y hxy => (hP x y hxy).2.2) y).trans
        (by rw [he]; exact gap_cut_gate_mass_right hR G hG y hy)
    · have hz (x : Row R) : cutM2 q c r P x y = 0 := by
        have hn : ¬ P x y := fun hxy => hy (hP x y hxy).2.1
        simp [cutM2,probabilityMatrix,hn]
      simpa [hz] using hD






end
end SmoothPred.M2GlobalCuts

end


section
namespace SmoothPred.M2Closure

open scoped BigOperators Matrix.Norms.L2Operator
open Finset SmoothPred.M2GoodGram SmoothPred.M2DetTailNorm SmoothPred.M2OrbitFourier
  SmoothPred.M2GramSupport SmoothPred.M2BlockAssembly SmoothPred.M2GlobalCuts
  SmoothPred.M6Elimination

noncomputable section

variable {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]

def primitivePair (q : ℕ) (x y : Row R) : Prop :=
  jointlyCoprime q x.1 ∧ jointlyCoprime q y.1

def dropLeft (q G : ℕ) (x y : Row R) : Prop :=
  endpointBad q G x.1 ∧ jointlyCoprime q y.1

def dropRight (q G : ℕ) (x y : Row R) : Prop :=
  rowGood q G x.1 ∧ endpointBad q G y.1

def dropGap (q G : ℕ) (x y : Row R) : Prop :=
  rowGood q G x.1 ∧ rowGood q G y.1 ∧ G < gapGcd q x.2 y.2

instance (q : ℕ) : DecidableRel (primitivePair (R:=R) q) := by
  intro x y
  unfold primitivePair jointlyCoprime
  infer_instance

instance (q G : ℕ) : DecidableRel (dropLeft (R:=R) q G) := by
  intro x y
  unfold dropLeft jointlyCoprime
  infer_instance

instance (q G : ℕ) : DecidableRel (dropRight (R:=R) q G) := by
  intro x y
  unfold dropRight
  infer_instance

instance (q G : ℕ) : DecidableRel (dropGap (R:=R) q G) := by
  intro x y
  unfold dropGap
  infer_instance

omit [NeZero m] in
theorem primitive_cut_partition (c : ZMod q) (r : ZMod R) (G : ℕ) :
    cutM2 q c r (primitivePair q) =
      cutM2 q c r (retainedPair q G) + cutM2 q c r (dropLeft q G) +
      cutM2 q c r (dropRight q G) + cutM2 q c r (dropGap q G) := by
  ext x y
  simp only [Matrix.add_apply,cutM2,probabilityMatrix]
  by_cases hx : jointlyCoprime q x.1 <;> by_cases hy : jointlyCoprime q y.1 <;>
    by_cases hX : coordProductGcd q x.1 ≤ G <;> by_cases hY : coordProductGcd q y.1 ≤ G <;>
    by_cases hd : gapGcd q x.2 y.2 ≤ G <;>
    simp [primitivePair,retainedPair,dropLeft,dropRight,dropGap,rowGood,endpointBad,
      hx,hy,hX,hY,hd,not_lt_of_ge,lt_of_not_ge]

omit [NeZero m] in
theorem full_cutM2 (c : ZMod q) (r : ZMod R)
    (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR] :
    fullM2Matrix c r keepL keepR = cutM2 q c r (fun x y => keepL x ∧ keepR y) := by
  ext x y
  rw [full_m2_entry,cutM2,probabilityMatrix]
  by_cases hp : keepL x ∧ keepR y
  · simp only [hp,and_self,ite_true,rawM2,Fintype.card_prod,ZMod.card,Nat.cast_mul]
    have he : (R : ℂ)*(R : ℂ)*(R : ℂ) = (R : ℂ)^3 := by ring
    rw [he]
  · simp [hp]

omit [NeZero m] in
theorem fullM2_norm_le_primitive (c : ZMod q) (r : ZMod R)
    (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR]
    (hL : ∀ x, keepL x → jointlyCoprime q x.1) (hR : ∀ x, keepR x → jointlyCoprime q x.1) :
    ‖fullM2Matrix c r keepL keepR‖ ≤ ‖cutM2 q c r (primitivePair q)‖ := by
  let A := cutM2 q c r (primitivePair q)
  let L (x : Row R) : ℂ := if keepL x then 1 else 0
  let B (x : Row R) : ℂ := if keepR x then 1 else 0
  have he : fullM2Matrix c r keepL keepR = Matrix.diagonal L*A*Matrix.diagonal B := by
    ext x y
    rw [full_cutM2,Matrix.mul_diagonal,Matrix.diagonal_mul]
    have hh : keepL x ∧ keepR y → primitivePair q x y := fun ⟨h₁,h₂⟩ => ⟨hL x h₁,hR y h₂⟩
    by_cases hx : keepL x <;> by_cases hy : keepR y
    · simp [A,L,B,hx,hy,cutM2,probabilityMatrix,hh ⟨hx,hy⟩]
    · simp [A,L,B,hx,hy,cutM2,probabilityMatrix]
    · simp [A,L,B,hx,hy,cutM2,probabilityMatrix]
    · simp [A,L,B,hx,hy,cutM2,probabilityMatrix]
  have hLeft (x : Row R) : ‖L x‖ ≤ 1 := by unfold L; split <;> simp
  have hRight (x : Row R) : ‖B x‖ ≤ 1 := by unfold B; split <;> simp
  have hLn : ‖Matrix.diagonal L‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hLeft
  rw [he]
  exact (contractive_diagonal_right _ _ hRight).trans
    ((Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right hLn (norm_nonneg _)).trans_eq (one_mul _)))



theorem m2_small_budget :
    ∃ K : ℝ, 0<K ∧ ∀ {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (_hR : R = m*q) (c : (ZMod q)ˣ) (r : ZMod R) (G : ℕ), 0<G →
      (m : ℝ) ≤ G → (G : ℝ) ≤ (q : ℝ)^((1 : ℝ)/1000) →
      ‖cutM2 q (c : ZMod q) r (primitivePair q)‖ ≤
        Real.sqrt (K*(q : ℝ)^(-(1 : ℝ)/5)+(q.divisors.card : ℝ)/(G : ℝ)^2) +
        2*Real.sqrt (((divisorTriples q).card : ℝ)/(G : ℝ)) +
        (q.divisors.card : ℝ)/(G : ℝ) := by
  obtain ⟨K,hK,hGood⟩ := retained_M2_norm
  refine ⟨K,hK,?_⟩
  intro R m q iR iq im hR c r G hG hm hGq
  rw [primitive_cut_partition (c : ZMod q) r G]
  have hGood' := hGood hR c r G hG hm hGq
  have hL := endpoint_cut_left_norm hR (c : ZMod q) r G hG (dropLeft q G)
    (fun _ _ h => h.1)
  have hR' := endpoint_cut_right_norm hR (c : ZMod q) r G hG (dropRight q G)
    (fun _ _ h => h.2)
  have hGap := gap_cut_norm hR (c : ZMod q) r G hG (dropGap q G)
    (fun _ _ h => ⟨h.1.1,h.2.1.1,h.2.2⟩)
  refine (norm_add_le _ _).trans (add_le_add ?_ hGap)
  calc
    _ ≤ ‖cutM2 q (c : ZMod q) r (retainedPair q G) + cutM2 q (c : ZMod q) r (dropLeft q G)‖ +
        ‖cutM2 q (c : ZMod q) r (dropRight q G)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (K*(q : ℝ)^(-(1 : ℝ)/5)+(q.divisors.card : ℝ)/(G : ℝ)^2) +
        Real.sqrt (((divisorTriples q).card : ℝ)/(G : ℝ)) +
        Real.sqrt (((divisorTriples q).card : ℝ)/(G : ℝ)) :=
      (add_le_add) ((norm_add_le _ _).trans (add_le_add hGood' hL)) hR'
    _ = _ := by ring

private theorem floor_cutoff (q : ℕ) [NeZero q] :
    let Z := (q : ℝ)^((1 : ℝ)/1000)
    let G := ⌊Z⌋₊
    0 < G ∧ (G : ℝ) ≤ Z ∧ Z ≤ 2*(G : ℝ) := by
  dsimp only
  let Z := (q : ℝ)^((1 : ℝ)/1000)
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hZ : 1 ≤ Z := Real.one_le_rpow hq1 (by norm_num)
  have hG : 1 ≤ ⌊Z⌋₊ := Nat.le_floor (by exact_mod_cast hZ)
  have hG' : (1 : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast hG
  exact ⟨hG, Nat.floor_le (by linarith), by linarith [Nat.lt_floor_add_one Z]⟩

private theorem m2_budget_arithmetic (K C : ℝ) (hK : 0 ≤ K) (hC : 1 ≤ C)
    (q G : ℕ) [NeZero q] (hG : 0 < G)
    (hG2 : (q : ℝ)^((1 : ℝ)/1000) ≤ 2*(G : ℝ))
    (hτ : (q.divisors.card : ℝ) ≤ C*(q : ℝ)^((1 : ℝ)/4000)) :
    Real.sqrt (K*(q : ℝ)^(-(1 : ℝ)/5)+(q.divisors.card : ℝ)/(G : ℝ)^2) +
        2*Real.sqrt (((divisorTriples q).card : ℝ)/(G : ℝ)) + (q.divisors.card : ℝ)/(G : ℝ) ≤
      (Real.sqrt (K+4*C)+2*Real.sqrt (2*C^2)+2*C)*(q : ℝ)^(-(1 : ℝ)/4000) := by
  let P := (q : ℝ)^((1 : ℝ)/4000)
  let W := P⁻¹
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hP : 1 ≤ P := Real.one_le_rpow hq1 (by norm_num)
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hW : 0 < W := inv_pos.mpr hP0
  have hW1 : W ≤ 1 := inv_le_one_of_one_le₀ hP
  have hPW : P*W = 1 := mul_inv_cancel₀ hP0.ne'
  have hWq : W = (q : ℝ)^(-(1 : ℝ)/4000) := by
    unfold W P
    rw [show -(1 : ℝ)/4000 = -((1 : ℝ)/4000) by ring,Real.rpow_neg hq0]
  have hW2 : W^2 = (q : ℝ)^(-(1 : ℝ)/2000) := by
    rw [hWq]
    rw [show ((q : ℝ)^(-(1 : ℝ)/4000))^(2 : ℕ) =
      ((q : ℝ)^(-(1 : ℝ)/4000))^((2 : ℕ) : ℝ) from (Real.rpow_natCast _ _).symm,
      ← Real.rpow_mul hq0]
    congr 1
    norm_num
  have hG0 : 0 < (G : ℝ) := by exact_mod_cast hG
  have hQpow : (q : ℝ)^((1 : ℝ)/1000) = P^4 := by
    unfold P
    rw [show ((q : ℝ)^((1 : ℝ)/4000))^(4 : ℕ) =
      ((q : ℝ)^((1 : ℝ)/4000))^((4 : ℕ) : ℝ) from (Real.rpow_natCast _ _).symm,
      ← Real.rpow_mul hq0]
    congr 1
    norm_num
  have hGi : (G : ℝ)⁻¹ ≤ 2*W^4 := by
    apply (inv_le_iff_one_le_mul₀ hG0).mpr
    rw [hQpow] at hG2
    calc
      (1 : ℝ) = W^4*P^4 := by rw [← mul_pow,mul_comm W P,hPW,one_pow]
      _ ≤ W^4*(2*(G : ℝ)) := mul_le_mul_of_nonneg_left hG2 (pow_nonneg hW.le _)
      _ = _ := by ring
  have hC0 : 0 ≤ C := by linarith
  have hτ₃ : ((divisorTriples q).card : ℝ) ≤ (C*P)^2 := by
    have he : ((divisorTriples q).card : ℝ) ≤ (q.divisors.card : ℝ)^2 := by
      exact_mod_cast divisorTriples_card_le q (NeZero.ne q)
    exact he.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ _)
  have hcancel (k : ℕ) : P*W^(k+1) = W^k := by
    rw [pow_succ',← mul_assoc,hPW,one_mul]
  have hSnorm : ((divisorTriples q).card : ℝ)/(G : ℝ) ≤ (2*C^2)*W^2 := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (C*P)^2*(2*W^4) := mul_le_mul hτ₃ hGi (inv_nonneg.mpr hG0.le) (sq_nonneg _)
      _ = (2*C^2)*(P*W^((3 : ℕ)+1))*(P*W^((0 : ℕ)+1))/W := by
        field_simp [hW.ne']; ring
      _ = _ := by
        rw [hcancel,hcancel,pow_zero,mul_one]
        field_simp [hW.ne']
  have hGap : (q.divisors.card : ℝ)/(G : ℝ) ≤ (2*C)*W := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (C*P)*(2*W^4) := mul_le_mul hτ hGi (inv_nonneg.mpr hG0.le) (mul_nonneg hC0 hP0.le)
      _ = (2*C)*(P*W^((3 : ℕ)+1)) := by ring
      _ = (2*C)*W^3 := by rw [hcancel]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa only [pow_one] using pow_le_pow_of_le_one hW.le hW1 (by norm_num : 1 ≤ (3 : ℕ))
  have hTail : (q.divisors.card : ℝ)/(G : ℝ)^2 ≤ (4*C)*W^2 := by
    rw [div_eq_mul_inv,← inv_pow]
    calc
      _ ≤ (C*P)*(2*W^4)^2 := mul_le_mul hτ
        (pow_le_pow_left₀ (inv_nonneg.mpr hG0.le) hGi _) (sq_nonneg _) (mul_nonneg hC0 hP0.le)
      _ = (4*C)*(P*W^((7 : ℕ)+1)) := by ring
      _ = (4*C)*W^7 := by rw [hcancel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hW.le hW1 (by norm_num : 2 ≤ (7 : ℕ)))
        (by positivity)
  have hX : K*(q : ℝ)^(-(1 : ℝ)/5)+(q.divisors.card : ℝ)/(G : ℝ)^2 ≤ (K+4*C)*W^2 := by
    have hterm : (q : ℝ)^(-(1 : ℝ)/5) ≤ W^2 := by
      rw [hW2]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    exact (add_le_add (mul_le_mul_of_nonneg_left hterm hK) hTail).trans_eq (by ring)
  have hSX := Real.sqrt_le_sqrt hX
  rw [Real.sqrt_mul (by positivity : 0 ≤ K+4*C),Real.sqrt_sq hW.le] at hSX
  have hSE := Real.sqrt_le_sqrt hSnorm
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*C^2),Real.sqrt_sq hW.le] at hSE
  rw [← hWq]
  exact (add_le_add (add_le_add hSX (mul_le_mul_of_nonneg_left hSE (by norm_num))) hGap).trans_eq (by ring)




theorem m2_power_saving :
    ∃ K : ℝ, 0<K ∧ ∀ {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (_hR : R = m*q) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ∀ (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR],
        (∀ x, keepL x → jointlyCoprime q x.1) →
        (∀ x, keepR x → jointlyCoprime q x.1) →
        ‖fullM2Matrix (c : ZMod q) (r : ZMod R) keepL keepR‖ ≤
          K*(q : ℝ)^(-(1 : ℝ)/4000) := by
  obtain ⟨K,hK,hSmall⟩ := m2_small_budget
  obtain ⟨C,hC,hτ⟩ := card_divisors_subpower ((1 : ℝ)/4000) (by norm_num)
  let J := Real.sqrt (K+4*C)+2*Real.sqrt (2*C^2)+2*C
  have hJ : 0 ≤ J := by
    unfold J
    have hC0 : 0 ≤ C := by linarith
    positivity
  have hJ' : 0 < 1+J := by linarith
  refine ⟨1+J,hJ',?_⟩
  intro R m q iR iq im hR c r hr keepL keepR iL iP hL hP
  let Z := (q : ℝ)^((1 : ℝ)/1000)
  let G := ⌊Z⌋₊
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hZ : 0 < Z := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hq1) _
  obtain ⟨hG,hGq,hqG⟩ := floor_cutoff q
  change 0 < G at hG
  change (G : ℝ) ≤ Z at hGq
  change Z ≤ 2*(G : ℝ) at hqG
  by_cases hm : m ≤ G
  · calc
      _ ≤ ‖cutM2 q (c : ZMod q) (r : ZMod R) (primitivePair q)‖ :=
        fullM2_norm_le_primitive (c : ZMod q) (r : ZMod R) keepL keepR hL hP
      _ ≤ Real.sqrt (K*(q : ℝ)^(-(1 : ℝ)/5)+(q.divisors.card : ℝ)/(G : ℝ)^2) +
          2*Real.sqrt (((divisorTriples q).card : ℝ)/(G : ℝ)) +
          (q.divisors.card : ℝ)/(G : ℝ) :=
        hSmall hR c (r : ZMod R) G hG (by exact_mod_cast hm) hGq
      _ ≤ J*(q : ℝ)^(-(1 : ℝ)/4000) :=
        m2_budget_arithmetic K C hK.le hC q G hG hqG (hτ q (NeZero.ne q))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hmZ : Z < (m : ℝ) := (Nat.floor_lt hZ.le).mp (lt_of_not_ge hm)
    calc
      _ ≤ (m : ℝ)⁻¹ := full_m2_large_m_norm hR (c : ZMod q) r hr keepL keepR
      _ ≤ Z⁻¹ := inv_anti₀ hZ hmZ.le
      _ = (q : ℝ)^(-(1 : ℝ)/1000) := by
        unfold Z
        rw [show -(1 : ℝ)/1000 = -((1 : ℝ)/1000) by ring,Real.rpow_neg hq0]
      _ ≤ (q : ℝ)^(-(1 : ℝ)/4000) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ ≤ _ := by
        conv_lhs => rw [← one_mul ((q : ℝ)^(-(1 : ℝ)/4000))]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

def primitiveAtR (x : Row R) : Prop := jointlyCoprime R x.1

instance : DecidablePred (primitiveAtR (R:=R)) := by
  intro x
  unfold primitiveAtR jointlyCoprime
  infer_instance




theorem m2_primitive_ring_block :
    ∃ K : ℝ, 0<K ∧ ∀ {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (_hR : R = m*q) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ‖fullM2Matrix (c : ZMod q) (r : ZMod R) primitiveAtR primitiveAtR‖ ≤
        K*(q : ℝ)^(-(1 : ℝ)/4000) := by
  obtain ⟨K,hK,h⟩ := m2_power_saving
  refine ⟨K,hK,?_⟩
  intro R m q iR iq im hR c r hr
  have hq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  have hP (x : Row R) (hx : primitiveAtR x) : jointlyCoprime q x.1 :=
    Nat.Coprime.coprime_dvd_right hq hx
  exact h hR c r hr primitiveAtR primitiveAtR hP hP







end
end SmoothPred.M2Closure

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real
open SmoothPred.M2GramSupport SmoothPred.M2Closure
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical
noncomputable section

variable {I L M X Y : Type*} [Fintype I] [Fintype L] [Fintype M]
  [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

set_option maxHeartbeats 2000000 in
def vectorNorm {L : Type*} [Fintype L] (f : L → ℂ) : ℝ := sqrt (∑ p, ‖f p‖^2)




set_option maxHeartbeats 2000000 in
theorem sampled_tensor_pair (T : CellTable μ I L) (S : CellTable ν I M)
    (harea : T.area=S.area) (B : Matrix I I ℂ) (K : X → Y → ℂ)
    (xp : L → X) (yq : M → Y) (f : L → ℂ) (g : M → ℂ)
    {b c e d : ℝ} (hb : ‖B‖ ≤ b) (hc : 0 ≤ c) (he : 0≤e) (hd : 0≤d)
    (hBmax : ∀ i j, ‖B i j‖≤d)
    (hY : ∀ x q, IntegrableOn (K x) (S.region q) ν)
    (hX : ∀ p q, IntegrableOn (fun x => ∫ y in S.region q, K x y ∂ν) (T.region p) μ)
    (herr : ∀ p q, ∀ x ∈ T.region p, ∀ y ∈ S.region q, ‖K x y-K (xp p) (yq q)‖≤e)
    (hreal : ∀ i, l2Energy μ (realAct ν K (S.spread g i)) ≤
      c^2*l2Energy ν (S.spread g i))
    (hRealInt : ∀ i, Integrable (fun x => ‖realAct ν K (S.spread g i) x‖^2) μ)
    (hOuter : ∀ i, MemLp (tensorAct ν B K (S.spread g) i) 2 μ) :
    ‖finitePair (fun p q => (T.area:ℂ)*B (T.residue p) (S.residue q)*K (xp p) (yq q)) f g‖ ≤
      (b*c+T.area*d*e*(sqrt (Fintype.card L:ℝ)*sqrt (Fintype.card M:ℝ)))*
        (vectorNorm f*vectorNorm g) := by
  let m := T.area
  let H (p : L) (q : M) := B (T.residue p) (S.residue q)*cellAverage T S K p q
  let K₀ (p : L) (q : M) := (m:ℂ)*B (T.residue p) (S.residue q)*K (xp p) (yq q)
  let H₀ (p : L) (q : M) := (m:ℂ)*K₀ p q
  let k := sqrt (Fintype.card L:ℝ)*sqrt (Fintype.card M:ℝ)
  have hm : 0 < m := T.area_pos
  have hmain := tensor_bilinear μ ν B K (T.spread f) (S.spread g) hb hc hreal hRealInt
    hOuter (T.spread_memLp f)
  rw [tensor_spread_pair_eq T S B K f g hY hX,T.spread_energy,S.spread_energy,← harea] at hmain
  have hmain' : ‖finitePair H f g‖ ≤ b*c*m*(vectorNorm f*vectorNorm g) := by
    refine hmain.trans_eq ?_
    rw [sqrt_mul hm.le,sqrt_mul hm.le]
    unfold vectorNorm
    calc
      _ = b*c*(sqrt m*sqrt m)*(sqrt (∑ p, ‖f p‖^2)*sqrt (∑ q, ‖g q‖^2)) := by ring
      _ = _ := by rw [← sq,sq_sqrt hm.le]
  have herr' (p : L) (q : M) : ‖H₀ p q-H p q‖ ≤ d*(m*m*e) := by
    have h := cellAverage_error T S K p q (K (xp p) (yq q)) e
      (fun x => hY x q) (hX p q) (herr p q)
    rw [← harea] at h
    have heq : H₀ p q-H p q =
        (B (T.residue p) (S.residue q))*
          ((((m*m:ℝ):ℂ)*K (xp p) (yq q))-cellAverage T S K p q) := by
      simp only [H₀,K₀,H,Complex.ofReal_mul]
      ring
    rw [heq,norm_mul,norm_sub_rev]
    exact mul_le_mul (hBmax _ _) h (norm_nonneg _) hd
  have herr'' := finitePair_error (fun p q => H₀ p q-H p q) f g (d*(m*m*e))
    (by positivity) herr'
  have hfin := (finitePair_triangle H H₀ f g).trans (add_le_add hmain' herr'')
  have heq : ‖finitePair H₀ f g‖ = m*‖finitePair K₀ f g‖ := by
    rw [show finitePair H₀ f g = (m:ℂ)*finitePair K₀ f g from finitePair_const _ _ _ _,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg hm.le]
  rw [heq] at hfin
  apply le_of_mul_le_mul_left _ hm
  exact hfin.trans_eq (by unfold vectorNorm; ring)


set_option maxHeartbeats 2000000 in
def ringRow (R : ℕ) (p : Pos3) : Row R := ((p.1,p.2.1),p.2.2)

set_option maxHeartbeats 2000000 in
noncomputable def ringCells {W : Type*} (pos : W → Pos3) (hinj : Function.Injective pos)
    {R : ℕ} (hR : 0<R) {A C B : ℝ} (hA : 0<A) (hC : 0<C) (hB : 0<B)
    (h : A*C=B) : CellTable (volume : Measure Real3) (Row R) W where
  residue i := ringRow R (pos i)
  region i := gridCell R A C B (pos i)
  area := (R:ℝ)^3/B^2
  area_pos := by positivity
  meas i := gridCell_measurable R A C B (pos i)
  volume i := gridCell_volume R A C B hA hC hB h (pos i)
  separate i j hij hr := gridCells_disjoint hR hA hC hB (by
    exact Prod.ext (congrArg (fun z : Row R => z.1.1) hr)
      (Prod.ext (congrArg (fun z : Row R => z.1.2) hr) (congrArg (fun z : Row R => z.2) hr))) (fun he => hij (hinj he))



end
end SmoothPred.M3

end


section
namespace SmoothPred.M2SL2Lift

open scoped BigOperators Matrix.Norms.L2Operator
open Finset SmoothPred.M2DetBridge SmoothPred.M2GateFibre SmoothPred.M2GoodGram
  SmoothPred.M2LocalBound SmoothPred.M2Closure SmoothPred.M2GramSupport SmoothPred.M2GlobalCuts
  SmoothPred.M6Elimination

noncomputable section

variable {R q m : ℕ} [NeZero R] [NeZero q]



theorem jointlyCoprime_of_companion (x y : Vec q) (hxy : det x y = 1) :
    jointlyCoprime q x := by
  change (x.1.val.gcd x.2.val).gcd q = 1
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  have hu : p ∣ x.1.val :=
    (hd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
  have hv : p ∣ x.2.val :=
    (hd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
  have hq : p ∣ q := hd.trans (Nat.gcd_dvd_right _ _)
  have hzero₁ : (ZMod.cast x.1 : ZMod p) = 0 := by
    rw [ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
    exact hu
  have hzero₂ : (ZMod.cast x.2 : ZMod p) = 0 := by
    rw [ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
    exact hv
  have he := congrArg (ZMod.castHom hq (ZMod p)) hxy
  simp only [det,map_sub,map_mul,map_one,ZMod.castHom_apply,hzero₁,hzero₂,zero_mul,sub_self] at he
  have : Fact p.Prime := ⟨hp⟩
  exact zero_ne_one he

private theorem newPrimes_coprime (R q : ℕ) :
    q.Coprime (∏ p ∈ R.primeFactors.filter (fun p => ¬p∣q), p) := by
  apply Nat.Coprime.prod_right
  intro p hp
  obtain ⟨hpR,hpnq⟩ := Finset.mem_filter.mp hp
  exact ((Nat.prime_of_mem_primeFactors hpR).coprime_iff_not_dvd.mpr hpnq).symm




theorem lift_primitive_col (hqR : q ∣ R) (x y : Vec q) (hxy : det x y = 1) :
    ∃ h : Vec R, red (q:=q) h = x ∧ jointlyCoprime R h := by
  let e := ∏ p ∈ R.primeFactors.filter (fun p => ¬p∣q), p
  let z := Nat.chineseRemainder (newPrimes_coprime R q) x.1.val 1
  have hzq : z.val ≡ x.1.val [MOD q] := z.property.1
  have hze : z.val ≡ 1 [MOD e] := z.property.2
  let h : Vec R := ((z.val : ZMod R),(x.2.val : ZMod R))
  have hred : red (q:=q) h = x := by
    have hcast : (z.val : ZMod q) = x.1 := by
      exact ((ZMod.natCast_eq_natCast_iff z.val x.1.val q).mpr hzq).trans
        (ZMod.natCast_zmod_val x.1)
    apply Prod.ext
    · change (ZMod.cast (z.val : ZMod R) : ZMod q) = x.1
      rwa [ZMod.cast_natCast hqR]
    · change (ZMod.cast (x.2.val : ZMod R) : ZMod q) = x.2
      rw [ZMod.cast_natCast hqR,ZMod.natCast_zmod_val]
  refine ⟨h,hred,?_⟩
  change (h.1.val.gcd h.2.val).gcd R = 1
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  have hpR := hd.trans (Nat.gcd_dvd_right _ _)
  have hp1 := (hd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
  have hp2 := (hd.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
  have hz : p ∣ z.val := by
    have hh : ((h.1 : ZMod R).val.gcd R) = z.val.gcd R := gcd_val_natCast (q:=R) z.val
    exact (Nat.dvd_gcd hp1 hpR).trans (hh ▸ Nat.gcd_dvd_left z.val R)
  have hx2 : p ∣ x.2.val := by
    have hh : ((h.2 : ZMod R).val.gcd R) = x.2.val.gcd R := gcd_val_natCast (q:=R) x.2.val
    exact (Nat.dvd_gcd hp2 hpR).trans (hh ▸ Nat.gcd_dvd_left x.2.val R)
  by_cases hpq : p ∣ q
  · have hz0 : z.val ≡ 0 [MOD p] := hz.modEq_zero_nat
    have hx0 : x.1.val ≡ 0 [MOD p] := ((hzq.of_dvd hpq).symm).trans hz0
    have hx1 : p ∣ x.1.val := Nat.modEq_zero_iff_dvd.mp hx0
    have hxC : (x.1.val.gcd x.2.val).gcd q = 1 := jointlyCoprime_of_companion x y hxy
    exact hp.not_dvd_one (hxC ▸ Nat.dvd_gcd (Nat.dvd_gcd hx1 hx2) hpq)
  · have hpe : p ∣ e := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp,hpR,NeZero.ne R⟩,hpq⟩)
    have h1 : 1 ≡ 0 [MOD p] := ((hze.of_dvd hpe).symm).trans hz.modEq_zero_nat
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp h1)



theorem lift_det_one_cols (hqR : q ∣ R) (x y : Vec q) (hxy : det x y = 1) :
    ∃ h w : Vec R, det h w = 1 ∧ red (q:=q) h = x ∧ red (q:=q) w = y := by
  obtain ⟨h,hh,hprim⟩ := lift_primitive_col hqR x y hxy
  obtain ⟨w₀,hw₀⟩ := exists_det_one_of_coprime R h.1.val h.2.val hprim
  have hhw : det h w₀ = 1 := by
    have he : ((h.1.val : ZMod R),(h.2.val : ZMod R)) = h := by
      apply Prod.ext <;> exact ZMod.natCast_zmod_val _
    rwa [he] at hw₀
  have hQ : det x (red (q:=q) w₀) = 1 := by
    rw [← hh, red_det hqR,hhw,ZMod.cast_one hqR]
  let t := det y (red (q:=q) w₀)
  let w := lin h w₀ (t.val : ZMod R) 1
  refine ⟨h,w,?_,hh,?_⟩
  · rw [det_right_lin,hhw,mul_one]
  · rw [red_lin hqR,hh,ZMod.cast_natCast hqR,ZMod.natCast_zmod_val,ZMod.cast_one hqR]
    exact hxy ▸ reconstruct x (red (q:=q) w₀) y hQ

omit [NeZero R] [NeZero q] in
theorem det_columns {S : Type*} [CommRing S] (a b x y : S × S) (hb : det a b = 1) :
    det (lin a b x.1 x.2) (lin a b y.1 y.2) = det x y := by
  rw [det_lin_pair,hb,mul_one]
  rfl

omit [NeZero R] [NeZero q] in
def colPerm {S : Type*} [CommRing S] (a b : S × S) (hb : det a b = 1) :
    S × S ≃ S × S where
  toFun x := lin a b x.1 x.2
  invFun x := (det x b,det a x)
  left_inv x := Prod.ext (det_right_lin_coord a b x.1 x.2 hb)
    (by change det a (lin a b x.1 x.2) = x.2; rw [det_right_lin,hb,mul_one])
  right_inv x := reconstruct a b x hb

def reindexed {X : Type*} (A : Matrix X X ℂ) (E : X ≃ X) : Matrix X X ℂ :=
  fun x y => A (E x) (E y)

omit [NeZero R] [NeZero q] in
theorem permuted_matrix_norm_le {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℂ) (E : X ≃ X) :
    ‖reindexed A E‖ ≤ ‖A‖ := by
  let B : Matrix X X ℂ := fun x y => A (E x) (E y)
  change ‖B‖ ≤ ‖A‖
  rw [← Matrix.l2_opNorm_toEuclideanCLM B,← Matrix.l2_opNorm_toEuclideanCLM A]
  let T : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X := Matrix.toEuclideanCLM (n:=X) (𝕜:=ℂ) A
  let S : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ X := Matrix.toEuclideanCLM (n:=X) (𝕜:=ℂ) B
  change ‖S‖ ≤ ‖T‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  let g : EuclideanSpace ℂ X := WithLp.toLp 2 (fun z => f (E.symm z))
  have he (x : X) : (S f) x = (T g) (E x) := by
    have hl := congrArg (fun f : X → ℂ => f x) (Matrix.ofLp_toEuclideanCLM B f)
    have hr := congrArg (fun f : X → ℂ => f (E x)) (Matrix.ofLp_toEuclideanCLM A g)
    change (S f) x = (∑ y, A (E x) (E y)*f y) at hl
    change (T g) (E x) = (∑ y, A (E x) y*f (E.symm y)) at hr
    rw [hl,hr]
    exact Fintype.sum_equiv E _ _ (fun y => by rw [Equiv.symm_apply_apply])
  have hN (a : EuclideanSpace ℂ X) (F : X ≃ X) :
      (∑ x : X, ‖a (F x)‖^2) = ‖a‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv F _ _ (fun _ => rfl)
  have hS : ‖S f‖ = ‖T g‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [he]
    exact hN (T g) E
  have hg : ‖g‖ = ‖f‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [EuclideanSpace.norm_sq_eq]
    exact hN f E.symm
  rw [hS,← hg]
  exact T.le_opNorm g

def rotatedM2 (c : ZMod q) (r : ZMod R) (w v : Vec q) (keepL keepR : Row R → Prop)
    [DecidablePred keepL] [DecidablePred keepR] : Matrix (Row R) (Row R) ℂ :=
  fun x y => if keepL x ∧ keepR y then
    (q : ℂ)*determinantWeight c
      (lin w v (red (q:=q) x.1).1 (red (q:=q) x.1).2,ZMod.cast x.2)
      (lin w v (red (q:=q) y.1).1 (red (q:=q) y.1).2,ZMod.cast y.2) *
    wave (r*(det x.1 y.1-x.2+y.2))/(R : ℂ)^3 else 0

theorem pre_rotated_norm :
    ∃ C : ℝ, 0<C ∧ ∀ {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (_hR : R = m*q) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ∀ (w v : Vec q), det w v = 1 →
      ∀ (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR],
      (∀ x, keepL x → jointlyCoprime q x.1) →
      (∀ x, keepR x → jointlyCoprime q x.1) →
      ‖rotatedM2 (c : ZMod q) (r : ZMod R) w v keepL keepR‖ ≤
        C*(q : ℝ)^(-(1 : ℝ)/4000) := by
  obtain ⟨C,hC,hM⟩ := m2_power_saving
  refine ⟨C,hC,?_⟩
  intro R m q iR iq im hR c r hr w v hw keepL keepR iL iP hL hP
  let hRq : q ∣ R := ⟨m,hR.trans (Nat.mul_comm _ _)⟩
  obtain ⟨a,b,hab,ha,hb⟩ := lift_det_one_cols hRq w v hw
  let F := colPerm a b hab
  let E : Row R ≃ Row R := F.prodCongr (Equiv.refl (ZMod R))
  let L (x : Row R) := keepL (E.symm x)
  let P (x : Row R) := keepR (E.symm x)
  let _ : DecidablePred L := fun x => iL (E.symm x)
  let _ : DecidablePred P := fun x => iP (E.symm x)
  have hred (x : Vec R) :
      red (q:=q) (F x) = lin w v (red (q:=q) x).1 (red (q:=q) x).2 := by
    change red (lin a b x.1 x.2) = _
    rw [red_lin hRq,ha,hb]
    rfl
  have hprim (x : Row R) (hx : jointlyCoprime q (E.symm x).1) : jointlyCoprime q x.1 := by
    obtain ⟨z,hz⟩ := exists_det_one_of_coprime q (E.symm x).1.1.val (E.symm x).1.2.val hx
    have hZ : det (red (q:=q) (E.symm x).1) z = 1 := by
      simpa only [red,ZMod.cast_eq_val] using hz
    have hX : F (E.symm x).1 = x.1 := congrArg Prod.fst (E.apply_symm_apply x)
    have hW : det (red (q:=q) x.1) (lin w v z.1 z.2) = 1 := by
      rw [← hX,hred,det_columns w v _ z hw]
      exact hZ
    exact (jointlyCoprime_red_self x.1).mp (jointlyCoprime_of_companion _ _ hW)
  let A := fullM2Matrix (c : ZMod q) (r : ZMod R) L P
  have hA : ‖A‖ ≤ C*(q : ℝ)^(-(1 : ℝ)/4000) :=
    hM hR c r hr L P (fun x hx => hprim x (hL _ hx)) (fun x hx => hprim x (hP _ hx))
  have hB : rotatedM2 (c : ZMod q) (r : ZMod R) w v keepL keepR =
      reindexed A E := by
    ext x y
    change rotatedM2 (c : ZMod q) (r : ZMod R) w v keepL keepR x y = A (E x) (E y)
    unfold A
    rw [full_m2_entry]
    have hL' : L (E x) ↔ keepL x := by simp [L]
    have hP' : P (E y) ↔ keepR y := by simp [P]
    have hEx : (E x).2 = x.2 := rfl
    have hEy : (E y).2 = y.2 := rfl
    have hdet : det (E x).1 (E y).1 = det x.1 y.1 := det_columns a b x.1 y.1 hab
    have hQx : reduceRow q (E x) = (lin w v (red (q:=q) x.1).1 (red (q:=q) x.1).2,ZMod.cast x.2) :=
      Prod.ext (hred x.1) rfl
    have hQy : reduceRow q (E y) = (lin w v (red (q:=q) y.1).1 (red (q:=q) y.1).2,ZMod.cast y.2) :=
      Prod.ext (hred y.1) rfl
    unfold rotatedM2
    simp only [hL',hP',hdet,hEx,hEy,hQx,hQy]
  rw [hB]
  exact (permuted_matrix_norm_le A E).trans hA




end
end SmoothPred.M2SL2Lift

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real
open SmoothPred.M2GramSupport SmoothPred.M2GateFibre SmoothPred.M2SL2Lift SmoothPred.M2GoodGram
open SmoothPred.M2DetBridge SmoothPred.M6Elimination
open scoped ENNReal BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical
noncomputable section

variable {L M : Type*} [Fintype L] [Fintype M]

set_option maxHeartbeats 2000000 in
def rawRotated {R q : ℕ} [NeZero R] [NeZero q]
    (c : ZMod q) (r : ZMod R) (u v : Vec q) (keepL keepR : Row R → Prop)
    [DecidablePred keepL] [DecidablePred keepR] (x y : Row R) : ℂ :=
  (R:ℂ)^3 * rotatedM2 c r u v keepL keepR x y



set_option maxHeartbeats 2000000 in
theorem rawRotated_spell {R q : ℕ} [NeZero R] [NeZero q]
    (c : ZMod q) (r : ZMod R) (u v : Vec q) (keepL keepR : Row R → Prop)
    [DecidablePred keepL] [DecidablePred keepR] (x y : Row R) :
    rawRotated c r u v keepL keepR x y =
      if keepL x ∧ keepR y then
        (q : ℂ)*determinantWeight c
          (lin u v (red (q:=q) x.1).1 (red (q:=q) x.1).2,ZMod.cast x.2)
          (lin u v (red (q:=q) y.1).1 (red (q:=q) y.1).2,ZMod.cast y.2) *
        wave (r*(det x.1 y.1-x.2+y.2)) else 0 := by
  unfold rawRotated rotatedM2
  split
  · have he : (R:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne R
    field_simp [he]
  · exact mul_zero _

set_option maxHeartbeats 2000000 in
private theorem rotated_entry_norm {R q : ℕ} [NeZero R] [NeZero q]
    (c : ZMod q) (r : ZMod R) (u v : Vec q) (keepL keepR : Row R → Prop)
    [DecidablePred keepL] [DecidablePred keepR] (x y : Row R) :
    ‖rotatedM2 c r u v keepL keepR x y‖ ≤ (q:ℝ)/(R:ℝ)^3 := by
  unfold rotatedM2
  split
  · rw [norm_div,norm_pow,Complex.norm_natCast,norm_mul,norm_mul,Complex.norm_natCast,norm_wave,mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := determinantWeight_gate c
      (lin u v (red (q:=q) x.1).1 (red (q:=q) x.1).2,ZMod.cast x.2)
      (lin u v (red (q:=q) y.1).1 (red (q:=q) y.1).2,ZMod.cast y.2)
    have h₁ : ∀ i j : Row q, qGate i j ≤ 1 := by
      intro i j
      unfold qGate
      split <;> norm_num
    exact mul_le_of_le_one_right (by positivity) (h.trans (h₁ _ _))
  · rw [norm_zero]
    positivity




set_option maxHeartbeats 2000000 in
theorem m3_single_group :
    ∃ C₀ : ℝ, 0<C₀ ∧
    ∀ {R m q : ℕ} [NeZero R] [NeZero q] [NeZero m]
      (hR : R=m*q) (c : (ZMod q)ˣ) (r : ℕ), r.Coprime m →
      ∀ (u v : Vec q), det u v=1 →
      ∀ (keepL keepR : Row R → Prop) [DecidablePred keepL] [DecidablePred keepR],
      (∀ a, keepL a → jointlyCoprime q a.1) → (∀ a, keepR a → jointlyCoprime q a.1) →
      ∀ (A C B P : ℝ) (hA : 0<A) (hC : 0<C) (hB : 0<B) (hprod : A*C=B)
        (lp : L → Pos3) (rp : M → Pos3) (hl : Function.Injective lp) (hr : Function.Injective rp)
        (W : Real3 → Real3 → ℂ) (f : L → ℂ) (g : M → ℂ) (σ δ : ℝ),
        0≤σ → 0≤δ →
        let V := (volume : Measure Real3)
        let T := ringCells lp hl (NeZero.pos R) hA hC hB hprod
        let S := ringCells rp hr (NeZero.pos R) hA hC hB hprod
        let K := realWindow P W
        (∀ (x : Real3) (q' : M), IntegrableOn (K x) (S.region q') V) →
        (∀ p' q', IntegrableOn (fun x => ∫ y in S.region q', K x y ∂V) (T.region p') V) →
        (∀ p' q', ∀ x ∈ T.region p', ∀ y ∈ S.region q',
          ‖K x y-K (anchor A C B (lp p')) (anchor A C B (rp q'))‖≤δ) →
        (∀ i, l2Energy V (realAct V K (S.spread g i)) ≤ σ^2*l2Energy V (S.spread g i)) →
        (∀ i, MemLp (realAct V K (S.spread g i)) 2 V) →
        ‖finitePair (fun p' q' =>
          ((1:ℂ)/(B:ℂ)^2)*rawRotated (c:ZMod q) (r:ZMod R) u v keepL keepR
            (ringRow R (lp p')) (ringRow R (rp q'))*
          K (anchor A C B (lp p')) (anchor A C B (rp q'))) f g‖ ≤
        (C₀*(q:ℝ)^(-(1:ℝ)/4000)*σ +
          (q:ℝ)/B^2*δ*(sqrt (Fintype.card L:ℝ)*sqrt (Fintype.card M:ℝ)))*
        (vectorNorm f*vectorNorm g) := by
  obtain ⟨C₀,hC₀,hFinite⟩ := pre_rotated_norm
  refine ⟨C₀,hC₀,?_⟩
  intro R m q iR iq im hR c r hrc u v huv keepL keepR iL iRR hL hR' A C B P hA hC hB hprod
    lp rp hl hr W f g σ δ hσ hδ
  dsimp only
  intro hY hX herr hS hO
  let V := (volume : Measure Real3)
  let T := ringCells lp hl (NeZero.pos R) hA hC hB hprod
  let S := ringCells rp hr (NeZero.pos R) hA hC hB hprod
  let K := realWindow P W
  let F := rotatedM2 (c:ZMod q) (r:ZMod R) u v keepL keepR
  have hBnorm := hFinite hR c r hrc u v huv keepL keepR hL hR'
  have ho (i : Row R) : MemLp (tensorAct V F K (S.spread g) i) 2 V := by
    change MemLp (fun x => ∑ j, F i j * realAct V K (S.spread g j) x) 2 V
    exact memLp_finsetSum (univ : Finset (Row R)) (fun j _ => (hO j).const_mul (F i j))
  have hmain := sampled_tensor_pair T S rfl F K (fun p => anchor A C B (lp p))
    (fun q' => anchor A C B (rp q')) f g hBnorm hσ hδ
    (show (0:ℝ)≤(q:ℝ)/(R:ℝ)^3 by positivity) (rotated_entry_norm _ _ _ _ _ _)
    hY hX herr hS (fun i => (memLp_two_iff_integrable_sq_norm (hO i).aestronglyMeasurable).mp (hO i)) ho
  have hscale : T.area*((q:ℝ)/(R:ℝ)^3) = (q:ℝ)/B^2 := by
    change (R:ℝ)^3/B^2*((q:ℝ)/(R:ℝ)^3) = _
    have hh : (R:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne R
    field_simp
  have hK (p : L) (q' : M) :
      (T.area:ℂ)*F (T.residue p) (S.residue q') =
      ((1:ℂ)/(B:ℂ)^2)*rawRotated (c:ZMod q) (r:ZMod R) u v keepL keepR
        (ringRow R (lp p)) (ringRow R (rp q')) := by
    have hT : (T.area:ℂ)=(R:ℂ)^3/(B:ℂ)^2 := by
      change (((R:ℝ)^3/B^2:ℝ):ℂ) = _
      push_cast
      rfl
    rw [hT]
    unfold rawRotated
    change (R:ℂ)^3/(B:ℂ)^2*F (T.residue p) (S.residue q') =
      1/(B:ℂ)^2*((R:ℂ)^3*F (T.residue p) (S.residue q'))
    ring
  simp_rw [hK,hscale] at hmain
  exact hmain


end
end SmoothPred.M3

end
