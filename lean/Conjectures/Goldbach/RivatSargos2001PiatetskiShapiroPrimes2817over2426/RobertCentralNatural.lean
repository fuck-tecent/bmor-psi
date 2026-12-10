import Conjectures.Cuts.Task31e1f893f221331ee19710f3
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SixthMoment
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertFourthMoment

namespace RivatSargos2001
open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK vdC_second_derivative)
noncomputable section

/-- On a quadratic frequency band beginning at 64/N the second forward
    difference has constant sign throughout the integer summation range. -/
theorem rs_central_pointwise {N : ℕ} (hN : 0 < N) {d x g : ℝ} (hd : 0 < d)
    (hscale : 64 ≤ (N:ℝ)*d) (hx : x ∈ Set.Icc d (2*d)) (hg : |g| ≤ 1/(N:ℝ)^3) :
    ‖∑ n ∈ Ioc N (2*N), typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*g)‖^2 ≤ 2304*(N:ℝ)^2*d := by
  let f (n : ℕ) := (n:ℝ)^2*x+(n:ℝ)^4*g
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N:ℝ) := by linarith
  have hh (n : ℕ) (_ : N < n) (hnb : n < 2*N) :
      d ≤ (f (n+1+1)-f (n+1))-(f (n+1)-f n) ∧
      (f (n+1+1)-f (n+1))-(f (n+1)-f n) ≤ 5*d := by
    have eqd : (f (n+1+1)-f (n+1))-(f (n+1)-f n) =
        2*x+g*(12*((n:ℝ)+1)^2+2) := by dsimp [f]; push_cast; ring
    have hnr : (n:ℝ)+1 ≤ 2*(N:ℝ) := by exact_mod_cast hnb
    have hsq := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity) hnr 2
    have hNN := mul_le_mul hNr hNr (by norm_num : (0:ℝ) ≤ 1) hN0.le
    have hcoef : 12*((n:ℝ)+1)^2+2 ≤ 50*(N:ℝ)^2 := by nlinarith only [hsq,hNN]
    have hab : |g*(12*((n:ℝ)+1)^2+2)| ≤ d := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 12*((n:ℝ)+1)^2+2)]
      apply (mul_le_mul hg hcoef (by positivity) (by positivity)).trans
      rw [show 1/(N:ℝ)^3*(50*(N:ℝ)^2) = 50/(N:ℝ) by field_simp]
      exact (div_le_iff₀ hN0).mpr (by linarith only [hscale])
    rw [eqd]
    constructor <;> linarith only [(abs_le.mp hab).1,(abs_le.mp hab).2,hx.1,hx.2]
  have h := vdC_second_derivative (f := f) (a := N) (b := 2*N) (by omega) hd (by norm_num : (1:ℝ) ≤ 5)
    (fun n hn hb => (hh n hn hb).1) (fun n hn hb => (hh n hn hb).2)
  have hs := Real.sqrt_pos.mpr hd
  have hi : 1/Real.sqrt d ≤ (N:ℝ)*Real.sqrt d := by
    apply (div_le_iff₀ hs).mpr
    rw [mul_assoc,Real.mul_self_sqrt hd.le]
    linarith only [hscale]
  have hu : ‖∑ n ∈ Ioc N (2*N), eK (f n)‖ ≤ 48*(N:ℝ)*Real.sqrt d := by
    push_cast at h
    linarith only [h,hi]
  change ‖∑ n ∈ Ioc N (2*N), eK (f n)‖^2 ≤ _
  have hw := pow_le_pow_left₀ (norm_nonneg _) hu 2
  calc
    _ ≤ _ := hw
    _ = _ := by rw [mul_pow,Real.sq_sqrt hd.le]; ring

end
end RivatSargos2001

namespace RivatSargos2001
open Finset MeasureTheory
noncomputable section

def rsCN (N : ℕ) (x y : ℝ) := ‖∑ n ∈ Ioc N (2*N), typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y)‖

def rsCM (N k : ℕ) (a b L : ℝ) := ∫ x : ℝ in a..b, ∫ y : ℝ in -L..L, (rsCN N x y)^k

def rsCLog (N : ℕ) : ℝ := (1+Real.log (33*(N:ℝ)+1))^3

private theorem cn_cont (N k : ℕ) :
    Continuous (fun p : ℝ × ℝ => (rsCN N p.1 p.2)^k) := by
  unfold rsCN typeIPhase; fun_prop

private theorem cn_inner (N k : ℕ) (L : ℝ) :
    Continuous (fun x : ℝ => ∫ y : ℝ in -L..L, (rsCN N x y)^k) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun x y => (rsCN N x y)^k) (cn_cont N k) _ _

private theorem cn_trivial (N : ℕ) (x y : ℝ) : rsCN N x y ≤ N := by
  have hh := norm_sum_le (Ioc N (2*N)) (fun n : ℕ => typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*y))
  have hu (t : ℝ) : ‖typeIPhase t‖=1 := Complex.norm_exp_ofReal_mul_I _
  change ‖_‖ ≤ _
  apply hh.trans
  simp only [hu,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
  exact_mod_cast (show 2*N-N ≤ N by omega)

theorem rs_centered_fourth {N : ℕ} (hN : 0 < N) {D : ℝ} (hD : 0 < D) (hnD : 1 ≤ D*N) :
    rsCM N 4 0 D (1/(N:ℝ)^3) ≤ 93600*D/(N:ℝ)*rsCLog N := by
  let L := 1/(N:ℝ)^3
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hL : 0 < L := by dsimp [L]; positivity
  have hq := rs_fourth_rectangle hN hD (show 0 < 2*L by positivity) hnD
    (show 1 ≤ 2*L*(N:ℝ)^3 by dsimp [L]; field_simp; norm_num) (-L)
  have htrans (x : ℝ) : (∫ y : ℝ in 0..2*L, (rsCN N x (-L+y))^4) =
      ∫ y : ℝ in -L..L, (rsCN N x y)^4 := by
    simpa only [add_zero,show -L+2*L=L by ring] using
      intervalIntegral.integral_comp_add_left (fun y : ℝ => (rsCN N x y)^4) (-L) (a := 0) (b := 2*L)
  change (∫ x : ℝ in 0..D, ∫ y : ℝ in 0..2*L, (rsCN N x (-L+y))^4) ≤ _ at hq
  simp_rw [htrans] at hq
  apply hq.trans
  have hg : 1+Real.log ((N:ℝ)+1) ≤ 1+Real.log (33*(N:ℝ)+1) := by
    gcongr; linarith
  have ha := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ 93600*D/(N:ℝ)*(1+Real.log (33*(N:ℝ)+1))^2 by positivity)
  dsimp only [rsCLog,L]
  convert ha using 1 <;> field_simp
  ring

private theorem cn_band {N : ℕ} {a b D L U : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D)
    (hL : 0 < L) (hU : 0 ≤ U)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc (-L) L, (rsCN N x y)^2 ≤ U) :
    rsCM N 6 a b L ≤ U*rsCM N 4 0 D L := by
  let F (e : ℕ) (x : ℝ) := ∫ y : ℝ in -L..L, (rsCN N x y)^e
  have hc (e : ℕ) : Continuous (F e) := cn_inner N e L
  have hp (x : ℝ) : 0 ≤ F 4 x := intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
  have point (x : ℝ) (hx : x ∈ Set.Icc a b) : F 6 x ≤ U*F 4 x := by
    dsimp [F]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
    · apply Continuous.intervalIntegrable; unfold rsCN typeIPhase; fun_prop
    · apply Continuous.intervalIntegrable; unfold rsCN typeIPhase; fun_prop
    intro y hy
    rw [show (rsCN N x y)^6=(rsCN N x y)^2*(rsCN N x y)^4 by ring]
    exact mul_le_mul_of_nonneg_right (h x hx y hy) (by positivity)
  calc
    _ ≤ ∫ x : ℝ in a..b, U*F 4 x := intervalIntegral.integral_mono_on hab
      ((hc 6).intervalIntegrable _ _) ((continuous_const.mul (hc 4)).intervalIntegrable _ _) point
    _ = U*(∫ x : ℝ in a..b,F 4 x) := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall hp) ((hc 4).intervalIntegrable 0 D)) hU

/-- The lower-frequency sixth moment is logarithmic over the full range.
    The split point is 64/N; the upper piece uses one uniform supremum. -/
theorem rs_central_nat {N : ℕ} (hN : 0 < N) :
    rsCM N 6 0 (1/Real.sqrt N) (1/(N:ℝ)^3) ≤ 230000000*rsCLog N := by
  let D := 1/Real.sqrt N
  let P := 64/(N:ℝ)
  let L := 1/(N:ℝ)^3
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N:ℝ) := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hlog : 0 ≤ rsCLog N := by unfold rsCLog; apply pow_nonneg; have hh := Real.log_nonneg (show 1 ≤ 33*(N:ℝ)+1 by linarith); linarith
  have hPval : P*(N:ℝ)=64 := by dsimp [P]; field_simp
  have hDval : (N:ℝ)*D^2=1 := by dsimp [D]; rw [div_pow,one_pow,Real.sq_sqrt hN0.le]; field_simp
  have hnD : 1 ≤ D*(N:ℝ) := by
    dsimp [D]; rw [one_div_mul_eq_div]; apply (le_div_iff₀ (Real.sqrt_pos.mpr hN0)).mpr
    rw [one_mul]
    nlinarith only [Real.sq_sqrt hN0.le,Real.one_le_sqrt.mpr hNr,sq_nonneg (Real.sqrt (N:ℝ)-1)]
  have hlow (b : ℝ) (hb : 0 ≤ b) (hbP : b ≤ P) : rsCM N 6 0 b L ≤ 5990400*rsCLog N := by
    have hx := cn_band (N := N) (D := P) le_rfl hb hbP hL (sq_nonneg (N:ℝ)) fun x _ y _ =>
      pow_le_pow_left₀ (norm_nonneg _) (cn_trivial N x y) 2
    have hh := rs_centered_fourth hN hP (show 1 ≤ P*N by linarith only [hPval])
    apply hx.trans ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_)
    dsimp [P]; field_simp; ring_nf; rfl
  by_cases hDP : D ≤ P
  · exact (hlow D hD.le hDP).trans (by linarith only [hlog])
  · have hpD := (lt_of_not_ge hDP).le
    have top := cn_band (N := N) (D := D) hP.le hpD le_rfl hL
      (show 0 ≤ 2304*(N:ℝ)^2*D by positivity) (fun x hx y hy => by
        have hx0 := hP.trans_le hx.1
        have hsc := mul_le_mul_of_nonneg_right hx.1 hN0.le
        rw [hPval] at hsc
        have h := rs_central_pointwise hN hx0 (by linarith only [hsc]) (show x ∈ Set.Icc x (2*x) from ⟨le_rfl,by linarith⟩) (abs_le.mpr hy)
        exact h.trans (mul_le_mul_of_nonneg_left hx.2 (by positivity)))
    have h4 := rs_centered_fourth hN hD hnD
    have hu := top.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have he : (2304*(N:ℝ)^2*D)*(93600*D/(N:ℝ)*rsCLog N) = 215654400*rsCLog N := by
      calc
        _ = 215654400*((N:ℝ)*D^2)*rsCLog N := by field_simp; ring
        _ = _ := by rw [hDval]; ring
    rw [he] at hu
    have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume) ((cn_inner N 6 L).intervalIntegrable 0 P)
      ((cn_inner N 6 L).intervalIntegrable P D)
    change rsCM N 6 0 P L + rsCM N 6 P D L = rsCM N 6 0 D L at ha
    change rsCM N 6 0 D L ≤ _
    rw [← ha]
    linarith only [hlow P hP.le le_rfl,hu,hlog]

end
end RivatSargos2001
