import Conjectures.TriangleLogSaving.Ir5.Window

/- IR5. Put the oscillatory perturbation into two real amplitudes.
After division by the frequency squared their first two derivatives
are uniformly bounded. Use the quadratic model from SI10V3 by yxydw98,
9959581cb24288677a08c394bed8693e57f2c22e, via the family estimate in Morse. -/
open Real Set MeasureTheory
namespace SineWindow
noncomputable section

def qc (x : ℝ) := cos (sin x)
def qs (x : ℝ) := sin (sin x)

lemma zsplit (x t : ℝ) : z (sin x+t) =
    ((qc x:ℂ)+Complex.I*(qs x:ℂ))*z t := by
  unfold z qc qs
  rw [Complex.ofReal_add,mul_add,Complex.exp_add,mul_comm Complex.I,
    Complex.exp_ofReal_mul_I,mul_comm _ Complex.I]

lemma partInt {w q : ℝ → ℝ} (hw : ∀ n : ℕ, ContDiff ℝ n w)
    (hout : ∀ t : ℝ, t ∉ Ioo (1/2:ℝ) 2 → w t = 0)
    (hq : Continuous q) {X ω : ℝ} (hx : 0 < X) (hω : 1 ≤ ω) (k : ℕ) :
    Integrable (part w q X ω k) := by
  have hp : 0 < 2*π*X := by positivity
  have hcont : Continuous (part w q X ω k) := by
    have h : part w q X ω k = fun y =>
        ((ω^2 * amp (fun t => w (line t)) shift q ω ((y-π*X)/(3*π*X)):ℝ):ℂ) *
        z (phase y + y*log k) := by
      funext y
      rw [rescale hout q hx hω]
      rfl
    rw [h]
    have hv := (wl hw 0).continuous
    have ha := (ashift 0).continuous
    have hb := (phase_smooth 0).continuous
    have hv' := (hw 0).continuous
    unfold amp z line
    fun_prop
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := π*X) (b := 4*π*X))
  intro y hy
  have h : y/(2*π*X) ∈ Ioo (1/2:ℝ) 2 := by
    by_contra he
    apply hy
    unfold part
    rw [hout _ he,zero_mul,Complex.ofReal_zero,zero_mul]
  rw [mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

lemma pointwise {w : ℝ → ℝ}
    (hout : ∀ t : ℝ, t ∉ Ioo (1/2:ℝ) 2 → w t = 0)
    {X : ℝ} (hx : 16 ≤ X) (ω : ℝ) (k : ℕ) (y : ℝ) :
    (w (y/(2*π*X)):ℂ) * z (y*(1-log (y/(2*π))) +
      sin (ω*log (y/(2*π)/X)) + y*log k) =
    part w qc X ω k y + Complex.I * part w qs X ω k y := by
  unfold part
  by_cases hy : y/(2*π*X) ∈ Ioo (1/2:ℝ) 2
  · have h1 : 1 ≤ y := by
      have xp : 0 < X := by linarith
      have hp := (lt_div_iff₀ (show 0 < 2*π*X by positivity)).mp hy.1
      nlinarith [Real.pi_gt_three]
    have he : y*(1-log (y/(2*π))) = phase y := by unfold phase; rw [liftPos_eq h1]
    rw [div_div,he,add_comm (phase y),add_assoc,zsplit]
    push_cast
    ring
  rw [hout _ hy]
  simp

lemma finish {X ω A B : ℝ} {k : ℕ} {J U L : ℂ} {x : ℝ}
    (hx : 16 ≤ X) (hk : X ≤ (k:ℝ)) (hω : 1 ≤ ω) (ha : 0 < A) (hb : 0 < B)
    (hj : J = U + Complex.I*L)
    (hu : ‖U - ((qc x*(2*π*√k):ℝ):ℂ)*z (-π/4)‖ ≤ A*ω^2*√X/X)
    (hl : ‖L - ((qs x*(2*π*√k):ℝ):ℂ)*z (-π/4)‖ ≤ B*ω^2*√X/X) :
    ‖J / ((2*π*√k:ℝ):ℂ) - z (sin x-π/4)‖ ≤ (A+B)*ω^4/X := by
  have xp : 0 < X := by linarith
  have kp : 0 < (k:ℝ) := by linarith
  let c := 2*π*√k
  have cp : 0 < c := by unfold c; positivity
  have hz : (c:ℂ) ≠ 0 := by exact_mod_cast cp.ne'
  have sum : ‖J - z (sin x-π/4)*(c:ℂ)‖ ≤ (A+B)*ω^2*√X/X := by
    let a := U - ((qc x*c:ℝ):ℂ)*z (-π/4)
    let b := L - ((qs x*c:ℝ):ℂ)*z (-π/4)
    rw [show J - z (sin x-π/4)*(c:ℂ) = a + Complex.I*b by
      rw [hj,sub_eq_add_neg (sin x),← neg_div,zsplit]
      unfold a b
      push_cast
      ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_I,one_mul]
    exact (add_le_add hu hl).trans_eq (by ring)
  have hs : √X ≤ c := (Real.sqrt_le_sqrt hk).trans
    (le_mul_of_one_le_left (sqrt_nonneg _) (by linarith [Real.pi_gt_three]))
  have hp : ω^2 ≤ ω^4 := pow_le_pow_right₀ hω (by decide)
  change ‖J/(c:ℂ)-_‖ ≤ _
  rw [div_sub' hz,mul_comm (c:ℂ),norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp,div_le_iff₀ cp]
  apply sum.trans
  rw [div_mul_eq_mul_div]
  gcongr

end
end SineWindow

open SineWindow

theorem Conjectures.TriangleLogSaving.Ir5 : (
let e := fun t : ℝ => Complex.exp (Complex.I * (t:ℂ))
let R := fun X : ℕ => Finset.Icc X (5*X/4)
let f := fun (X : ℕ) (ω : ℝ) (x : ℝ) => Real.sin (ω*Real.log (x/X))
∀ w : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j w) →
 (∀ y : ℝ, y ∉ Set.Ioo (1/2:ℝ) 2 → w y = 0) →
 (∀ y ∈ Set.Icc (1:ℝ) (5/4), w y = 1) →
∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X → ∀ ω : ℝ, 1 ≤ ω → ω^8 ≤ X →
let B := fun y : ℝ => y*(1-Real.log (y/(2*Real.pi))) + f X ω (y/(2*Real.pi))
∀ k ∈ R X,
 let I := ∫ y : ℝ, (w (y/(2*Real.pi*X)):ℂ) * e (B y+y*Real.log k)
 ‖I / ((2*Real.pi*Real.sqrt k:ℝ):ℂ) - e (f X ω k-Real.pi/4)‖ ≤ C*ω^4/X) := by
  intro e R f w hw hout hw1
  have hqc (n : ℕ) : ContDiff ℝ n qc := by unfold qc; fun_prop
  have hqs (n : ℕ) : ContDiff ℝ n qs := by unfold qs; fun_prop
  obtain ⟨A,ha,hA⟩ := part_sum hw hout hw1 hqc
    (by intro x; unfold qc; rw [Real.sin_add_two_pi])
  obtain ⟨C,hc,hC⟩ := part_sum hw hout hw1 hqs
    (by intro x; unfold qs; rw [Real.sin_add_two_pi])
  refine ⟨A+C, by positivity, ?_⟩
  intro X hX ω hω _ B k hk I
  have hx : 16 ≤ (X:ℝ) := by exact_mod_cast hX
  have xp : 0 < (X:ℝ) := by linarith
  have hk' := Finset.mem_Icc.mp hk
  have hl : (X:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk'.1
  have hh : (k:ℝ) ≤ 5*(X:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mp hk'.2
  have he : I = (∫ y, part w qc X ω k y) + Complex.I*(∫ y, part w qs X ω k y) := by
    rw [← integral_const_mul,← integral_add (partInt hw hout (hqc 0).continuous xp hω k)
      ((partInt hw hout (hqs 0).continuous xp hω k).const_mul _)]
    unfold I
    apply integral_congr_ae
    filter_upwards with y
    exact pointwise hout hx ω k y
  exact finish hx hl hω ha hc he (hA X ω hx hω k hl hh) (hC X ω hx hω k hl hh)
