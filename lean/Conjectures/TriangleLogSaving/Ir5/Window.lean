import Conjectures.TriangleLogSaving.Ir5.Phase
import Conjectures.TriangleLogSaving.Ir5.Morse
import Conjectures.TriangleLogSaving.Ir5.Amplitude

open Real Set MeasureTheory
namespace SineWindow
noncomputable section

def z (t : ℝ) := Complex.exp (Complex.I * (t : ℂ))
def line (t : ℝ) := (1+3*t)/2
def shift (t : ℝ) := log (liftPos (4*line t)/4)

lemma wl {w : ℝ → ℝ} (hw : ∀ n : ℕ, ContDiff ℝ n w) (n : ℕ) :
    ContDiff ℝ n (fun t => w (line t)) := by
  have h := hw n
  unfold line
  fun_prop

lemma ashift (n : ℕ) : ContDiff ℝ n shift := by
  have h := liftPos_smooth n
  have hd (y : ℝ) : liftPos y/4 ≠ 0 := (div_pos (liftPos_pos _) (by norm_num)).ne'
  unfold shift line
  apply ContDiff.log _ (fun x => hd (4*((1+3*x)/2)))
  fun_prop

lemma loc {X : ℝ} (hx : 0 < X) (y : ℝ) :
    line ((y-π*X)/(3*π*X)) = y/(2*π*X) := by
  unfold line
  have hp := Real.pi_pos
  field_simp
  ring

lemma z₀ (k : ℕ) :
    z (2*π*k-π/4) = z (-π/4) := by
  unfold z
  rw [show Complex.I * ((2*π*(k:ℝ)-π/4 : ℝ) : ℂ) =
    (k:ℂ)*(2*π*Complex.I)+Complex.I*((-π/4:ℝ):ℂ) by push_cast; ring,
    Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,one_mul]

def part (w q : ℝ → ℝ) (X ω : ℝ) (k : ℕ) (y : ℝ) :=
  ((w (y/(2*π*X)) * q (ω*log (y/(2*π*X))) : ℝ) : ℂ) * z (phase y + y*log k)

lemma rescale {w : ℝ → ℝ} (hout : ∀ t : ℝ, t ∉ Ioo (1/2:ℝ) 2 → w t = 0)
    (q : ℝ → ℝ) {X ω : ℝ} (hx : 0 < X) (hω : 1 ≤ ω) (y : ℝ) :
    ω^2 * amp (fun x => w (line x)) shift q ω ((y-π*X)/(3*π*X)) =
      w (y/(2*π*X)) * q (ω*log (y/(2*π*X))) := by
  have hp : 0 < ω := by linarith
  simp only [amp,shift]
  rw [mul_div_cancel₀ _ (by positivity),loc hx]
  by_cases h : y/(2*π*X) ∈ Ioo (1/2:ℝ) 2
  · rw [liftPos_eq (by linarith [h.1] : 1 ≤ 4*(y/(2*π*X))),mul_div_cancel_left₀ _ (by norm_num)]
  rw [hout _ h,zero_mul,zero_mul]

lemma mainTerm {X : ℝ} (hx : 16 ≤ X) {k : ℕ} (hk : X ≤ (k:ℝ)) :
    let y := 2*π*k
    deriv phase y + log k = 0 ∧
    z (phase y + y*log k - π/4) = z (-π/4) ∧
    √(2*π/|iteratedDeriv 2 phase y|) = 2*π*√k := by
  intro y
  have kp : 0 < (k:ℝ) := by linarith
  have hπ : 0 < 2*π := by positivity
  have hy : 1 < y := by unfold y; nlinarith [Real.pi_gt_three]
  have hy' : 0 < y := by linarith
  have eq : y/(2*π) = k := mul_div_cancel_left₀ _ hπ.ne'
  refine ⟨by rw [phase_d hy,eq,neg_add_cancel],?_,?_⟩
  · rw [show phase y + y * log k = 2*π*k by
      unfold phase
      rw [liftPos_eq hy.le,eq]
      unfold y
      ring]
    exact z₀ _
  · rw [phase_d2 hy,abs_neg,abs_of_pos (by positivity : 0 < 1/y),
      show 2*π/(1/y) = (2*π)^2*(k:ℝ) by unfold y; field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hπ.le]

lemma rangeData {X : ℝ} (hx : 16 ≤ X) {k : ℕ} (hk : X ≤ (k:ℝ)) (hk' : (k:ℝ) ≤ 5*X/4) :
    let T := 3*π*X
    2*π*k ∈ Icc (π*X) (π*X+T) ∧
      X/T^2+1/X ≤ 1/4 ∧ X/T^2+1/X ≤ 2/X := by
  intro T
  have xp : 0 < X := by linarith
  have ht : X ≤ T := le_mul_of_one_le_left xp.le (by linarith [Real.pi_gt_three])
  have ht' := xp.trans_le ht
  have hb : X/T^2 ≤ 1/X := by
    rw [div_le_div_iff₀ (by positivity) xp]
    nlinarith only [pow_le_pow_left₀ xp.le ht 2]
  have he : 1/X ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) hx
  refine ⟨?_,by linarith,by rw [show 2/X = 1/X + 1/X by ring]; linarith⟩
  unfold T
  constructor <;> nlinarith [Real.pi_pos]

lemma part_sum {w q : ℝ → ℝ} (hw : ∀ n : ℕ, ContDiff ℝ n w)
    (hout : ∀ t : ℝ, t ∉ Ioo (1/2:ℝ) 2 → w t = 0)
    (hw1 : ∀ t ∈ Icc (1:ℝ) (5/4), w t = 1)
    (hq : ∀ n : ℕ, ContDiff ℝ n q) (hp : Function.Periodic q (2*π)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X ω : ℝ, 16 ≤ X → 1 ≤ ω →
    ∀ k : ℕ, X ≤ k → (k:ℝ) ≤ 5*X/4 →
      ‖(∫ y, part w q X ω k y) -
        ((q (ω*log (k/X))*(2*π*√k):ℝ):ℂ) * z (-π/4)‖ ≤
        C*ω^2*√X/X := by
  have hs (t : ℝ) (ht : t ∉ Ioo (0:ℝ) 1) : w (line t) = 0 := by
    apply hout
    unfold line
    exact fun h => ht ⟨by linarith [h.1],by linarith [h.2]⟩
  obtain ⟨M,hM,hm⟩ := amplitude (wl hw) ashift hq hp hs
  obtain ⟨C,hC,stat⟩ := stationary_phase_family (fun _ => 4) (by intro; norm_num)
    M M M hM hM hM
  refine ⟨2*C,by positivity,?_⟩
  intro X ω hx hω k hk hk'
  have xp : 0 < X := by linarith
  have wp : 0 < ω := by linarith
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hm ω hω
  let T := 3*π*X
  let y₀ := 2*π*k
  let g := amp (fun t => w (line t)) shift q ω
  let W := fun y => g ((y-π*X)/T)
  obtain ⟨hy,hα,hα'⟩ := rangeData hx hk hk'
  obtain ⟨hd,hz,hmul⟩ := mainTerm hx hk
  have h := stat g h₁ h₂ h₃ h₄ h₅ X (π*X) T phase k y₀ (by linarith) (by unfold T; positivity)
    hα phase_smooth (fun _ hy => (phase_bounds hx hy).1)
    (fun j h3 h4 _ hy => (phase_bounds hx hy).2 j h3 h4) hy hd
  let F : ℝ → ℂ := fun y => (W y : ℂ) * z (phase y + y*log k)
  change ‖(∫ y, F y) -
    ((W y₀ * √(2*π/|iteratedDeriv 2 phase y₀|) : ℝ):ℂ) *
    z (phase y₀ + y₀*log k - π/4)‖ ≤ C*√X*(X/T^2+1/X) at h
  rw [hz,hmul] at h
  have eq : (∫ y, part w q X ω k y) = ((ω^2:ℝ):ℂ) * ∫ y, F y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold F part
    rw [← mul_assoc,← Complex.ofReal_mul,show ω^2*W y = _ from rescale hout q xp hω y]
  have he : ω^2 * W y₀ = q (ω*log (k/X)) := by
    rw [show ω^2*W y₀ = _ from rescale hout q xp hω y₀,
      show y₀/(2*π*X) = k/X by unfold y₀; have := Real.pi_pos; field_simp,
      hw1 _ ⟨(le_div_iff₀ xp).mpr (by linarith),(div_le_iff₀ xp).mpr (by linarith)⟩,one_mul]
  rw [eq,← he,mul_assoc (ω^2),Complex.ofReal_mul (ω^2),mul_assoc ((ω^2:ℝ):ℂ),
    ← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg ω)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα' (by positivity : 0 ≤ C*√X))
    (sq_nonneg ω)).trans
  exact le_of_eq (by ring)

end
end SineWindow
