import Conjectures.Goldbach.BwFourShiftFixedBox.Compare
import Conjectures.Goldbach.BwFourShiftFixedBox.Moments
import Conjectures.Goldbach.BwFourShiftFixedBox.Scales

namespace FourBox
open Finset Real MeasureTheory BW
noncomputable section

def sphere (n t : ℕ) := (Icc 1 n).powersetCard t
def freq (m : ℤ) (a : ℕ → ℤ) (s : Finset ℕ) := m + ∑ i ∈ s, a i

lemma size_sphere (n t : ℕ) : (sphere n t).card = n.choose t := by
  simp [sphere]

lemma phi (n t : ℕ) (m : ℤ) (a : ℕ → ℤ) (x : ℝ) :
    ((sphere n t).card:ℝ)⁻¹ * ‖kernel (sphere n t) (freq m a) x‖ =
    ‖((n.choose t:ℂ)⁻¹) * ∑ s ∈ sphere n t, e (((∑ i ∈ s, a i:ℤ):ℝ)*x)‖ := by
  simp only [size_sphere,kernel,freq,Int.cast_add,add_mul,e_add,← mul_sum,
    norm_mul,norm_inv,Complex.norm_natCast,e_norm,one_mul]

lemma off {n t : ℕ} (m : ℤ) (a : ℕ → ℤ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ x : ℝ, ‖((n.choose t:ℂ)⁻¹) * ∑ s ∈ sphere n t, e (((∑ i ∈ s, a i:ℤ):ℝ)*x)‖ ≤
      C * (‖W n a x‖^4 + ((n:ℝ)^2)⁻¹) * exp (-c*((min t (n-t):ℕ):ℝ)*(1-‖W n a x‖)))
    (v x : ℝ) (hx : x ∉ exc n a v) :
    ((sphere n t).card:ℝ)⁻¹ * ‖kernel (sphere n t) (freq m a) x‖ ≤
      C * exp (-c*((min t (n-t):ℕ):ℝ)*v) * (‖W n a x‖^4 + ((n:ℝ)^2)⁻¹) := by
  rw [phi,mul_right_comm C]
  apply (h x).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have hh := le_of_not_gt (show ¬ (1-v < ‖W n a x‖) from hx)
  exact mul_le_mul_of_nonpos_left (by linarith) (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (by positivity))

lemma exceptional {L H Y B C P F D v r c : ℝ} {b n : ℕ} {s m : ℝ}
    (hb : 2 ≤ b) (hH : 0 < H) (hL : 1 ≤ L)
    (hP : 0 < P) (hC : 0 < C) (hF : 0 < F) (hlo : H/C ≤ (b:ℝ)^n)
    (hs : 0 ≤ s) (hs' : s ≤ P * L) (hm : 0 ≤ m)
    (hm' : m ≤ F * (b:ℝ)^(-(n:ℤ)) * exp (D*n*v*log (2/v)))
    (h : L * L^B / exp Y * exp (D*n*v*log (2/v)) ≤ exp (-c*r*rate (Y/L))) :
    s * (P * L^B * H / exp Y) * m ≤ P^2 * F * C * exp (-c*r*rate (Y/L)) := by
  have hl : 0 < L := by linarith
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hH' : H ≤ (b:ℝ)^n * C := (div_le_iff₀ hC).mp hlo
  calc
    _ ≤ P * L * (P * L^B * ((b:ℝ)^n * C) / exp Y) *
        (F * (b:ℝ)^(-(n:ℤ)) * exp (D*n*v*log (2/v))) := by gcongr
    _ = P^2 * F * C * (L * L^B / exp Y * exp (D*n*v*log (2/v))) := by
      rw [zpow_neg,zpow_natCast]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

set_option maxHeartbeats 800000 in
theorem transfer {b : ℕ} (hb : 2 ≤ b) {C B P : ℝ} (hc : (b:ℝ)^2 ≤ C)
    (hB : 0 < B) (hP : 0 < P) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ X H : ℝ, ∀ n t : ℕ, ∀ m : ℤ, ∀ u : ℕ → ℤ,
    16 ≤ X → C^4 ≤ X → √X ≤ H → H ≤ C*X → H/C ≤ (b:ℝ)^n → (b:ℝ)^n ≤ C*H →
    t ≤ n → 4 ≤ min t (n-t) → ok b n u →
    ∀ (A : ℝ → ℝ) (f : ℝ → ℂ), Continuous A → Continuous f →
      (∀ x, ‖f x‖ ≤ P * (log X)^B * H / (H/√X)) →
      (∀ x, ‖f x‖ ≤ A x) → ‖∫ x, (A x:ℂ) ∂μ‖ ≤ P * log X →
      (∀ d : ℤ, d ≠ 0 → ‖cf (fun x => (A x:ℂ)) d‖ ≤ P * D d) →
      (n.choose t:ℝ)⁻¹ * ∑ s ∈ sphere n t, ‖cf f (freq m (digit b u) s)‖ ^ 2 ≤
        K * exp (-c * ((min t (n-t):ℕ):ℝ) * rate (log (H/√X) / log X)) := by
  obtain ⟨R,c,hR,hc',hdecay⟩ := Conjectures.Goldbach.BwHypergeomFourierDecay
  obtain ⟨F,D',hF,hD,hdec⟩ := hdecay b hb
  obtain ⟨G,c',hG,hc'',hsc⟩ := scales hB hD hc'
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hC : 0 < C := by nlinarith
  have hlb : 0 < log b := log_pos (by linarith)
  let L := P * (4*log b + 1)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨T,hT,hwt⟩ := weight_bound hb hL
  refine ⟨R*G*T + P^2*F*C,c',by positivity,hc'',?_⟩
  intro X H n t m u hX hCX hh hH hlo hhi ht hr hu A f hA hf hs ha h0 hd
  obtain ⟨hl,hy,hyl,hnl,hln⟩ := compare hb hc hX hCX hh hH hlo hhi
  have hn : 1 ≤ n := by omega
  have hp : 0 < H := (sqrt_pos.mpr (by linarith : 0 < X)).trans_le hh
  let Y := log (H/√X)
  let r : ℝ := ((min t (n-t) : ℕ):ℝ)
  have hrn : r ≤ n := by unfold r; exact_mod_cast (show min t (n-t) ≤ n by omega)
  obtain ⟨v,hv,hv',hgood,hbad⟩ := hsc (log X) Y n r hl hy hyl
    (by unfold r; positivity) hrn hnl
  obtain ⟨_,hphi,hcover⟩ := hdec n t u hn ht hu
  have hna (x) := (norm_nonneg _).trans (ha x)
  have hLP : P ≤ L := by unfold L; nlinarith only [mul_pos hP hlb]
  have hw := hwt n u hn hu A hA hna (h0.trans (by
    unfold L
    nlinarith only [mul_le_mul_of_nonneg_left hln hP.le,
      mul_nonneg hP.le (Nat.cast_nonneg (α:=ℝ) n)])) (fun d h => (hd d h).trans
        (mul_le_mul_of_nonneg_right hLP (nonneg_of_mul_nonneg_right
          ((norm_nonneg _).trans (hd d h)) hP)))
  let a := digit b u
  have hsplit := split_bound (sphere n t) (freq m a) hA hf ha hs n a v
    (R * exp (-c*r*v)) (by positivity) (off m a hR hc' (hphi hr) v)
  rw [size_sphere] at hsplit
  apply hsplit.trans
  rw [add_mul]
  apply add_le_add
  · rw [mul_right_comm (R*G),mul_assoc R G]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgood hR.le) hw
      (integral_nonneg (by intro z; unfold avgWeight; have := hna z.1; have := hna z.2; positivity))
      (by positivity)
  rcases eq_or_lt_of_le hv with hv0|hv0
  · rw [← hv0,exc_zero,Set.inter_empty,measureReal_empty,mul_zero]
    positivity
  have hex : exp Y = H/√X := exp_log (by have : 0 < X := (by linarith); positivity)
  rw [← hex,log_exp]
  exact exceptional hb hp hl hP hC hF hlo (integral_nonneg hna)
    ((mass hna).le.trans h0) measureReal_nonneg (hcover v hv0 hv') (hbad hv0)
end
end FourBox
