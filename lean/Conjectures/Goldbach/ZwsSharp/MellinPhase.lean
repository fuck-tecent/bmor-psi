import Conjectures.Goldbach.ZwsSharp.ProofLink
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: MellinPole, MellinLocal, MellinNormalize, MellinPhase. Grouped and scoped for this proof. -/
/- MellinPole.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def Z (u v : ℂ) : ℂ :=
  riemannZeta (1 + (u + v)) / (riemannZeta (1 + u) * riemannZeta (1 + v))

def pole (u : ℂ) : ℂ := u * riemannZeta (1 + u)

theorem pole_limit {ι : Type*} {l : Filter ι} {u : ι → ℂ}
    (hu : Tendsto u l (𝓝 0)) (hne : ∀ᶠ i in l, u i ≠ 0) :
    Tendsto (fun i => pole (u i)) l (𝓝 1) := by
  have h : Tendsto (fun i => 1 + u i) l (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hu.const_add 1, ?_⟩
    filter_upwards [hne] with i hi
    simpa using hi
  simpa [Function.comp_def,pole] using riemannZeta_residue_one.comp h

theorem ratio_limit {ι : Type*} {l : Filter ι} {u v : ι → ℂ}
    (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0))
    (hne : ∀ᶠ i in l, u i ≠ 0 ∧ v i ≠ 0 ∧ u i + v i ≠ 0) :
    Tendsto (fun i => Z (u i) (v i) * (u i + v i) / (u i * v i)) l (𝓝 1) := by
  have ha := pole_limit hu (hne.mono fun _ h => h.1)
  have hb := pole_limit hv (hne.mono fun _ h => h.2.1)
  have hab := pole_limit (show Tendsto (fun i => u i + v i) l (𝓝 0) by
    simpa using hu.add hv) (hne.mono fun _ h => h.2.2)
  have h := hab.div (ha.mul hb) (by simp)
  rw [one_mul,div_one] at h
  apply h.congr'
  filter_upwards with i
  rw [Pi.div_apply]
  simp only [pole,Z,div_eq_mul_inv,mul_inv_rev]
  ring

theorem center {ι : Type*} {l : Filter ι} {L : ι → ℝ} (hL : Tendsto L l atTop)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hs : z+w ≠ 0) :
    Tendsto (fun i => (L i : ℂ) * Z (z/L i) (w/L i)) l (𝓝 (z*w/(z+w))) := by
  have ht (a : ℂ) : Tendsto (fun i => a / (L i : ℂ)) l (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hL).ofReal.const_mul a
    simpa [Function.comp_def,div_eq_mul_inv] using h
  have hn : ∀ᶠ i in l, (L i : ℂ) ≠ 0 := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with i hi
    exact_mod_cast hi.ne'
  have h := ratio_limit (ht z) (ht w) (by
    filter_upwards [hn] with i hi
    rw [← add_div]
    exact ⟨div_ne_zero hz hi, div_ne_zero hw hi, div_ne_zero hs hi⟩)
  apply (show Tendsto _ _ (𝓝 (z*w/(z+w))) by
    simpa only [one_mul] using h.mul_const (z*w/(z+w))).congr'
  filter_upwards [hn] with i hi
  rw [← add_div]
  field_simp

end SpectralChen.Mellin
end
end


/- MellinLocal.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def B (x y : ℂ) := x*y-x-y
def S (x y : ℂ) := (1-x)*(1-y)
def D (t : ℝ) (x y : ℂ) := (1-t*x)*(1-t*y)
def Zp (t : ℝ) (x y : ℂ) := D t x y / (1-t*(x*y))

def A (t : ℝ) (x y : ℂ) := (1-(t:ℂ)) / Zp t x y

def R₁ (t : ℝ) (x y : ℂ) :=
  (1+(t:ℂ)*S x y/(1-2*(t:ℂ)))*A t x y
def R₂ (t : ℝ) (x y z w : ℂ) :=
  (1+(t:ℂ)*(S x y+S z w)/(1-2*(t:ℂ)))*A t x y*A t z w

variable {t : ℝ} {x y z w : ℂ}

structure Local (t : ℝ) (x y : ℂ) : Prop where
  nonneg : 0 ≤ t
  small : t ≤ 1/2
  left : ‖x‖ ≤ 1
  right : ‖y‖ ≤ 1

theorem Local.denom (h : Local t x y) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    1/2 ≤ ‖1-t*a‖ ∧ ‖1-t*a‖ ≤ 2 := by
  have hb : ‖(t:ℂ)*a‖ ≤ 1/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.nonneg]
    exact (mul_le_of_le_one_right h.nonneg ha).trans h.small
  constructor
  · have hl := norm_sub_norm_le (1:ℂ) ((t:ℂ)*a)
    rw [norm_one] at hl
    linarith
  · have hl := norm_sub_le (1:ℂ) ((t:ℂ)*a)
    rw [norm_one] at hl
    linarith

theorem Local.denom_prod (h : Local t x y) :
    1/2 ≤ ‖1-t*(x*y)‖ ∧ ‖1-t*(x*y)‖ ≤ 2 := by
  apply h.denom
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans h.right

theorem Local.D_lower (h : Local t x y) : 1/4 ≤ ‖D t x y‖ := by
  rw [D,norm_mul,show (1:ℝ)/4=1/2*(1/2) by norm_num]
  exact mul_le_mul (h.denom h.left).1 (h.denom h.right).1 (by norm_num) (norm_nonneg _)

theorem Local.D_ne (h : Local t x y) : D t x y ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.D_lower)

theorem Local.H_ne (h : Local t x y) : 1-t*(x*y) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.denom_prod.1)

theorem Local.Zp_ne (h : Local t x y) : Zp t x y ≠ 0 :=
  div_ne_zero h.D_ne h.H_ne

theorem Local.S_bound (h : Local t x y) : ‖S x y‖ ≤ 4 := by
  have aux {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖1-a‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [S,norm_mul,show (4:ℝ)=2*2 by norm_num]
  exact mul_le_mul (aux h.left) (aux h.right) (norm_nonneg _) (by norm_num)

theorem Local.A_bound (h : Local t x y) : ‖A t x y‖ ≤ 8 := by
  rw [A,Zp,div_div_eq_mul_div,norm_div,norm_mul]
  apply (div_le_iff₀ (by linarith [h.D_lower] : 0 < ‖D t x y‖)).mpr
  have h₁ : ‖1-(t:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h.small])]
    linarith [h.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
    (h.denom_prod.2.trans (by linarith [h.D_lower]))

theorem Local.A_delta (h : Local t x y) : ‖A t x y - 1‖ ≤ 4*t*‖S x y‖ := by
  have hid : A t x y - 1 = -(t:ℂ)*S x y / D t x y := by
    rw [A,Zp,div_div_eq_mul_div,div_sub_one h.D_ne]
    unfold D S
    ring
  rw [hid,norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg h.nonneg]
  apply (div_le_iff₀ (by linarith [h.D_lower] : 0 < ‖D t x y‖)).mpr
  have ht := h.nonneg
  calc
    _ = 4*t*‖S x y‖*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.D_lower (by positivity)

theorem odd_lower (ht : t ≤ 1/3) : 1/3 ≤ ‖1-2*(t:ℂ)‖ := by
  rw [show 1-2*(t:ℂ)=((1-2*t:ℝ):ℂ) by push_cast; ring,
    Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  linarith

theorem Local.R₁_delta (h : Local t x y) (ht : t ≤ 1/3) :
    ‖R₁ t x y - 1‖ ≤ 36*t^2*‖S x y‖ := by
  have ho := odd_lower ht
  have hn : 1-2*(t:ℂ) ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : R₁ t x y - 1 =
      (t:ℂ)^2*S x y*(1-(1-(t:ℂ))*(x*y)) / ((1-2*(t:ℂ))*D t x y) := by
    rw [R₁,A,Zp,div_div_eq_mul_div]
    rw [one_add_div hn,div_mul_div_comm,div_sub_one (mul_ne_zero hn h.D_ne)]
    unfold D S
    ring
  rw [he,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h.nonneg,
    norm_mul]
  have hd : 1/3*(1/4) ≤ ‖1-2*(t:ℂ)‖*‖D t x y‖ :=
    mul_le_mul ho h.D_lower (by norm_num) (norm_nonneg _)
  apply (div_le_iff₀ (by linarith)).mpr
  have hh : ‖1-(1-(t:ℂ))*(x*y)‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_mul,norm_mul]
    have hxy := (mul_le_of_le_one_left (norm_nonneg _) h.left).trans h.right
    have h1 : ‖1-(t:ℂ)‖ ≤ 2 := by simpa using (h.denom (a := 1) (by simp)).2
    linarith [mul_le_of_le_one_right (norm_nonneg (1-(t:ℂ))) hxy]
  calc
    _ ≤ t^2*‖S x y‖*3 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 36*t^2*‖S x y‖*(1/3*(1/4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem Local.R₂_delta (h : Local t x y) (g : Local t z w) (ht : t ≤ 1/3) :
    ‖R₂ t x y z w - 1‖ ≤ 352*t^2*(‖S x y‖+‖S z w‖) := by
  have he : R₂ t x y z w - 1 =
      (R₁ t x y-1)*A t z w + A t x y*(R₁ t z w-1) -
      (A t x y-1)*(A t z w-1) := by
    unfold R₂ R₁
    ring
  have ht₀ := h.nonneg
  rw [he]
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ 36*t^2*‖S x y‖*8 + 8*(36*t^2*‖S z w‖) + 4*t*‖S x y‖*(4*t*4) := by
      gcongr
      · exact h.R₁_delta ht
      · exact g.A_bound
      · exact h.A_bound
      · exact g.R₁_delta ht
      · exact h.A_delta
      · exact g.A_delta.trans (by gcongr; exact g.S_bound)
    _ ≤ _ := by
      linarith only [show 0 ≤ t^2 * ‖S z w‖ by positivity]

theorem Local.AA_delta (h : Local t x y) (g : Local t z w) :
    ‖A t x y*A t z w-1‖ ≤ 32*t*(‖S x y‖+‖S z w‖) := by
  rw [show A t x y*A t z w-1 = (A t x y-1)*A t z w + (A t z w-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have ht := h.nonneg
  exact (add_le_add (mul_le_mul h.A_delta g.A_bound (norm_nonneg _) (by positivity))
    g.A_delta).trans (by linarith only [show 0 ≤ t*‖S z w‖ by positivity])

def star (t : ℝ) (x y : ℂ) := (t:ℂ)*B x y/(1-2*(t:ℂ))*A t x y

theorem Local.star_bound (h : Local t x y) (ht : t ≤ 1/3) :
    ‖star t x y‖ ≤ 72*t := by
  have hb : ‖B x y‖ ≤ 3 := by
    have hxy : ‖x*y‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans h.right
    unfold B
    exact (norm_sub_le _ _).trans (by linarith [norm_sub_le (x*y) x,h.left,h.right])
  have ht₀ := h.nonneg
  rw [star,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht₀]
  calc
    _ ≤ t*3/(1/3)*8 := by
      gcongr
      · exact odd_lower ht
      · exact h.A_bound
    _ = _ := by ring

end SpectralChen.Mellin
end
end


/- MellinNormalize.lean -/
section
noncomputable section
namespace SpectralChen.Mellin

def base (t : ℝ) : ℂ := (1-2*(t:ℂ))/(1-(t:ℂ))^2

variable {t : ℝ} {x y z w : ℂ}

lemma Local.one_sub_ne (h : Local t x y) : 1-(t:ℂ) ≠ 0 := by
  have hh : (1:ℝ)-t ≠ 0 := by linarith [h.small]
  exact_mod_cast hh

theorem Local.A_cancel (h : Local t x y) :
    A t x y * Zp t x y = 1-(t:ℂ) := div_mul_cancel₀ _ h.Zp_ne

theorem Local.R₁_cancel (h : Local t x y) (ht : t ≤ 1/3) :
    R₁ t x y * Zp t x y * base t = 1+(t:ℂ)*B x y/(1-(t:ℂ)) := by
  have hn : 1-2*(t:ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [odd_lower ht])
  rw [R₁,mul_assoc _ (A t x y),h.A_cancel,base,one_add_div hn]
  field_simp [hn,h.one_sub_ne]
  unfold B S
  ring

theorem Local.R₂_cancel (h : Local t x y) (g : Local t z w) (ht : t ≤ 1/3) :
    R₂ t x y z w * Zp t x y * Zp t z w * base t =
      1+(t:ℂ)*(B x y+B z w) := by
  have hn : 1-2*(t:ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [odd_lower ht])
  rw [R₂,mul_right_comm _ (A t z w),mul_assoc _ (A t x y),h.A_cancel,
    mul_assoc _ (A t z w),g.A_cancel,base,one_add_div hn]
  field_simp [hn,h.one_sub_ne]
  unfold B S
  ring

theorem Local.star_cancel (h : Local t x y) (ht : t ≤ 1/3) :
    star t x y * Zp t x y * base t = (t:ℂ)*B x y/(1-(t:ℂ)) := by
  have hn : 1-2*(t:ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [odd_lower ht])
  rw [star,mul_assoc _ (A t x y),h.A_cancel,base]
  field_simp [hn,h.one_sub_ne]
  exact mul_div_cancel_right₀ _ (by simpa only [mul_comm] using hn)

theorem base_value {p : ℕ} (hp : 2 < p) :
    base (1/p) = 1-1/((p:ℂ)-1)^2 := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hn : (p:ℂ)-1 ≠ 0 := by exact_mod_cast (show (p:ℝ)-1 ≠ 0 by linarith)
  have h0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  unfold base
  push_cast
  rw [show 1-1/(p:ℂ) = ((p:ℂ)-1)/p by field_simp]
  field_simp
  ring

theorem base_index (i : ℕ) (hi : (i+3).Prime) :
    base (1/((i:ℝ)+3)) = (baseFactor i : ℂ) := by
  have h := base_value (p := i+3) (by omega)
  simp only [baseFactor,ite_eq_left hi]
  push_cast at *
  rw [h,show (i:ℂ)+3-1=(i:ℂ)+2 by ring]

end SpectralChen.Mellin
end
end


/- MellinPhase.lean -/
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

def phase (p : ℕ) (u : ℂ) := Complex.exp (-(Real.log p : ℂ)*u)

lemma phase_eq {p : ℕ} (hp : 0 < p) (u : ℂ) : phase p u = (p:ℂ)^(-u) := by
  rw [phase,Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'),
    Complex.ofReal_log (by positivity),Complex.ofReal_natCast,neg_mul,mul_neg]

lemma phase_add (p : ℕ) (u v : ℂ) : phase p (u+v) = phase p u * phase p v := by
  rw [phase,phase,phase,mul_add,Complex.exp_add]

lemma phase_bound (p : ℕ) {u : ℂ} (hu : 0 ≤ u.re) : ‖phase p u‖ ≤ 1 := by
  rw [phase,Complex.norm_exp,Real.exp_le_one_iff]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (Real.log_natCast_nonneg p) hu)

lemma phase_delta (p : ℕ) {u : ℂ} (hu : 0 ≤ u.re) :
    ‖1-phase p u‖ ≤ 2*(Real.log p*‖u‖) := by
  have h : ‖-(Real.log p : ℂ)*u‖ = Real.log p * ‖u‖ := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
  rcases le_total (Real.log p * ‖u‖) 1 with hx|hx
  · rw [norm_sub_rev,phase,← h]
    exact Complex.norm_exp_sub_one_le (h.trans_le hx)
  · apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith [phase_bound p hu]

lemma phase_local {p : ℕ} (hp : 2 ≤ p) {u v : ℂ} (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    Local (1/p) (phase p u) (phase p v) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h,
    phase_bound p hu,phase_bound p hv⟩

def Central (L : ℝ) (u : ℂ) : Prop := 0 ≤ u.re ∧ ‖u‖ ≤ 2 / Real.sqrt L

lemma center_line {L s : ℝ} (hL : 1 ≤ L) (hs : |s| ≤ Real.sqrt L) :
    Central L ((1+s*Complex.I)/(L:ℂ)) := by
  have hL' : 0 < L := by linarith
  have hh := Real.sq_sqrt hL'.le
  constructor
  · simp [Complex.div_ofReal_re]
    positivity
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hL'.le]
  apply (div_le_div_iff₀ hL' (Real.sqrt_pos.mpr hL')).mpr
  have h : ‖1+(s:ℂ)*Complex.I‖ ≤ 2*Real.sqrt L := by
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    nlinarith [Real.sqrt_nonneg L]
  nlinarith [mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg L)]

lemma center_S (p : ℕ) {L : ℝ} (hL : 0 < L) {u v : ℂ}
    (hu : Central L u) (hv : Central L v) :
    ‖S (phase p u) (phase p v)‖ ≤ 16 * Real.log p ^ 2 / L := by
  have hp := Real.log_natCast_nonneg p
  have ht := Real.sqrt_pos.mpr hL
  rw [S,norm_mul]
  calc
    _ ≤ 2*(Real.log p*(2/Real.sqrt L))*(2*(Real.log p*(2/Real.sqrt L))) := by
      refine mul_le_mul ((phase_delta p hu.1).trans ?_) ((phase_delta p hv.1).trans ?_)
        (norm_nonneg _) (by positivity)
      · gcongr; exact hu.2
      · gcongr; exact hv.2
    _ = _ := by field_simp; rw [Real.sq_sqrt hL.le]; ring

lemma phase_shift {p : ℕ} (hp : 0 < p) (u : ℂ) :
    (p:ℂ)^(-(1+u)) = ((1/p:ℝ):ℂ)*phase p u := by
  rw [phase_eq hp,neg_add,Complex.cpow_add _ _ (by exact_mod_cast hp.ne')]
  simp [Complex.cpow_neg]

set_option maxHeartbeats 600000 in
theorem Z_product {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    HasProd (fun p : Nat.Primes => Zp (1/(p:ℝ)) (phase p u) (phase p v)) (Z u v) := by
  have hz (a : ℂ) (ha : 0 < a.re) := riemannZeta_eulerProduct_hasProd
    (s := 1+a) (by simp [ha])
  have hn (a : ℂ) (ha : 0 < a.re) : riemannZeta (1+a) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa using ha)
  have h := (hz (u+v) (by simpa using add_pos hu hv)).div₀ ((hz u hu).mul (hz v hv))
    (mul_ne_zero (hn u hu) (hn v hv))
  convert h using 1
  funext p
  simp only [phase_shift p.prop.pos,phase_add,Zp,D]
  simp [div_eq_mul_inv,mul_comm,mul_assoc]
  rfl

end SpectralChen.Mellin
end
end
