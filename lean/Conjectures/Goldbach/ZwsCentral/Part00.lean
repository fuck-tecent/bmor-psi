import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- MellinPole.lean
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

-- MellinLocal.lean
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

-- SingularSeries.lean
section
noncomputable section
namespace SpectralChen
open Filter
open scoped Topology


def baseFactor (i : ℕ) : ℝ :=
  if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else 1

def initialProduct (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, baseFactor i

lemma baseFactor_bounds (i : ℕ) :
    1 - 1 / ((i:ℝ)+2)^2 ≤ baseFactor i ∧ baseFactor i ≤ 1 := by
  have h : 0 ≤ 1 / ((i:ℝ)+2)^2 := by positivity
  unfold baseFactor
  split <;> constructor <;> linarith

lemma initialProduct_step (n : ℕ) :
    initialProduct (n+1) = initialProduct n * baseFactor n := by
  simp only [initialProduct, Finset.prod_range_succ]


theorem initialProduct_lower (n : ℕ) :
    ((n:ℝ)+2)/(2*((n:ℝ)+1)) ≤ initialProduct n := by
  induction n with
  | zero => norm_num [initialProduct]
  | succ n ih =>
    have hn : (0:ℝ) ≤ n := by positivity
    have h₁ : (0:ℝ) < (n:ℝ)+1 := by positivity
    have h₂ : (0:ℝ) < (n:ℝ)+2 := by positivity
    have h₃ : 0 ≤ 1 - 1 / ((n:ℝ)+2)^2 := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity : 0 < ((n:ℝ)+2)^2)]
      nlinarith
    rw [initialProduct_step, Nat.cast_succ]
    calc
      _ = ((n:ℝ)+2)/(2*((n:ℝ)+1)) * (1 - 1 / ((n:ℝ)+2)^2) := by
        rw [show (n:ℝ) + 1 + 1 = (n:ℝ) + 2 by ring]
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih (baseFactor_bounds n).1 h₃
        (le_trans (by positivity) ih)

theorem initialProduct_half (n : ℕ) : 1/2 ≤ initialProduct n := by
  refine le_trans ?_ (initialProduct_lower n)
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

theorem initialProduct_antitone : Antitone initialProduct := by
  apply antitone_nat_of_succ_le
  intro n
  rw [initialProduct_step]
  exact mul_le_of_le_one_right (le_trans (by norm_num) (initialProduct_half n))
    (baseFactor_bounds n).2

def primeProduct : ℝ := ⨅ n : ℕ, initialProduct n

theorem primeProduct_limit : Tendsto initialProduct atTop (𝓝 primeProduct) := by
  exact tendsto_atTop_ciInf initialProduct_antitone
    ⟨1/2, by rintro _ ⟨n, rfl⟩; exact initialProduct_half n⟩

theorem primeProduct_lower : 1/2 ≤ primeProduct :=
  le_ciInf initialProduct_half

def localCorrection (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

theorem localCorrection_lower (N : ℕ) : 1 ≤ localCorrection N := by
  apply Finset.one_le_prod₀
  intro p hp
  have hl : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)


def singularSeries (N : ℕ) : ℝ := 2 * primeProduct * localCorrection N

theorem singularSeries_lower (N : ℕ) : 1 ≤ singularSeries N := by
  exact one_le_mul_of_one_le_of_one_le (by linarith [primeProduct_lower])
    (localCorrection_lower N)

theorem singularSeries_pos (N : ℕ) : 0 < singularSeries N :=
  lt_of_lt_of_le zero_lt_one (singularSeries_lower N)

end SpectralChen
end
end

-- MellinNormalize.lean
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

-- MellinPhase.lean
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

-- MellinDivisors.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

theorem log_budget {N : ℕ} (hN : 0 < N) :
    ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
  have hp (p : ℕ) (h : p ∈ N.primeFactors) : 0 < (p:ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (Finset.prod_pos hp)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr
    (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))

def cost (N : ℕ) :=
  (∑ p ∈ N.primeFactors, Real.log p ^ 2 / p) / Real.log N

theorem cost_nonneg (N : ℕ) : 0 ≤ cost N :=
  div_nonneg (Finset.sum_nonneg (by intros; positivity)) (Real.log_natCast_nonneg N)

theorem cost_limit : Tendsto cost atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hlog.eventually (gt_mem_nhds (half_pos hε)))
  let f (p : ℕ) : ℝ := Real.log p ^ 2 / p
  let F (p : ℕ) := if p < K then f p else 0
  have hf (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  have hF (p : ℕ) : 0 ≤ F p := by unfold F; split; exact hf p; exact le_rfl
  let C := ∑ p ∈ Finset.range K, F p
  have hC : Tendsto (fun N : ℕ => C/Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hC.eventually (gt_mem_nhds (half_pos hε)),eventually_gt_atTop 1] with N hN hn
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (cost_nonneg N)]
  apply (div_lt_iff₀ hL).mpr
  calc
    _ ≤ ∑ p ∈ N.primeFactors, (F p + ε/2 * Real.log p) := by
      apply Finset.sum_le_sum
      intro p _
      change f p ≤ _
      unfold F
      split
      · exact le_add_of_nonneg_right (mul_nonneg (half_pos hε).le (Real.log_natCast_nonneg p))
      · rename_i ht
        rw [zero_add]
        calc
          _ = Real.log p / p * Real.log p := by unfold f; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hK p (not_lt.mp ht)).le (Real.log_natCast_nonneg _)
    _ ≤ C + ε/2 * Real.log N := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      apply add_le_add _ (mul_le_mul_of_nonneg_left (log_budget (by omega)) (half_pos hε).le)
      have he : ∑ p ∈ N.primeFactors, F p =
          ∑ p ∈ N.primeFactors.filter (· < K), F p :=
        (Finset.sum_subset (Finset.filter_subset _ _) (by
          intro p hp ht
          simp [F,show ¬p<K from fun h => ht (Finset.mem_filter.mpr ⟨hp,h⟩)])).symm
      rw [he]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) (fun p _ _ => hF p)
    _ < _ := by linarith [(div_lt_iff₀ hL).mp hN]

end SpectralChen.Mellin
end
end

-- MellinKernel.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

inductive Kernel where
  | single (u v : ℂ)
  | double (u v z w : ℂ)

namespace Kernel

def Valid : Kernel → Prop
  | single u v => 0 ≤ u.re ∧ 0 ≤ v.re
  | double u v z w => 0 ≤ u.re ∧ 0 ≤ v.re ∧ 0 ≤ z.re ∧ 0 ≤ w.re

def Small (L : ℝ) : Kernel → Prop
  | single u v => Central L u ∧ Central L v
  | double u v z w => Central L u ∧ Central L v ∧ Central L z ∧ Central L w

variable {k : Kernel} {L : ℝ} {p : ℕ}

lemma Small.valid (h : k.Small L) : k.Valid := by
  cases k with
  | single u v => exact ⟨h.1.1,h.2.1⟩
  | double u v z w => exact ⟨h.1.1,h.2.1.1,h.2.2.1.1,h.2.2.2.1⟩

def weight (p : ℕ) : Kernel → ℝ
  | single u v => ‖S (phase p u) (phase p v)‖
  | double u v z w => ‖S (phase p u) (phase p v)‖ + ‖S (phase p z) (phase p w)‖

def away (p : ℕ) : Kernel → ℂ
  | single u v => R₁ (1/p) (phase p u) (phase p v)
  | double u v z w => R₂ (1/p) (phase p u) (phase p v) (phase p z) (phase p w)

def excluded (p : ℕ) : Kernel → ℂ
  | single u v => A (1/p) (phase p u) (phase p v)
  | double u v z w => A (1/p) (phase p u) (phase p v) * A (1/p) (phase p z) (phase p w)

lemma weight_bound (h : k.Valid) (hp : 2 ≤ p) : k.weight p ≤ 8 := by
  cases k with
  | single u v => exact (phase_local hp h.1 h.2).S_bound.trans (by norm_num)
  | double u v z w =>
    exact (add_le_add (phase_local hp h.1 h.2.1).S_bound
      (phase_local hp h.2.2.1 h.2.2.2).S_bound).trans (by norm_num)

lemma weight_center (h : k.Small L) (hL : 0 < L) (p : ℕ) :
    k.weight p ≤ 32 * Real.log p ^ 2 / L := by
  cases k with
  | single u v => exact (center_S p hL h.1 h.2).trans (by gcongr; norm_num)
  | double u v z w =>
    exact (add_le_add (center_S p hL h.1 h.2.1)
      (center_S p hL h.2.2.1 h.2.2.2)).trans (by apply le_of_eq; ring)

lemma away_delta (h : k.Valid) (hp : 2 < p) :
    ‖k.away p - 1‖ ≤ 352*(1/(p:ℝ))^2*k.weight p := by
  have ht : 1/(p:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  cases k with
  | single u v =>
    apply ((phase_local hp.le h.1 h.2).R₁_delta ht).trans
    rw [weight]
    gcongr
    norm_num
  | double u v z w =>
    exact (phase_local hp.le h.1 h.2.1).R₂_delta
      (phase_local hp.le h.2.2.1 h.2.2.2) ht

lemma excluded_delta (h : k.Valid) (hp : 2 ≤ p) :
    ‖k.excluded p - 1‖ ≤ 32*(1/(p:ℝ))*k.weight p := by
  cases k with
  | single u v =>
    apply (phase_local hp h.1 h.2).A_delta.trans
    rw [weight]
    gcongr
    norm_num
  | double u v z w =>
    exact (phase_local hp h.1 h.2.1).AA_delta
      (phase_local hp h.2.2.1 h.2.2.2)

def part (k : Kernel) (N : ℕ) := ∏ p ∈ N.primeFactors, k.excluded p

theorem part_bound {N : ℕ} (hN : 1 < N) (h : k.Small (Real.log N)) :
    ‖k.part N - 1‖ ≤ Real.exp (1024*cost N)-1 := by
  have hL := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have hb := N.primeFactors.norm_prod_one_add_sub_one_le (fun p => k.excluded p-1)
  simp only [add_sub_cancel] at hb
  apply hb.trans
  refine sub_le_sub ?_ le_rfl
  apply Real.exp_le_exp.mpr
  rw [cost,← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  apply (excluded_delta h.valid (Nat.prime_of_mem_primeFactors hp).two_le).trans
  apply le_trans (mul_le_mul_of_nonneg_left (weight_center h hL p) (by positivity))
  exact le_of_eq (by ring)

theorem part_limit {ι : Type*} {l : Filter ι} {K : ι → Kernel} {N : ι → ℕ}
    (hN : Tendsto N l atTop) (h : ∀ᶠ i in l, (K i).Small (Real.log (N i))) :
    Tendsto (fun i => (K i).part (N i)) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun i => Real.exp (1024*cost (N i)) - 1) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hN.eventually (eventually_gt_atTop 1),h] with i hi hk
    exact part_bound hi hk
  · simpa using (((cost_limit.comp hN).const_mul 1024).rexp.sub_const 1)

def term (k : Kernel) (skipPrime : ℕ → Prop) (p : Nat.Primes) : ℂ := by
  classical
  exact if 2 < p.val ∧ ¬ skipPrime p then k.away p else 1

def major (p : Nat.Primes) : ℝ := 2816 * (1/(p:ℝ)^2)

lemma major_summable : Summable major := by
  exact ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num) |>.comp_injective
    (i := fun p : Nat.Primes => p.val) Subtype.val_injective).mul_left 2816

lemma term_bound (h : k.Valid) (skipPrime : ℕ → Prop) (p : Nat.Primes) :
    ‖k.term skipPrime p - 1‖ ≤ major p := by
  unfold term major
  split
  · rename_i hp
    apply (away_delta h hp.1).trans
    apply le_trans (mul_le_mul_of_nonneg_left (weight_bound h hp.1.le) (by positivity))
    exact le_of_eq (by ring)
  · rw [sub_self,norm_zero]; positivity

lemma term_center (h : k.Small L) (hL : 0 < L) (skipPrime : ℕ → Prop) (p : Nat.Primes) :
    ‖k.term skipPrime p - 1‖ ≤ (352*(1/(p:ℝ))^2*32*Real.log p^2)/L := by
  unfold term
  split
  · rename_i hp
    apply (away_delta h.valid hp.1).trans
    apply le_trans (mul_le_mul_of_nonneg_left (weight_center h hL p) (by positivity))
    exact le_of_eq (by ring)
  · rw [sub_self,norm_zero]; positivity

def tail (k : Kernel) (skipPrime : ℕ → Prop) := ∏' p, k.term skipPrime p

theorem term_multipliable (h : k.Valid) (skipPrime : ℕ → Prop) : Multipliable (k.term skipPrime) := by
  have hs := major_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound h skipPrime)
  simpa using multipliable_one_add_of_summable hs

theorem tail_limit {ι : Type*} {l : Filter ι} {K : ι → Kernel} {L : ι → ℝ}
    (hL : Tendsto L l atTop) (h : ∀ᶠ i in l, (K i).Small (L i)) (skipPrime : ι → ℕ → Prop) :
    Tendsto (fun i => (K i).tail (skipPrime i)) l (𝓝 1) := by
  have hc (p : Nat.Primes) : Tendsto (fun i => (K i).term (skipPrime i) p-1) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun i => (352*(1/(p:ℝ))^2*32*Real.log p^2)/L i) (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [h,hL.eventually (eventually_gt_atTop 0)] with i hi hl
      exact term_center hi hl (skipPrime i) p
    · exact tendsto_const_nhds.div_atTop hL
  have hb := tendsto_tprod_one_add_of_dominated_convergence
    (f := fun i p => (K i).term (skipPrime i) p - 1) (g := fun _ => 0)
    major_summable hc (h.mono fun i hi => term_bound hi.valid (skipPrime i))
  simpa [tail] using hb

def residue (k : Kernel) (N : ℕ) := k.part N * k.tail (fun p => p ∣ N)

theorem residue_limit {ι : Type*} {l : Filter ι} {K : ι → Kernel} {N : ι → ℕ}
    (hN : Tendsto N l atTop) (h : ∀ᶠ i in l, (K i).Small (Real.log (N i))) :
    Tendsto (fun i => (K i).residue (N i)) l (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  simpa [residue] using
    (part_limit hN h).mul (tail_limit hl h (fun i p => p ∣ N i))

end Kernel
end SpectralChen.Mellin
end
end

-- MellinSeries.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter
open scoped Topology

lemma finite_primes (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (f : ℕ → ℂ) :
    HasProd (fun p : Nat.Primes => if p.val ∈ s then f p else 1) (∏ p ∈ s, f p) := by
  let g (p : ℕ) := if p ∈ s then f p else 1
  have hg : HasProd g (∏ p ∈ s, g p) :=
    hasProd_prod_of_ne_finset_one (by intro p hp; simp [g,hp])
  have he : ∏ p ∈ s, g p = ∏ p ∈ s, f p :=
    Finset.prod_congr rfl (by intro p hp; simp [g,hp])
  rw [he] at hg
  have hn : ∀ p, p ∉ Set.range (fun q : Nat.Primes => q.val) → g p = 1 := by
    intro p hp
    exact ite_eq_right (fun h => hp ⟨⟨p,hs p h⟩,rfl⟩)
  exact (Subtype.val_injective.hasProd_iff hn).mpr hg

theorem primes_of_modulus {N : ℕ} (hN : N ≠ 0) (f : ℕ → ℂ) :
    HasProd (fun p : Nat.Primes => if p.val ∣ N then f p else 1)
      (∏ p ∈ N.primeFactors, f p) := by
  apply (finite_primes N.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) f).congr_fun
  intro p
  simp [Nat.mem_primeFactors,p.prop,hN]

lemma base_multipliable : Multipliable (fun i => (baseFactor i : ℂ)) := by
  have hs : Summable (fun i : ℕ => 1 / ((i:ℝ)+2)^2) := by
    simpa using (summable_nat_add_iff 2).mpr
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
  have h : Summable (fun i => ‖(baseFactor i : ℂ)-1‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (baseFactor_bounds i).2)]
    linarith [(baseFactor_bounds i).1]
  simpa using multipliable_one_add_of_summable h

def oddBase (p : ℕ) : ℂ :=
  if p.Prime ∧ 2 < p then base (1/p) else 1

theorem oddBase_prod :
    HasProd (fun p : Nat.Primes => oddBase p) (primeProduct : ℂ) := by
  have hi : HasProd (fun i => (baseFactor i : ℂ)) (primeProduct : ℂ) := by
    rw [base_multipliable.hasProd_iff_tendsto_nat]
    simpa [initialProduct] using primeProduct_limit.ofReal
  have hf : HasProd (oddBase ∘ (fun i => i+3)) (primeProduct : ℂ) := by
    apply hi.congr_fun
    intro i
    by_cases hp : (i+3).Prime
    · simpa [oddBase,hp] using base_index i hp
    · simp [oddBase,hp,baseFactor]
  have hn : ∀ p, p ∉ Set.range (fun i : ℕ => i+3) → oddBase p = 1 := by
    intro p hp
    have h : ¬2 < p := fun ht => hp ⟨p-3,by dsimp; omega⟩
    simp [oddBase,h]
  have hh := (show Function.Injective (fun i : ℕ => i+3) from
    fun _ _ h => Nat.add_right_cancel h).hasProd_iff hn |>.mp hf
  have hnp : ∀ p, p ∉ Set.range (fun q : Nat.Primes => q.val) → oddBase p = 1 := by
    intro p hp
    simp [oddBase,show ¬p.Prime from fun h => hp ⟨⟨p,h⟩,rfl⟩]
  exact (Subtype.val_injective.hasProd_iff hnp).mpr hh

theorem correction_product (N : ℕ) (hN : N ≠ 0) :
    HasProd (fun p : Nat.Primes =>
      if p.val ∣ N ∧ 2 < p.val then ((p:ℂ)-1)/((p:ℂ)-2) else 1)
      (localCorrection N : ℂ) := by
  unfold localCorrection
  push_cast
  apply (finite_primes _ (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    (fun p => ((p:ℂ)-1)/((p:ℂ)-2))).congr_fun
  intro p
  simp [Nat.mem_primeFactors,p.prop,hN]

lemma odd_correction {p : ℕ} (hp : 2 < p) :
    base (1/p) * (((p:ℂ)-1)/((p:ℂ)-2)) = (1-((1/p:ℝ):ℂ))⁻¹ := by
  have h1 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show p ≠ 1 by omega))
  have h2 : (p:ℂ)-2 ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show p ≠ 2 by omega))
  have h0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [base_value hp]
  push_cast
  rw [show 1-1/(p:ℂ) = ((p:ℂ)-1)/p by field_simp]
  field_simp
  ring

def seriesFactor (N : ℕ) (p : Nat.Primes) : ℂ :=
  if p.val ∣ N then (1-((1/(p:ℝ):ℝ):ℂ))⁻¹ else base (1/(p:ℝ))

theorem series_product {N : ℕ} (hN : N ≠ 0) (he : 2 ∣ N) :
    HasProd (seriesFactor N) (singularSeries N : ℂ) := by
  have ht : HasProd (fun p : Nat.Primes => if p.val = 2 then (2:ℂ) else 1) 2 := by
    simpa using finite_primes {2} (by simp [Nat.prime_two]) (fun _ => (2:ℂ))
  unfold singularSeries
  push_cast
  apply ((ht.mul oddBase_prod).mul (correction_product N hN)).congr_fun
  intro p
  have hp := p.prop
  have hp' := hp.two_le
  rcases hp'.eq_or_lt with hh|hh
  · norm_num [seriesFactor,oddBase,← hh,he]
  · simp only [oddBase,seriesFactor,hp,hh,and_true,hh.ne',ite_false,ite_true,one_mul]
    split
    · exact (odd_correction hh).symm
    · simp

end SpectralChen.Mellin
end
end
