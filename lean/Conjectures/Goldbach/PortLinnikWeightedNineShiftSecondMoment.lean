import Mathlib
import Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh
import Main

/-
Uniform nine-shift bound.  Use the verified Section 4 to Section 6
estimates of LinnikTwelveWeightedLowerGrh for a tapered window and a
twelfth-degree polynomial.  The comparison below is for the unmodified
nine-shift sum; it is used only off the eight lowest-denominator families.
The two Fourier energies are compared by nonnegative coefficients.

The arc partition, error allowances and three regimes are adapted from
Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh, commit 1aa291733,
under Apache-2.0.  The analytic input is supplied by the pinned Main.
-/

-- Scalar comparison by exact rational polynomials.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory

def up (x : ℝ) := (225*x + 5)/228
def radial (x : ℝ) := x^3 * ((5*x - 1)/4)^9

-- Homogenization turns each compact-interval bound into a two-variable
-- polynomial with nonnegative coefficients. No rounded values are used.
def cert (c t k x s : ℝ) :=
  c*x^2*s^16 + k*(x^3*((5*x-s)/4)^9*s^6 - t*x^2*s^16) - ((225*x+5*s)/228)^18

theorem onRange {a b c t k x : ℝ} (hab : a < b)
    (h : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ cert c t k (a*u+b*v) (u+v))
    (hx : a ≤ x) (hy : x ≤ b) :
    (up x)^18 ≤ c*x^2 + k*(radial x - t*x^2) := by
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hab.le)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hab.le)
  have hd := sub_pos.mpr hab
  have h1 : u + v = 1 := by unfold u v; field_simp; ring
  have h2 : a*u + b*v = x := by unfold u v; field_simp; ring
  have res := h u v hu hv
  rw [h1, h2] at res
  simpa only [cert, one_pow, mul_one, up, radial, sub_nonneg] using res

set_option maxHeartbeats 2400000 in
theorem mark1L {x : ℝ} (h : 1/3 ≤ x) (g : x ≤ 8494/10000) :
    (up x)^18 ≤ 94/1000*x^2 + 0*(radial x - 13/100*x^2) := by
  refine onRange (by norm_num : (1/3 : ℝ) < 8494/10000) ?_ h g
  intro u v hu hv
  unfold cert
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
theorem mark1R {x : ℝ} (h : 8494/10000 ≤ x) (g : x ≤ 223/225) :
    (up x)^18 ≤ 94/1000*x^2 + 122/100*(radial x - 13/100*x^2) := by
  refine onRange (by norm_num : (8494/10000 : ℝ) < 223/225) ?_ h g
  intro u v hu hv
  unfold cert
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
theorem mark2L {x : ℝ} (h : 1/3 ≤ x) (g : x ≤ 8384/10000) :
    (up x)^18 ≤ 77/1000*x^2 + 0*(radial x - 11/100*x^2) := by
  refine onRange (by norm_num : (1/3 : ℝ) < 8384/10000) ?_ h g
  intro u v hu hv
  unfold cert
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
theorem mark2R {x : ℝ} (h : 8384/10000 ≤ x) (g : x ≤ 223/225) :
    (up x)^18 ≤ 77/1000*x^2 + 122/100*(radial x - 11/100*x^2) := by
  refine onRange (by norm_num : (8384/10000 : ℝ) < 223/225) ?_ h g
  intro u v hu hv
  unfold cert
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
theorem mark3L {x : ℝ} (h : 1/3 ≤ x) (g : x ≤ 8179/10000) :
    (up x)^18 ≤ 53/1000*x^2 + 0*(radial x - 8/100*x^2) := by
  refine onRange (by norm_num : (1/3 : ℝ) < 8179/10000) ?_ h g
  intro u v hu hv
  unfold cert
  ring_nf
  positivity

set_option maxHeartbeats 2400000 in
theorem mark3R {x : ℝ} (h : 8179/10000 ≤ x) (g : x ≤ 223/225) :
    (up x)^18 ≤ 53/1000*x^2 + 122/100*(radial x - 8/100*x^2) := by
  refine onRange (by norm_num : (8179/10000 : ℝ) < 223/225) ?_ h g
  intro u v hu hv
  unfold cert
  ring_nf
  positivity

def Across (t c : ℝ) : Prop :=
  ∀ x : ℝ, 1/3 ≤ x → x ≤ 223/225 →
    (up x)^18 ≤ c*x^2+122/100*max 0 (radial x - t*x^2)

theorem across {p c t : ℝ}
    (l : ∀ {x : ℝ}, 1/3 ≤ x → x ≤ p →
      (up x)^18 ≤ c*x^2 + 0*(radial x - t*x^2))
    (r : ∀ {x : ℝ}, p ≤ x → x ≤ 223/225 →
      (up x)^18 ≤ c*x^2 + 122/100*(radial x - t*x^2)) : Across t c := by
  intro x hx hq
  rcases le_total x p with h|h
  · linarith only [l hx h, le_max_left (0:ℝ) (radial x - t*x^2)]
  · linarith only [r h hq, le_max_right (0:ℝ) (radial x - t*x^2)]

theorem flat {t c x : ℝ} (hc : -65/1000 ≤ c - 122/100*t) (hx : 223/225 ≤ x) :
    1 ≤ c*x^2 + 122/100*max 0 (radial x - t*x^2) := by
  let b := (223/225 : ℝ)
  have hb : 0 < b := by norm_num [b]
  have hm : 0 ≤ (5*b-1)/4 := by norm_num [b]
  have h : b*((5*b-1)/4)^9 ≤ x*((5*x-1)/4)^9 := by
    have hbx : b ≤ x := hx
    gcongr
  have lo : 1 ≤ b^2 * (-65/1000 + 122/100*(b*((5*b-1)/4)^9)) := by norm_num [b]
  have k : 0 ≤ -65/1000 + 122/100*(b*((5*b-1)/4)^9) := by norm_num [b]
  calc
    1 ≤ _ := lo
    _ ≤ x^2 * ((c - 122/100*t) + 122/100*(x*((5*x-1)/4)^9)) :=
      mul_le_mul (pow_le_pow_left₀ hb.le hx 2) (by linarith only [hc,h]) k (sq_nonneg _)
    _ = c*x^2 + 122/100*(radial x - t*x^2) := by unfold radial; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

theorem low {x y L : ℝ} (hL : 76 ≤ L) (hx : x ≤ 1/3)
    (hy : 0 ≤ y) (h : L*y ≤ L*x+2) : y^18 ≤ (1/20)*x^2 + 1/L^4 := by
  have hLp : 0 < L := by linarith
  by_cases e : L*x ≤ 2
  · have ha : 0 ≤ L*y := mul_nonneg hLp.le hy
    have hb : (L*y)^18 ≤ 4^18 := by gcongr; linarith
    have hd : (76:ℝ)^14 ≤ L^14 := by gcongr
    have hpow : L^18*y^18 ≤ L^14 := by rw [mul_pow] at hb; linarith
    have hm : L^4*y^18 ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show 0 < L^14 by positivity)
      convert hpow using 1 <;> ring
    have hu : y^18 ≤ 1/L^4 := (le_div_iff₀ (by positivity : 0 < L^4)).mpr (by linarith)
    nlinarith [sq_nonneg x]
  · have hxy : y ≤ 2*x := by apply le_of_mul_le_mul_left _ hLp; linarith
    have hu : y ≤ 2/3 := by linarith
    have hq : y^16 * y^2 ≤ (2/3:ℝ)^16 * (2*x)^2 := by gcongr
    have hp : 0 ≤ 1/L^4 := by positivity
    nlinarith [sq_nonneg x]

def close (L x y : ℝ) :=
  L*y ≤ (L-2)*x+2 ∨ L*y ≤ (L-1)*x+5/3

theorem comparison {x y L t c d : ℝ} (hL : 76 ≤ L)
    (hx : 0 ≤ x) (h1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hr : close L x y)
    (hD : 0 ≤ d) (hR : radial x - t*x^2 ≤ d) (h : Across t c)
    (hc : 1/20 ≤ c) (hg : -65/1000 ≤ c - 122/100*t) :
    y^18 ≤ c*x^2 + (122/100)*d + 1/L^4 := by
  rcases le_total x (1/3) with he|he
  · have hm : L*y ≤ L*x+2 := by rcases hr with hr|hr <;> linarith
    nlinarith only [low hL he hy hm, hD, mul_le_mul_of_nonneg_right hc (sq_nonneg x)]
  have hstep : y^18 ≤ c*x^2 + (122/100)*max 0 (radial x-t*x^2) := by
    rcases le_total x (223/225) with ht|ht
    · have hdiff : L*(y-x) ≤ 5/3-x := by rcases hr with hr|hr <;> linarith
      have hpass : y ≤ up x := by
        unfold up
        rcases le_total y x with hle|hle
        · linarith
        · nlinarith [mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hle)]
      exact (pow_le_pow_left₀ hy hpass _).trans (h x he ht)
    · exact (pow_le_one₀ hy hy1).trans (flat hg ht)
  have hmax := max_le hD hR
  linarith only [hstep, hmax, show 0 ≤ 1/L^4 by positivity]

theorem first : Across (13/100) (94/1000) := across mark1L mark1R
theorem second : Across (11/100) (77/1000) := across mark2L mark2R
theorem third : Across (8/100) (53/1000) := across mark3L mark3R

end
end WeightedNine

-- The two window widths, and the loss in the required normalization.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

def cutoff : ℕ := 1208925207928610747318272
def width (N : ℕ) := Nat.log 2 (N/8)
def wide (N : ℕ) := Nat.log 2 (101*N/800)

theorem min_width {N : ℕ} (hn : cutoff < N) : 76 ≤ width N := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  unfold cutoff at hn
  omega

theorem width_cases {N : ℕ} (hn : cutoff < N) :
    wide N = width N ∨ wide N = width N + 1 := by
  have h0 : width N ≤ wide N := Nat.log_mono_right (by omega)
  have hx : N / 8 < 2^(width N + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hu : wide N < width N + 2 := by
    apply Nat.log_lt_of_lt_pow (by unfold cutoff at hn; omega : 101*N/800 ≠ 0)
    rw [show width N + 2 = (width N+1)+1 by omega, pow_succ]
    omega
  omega

theorem hpos {N : ℕ} (hn : cutoff < N) : (0:ℝ) < N := by
  exact_mod_cast (show 0 < N by unfold cutoff at hn; omega)

theorem log_upper {N : ℕ} (hn : cutoff < N) : Real.log (N:ℝ) ≤ width N := by
  have hL : (76:ℝ) ≤ width N := by exact_mod_cast min_width hn
  have hx : N / 8 < 2^(width N + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have ha : (N:ℝ) ≤ (2:ℝ)^(width N + 4) := by
    have h : N ≤ 2^(width N + 4) := by
      rw [show width N + 4 = width N + 1 + 3 by omega, pow_add]
      omega
    exact_mod_cast h
  have h := Real.log_le_log (hpos hn) ha
  rw [Real.log_pow] at h
  push_cast at h
  nlinarith [Real.log_two_lt_d9]

theorem expo {k : ℕ} (h : 76 ≤ k) : ((10000:ℝ)*k^2)^2 ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hR : (76:ℝ) ≤ k := by exact_mod_cast hk
    have h1 : ((k:ℝ)+1)^4 ≤ (11/10*(k:ℝ))^4 := by gcongr;linarith
    rw [pow_succ (2:ℝ)]
    push_cast
    nlinarith only [h1, ih, show 0 ≤ (k:ℝ)^4 by positivity]

def loss (N L : ℕ) : ℝ :=
  (2*Real.pi^2/3) * (3/(16*(L:ℝ)) + 9/(2*(L:ℝ)^2)) +
    2*Real.log (N:ℝ)^2/(Real.pi * Real.sqrt (N:ℝ))

theorem loss_bound {N : ℕ} (hn : cutoff < N) : loss N (width N) ≤ 22/1000 := by
  have hp := hpos hn
  let L := width N
  have hL : (76:ℝ) ≤ L := by exact_mod_cast min_width hn
  have hl : (0:ℝ) < L := by linarith
  have a : 3/(16*(L:ℝ)) + 9/(2*(L:ℝ)^2) ≤ 3/(16*76) + 9/(2*(76:ℝ)^2) := by
    gcongr
  have hpi : 2*Real.pi^2/3 ≤ 2*(3.15:ℝ)^2/3 := by
    gcongr
    exact Real.pi_lt_d2.le
  have hA := mul_le_mul hpi a (by positivity) (by positivity)
  have hs : (10000:ℝ)*L^2 ≤ Real.sqrt N := by
    apply (Real.le_sqrt (by positivity) hp.le).mpr
    apply (expo (min_width hn)).trans
    have h := Nat.pow_log_le_self 2 (by unfold cutoff at hn;omega : N/8 ≠ 0)
    exact_mod_cast (h.trans (Nat.div_le_self _ 8))
  have hB : 2*Real.log (N:ℝ)^2/(Real.pi * Real.sqrt (N:ℝ)) ≤ 1/10000 := by
    apply (div_le_iff₀ (by positivity : 0 < Real.pi * Real.sqrt (N:ℝ))).mpr
    have hlg : Real.log (N:ℝ)^2 ≤ (L:ℝ)^2 := by
      have le1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by unfold cutoff at hn;omega)
      exact pow_le_pow_left₀ (Real.log_nonneg le1) (log_upper hn) _
    nlinarith only [hs, hlg, sq_nonneg (L:ℝ),
        mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Real.sqrt_nonneg (N:ℝ))]
  change 2*Real.pi^2/3*(3/(16*(L:ℝ))+9/(2*(L:ℝ)^2)) + _ ≤ _
  linarith only [hA,hB]

end
end WeightedNine

-- Endpoint corrections for the tapered exponential sum.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

def e (t : ℝ) : ℂ := Complex.exp ((2:ℂ) * Real.pi * Complex.I * t)
def atom (i : ℕ) (t : ℝ) := e (((2^(i+1) : ℕ) : ℝ)*t)
def G (L : ℕ) (t : ℝ) : ℂ := ∑ i : Fin L, atom i t
def r (L : ℕ) (t : ℝ) := ‖G L t‖ / (L:ℝ)

def edge (L i : ℕ) : ℝ :=
  if i+1 = 1 ∨ i+1 = L then 1/3 else if i+1 = 2 ∨ i+1+1 = L then 2/3 else 1

def Z (L : ℕ) (t : ℝ) : ℂ :=
  ∑ i : Fin L, ((edge L i / ((L-2:ℕ):ℝ) : ℝ) : ℂ) * atom i t

theorem e_std (t : ℝ) :
    e t = Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I) := by
  unfold e
  congr 1
  push_cast
  ring

theorem e_abs (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_std]
  exact Complex.norm_exp_ofReal_mul_I _

theorem atom_abs (i : ℕ) (t : ℝ) : ‖atom i t‖ = 1 := e_abs _

theorem atom_per (i : ℕ) (t : ℝ) : atom i (t+1) = atom i t := by
  let j : ℕ := 2^(i+1)
  have root : e (j:ℝ) = 1 := by
    have h := Complex.exp_int_mul_two_pi_mul_I (j:ℤ)
    push_cast at h
    unfold e
    rw [Complex.ofReal_natCast, mul_comm _ (j:ℂ)]
    exact h
  change e ((j:ℝ)*(t+1)) = e ((j:ℝ)*t)
  have h (x y : ℝ) : e (x+y) = e x * e y := by
    unfold e
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [mul_add, mul_one, h, root, mul_one]

theorem r_nn (L : ℕ) (t : ℝ) : 0 ≤ r L t := by unfold r; positivity

theorem r_le {L : ℕ} (hL : 0 < L) (t : ℝ) : r L t ≤ 1 := by
  rw [r, div_le_iff₀ (by positivity : (0:ℝ) < L), one_mul]
  apply (norm_sum_le _ _).trans
  simp [atom_abs]

theorem r_per (L : ℕ) : Function.Periodic (r L) 1 := by
  intro t
  simp [r, G, atom_per]

theorem r_cont (L : ℕ) : Continuous (r L) := by
  have hc : Continuous (G L) := by
    unfold G
    apply continuous_finsetSum
    intro i _
    unfold atom e
    fun_prop
  exact hc.norm.div_const _

theorem r_scaled {L : ℕ} (hL : 0 < L) (t : ℝ) :
    (L:ℝ) * r L t = ‖G L t‖ := by
  unfold r
  field_simp

theorem endpoints {L : ℕ} (hL : 4 ≤ L) (t : ℝ) :
    G L t = ((L - 2:ℕ):ℂ) * Z L t + 2/3 * atom 0 t + 1/3 * atom 1 t +
      1/3 * atom (L-2) t + 2/3 * atom (L-1) t := by
  have ha : ((L-2:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show L-2 ≠ 0 by omega)
  have lhs : ((L - 2:ℕ):ℂ) * Z L t = ∑ i ∈ range L, (edge L i:ℂ)*atom i t := by
    unfold Z
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => (edge L i:ℂ)*atom i t) L]
    apply sum_congr rfl
    intro i _
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp
  have rc (i : ℕ) :
      (edge L i:ℂ)*atom i t =
      atom i t - (if i = 0 then 2/3*atom i t else 0) -
        (if i = 1 then 1/3*atom i t else 0) -
        (if i = L-2 then 1/3*atom i t else 0) -
        (if i = L-1 then 2/3*atom i t else 0) := by
    unfold edge
    split_ifs <;> first | omega | push_cast; ring
  have h0 : 0 ∈ range L := mem_range.mpr (by omega)
  have h1 : 1 ∈ range L := mem_range.mpr (by omega)
  have h2 : L-2 ∈ range L := mem_range.mpr (by omega)
  have h3 : L-1 ∈ range L := mem_range.mpr (by omega)
  rw [lhs, G, Fin.sum_univ_eq_sum_range (fun i => atom i t) L]
  simp only [rc, sum_sub_distrib, sum_ite_eq', h0,h1,h2,h3,ite_true]
  ring

theorem next_endpoints {L : ℕ} (hL : 4 ≤ L) (t : ℝ) :
    G L t = ((L-1:ℕ):ℂ) * Z (L+1) t + 2/3 * atom 0 t + 1/3 * atom 1 t +
      1/3 * atom (L-1) t - 1/3 * atom L t := by
  have g : G (L+1) t = G L t + atom L t := by
    unfold G
    rw [Fin.sum_univ_eq_sum_range (fun i => atom i t) (L+1),
      Fin.sum_univ_eq_sum_range (fun i => atom i t) L, sum_range_succ]
  have h := endpoints (L:=L+1) (by omega) t
  rw [g, show L+1-2 = L-1 by omega, Nat.add_sub_cancel] at h
  linear_combination h

theorem shift_cost {L M : ℕ} (hL : 76 ≤ L) (hM : M = L ∨ M = L+1) (t : ℝ) :
    close L ‖Z M t‖ (r L t) := by
  have base (k : ℕ) (j : ℕ) (z : ℂ) :
      ‖(k:ℂ)*z + 2/3 * atom 0 t + 1/3 * atom 1 t + 1/3 * atom j t‖ ≤
      (k:ℝ)*‖z‖ + 4/3 := by
    have b : ∀ (x y z w : ℂ), ‖x+y+z+w‖ ≤ ‖x‖+‖y‖+‖z‖+‖w‖ := by
      intro x y z w
      linarith only [norm_add_le x y, norm_add_le (x+y) z, norm_add_le (x+y+z) w]
    apply (b _ _ _ _).trans
    simp only [norm_mul, atom_abs, Complex.norm_natCast, norm_div, mul_one]
    norm_num
    linarith
  unfold close
  rw [r_scaled (by omega : 0 < L)]
  rcases hM with hM|hM <;> subst M
  · left
    rw [endpoints (by omega : 4 ≤ L)]
    apply (norm_add_le _ _).trans
    have hb := base (L-2) (L-2) (Z L t)
    simp only [Nat.cast_sub (by omega : 2 ≤ L), Nat.cast_ofNat] at hb ⊢
    rw [norm_mul (2/3:ℂ), atom_abs, mul_one, norm_div]
    norm_num
    linarith
  · right
    rw [next_endpoints (by omega : 4 ≤ L)]
    apply (norm_sub_le _ _).trans
    have hb := base (L-1) (L-1) (Z (L+1) t)
    simp only [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at hb ⊢
    rw [norm_mul (1/3:ℂ), atom_abs, mul_one, norm_div]
    norm_num
    linarith

end
end WeightedNine

-- Orthogonality with repeated frequencies and the nine-fold product.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

theorem e_cont : Continuous e := by unfold e; fun_prop
theorem e_add (t u : ℝ) : e t * e u = e (t+u) := by
  unfold e
  rw [← Complex.exp_add, Complex.ofReal_add, mul_add]

theorem e_conj (t : ℝ) : conj (e t) = e (-t) := by
  rw [e_std,e_std, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, mul_neg, Complex.ofReal_neg, neg_mul]

def unitI := Set.Icc (0:ℝ) 1

theorem orth (z : ℤ) :
    (∫ t in unitI, e ((z:ℝ)*t)) = if z = 0 then 1 else 0 := by
  unfold unitI
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  by_cases hz : z = 0
  · simp [hz, e]
  let c := (z:ℂ) * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hk : (z:ℂ) ≠ 0 := by exact_mod_cast hz
    unfold c
    exact mul_ne_zero hk (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
  have step (t : ℝ) : e ((z:ℝ)*t) = Complex.exp (c * t) := by
    unfold e c
    congr 1
    push_cast
    ring
  simp_rw [step]
  rw [integral_exp_mul_complex hc, ite_eq_right hz]
  simp [c, Complex.exp_int_mul_two_pi_mul_I]

variable {ι : Type}

def wave (W : Finset ι) (p : ι → ℝ) (k : ι → ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ W, (p i:ℂ)*e ((k i:ℝ)*t)

theorem wave_cont (W : Finset ι) (p : ι → ℝ) (k : ι → ℕ) :
    Continuous (wave W p k) := by
  unfold wave
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (e_cont.comp (by fun_prop))

theorem extract (W : Finset ι) (p : ι → ℝ) (k : ι → ℕ) (l : ℕ) :
    (∫ t in unitI, wave W p k t * e (-(l:ℝ)*t)) =
      ∑ i ∈ W, if k i = l then (p i:ℂ) else 0 := by
  simp only [wave, sum_mul]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun i _ => ?_
    let z : ℤ := (k i:ℤ) - l
    have eq (t : ℝ) :
        (p i:ℂ) * e ((k i:ℝ)*t) * e (-(l:ℝ)*t) =
        (p i:ℂ) * e ((z:ℝ)*t) := by
      rw [mul_assoc, e_add]
      unfold z
      push_cast
      ring_nf
    simp_rw [eq]
    rw [integral_const_mul, orth]
    simp only [show z = 0 ↔ k i = l by unfold z; omega]
    split <;> simp
  · intro i _
    apply Continuous.integrableOn_Icc
    unfold e
    fun_prop

theorem parseval (W : Finset ι) (p : ι → ℝ) (k : ι → ℕ) :
    (∫ t in (0:ℝ)..1, ‖wave W p k t‖^2) =
      ∑ j ∈ W, ∑ i ∈ W, if k i = k j then p j * p i else 0 := by
  have split (t : ℝ) :
      (↑(‖wave W p k t‖^2) : ℂ) =
        ∑ j ∈ W, (p j:ℂ) * (wave W p k t * e (-(k j:ℝ)*t)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have h : conj (wave W p k t) = ∑ j ∈ W, (p j:ℂ) * e (-(k j:ℝ)*t) := by
      unfold wave
      simp only [map_sum, map_mul, Complex.conj_ofReal, e_conj, neg_mul]
    rw [h, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  change (∫ t in unitI, (↑(‖wave W p k t‖^2) : ℂ)) = _
  simp_rw [split]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, extract, mul_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  · intro j _
    exact (continuous_const.mul
      ((wave_cont W p k).mul (e_cont.comp (by fun_prop)))).integrableOn_Icc

theorem compare_waves (W : Finset ι) (p q : ι → ℝ) (k : ι → ℕ)
    (hp : ∀ i, 0 ≤ p i) (hpq : ∀ i, p i ≤ q i) :
    (∫ t in (0:ℝ)..1, ‖wave W p k t‖^2) ≤ (∫ t in (0:ℝ)..1, ‖wave W q k t‖^2) := by
  rw [parseval,parseval]
  refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
  split
  · exact mul_le_mul (hpq j) (hpq i) (hp i) ((hp j).trans (hpq j))
  · exact le_rfl

theorem e_sum (W : Finset ι) (k : ι → ℕ) (t : ℝ) :
    (∏ i ∈ W, e ((k i:ℝ)*t)) = e (((∑ i ∈ W, k i : ℕ):ℝ)*t) := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [e]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, e_add, Nat.cast_add, add_mul]

def shifts {L : ℕ} (v : Fin 9 → Fin L) := ∑ i, (2:ℕ)^((v i:ℕ) + 1)
set_option maxHeartbeats 800000 in
theorem nine (L : ℕ) (t : ℝ) :
    G L t ^ 9 = ∑ v : Fin 9 → Fin L, e ((shifts v:ℝ)*t) := by
  have h := Fintype.prod_sum (κ:=fun _ : Fin 9 => Fin L)
    (fun (_ : Fin 9) (j : Fin L) => atom j t)
  rw [prod_const,card_univ,Fintype.card_fin] at h
  unfold G
  rw [h]
  refine sum_congr rfl fun v _ => ?_
  exact e_sum univ (fun i => 2^((v i:ℕ)+1)) t

def shifted {L : ℕ} (x : ℕ × (Fin 9 → Fin L)) := x.1 + shifts x.2

theorem shift_wave (W : Finset ℕ) (p : ℕ → ℝ) (L : ℕ) (t : ℝ) :
    wave W p id t * G L t^9 =
      wave (W ×ˢ univ) (fun x => p x.1) (@shifted L) t := by
  rw [nine, wave, wave, sum_product, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [id, mul_assoc, e_add, shifted, Nat.cast_add,add_mul]

end
end WeightedNine

-- Prime restriction after integration; conversion to the required scale.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

open ArithmeticFunction

def m (N n : ℕ) : ℝ :=
  vonMangoldt n * Real.sin (Real.pi * (n:ℝ) / (N:ℝ))^2

def p (N n : ℕ) : ℝ := if n.Prime then m N n else 0

def signal (N : ℕ) := wave (Icc 1 N) (m N) id
def primes (N : ℕ) := wave (Icc 1 N) (p N) id

theorem m_nn (N n : ℕ) : 0 ≤ m N n :=
  mul_nonneg vonMangoldt_nonneg (sq_nonneg _)

theorem prime_le (N L : ℕ) :
    (∫ t in (0:ℝ)..1, ‖primes N t * G L t^9‖^2) ≤
    (∫ t in (0:ℝ)..1, ‖signal N t * G L t^9‖^2) := by
  simp only [signal,primes,shift_wave]
  apply compare_waves
  · intro x
    unfold p
    split
    · exact m_nn _ _
    · exact le_rfl
  · intro x
    unfold p
    split
    · exact le_rfl
    · exact m_nn _ _

theorem prime_form (N : ℕ) (t : ℝ) :
    primes N t = ∑ j ∈ (range (N+1)).filter Nat.Prime,
      ((Real.log (j:ℝ) * Real.sin (Real.pi * (j:ℝ) / (N:ℝ))^2 : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ((j:ℝ)*t):ℝ):ℂ)*Complex.I) := by
  have hs : (range (N+1)).filter Nat.Prime = (Icc 1 N).filter Nat.Prime := by
    ext n
    simp only [mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨hn,hp⟩
      exact ⟨⟨hp.pos,by omega⟩,hp⟩
    · rintro ⟨⟨_,hn⟩,hp⟩
      exact ⟨by omega,hp⟩
  rw [hs, sum_filter,primes,wave]
  refine sum_congr rfl fun j _ => ?_
  simp only [id,p,e_std]
  split
  · next hj => rw [m, vonMangoldt_apply_prime hj]
  · simp

theorem g_form (L : ℕ) (t : ℝ) :
    G L t = ∑ j ∈ Icc 1 L,
      Complex.exp (((2 * Real.pi * ((((2:ℕ)^j:ℕ):ℝ)*t):ℝ):ℂ)*Complex.I) := by
  rw [G, Fin.sum_univ_eq_sum_range (fun i => atom i t) L]
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · simp only [mem_range,mem_Icc]; intros; omega
  · intros;omega
  · intro j hj
    have := mem_Icc.mp hj
    exact ⟨j-1, mem_range.mpr (by omega),by omega⟩
  · intro i _
    exact e_std _

theorem basic_energy {N : ℕ} (hn : cutoff < N) :
    (∫ t in (0:ℝ)..1, ‖signal N t‖^2) ≤ (N:ℝ) * (width N:ℝ)^2 := by
  rw [signal,parseval]
  have hN : #(Icc 1 N) = N := by rw [Nat.card_Icc];omega
  calc
    _ ≤ ∑ _i ∈ Icc 1 N, (width N:ℝ)^2 := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_eq_single_of_mem i hi]
      · simp only [ite_true, ← sq]
        apply pow_le_pow_left₀ (m_nn _ _)
        have hi1 := mem_Icc.mp hi
        have hi0 : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
        have hiN : (i:ℝ) ≤ N := by exact_mod_cast hi1.2
        exact (mul_le_of_le_one_right vonMangoldt_nonneg (Real.sin_sq_le_one _)).trans
          (vonMangoldt_le_log.trans ((Real.log_le_log hi0 hiN).trans (log_upper hn)))
      · intro j _ hji
        simp [hji]
    _ = _ := by rw [sum_const, hN, nsmul_eq_mul]

def target (N : ℕ) (t : ℝ) := ‖signal N t‖^2 * r (width N) t^18

theorem unscale (N : ℕ) :
    (∫ t in (0:ℝ)..1, ‖signal N t * G (width N) t^9‖^2) / (width N:ℝ)^18 =
    ∫ t in (0:ℝ)..1, target N t := by
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [target,r,norm_mul,norm_pow,mul_pow,← pow_mul,div_pow,mul_div_assoc]

theorem finish {N : ℕ} (hn : cutoff < N)
    (h : (∫ t in (0:ℝ)..1, target N t) ≤ 143/100 * (N:ℝ)) :
    (∫ t in (0:ℝ)..1, ‖primes N t * G (width N) t^9‖^2) /
      (2 * (3 * (N:ℝ)/8) * (width N:ℝ)^18) < 2 * (1-loss N (width N))^2 := by
  have hp := hpos hn
  have ha := div_le_div_of_nonneg_right (prime_le N (width N))
    (by positivity : 0 ≤ (width N:ℝ)^18)
  rw [unscale] at ha
  rw [mul_comm (2 * _), ← div_div]
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * (3 * (N:ℝ)/8))).mpr
  have hq : (978/1000:ℝ)^2 ≤ (1-loss N (width N))^2 := by
    apply pow_le_pow_left₀ (by norm_num)
    linarith [loss_bound hn]
  nlinarith only [ha.trans h, hp, mul_le_mul_of_nonneg_right hq hp.le]

end
end WeightedNine

-- A positive functional on the complement of the small arcs.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

def centers : Finset ℕ := {1,2,3,6,5,10,7,14}
def cop (q : ℕ) := (range q).filter (fun a => Nat.Coprime a q)

def arcs (Q : Finset ℕ) (δ : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ a ∈ cop q, ∫ z in (-δ q)..(δ q), f ((a:ℝ)/q+z)

def outer (δ : ℕ → ℝ) (f : ℝ → ℝ) :=
  (∫ z in (0:ℝ)..1, f z) - arcs centers δ f

theorem arcs_nn (Q : Finset ℕ) (δ : ℕ → ℝ) (hδ : ∀ q, 0 ≤ δ q)
    {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ arcs Q δ f := by
  refine sum_nonneg fun q _ => sum_nonneg fun a _ => ?_
  exact intervalIntegral.integral_nonneg (neg_le_self (hδ q)) fun _ _ => hf _

theorem shift_cont {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Continuous (fun t => f (x + t)) := hf.comp (continuous_const.add continuous_id)

theorem outer_add (δ : ℕ → ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    outer δ (fun t => f t + g t) = outer δ f + outer δ g := by
  have h : arcs centers δ (fun t => f t + g t) = arcs centers δ f + arcs centers δ g := by
    unfold arcs
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => intervalIntegral.integral_add
      ((shift_cont hf _).intervalIntegrable _ _) ((shift_cont hg _).intervalIntegrable _ _)
  unfold outer
  rw [h,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

theorem outer_mul (δ : ℕ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    outer δ (fun t => c * f t) = c * outer δ f := by
  simp only [outer,arcs,intervalIntegral.integral_const_mul, ← mul_sum,mul_sub]

theorem outer_mono (δ : ℕ → ℝ)
    (pos : ∀ f, Continuous f → Function.Periodic f 1 → (∀ t, 0 ≤ f t) → 0 ≤ outer δ f)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (pf : Function.Periodic f 1) (pg : Function.Periodic g 1)
    (h : ∀ t, f t ≤ g t) : outer δ f ≤ outer δ g := by
  have hc : Continuous (fun t => g t - f t) := hg.sub hf
  have hp : Function.Periodic (fun t => g t - f t) 1 :=
    fun t => by dsimp only; rw [pf t,pg t]
  have hv := pos _ hc hp (fun t => sub_nonneg.mpr (h t))
  have he := outer_add δ hc hf
  simp only [sub_add_cancel] at he
  linarith only [he,hv]

theorem outer_budget {δ : ℕ → ℝ} {N : ℕ} (hn : cutoff < N)
    (hδ : ∀ q, 0 ≤ δ q)
    (pos : ∀ f, Continuous f → Function.Periodic f 1 → (∀ t, 0 ≤ f t) → 0 ≤ outer δ f)
    {u v : ℝ → ℝ} {A B c : ℝ} (hc : 0 ≤ c)
    (hu : Continuous u) (hv : Continuous v)
    (pu : Function.Periodic u 1) (pv : Function.Periodic v 1)
    (ps : Function.Periodic (signal N) 1)
    (mass : arcs centers δ (target N) ≤ 780/1000 * (N:ℝ))
    (ub : outer δ u ≤ A * (N:ℝ)) (vb : outer δ v ≤ B * (N:ℝ))
    (point : ∀ t, target N t ≤ c*u t + 122/100*v t + 1/(width N:ℝ)^4 * ‖signal N t‖^2)
    (budget : 780/1000 + c*A + 122/100*B + 1/1000 ≤ 143/100) :
    (∫ t in (0:ℝ)..1, target N t) ≤ 143/100 * (N:ℝ) := by
  let w := fun t => ‖signal N t‖^2
  let d := 1/(width N:ℝ)^4
  have hd : 0 ≤ d := by unfold d; positivity
  have hw : Continuous w := (wave_cont _ _ _).norm.pow 2
  have ht : Continuous (target N) := hw.mul ((r_cont _).pow 18)
  have pt : Function.Periodic (target N) 1 := fun t => by
    unfold target
    rw [ps t, r_per (width N) t]
  have ha : Continuous (fun t => c*u t) := continuous_const.mul hu
  have hb : Continuous (fun t => 122/100*v t) := continuous_const.mul hv
  have hab : Continuous (fun t => c*u t + 122/100*v t) := ha.add hb
  have hdw : Continuous (fun t => d*w t) := continuous_const.mul hw
  have hm : outer δ (target N) ≤ outer δ (fun t => c*u t + 122/100*v t + d*w t) :=
    outer_mono δ pos ht ((ha.add hb).add (continuous_const.mul hw)) pt
      (fun t => by dsimp only [w]; rw [pu t,pv t,ps t]) point
  rw [outer_add δ hab hdw, outer_add δ ha hb,
    outer_mul, outer_mul, outer_mul] at hm
  have hw' : outer δ w ≤ (N:ℝ)*(width N:ℝ)^2 := by
    exact (sub_le_self _ (arcs_nn centers δ hδ (f:=w) (fun _ => sq_nonneg _))).trans
      (basic_energy hn)
  have hd' : d*(width N:ℝ)^2 ≤ 1/1000 := by
    have hl : (76:ℝ) ≤ width N := by exact_mod_cast min_width hn
    have hp : (0:ℝ) < width N := by linarith
    unfold d
    field_simp
    nlinarith
  have hw'' : d * outer δ w ≤ (1/1000) * (N:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hw' hd,mul_le_mul_of_nonneg_right hd' (hpos hn).le]
  change (∫ t in (0:ℝ)..1, target N t) - arcs centers δ (target N) ≤ _ at hm
  nlinarith only [mul_le_mul_of_nonneg_right budget (hpos hn).le,mass,hm,hw'',
    mul_le_mul_of_nonneg_left ub hc,vb]

end
end WeightedNine

-- Reduced centers, with their multiplicities, and the central saving.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

theorem center_cases :
    ∀ q ∈ centers, ∀ a ∈ cop q, 2 < q →
      ((q=3 ∨ q=5 ∨ q=7) ∧ 1 ≤ a ∧ a < q) ∨
      (∃ k ∈ ({3,5,7}:Finset ℕ), ∃ b ∈ range k,
        1 ≤ b ∧ q=2*k ∧ a=Nat.mod (2*b+k) (2*k)) := by
  unfold centers cop
  decide

def score (q : ℕ) : ℕ := if q ≤ 2 then 5000 else 1
def allowance (q : ℕ) : ℝ := 8/10000 + 375/1000*((score q:ℝ)/5000)

theorem score_total (N : ℕ) :
    (∑ q ∈ centers, ∑ _a ∈ cop q, allowance q * (N:ℝ)) = 7726/10000*(N:ℝ) := by
  have h1 : (∑ q ∈ centers, ∑ _a ∈ cop q, (1:ℕ)) = 26 := by unfold centers cop; decide
  have h2 : (∑ q ∈ centers, ∑ _a ∈ cop q, score q) = 10024 := by
    unfold centers cop score
    decide
  have k1 : (∑ q ∈ centers, ∑ _a ∈ cop q, (1:ℝ)) = 26 := by exact_mod_cast h1
  have k2 : (∑ q ∈ centers, ∑ _a ∈ cop q, (score q:ℝ)) = 10024 := by exact_mod_cast h2
  have he (q : ℕ) : allowance q = 8/10000 * 1 + (375/1000/5000)*(score q:ℝ) := by
    unfold allowance
    ring
  simp only [← sum_mul]
  simp only [he,sum_add_distrib,← mul_sum,k1,k2]
  ring

theorem r_small {N q : ℕ} (hn : cutoff < N) (t : ℝ)
    (h : 2 < q → ‖Z (wide N) t‖ ≤ 537/1000) :
    r (width N) t^18 ≤ (score q:ℝ)/5000 := by
  have hL := min_width hn
  unfold score
  split
  · norm_num
    exact pow_le_one₀ (r_nn _ _) (r_le (by omega) _)
  · next hq =>
    have hx := h (by omega)
    have hl : (76:ℝ) ≤ width N := by exact_mod_cast hL
    have hz := norm_nonneg (Z (wide N) t)
    have ht : r (width N) t ≤ 3/5 := by
      apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < width N)
      have hp := mul_le_mul_of_nonneg_left hx (by linarith : (0:ℝ) ≤ width N)
      rcases shift_cost hL (width_cases hn) t with he|he <;> linarith
    apply (pow_le_pow_left₀ (r_nn _ _) ht 18).trans
    norm_num

theorem shift_bound {N : ℕ} (hn : cutoff < N) (x z : ℝ)
    (hc : ‖Z (wide N) x‖ ≤ 51/100)
    (hb : z ∈ Set.Icc (-(2/(N:ℝ))) (2/(N:ℝ)))
    (hg : ‖Z (wide N) (x+z) - Z (wide N) x‖ ≤ (135/10000)*|(N:ℝ)*z|) :
    ‖Z (wide N) (x+z)‖ ≤ 537/1000 := by
  have h : |(N:ℝ)*z| ≤ 2 := by
    rw [abs_mul, abs_of_pos (hpos hn),mul_comm]
    exact (le_div_iff₀ (hpos hn)).mp (abs_le.mpr hb)
  linarith only [hc,h,hg,norm_le_norm_sub_add (Z (wide N) (x+z)) (Z (wide N) x)]

def model (N q : ℕ) (z : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q:ℂ)/(Nat.totient q:ℂ)) *
    ∑ n ∈ Icc 1 N, ((Real.sin (Real.pi*(n:ℝ)/(N:ℝ))^2:ℝ):ℂ) * e ((n:ℝ)*z)

def V (N : ℕ) (z : ℝ) :=
    ∑ n ∈ Icc 1 N, ((Real.sin (Real.pi*(n:ℝ)/(N:ℝ))^2:ℝ):ℂ) * e ((n:ℝ)*z)

theorem model_bound (N q : ℕ) (hq : q ∈ centers) (z : ℝ) :
    ‖model N q z‖ ≤ ‖V N z‖ := by
  have hq1 : 1 ≤ q := by revert q hq;unfold centers;decide
  have hp : 1 ≤ (Nat.totient q:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hm : ‖(ArithmeticFunction.moebius q:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
  change ‖_ * V N z‖ ≤ _
  rw [norm_mul,norm_div,Complex.norm_natCast]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [div_le_iff₀ (by linarith : (0:ℝ) < Nat.totient q),one_mul]
  exact hm.trans hp

theorem V_cont (N : ℕ) : Continuous (V N) :=
  wave_cont (Icc 1 N) (fun n => Real.sin (Real.pi*(n:ℝ)/(N:ℝ))^2) id

theorem model_cont (N q : ℕ) : Continuous (model N q) :=
  continuous_const.mul (V_cont N)

end
end WeightedNine

-- Integral on each small arc and transfer from its model.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

def localMass (N q : ℕ) (x z : ℝ) :=
  ‖model N q z‖^2 * r (width N) (x+z)^18

theorem mass_cont (N q : ℕ) (x : ℝ) : Continuous (localMass N q x) :=
  ((model_cont N q).norm.pow 2).mul ((shift_cont (r_cont (width N)) x).pow 18)

theorem local_bound {N q : ℕ} {x δ : ℝ} (hn : cutoff < N) (hq : q ∈ centers)
    (hd : 2/(N:ℝ) ≤ δ)
    (hc : ∀ z ∈ Set.Icc (-(2/(N:ℝ))) (2/(N:ℝ)), 2 < q → ‖Z (wide N) (x+z)‖ ≤ 537/1000)
    (hi : (∫ z in (-(2/(N:ℝ)))..(2/(N:ℝ)), ‖V N z‖^2) ≤ 375/1000 * (N:ℝ))
    (ht : (∫ z in (-δ)..(-(2/(N:ℝ))), ‖V N z‖^2) +
          (∫ z in (2/(N:ℝ))..δ, ‖V N z‖^2) ≤ 8/10000 * (N:ℝ)) :
    (∫ z in (-δ)..δ, localMass N q x z) ≤ allowance q * (N:ℝ) := by
  let b := 2/(N:ℝ)
  let a := (score q:ℝ)/5000
  let f := localMass N q x
  let g := fun z => ‖V N z‖^2
  have hf : Continuous f := mass_cont N q x
  have hg : Continuous g := (V_cont _).norm.pow 2
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have bound (z : ℝ) : f z ≤ g z := by
    have hL := min_width hn
    have hr : r (width N) (x+z)^18 ≤ 1 := pow_le_one₀ (r_nn _ _) (r_le (by omega) _)
    exact (mul_le_of_le_one_right (sq_nonneg _) hr).trans
      (pow_le_pow_left₀ (norm_nonneg _) (model_bound N q hq z) 2)
  have bound' (z : ℝ) (hz : z ∈ Set.Icc (-b) b) : f z ≤ a*g z := by
    rw [mul_comm a]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (model_bound N q hq z) 2)
      (r_small hn (x+z) (hc z hz)) (by positivity) (sq_nonneg _)
  have aux (l u : ℝ) (lu : l ≤ u) : (∫ z in l..u, f z) ≤ ∫ z in l..u, g z :=
    intervalIntegral.integral_mono_on lu (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
      (fun z _ => bound z)
  have hc' : Continuous (fun z => a*g z) := continuous_const.mul hg
  have hw := intervalIntegral.integral_mono_on (neg_le_self hb)
    (hf.intervalIntegrable (μ:=volume) _ _) (hc'.intervalIntegrable (μ:=volume) _ _) bound'
  rw [intervalIntegral.integral_const_mul] at hw
  have hw' : (∫ z in (-b)..b, f z) ≤ a * (375/1000 * (N:ℝ)) :=
    hw.trans (mul_le_mul_of_nonneg_left hi ha)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) (-δ) (-b)) (hf.intervalIntegrable (μ:=volume) (-b) b)
  have he' := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ:=volume) (-δ) b) (hf.intervalIntegrable (μ:=volume) b δ)
  have ht' : (∫ z in (-δ)..(-b), g z) + (∫ z in b..δ, g z) ≤ 8/10000 * (N:ℝ) := ht
  change (∫ z in (-δ)..δ, f z) ≤ (8/10000 + 375/1000*a) * (N:ℝ)
  linarith only [he,he',hw',ht',aux (-δ) (-b) (neg_le_neg hd),aux b δ hd]

def err (N q : ℕ) (x z : ℝ) := ‖signal N (x+z) - model N q z‖^2
def kappa : ℝ := 84/100000

theorem transfer {N q : ℕ} {x δ : ℝ} (hn : cutoff < N) (hd : 0 ≤ δ)
    (am : ∀ S M : ℂ, |‖S‖^2 - ‖M‖^2| ≤ kappa*‖M‖^2 + (1+1/kappa)*‖S-M‖^2)
    (hb : (∫ z in (-δ)..δ, localMass N q x z) ≤ allowance q * (N:ℝ)) :
    (∫ z in (-δ)..δ, target N (x+z)) ≤ allowance q * (N:ℝ) +
      (kappa * (∫ z in (-δ)..δ, ‖model N q z‖^2) + (1+1/kappa) * (∫ z in (-δ)..δ, err N q x z)) := by
  have hs : Continuous (signal N) := wave_cont _ _ _
  have hf : Continuous (fun z => target N (x+z)) :=
    shift_cont ((hs.norm.pow 2).mul ((r_cont (width N)).pow 18)) x
  have h1 := mass_cont N q x
  have h2 : Continuous (fun z => kappa * ‖model N q z‖^2) :=
    continuous_const.mul ((model_cont N q).norm.pow 2)
  have h3 : Continuous (fun z => (1+1/kappa)*err N q x z) :=
    continuous_const.mul (((hs.comp (continuous_const.add continuous_id)).sub
      (model_cont N q)).norm.pow 2)
  have h23 : Continuous (fun z => kappa * ‖model N q z‖^2 + (1+1/kappa)*err N q x z) := h2.add h3
  have hr : Continuous (fun z => localMass N q x z +
      (kappa * ‖model N q z‖^2 + (1+1/kappa)*err N q x z)) := h1.add h23
  have hp (z : ℝ) : target N (x+z) ≤ localMass N q x z +
      (kappa * ‖model N q z‖^2 + (1+1/kappa)*err N q x z) := by
    have hl := min_width hn
    have ha := am (signal N (x+z)) (model N q z)
    have h : r (width N) (x+z)^18 ≤ 1 := pow_le_one₀ (r_nn _ _) (r_le (by omega) _)
    have hn0 : 0 ≤ r (width N) (x+z)^18 := by positivity
    have hA := (abs_le.mp ha).2
    have hB := mul_le_of_le_one_right ((abs_nonneg _).trans ha) h
    unfold target localMass err
    nlinarith only [hB,mul_le_mul_of_nonneg_right hA hn0]
  have hw := intervalIntegral.integral_mono_on (neg_le_self hd)
    (hf.intervalIntegrable (μ:=volume) _ _) (hr.intervalIntegrable (μ:=volume) _ _) (fun z _ => hp z)
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h23.intervalIntegrable _ _),
      intervalIntegral.integral_add (h2.intervalIntegrable _ _) (h3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hw
  exact hw.trans (add_le_add_left hb _)

end
end WeightedNine

-- Actual small-arc bound, using the verified central and tail estimates.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

open private Nmin_5d GRH_5d delta_arc_5d sec5P3BKit sec5P2Kit
  Sec5Part2Kit.delta_arc_bounds Sec5P3BKit.major_arc_err_L2_M0_le
  G_L_third_bounds_5b G_L_fifth_bound_5b G_L_seventh_exact_5b G_L_two_mul_odd_eq_5b
  M0_mem_majorQs_5b norm_G_L_sub_shift_le_5b M0_cent_le_5b integral_norm_sq_V_N_tails_le_5b
  M0_model_L2_le_5d amgm_norm_sq_sub_le_5d from Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh

def zeroFree : Prop := GRH_5d
def radius := delta_arc_5d

theorem radius_nn (N q : ℕ) : 0 ≤ radius N q := by
  unfold radius delta_arc_5d
  positivity

theorem min_N {N : ℕ} (hn : cutoff < N) : Nmin_5d < N :=
  (by decide : Nmin_5d < cutoff).trans hn

theorem min_wide {N : ℕ} (hn : cutoff < N) : 76 ≤ wide N := by
  have := width_cases hn
  have := min_width hn
  omega

theorem at_odd {N q a : ℕ} (hn : cutoff < N)
    (hq : q=3 ∨ q=5 ∨ q=7) (ha : 1 ≤ a) (ha' : a < q) :
    ‖Z (wide N) ((a:ℝ)/q)‖ ≤ 51/100 := by
  rcases hq with rfl|rfl|rfl
  · have h : ‖Z (wide N) ((a:ℝ)/3) - (-(1/2:ℂ))‖ ≤ 42/10000 :=
      (G_L_third_bounds_5b sec5P2Kit (min_N hn) (a:=a) (by omega)).2
    rw [Nat.cast_ofNat]
    apply (norm_le_norm_sub_add _ (-(1/2:ℂ))).trans
    norm_num at h ⊢
    linarith only [h]
  · have h : ‖Z (wide N) ((a:ℝ)/5) - (-(1/4:ℂ))‖ ≤ 121/10000 :=
      G_L_fifth_bound_5b sec5P2Kit (min_N hn) ha ha'
    rw [Nat.cast_ofNat]
    apply (norm_le_norm_sub_add _ (-(1/4:ℂ))).trans
    norm_num at h ⊢
    linarith only [h]
  · have h : ‖Z (wide N) ((a:ℝ)/7)‖^2 = 2/9 :=
      (G_L_seventh_exact_5b (L:=wide N) (by have := min_wide hn;omega) ha ha').1
    rw [Nat.cast_ofNat]
    nlinarith only [h]

theorem at_center {N q a : ℕ} (hn : cutoff < N)
    (hq : q ∈ centers) (ha : a ∈ cop q) (hq' : 2 < q) :
    ‖Z (wide N) ((a:ℝ)/q)‖ ≤ 51/100 := by
  rcases center_cases q hq a ha hq' with h|⟨k,hk,b,hb,hb1,hq2,ha2⟩
  · exact at_odd hn h.1 h.2.1 h.2.2
  · simp only [mem_insert,mem_singleton] at hk
    have ho : Odd k := by rcases hk with rfl|rfl|rfl <;> decide
    have he := G_L_two_mul_odd_eq_5b (L:=wide N) sec5P2Kit ho (mem_range.mp hb) 0
    simp only [add_zero] at he
    have he' : Z (wide N) ((a:ℝ)/q) = Z (wide N) ((b:ℝ)/k) := by
      rw [hq2,ha2]
      exact he
    rw [he']
    exact at_odd hn hk hb1 (mem_range.mp hb)

theorem on_center {N q a : ℕ} (hn : cutoff < N) (hq : q ∈ centers) (ha : a ∈ cop q) :
    (∫ z in (-radius N q)..(radius N q), localMass N q ((a:ℝ)/q) z) ≤
      allowance q * (N:ℝ) := by
  have hN := min_N hn
  have hd := Sec5Part2Kit.delta_arc_bounds sec5P2Kit hN (M0_mem_majorQs_5b hN hq)
  refine local_bound hn hq hd.1 ?_ (M0_cent_le_5b sec5P2Kit hN)
    (integral_norm_sq_V_N_tails_le_5b sec5P2Kit (by unfold cutoff at hn;omega : 1000 ≤ N) hd.1 hd.2)
  intro z hz hq'
  exact shift_bound hn _ z (at_center hn hq ha hq') hz
    (norm_G_L_sub_shift_le_5b sec5P2Kit hN _ z)

set_option maxHeartbeats 800000 in
theorem major_bound {N : ℕ} (hz : zeroFree) (hn : cutoff < N) :
    arcs centers (radius N) (target N) ≤ 780/1000 * (N:ℝ) := by
  have hN := min_N hn
  have hm : (∑ q ∈ centers, ∑ _a ∈ cop q,
      ∫ z in (-radius N q)..(radius N q), ‖model N q z‖^2) ≤ 23/16*(N:ℝ) :=
    M0_model_L2_le_5d (sec5P3BKit hz) hN
  have he : (∑ q ∈ centers, ∑ a ∈ cop q,
      ∫ z in (-radius N q)..(radius N q), err N q ((a:ℝ)/q) z) ≤ 1/10^6*(N:ℝ) :=
    Sec5P3BKit.major_arc_err_L2_M0_le (sec5P3BKit hz) hz hN
  have H := sum_le_sum fun q hq => sum_le_sum fun a ha =>
    transfer hn (radius_nn N q) (amgm_norm_sq_sub_le_5d (by norm_num [kappa] : 0 < kappa))
      (on_center hn hq ha)
  simp only [sum_add_distrib,score_total] at H
  simp only [← mul_sum] at H
  unfold arcs
  unfold kappa at H
  linarith only [H,hm,he,hpos hn]

end
end WeightedNine

-- The remaining arc partition and the exceptional integral.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

open private majorQs_5d minorSet_5d Sec5P3BKit.minor_arc_S_N_sq_le
  sec5P3BKit integral_zero_one_partition_5d
  D_exc_5d D_exc_nonneg_5d continuous_D_exc_5d continuous_G_L_5d
  G_L_periodic_5d S_N_periodic_5d from Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh

def others (N : ℕ) := majorQs_5d N \ centers
def minor := minorSet_5d

def excess (N : ℕ) (τ t : ℝ) := D_exc_5d τ (Z (wide N) t)
def weightedD (N : ℕ) (τ t : ℝ) := ‖signal N t‖^2 * excess N τ t
def weightedZ (N : ℕ) (t : ℝ) := ‖signal N t‖^2 * ‖Z (wide N) t‖^2

theorem sig_cont (N : ℕ) : Continuous (signal N) := wave_cont _ _ _
theorem sig_per (N : ℕ) : Function.Periodic (signal N) 1 := S_N_periodic_5d N
theorem z_cont (L : ℕ) : Continuous (Z L) := continuous_G_L_5d L
theorem z_per (L : ℕ) : Function.Periodic (Z L) 1 := G_L_periodic_5d L
theorem excess_cont (N : ℕ) (τ : ℝ) : Continuous (excess N τ) :=
  (continuous_D_exc_5d τ).comp (z_cont _)
theorem excess_per (N : ℕ) (τ : ℝ) : Function.Periodic (excess N τ) 1 := by
  intro x
  unfold excess
  rw [z_per (wide N) x]
theorem excess_nn (N : ℕ) (τ t : ℝ) : 0 ≤ excess N τ t := D_exc_nonneg_5d _ _
theorem wd_cont (N : ℕ) (τ : ℝ) : Continuous (weightedD N τ) :=
  ((sig_cont N).norm.pow 2).mul (excess_cont N τ)
theorem wd_per (N : ℕ) (τ : ℝ) : Function.Periodic (weightedD N τ) 1 := by
  intro x
  unfold weightedD
  rw [sig_per N x, excess_per N τ x]
theorem wz_cont (N : ℕ) : Continuous (weightedZ N) :=
  ((sig_cont N).norm.pow 2).mul ((z_cont _).norm.pow 2)
theorem wz_per (N : ℕ) : Function.Periodic (weightedZ N) 1 := by
  intro x
  unfold weightedZ
  rw [sig_per N x, z_per (wide N) x]

theorem minor_meas (N : ℕ) : MeasurableSet (minor N) :=
  measurableSet_Ioo.diff
    ((Finset.measurableSet_biUnion _ fun _ _ => Finset.measurableSet_biUnion _ fun _ _ =>
      measurableSet_Icc).union
     (Finset.measurableSet_biUnion _ fun _ _ => Finset.measurableSet_biUnion _ fun _ _ =>
      measurableSet_Icc))

theorem minor_int (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (minor N) volume := by
  have hs : minor N ⊆ Set.Icc (-radius N 1) (1 - radius N 1) :=
    Set.sdiff_subset.trans Set.Ioo_subset_Icc_self
  exact hf.continuousOn.integrableOn_Icc.mono_set hs

theorem partition {N : ℕ} (hz : zeroFree) (hn : cutoff < N) {f : ℝ → ℝ}
    (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ t in (0:ℝ)..1, f t) = arcs centers (radius N) f +
      arcs (others N) (radius N) f + ∫ t in minor N, f t :=
  integral_zero_one_partition_5d (sec5P3BKit hz) (min_N hn) hf hp

theorem outer_pos {N : ℕ} (hz : zeroFree) (hn : cutoff < N) (f : ℝ → ℝ)
    (hf : Continuous f) (hp : Function.Periodic f 1) (hnn : ∀ t, 0 ≤ f t) :
    0 ≤ outer (radius N) f := by
  rw [outer,partition hz hn hf hp]
  have h : 0 ≤ ∫ t in minor N, f t := setIntegral_nonneg (minor_meas N) (fun t _ => hnn t)
  linarith only [h,arcs_nn (others N) _ (radius_nn N) hnn]

theorem minor_bound {N : ℕ} {τ B : ℝ} (hz : zeroFree) (hn : cutoff < N)
    (hTe : 865/1000 * Real.sqrt (N:ℝ) * Real.log (N:ℝ)^2 *
        (∫ t in (0:ℝ)..1, excess N τ t) ≤ B) :
    (∫ t in minor N, weightedD N τ t) ≤ B * (N:ℝ) := by
  let C := (865/1000:ℝ)*((N:ℝ)*Real.sqrt (N:ℝ)*Real.log (N:ℝ)^2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hd := excess_cont N τ
  have wd := wd_cont N τ
  have hp (t : ℝ) (ht : t ∈ minor N) : weightedD N τ t ≤ C * excess N τ t :=
    mul_le_mul_of_nonneg_right
      (Sec5P3BKit.minor_arc_S_N_sq_le (sec5P3BKit hz) hz (min_N hn) ht) (excess_nn _ _ _)
  have hu := setIntegral_mono_on (minor_int N wd) ((minor_int N hd).const_mul C)
    (minor_meas N) hp
  rw [integral_const_mul] at hu
  have hh : (∫ t in minor N, excess N τ t) ≤ ∫ t in (0:ℝ)..1, excess N τ t := by
    rw [partition hz hn hd (excess_per N τ)]
    exact le_add_of_nonneg_left (add_nonneg
      (arcs_nn centers _ (radius_nn N) (excess_nn N τ))
      (arcs_nn (others N) _ (radius_nn N) (excess_nn N τ)))
  refine (hu.trans (mul_le_mul_of_nonneg_left hh hC)).trans ?_
  unfold C
  linarith only [mul_le_mul_of_nonneg_right hTe (hpos hn).le]

end
end WeightedNine

-- Combine the radial majorant with the two outside estimates.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

open private D_exc_5d P_pow_5d Sec5P3BKit.norm_G_L_le_one sec5P3BKit M0_actual_bounds_5d from Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh

theorem radial_le (z : ℂ) :
    radial ‖z‖ ≤ ‖P_pow_5d 9 z‖ := by
  have h : (5*‖z‖-1)/4 ≤ ‖(z-(1/5:ℂ))/(4/5:ℂ)‖ := by
    have hb := norm_le_norm_sub_add z (1/5:ℂ)
    rw [norm_div]
    norm_num at hb ⊢
    linarith only [hb]
  have h9 := (show Odd 9 by decide).strictMono_pow.monotone h
  unfold radial P_pow_5d
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ ‖z‖^3)

theorem excess_lower (N : ℕ) (τ t : ℝ) :
    radial ‖Z (wide N) t‖ - τ * ‖Z (wide N) t‖^2 ≤ excess N τ t := by
  unfold excess D_exc_5d
  exact (sub_le_sub (radial_le _) le_rfl).trans (le_max_right _ _)

theorem point_bound {N : ℕ} (hz : zeroFree) (hn : cutoff < N) {τ c : ℝ}
    (hp : Across τ c) (hc : 1/20 ≤ c) (hg : -65/1000 ≤ c - 122/100*τ) (t : ℝ) :
    target N t ≤ c * weightedZ N t + 122/100 * weightedD N τ t +
      1/(width N:ℝ)^4 * ‖signal N t‖^2 := by
  have hL := min_width hn
  have hM := min_wide hn
  have he : ‖Z (wide N) t‖ ≤ 1 :=
    Sec5P3BKit.norm_G_L_le_one (sec5P3BKit hz) (by omega : 5 ≤ wide N) t
  have h := comparison (show (76:ℝ) ≤ width N by exact_mod_cast hL) (norm_nonneg _) he
    (r_nn (width N) t) (r_le (by omega) t) (shift_cost hL (width_cases hn) t)
    (excess_nn N τ t) (excess_lower N τ t) hp hc hg
  unfold target weightedZ weightedD
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖signal N t‖)]

theorem reduction {N : ℕ} {τ c A B E : ℝ} (hz : zeroFree) (hn : cutoff < N)
    (hev : Even N) (hp : Across τ c) (hc : 1/20 ≤ c)
    (hg : -65/1000 ≤ c - 122/100*τ)
    (hL2 : (∫ t in (0:ℝ)..1, weightedZ N t) ≤ A * (N:ℝ))
    (hM1 : arcs (others N) (radius N) (weightedD N τ) ≤ B * (N:ℝ))
    (hTe : 865/1000 * Real.sqrt (N:ℝ) * Real.log (N:ℝ)^2 *
        (∫ t in (0:ℝ)..1, excess N τ t) ≤ E)
    (hcost : 780/1000 + c*(A-8716/10000) + 122/100*(B+E) + 1/1000 ≤ 143/100) :
    (∫ t in (0:ℝ)..1, target N t) ≤ 143/100 * (N:ℝ) := by
  have hl : 8716/10000 * (N:ℝ) ≤ arcs centers (radius N) (weightedZ N) :=
    (M0_actual_bounds_5d (sec5P3BKit hz) hz (min_N hn) hev).2
  have hZ : outer (radius N) (weightedZ N) ≤ (A-8716/10000)*(N:ℝ) := by
    unfold outer
    linarith only [hL2,hl]
  have hD : outer (radius N) (weightedD N τ) ≤ (B+E)*(N:ℝ) := by
    rw [outer,partition hz hn (wd_cont N τ) (wd_per N τ)]
    linarith only [hM1,minor_bound hz hn hTe]
  exact outer_budget hn (radius_nn N) (outer_pos hz hn) (by linarith only [hc] : 0 ≤ c)
    (wz_cont N) (wd_cont N τ) (wz_per N) (wd_per N τ) (sig_per N) (major_bound hz hn)
    hZ hD (point_bound hz hn hp hc hg) hcost

end
end WeightedNine

-- Close all three regimes for the actual tapered width.
namespace WeightedNine
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate

open private sec5P3BKit sec6Kit Sec5P3BKit.major_arc_err_L2_M1_le
  M1_actual_D_exc_of_amgm_5d M1_model_D_exc_R1_5d M1_model_D_exc_R2_5d M1_model_D_exc_R3_5d
  Sec5P3BKit.sec4_L2_regime1 Sec5P3BKit.sec4_L2_regime2 Sec5P3BKit.sec4_L2_regime3
  sec6_R1 sec6_R2 sec6_R3 from Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh

set_option maxHeartbeats 1000000 in
theorem assemble {N : ℕ} (hz : zeroFree) (hn : cutoff < N) (hev : Even N) :
    (∫ t in (0:ℝ)..1, target N t) ≤ 143/100 * (N:ℝ) := by
  have hN := min_N hn
  have h71 : 71 ≤ wide N := by have := min_wide hn;omega
  let K := sec5P3BKit hz
  have hE := Sec5P3BKit.major_arc_err_L2_M1_le K hz hN
  by_cases h80 : wide N ≤ 80
  · have hm := M1_actual_D_exc_of_amgm_5d K hN (τ₀:=13/100) (c:=22/1000)
      (by norm_num) (by norm_num) (M1_model_D_exc_R1_5d K hN h80)
      (hE.1 (show wide N ≤ 120 by omega))
    have hM1 : arcs (others N) (radius N) (weightedD N (13/100)) ≤ 1217/10000 * (N:ℝ) := by
      apply hm.trans
      linarith only [hpos hn]
    exact reduction (A:=470/100) (E:=92/1000) hz hn hev first (by norm_num) (by norm_num)
      (Sec5P3BKit.sec4_L2_regime1 K hN h71 h80) hM1
      (sec6_R1 sec6Kit hN h71) (by norm_num)
  have h81 : 81 ≤ wide N := by omega
  by_cases h120 : wide N ≤ 120
  · have hm := M1_actual_D_exc_of_amgm_5d K hN (τ₀:=11/100) (c:=20/1000)
      (by norm_num) (by norm_num) (M1_model_D_exc_R2_5d K hN h81 h120)
      (hE.1 h120)
    have hM1 : arcs (others N) (radius N) (weightedD N (11/100)) ≤ 1606/10000 * (N:ℝ) := by
      apply hm.trans
      linarith only [hpos hn]
    exact reduction (A:=501/100) (E:=95/1000) hz hn hev second (by norm_num) (by norm_num)
      (Sec5P3BKit.sec4_L2_regime2 K hN h81 h120) hM1
      (sec6_R2 sec6Kit hN h81) (by norm_num)
  have h121 : 121 ≤ wide N := by omega
  have hm := M1_actual_D_exc_of_amgm_5d K hN (τ₀:=8/100) (c:=18/10000)
    (by norm_num) (by norm_num) (M1_model_D_exc_R3_5d K hN h121) (hE.2 h121)
  have hM1 : arcs (others N) (radius N) (weightedD N (8/100)) ≤ 2936/10000 * (N:ℝ) := by
    apply hm.trans
    linarith only [hpos hn]
  exact reduction (A:=569/100) (E:=25/1000) hz hn hev third (by norm_num) (by norm_num)
    (Sec5P3BKit.sec4_L2_regime3 K hN h121) hM1
    (sec6_R3 sec6Kit hN h121) (by norm_num)

end
end WeightedNine

-- Supply the zero-free half-plane and instantiate the frozen statement.
theorem WeightedNine.source_bound : WeightedNine.zeroFree := by
  intro q q0 χ s hs hp
  by_cases h : s.re < 1
  · intro hzero
    have half := LFunction_eq_zero_re q χ s (by linarith) h hzero
    linarith
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hp (le_of_not_gt h)

theorem Conjectures.Goldbach.PortLinnikWeightedNineShiftSecondMoment : (by
  classical
  exact
    let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let cutoff : ℕ := 1208925207928610747318272
    ∀ N : ℕ, cutoff < N → Even N →
      let L := Nat.log 2 (N / 8)
      let energy : ℝ := 3 * (N : ℝ) / 8
      let primes := (Finset.range (N + 1)).filter Nat.Prime
      let T : ℝ → ℂ := fun α =>
        ∑ p ∈ primes,
          (((Real.log (p : ℝ) * Real.sin (Real.pi * (p : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            e ((p : ℝ) * α))
      let G : ℝ → ℂ := fun α =>
        ∑ j ∈ Finset.Icc 1 L, e (((2 : ℕ) ^ j : ℕ) * α)
      let ε : ℝ :=
        (2 * Real.pi ^ 2 / 3) * (3 / (16 * (L : ℝ)) + 9 / (2 * (L : ℝ) ^ 2)) +
          2 * Real.log (N : ℝ) ^ 2 / (Real.pi * Real.sqrt (N : ℝ))
      (∫ α in (0 : ℝ)..1, ‖T α * G α ^ 9‖ ^ 2) / (2 * energy * (L : ℝ) ^ 18) <
        2 * (1 - ε) ^ 2) := by
  intro e cutoff N hn hev
  have h := WeightedNine.finish hn (WeightedNine.assemble WeightedNine.source_bound hn hev)
  simp only [WeightedNine.prime_form, WeightedNine.g_form] at h
  exact h
