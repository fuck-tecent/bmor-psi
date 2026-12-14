import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Pack
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Scale

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


variable {z : Params} {H q h a T b k k' : ℕ} {A C : ℝ} {f g : ℕ → ℂ}

def fees (C A : ℝ) (k k' : ℕ) := cost C A (allowance C k) (allowance C k')

lemma Pack.pair (r : Pack z H q h A) (hf : Raw f) (hg : Raw g) (hq : 1 ≤ q)
    (hc : 1 ≤ C) (hm : Mertens C) (hb : Big z C) (hA : 1 ≤ A)
    (hs : Real.exp (z.L/2) ≤ budget z T q)
    {u : Finset ℕ × Finset ℕ} (hu : u ∈ pairs z H k k') (a b : ℕ) :
    (∑ n ∈ ap a T q b, value z A f g h n u) ≤
      2 * fees C A k k' * (1+z.U)^6 * total z T q f g + budget z T q := by
  obtain ⟨hu1,hu2⟩ := mem_product.mp hu
  have hw := hb.sieve hm hq (r.good hf hg u.1 u.2) a T b
  have hl := r.fit.hl.trans r.fit.lH
  have hd := density_bound hb hm hA hf hg
    (sets_mass hc hm r.fit.e hl hu1) (sets_mass hc hm r.fit.e hl hu2)
  refine hw.trans (add_le_add ?_ hs)
  refine (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 2*((T:ℝ)/q))).trans_eq ?_
  rw [total,fees]
  ring

lemma Pack.rest (r : Pack z H q h A) (hf : Raw f) (hg : Raw g) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (ha : 1 ≤ a) (hend : a+T+h ≤ H) (hq : 1 ≤ q)
    (hc : 1 ≤ C) (hm : Mertens C) (hb : Big z C) (hA : 1 ≤ A)
    (ht : (H:ℝ)/z.L^A ≤ budget z T q) (hs : Real.exp (z.L/2) ≤ budget z T q) :
    ‖∑ n ∈ remnant z a T q b h H k k' f g, f n * g (n+h)‖ ≤
      4 * budget z T q + ((pairs z H k k').card:ℝ) *
        (2 * fees C A k k' * (1+z.U)^6 * total z T q f g + budget z T q) := by
  apply (r.sum hf hg hk hk' ha hend hA hb).trans
  refine add_le_add ?_ ?_
  · simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  exact (sum_le_sum (fun _ hu => r.pair hf hg hq hc hm hb hA hs hu a b)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

lemma pairs_bound (r : Fit z H) (k k' : ℕ) :
    ((pairs z H k k').card:ℝ) ≤ choices k * choices k' * (1+z.U)^(3*k+3*k') := by
  rw [pairs,card_product,Nat.cast_mul,pow_add,mul_mul_mul_comm]
  have hp : 0 ≤ z.U := Real.log_nonneg r.hl
  have hp' := Real.log_nonneg r.hl
  exact mul_le_mul (sets_card r.e r.e1 r.hl r.lH r.uH k)
    (sets_card r.e r.e1 r.hl r.lH r.uH k') (by positivity)
    (by unfold choices; positivity)

def factor (C A : ℝ) (k k' : ℕ) :=
  8 * Real.exp (2*C) + choices k * choices k' * (2 * fees C A k k' + Real.exp (2*C))
def degree (k k' : ℕ) := 3*k+3*k'+6

lemma factor_pos (C A : ℝ) (k k' : ℕ) : 0 < factor C A k k' := by
  unfold factor choices fees cost
  positivity

lemma finish (r : Fit z H) (hb : Big z C) (hm : Mertens C)
    (hf : Raw f) (hg : Raw g) (T q k k' : ℕ) (A : ℝ) :
    4 * budget z T q + (4 * budget z T q + ((pairs z H k k').card:ℝ) *
        (2 * fees C A k k' * (1+z.U)^6 * total z T q f g + budget z T q)) ≤
      factor C A k k' * (1+z.U)^(degree k k') * total z T q f g := by
  let M := total z T q f g
  let B := budget z T q
  let U := 1+z.U
  let E := Real.exp (2*C)
  let F := fees C A k k'
  let P := choices k * choices k'
  let j := 3*k+3*k'
  have hm0 : 0 ≤ M := total_nn ..
  have he : 0 < E := Real.exp_pos _
  have hu : 1 ≤ U := le_add_of_nonneg_right hb.up.le
  have hu' := zero_lt_one.trans_le hu
  have hf' : 0 < F := Real.exp_pos _
  have hd : B ≤ E*M := budget_le hb hm hf hg _ _
  have hd' (d : ℕ) : B ≤ E*U^d*M := by
    rw [mul_right_comm]
    exact hd.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu))
  have h1 : 2*F*U^6*M+B ≤ (2*F+E)*U^6*M := by
    rw [add_mul,add_mul]
    exact add_le_add le_rfl (hd' 6)
  have h2 := mul_le_mul (pairs_bound r k k') h1
    (show 0 ≤ 2*F*U^6*M+B by unfold B budget; positivity)
    (show 0 ≤ P * U^j by unfold P choices; positivity)
  change 4*B + (4*B + _ * (2*F*U^6*M+B)) ≤ (8*E+P*(2*F+E))*U^(j+6)*M
  rw [pow_add]
  have h3 := hd' (j+6)
  rw [pow_add] at h3
  change _ ≤ P*U^j*((2*F+E)*U^6*M) at h2
  linarith only [h2,h3]
end Ogp.Amp
