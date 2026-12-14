import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APBiasAtom

/-! A small discrepancy for each product containing at least one low projection. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter
namespace Bias


variable {M T z n m q w : ℕ} {B C : ℝ} {a : ℤ} {f g u v : ℕ → ℝ}

private theorem diff_linear (hM : 0 < M) (hT : 0 < T)
    (h : ∀ {M T : ℕ}, 0 < M → 0 < T → ∀ {B : ℝ} {f : ℕ → ℝ},
      Price T B f → ‖center M T f‖ ≤ B*C)
    (hf : Single T f) (hg : Single T g) (hu : Price T B u)
    (hv : Price T B v) (hb : 0 ≤ B) :
    ‖center M T (fun l => (f l-u l)*(g l-v l)) - center M T (fun l => f l*g l)‖ ≤
      B*C + B*C + (B*B)*C := by
  let U := fun l => f l * v l
  let V := fun l => u l * g l
  let W := fun l => u l * v l
  have hU : Price T B U := by simpa only [one_mul] using hf.price.mul hv hb
  have hV : Price T B V := by simpa only [mul_one] using hu.mul hg.price zero_le_one
  have hW : Price T (B*B) W := hu.mul hv hb
  have he : (fun l => (f l-u l)*(g l-v l)) - (fun l => f l*g l) = -(U+V)+W := by
    funext l
    simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,U,V,W]
    ring
  change ‖form M T _ - form M T _‖ ≤ _
  rw [← map_sub,he,map_add,map_neg,map_add]
  refine (norm_add_le ..).trans (add_le_add ?_ (h hM hT hW))
  rw [norm_neg]
  exact (norm_add_le ..).trans (add_le_add (h hM hT hU) (h hM hT hV))

variable {x Q : ℕ}

private theorem normalized {R V U H : ℝ} (hR : 0 < R) (hV : 0 < V)
    (hU : 0 ≤ U) (hh : H ≤ U^10000) (hv : V ≤ U*R) :
    U * (U * (H/R*U)) ≤ U^10004 / V := by
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh hR.le) hU) hU) hU) ?_
  rw [le_div_iff₀ hV]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
  field_simp

private theorem low_norm (a : ℤ) (hx : 2 ≤ x) (hr : Near x Q) (hq : q ∈ Icc Q (2*Q))
    (hd : q ∣ T) (hn : n.Coprime q) (hτ : ∀ k : ℕ, k ≤ x^10 → (k.divisors.card:ℝ) ≤ L x)
    (hφ : ∀ k : ℕ, k ≤ x^10 → (k:ℝ) ≤ L x * k.totient) :
    Price T (L x^10004 / Q) (fun l => low (Z x) a q (l*n)) := by
  obtain ⟨hQ,hxQ⟩ := hr.bounds hx
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
  have hp : 0 < q := hQ.trans h₁
  have hl : 0 ≤ L x := zero_le_one.trans (one_le_L (by omega))
  refine (low_cost a hp hd hn (hτ _ (h₂.trans hxQ))).mono ?_
  exact normalized (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp))
    (Nat.cast_pos.mpr hQ) hl (Nat.floor_le (by positivity))
    ((Nat.cast_le.mpr h₁).trans (hφ _ (h₂.trans hxQ)))

private theorem scalar {U R C : ℝ} (hU : 100 ≤ U) (hR : 1 ≤ R) (hc : 0 ≤ C)
    (hC : C ≤ U) :
    U^10004/R*C + U^10004/R*C + (U^10004/R*(U^10004/R))*C ≤ U^20010/R := by
  have h1 : 1 ≤ U := by linarith
  have hu := zero_lt_one.trans_le h1
  have hr := zero_lt_one.trans_le hR
  have h2 : 1 ≤ U^10004 := one_le_pow₀ h1
  have hb : 0 ≤ U^10004/R := by positivity
  have ha : U^10004/R*C ≤ U^10004/R*U^10004*U :=
    mul_le_mul (le_mul_of_one_le_right hb h2) hC hc (by positivity)
  have hd : (U^10004/R*(U^10004/R))*C ≤ U^10004/R*U^10004*U :=
    mul_le_mul (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hR) hb)
      hC hc (by positivity)
  refine (add_le_add (add_le_add ha ha) hd).trans ?_
  calc
    _ = 3 * (U^20009/R) := by ring
    _ ≤ U * (U^20009/R) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

def corr (M z : ℕ) (a : ℤ) (n m q w : ℕ) : ℂ :=
  center M (q.lcm w) (fun l => ker z a q (l*n) * ker z a w (l*m))

theorem diff_bound : ∀ᶠ x : ℕ in atTop, ∀ {M Q q w n m : ℕ} {a : ℤ},
    2 ≤ x → 0 < M → Near x Q → q ∈ Icc Q (2*Q) → w ∈ Icc Q (2*Q) →
    n.Coprime q → m.Coprime w →
    ‖corr M (Z x) a n m q w - cross M a n m q w‖ ≤ L x^20010 / Q := by
  obtain ⟨C,hc,hb⟩ := price_bound
  filter_upwards [tau_small,phi_small,tendsto_L.eventually (eventually_ge_atTop C),
    tendsto_L.eventually (eventually_ge_atTop 100)] with x hτ hφ hC hU
  intro M Q q w n m a hx hM hr hq hw hn hm
  have hp := (hr.bounds hx).1
  have h₁ := hp.trans (mem_Icc.mp hq).1
  have h₂ := hp.trans (mem_Icc.mp hw).1
  have dq := Nat.dvd_lcm_left q w
  have dw := Nat.dvd_lcm_right q w
  have hl : 0 ≤ L x := hc.trans hC
  exact (diff_linear hM (Nat.lcm_pos h₁ h₂) hb
    (Single.hits a h₁ dq hn) (Single.hits a h₂ dw hm)
    (low_norm a hx hr hq dq hn hτ hφ) (low_norm a hx hr hw dw hm hτ hφ)
    (by positivity)).trans (scalar hU (by exact_mod_cast hp) hc hC)

end Bias

end TDAP.Complete
end
