import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpanData
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Packed

namespace AquilaSpline
namespace KernelCert

def spanEnvelope (z : ℤ × ℤ) : ℤ := |z.2| *(1+|z.1|)^5

theorem span_list_bound (L : List (ℤ × ℤ)) {a : ℕ} (ha : a ≤ 5) {f : ℤ → ℤ}
    (hf : ∀ d, |f d| ≤ 2^128) :
    |(L.map (fun z ↦ z.2*(z.1^a*f z.1))).sum| ≤ (L.map spanEnvelope).sum*2^128 := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    apply (abs_add_le _ _).trans (add_le_add _ ih)
    rw [abs_mul,abs_mul,abs_pow,spanEnvelope,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 := pow_le_pow_left₀ (abs_nonneg z.1) (show |z.1| ≤ 1+|z.1| by omega) a
    have h2 := pow_le_pow_right₀ (show 1 ≤ 1+|z.1| by linarith [abs_nonneg z.1]) ha
    exact mul_le_mul (h1.trans h2) (hf _) (abs_nonneg _) (by positivity)

theorem span_column_bound {a : ℕ} {f : ℤ → ℤ} (ha : a ≤ 5) (hf : ∀ d, |f d| ≤ 2^128) :
    2*|spanSum (fun d ↦ d^a*f d)| ≤ (2:ℤ)^256-2 := by
  have hn := span_list_bound spanPairs ha hf
  exact (mul_le_mul_of_nonneg_left hn (by decide : (0:ℤ)≤2)).trans (by decide +kernel)

theorem pack_span_list (B : ℤ) (n : ℕ) (L : List (ℤ × ℤ)) (g : ℤ → ℕ → ℤ) :
    Packed.pack B n (fun j ↦ (L.map (fun z ↦ z.2*g z.1 j)).sum) =
      (L.map (fun z ↦ z.2*Packed.pack B n (g z.1))).sum := by
  induction L with
  | nil => simp [Packed.pack]
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,Packed.pack_add,Packed.pack_mul,ih]

theorem pack_span (B : ℤ) (n : ℕ) (g : ℤ → ℕ → ℤ) :
    Packed.pack B n (fun j ↦ spanSum (fun d ↦ g d j)) = spanSum (fun d ↦ Packed.pack B n (g d)) :=
  pack_span_list B n spanPairs g

end KernelCert
end AquilaSpline
