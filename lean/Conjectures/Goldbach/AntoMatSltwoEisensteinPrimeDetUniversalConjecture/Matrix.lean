import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Field
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMQCharBasic
import Conjectures.Goldbach.EisensteinTwoInert

/-!
# Reduction to equal upper off-diagonal entries

Transvection preserves the quadratic form Z²+UV. Over the field of
four elements squaring is bijective. This makes an off-diagonal entry
divisible by 2, with nonvanishing arranged over the original ring.
-/
open NumberField CMGold
noncomputable section
namespace SLEis

lemma two_prime : Prime (2:O) := by
  have hh : Prime (2:R) := by
    rw [show (2:R) = (⟨2,0⟩:R) by decide]
    exact Conjectures.Goldbach.EisensteinTwoInert.1
  simpa only [map_ofNat] using ((MulEquiv.prime_iff intEquiv).mpr hh)

lemma find_twist {u : O} (hu : ¬ (2:O) ∣ u) (v : O) :
    ∃ k, (2:O) ∣ v-u*k^2 := by
  have hn : (2:O) ≠ 0 := two_prime.ne_zero
  let π := qModMk (2:O)
  have : (spanI (2:O)).IsPrime := (Ideal.span_singleton_prime hn).mpr two_prime
  have hh := finite_qMod hn
  have hz : π (2:O) = 0 := qModMk_eq_zero_iff.mpr dvd_rfl
  have hi : Function.Injective (fun x : QMod (2:O) => π u*x^2) := by
    intro x y he
    have hy : π u ≠ 0 := fun hh => hu (qModMk_eq_zero_iff.mp hh)
    have hs : x^2 = y^2 := mul_left_cancel₀ hy he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact h
    · have h₀ : y+y = 0 := by rw [← two_mul,← map_ofNat π,hz,zero_mul]
      exact h.trans (neg_eq_of_add_eq_zero_left h₀)
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi (π v)
  obtain ⟨k,rfl⟩ := qModMk_surjective (2:O) x
  refine ⟨k,qModMk_eq_zero_iff.mp ?_⟩
  rw [map_sub,map_mul,map_pow]
  exact sub_eq_zero.mpr hx.symm

def splitDet (z u v : O) :=
  ∃ z₁ u₁ v₁ z₂ u₂ v₂ : O,
    Prime (z₁^2+u₁*v₁) ∧ Prime (z₂^2+u₂*v₂) ∧
      z₁+z₂=z ∧ u₁+u₂=u ∧ v₁+v₂=v

lemma transpose {z u v : O} (h : splitDet z u v) : splitDet z v u := by
  obtain ⟨x,y,r,x',y',r',h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨x,r,y,x',r',y',by rwa [mul_comm r],by rwa [mul_comm r'],h₃,h₅,h₄⟩

def shear (z u v k : O) := v+2*z*k-u*k^2

lemma lift_shear {z u v k : O} (h : splitDet (z-k*u) u (shear z u v k)) :
    splitDet z u v := by
  obtain ⟨x,y,r,x',y',r',h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨x+k*y,y,shear x y r (-k),x'+k*y',y',shear x' y' r' (-k),?_,?_,?_,h₄,?_⟩
  · convert h₁ using 1
    unfold shear
    ring
  · convert h₂ using 1
    unfold shear
    ring
  · linear_combination h₃ + k*h₄
  · unfold shear at *
    linear_combination h₅ - 2*k*h₃ - k^2*h₄

lemma even_ne_zero {u : O} (hu : ¬ (2:O) ∣ u) (z v : O) :
    ∃ k, (2:O) ∣ shear z u v k ∧ shear z u v k ≠ 0 := by
  obtain ⟨r,q,hq⟩ := find_twist hu v
  have he (t : O) : (2:O) ∣ shear z u v (r+2*t) := by
    refine ⟨q+z*(r+2*t)-2*u*t*(r+t),?_⟩
    unfold shear
    linear_combination hq
  by_contra! h
  have h₁ := h _ (he 0)
  have h₂ := h _ (he 1)
  have h₃ := h _ (he 2)
  unfold shear at h₁ h₂ h₃
  have h₄ : 8*u = 0 := by linear_combination -h₁ + 2*h₂ - h₃
  exact hu (by rw [(mul_eq_zero.mp h₄).resolve_left (by norm_num)]; exact dvd_zero _)

theorem reduce_split (h : ∀ z a v : O, a ≠ 0 → splitDet z (2*a) v) (z u v : O) :
    splitDet z u v := by
  have twist (x y r : O) (hy : ¬ (2:O) ∣ y) : splitDet x y r := by
    obtain ⟨k,⟨a,ha⟩,hn⟩ := even_ne_zero hy x r
    apply lift_shear (k:=k)
    apply transpose
    rw [ha]
    exact h _ _ _ (by intro he; simp [he] at ha; contradiction)
  by_cases hu : (2:O) ∣ u
  case neg => exact twist z u v hu
  by_cases hv : (2:O) ∣ v
  case neg => exact transpose (twist z v u hv)
  by_cases hu₀ : u = 0
  case neg =>
    obtain ⟨a,rfl⟩ := hu
    exact h _ _ _ (right_ne_zero_of_mul hu₀)
  by_cases hv₀ : v = 0
  case neg =>
    obtain ⟨a,rfl⟩ := hv
    exact transpose (h _ _ _ (right_ne_zero_of_mul hv₀))
  subst u v
  by_cases hz : z = 0
  · subst z
    exact ⟨0,1,2,0,-1,-2,by simpa using two_prime,by simpa using two_prime,by ring,by ring,by ring⟩
  apply lift_shear (k:=1)
  apply transpose
  simpa [shear] using h z z 0 hz

end SLEis
end
