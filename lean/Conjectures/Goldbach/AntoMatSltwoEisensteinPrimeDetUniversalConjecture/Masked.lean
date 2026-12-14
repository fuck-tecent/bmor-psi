import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Pair
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Kernel
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Local

/-!
# Restriction of both prime sums to residue classes

The sum of the finite Fourier product vanishes if the prescribed
quadratic difference has no representation by two primes.
-/
open NumberField CMGold Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {f : Profile} {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {z : O}

def mask (m : ℕ) (A : O) (c : ℤ) (X : ℕ) (t : Fr K) :=
  ∑ s ∈ tors K m, pSum c X (t+s) * wave s (-A)

def masked (m : ℕ) (A : O) (c : ℤ) (X : ℕ) (x : O) : ℂ :=
  ((pwt x * bump c X x : ℝ):ℂ) * ∑ s ∈ tors K m, wave s (x-A)

def integrand (f : Profile) (c : ℤ) (X Y : ℕ) (t : Fr K) :=
  mask f.m f.A c X t * star (mask f.m f.B c X t) * star (quad f X Y t)

lemma mask_eq (m : ℕ) (A : O) (c : ℤ) (X : ℕ) (t : Fr K) :
    mask m A c X t = series (masked m A c X) c X t := by
  simp only [mask,pSum,expSum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [masked,mul_sum,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [wave_add_left,sub_eq_add_neg,wave_add]
  ring

lemma masked_support (hm : 0 < m) {A x : O} (h : masked m A c X x ≠ 0) :
    Prime x ∧ (m:O) ∣ x-A := by
  constructor
  · by_contra hn
    exact h (by simp [masked,pwt,hn])
  · by_contra hn
    obtain ⟨u,hu,h₁⟩ := Local.wave_sep hm hn
    have h₂ := sum_tors_add hu (fun s => wave s (x-A))
    simp only [wave_add_left, ← sum_mul] at h₂
    have h₃ := (mul_eq_zero.mp (show (∑ s ∈ tors K m, wave s (x-A)) *
        (wave u (x-A)-1) = 0 by rw [mul_sub,h₂,mul_one,sub_self])).resolve_right
          (sub_ne_zero.mpr h₁)
    exact h (by rw [masked,h₃,mul_zero])

lemma pair_vanish (hm : 0 < f.m) (hx : 0 < X) (hp : 10*X ≤ P) (hz : ht z ≤ X)
    (hc : ∃ t : O, z = f.val t) (hn : ¬f.Soluble) (c : ℤ) :
    (∑ t ∈ tors K P, mask f.m f.A c X t * star (mask f.m f.B c X t) * star (wave t z)) = 0 := by
  have hg : ∀ y ∉ box K c X, masked f.m f.B c X y = 0 := fun y hy => by
    simp [masked]
    exact Or.inl (Or.inr (bump_eq_zero_of_notMem_box (K:=K) (x:=y) hx hy))
  simp only [mask_eq]
  rw [pair_grid hx hp hz _ _ hg]
  suffices (∑ x ∈ box K c X, masked f.m f.A c X x * star (masked f.m f.B c X (x-z))) = 0
    by rw [this,mul_zero]
  apply sum_eq_zero
  intro x _
  by_cases h₁ : masked f.m f.A c X x = 0
  · rw [h₁,zero_mul]
  by_cases h₂ : masked f.m f.B c X (x-z) = 0
  · rw [h₂,star_zero,mul_zero]
  obtain ⟨t,ht⟩ := hc
  obtain ⟨h₃,h₄⟩ := masked_support hm h₁
  exact (hn ⟨x,x-z,t,h₃,(masked_support hm h₂).1,h₄,by rw [sub_sub_cancel,ht]⟩).elim

theorem soluble_of_pos (hm : 0 < f.m) (hx : 0 < X) (hp : 10*X ≤ P)
    (hz : ∀ a ∈ square Y, ht (shift f a) ≤ X)
    (he : 0 < (∑ t ∈ tors K P, integrand f c X Y t).re) : f.Soluble := by
  by_contra hn
  have hv : (∑ t ∈ tors K P, integrand f c X Y t) = 0 := by
    simp only [integrand,quad,star_div₀,star_sum,star_natCast,← mul_div_assoc,mul_sum]
    rw [← sum_div,sum_comm]
    refine (congrArg (· / (#(square Y) : ℂ)) ?_).trans (zero_div _)
    apply sum_eq_zero
    intro a ha
    have hh := pair_vanish hm hx hp (hz a ha) ⟨a.1+a.2,rfl⟩ hn c
    refine Eq.trans ?_ ((congrArg (fun w => star (smooth X a : ℂ) * w) hh).trans (mul_zero _))
    rw [mul_sum]
    apply sum_congr rfl
    intro t _
    rw [star_mul]
    ring
  rw [hv,Complex.zero_re] at he
  exact lt_irrefl _ he

end SLEis
end
