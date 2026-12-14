import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Packets

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Bessel.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Residues
variable {X Y : Type*} {A : Finset X} {w : X → ℝ} {x : X → R} {U : Finset (Finset Idl)}
    {T H ε Z : ℝ} {n k d : ℕ} {c : ℤ}

structure Block (U : Finset (Finset Idl)) (T : ℝ) : Prop where
  primes : ∀ s ∈ U, Primes s
  high : ∀ s ∈ U, mass (md s) ≤ T

def Fits (U : Finset (Finset Idl)) (A : Finset X) (x : X → R) :=
  ∀ s ∈ U, ∀ i ∈ A, Good s (x i)

def Bound (A : Finset X) (w : X → ℝ) (x : X → R) (c : ℤ) (d : ℕ) (Z : ℝ) :=
  ∀ f : R → ℝ, (∑ i ∈ A, w i * f (x i))^2 ≤ Z * ∑ a ∈ box c d, (f a)^2

theorem bound_of_fibres (hw : ∀ i ∈ A, 0 ≤ w i) (hx : ∀ i ∈ A, x i ∈ box c d)
    (hb : ∀ a ∈ box c d, (∑ i ∈ A with x i = a, w i) ≤ Z) :
    Bound A w x c d ((∑ i ∈ A, w i)*Z) := by
  intro f
  have he := sum_sq_le_sum_mul_sum_of_sq_le_mul A (r:=fun i => w i * f (x i))
    hw (g:=fun i => w i * f (x i)^2) (fun i h => mul_nonneg (hw i h) (sq_nonneg _))
    (fun i _ => by apply le_of_eq;ring)
  refine he.trans ?_
  rw [mul_assoc,Finset.mul_sum _ _ Z]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg hw)
  calc
    _ = ∑ a ∈ box c d, (∑ i ∈ A with x i = a, w i) * f a^2 := by
       simp only [sum_filter,Finset.sum_mul,ite_mul,zero_mul]
       rw [sum_comm]
       exact sum_congr rfl fun i hi => by simp [hx i hi]
    _ ≤ _ := sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hb a ha) (sq_nonneg _)

theorem md_union (s t : Finset Idl) : md (s ∪ t) ∣ md s * md t :=
  ⟨md (s ∩ t), (prod_union_inter (f:=id) (s₁:=s) (s₂:=t)).symm⟩

theorem mass_ge_one {I : Idl} (hi : I ≠ 0) : 1 ≤ mass I := by
  unfold mass
  exact_mod_cast norm_pos hi

theorem Block.orthogonal (hu : Block U T) (hx : Fits U A x) (w : X → ℝ) :
    Orthogonal U (packet A w x) (energy A w x) T := by
  constructor
  · intro s hs
    have hp := hu.primes s hs
    refine ⟨_,hp.nz,?_,packet_based A w x s,packet_square _ _ hp (hx s hs)⟩
    have ha := mass_ge_one hp.nz
    refine le_trans (b:=mass (md s)) ?_ (hu.high s hs)
    exact Real.sqrt_le_iff.mpr ⟨(mass_pos hp.nz).le, by nlinarith⟩
  · intro s hs t ht h
    have hp := hu.primes s hs
    have hq := hu.primes t ht
    refine ⟨_,(hp.union hq).nz,?_,(packet_based A w x s).lift (md_mono subset_union_left),
      (packet_based A w x t).lift (md_mono subset_union_right),packet_cross _ _ _ hp hq h⟩
    have h₁ := mass_pos hp.nz
    have h₂ := mass_pos hq.nz
    have hT := h₁.trans_le (hu.high s hs)
    apply Real.sqrt_le_iff.mpr
    refine ⟨hT.le,(mass_le (md_union s t) (mul_ne_zero hp.nz hq.nz)).trans ?_⟩
    rw [mass_mul,sq]
    exact mul_le_mul (hu.high s hs) (hu.high t ht) h₂.le hT.le

theorem bessel (hu : Block U T) (hx : Fits U A x)
    (hb : Bound A w x c d Z) (hz : 0 ≤ Z)
    (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ 1) (hT : 252 * T ≤ ε * n)
    (hc : ε^(k+1) * U.card ≤ 1) :
    (∑ s ∈ U, energy A w x s) ≤ 4 * Z * ((d:ℝ) + ((k:ℝ)+1)*n)^2 := by
  have h := hu.orthogonal hx w
  have ha := hb fun a => ∑ s ∈ U, packet A w x s a
  simp only [Finset.mul_sum] at ha
  rw [sum_comm (s:=A) (t:=U)] at ha
  by_cases hpos : 0 < ∑ s ∈ U, energy A w x s
  · apply le_of_mul_le_mul_right _ hpos
    rw [← sq]
    have hb₁ : (∑ s ∈ U, energy A w x s)^2 ≤ Z * ∑ a ∈ box c d, (∑ s ∈ U, packet A w x s a)^2 := by
      simpa only [energy,Finset.mul_sum] using ha
    refine (hb₁.trans (mul_le_mul_of_nonneg_left (h.large_sieve hn he he' hT hc c d) hz)).trans_eq ?_
    ring
  · exact (le_of_not_gt hpos).trans (by positivity)

end Residues
end Disc47
