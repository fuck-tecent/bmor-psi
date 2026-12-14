import Mathlib
import Conjectures.Goldbach.Ms05NonbacktrackingResolventSpectralTransfer.Lift

namespace Sesame7.Bass
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Matrix

variable {N D : ℕ}

lemma near (x y : V N) (h : q (x-y) ≤ q y / 4) : ip x y ≤ 2*q x := by
  have h2 := q_nonneg ((((2:ℝ):ℂ) • x)-y)
  rw [q_sub,q_scale,scale_ip] at h2
  rw [q_sub] at h
  linarith

lemma block {A : M N} {u : ℝ} (h : half A u) (ha : A.IsHermitian) (w : V N) :
    u * ip w (A *ᵥ w) ≤ ip w (L A u *ᵥ w) + 2*u^2*q (A *ᵥ w) := by
  let x := (u:ℂ) • (A *ᵥ w)
  let y := L A u *ᵥ w
  have hxy : x-y = (u:ℂ) • (A *ᵥ y) := by
    change (u:ℂ) • (A *ᵥ w) - L A u *ᵥ w = _
    rw [L_eq h,← smul_sub,← mulVec_sub]
    unfold y
    rw [L,sub_mulVec,one_mulVec]
  have d := h y
  rw [← hxy] at d
  have e : ip w x - ip w y = ip x y := by
    rw [← ip_sub,hxy,ip_scale,symmA ha]
    exact (scale_ip _ _ _).symm
  have lo := near x y d
  unfold x y at e lo
  rw [ip_scale] at e
  rw [q_scale] at lo
  linarith only [lo,e]

lemma side {m u : ℝ} {A : Fin D → M N} (hm : 0 < m) (hu : |u| ≤ 1/(2*m))
    (hh : ∀ i, (A i).IsHermitian) (ha : ∀ i x, q (A i *ᵥ x) ≤ m^2 * q x)
    (w : V N) (hw : ∑ i, q (A i *ᵥ w) ≤ m^2 * q w) (hP : (P A u).PosSemidef) :
    u * ip w ((∑ i, A i) *ᵥ w) ≤ 3/2 * q w := by
  have h : 0 ≤ ip w (P A u *ᵥ w) := hP.re_dotProduct_nonneg w
  rw [P,sub_mulVec,one_mulVec,sum_mulVec,ip_sub,ip_sum] at h
  change 0 ≤ q w - _ at h
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    block (half_of_bound hm hu (ha i)) (hh i) w)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at le
  rw [sum_mulVec,ip_sum]
  linarith only [le,h,mul_le_mul_of_nonneg_left hw (sq_nonneg u),
    mul_le_mul_of_nonneg_right (halfBound hm hu) (q_nonneg w)]

theorem transfer {m : ℝ} {A : Fin D → M N} {E : M N} (hm : 0 < m)
    (hh : ∀ i, (A i).IsHermitian) (he : E.IsHermitian) (hee : E*E=E)
    (ha : ∀ i x, q (A i *ᵥ x) ≤ m^2 * q x)
    (hs : ∀ x, E *ᵥ x = x → ∑ i, q (A i *ᵥ x) ≤ m^2 * q x)
    (hnb : ∀ (t : ℝ) (z : Fin D × Fin N → ℂ),
      |t| ≤ 1 / (2*m) → (t:ℂ) • (NB A *ᵥ z) = z → z = 0)
    (v : V N) :
    let w := E *ᵥ v
    |ip w ((∑ i, A i) *ᵥ w)| ≤ 3*m*q v := by
  intro w
  have eq : E *ᵥ w = w := by unfold w; rw [mulVec_mulVec,hee]
  let t := 1/(2*m)
  have ht : 0 < t := by unfold t; positivity
  have b (u : ℝ) (hu : |u| ≤ t) : u * ip w ((∑ i, A i) *ᵥ w) ≤ 3/2*q v :=
    (side hm hu hh ha w (hs w eq) (positive hm hh ha hnb u hu)).trans
      (mul_le_mul_of_nonneg_left (proj he hee v) (by norm_num))
  have plus := b t (by rw [abs_of_pos ht])
  have minus := b (-t) (by rw [abs_neg,abs_of_pos ht])
  have vpos : 0 < 2*m := by positivity
  unfold t at plus minus
  rw [one_div, inv_mul_le_iff₀ vpos] at plus
  rw [one_div,neg_mul,← mul_neg, inv_mul_le_iff₀ vpos] at minus
  exact abs_le.mpr ⟨by linarith only [minus],by linarith only [plus]⟩

end
end Sesame7.Bass
