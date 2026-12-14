import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenMovingFamily
open Finset
open scoped Classical
namespace ChenMoving.Orthogonality

theorem hyperbola (S T : Finset ℕ) (w : ℕ→ℝ) (c : ℕ→ℕ) (R Q : ℕ)
    (hS : ∀ p∈S, 0 < p) (hT : ∀ m∈T, 0 < m) (hR : Even R)
    (hrange : ∀ p∈S, ∀ m∈T, m ≤ c p → p*m ≤ R) :
    (∑ d ∈ (Icc 1 Q).filter (fun d=>d.Coprime R),
      |(∑ p ∈ S, ∑ m ∈ T.filter (fun m=> m ≤ c p ∧ d ∣ R-p*m), w m) -
       (1/(d.totient:ℝ)) *
       (∑ p ∈ S, ∑ m ∈ T.filter (fun m=>m ≤ c p ∧ (p*m).Coprime d), w m)|) ≤
      ∑ t∈Icc 1 Q, (1/(t.totient:ℝ)) * ∑ r∈Icc 1 Q, (1/(r.totient:ℝ)) *
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ=>ψ.IsPrimitive ∧ ψ ≠ 1),
        ‖ChenMoving.Cutoff.cutoffCharacterBilinear S T
          (fun p=>if p.Coprime t then 1 else 0)
          (fun m=>if m.Coprime t then (w m:ℂ) else 0) c r ψ‖ := by
  classical
  let U := (S.product T).filter fun z => z.2 ≤ c z.1
  have pair (d : ℕ) (f : ℕ→ℕ→Prop) [DecidableRel f] :
      (∑ z∈U, if f z.1 z.2 then w z.2 else 0) =
      ∑ p∈S, ∑ m∈T.filter (fun m => m ≤ c p ∧ f p m), w m := by
    simp only [U,sum_filter]
    rw [Finset.sum_finset_product (S.product T) S (fun _ => T) (fun _ => mem_product)]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro m _
    split_ifs <;> grind
  have modpart (d : ℕ) : (∑z∈U,if z.1*z.2 % d=R % d then w z.2 else 0) =
      ∑ p∈S,∑ m ∈ T.filter (fun m=> m ≤ c p ∧ d ∣ R-p*m),w m := by
    rw [←pair d (fun a b => d ∣ R-a*b)]
    apply sum_congr rfl
    intro z hz
    obtain ⟨mem, hcap⟩ := mem_filter.mp hz
    obtain ⟨hp,hm⟩ := mem_product.mp mem
    have eq : z.1*z.2≡R [MOD d] ↔ d∣R-z.1*z.2 := Nat.modEq_iff_dvd' (hrange _ hp _ hm hcap)
    change (if z.1*z.2≡R [MOD d] then _ else _) = _
    by_cases he : z.1*z.2 ≡ R [MOD d]
    · simp only [ite_eq_left he,ite_eq_left (eq.mp he)]
    · simp only [ite_eq_right he,ite_eq_right (fun hd => he (eq.mpr hd))]
  have weight (t r : ℕ) (ψ : DirichletCharacter ℂ r) :
      (∑ z∈U,if (z.1*z.2).Coprime t then (w z.2:ℂ)*ψ ((z.1*z.2:ℕ):ZMod r) else 0) =
      ChenMoving.Cutoff.cutoffCharacterBilinear S T (fun p=>if p.Coprime t then 1 else 0)
        (fun m=>if m.Coprime t then (w m:ℂ) else 0) c r ψ := by
    simp only [U,ChenMoving.Cutoff.cutoffCharacterBilinear,ChenMoving.Cutoff.characterPolynomial,
      sum_filter,mul_sum]
    rw [Finset.sum_finset_product (S.product T) S (fun _ => T) (fun _ => mem_product)]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro m _
    simp only [Nat.coprime_mul_iff_left,Nat.cast_mul,map_mul]
    split_ifs <;> first | (exfalso; tauto) | ring
  have hu : ∀ z∈U, z.1*z.2 ∈ Icc 1 R := by
    intro z hz
    obtain ⟨mem,hcap⟩ := mem_filter.mp hz
    obtain ⟨hp,hm⟩ := mem_product.mp mem
    exact mem_Icc.mpr ⟨Nat.mul_pos (hS _ hp) (hT _ hm),hrange _ hp _ hm hcap⟩
  have H := indexed U (fun z=>z.1*z.2) (fun z=>w z.2) R Q R hu hR
  have co (d : ℕ) := pair d (fun p m => (p*m).Coprime d)
  simp_rw [modpart,co,weight] at H
  exact H

end ChenMoving.Orthogonality
