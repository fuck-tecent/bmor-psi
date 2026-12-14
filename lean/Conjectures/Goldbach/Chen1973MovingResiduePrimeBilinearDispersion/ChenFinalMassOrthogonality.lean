import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenMovingHyperbolaOrthogonality
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenMovingClosingDefs
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallHyperbola
open Finset
open scoped Classical
namespace ChenMoving

theorem finalMass_le_smallPairMass (X Q L U K : ℕ) (β : ℕ→ℝ) (hX : Even X)
    (hK : ∀ p∈(Ioc L U).filter (fun p => p.Prime ∧ p.Coprime X), (X-1)/p ≤ K) :
    finalMass X Q ((Ioc L U).filter (fun p => p.Prime ∧ p.Coprime X)) β ≤
      ∑ t∈Icc 1 Q, (1/(t.totient:ℝ)) * ∑ r∈Icc 1 Q, smallPairMass X t L U K r
        (fun θ m => (if m.Coprime X ∧ m.Coprime t then (β m:ℂ) else 0)*θ m) := by
  classical
  let S := (Ioc L U).filter (fun p => p.Prime ∧ p.Coprime X)
  let w := fun m : ℕ => if m.Coprime X then β m else 0
  have hpS {p : ℕ} (hp : p∈S) : 0 < p := (mem_filter.mp hp).2.1.pos
  have row (p : ℕ) (hp : p∈S) (f : ℕ→Prop) [DecidablePred f] :
    (∑ m ∈ (Icc 1 K).filter (fun m => m ≤ (X-1)/p ∧ f m), w m) =
    ∑ m ∈ (Icc 1 ((X-1)/p)).filter (fun m => m.Coprime X ∧ f m), β m := by
    have subs := hK p hp
    rw [←sum_filter]
    have se : ((Icc 1 K).filter (fun m => m ≤ (X-1)/p ∧ f m)).filter (fun m => m.Coprime X)
        = (Icc 1 ((X-1)/p)).filter (fun m => m.Coprime X ∧ f m) := by
      ext m
      simp only [mem_filter,mem_Icc]; grind
    rw [se]
  have inRange (p : ℕ) (hp : p∈S) (m : ℕ) (_ : m∈Icc 1 K) (hm : m ≤ (X-1)/p) : p*m ≤ X :=
    (calc p*m ≤ p*((X-1)/p) := Nat.mul_le_mul_left p hm
          _ ≤ X-1 := Nat.mul_div_le _ _
          _ ≤ X := Nat.sub_le _ _)
  have H := Orthogonality.hyperbola S (Icc 1 K) w (fun p => (X-1)/p) X Q
    (fun _ hp => hpS hp) (fun _ hm => (mem_Icc.mp hm).1) hX inRange
  have eL (d : ℕ) (f : ℕ→ℕ→Prop) [DecidableRel f] :
      (∑ p∈S,∑ m∈(Icc 1 K).filter (fun m=>m ≤ (X-1)/p ∧ f p m),w m) =
      ∑ p∈S,∑ m∈(Icc 1 ((X-1)/p)).filter (fun m=> m.Coprime X ∧ f p m),β m :=
    sum_congr rfl fun p hp => row p hp (f p)
  have contrib (t r : ℕ) (ψ : DirichletCharacter ℂ r) :
    Cutoff.cutoffCharacterBilinear S (Icc 1 K) (fun p=>if p.Coprime t then 1 else 0)
        (fun m=>if m.Coprime t then (w m:ℂ) else 0) (fun p=>(X-1)/p) r ψ =
    hyperCoefficient X t L U K r
        (fun θ m => (if m.Coprime X ∧ m.Coprime t then (β m:ℂ) else 0)*θ m) ψ := by
    unfold Cutoff.cutoffCharacterBilinear Cutoff.characterPolynomial hyperCoefficient hyperPrime
    simp only [S,sum_filter,mul_sum]
    have lift (P : Prop) [Decidable P] (f : ℕ→ℂ) :
        (if P then ∑ m∈Icc 1 K, f m else 0) = ∑ m∈Icc 1 K, if P then f m else 0 := by
      by_cases h:P <;> simp [h]
    simp_rw [lift]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    have mpos := (mem_Icc.mp hm).1
    have en : (Ioc L (min U ((X-1)/m))) = (Ioc L U).filter (fun p => p ≤ (X-1)/m) := by
      ext p; simp [le_min_iff]; tauto
    rw [en,sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases pp : p.Prime
    · have eq : m ≤ (X-1)/p ↔ p ≤ (X-1)/m := by
        rw [Nat.le_div_iff_mul_le pp.pos,Nat.le_div_iff_mul_le mpos,Nat.mul_comm m p]
      simp only [w,pp,true_and,←eq]
      split_ifs <;> first | (exfalso; tauto) | (push_cast; ring) | ring
    · simp [pp]
  have e₁ (d:ℕ) := eL d (fun p m => d ∣ X-p*m)
  have e₂ (d:ℕ) := eL d (fun p m => (p*m).Coprime d)
  simp_rw [e₁,e₂,contrib] at H
  rw [finalMass_expand]
  unfold smallPairMass
  simpa only [div_eq_mul_inv,one_mul,mul_comm (a:=(_ : ℝ)⁻¹)] using H

end ChenMoving
