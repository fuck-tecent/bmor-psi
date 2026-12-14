import Mathlib

namespace MS532

private abbrev V := ZMod 2 × ZMod 2

private def signAt (a x : V) : ℤ :=
  if a.1 * x.1 + a.2 * x.2 = 0 then 1 else -1

private def chi (a : V) : Multiplicative V →* ℤ where
  toFun x := signAt a x.toAdd
  map_one' := (show ∀ b : V, signAt b 0 = 1 by decide) a
  map_mul' x y :=
    (show ∀ b u v : V, signAt b (u + v) = signAt b u * signAt b v by decide)
      a x.toAdd y.toAdd

private theorem sum_four {A : Type} [AddCommMonoid A] (f : V → A) :
    ∑ i, f i = f (0,0) + (f (0,1) + (f (1,0) + f (1,1))) := by
  rw [show (Finset.univ : Finset V) = {(0,0), (0,1), (1,0), (1,1)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem char_sq (u : AddMonoidAlgebra ℤ V) (hu : IsUnit u) (a : V) :
    (u.coeff (0,0) * signAt a (0,0) + (u.coeff (0,1) * signAt a (0,1) +
      (u.coeff (1,0) * signAt a (1,0) + u.coeff (1,1) * signAt a (1,1)))) ^ 2 = 1 := by
  have H := hu.map (AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (chi a)
    (fun _ _ => Commute.all _ _))
  change IsUnit (u.coeff.sum (fun x c => c * signAt a x)) at H
  rw [Finsupp.sum_fintype _ _ (by simp), sum_four] at H
  rcases Int.isUnit_eq_one_or H with h|h <;> rw [h] <;> norm_num

private theorem from_sq {a b c d : ℤ} (h : a^2 + b^2 + c^2 + d^2 = 1) :
    a.natAbs + (b.natAbs + (c.natAbs + d.natAbs)) = 1 := by
  have ha := Int.natAbs_le_self_sq a
  have hb := Int.natAbs_le_self_sq b
  have hc := Int.natAbs_le_self_sq c
  have hd := Int.natAbs_le_self_sq d
  by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
  · simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2] at h
  · omega

theorem first :
    (∀ u : AddMonoidAlgebra ℤ (ZMod 2 × ZMod 2),
      IsUnit u → u.coeff.sum (fun _ c => c.natAbs) = 1) := by
  intro u hu
  rw [Finsupp.sum_fintype _ _ (by simp), sum_four]
  apply from_sq
  have h₀ := char_sq u hu (0,0)
  have h₁ := char_sq u hu (0,1)
  have h₂ := char_sq u hu (1,0)
  have h₃ := char_sq u hu (1,1)
  simp only [signAt, mul_one, mul_zero, zero_add, add_zero, one_ne_zero, ite_false, ite_true, mul_neg,
    show (1:ZMod 2) + 1 = 0 by decide] at h₀ h₁ h₂ h₃
  linarith only [h₀, h₁, h₂, h₃]

end MS532

namespace MS532

theorem second : (let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
     let η : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
       (1 - MonoidAlgebra.single s 1) * MonoidAlgebra.single g 1 * (1 + MonoidAlgebra.single s 1)
     η ≠ 0 ∧ η ^ 2 = 0 ∧
     ∀ M : ℕ, ∃ w₁ w₂ : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)),
       IsUnit w₁ ∧ IsUnit w₂ ∧ M ≤ (w₁ + w₂).coeff.sum (fun _ c => c.natAbs)) := by
  intro s g η
  have h1 : (1 : Equiv.Perm (Fin 3)) ≠ g := by decide
  have h2 : s * g ≠ g := by decide
  have h3 : g * s ≠ g := by decide
  have h4 : s * g * s ≠ g := by decide
  have h5 : s * s = 1 := by decide
  have hc : η.coeff g = 1 := by
    dsimp only [η]
    rw [sub_mul, one_mul, sub_mul, mul_add, mul_add, mul_one, mul_one]
    simp only [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_sub,
      MonoidAlgebra.coeff_add, Finsupp.sub_apply, Finsupp.add_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, h2, h3, h4]
    norm_num
  have hz : η ^ 2 = 0 := by
    have hs : (1 + MonoidAlgebra.single s (1:ℤ)) * (1 - MonoidAlgebra.single s 1) = 0 := by
      rw [add_mul, one_mul, mul_sub, mul_one, MonoidAlgebra.single_mul_single,
        h5, one_mul, ← MonoidAlgebra.one_def]
      abel
    dsimp only [η]
    rw [pow_two, ← mul_assoc, ← mul_assoc, mul_assoc _ (1 + MonoidAlgebra.single s 1)
      (1 - MonoidAlgebra.single s 1), hs, mul_zero, zero_mul, zero_mul]
  refine ⟨?_, hz, ?_⟩
  · intro he
    simp [he] at hc
  intro M
  refine ⟨1 + M • η, 1, IsNilpotent.isUnit_one_add ⟨2, ?_⟩, isUnit_one, ?_⟩
  · rw [pow_two, smul_mul_assoc, mul_smul_comm, ← pow_two, hz, smul_zero, smul_zero]
  · have he : (1 + M • η + 1).coeff g = (M : ℤ) := by
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply,
        MonoidAlgebra.coeff_natCast_mul, hc, MonoidAlgebra.one_def,
        MonoidAlgebra.coeff_single, Finsupp.single_apply, h1, ite_false, zero_add, add_zero, nsmul_eq_mul, mul_one]
    by_cases hm : M = 0
    · exact hm ▸ Nat.zero_le _
    have hg : g ∈ (1 + M • η + 1).coeff.support := by
      rw [Finsupp.mem_support_iff, he]
      exact_mod_cast hm
    change M ≤ ∑ x ∈ (1 + M • η + 1).coeff.support, ((1 + M • η + 1).coeff x).natAbs
    have hb := Finset.single_le_sum (f := fun x => ((1 + M • η + 1).coeff x).natAbs)
      (fun _ _ => Nat.zero_le _) hg
    simpa only [he, Int.natAbs_natCast] using hb

end MS532

theorem Conjectures.Goldbach.AgfGroupringKleinFourVsSThreeBicyclicDichotomy : (by
  classical
  exact
    (∀ u : AddMonoidAlgebra ℤ (ZMod 2 × ZMod 2),
      IsUnit u → u.coeff.sum (fun _ c => c.natAbs) = 1) ∧
    (let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
     let η : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) :=
       (1 - MonoidAlgebra.single s 1) * MonoidAlgebra.single g 1 * (1 + MonoidAlgebra.single s 1)
     η ≠ 0 ∧ η ^ 2 = 0 ∧
     ∀ M : ℕ, ∃ w₁ w₂ : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)),
       IsUnit w₁ ∧ IsUnit w₂ ∧ M ≤ (w₁ + w₂).coeff.sum (fun _ c => c.natAbs))) := by
  exact ⟨MS532.first, MS532.second⟩
