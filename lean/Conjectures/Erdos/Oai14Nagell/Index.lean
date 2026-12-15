import Conjectures.Erdos.Oai14Nagell.Bounds
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

namespace NagellFive

theorem lift_index {l q D k : ℕ} (lp : l.Prime) (qp : q.Prime)
    (nd : ¬ l∣q) (d5 : 5∣D) (cop : Nat.Coprime q D) (ev : Even (D*l^k)) :
    ∃ E : ℕ, 12 ≤ E ∧ Odd E ∧ Nat.ModEq (D*l^k) (q*E) 1 := by
  let M := D*l^k
  have co : Nat.Coprime q M :=
    Nat.coprime_mul_iff_right.mpr ⟨cop,lp.coprime_pow_of_not_dvd nd⟩
  have pos : 0 < M := by
    by_contra hn
    have hz : M=0 := by omega
    rw [hz] at co
    have h := (qp.coprime_iff_not_dvd.mp co) (dvd_zero _)
    exact h
  have lower : 5 ≤ M := Nat.le_of_dvd pos (dvd_mul_of_dvd_left d5 _)
  obtain ⟨u,hu,h⟩ := Nat.chineseRemainder co 0 1
  obtain ⟨t,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hu
  let E := t+3*M
  have hm : Nat.ModEq M (q*E) 1 := by
    unfold E
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_mul_modulus_modEq_iff]
    exact h
  have h2 : Nat.ModEq 2 (E*q) 1 := by
    rw [Nat.mul_comm]
    exact hm.of_dvd (even_iff_two_dvd.mp ev)
  exact ⟨E,by unfold E; omega,Nat.coprime_two_right.mp (Nat.coprime_of_mul_modEq_one q h2),hm⟩

theorem inv_mod_five {q E : ℕ} (he : Odd E) (hm : Nat.ModEq 5 (q*E) 1) :
    q % 5=1 ∧ E % 10=1 ∨ q % 5=2 ∧ E % 10=3 ∨ q % 5=3 ∧ E % 10=7 ∨ q % 5=4 ∧ E % 10=9 := by
  have tab : ∀ i : Fin 5, ∀ j : Fin 10, j.val % 2=1 → i.val*j.val % 5=1 →
      i.val=1 ∧ j.val=1 ∨ i.val=2 ∧ j.val=3 ∨
      i.val=3 ∧ j.val=7 ∨ i.val=4 ∧ j.val=9 := by decide +kernel
  apply tab ⟨q % 5,Nat.mod_lt _ (by decide)⟩ ⟨E % 10,Nat.mod_lt _ (by decide)⟩
  · change E % 10 % 2=1
    rw [Nat.mod_mod_of_dvd E (by decide : 2 ∣ 10)]
    obtain ⟨t,ht⟩ := he
    omega
  · change (q % 5)*(E % 10) % 5=1
    rw [Nat.mul_mod,Nat.mod_mod,Nat.mod_mod_of_dvd E (by decide : 5 ∣ 10),← Nat.mul_mod]
    exact hm

end NagellFive
