import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.Forms
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace HeegnerForm

private def MainList : Finset ℕ := {3, 4, 7, 8, 11, 19, 43, 67, 163}

private def GoodLeading (d : ℕ) (i : Fin 8) (j : Fin 15) : Prop :=
  let a := (i.val : ℤ)
  let b := (j.val : ℤ) - 7
  0 < a → -a < b → b ≤ a → 4*a*a ≤ (d : ℤ) + b^2 →
    ((d : ℤ) + b^2) % (4*a) = 0 → a = 1

private instance (d : ℕ) (i : Fin 8) (j : Fin 15) : Decidable (GoodLeading d i j) := by
  unfold GoodLeading
  infer_instance

private theorem main_leading {d : ℕ} (hd : d ∈ MainList) :
    ∀ i j, GoodLeading d i j := by
  simp [MainList] at hd
  rcases hd with h|h|h|h|h|h|h|h|h <;> subst d <;> decide

private def canonical (d : ℕ) : ℤ × ℤ × ℤ :=
  (1, (d % 2 : ℕ), ((d+1) / 4 : ℕ))

private theorem main_canonical {d : ℕ} (hd : d ∈ MainList) : Reduced d (canonical d) := by
  simp [MainList] at hd
  rcases hd with h|h|h|h|h|h|h|h|h <;> subst d <;> norm_num [canonical,Reduced]

theorem unique_of_mem {d : ℕ} (hd : d ∈ ({3,4,7,8,11,19,43,67,163} : Finset ℕ)) :
    ∃! t, Reduced d t := by
  change d ∈ MainList at hd
  refine ⟨canonical d, main_canonical hd, ?_⟩
  rintro ⟨a,b,c⟩ h
  rcases h with ⟨ha,hc,_,hD,hlo,hhi,hac,_⟩
  change 0 < a at ha
  change 0 < c at hc
  change b^2-4*a*c = -(d:ℤ) at hD
  change -a < b at hlo
  change b ≤ a at hhi
  change a ≤ c at hac
  have hdle : d ≤ 163 := by
    have hl := hd
    simp [MainList] at hl
    omega
  have hac' : 0 ≤ a * (c-a) := mul_nonneg ha.le (sub_nonneg.mpr hac)
  have hb' : 0 ≤ (a-b)*(a+b) := mul_nonneg (by omega) (by omega)
  have ha8 : a < 8 := by
    by_contra! hcon
    have hd' : (d:ℤ) ≤ 163 := by exact_mod_cast hdle
    nlinarith [mul_self_le_mul_self (show (0:ℤ) ≤ 8 by decide) hcon]
  let i : Fin 8 := ⟨a.toNat,by omega⟩
  let j : Fin 15 := ⟨(b+7).toNat,by omega⟩
  have hh := main_leading hd i j
  change GoodLeading d i j at hh
  unfold GoodLeading at hh
  have ei : (i.val : ℤ) = a := by dsimp [i]; omega
  have ej : (j.val : ℤ)-7 = b := by dsimp [j]; omega
  rw [ei,ej] at hh
  have hz : (d:ℤ)+b^2 = (4*a)*c := by linarith
  have hr : ((d:ℤ)+b^2) % (4*a) = 0 := by rw [hz]; simp
  have h1 := hh ha hlo hhi (by nlinarith) hr
  rw [h1] at hlo hhi hD ⊢
  have hbb : b = 0 ∨ b = 1 := by omega
  rcases hbb with hb|hb <;> rw [hb] at hD ⊢
  all_goals
    simp [MainList] at hd
    rcases hd with h|h|h|h|h|h|h|h|h <;> subst d <;> norm_num [canonical] at * <;> omega


private theorem distinct_forms {d : ℕ} {a b : ℤ × ℤ × ℤ}
    (ha : Reduced d a) (hb : Reduced d b) (h : a.1 ≠ b.1) : ¬∃! t, Reduced d t := by
  rintro ⟨t,_,hu⟩
  exact h (congrArg Prod.fst ((hu a ha).trans (hu b hb).symm))

theorem not_unique_four_mul {m : ℕ} (hm : 3 ≤ m) (hr : m % 4 = 1 ∨ m % 4 = 2) :
    ¬∃! t, Reduced (4*m) t := by
  have hfirst : Reduced (4*m) (1,0,(m:ℤ)) := by
    simp [Reduced]
    omega
  rcases hr with h|h
  · let c : ℕ := (m+1)/2
    have hc : 2*c=m+1 := by dsimp [c]; omega
    have hc2 : c % 2=1 := by dsimp [c]; omega
    have hgc : Nat.gcd 2 c = 1 := by rw [Nat.gcd_rec, hc2]; decide
    apply distinct_forms hfirst (b := (2,2,(c:ℤ))) _ (by norm_num)
    norm_num [Reduced, hgc]
    omega
  · let c : ℕ := m/2
    have hc : 2*c=m := by dsimp [c]; omega
    have hc2 : c % 2=1 := by dsimp [c]; omega
    have hgc : Nat.gcd 2 c = 1 := by rw [Nat.gcd_rec, hc2]; decide
    apply distinct_forms hfirst (b := (2,0,(c:ℤ))) _ (by norm_num)
    norm_num [Reduced, hgc]
    omega

theorem not_unique_seven_mod_eight {d : ℕ} (hd : 7 < d) (hr : d % 8 = 7) :
    ¬∃! t, Reduced d t := by
  let u := (d+1)/4
  let v := (d+1)/8
  have hu : 4*u=d+1 := by dsimp [u]; omega
  have hv : 8*v=d+1 := by dsimp [v]; omega
  apply distinct_forms (a := (1,1,(u:ℤ))) (b := (2,1,(v:ℤ))) _ _ (by norm_num)
  · norm_num [Reduced]
    omega
  · norm_num [Reduced]
    omega

end HeegnerForm
