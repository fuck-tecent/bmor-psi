import Conjectures.Erdos.Oai14Nagell.NoLift
import Conjectures.Erdos.Oai14Nagell.Index
import Conjectures.Erdos.Oai14Nagell.Auxiliary
import Conjectures.Erdos.Oai14Nagell.BinTail
import Conjectures.Erdos.Oai14Nagell.Delta

namespace NagellFive

theorem choose_order {q l E : ℕ} (lp : l.Prime)
    (either : l=2 ∧ q=3 ∨ 7≤ l ∧ ¬l∣(q-1)) (he : Odd E)
    (ml : Nat.ModEq l (q*E) 1) (mf : Nat.ModEq 5 (q*E) 1) (b : Bool) :
    ∃ r : ℕ, (r=3 ∨ r=7 ∨ r=9 ∨ r=11) ∧ E % 10=r % 10 ∧ chi q=sign r ∧
      ¬(l:ℤ)∣branch b r ∧ ¬l∣(if r=11 then E.choose 2 else E) := by
  have ne : ¬ l∣E := by
    apply lp.coprime_iff_not_dvd.mp
    have me : Nat.ModEq l (E*q) 1 := by rwa [Nat.mul_comm]
    exact (Nat.coprime_of_mul_modEq_one q me).symm
  rcases either with ⟨rfl,rfl⟩|⟨lo,nd⟩
  · refine ⟨7,by decide,?_,by decide,?_,?_⟩
    · rcases inv_mod_five he mf with h|h|h|h <;> omega
    · cases b <;> decide +kernel
    · simpa using ne
  · have ex : ∃ r : ℕ, (r=3 ∨ r=7 ∨ r=9 ∨ r=11) ∧ E % 10=r % 10 ∧ chi q=sign r := by
      rcases inv_mod_five he mf with ⟨h,j⟩|⟨h,j⟩|⟨h,j⟩|⟨h,j⟩
      · exact ⟨11,by decide,j.trans (by decide),by simp [chi,h,sign]⟩
      · exact ⟨3,by decide,j.trans (by decide),by simp [chi,h,sign]⟩
      · exact ⟨7,by decide,j.trans (by decide),by simp [chi,h,sign]⟩
      · exact ⟨9,by decide,j.trans (by decide),by simp [chi,h,sign]⟩
    obtain ⟨r,hr,hE,hs⟩ := ex
    refine ⟨r,hr,hE,hs,?_,?_⟩
    · have bd : 0 < (branch b r).natAbs ∧ (branch b r).natAbs ≤ 3 := by
        rcases hr with rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel
      intro bad
      have dv : l ∣ (branch b r).natAbs :=
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr bad)
      have := Nat.le_of_dvd bd.1 dv
      omega
    · split
      · exact choose_unit lp lo nd ml
      · exact ne

end NagellFive
