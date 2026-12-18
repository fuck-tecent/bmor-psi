import Conjectures.Goldbach.FctQuartic.Part14OddPoints
import Conjectures.Goldbach.FctQuartic.Sieve
import Conjectures.Goldbach.FctQuartic.Part3Gaussian
import Conjectures.Goldbach.FctQuartic.Part8Difference
import Conjectures.Goldbach.FctQuartic.Difference
import Conjectures.Goldbach.FctQuartic.OddFinish
import Conjectures.Goldbach.FctQuartic.TileFinish
import Conjectures.Goldbach.FctQuartic.HexBox

namespace Quartic
open FctQuarticProof
variable {a b u v x y z k : ℕ}

theorem reduceDiff (hu : 0 < u) (hv : 0 < v) (hy : 1 < y) (hz : 1 < z)
    (hc : Nat.Coprime u v) (he : v^2 + z^7 = u^2) (hs : u = y^2 ∨ v = y^2) :
    False := by
  have hlt : v < u := by
    have hpos : 0 < z^7 := by positivity
    nlinarith only [he,hpos]
  rcases split_diff hu hv hz (by decide) hc he with
    ⟨a,b,hab,ha,hb,h₁,h₂,hez⟩ | ⟨a,b,hab,ha,hez,h⟩
  · have hba : b^7 < a^7 := by omega
    have hba' : b < a := lt_of_not_ge fun h => hba.not_ge (Nat.pow_le_pow_left h 7)
    have he' : a^7+b^7=2*y^2 ∨ a^7=b^7+2*y^2 := by omega
    have bd := Hex.oddBox ha hb hy hab he' hba
    apply Grid.oddCase ha hb hy hab _ hba' he'
    by_contra! h
    exact (by decide : 2^141 < 1157722^7).not_ge ((Nat.pow_le_pow_left h _).trans bd)
  have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hez; omega)
  have he' : Split a b y 7 := by unfold Split;norm_num at h ⊢;omega
  obtain ⟨ba,bb⟩ := max_le_iff.mp (Hex.dyadBox ha hb hy hab he')
  apply Tile.dyadic ha hb hy hab _ _ he'
  · by_contra! h'
    exact (by decide : 2^133 < 524289^7).not_ge ((Nat.pow_le_pow_left h' _).trans ba)
  by_contra! h'
  exact (by decide : 2^133 < 32*319558^7).not_ge
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' _)).trans bb)

end Quartic

theorem Conjectures.Goldbach.FctQuartic : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    ∀ k : ℕ, 5 ≤ k → cut 4 k) := by
  dsimp only
  intro k hk x y z hx hy hz hxy hxz hyz he
  by_contra! ht
  obtain ⟨p,w,hp,h7,hw,hxw,hyw,_,he'⟩ :=
    FctQuarticProof.prime_counterexample hk hx hy hz hxy hxz hyz he (by omega)
  have hcases : p = 7 ∨ 11 ≤ p := by
    by_contra! h
    have hh : p=8 ∨ p=9 ∨ p=10 := by omega
    rcases hh with rfl|rfl|rfl <;> revert hp <;> decide
  rcases he' with h|h|h
  · rcases hcases with rfl|h11
    · exact Quartic.Grid.sum7 hx hy hw hxy hxw hyw h
    exact Quartic.gauss_no hx hy hw hxy hxw hyw hp h11 h
  · rcases hcases with rfl|h11
    · exact Quartic.reduceDiff (u:=y^2) (v:=x) (by positivity) (by omega) hy hw
        (hxy.symm.pow_left 2) (by rw [h,←pow_mul]) (.inl rfl)
    exact Quartic.no_difference (u:=y^2) (v:=x) (by positivity) (by omega) hy hw
      (hxy.symm.pow_left 2) (by rw [h,←pow_mul]) (.inl rfl) hp h11
  rcases hcases with rfl|h11
  · exact Quartic.reduceDiff (u:=x) (v:=y^2) (by omega) (by positivity) hy hw
      (hxy.pow_right 2) (by rw [←pow_mul,←h]) (.inr rfl)
  exact Quartic.no_difference (u:=x) (v:=y^2) (by omega) (by positivity) hy hw
    (hxy.pow_right 2) (by rw [←pow_mul,←h]) (.inr rfl) hp h11
