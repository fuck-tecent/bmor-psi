import Mathlib
open Nat
namespace NonRomanovCover

private theorem cover (r : Fin 24) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ 241 ∧ l ∣ 2863311360 ∧
      2^24 ≡ 1 [MOD l] ∧ 2^(r:ℕ) ≡ 1260327937 [MOD l] := by
  fin_cases r
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨13, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨241, by decide⟩

theorem avoid (m p k : ℕ) (hp : p.Prime) :
    p + 2^k ≠ 1260327937 + m*2863311360 := by
  intro heq
  obtain ⟨l,hl,hmax,hd,h24,hr⟩ := cover ⟨k % 24,Nat.mod_lt _ (by decide)⟩
  change 2^(k % 24) ≡ 1260327937 [MOD l] at hr
  have hk : 2^k ≡ 1260327937 [MOD l] := calc
    2^k = 2^(k % 24) * (2^24)^(k/24) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 1260327937 * 1^(k/24) [MOD l] := hr.mul (h24.pow _)
    _ = _ := by simp
  have hz : m*2863311360 ≡ 0 [MOD l] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd m)
  have he : p+2^k ≡ 0+1260327937 [MOD l] := by
    rw [heq,zero_add]
    simpa using hz.add_left 1260327937
  have hp' := Nat.modEq_zero_iff_dvd.mp (hk.add_right_cancel he)
  have hpSmall : p = l := ((Nat.dvd_prime_two_le hp hl).mp hp').symm
  by_cases ht : k < 9
  · have hs : 2^k ≤ (2:ℕ)^9 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have h512 : 512 ∣ (2:ℕ)^k := pow_dvd_pow 2 (show 9 ≤ k by omega)
    have hmod := congrArg (fun n : ℕ => n % 512) heq
    have hpow := Nat.mod_eq_zero_of_dvd h512
    have hmul : (m*2863311360) % 512 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (by decide : 512 ∣ 2863311360) m)
    change (p+2^k) % 512 = (1260327937+m*2863311360) % 512 at hmod
    rw [Nat.add_mod,Nat.add_mod 1260327937,hpow,hmul] at hmod
    have hplt : p < 512 := by omega
    norm_num [Nat.mod_eq_of_lt hplt] at hmod
    omega

end NonRomanovCover
theorem Conjectures.Goldbach.Erdos1950CoveringSystemNonRomanovAp : (letI := Classical.propDecidable;
∃ a d : ℕ, 1 ≤ d ∧ a % 2 = 1 ∧ d % 2 = 0 ∧
  ∀ m : ℕ, ∀ p k : ℕ, Nat.Prime p → p + 2 ^ k ≠ a + m * d) := by
  exact ⟨1260327937,2863311360,by decide,by decide,by decide,NonRomanovCover.avoid⟩

