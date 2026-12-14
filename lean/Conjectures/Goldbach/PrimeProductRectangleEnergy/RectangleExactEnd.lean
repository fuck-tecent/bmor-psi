import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleExactLayer

namespace RectangleExactEnd

theorem absorb_log (s : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ M : ℝ, 1≤M → (Real.log (4*M))^s≤C*M := by
  rcases Nat.eq_zero_or_pos s with hs|hs
  · subst s
    exact ⟨1,zero_lt_one,fun M hm => by simpa using hm⟩
  · let δ : ℝ := (s:ℝ)⁻¹
    have hsR : 0<(s:ℝ) := by exact_mod_cast hs
    have hδ : 0<δ := inv_pos.mpr hsR
    refine ⟨4/δ^s,by positivity,?_⟩
    intro M hm
    have hM : 0≤M := by linarith
    have h4 : 0≤4*M := by positivity
    have h4' : 1≤4*M := by linarith
    have hlog : 0≤Real.log (4*M) := Real.log_nonneg h4'
    have hp := pow_le_pow_left₀ hlog (Real.log_le_rpow_div h4 hδ) s
    have he : ((4*M)^δ)^s=4*M := by
      rw [←Real.rpow_mul_natCast h4]
      have hδs : δ*(s:ℝ)=1 := inv_mul_cancel₀ hsR.ne'
      rw [hδs,Real.rpow_one]
    rw [div_pow,he] at hp
    calc
      _ ≤ (4*M)/δ^s := hp
      _ = (4/δ^s)*M := by ring


theorem stronger_statement (s : ℕ) (C : ℝ) (hC : 0<C) :
    ∃ L : ℝ, 0<L ∧ ∀ (M E : ℝ), 1≤M → 0≤E →
      E^42≤C*(Real.log (4*M))^s*M^230 → E^2≤L*M^11 := by
  obtain ⟨D,hD,hd⟩ := absorb_log s
  let L := 1+C*D
  have hL : 1≤L := by
    dsimp [L]
    linarith [mul_nonneg hC.le hD.le]
  refine ⟨L,by linarith,?_⟩
  intro M E hM _hE hh
  have htop : E^42≤ L*M^231 := by
    calc
      _ ≤ C*((D*M))*M^230 := hh.trans (by gcongr; exact hd M hM)
      _ = (C*D)*M^231 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [L]
        linarith
  apply le_of_pow_le_pow_left₀ (n:=21) (by decide) (by positivity : 0≤L*M^11)
  calc
    (E^2)^21 = E^42 := by ring
    _ ≤ L*M^231 := htop
    _ ≤ L^21*M^231 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hup : 1 ≤ L^20 := one_le_pow₀ hL
      calc
        L = L*1 := by simp
        _ ≤ L*L^20 := mul_le_mul_of_nonneg_left hup (by linarith)
        _ = L^21 := by ring
    _ = (L*M^11)^21 := by ring

end RectangleExactEnd
