import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RatiosThreshold

theorem conductor_support {q : ℕ} [NeZero q] (hq : q % 4 = 2)
    {R : Type*} [CommMonoidWithZero R] [Nontrivial R] (χ : DirichletCharacter R q) :
    ¬χ.IsPrimitive := by
  let d := q / 2
  have hd : 0 < d := by dsimp [d]; omega
  have he : q = 2*d := by dsimp [d]; omega
  have ho : Odd d := ⟨q/4, by dsimp [d]; omega⟩
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have dvd : d ∣ q := ⟨2,by omega⟩
  have cards : Fintype.card (ZMod q)ˣ = Fintype.card (ZMod d)ˣ := by
    rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, he, Nat.totient_two_mul_of_odd ho]
  have inj := ((Fintype.bijective_iff_surjective_and_card (ZMod.unitsMap dvd)).mpr
    ⟨ZMod.unitsMap_surjective dvd,cards⟩).injective
  have factors : χ.FactorsThrough d := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap dvd).mpr
    intro x hx
    have hx1 : x = 1 := inj ((MonoidHom.mem_ker.mp hx).trans (map_one _).symm)
    simpa [hx1] using (χ.toUnitHom.ker.one_mem)
  have leq : χ.conductor ≤ d := Nat.sInf_le factors
  intro h
  rw [DirichletCharacter.isPrimitive_def] at h
  omega

theorem exponents {η ρ ω ε p : ℝ} (hη : 0 < η) (hη' : η ≤ 1/16)
    (hρ : 0 < ρ) (hρ' : ρ ≤ η/4) (hω : ω ≤ 1/2) (hε : 0 < ε) (hp : 6 ≤ p) :
    let θ := 8*(η+ρ)
    let s := (1-θ)*(1-ω+ε)+θ*p
    1/2 ≤ s ∧ 1/2 ≤ s-3/2*η := by
  dsimp
  have e : 0 ≤ 1-8*(η+ρ) := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-ω+ε by linarith) e
  have h₂ := mul_le_mul_of_nonneg_left hp (show 0 ≤ 8*(η+ρ) by linarith)
  constructor <;> linarith

theorem close_budget {C₀ J loss amount : ℝ} (hc : 0 ≤ C₀) (hj : 0 < J) (hl : 0 < loss)
    (threshold : C₀ ≤ ((3/32)/J)^(1/loss))
    (bound : amount ≤ J*C₀^loss) : amount ≤ 3/32 := by
  have raised := Real.rpow_le_rpow hc threshold hl.le
  rw [one_div,Real.rpow_inv_rpow (by positivity) hl.ne'] at raised
  have h := (le_div_iff₀ hj).mp raised
  exact bound.trans (by simpa [mul_comm] using h)

end RatiosThreshold
