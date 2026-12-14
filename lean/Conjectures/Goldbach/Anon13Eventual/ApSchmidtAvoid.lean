import Conjectures.Goldbach.Anon13Eventual.ApDefs

namespace AP
open Filter Finset

/-- Take a nonzero equation for each proper subspace and restrict its power sum
to the coordinates where the equation has a nonzero coefficient. -/
theorem schmidt_avoid {ι K : Type} [Fintype ι] [Field K]
    (htail : ∀ {κ : Type} [Fintype κ] [Nonempty κ] (a z : κ → ℂ), Sep z →
      (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (z i)) →
      ∀ᶠ n : ℕ in atTop, powerSum a z n ≠ 0)
    (σ : K →+* ℂ) (a z : ι → K)
    (ha : ∀ i, a i ≠ 0) (hs : Sep (fun i => σ (z i)))
    (hz : ∀ i, IsAlgebraic ℚ (σ (z i)))
    (T : Finset (Submodule K (ι → K))) (hT : ∀ W ∈ T, W ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, ∀ W ∈ T, (fun i => a i * z i ^ n) ∉ W := by
  classical
  refine (eventually_all_finset T).mpr ?_
  intro W hW
  obtain ⟨f, hf, hker⟩ := W.exists_le_ker_of_lt_top (hT W hW).lt_top
  let c (i : ι) := f (Pi.basisFun K ι i)
  let P (i : ι) := c i ≠ 0
  have : Nonempty (Subtype P) := by
    by_contra h
    apply hf
    apply (Pi.basisFun K ι).ext
    intro i
    change c i = 0
    exact Classical.byContradiction fun hn => h ⟨⟨i,hn⟩⟩
  have hsep : Sep (fun i : Subtype P => σ (z i)) :=
    ⟨fun i => hs.1 i, fun i j hij => hs.2 i j (fun he => hij (Subtype.ext he))⟩
  have hcoeff (i : Subtype P) : σ (c i * a i) ≠ 0 :=
    (map_ne_zero σ).mpr (mul_ne_zero i.property (ha i))
  filter_upwards [htail (fun i : Subtype P => σ (c i * a i)) (fun i => σ (z i))
    hsep hcoeff (fun i => hz i)] with n hn
  intro hx
  let x (i : ι) := a i * z i ^ n
  have hvan : f x = 0 := LinearMap.mem_ker.mp (hker hx)
  have hsum : (∑ i, c i * a i * z i ^ n) = f x := by
    conv_rhs => rw [← (Pi.basisFun K ι).sum_repr x, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.basisFun_repr, smul_eq_mul]
    dsimp [x, c]
    ring
  have hzero : (∑ i : Subtype (fun i => ¬ P i), c i * a i * z i ^ n) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have hi : c i = 0 := not_ne_iff.mp i.property
    rw [hi, zero_mul, zero_mul]
  rw [← Fintype.sum_subtype_add_sum_subtype P, hzero, add_zero, hvan] at hsum
  apply hn
  simpa only [powerSum, map_sum, map_mul, map_pow, map_zero] using congrArg σ hsum

end AP
