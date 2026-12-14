import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.BadSelectGerm
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.IncidenceCount

/- BadSelect -/
section

/-! Short integer normals on a fixed regular chart cannot occur
at a positive proportion of the target scale. -/

open Filter MvPolynomial BLLarge
open scoped Classical
noncomputable section
namespace MixPow

theorem not_dense_bad {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ} {T : ℕ → Finset (Index → ℚ)}
    {s : Finset Index} {f : ℕ → Eqns ↥s ℚ} {U : Finset (Option ↥s →₀ ℕ)} {F : Eqns ↥s (K l)}
    (hδ : 0 < δ) (hX : Tendsto X (l : Filter ℕ) atTop)
    (hf : ∀ᶠ k in (l : Filter ℕ), ∀ j, (f k j).support ⊆ U)
    (hi : ∀ᶠ k in (l : Filter ℕ), Set.InjOn (fun x : Index → ℚ => x none) (T k))
    (ht : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ T k, Valid (X k) x ∧
      Regular (f k) (proj s x) (cols x) ∧ Bad (X k) s (f k) x)
    (hreg : ∀ x ∈ points l T, Regular F (proj s x) (cols x))
    (hch : ∀ x : ℕ → Index → ℚ, ∀ i j, chart s F (point l x) i j =
       Germ.ofFun (fun k => chart s (f k) (x k) i j)) : ¬ DenseSize l X δ T := by
  intro hT
  let u (k : ℕ) (x : Index → ℚ) : Slot → ℤ :=
    if h : Bad (X k) s (f k) x then Classical.choose h else 0
  have hu (k : ℕ) (x : Index → ℚ) (h : Bad (X k) s (f k) x) :
      u k x ≠ 0 ∧ (∀ i, |u k x i| ≤ (rad (X k):ℤ)) ∧
      Normal (fun i => x (some (.inl i))) (fun i => x (some (.inr i)))
        (fun i => (u k x i:ℚ)) (chart s (f k) x) := by
    simpa only [u, dite_eq_left h] using Classical.choose_spec h
  refine BadSelect.obstruction (T := T) (f := f) hX (fun k x i => (u k x i:ℚ))
    ?_ hreg hch ?_
  · filter_upwards [ht] with k hk
    intro x hx
    exact ⟨(hk x hx).1, (hu k x (hk x hx).2.2).2.2⟩
  · refine BadSelect.dense_image hδ hX hT (fun k x => ins (rho x) (fun i => (u k x i:ℚ))) ?_
    intro D
    obtain ⟨C,hC⟩ := incidence_count s U D
    refine ⟨C,?_⟩
    filter_upwards [hf,hi,ht] with k hk hinj hx
    intro P hp hd hz
    apply hC (X k) (f k) P (u k) (T k) hk hp hd hinj
    intro x hxt
    obtain ⟨hv,hr,hb⟩ := hx x hxt
    obtain ⟨hu0,hub,hun⟩ := hu k x hb
    exact ⟨hv,hr,hu0,hub,hun,hz x hxt⟩

end MixPow
end

end
