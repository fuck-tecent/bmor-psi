import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Cs060
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Zero064

-- Fixed-residue adaptation of CsSpectral.
noncomputable section
open Finset Filter Real TwinSwitch.Disp
open scoped Classical
namespace Pascal

theorem rectangle_of_spectral (A J B : ℕ) {a : ℕ} (ha : 0 < a) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ K₀ U : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ᶠ H : ℕ in atTop,
    ∀ M N Q R S : ℕ, 0 < M → 0 < N → M*N ≤ H → 0 < Q → 0 < R → 0 < S →
    4*(R*S) ≤ H → (Q:ℝ)*(H:ℝ)^η ≤ N → (Q:ℝ)*R*S*(H:ℝ)^(10*δ) ≤ M →
    ∀ {ι : Type} [DecidableEq ι] (I : Finset ι) (mods : ι → Finset ℕ),
    (I.card:ℝ) ≤ (H:ℝ)^(δ/2) →
    (∀ b ∈ I, mods b ⊆ Icc Q (2*Q)) →
    (∀ b ∈ I, ∀ q ∈ mods b, q.Coprime a) →
    (∀ q ∈ Icc Q (2*Q), ((I.filter (fun b => q ∈ mods b)).card:ℝ) ≤
      (q.divisors.card:ℝ)^B) →
    ∀ (β : ι → ℕ → ℂ) (G F : ℕ → ℝ), (∀ b ∈ I, ColumnWeight H R S J K (β b)) →
    (∀ b ∈ I, ∀ t ∈ bulkT R S, β b t ≠ 0 → t.Coprime a) →
    (∀ m ∈ Ioc M (2*M), |G m| ≤ (log H*(m.divisors.card:ℝ))^6) →
    ShortWeight H N K F → Prime.SW H N U 2 U F →
    (∀ b ∈ I, (∑ q ∈ mods b,
      ‖weightedPairs N (bulkT R S) (β b) F q (pairCount a M) -
        Zero.goodZero M N (bulkT R S) (β b) F q‖) ≤ (M:ℝ)*N^2/(Q*(H:ℝ)^δ)) →
    (∑ b ∈ I,∑ q ∈ mods b, ‖∑ t ∈ bulkT R S,
      β b t * (Prime.rectangle a (q*t) M N G F:ℂ)‖) ≤ (H:ℝ)/log H ^ A := by
  obtain ⟨K₁,V,hcs⟩ := rectangle_of_variance A J B
  obtain ⟨K₂,hv⟩ := Zero.eventually_variance V J B ha hη hδ
  refine ⟨max K₁ K₂,Zero.varianceSWCut V J B,?_⟩
  intro K hK
  filter_upwards [hcs K ((le_max_left ..).trans hK),hv K ((le_max_right ..).trans hK)]
    with H hc he
  intro M N Q R S hM hN hmn hQ hR hS htop hgeom hsep ι _ I mods hI hW hqa hmult
    β G F hβ hβa hG hF hsw hs
  have hNH := (Nat.le_mul_of_pos_left N hM).trans hmn
  have hone := one_le_rpow (Nat.one_le_cast.mpr (hN.trans_le hNH)) hη.le
  have hQH : Q ≤ H :=
    (Nat.cast_le.mp ((le_mul_of_one_le_right (Nat.cast_nonneg Q) hone).trans hgeom)).trans hNH
  exact hc a M N Q R S hM hN hmn hQ hQH htop I mods hW hmult β G F hβ hG hF.size
    (he M N Q R S hM hN hmn hQ hR hS htop hgeom hsep I mods hI hW hqa hmult β F
      hβ hβa hF hsw hs)

end Pascal
end
