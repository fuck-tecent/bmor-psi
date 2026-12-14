import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightDescent
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.ArtinHasse

/-!
# The rank-eight separation criterion

A change of basis followed by residue reduction sends each differential
subspace to a simultaneous invariant subspace of the two leading operators.
This construction preserves dimensions and inclusions. The classification of
those invariant subspaces therefore excludes middle rank and proper chains.
-/

noncomputable section

namespace Dwork.FKM.Reduction
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {r : PosReal}

private lemma cast_ne {n : ℕ} (hn : 0 < n) (h : n < p) :
    (n : FractionRing (Polynomial (PadicResField p))) ≠ 0 := by
  have hcop : p.Coprime n :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdiv => h.not_ge (Nat.le_of_dvd hn hdiv)
  have hnorm : ‖(n : ℂ_[p])‖ = 1 := by
    have hh := norm_ratCast_padicComplex (p := p) (n : ℚ)
    rw [Rat.cast_natCast, Rat.cast_natCast] at hh
    rw [hh, Padic.norm_natCast_eq_one_iff]
    exact hcop
  have hres : resMk p (n : padicIntSubring p) ≠ 0 := by
    rw [Ne, resMk_eq_zero_iff]
    simpa only [Subring.coe_natCast, hnorm] using lt_irrefl (1 : ℝ)
  have hne : (n : PadicResField p) ≠ 0 := by simpa only [map_natCast] using hres
  have hh := (algebraMap (PadicResField p)
    (FractionRing (Polynomial (PadicResField p)))).injective.ne hne
  simpa only [map_natCast, map_zero] using hh

private lemma regular_x {k : Type*} [Field k] {c : k} (hc : c ≠ 0) (hc' : c ≠ 1)
    (h5 : (5 : FractionRing (Polynomial k)) ≠ 0) :
    Regular (algebraMap (Polynomial k) (FractionRing (Polynomial k)) Polynomial.X)
      (algebraMap (Polynomial k) (FractionRing (Polynomial k)) (Polynomial.C c)) := by
  have hinj := IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k))
  refine ⟨(map_ne_zero_iff _ hinj).mpr Polynomial.X_ne_zero,
    (map_ne_zero_iff _ hinj).mpr (Polynomial.C_ne_zero.mpr hc), h5, ?_, ?_⟩
  · simpa only [map_pow] using irreducible_monomial (by decide : 2 ≤ 6) (pow_ne_zero 4 hc)
  · simpa only [map_sub, map_one] using
      irreducible_monomial (by decide : 2 ≤ 2) (sub_ne_zero.mpr hc'.symm)

/-- For a large prime, the first two terms of the normalized rank-eight
connection exclude four-dimensional stable subspaces and nested nonzero
proper stable subspaces. No linearity assumption on L is required. -/
theorem separated (hp : 101 < p)
    (G : Matrix (Fin 8) (Fin 8) (TateDisk p r))
    (γ : ℂ_[p]) (hγ : ‖γ‖ * r.1 = 1)
    (t l d : tateFracValSubring p r) (c : PadicResField p)
    (ht : redFrac γ hγ t = algebraMap (Polynomial (PadicResField p))
      (FractionRing (Polynomial (PadicResField p))) Polynomial.X)
    (hl : redFrac γ hγ l = algebraMap (Polynomial (PadicResField p))
      (FractionRing (Polynomial (PadicResField p))) (Polynomial.C c))
    (hc : c ≠ 0) (hc' : c ≠ 1)
    (hd : d ≠ 0) (hd' : redFrac γ hγ d = 0)
    (e : (Fin 8 → FractionRing (TateDisk p r)) ≃ₗ[FractionRing (TateDisk p r)]
      (Fin 8 → FractionRing (TateDisk p r)))
    (L : (Fin 8 → FractionRing (TateDisk p r)) → (Fin 8 → FractionRing (TateDisk p r)))
    (hstable : ∀ W, Stable G W → ∀ y ∈ W.map e.toLinearMap, L y ∈ W.map e.toLinearMap)
    (hexp : ∀ y : Fin 8 → tateFracValSubring p r, ∃ z : Fin 8 → tateFracValSubring p r,
      redFrac γ hγ ∘ z = 0 ∧
      L ((tateFracValSubring p r).subtype ∘ y) =
        (tateFracValSubring p r).subtype ∘ ((first t l + d • next t l) *ᵥ y + d • z)) :
    Separated G := by
  let K := FractionRing (TateDisk p r)
  let F := FractionRing (Polynomial (PadicResField p))
  let ρ := redFrac γ hγ
  let ι := (tateFracValSubring p r).subtype
  let V := fun W : Submodule K (Fin 8 → K) => shadow ι ρ (W.map e.toLinearMap)
  have hreg : Regular (ρ t) (ρ l) := by
    unfold ρ
    rw [ht, hl]
    exact regular_x hc hc' (by
      simpa only [Nat.cast_ofNat] using cast_ne (by decide : 0 < 5) (by omega : 5 < p))
  have h55 : (55:F) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using cast_ne (by decide : 0 < 55) (by omega : 55 < p)
  have hi : ι d ≠ 0 := fun h => hd (Subtype.ext h)
  have hrank (W : Submodule K (Fin 8 → K)) : Module.finrank F (V W) = Module.finrank K W :=
    (finrank_shadow γ hγ (W.map e.toLinearMap)).trans (e.finrank_map_eq W)
  have hbot (W : Submodule K (Fin 8 → K)) (hw : W ≠ ⊥) : V W ≠ ⊥ := by
    intro he
    apply hw
    apply Submodule.finrank_eq_zero.mp
    rw [← hrank, he]
    simp
  have htop (W : Submodule K (Fin 8 → K)) (hw : W ≠ ⊤) : V W ≠ ⊤ := by
    intro he
    apply hw
    apply Submodule.eq_top_of_finrank_eq
    rw [← hrank, he]
    simp [F]
  have hs (W : Submodule K (Fin 8 → K)) (hw : Stable G W) :
      Preserves (V W) (first (ρ t) (ρ l)).mulVecLin ∧ Preserves (V W) (turn (ρ t) (ρ l)) := by
    have hstep := liftStep_of_expansion L (hstable W hw) hexp
    exact ⟨hstep.first_stable hd', hstep.turn_stable hd' hi hreg.gap_ne h55⟩
  constructor
  · intro W hb ht' hw
    obtain ⟨hf,hs'⟩ := hs W hw
    rw [← hrank W]
    exact hreg.not_middle hf hs' (hbot W hb) (htop W ht')
  · intro U W hb ht' hu hw hle
    obtain ⟨hfU,htU⟩ := hs U hu
    obtain ⟨hfW,htW⟩ := hs W hw
    have hsub : V U ≤ V W := shadow_mono ι ρ (Submodule.map_mono hle)
    have heq := hreg.comparable hfU htU hfW htW (hbot U hb) (htop W ht') hsub
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [← hrank U, ← hrank W, heq]

end Dwork.FKM.Reduction
