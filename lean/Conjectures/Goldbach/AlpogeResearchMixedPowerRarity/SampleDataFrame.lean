import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear
import Conjectures.Goldbach.PolynomialTripleCollisions.RowFields
import Conjectures.Goldbach.PolynomialTripleCollisions.Grid
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.DenseBasisGround

/- SampleDefs -/
section

namespace MixPow
open BLLarge Filter

noncomputable section

abbrev PairRow (R : Type) := Fin 2 × Index → R

abbrev side {R : Type} (x : PairRow R) (i : Fin 2) : Index → R :=
  fun j => x (i,j)

abbrev sel (s : Finset Index) : Fin 2 × ↥s → Fin 2 × Index :=
  fun i => (i.1,i.2.val)

abbrev natG (l : Ultrafilter ℕ) (p : ℕ → ℕ) : K l := Germ.ofFun fun k => (p k : ℚ)
abbrev intG (l : Ultrafilter ℕ) (p : ℕ → ℤ) : K l := Germ.ofFun fun k => (p k : ℚ)

variable {l : Ultrafilter ℕ} {X : ℕ → ℕ} {s : Finset Index}

structure Sample (hX : Tendsto X (l : Filter ℕ) atTop) (p a₀ a₁ a₂ : ℕ → ℕ)
    (f : Eqns ↥s (K l)) (x : PairRow (K l)) where
  y : ℕ → PairRow ℚ
  lift : point l y = x
  D : Fin 2 → ℕ → ℤ
  Δ : Fin 2 → (↥s → Col) → ℕ → ℤ
  bounded : ∀ i j, x (i,j) ∈ BLHeight.growthField hX
  boundD : ∀ i, intG l (D i) ∈ BLHeight.growthField hX
  boundΔ : ∀ i J, intG l (Δ i J) ∈ BLHeight.growthField hX
  regular : ∀ i, Regular f (proj s (side x i)) (cols (side x i))
  ratio : ∀ i J, ((chart s f (side x i)).submatrix id J).det =
    intG l (Δ i J) / intG l (D i)
  valid : ∀ᶠ k in (l : Filter ℕ), ∀ i, Valid (X k) (side (y k) i)
  prime : ∀ᶠ k in (l : Filter ℕ), ∀ i, ¬(p k : ℤ) ∣ D i k
  cop : ∀ᶠ k in (l : Filter ℕ), ∀ i, ∀ q : ℕ, q.Prime → ∃ J, ¬(q : ℤ) ∣ Δ i J k
  high : ∀ᶠ k in (l : Filter ℕ), ∀ i, High (X k) (side (y k) i) (fun J => Δ i J k)
  cong : ∀ᶠ k in (l : Filter ℕ), p k ∣
    a₀ k + a₁ k * (y k (0,none)).num.natAbs + a₂ k * (y k (1,none)).num.natAbs

structure Params (hX : Tendsto X (l : Filter ℕ) atTop) (p a₀ a₁ a₂ : ℕ → ℕ)
    (f : Eqns ↥s (K l)) (C : IntermediateField ℚ (K l)) : Prop where
  fg : C.FG
  bound : C ≤ BLHeight.growthField hX
  hP : natG l p ∈ C
  h₀ : natG l a₀ ∈ C
  h₁ : natG l a₁ ∈ C
  h₂ : natG l a₂ ∈ C
  coeff : ∀ j m, (f j).coeff m ∈ C

end
end MixPow

end

/- SampleParams -/
section

/-! A field of definition for the sampled equations and the four parameters.
The finite coefficient construction follows BLBasisPick.field_of_relations
in PolynomialTripleCollisions.RowFields. The polynomial bound for the prime
and residues adapts BLPrime.select_nat in PolynomialTripleCollisions.Grid
to an arbitrary positive exponent. -/

namespace MixPow

open BLLarge Filter
open scoped Topology

variable {l : Ultrafilter ℕ} {X p a₀ a₁ a₂ : ℕ → ℕ} {s : Finset Index}
  {F : Eqns ↥s (K l)} {δ C' : ℝ}

private theorem sample_germ_mem (hX : Tendsto X (l : Filter ℕ) atTop) (hδ : 0 < δ)
    (hp : ∀ᶠ k in (l : Filter ℕ), (p k : ℝ) ≤ C' * (X k : ℝ) ^ (1 + δ))
    (b : ℕ → ℕ) (hb : ∀ᶠ k in (l : Filter ℕ), b k ≤ p k) :
    natG l b ∈ BLHeight.growthField hX := by
  have hx : Tendsto (fun k => (X k : ℝ)) (l : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.comp hX
  have ht := (tendsto_rpow_atTop (show 0 < 1 + δ by positivity)).comp hx
  let d := ⌈2 * (1 + δ)⌉₊
  have hbd : ∀ᶠ k in (l : Filter ℕ), b k ≤ X k ^ d := by
    filter_upwards [hb, hp, hx.eventually_gt_atTop 1, ht.eventually_ge_atTop C']
      with k hbk hpk hk hck
    have h := (BLPrime.power_window (θ := 1 + δ) hk hck hpk).trans
      (Real.rpow_le_rpow_of_exponent_le hk.le (Nat.le_ceil _))
    rw [Real.rpow_natCast] at h
    exact hbk.trans (by exact_mod_cast h)
  apply (BLHeight.mem_growthField_iff hX (fun k => (b k : ℚ))).mpr
  have h := BLHeight.Bounded.int (a := fun k => (b k : ℤ)) hX (d := d)
    (by simpa only [Int.natAbs_natCast] using hbd)
  simpa only [Int.cast_natCast] using h

theorem sample_params (hX : Tendsto X (l : Filter ℕ) atTop)
    (hδ : 0 < δ) (hC : 0 < C')
    (hp : ∀ᶠ k in (l : Filter ℕ), (p k).Prime ∧
      (X k : ℝ) ^ (1 + δ) < p k ∧ (p k : ℝ) ≤ C' * (X k : ℝ) ^ (1 + δ) ∧
      a₀ k < p k ∧ a₁ k < p k ∧ a₂ k < p k)
    (hF : ∀ j m, (F j).coeff m ∈ BLHeight.growthField hX) :
    (∃ C : IntermediateField ℚ (K l), Params hX p a₀ a₁ a₂ F C) ∧
    Tendsto (fun k => Real.log (p k) / Real.log (X k)) (l : Filter ℕ) (𝓝 (1 + δ)) := by
  classical
  constructor
  · have hmem := sample_germ_mem hX hδ (p := p) (C' := C') (hp.mono fun _ h => h.2.2.1)
    let B : Set (K l) := {natG l p, natG l a₀, natG l a₁, natG l a₂}
    let A : Set (K l) := B ∪ ⋃ j, ((F j).coeffs : Set (K l))
    have hB : B.Finite := by simp [B]
    have hA : A.Finite := hB.union (Set.finite_iUnion fun j => (F j).coeffs.finite_toSet)
    let C := IntermediateField.adjoin ℚ A
    have hAC : A ⊆ (C : Set (K l)) := IntermediateField.subset_adjoin ℚ A
    have hBC : B ⊆ (C : Set (K l)) := Set.Subset.trans Set.subset_union_left hAC
    refine ⟨C, IntermediateField.fg_adjoin_of_finite hA, ?_, hBC (by simp [B]),
      hBC (by simp [B]), hBC (by simp [B]), hBC (by simp [B]), ?_⟩
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro x (hx | hx)
      · simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hmem p (Eventually.of_forall fun _ => le_rfl)
        · exact hmem a₀ (hp.mono fun _ h => h.2.2.2.1.le)
        · exact hmem a₁ (hp.mono fun _ h => h.2.2.2.2.1.le)
        · exact hmem a₂ (hp.mono fun _ h => h.2.2.2.2.2.le)
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
        obtain ⟨m, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hj
        exact hF j m
    · intro j m
      by_cases hm : (F j).coeff m = 0
      · rw [hm]
        exact C.zero_mem
      exact hAC (Or.inr (Set.mem_iUnion.mpr ⟨j, MvPolynomial.coeff_mem_coeffs m hm⟩))
  · exact BLPrime.exponent_limit (M := fun k => (X k : ℝ))
      (tendsto_natCast_atTop_atTop.comp hX) hC (hp.mono fun _ h => ⟨h.2.1.le, h.2.2.1⟩)

end MixPow

end

/- SampleMake -/
section

/-! Pass from the selected pairs of rational tuples to samples over the
ultrafilter. Determinants commute with both evaluation and taking germs. -/
namespace MixPow
open Filter BLLarge

private theorem germ_det {ι : Type} [Fintype ι] [DecidableEq ι] {l : Ultrafilter ℕ}
    (A : Matrix ι ι (K l)) (B : ℕ → Matrix ι ι ℚ)
    (h : ∀ i j, A i j = Germ.ofFun (fun k => B k i j)) :
    A.det = Germ.ofFun (fun k => (B k).det) := by
  let P : Matrix ι ι (ℕ → ℚ) := Matrix.of fun i j k => B k i j
  let π : (ℕ → ℚ) →+* K l := Germ.coeRingHom (l : Filter ℕ)
  have hA : A = π.mapMatrix P := by
    ext i j
    exact h i j
  have hB (k : ℕ) : P.det k = (B k).det := by
    exact (Pi.evalRingHom (fun _ : ℕ => ℚ) k).map_det P
  rw [hA, ← RingHom.map_det]
  exact congrArg π (funext hB)

theorem sample_make {l : Ultrafilter ℕ} {X : ℕ → ℕ} {s : Finset Index}
    {F : Eqns ↥s (K l)} {f : ℕ → Eqns ↥s ℚ}
    {T : ℕ → Finset (Index → ℚ)} {S : ℕ → Finset (PairRow ℚ)}
    {p a₀ a₁ a₂ : ℕ → ℕ} {D : ℕ → (Index → ℚ) → ℤ}
    {Δ : ℕ → (Index → ℚ) → (↥s → Col) → ℤ} {C : ℕ}
    (hX : Tendsto X (l : Filter ℕ) atTop)
    (hch : ∀ z : ℕ → Index → ℚ, ∀ i j, chart s F (point l z) i j =
      Germ.ofFun (fun k => chart s (f k) (z k) i j))
    (hreg : ∀ z ∈ points l T, Regular F (proj s z) (cols z))
    (good : ∀ᶠ k in (l : Filter ℕ), ∀ z ∈ T k,
      Valid (X k) z ∧ Primitive (chart s (f k) z) (D k z) (Δ k z) ∧
        High (X k) z (Δ k z) ∧ (D k z).natAbs ≤ (X k)^C ∧
        ∀ J, (Δ k z J).natAbs ≤ (X k)^C)
    (hhit : ∀ᶠ k in (l : Filter ℕ), ∀ w ∈ S k,
      (∀ j, side w j ∈ T k ∧ ¬(p k:ℤ) ∣ D k (side w j)) ∧
        p k ∣ a₀ k + a₁ k * (w (0,none)).num.natAbs + a₂ k * (w (1,none)).num.natAbs) :
    ∀ x ∈ points l S, Nonempty (Sample hX p a₀ a₁ a₂ F x) := by
  rintro _ ⟨y, hy, rfl⟩
  have hit := (hhit.and hy).mono fun k h => h.1 (y k) h.2
  have hT (i : Fin 2) : side (point l y) i ∈ points l T :=
    ⟨fun k => side (y k) i, hit.mono (fun _ h => (h.1 i).1), rfl⟩
  have allgood := (good.and hit).mono fun k h i =>
    h.1 (side (y k) i) (h.2.1 i).1
  have hv := good.mono fun _ h z hz => (h z hz).1
  refine ⟨{
    y := y
    lift := rfl
    D := fun i k => D k (side (y k) i)
    Δ := fun i J k => Δ k (side (y k) i) J
    bounded := fun i j => points_mem_growthField hX hv _ (hT i) j
    boundD := ?_
    boundΔ := ?_
    regular := fun i => hreg _ (hT i)
    ratio := ?_
    valid := allgood.mono fun _ h i => (h i).1
    prime := hit.mono fun _ h i => (h.1 i).2
    cop := allgood.mono fun _ h i => (h i).2.1.cop
    high := allgood.mono fun _ h i => (h i).2.2.1
    cong := hit.mono fun _ h => h.2
  }⟩
  · intro i
    exact (BLHeight.mem_growthField_iff hX _).mpr
      (BLHeight.Bounded.int hX (d := C) (allgood.mono fun _ h => (h i).2.2.2.1))
  · intro i J
    exact (BLHeight.mem_growthField_iff hX _).mpr
      (BLHeight.Bounded.int hX (d := C) (allgood.mono fun _ h => (h i).2.2.2.2 J))
  · intro i J
    refine (germ_det ((chart s F (side (point l y) i)).submatrix id J) (fun k => (chart s (f k) (side (y k) i)).submatrix id J)
      (fun a b => hch (fun k => side (y k) i) a (J b))).trans ?_
    exact Germ.coe_eq.mpr (allgood.mono fun _ h => (h i).2.1.ratio J)

end MixPow

end

/- SampleDataFrame -/
section

/-! Algebraicity over selected slots. The argument by adjoining one variable
adapts BLBasisPick.Relations.algebraic in Goldbach-Proofs,
PolynomialTripleCollisions.RowFields (Apache-2.0). -/
namespace MixPow
open BLLarge Filter MvPolynomial

variable {l : Ultrafilter ℕ} {X p a₀ a₁ a₂ : ℕ → ℕ}
  {hX : Tendsto X (l : Filter ℕ) atTop}
  {s : Finset Index} {f : Eqns ↥s (K l)} {C : IntermediateField ℚ (K l)}

theorem Params.polys (W : Params hX p a₀ a₁ a₂ f C) :
    ∃ g : Eqns ↥s C, ∀ c, MvPolynomial.map (algebraMap C (K l)) (g c) = f c := by
  have hf (c : Col) : f c ∈ Set.range (MvPolynomial.map (algebraMap C (K l))) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_coeffs_iff.mp hy
    exact ⟨⟨_, W.coeff c i⟩, rfl⟩
  choose g hg using hf
  exact ⟨g,hg⟩

private theorem regular_algebraic (W : Params hX p a₀ a₁ a₂ f C)
    {t : ↥s → K l} {z : Col → K l} (hr : Regular f t z)
    (hi : AlgebraicIndependent C t) (c : Col) :
    IsAlgebraic (IntermediateField.adjoin C (Set.range t)) (z c) := by
  obtain ⟨g, hg⟩ := W.polys
  apply IntermediateField.isAlgebraic_adjoin_iff.mpr
  by_contra ht
  have ho := (hi.option_iff_transcendental (z c)).mpr ht
  have hz : g c = 0 := by
    apply ho.eq_zero_of_aeval_eq_zero
    rw [aeval_def, eval₂_eq_eval_map, hg]
    exact hr.zero c
  have hn := hr.nz c
  rw [← hg c, hz, map_zero, map_zero, map_zero] at hn
  exact hn rfl

variable {I : Type} {m : ℕ} {t₀ : I → C} {x : Fin m → PairRow (K l)}

theorem sample_frame (W : Params hX p a₀ a₁ a₂ f C)
    {k₀ : ↥s} (hk : k₀.val = none)
    (S : ∀ r : Fin m, Sample hX p a₀ a₁ a₂ f (x r))
    (hb : IsTranscendenceBasis ℚ t₀)
    (hi : AlgebraicIndependent C (fun ij : (Fin 2 × ↥s) × Fin m => x ij.2 (sel s ij.1))) :
    Nonempty (BLRowsFrame.Frame C t₀ x (sel s)) := by
  refine BLRowsFrame.build W.fg (le_refl C) hb hi ?_
  rintro r ⟨i, _ | c⟩
  · let B := IntermediateField.adjoin C (Set.range fun j => x r (sel s j))
    have hmem : x r (i,none) ∈ B :=
      IntermediateField.subset_adjoin _ _ ⟨(i,k₀), by simp [sel,hk]⟩
    exact isAlgebraic_algebraMap (A := K l) (⟨_, hmem⟩ : B)
  · have h : AlgebraicIndependent C (proj s (side (x r) i)) :=
      hi.comp (fun k => ((i,k),r)) (by intro u v e; exact congrArg (fun a => a.1.2) e)
    refine BLRowsFrame.enlarge (le_refl C) ?_
      (regular_algebraic W ((S r).regular i) h c)
    rintro _ ⟨k,rfl⟩
    exact ⟨(i,k),rfl⟩

end MixPow

end
