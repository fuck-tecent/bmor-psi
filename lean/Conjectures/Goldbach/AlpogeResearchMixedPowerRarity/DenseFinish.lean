import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.ChartAdapt
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.BadSelect

/- DenseFinish -/
section

/-! Passage to a stable dense subset and removal of the two exceptional loci.
The ultrafilter selection in regular_at_points follows the argument of BLLarge.Represents.mem_ideal_iff
in Goldbach-Proofs, PolynomialTripleCollisions.RowFields (Apache-2.0). -/
noncomputable section
namespace MixPow
open BLLarge Filter
open scoped Classical

variable {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ} {T : ℕ → Finset (Index → ℚ)}
  {s : Finset Index} {F : Eqns ↥s (K l)} {f : ℕ → Eqns ↥s ℚ}

private theorem regular_at_points (hreg : ∀ x ∈ points l T, Regular F (proj s x) (cols x))
    (hr : ∀ x : ℕ → Index → ℚ, Regular F (proj s (point l x)) (cols (point l x)) ↔
      ∀ᶠ k in (l : Filter ℕ), Regular (f k) (proj s (x k)) (cols (x k))) :
    ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ T k, Regular (f k) (proj s x) (cols x) := by
  by_contra hn
  have he : ∀ᶠ k in (l : Filter ℕ), ∃ x ∈ T k, ¬Regular (f k) (proj s x) (cols x) := by
    simpa only [not_forall, exists_prop] using Ultrafilter.eventually_not.mpr hn
  let x := fun k => if h : ∃ x ∈ T k, ¬Regular (f k) (proj s x) (cols x) then h.choose else 0
  have hx : ∀ᶠ k in (l : Filter ℕ), x k ∈ T k ∧ ¬Regular (f k) (proj s (x k)) (cols (x k)) := by
    filter_upwards [he] with k h
    simpa only [x, dite_eq_left h] using h.choose_spec
  have hz := (hr x).mp (hreg _ ⟨x,hx.mono fun _ h => h.1,rfl⟩)
  obtain ⟨k,h₁,h₂⟩ := (hx.and hz).exists
  exact h₁.2 h₂

theorem dense_contra (hδ : 0 < δ) (hX : Tendsto X (l : Filter ℕ) atTop)
    (hl : DenseSize l X δ T)
    (hi : ∀ᶠ k in (l : Filter ℕ), Set.InjOn (fun x : Index → ℚ => x none) (T k))
    (hv : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ T k, Valid (X k) x) : False := by
  obtain ⟨E,hb,hst⟩ := hl.extract
  have hsub : ∀ k, cut l T E k ⊆ T k := fun _ => Finset.filter_subset _ _
  have hic : ∀ᶠ k in (l : Filter ℕ), Set.InjOn (fun x : Index → ℚ => x none) (cut l T E k) :=
    hi.mono fun k h => h.mono (hsub k)
  have hvc : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ cut l T E k, Valid (X k) x :=
    hv.mono fun k h x hx => h x (hsub k hx)
  obtain ⟨s,F,U,hn,hd,_,hcoeff,hu,hlu,hiu,hreg⟩ := dense_basis hb hst hX hδ hic hvc
  have hdU := (dense_iff_of_ideal hiu s).mpr hd
  have htU := hst.restrict (Eventually.of_forall hu) hlu
  have hiU : ∀ᶠ k in (l : Filter ℕ), Set.InjOn (fun x : Index → ℚ => x none) (U k) :=
    hic.mono fun k h => h.mono (hu k)
  have hvU : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ U k, Valid (X k) x :=
    hv.mono fun k h x hx => h x (hsub k (hu k hx))
  let k₀ : ↥s := ⟨none,hn⟩
  obtain ⟨f,V,hf,hr,hch⟩ := chart_germ l s F
  have hrU := regular_at_points hreg hr
  let B := fun k => (U k).filter (Bad (X k) s (f k))
  have hB : ∀ k, B k ⊆ U k := fun _ => Finset.filter_subset _ _
  have hbad : ¬DenseSize l X δ B := by
    refine not_dense_bad hδ hX (Eventually.of_forall hf)
      (hiU.mono fun k h => h.mono (hB k)) ?_ ?_ hch
    · filter_upwards [hvU,hrU] with k hv' hr' x hx
      exact ⟨hv' x (hB k hx),hr' x (hB k hx),(Finset.mem_filter.mp hx).2⟩
    · exact fun x hx => hreg x (points_mono (Eventually.of_forall hB) hx)
  have hva := not_dense_unadapted hδ hX htU hlu hdU k₀ rfl hvU F hreg f hch
  let _ : DecidableEq (Index → ℚ) := Classical.typeDecidableEq _
  let W : ℕ → Finset (Index → ℚ) := fun k => U k \ B k
  have hw : DenseSize l X δ W := (hlu.or_sdiff hB).resolve_left hbad
  let A := fun k => (W k).filter fun x => ¬Adapted s k₀ x (chart s (f k) x)
  have hA : ∀ k, A k ⊆ W k := fun _ => Finset.filter_subset _ _
  have hsmall : ¬DenseSize l X δ A := by
    intro h
    apply hva
    refine h.mono (Eventually.of_forall fun k x hx => ?_)
    obtain ⟨hx',ha⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset hx',ha⟩
  let Z := fun k => W k \ A k
  have hz : DenseSize l X δ Z := (hw.or_sdiff hA).resolve_left hsmall
  have hzu : ∀ᶠ k in (l : Filter ℕ), Z k ⊆ U k :=
    Eventually.of_forall fun _ => Finset.sdiff_subset.trans Finset.sdiff_subset
  have hdZ := (dense_iff_of_ideal (htU Z hzu hz) s).mpr hdU
  refine chart_finish hδ hX (htU.restrict hzu hz) hz hdZ
    ((hiU.and hzu).mono fun _ h => h.1.mono h.2) hcoeff k₀ rfl ?_
    (fun x hx => hreg x (points_mono hzu hx)) hch
  filter_upwards [hvU] with k h x hx
  obtain ⟨hw',ha⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hu',hb'⟩ := Finset.mem_sdiff.mp hw'
  exact ⟨h x hu',Classical.byContradiction fun hn => ha (Finset.mem_filter.mpr ⟨hw',hn⟩),
    fun hb => hb' (Finset.mem_filter.mpr ⟨hu',hb⟩)⟩

end MixPow
end

end
