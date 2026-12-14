import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.DenseBasisGround

/- FinishCount -/
section

/-! Convert an unbounded family of exceptions to evaluation points.
Each represented integer gives exactly one point, retaining that integer
in its first coordinate and three distinct choices of the square base. -/

open Filter Finset
namespace MixPow
noncomputable section
open scoped Classical

private def choices (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun a => ∃ b : ℕ, 0 < b ∧ a.Coprime b ∧ a^2 + b^3 = n

private def represented (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => 3 ≤ (choices n).card

private theorem valid_point (X : ℕ) (n : ↥(represented X)) :
    ∃ z : Index → ℚ, z none = (n.val:ℚ) ∧ Valid X z := by
  obtain ⟨hn,hc⟩ := mem_filter.mp n.property
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
  obtain ⟨a⟩ : Nonempty (Fin 3 ↪ ↥(choices n.val)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  have hs (i : Fin 3) : (a i).val ∈ Icc 1 n.val ∧
      ∃ b : ℕ, 0 < b ∧ (a i).val.Coprime b ∧ (a i).val^2 + b^3 = n.val :=
    mem_filter.mp (a i).property
  choose b hb hc' he using fun i => (hs i).2
  refine ⟨pack n.val (fun i => (a i).val) b, rfl,
    n.val, (fun i => (a i).val), b, hlo, hhi, ?_, rfl⟩
  exact ⟨fun i => (mem_Icc.mp (hs i).1).1, hb, hc', he,
    fun _ _ e => a.injective (Subtype.ext e)⟩

private theorem point_set (X : ℕ) :
    ∃ T : Finset (Index → ℚ), T.card = (represented X).card ∧
      Set.InjOn (fun x : Index → ℚ => x none) T ∧ ∀ x ∈ T, Valid X x := by
  choose f hf hv using valid_point X
  have hfst {n m : ↥(represented X)} (he : f n none = f m none) : n = m := by
    rw [hf n,hf m] at he
    exact Subtype.ext (Nat.cast_inj.mp he)
  have hi : Function.Injective f := fun _ _ he => hfst (congrFun he none)
  refine ⟨(represented X).attach.image f, ?_, ?_, ?_⟩
  · rw [card_image_iff.mpr hi.injOn, card_attach]
  · intro z hz z' hz' he
    obtain ⟨n,_,rfl⟩ := mem_image.mp hz
    obtain ⟨m,_,rfl⟩ := mem_image.mp hz'
    exact congrArg f (hfst he)
  · intro z hz
    obtain ⟨n,_,rfl⟩ := mem_image.mp hz
    exact hv n

theorem finish_count (h : ∀ {l : Ultrafilter ℕ} {X : ℕ → ℕ} {δ : ℝ}
    {T : ℕ → Finset (Index → ℚ)}, 0 < δ → Tendsto X (l : Filter ℕ) atTop →
    DenseSize l X δ T →
    (∀ᶠ k in (l : Filter ℕ), Set.InjOn (fun x : Index → ℚ => x none) (T k)) →
    (∀ᶠ k in (l : Filter ℕ), ∀ x ∈ T k, Valid (X k) x) → False) : (by
  classical
  exact
    ∀ ε : ℝ, 0<ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
     let A := (Finset.Icc 1 X).filter fun n =>
       3 ≤ ((Finset.Icc 1 n).filter fun a => ∃ b : ℕ, 0<b ∧ a.Coprime b ∧ a^2+b^3=n).card
     (A.card:ℝ) ≤ (X:ℝ)^((1:ℝ)/2+ε)) := by
  intro ε hε
  change ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ((represented X).card : ℝ) ≤ (X:ℝ)^((1:ℝ)/2+ε)
  by_contra! hbad
  choose X hX hx using hbad
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have ht : Tendsto X (l : Filter ℕ) atTop :=
    (tendsto_atTop_mono (f := id) hX tendsto_id).mono_left (Ultrafilter.of_le _)
  choose T hcard hinj hvalid using fun k => point_set (X k)
  refine h (T := T) hε ht ⟨1, one_pos, Eventually.of_forall fun k => ?_⟩
    (Eventually.of_forall hinj) (Eventually.of_forall hvalid)
  rw [one_mul, hcard]
  exact (hx k).le

end
end MixPow

end
