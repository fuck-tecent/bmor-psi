import Mathlib
import Conjectures.Erdos.MerelEndomorphismInvariance.Field
import Conjectures.Erdos.MerelEndomorphismInvariance.Smooth
import Conjectures.Erdos.MerelEndomorphismInvariance.DenseFinite

namespace EIDLocalSeparated

open CategoryTheory AlgebraicGeometry

noncomputable abbrev base (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] : Test K :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))

lemma repeat_period {α : Type*} {y : ℕ → α} {r : ℕ}
    (hy : ∀ i, y (i+r) = y i) (m i : ℕ) : y (i + m*r) = y i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,← Nat.add_assoc,hy,ih]

lemma synchronize {A : Type*} (Y : A → Type*) (u : ∀ a, ℕ → Y a)
    (hp : ∀ a, ∃ r : ℕ, 0 < r ∧ ∀ n, u a (n+r) = u a n) (t : Finset A) :
    ∃ r : ℕ, 0 < r ∧ ∀ a ∈ t, ∀ n, u a (n+r) = u a n := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨q,hq,h'⟩ := hp a
    refine ⟨r*q,Nat.mul_pos hr hq,?_⟩
    intro x hx n
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact repeat_period h' r n
    · rw [Nat.mul_comm]
      exact repeat_period (h x hx) q n

variable {K Ω : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic ℚ Ω]

noncomputable def shift {Y q : Test K} (a : Y ⟶ q) (h : q ⟶ q) : ℕ → (Y ⟶ q) :=
  Nat.rec (motive := fun _ => Y ⟶ q) a (fun _ p => p ≫ h)

lemma shift_step {Y q : Test K} (a : Y ⟶ q) (h : q ⟶ q) (n : ℕ) :
    shift a h (n+1) = shift a h n ≫ h := rfl

lemma shift_pre {Y q Z : Test K} (a : Y ⟶ q) (h : q ⟶ q) (c : Z ⟶ Y) (n : ℕ) :
    c ≫ shift a h n = shift (c ≫ a) h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shift_step,shift_step,← Category.assoc,ih]

set_option maxHeartbeats 3000000 in
lemma periodic_fiber (X Y : Test K) [IsProper X.hom]
    (p : Y ⟶ base K Ω) [IsProper p.left] [Smooth p.left] (x : Y ⟶ X)
    (h : base K Ω ⟶ base K Ω)
    (f : ∀ T : Test K, (T ⟶ base K Ω) → (T ⟶ X) → (T ⟶ X))
    (hf : ∀ (T U : Test K) (u : T ⟶ U) (a : U ⟶ base K Ω) (z : U ⟶ X),
       u ≫ f U a z = f T (u ≫ a) (u ≫ z)) :
    ∃ r : ℕ, 0 < r ∧ ∀ n, f Y (shift p h (n+r)) x = f Y (shift p h n) x := by
  classical
  let q := base K Ω
  let V (z : Y.left) := Y.left.residueField z
  let γ (z : Y.left) := Y.left.fromSpecResidueField z
  let U (z : Y.left) := Spec (V z) ⟶ X.left
  let seq (z : Y.left) (n : ℕ) : U z := γ z ≫ (f Y (shift p h n) x).left
  have hpoint (z : Y.left) : ∃ r : ℕ, 0 < r ∧ ∀ n, seq z (n+r) = seq z n := by
    let k := Spec.preimage (γ z ≫ Y.hom)
    let A := Over.mk (Spec.map k)
    let c : A ⟶ Y := Over.homMk (γ z) (Spec.map_preimage _).symm
    let b : CommRingCat.of Ω ⟶ V z := Spec.preimage (c ≫ p).left
    let σ : CommRingCat.of Ω ⟶ CommRingCat.of Ω := Spec.preimage h.left
    obtain ⟨E,eF,v,τ,hτ,ht⟩ := periodic_extension (Ω := Ω) (F := (V z : Type)) b.hom σ.hom
    let w := CommRingCat.ofHom v
    have hs : Spec.map (CommRingCat.ofHom τ) ≫ Spec.map w ≫ (c ≫ p).left =
        Spec.map w ≫ (c ≫ p).left ≫ h.left := by
      have hb : Spec.map b = (c ≫ p).left := Spec.map_preimage _
      have hh : Spec.map σ = h.left := Spec.map_preimage _
      rw [← hb,← hh,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hτ))
    obtain ⟨d,r,h0,hr,hd,hper⟩ := natural_points_periodic X q f hf h
      (F := (V z : Type)) k w τ ht (c ≫ p) hs (c ≫ x)
    have he (n : ℕ) : c ≫ shift p h n = d n := by
      induction n with
      | zero => exact h0.symm
      | succ n ih => rw [shift_step,← Category.assoc,ih,hd]
    refine ⟨r,hr,fun n => ?_⟩
    have hw : c ≫ f Y (shift p h (n+r)) x = c ≫ f Y (shift p h n) x := by
      rw [hf,hf,he,he,hper]
    exact congrArg (fun m : A ⟶ X => m.left) hw
  have : AlgebraicGeometry.IsReduced Y.left := EIDLocalGeometry.reduced_scheme (Ω := Ω) p.left
  have : IsLocallyNoetherian (base K Ω).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of Ω)))
  have : CompactSpace (base K Ω).left :=
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of Ω)))
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    @AlgebraicGeometry.IsNoetherian.mk Y.left (LocallyOfFiniteType.isLocallyNoetherian p.left)
      (QuasiCompact.compactSpace_of_compactSpace p.left)
  obtain ⟨D,hD⟩ := dense_finite Y.left
  obtain ⟨r,hr,hr'⟩ := synchronize U seq hpoint D
  refine ⟨r,hr,fun n => Over.OverMorphism.ext ?_⟩
  exact ext_of_fromSpecResidueField_eq _ _ X.hom (↑D : Set Y.left) hD
    (fun z hz => hr' z hz n) ((Over.w _).trans (Over.w _).symm)

end EIDLocalSeparated
