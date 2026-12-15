import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.JetBoundsPart01
import Conjectures.Erdos.Oai14Beal.JetBoundsPart02
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Erdos.Oai14Beal.SectorTapPart01
import Conjectures.Erdos.Oai14Beal.TranscendencePart01
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Invariant.Galois

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Frobenius.lean -/
section
section
noncomputable section

open NumberField OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Beal

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

def frob : Gal(K/ℚ) := Classical.epsilon fun σ =>
  ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1

theorem frob_spec [IsGalois ℚ K] : ∀ x : 𝓞 K,
    v.abv (frob v x - (x : K) ^ v.resPrime.val) < 1 := by

  have : Finite (𝓞 K ⧸ v.asIdeal) := by
    apply Nat.finite_of_card_ne_zero
    rw [← Ideal.absNorm_eq_natCard]
    rw [v.absNorm_eq]
    exact pow_ne_zero _ v.resPrime.property.ne_zero
  let invariant := Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
  have : Algebra.IsInvariant ℤ (𝓞 K) Gal(K/ℚ) := ⟨fun b hb =>
    invariant.1 b fun g => by
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply ℤ g b).trans
        (congrArg (fun z : 𝓞 K => (z : K)) (hb g))⟩
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  suffices ∃ σ : Gal(K/ℚ), ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1 from
    Classical.epsilon_spec this
  refine ⟨σ, fun x => ?_⟩
  have h := hσ x
  rw [← Ideal.absNorm_eq_natCard] at h
  exact (v.abv_lt_one_iff (σ • x - x ^ v.resPrime.val)).mpr h

end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/JetLaws.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Filter Profile
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

inductive ScaledModel.Feeds (L : ScaledModel v κ) (W : World L.series)
    : Cut → Slot K → ℝ → W.Val (fun _ => 𝓞 K) → Prop where
  | exact {c s t x} : W.HasTapMod c t 0 x → L.Feeds W c s t x
  | add {c s t x y} : L.Feeds W c s t x → L.Feeds W c s t y → L.Feeds W c s t (x + y)
  | smul {c s t x} : L.Feeds W c s t x → ∀ a : 𝓞 K, L.Feeds W c s t (a • x)
  | mul {a : Angle} {s : Slot K} {t h} {x y : W.Val (fun _ => 𝓞 K)}
      (le : 4*t ≤ h)
      (hx : L.RealizesProfile W (.full a.left) ((a.leaf s.band).up 0 h) (s.σ⁻¹ • x))
      (hy : L.RealizesProfile W (.full a.right) ((a.leaf s.band).up 0 h) (s.σ⁻¹ • y)) :
      L.Feeds W a.cut s t (x * y)

namespace ScaledModel

structure TaperPack (L : ScaledModel v κ) (a : Angle) (D : Band)
    (H : ℝ) (N : ℕ) [NeZero N] where

  jet : Gal(K/ℚ) → ℝ → ℝ → Probe L.series a.mid (fun _ => ModO K N)
  floor τ {t u} : 0 ≤ u → u ≤ t → t ≤ H → Probe.tap 0 ≤ jet τ t u
  ceil τ {t u} : 0 ≤ u → u ≤ t → t ≤ H → jet τ t u ≤ Probe.tap (up t)
  stable τ {t u} (c : ModO K N) : 0 ≤ u → u ≤ t → t ≤ H →
    (jet τ t u).pull 0 (fun _ => .mulLeft c) ≤ jet τ t u
  unit τ {t u} (c : 𝓞 K) : v.abv (τ⁻¹ (c:K)) = 1 → 0 ≤ u → u ≤ t → t ≤ H →
    (jet τ t u).pull 0 (fun _ => .mulLeft (modO N c)) = jet τ t u
  supply {W : World L.series} τ {t u l r} (c : 𝓞 K)
      {x y : W.Val (fun _ => 𝓞 K)} :
    L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x) →
    L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 r) (τ⁻¹ • y) →
    0 ≤ u → u ≤ t → t ≤ H →
    0 ≤ l → 0 ≤ r →
    ((t ≤ (1-a.η)/2 * (l+r) ∧ u ≤ (1-a.η)/2 * min l r) ∨
      ((v.resPrime.val : 𝓞 K) ∣ c ∧ u ≤ (1-a.η)/2 * (l+r))) →
    W.Has ((jet τ t u).focus a.all 0) (fun i w => modO N (c * (x i w * y i w)))
  joint {s : Finset Gal(K/ℚ)} (hne : s.Nonempty)
      (t u : Gal(K/ℚ) → ℝ) {d : ℝ} :
    (∀ τ ∈ s, 0 ≤ u τ ∧ u τ ≤ t τ ∧ t τ ≤ H) →
    0 ≤ d →
    (s.sup' hne (fun τ => jet τ (t τ) (u τ))).defect (Probe.tap (up d)) =
      Asymptotic.const L.U (a.ω * D.len *
        ∑ τ ∈ s, (max (t τ - d) 0 + max (u τ - d) 0))

abbrev sweepTile (v : FinPlace K) := ModO K (v.resPrime.val ^ 2)

structure SweepPack (L : ScaledModel v κ) (c : Cut) (P : Band) (H : ℝ) where
  N : ℕ
  [ne : NeZero N]
  jet : Slot K → ℝ → Probe L.series c.J (fun _ => ModO K N)
  floor s {t} : s.band ≤ P → 0 ≤ t → t ≤ H → Probe.tap 0 ≤ jet s t
  ceil s {t} : s.band ≤ P → 0 ≤ t → t ≤ H → jet s t ≤ Probe.tap (up t)
  stable s {t} (a : ModO K N) : s.band ≤ P → 0 ≤ t → t ≤ H →
    (jet s t).pull 0 (fun _ => .mulLeft a) ≤ jet s t
  supply {W : World L.series} s {t} {x : W.Val (fun _ => 𝓞 K)} :
    L.Feeds W c s t x →
    s.band ≤ P → 0 ≤ t → t ≤ H →
    W.Has ((jet s t).focus c.I 0) (fun i w => modO N (x i w))
  defect s {t u} : s.band ≤ P → 0 ≤ u → u ≤ t → t ≤ H →
    (jet s t).defect (jet s u) = Asymptotic.const L.U (c.J.mass * 2 * s.band.len * (t-u))
  joint {s : Finset (Slot K)} {h} (y : sweepTile v → 𝓞 K)
      (lift : ∀ x, modO _ (y x) = x) :
    (∀ i ∈ s, i.band ≤ P) →
    (s : Set (Slot K)).Pairwise (fun i j => i.σ = j.σ →
      Disjoint (i.band : Set ℝ) (j.band : Set ℝ)) →
    0 ≤ h → h ≤ H →
    let tap : Read L.series (fun _ => Env.atom c.J (sweepTile v)) := Read.tap (up h) (fun _ => id)
    (tap ⊔ s.sup (fun i => (jet i H).read (fun _ x => modO N (y x)))).cost =
      tap.cost + Asymptotic.const L.U (c.J.mass * 2 * (∑ i ∈ s, i.band.len) * (H-h))

instance instNumberTheoryBealJetBoundsJetLawsSweepPackne : OAI.fieldType (@SweepPack.ne) := @SweepPack.ne

abbrev overlapCoords (s : Spectral.Input K) := s.Rows ⊕ Fin 2

structure LeafPack (L : ScaledModel v κ) (hk : 0 < κ) (s : Spectral.Input K)
    (I : Sector) (t loss : ℝ) where
  N : ℕ
  [ne : NeZero N]
  probe : Probe L.series I (fun _ => s.Rows → ModO K N)
  floor : Probe.tap 0 ≤ probe
  cap : probe.cap 0 = Asymptotic.const L.U (I.mass *
    (Module.finrank ℚ K * s.band.len * t - 2 * loss))
  supply {W : World L.series} (x : s.Rows → W.Val (fun _ => 𝓞 K))
      (htyped : ∀ i, W.Typed I (x i)) (hfloor : ∀ i, W.At 0 (x i))
      (hp : W.Has probe (fun i w j => modO N (x j i w))) (τ : Gal(K/ℚ)) :
    L.RealizesProfile W (.full I) ((s.band.scale (κ/2) (by positivity)).up 0 t) (τ⁻¹ • x (s.slot τ))

instance instNumberTheoryBealJetBoundsJetLawsLeafPackne : OAI.fieldType (@LeafPack.ne) := @LeafPack.ne

structure FlagOverlap (L : ScaledModel v κ) (hk : 0 < κ) (s : Spectral.Input K)
    (c : Cut) (d U₀ U loss : ℝ) (N : ℕ) [NeZero N] where
  probe : Probe L.series c.J (fun _ => overlapCoords s → ModO K N)
  floor : Probe.tap (up d) ≤ probe
  ceil : probe ≤ Probe.tap (up (d + U))
  le_cap : Asymptotic.const L.U (c.J.mass *
    (Module.finrank ℚ K * (2 * s.band.len * U₀ + (s.flag v).psi s.band +
        2 * s.band.width * s.δ v) -
      2 * s.band.width * Real.log (v.abv (discr K)) -
      4 * loss)) ≤ probe.cap (up d)
  by_marker {W : World L.series} (x : overlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (feed : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ hk⟩ (d+U) (x (.inl (s.slot τ)))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))
  by_taps {W : World L.series} (x : overlapCoords s → W.Val (fun _ => 𝓞 K))
      (basal : ∀ i, W.HasTapMod c d 0 (x i))
      (cipher : ∀ i, W.HasTapMod c (d+U) 0 (x (.inl i) - ∑ j, s.L i j • x (.inr j)))
      (alpha : W.HasTapMod c (d+(U₀ + (s.flag v).w/2)) 0
        (∑ j, (s.flag v).α j • x (.inr j)))
      (beta : W.HasTapMod c (d+(U₀ - (s.flag v).w/2)) 0
        (∑ j, (s.flag v).β j • x (.inr j))) :
    W.Has (probe.focus c.I 0) (fun i w j => modO N (x j i w))

end ScaledModel

variable [IsGalois ℚ K]

class JetAPI (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Prop where
  taper {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      (a : Angle) (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
      (H : ℝ) (pos : 0 < H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
      (N : ℕ) [NeZero N] (dvd : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack a D H N)
  sweep {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      (c : Cut) (P : Band) (simple : P.hi ≤ v.resPrime.val * P.lo)
      (H : ℝ) (pos : 0 < H) :
    Nonempty (L.SweepPack c P H)
  flagOverlap (s : Spectral.Input K) (v : FinPlace K)
      (U₀ : ℝ) (h : (s.flag v).w/2 ≤ U₀) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (L.FlagOverlap hk s c d U₀ U loss N))

  realizesProfile_frob {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      {g : ℝ → ℝ} (hg : Window 0 g)
      (low : ∀ r, 0 < r → r * g r ≤ κ * Real.log v.resPrime.val)
      {W : World L.series} {c : Cut} {x : W.Val (fun _ => 𝓞 K)} :
    L.RealizesProfile W c (fun r => g (v.resPrime.val * r)) x →
    L.RealizesProfile W c g (frob v • x)

  feeds_frob {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      {g : ℝ → ℝ} (hg : Window 0 g)
      {s : Slot K} {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
      (low : ∀ r, 0 < r → r * (g r - a) ≤ κ * (2 * Real.log v.resPrime.val))
      (le : ∀ r, 0 < r → g (v.resPrime.val * r) ≤ s.band.up a t r)
      {W : World L.series} {c : Cut} {x : W.Val (fun _ => 𝓞 K)} :
    L.Feeds W c s t x → W.HasTapMod c a 0 x →
    L.RealizesProfile W c g (frob v • s.σ⁻¹ • x)

  covers {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} (hk : 0 < κ)
      (hu : v.abv (discr K) = 1)
      {ι : Type} [Finite ι] {D : ι → Band} {t : ℝ} (ht : 0 ≤ t)
      (cover : ∀ r : ℝ, 0 < r → ∃ (i : ι) (n : ℤ), (v.resPrime.val : ℝ)^n * r ∈ D i)
      (low : ∀ i, t * (D i).hi ≤ κ * Real.log v.resPrime.val)
      {W : World L.series} {I : Sector} {x : W.Val (fun _ => 𝓞 K)} :
    (∀ (σ : Gal(K/ℚ)) i, L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • x)) →
    W.At (up t) (fun i w => modO v.resPrime.val (x i w))

end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Lower.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus NumberField OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

def emb (v : FinPlace K) (τ : Gal(K/ℚ)) : K →+* ℂ_[v.resPrime] :=
  (algebraMap _ _).comp (v.embedding.comp τ.symm.toRingHom)

theorem emb_apply (v : FinPlace K) (τ : Gal(K/ℚ)) (x : K) :
    emb v τ x = v.embedding (τ⁻¹ x) := rfl

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}

def Realized (F : Frame L.series P b) : Prop :=
  ∀ {n : ℕ}, n ≤ b.shifts → ∀ (τ : Gal(K/ℚ)) (g : Strip b)
    {W : World L.series} (c : Cut) (x : W.Val (fun _ => 𝓞 K)),
    W.Typed c.I x → W.At 0 x →
    (W.Has ((F.ghost (n, emb v τ) c.J g).raw.focus c.I 0)
       (fun i w => F.literal i (modO _ (x i w))) ↔
      L.RealizesProfile W c (fun r => g (r / (κ * v.resPrime.val ^ n))) (τ⁻¹ • x))

def Available (v : FinPlace K) (P : Prism v.resPrime K) : Prop :=
  ∀ {κ : ℝ} (L : ScaledModel v κ), 0 < κ → ∀ b : Budget v.resPrime,
    ∃ F : Frame L.series P b, Realized F

def Lower (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ v : FinPlace K, ∃ P, Available v P

end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/MarkerReadings.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Profile Filter

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {s : Slot K} {t : ℝ}

namespace ScaledModel.Feeds

variable {c : Cut} {x y : W.Val (fun _ => 𝓞 K)}

@[simp] theorem zero : L.Feeds W c s t 0 :=
  .exact World.hasTapMod_zero

theorem neg (hx : L.Feeds W c s t x) : L.Feeds W c s t (-x) := by
  simpa only [neg_one_smul] using hx.smul (-1)

theorem sub (hx : L.Feeds W c s t x) (hy : L.Feeds W c s t y) :
    L.Feeds W c s t (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem congr (hx : L.Feeds W c s t x) (h : ∀ᶠ i in L.U, x i = y i) :
    L.Feeds W c s t y := by
  rw [← add_sub_cancel x y]
  refine hx.add (.exact (World.hasTapMod_zero.congr ?_))
  filter_upwards [h] with i hi
  simp [hi]

variable {α : Type*} {z : α → W.Val (fun _ => 𝓞 K)} {d : Finset α}

theorem sum (h : ∀ i ∈ d, L.Feeds W c s t (z i)) :
    L.Feeds W c s t (∑ i ∈ d, z i) := by
  classical
  induction d using Finset.induction_on with
  | empty => simp
  | @insert i d hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem pointwise_sum (h : ∀ i ∈ d, L.Feeds W c s t (z i)) :
    L.Feeds W c s t (fun j w => ∑ i ∈ d, z i j w) := by
  simpa only [← Finset.sum_apply] using sum h

theorem mono (hx : L.Feeds W c s t x) {u : ℝ} (h : u ≤ t) :
    L.Feeds W c s u x := by
  induction hx with
  | exact hx => exact .exact (hx.mono h)
  | add _ _ ih jh => exact (ih h).add (jh h)
  | smul _ a ih => exact (ih h).smul a
  | mul le hx hy => exact .mul (by linarith) hx hy

theorem typed (hx : L.Feeds W c s t x) : W.Typed c.I x := by
  induction hx with
  | exact hx => exact hx.typed
  | add _ _ ih jh => exact ih.add jh
  | smul _ a ih => exact ih.map fun _ z => a * z
  | @mul a s _ _ x y _ hx hy =>
    rw [← smul_inv_smul s.σ x, ← smul_inv_smul s.σ y]
    exact ((hx.typed.map fun _ z => s.σ • z).mono a.left_le).mul
          ((hy.typed.map fun _ z => s.σ • z).mono a.right_le)

theorem floor (hx : L.Feeds W c s t x) : W.At 0 x := by
  induction hx with
  | exact hx => exact hx.floor
  | add _ _ ih jh => exact ih.add jh
  | smul _ a ih => exact ih.map fun _ z => a * z
  | @mul a s _ _ x y _ hx hy =>
    rw [← smul_inv_smul s.σ x, ← smul_inv_smul s.σ y]
    exact (hx.floor.map fun _ z => s.σ • z).mul (hy.floor.map fun _ z => s.σ • z)

end ScaledModel.Feeds

namespace Packet
open scoped Matrix

theorem feeds_out {q : ℕ} {A : Type} (P : Packet K q A)
    (x : W.Val (fun _ => P.Assign)) (a : A) {h : ℝ} (le : 4*t ≤ h)
    (hx : ∀ b (k : Fin q), L.RealizesProfile W (.full (P.angle.side b))
        ((P.angle.leaf s.band).up 0 h)
        (fun i w => s.σ⁻¹ • P.sig a b k (x i w)))
    (k : Fin q) :
    L.Feeds W P.angle.cut s t (fun i w => P.out a k (x i w)) := by
  let y (b i w) := (P.leaf a).sig (x i w a b)
  let z (b i w) := P.stage.M *ᵥ y b i w
  have hy (j l) : L.Feeds W P.angle.cut s t
      ((fun i w => y false i w j) * (fun i w => y true i w l)) :=
    .mul le (hx false j) (hx true l)
  have hz (j l) : L.Feeds W P.angle.cut s t
      (fun i w => z false i w j * z true i w l) := by
    simp only [z, Matrix.mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply ScaledModel.Feeds.pointwise_sum
    intro j' _
    apply ScaledModel.Feeds.pointwise_sum
    intro l' _
    simp_rw [mul_mul_mul_comm (P.stage.M j j') _ (P.stage.M l l') _]
    exact (hy j' l').smul (P.stage.M j j' * P.stage.M l l')
  unfold out Stage.gate Stage.mul
  apply ScaledModel.Feeds.pointwise_sum
  intro j _
  apply ScaledModel.Feeds.pointwise_sum
  intro l _
  split_ifs
  · exact hz j l
  · exact (hz j l).smul P.stage.δ
  · exact ScaledModel.Feeds.zero

end Packet
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Gate.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

namespace ProbeCalculus.World

variable {c : Cut} {W : World L}

section
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : BProbe L c.J X} {F : BProbe L c.J Y}
variable {x x' : W.Val X}

def Supplies (W : World L) (c : Cut) (P : BProbe L c.J X) (x : W.Val X) : Prop :=
  W.Has (P.raw.focus c.I 0) x

@[simp] theorem supplies_full {I : Sector} {P : BProbe L I X} :
    W.Supplies (.full I) P x ↔ W.Has P.raw x := by
  change W.Has (P.raw.focus I 0) x ↔ _
  rw [Probe.focus_self]

theorem Supplies.mono (hx : W.Supplies c P x) (h : Q ≤ P) : W.Supplies c Q x :=
  Has.mono hx (Probe.focus_mono c.le h)

theorem Supplies.congr (hx : W.Supplies c P x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Supplies c P x' :=
  Has.congr hx h

theorem Supplies.add (hx : W.Supplies c P x) (hx' : W.Supplies c P x') :
    W.Supplies c P (x+x') :=
  Has.add hx hx'

theorem supplies_bot :
    W.Supplies c ⊥ x ↔ W.Has (Probe.tap 0 : Probe L c.I X) x := by
  rw [Supplies, raw_bot, Probe.focus_tap _ c.le]

theorem supplies_pull {f : ∀ i, X i →+ Y i} :
    W.Supplies c (F.pull f) x ↔ W.Supplies c ⊥ x ∧
      W.Supplies c F (fun i w => f i (x i w)) := by
  rw [supplies_bot, Supplies, raw_pull, ← Probe.pull_focus _ _ _ c.le,
    has_pull, Supplies]

theorem Supplies.image {f : ∀ i, X i →+ Y i} (hx : W.Supplies c (F.pull f) x) :
    W.Supplies c F (fun i w => f i (x i w)) :=
  (supplies_pull.mp hx).2

theorem supplies_sup : W.Supplies c (P ⊔ Q) x ↔ W.Supplies c P x ∧ W.Supplies c Q x := by
  simp only [Supplies, raw_sup, Probe.focus_sup _ _ _ c.le, has_sup]

theorem supplies_finset_sup {α : Type*} {S : Finset α} {p : α → BProbe L c.J X}
    (hx : W.Supplies c ⊥ x) :
    W.Supplies c (S.sup p) x ↔ ∀ i ∈ S, W.Supplies c (p i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hx]
  | insert _ _ _ ih => rw [Finset.sup_insert, supplies_sup, ih, Finset.forall_mem_insert]

end

variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {P : BProbe L c.J X} {x : W.Val X}

theorem Supplies.mul_const (hx : W.Supplies c P x) (h : P.Stable) (d : ∀ i, X i) :
    W.Supplies c P (fun i w => d i * x i w) :=
  (hx.mono (h d)).image

theorem supplies_bot_mul {I J : Sector} (hi : I ≤ c.I) (hj : J ≤ c.I)
    {y : W.Val X}
    (hx : W.Has (Probe.tap 0 : Probe L I X) x)
    (hy : W.Has (Probe.tap 0 : Probe L J X) y) :
    W.Supplies c ⊥ (x * y) :=
  supplies_bot.mpr (has_tap.mpr ⟨(hx.typed.mono hi).mul (hy.typed.mono hj),
    (has_tap.mp hx).2.mul (has_tap.mp hy).2⟩)

end ProbeCalculus.World

namespace Jets

abbrev output (a : Angle) : Cut := ⟨a.all, a.mid, a.mid_le⟩

namespace Frame

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) {s : Slot p K} {f g k : Strip b}
variable {I : Sector} {c : Cut} {a : Angle}

def etaVal (W : World L) (s : Slot p K) : W.Val T.X :=
  fun i _ => T.C.rep (P.eta s) i

variable {W : World L} {x y : W.Val T.X}

theorem supply_eta {A : BProbe L c.J T.X}
    (hx : W.Supplies c (T.C.star (P.eta s) A) x) :
    W.Supplies c A (T.etaVal W s * x) :=
  World.Supplies.image hx

theorem correct (hs : s.1 ≤ b.shifts) (hx : W.Has (T.jet I s 1 f).raw x) :
    ∃ x' e, W.Has (T.F I f).raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + T.etaVal W s * e := by
  rw [T.one_eq_ker I hs, Coeff.has_ker] at hx
  obtain ⟨e, h, hx⟩ := hx
  exact ⟨x - T.etaVal W s * e, e, hx, h, (sub_add_cancel ..).symm⟩

theorem gate_F (h : Strip.Gate a f g k)
    (hx : W.Has (T.F a.left f).raw x)
    (hy : W.Has (T.F a.right g).raw y) :
    W.Supplies (output a) (T.F a.mid k) (x*y) :=
  T.gate a h hx hy

private theorem mul_expand {d x' y' e z : W.Val T.X}
    (hx : x = x' + d*e) (hy : y = y' + d*z) :
    x*y = x'*y' + d*(e*y + x'*z) := by rw [hx, hy]; ring

theorem gate_one (hs : s.1 ≤ b.shifts) (h : Strip.Gate a f g k)
    (hx : W.Has (T.jet a.left s 1 f).raw x)
    (hy : W.Has (T.jet a.right s 1 g).raw y) :
    W.Supplies (output a) (T.jet a.mid s 1 k) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  refine ((T.gate_F h hx' hy').mono (T.jet_le _ _ _ _)).add (T.supply_eta ?_)
  rw [T.kill_one _ hs]
  exact (World.supplies_bot_mul (c := output a) a.left_le a.right_le he
    (hy.mono (floor _))).add (World.supplies_bot_mul a.left_le a.right_le
      (hx'.mono (floor _)) hz)

theorem gate_two (hs : s.1 ≤ b.shifts)
    (hf : Strip.Gate a f ⊥ k) (hg : Strip.Gate a ⊥ g k)
    (hx : W.Has (T.jet a.left s 1 f).raw x)
    (hy : W.Has (T.jet a.right s 1 g).raw y) :
    W.Supplies (output a) (T.jet a.mid s 2 k) (x*y) := by
  obtain ⟨x', e, hx', he, ex⟩ := T.correct hs hx
  obtain ⟨y', z, hy', hz, ey⟩ := T.correct hs hy
  rw [T.mul_expand ex ey]
  have yz : W.Has (T.F a.right ⊥).raw y' := by
    rw [F_bot]
    exact hy'.mono (floor _)
  refine ((T.gate_F hf hx' yz).mono (T.jet_le _ _ _ _)).add (T.supply_eta ?_)
  rw [cancel]
  refine (T.gate_one hs hg (by rw [jet_bot]; exact he) hy).add
    ((T.gate_F hf hx' ?_).mono (T.jet_le _ _ _ _))
  rw [F_bot]
  exact hz

end Frame
end Jets
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Bridge.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

theorem exists_budget (p : Nat.Primes) (E : ℝ) (s n : ℕ) :
    ∃ b : Budget p, E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨d, hd⟩ := exists_nat_gt ((p.val:ℝ)^s * max E 1 / Real.log p.val)
  let m := p.val^d * d.factorial
  have hm : 0 < m := mul_pos (pow_pos p.prop.pos d) (Nat.factorial_pos d)
  let l := 4+n+d
  have hl : l ≤ m*l := Nat.le_mul_of_pos_left l hm
  rw [div_lt_iff₀ (log_prime_pos p)] at hd
  refine ⟨⟨max E 1, lt_max_of_lt_right one_pos, s, m*l, ?_,
    d, ?_, hd.le, dvd_mul_right _ l⟩, le_max_left .., le_rfl, ?_⟩
  all_goals exact le_trans (by dsimp [l]; omega) hl

structure Ready (T : Frame L.series P b) : Prop where
  pos : 0 < κ
  real : Realized T

theorem available (h : Available v P) (L : ScaledModel v κ) (hk : 0 < κ)
    (E : ℝ) (s n : ℕ) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b),
      Ready T ∧ E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨b, he, hs, hn⟩ := exists_budget v.resPrime E s n
  obtain ⟨T, r⟩ := h L hk b
  exact ⟨b, T, ⟨hk, r⟩, he, hs, hn⟩

theorem emb_norm (v : FinPlace K) (τ : Gal(K/ℚ)) (x : K) :
    ‖emb v τ x‖ = v.abv (τ⁻¹ x) := by simp [emb_apply]

theorem discr_norm (v : FinPlace K) :
    ‖(discr K : ℂ_[v.resPrime])‖ = v.abv (discr K) := by
  simpa using emb_norm v 1 (discr K)

theorem emb_inj (v : FinPlace K) : Function.Injective (emb v) := by
  intro σ τ h
  rw [← inv_inj]
  ext x
  apply (emb v 1).injective
  simpa [emb_apply] using DFunLike.congr_fun h x

theorem emb_surj (v : FinPlace K) [IsGalois ℚ K] : Function.Surjective (emb v) := by
  refine (Fintype.bijective_iff_injective_and_card (emb v)).mpr ⟨emb_inj v, ?_⟩ |>.surjective
  rw [Embeddings.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

variable {c : Cut} {A : BProbe L.series c.J T.X}

namespace Frame

def global (T : Frame L.series P b) (i : L.ι) : 𝓞 K →+* T.X i :=
  (T.literal i).comp (modO _)

def push (T : Frame L.series P b) (W : World L.series) :
    W.Val (fun _ => 𝓞 K) →+* W.Val T.X where
  toFun x i w := T.global i (x i w)
  map_zero' := funext fun i => funext fun _ => map_zero (T.global i)
  map_one' := funext fun i => funext fun _ => map_one (T.global i)
  map_mul' _ _ := funext fun i => funext fun _ => map_mul (T.global i) _ _
  map_add' _ _ := funext fun i => funext fun _ => map_add (T.global i) _ _

theorem push_smul (T : Frame L.series P b) (x : W.Val (fun _ => 𝓞 K)) (a : 𝓞 K) :
    T.push W (a • x) = fun i w => T.global i a * T.push W x i w :=
  funext fun i => funext fun _ => map_mul (T.global i) _ _

theorem supply_smul (h : A.Stable) (hx : W.Supplies c A (T.push W x)) (a : 𝓞 K) :
    W.Supplies c A (T.push W (a • x)) := by
  rw [push_smul]
  exact hx.mul_const h _

theorem supply_star {a : 𝓞 K} (hx : W.Supplies c (T.C.star (P.of a) A) (T.push W x)) :
    W.Supplies c A (T.push W (a • x)) := by
  rw [push_smul]
  exact hx.image.congr <| (T.compatible a).mono fun i hi =>
    funext fun w => congrArg (· * T.push W x i w) hi

theorem supply_exact {t : ℝ} (hc : A.Ceil t) (hx : W.HasTapMod c t 0 x) :
    W.Supplies c A (T.push W x) :=
  (hx.send_exact (fun i => (T.global i).toAddMonoidHom)).mono (Probe.focus_mono c.le hc)

theorem supply_lit (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hx : W.Supplies c A (T.push W x)) :
    W.Supplies c (A.pull T.lit) (fun i w => modO _ (x i w)) :=
  World.supplies_pull.mpr
    ⟨World.supplies_bot.mpr (World.has_tap.mpr ⟨ht.map _, hf.map _⟩), hx⟩

end Frame

def freq (v : FinPlace K) (κ : ℝ) (m : ℕ) : ℝ :=
  κ * v.resPrime.val ^ m

@[simp] theorem freq_zero : freq v κ 0 = κ := by simp [freq]

theorem freq_pos (hk : 0 < κ) {m : ℕ} : 0 < freq v κ m :=
  mul_pos hk (pow_pos (one_pos.trans (prime_gt _)) _)

theorem scaled_win (hk : 0 < κ) (m : ℕ) (g : Strip b) :
    Window 0 (fun r => g (r / freq v κ m)) := by
  simpa only [div_eq_inv_mul] using g.win.dilate (inv_pos.mpr (freq_pos (v := v) (m := m) hk))

namespace Ready

variable (h : Ready T)
variable {m : ℕ} {τ : Gal(K/ℚ)} {g : Strip b} {f : ℝ → ℝ}
include h

theorem iff_realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) ↔
      L.RealizesProfile W c (fun r => g (r / freq v κ m)) (τ⁻¹ • x) := by
  rw [T.one_eq_ghost c.J (s := (m,_)) hm]
  exact h.real hm τ g c x ht hf

omit h in
theorem typed (hx : L.RealizesProfile W c f (τ⁻¹ • x)) : W.Typed c.I x := by
  rw [← smul_inv_smul τ x]
  exact hx.typed.map fun _ x => τ • x

omit h in
theorem floor (hx : L.RealizesProfile W c f (τ⁻¹ • x)) : W.At 0 x := by
  rw [← smul_inv_smul τ x]
  exact hx.floor.map fun _ x => τ • x

variable [Profiles]

theorem of_realizesProfile (hm : m ≤ b.shifts) (hx : L.RealizesProfile W c f (τ⁻¹ • x)) (hw : Window 0 f)
    (le : ∀ r, 0 < r → g r ≤ f (freq v κ m * r)) :
    W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) := by
  apply (h.iff_realizesProfile hm (typed hx) (floor hx)).mpr
  apply hx.mono hw.toRadial (scaled_win h.pos m g).toRadial
  intro r hr
  refine (le _ (div_pos hr (freq_pos h.pos))).trans ?_
  rw [mul_div_cancel₀ _ (freq_pos h.pos).ne']

theorem realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hx : W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x))
    (hw : Window 0 f) (le : ∀ r, 0 < r → f (freq v κ m * r) ≤ g r) :
    L.RealizesProfile W c f (τ⁻¹ • x) := by
  refine ((h.iff_realizesProfile hm ht hf).mp hx).mono
    (scaled_win h.pos m g).toRadial hw.toRadial ?_
  intro r hr
  refine le_trans ?_ (le _ (div_pos hr (freq_pos h.pos)))
  rw [mul_div_cancel₀ _ (freq_pos h.pos).ne']

end Ready
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Requests.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {q t l u : ℝ} {D : Band} {a : Angle}

namespace Strip

section
variable {p : Nat.Primes} {b : Budget p} {g f f' : Strip b}

def Wants (g : Strip b) (q : ℝ) (D : Band) (t : ℝ) : Prop :=
  g.Ceil t ∧ ∀ r, 0 < r → q*r ∉ D → g r = 0

theorem Wants.le (h : g.Wants q D t) (r : ℝ) (hr : 0 < r) : g r ≤ D.up 0 t (q*r) := by
  by_cases hd : q*r ∈ D
  · rw [D.up_of_mem _ _ hd]
    exact (h.1 r hr).trans (le_max_right ..)
  · rw [h.2 r hr hd, D.up_of_notMem _ _ hd]

def leaf (b : Budget p) (hq : 0 < q) (a : Angle) (D : Band) (t : ℝ) : Strip b :=
  clip b _ (((a.leaf D).window_up 0 t).dilate hq)

theorem leaf_le (hq : 0 < q) (r : ℝ) (hr : 0 < r) :
    leaf b hq a D t r ≤ (a.leaf D).up 0 t (q*r) := by
  rw [leaf, clip_apply hr]
  exact min_le_left ..

theorem ratio_pos (a : Angle) : 0 < (1-a.η)/2 := by linarith [a.small]

def Lit (a : Angle) (f : Strip b) (q : ℝ) (D : Band) (t : ℝ) : Prop :=
  ∀ {r r' : ℝ}, 0 < r → q*r ∈ D →
    r' ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    min (r * ((1-a.η)/2*t)) b.energy ≤ r' * f r'

theorem lit_bot : Lit a (⊥ : Strip b) q D 0 := by
  intro r r' _ _ _
  rw [bot_apply, mul_zero, mul_zero, mul_zero]
  exact min_le_left ..

theorem lit_leaf (hq : 0 < q) (ht : 0 ≤ t) :
    Lit a (leaf b hq a D t) q D t := by
  intro r r' hr hd h
  have hr' := (mul_pos (ratio_pos a) hr).trans_le h.1
  have hleaf : q*r' ∈ a.leaf D := by
    constructor
    · rw [Angle.leaf_lo]
      exact (mul_le_mul_of_nonneg_left hd.1 (ratio_pos a).le).trans
        ((mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left h.1 hq.le))
    · rw [Angle.leaf_hi]
      refine (mul_le_mul_of_nonneg_left h.2 hq.le).trans_lt ?_
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left hd.2 (by linarith [a.pos])
  rw [leaf, clip_apply hr', (a.leaf D).up_of_mem _ _ hleaf, max_eq_right ht,
    mul_min_of_nonneg _ _ hr'.le, mul_div_cancel₀ _ hr'.ne',
    mul_left_comm r, ← mul_assoc]
  exact min_le_min (mul_le_mul_of_nonneg_right h.1 ht) le_rfl

theorem Wants.gate (hg : g.Wants q D t) (ht : t ≤ (1-a.η)/2 * (l+u))
    (hl : Lit a f q D l) (hu : Lit a f' q D u) :
    Gate a f f' g := by
  intro r₁ r₂ r hr _ h₁ h₂
  have n₁ : 0 ≤ r₁ * f r₁ :=
    mul_nonneg ((mul_pos (ratio_pos a) hr).trans_le h₁.1).le (f.nonneg _)
  have n₂ : 0 ≤ r₂ * f' r₂ :=
    mul_nonneg ((mul_pos (ratio_pos a) hr).trans_le h₂.1).le (f'.nonneg _)
  by_cases hd : q*r ∈ D
  · rcases min_le_iff.mp (hl hr hd h₁) with h | h
    · rcases min_le_iff.mp (hu hr hd h₂) with h' | h'
      · refine le_trans ?_ (add_le_add h h')
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((hg.1 r hr).trans ht) hr.le
      · exact (g.low hr).trans (h'.trans (le_add_of_nonneg_left n₁))
    · exact (g.low hr).trans (h.trans (le_add_of_nonneg_right n₂))
  · rw [hg.2 r hr hd, mul_zero]
    exact add_nonneg n₁ n₂

end
end Strip

namespace Ready

variable [Profiles] (h : Ready T)
variable {m : ℕ} {τ : Gal(K/ℚ)} {g : Strip b}

include h

theorem leaf {I : Sector} (hm : m ≤ b.shifts)
    (hx : L.RealizesProfile W (.full I) ((a.leaf D).up 0 t) (τ⁻¹ • x)) :
    W.Has (T.jet I (m,emb v τ) 1
      (Strip.leaf b (freq_pos (v := v) (m := m) h.pos) a D t)).raw (T.push W x) :=
  World.supplies_full.mp (h.of_realizesProfile hm hx ((a.leaf D).window_up ..) (Strip.leaf_le _))

section
variable (hm : m ≤ b.shifts)
variable (hx : L.RealizesProfile W (.full a.left) ((a.leaf D).up 0 l) (τ⁻¹ • x))
variable (hy : L.RealizesProfile W (.full a.right) ((a.leaf D).up 0 u) (τ⁻¹ • y))
variable (hl : 0 ≤ l) (hu : 0 ≤ u) (hg : g.Wants (freq v κ m) D t)
include hm hx hy hl hu hg

theorem mul_one (ht : t ≤ (1-a.η)/2 * (l+u)) :
    W.Supplies a.cut (T.jet a.mid (m,emb v τ) 1 g) (T.push W (x*y)) := by
  rw [map_mul]
  refine T.gate_one (s := (m,_)) hm ?_ (h.leaf hm hx) (h.leaf hm hy)
  exact hg.gate ht (Strip.lit_leaf _ hl) (Strip.lit_leaf _ hu)

theorem mul_two (ht : t ≤ (1-a.η)/2 * min l u) :
    W.Supplies a.cut (T.jet a.mid (m,emb v τ) 2 g) (T.push W (x*y)) := by
  rw [map_mul]
  rw [mul_min_of_nonneg _ _ (Strip.ratio_pos a).le, le_min_iff] at ht
  refine T.gate_two (s := (m,_)) hm ?_ ?_ (h.leaf hm hx) (h.leaf hm hy)
  · refine hg.gate ?_ (Strip.lit_leaf _ hl) Strip.lit_bot
    simpa using ht.1
  · refine hg.gate ?_ Strip.lit_bot (Strip.lit_leaf _ hu)
    simpa using ht.2

end

theorem feeds (hm : m ≤ b.shifts) {c : Cut} {s : OAI.NumberTheory.Beal.Slot K}
    (hx : L.Feeds W c s t x) (hg : g.Wants (freq v κ m) s.band t) :
    W.Supplies c (T.jet c.J (m,emb v s.σ) 2 g) (T.push W x) := by
  induction hx with
  | exact hx => exact Frame.supply_exact (T.ceil_jet _ _ _ hg.1) hx
  | add _ _ ih jh => rw [map_add]; exact (ih hg).add (jh hg)
  | smul _ z ih => exact Frame.supply_smul (T.stable_jet _ _ _ _) (ih hg) z
  | @mul a s t u x y ht hx hy =>
    have hu : 0 ≤ u := le_trans (mul_nonneg (by norm_num) hg.1.nonneg) ht
    apply h.mul_two hm hx hy hu hu hg
    rw [min_self]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (by linarith [a.small] : (1:ℝ)/4 ≤ _) hu)
    linarith

end Ready
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Frobenius.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {c : Cut} {f : ℝ → ℝ}

theorem supply_of_cool {A B : BProbe L.series c.J T.X} {t : ℝ}
    (ht : 0 ≤ t) (basal : W.HasTapMod c t 0 x)
    (hx : W.Supplies c B (T.push W x)) (hle : A.cool t ≤ B.cool t) :
    W.Supplies c A (T.push W x) := by
  have h : A.raw ⊔ Probe.tap (up t) ≤ B.raw ⊔ Probe.tap (up t) := by
    rw [← shift_cool A ht, ← shift_cool B ht, Probe.shift_le_shift_iff]
    exact hle
  refine World.Has.mono ?_ (Probe.focus_mono c.le (le_sup_left.trans h))
  rw [Probe.focus_sup _ _ _ c.le, World.has_sup]
  exact ⟨hx, basal.send_exact (fun i => (T.global i).toAddMonoidHom)⟩

theorem frame_one (av : Available v P) (L : ScaledModel v κ) (hk : 0 < κ) (hf : Window 0 f) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b) (g : Strip b),
      Ready T ∧ 1 ≤ b.shifts ∧ ∀ r, 0 < r → g r = f (freq v κ 1 * r) := by
  have w := hf.dilate (freq_pos (v := v) (m := 1) hk)
  obtain ⟨M, hM⟩ := w.bdd
  obtain ⟨_, u, hp, hu, high⟩ := w.band.compactRange
  obtain ⟨b, T, hr, he, hs, _⟩ := available av L hk (u*M) 1 0
  refine ⟨b, T, Strip.clip b _ w, hr, hs, fun r h => Strip.clip_of_low h ?_⟩
  by_cases hn : f (freq v κ 1 * r) = 0
  · rw [hn, mul_zero]
    exact b.pos.le
  exact (mul_le_mul (high ⟨h, hn⟩).2 (hM _ h) (w.le h) (hp.trans hu).le).trans he

theorem freq_step (v : FinPlace K) (κ r : ℝ) :
    v.resPrime.val * (freq v κ 0 * r) = freq v κ 1 * r := by
  simp only [freq, pow_one]
  ring

theorem step_threshold {r d C : ℝ} (hk : 0 < κ)
    (h : freq v κ 1 * r * d ≤ κ * C) : r * d ≤ C / v.resPrime.val := by
  rw [le_div_iff₀' (one_pos.trans (prime_gt _))]
  apply le_of_mul_le_mul_left _ hk
  rwa [freq, pow_one, mul_assoc, mul_assoc] at h

variable [IsGalois ℚ K]

def twist (v : FinPlace K) (τ : Gal(K/ℚ)) : Gal(K/ℚ) :=
  τ * (frob v)⁻¹

theorem twist_spec (v : FinPlace K) (τ : Gal(K/ℚ)) (x : 𝓞 K) :
    ‖emb v (twist v τ) x - emb v τ x ^ v.resPrime.val‖ < 1 := by
  let y := τ⁻¹ • x
  let z := (frob v) y - (y:K)^v.resPrime.val
  have he : emb v (twist v τ) x - emb v τ x ^ v.resPrime.val = emb v 1 z := by
    rw [map_sub, map_pow]
    simp [twist, y, emb_apply]
    rfl
  rw [he, emb_norm, inv_one, AlgEquiv.one_apply]
  exact frob_spec v y

namespace Frame

variable (T)

theorem jet_twist (hu : v.abv (discr K) = 1) (hs : 1 ≤ b.shifts)
    (I : Sector) (τ : Gal(K/ℚ)) {j : ℕ} (hj : j ≤ 2) {g : Strip b}
    (low : g.Low (j * threshold v.resPrime 1)) :
    T.jet I (1,emb v (twist v τ)) 1 g ≤ T.jet I (0,emb v τ) j g := by
  let s : Slot v.resPrime K := (1,emb v (twist v τ))
  let t : Slot v.resPrime K := (0,emb v τ)
  have hw : P.w s (P.eta t) = threshold v.resPrime 1 := by
    have he : ‖P.ev s (P.eta t)‖ = ‖(v.resPrime.val : ℂ_[v.resPrime])‖ :=
      P.contact_frob ((discr_norm v).trans hu) 0 _ _ (twist_spec v τ)
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]
    rfl
  have hn : P.ev s (P.eta t ^ j) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (P.ev_eta_ne (by simp [s, t]))
  change T.jet I s 1 g ≤ T.jet I t j g
  rw [T.jet_eq_ker I (s := t) (Nat.zero_le _) hj]
  refine T.C.le_ker.mpr ⟨T.jet_le _ _ _ _, ?_⟩
  rw [T.one_scalar I (s := s) hs hn, P.w_pow, hw, Strip.tilt_eq_bot low, jet_bot]

end Frame

variable [Profiles]

omit [IsGalois ℚ K] in
theorem Ready.realizesProfile_iff (h : Ready T) {m : ℕ} (hm : m ≤ b.shifts) (τ : Gal(K/ℚ))
    (hf : Window 0 f) {g : Strip b} (eq : ∀ r, 0 < r → g r = f (freq v κ m * r)) :
    L.RealizesProfile W c f (τ⁻¹ • x) ↔ W.Typed c.I x ∧ W.At 0 x ∧
      W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) :=
  ⟨fun hx => ⟨Ready.typed hx, Ready.floor hx,
    h.of_realizesProfile hm hx hf fun r hr => (eq r hr).le⟩,
    fun hx => h.realizesProfile hm hx.1 hx.2.1 hx.2.2 hf fun r hr => (eq r hr).ge⟩

theorem realizesProfile_frob_iff (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Window 0 f) (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val) :
    L.RealizesProfile W c (fun r => f (v.resPrime.val * r)) x ↔ L.RealizesProfile W c f (frob v • x) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, g, h, hs, hg⟩ := frame_one av L hk hf
  have he : T.jet c.J (1,emb v (twist v 1)) 1 g = T.jet c.J (0,emb v 1) 1 g := by
    refine eq_of_cap_le (T.jet_twist hu hs c.J 1 (by decide) ?_) ?_
    · intro r hr
      rw [hg _ hr, Nat.cast_one, one_mul, threshold, pow_one]
      exact step_threshold hk (low _ (mul_pos (freq_pos hk) hr))
    · rw [T.cap_one c.J (s := (0,_)) (Nat.zero_le _), T.cap_one c.J (s := (1,_)) hs]
  have h₀ := h.realizesProfile_iff (c := c) (x := x) (g := g) (Nat.zero_le _) 1
    (hf.dilate (one_pos.trans (prime_gt v.resPrime)))
    (by intro r hr; rw [freq_step, hg _ hr])
  rw [inv_one, one_smul] at h₀
  rw [show frob v = (twist v 1)⁻¹ by simp [twist],
    h₀, h.realizesProfile_iff hs (twist v 1) hf hg, he]

theorem feeds_frob (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Window 0 f) {s : OAI.NumberTheory.Beal.Slot K} {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (low : ∀ r, 0 < r → r * (f r - a) ≤ κ * (2 * Real.log v.resPrime.val))
    (le : ∀ r, 0 < r → f (v.resPrime.val * r) ≤ s.band.up a t r)
    (hx : L.Feeds W c s t x) (basal : W.HasTapMod c a 0 x) :
    L.RealizesProfile W c f (frob v • s.σ⁻¹ • x) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, g, h, hs, hg⟩ := frame_one av L hk hf
  have gl (r) (hr : 0 < r) : g r ≤ s.band.up a t (κ*r) := by
    rw [hg r hr, ← freq_step, freq_zero]
    exact le _ (mul_pos hk hr)
  let D := s.band.scale _ (inv_pos.mpr hk)
  have d (r) : r ∈ D ↔ κ*r ∈ s.band := by
    rw [Band.mem_scale, div_inv_eq_mul, mul_comm]
  have hw : (g.cut D).Wants (freq v κ 0) s.band t := by
    rw [freq_zero]
    refine ⟨fun r hr => ?_, fun r _ hd => g.cut_on D (mt (d r).mp hd)⟩
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
      exact (gl r hr).trans_eq (by rw [s.band.up_of_mem _ _ ((d r).mp hd), max_eq_right ht])
    · rw [g.cut_on D hd]
      exact ha.trans ht
  have eq : (g.cut D).cool a = g.cool a := by
    refine Strip.ext_pos fun r hr => ?_
    rw [Strip.cool_apply _ ha, Strip.cool_apply _ ha]
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
    · have := gl r hr
      rw [s.band.up_of_notMem _ _ (mt (d r).mpr hd)] at this
      rw [max_eq_left (sub_nonpos.mpr this), g.cut_on D hd, max_eq_left (sub_nonpos.mpr ha)]
  rw [← mul_smul, show frob v * s.σ⁻¹ = (twist v s.σ)⁻¹ by simp [twist],
    h.realizesProfile_iff hs _ hf hg]
  refine ⟨basal.typed, basal.floor,
    supply_of_cool ha basal (h.feeds (Nat.zero_le _) hx hw) ?_⟩
  rw [T.jet_cool _ _ _ _ ha, T.jet_cool _ _ _ _ ha, eq]
  refine T.jet_twist hu hs _ _ le_rfl ?_
  intro r hr
  rw [g.cool_apply ha, mul_max_of_nonneg _ _ hr.le, mul_zero, Nat.cast_ofNat]
  refine max_le (mul_pos (by norm_num) (threshold_pos ..)).le ?_
  rw [hg _ hr, threshold, pow_one, ← mul_div_assoc]
  exact step_threshold hk (low _ (mul_pos (freq_pos hk) hr))

end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Sweep.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

section

variable {p : Nat.Primes}

variable {κ : ℝ} {D B : Band} {t u H : ℝ}
variable {b : Budget p} {g : Strip b}

theorem Strip.Flat.cool (hf : g.Flat D t) {d : ℝ} (hd : 0 ≤ d) :
    (g.cool d).Flat D (max (t-d) 0) := by
  refine ⟨le_max_right .., fun r _ => ?_⟩
  rw [g.cool_apply hd]
  by_cases hr : r ∈ D
  · rw [hf.of_mem hr, D.up_of_mem _ _ hr, max_eq_right (le_max_right ..), max_comm]
  · rw [hf.onBand hr, D.up_of_notMem _ _ hr, max_eq_left (sub_nonpos.mpr hd)]

theorem Strip.cool_le (g : Strip b) {d : ℝ} (hd : 0 ≤ d) : g.cool d ≤ g := by
  intro r
  rw [g.cool_apply hd]
  exact max_le (g.nonneg r) (sub_le_self _ hd)

theorem Strip.cool_mono {f g : Strip b} (h : f ≤ g) {d : ℝ} (hd : 0 ≤ d) :
    f.cool d ≤ g.cool d := by
  intro r
  rw [f.cool_apply hd, g.cool_apply hd]
  exact max_le_max le_rfl (sub_le_sub_right (h r) _)

def need (κ : ℝ) (B : Band) (H : ℝ) := κ⁻¹ * B.hi * H

structure Chart (b : Budget p) (κ : ℝ) (B : Band) (H : ℝ) : Prop where
  pos : 0 < κ
  short : B.hi ≤ p.val * B.lo
  height : 0 ≤ H
  room : need κ B H ≤ b.energy

namespace Chart
variable (C : Chart b κ B H)

def rel (C : Chart b κ B H) (D : Band) : Band := D.scale _ (inv_pos.mpr C.pos)

theorem mem {r : ℝ} : r ∈ C.rel D ↔ κ*r ∈ D := by
  rw [rel, Band.mem_scale, div_inv_eq_mul, mul_comm]

theorem rel_mono : Monotone C.rel :=
  fun _ _ h _ hr => C.mem.mpr (h (C.mem.mp hr))

theorem simple (h : g.On (C.rel B)) : g.Simple :=
  h.simple (by
    rw [rel, Band.hi_scale, Band.lo_scale, mul_left_comm (p.val:ℝ)]
    exact mul_le_mul_of_nonneg_left C.short (inv_pos.mpr C.pos).le)

@[simp] theorem len : (C.rel D).len = D.len := Band.len_scale ..

def rect (C : Chart b κ B H) (D : Band) (t : ℝ) : Strip b :=
  Strip.rect b (C.rel D) t

theorem flat (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (C.rect D t).Flat (C.rel D) t :=
  Strip.rect_flat ht ((mul_le_mul (Band.le_iff.mp (C.rel_mono hd)).2 ht' ht
    (C.rel B).hi_pos.le).trans C.room)

theorem full : (C.rect B H).Simple :=
  C.simple (C.flat le_rfl C.height le_rfl).onBand

theorem mono {D' : Band} (h : D ≤ D') (ht : 0 ≤ t) (hle : t ≤ u) :
    C.rect D t ≤ C.rect D' u :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  (Strip.le_rect (ht.trans hle)).mpr ⟨ho.mono (C.rel_mono h), hc.mono hle⟩

theorem wants (ht : 0 ≤ t) : (C.rect D t).Wants κ D t :=
  let ⟨ho, hc⟩ := (Strip.le_rect ht).mp (le_refl (C.rect D t))
  ⟨hc, fun _ _ hn => ho (mt C.mem.mp hn)⟩

theorem area (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (C.rect D t).area = D.len * t := by rw [(C.flat hd ht ht').area, C.len]

theorem area_cool (hd : D ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H)
    {d : ℝ} (hd' : 0 ≤ d) :
    ((C.rect D t).cool d).area = D.len * max (t-d) 0 := by
  rw [((C.flat hd ht ht').cool hd').area, C.len]

end Chart

end

open OAI.NumberTheory.Transcendence.Arith

namespace Sweep

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable (T : Frame L.series P b) {x y : W.Val (fun _ => 𝓞 K)}

variable {B : Band} {H : ℝ} (C : Chart b κ B H) (c : Cut)
variable {i : OAI.NumberTheory.Beal.Slot K} {t d : ℝ}

def jet (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : BProbe L.series c.J T.X :=
  T.jet c.J (0,emb v i.σ) 2 (C.rect i.band t)

def probe (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) := (jet T C c i t).pull T.lit

theorem cap (hi : i.band ≤ B) (ht : 0 ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).cap = 2 * (i.band.len * t) := by
  rw [probe, T.cap_lit C.full, jet, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
    C.area hi ht ht']
  exact (T.jet_le _ _ _ _).trans (T.F_mono _ (C.mono hi ht ht'))

theorem defect (hi : i.band ≤ B) (hd : 0 ≤ d) (ht : d ≤ t) (ht' : t ≤ H) :
    (probe T C c i t).defect (probe T C c i d) = 2 * (i.band.len * (t-d)) := by
  rw [defect_of_ge, cap T C c hi (hd.trans ht) ht', cap T C c hi hd (ht.trans ht'),
    mul_sub, mul_sub]
  exact pull_mono _ (T.jet_mono _ _ _ (C.mono le_rfl hd ht))

variable {s : Finset (OAI.NumberTheory.Beal.Slot K)}

def cooled (s : Finset (OAI.NumberTheory.Beal.Slot K)) (d : ℝ) : BProbe L.series c.J T.X :=
  s.sup fun i => (jet T C c i H).cool d

theorem cooled_le (inB : ∀ i ∈ s, i.band ≤ B) (d : ℝ) :
    cooled T C c s d ≤ T.block c.J 0 2 (C.rect B H) :=
  Finset.sup_le fun i hi => (cool_le _ _).trans <|
    (T.jet_le_block _ _ _ _).trans (T.block_mono _ _ _ (C.mono (inB i hi) C.height le_rfl))

section
variable (hu : v.abv (discr K) = 1)
variable (inB : ∀ i ∈ s, i.band ≤ B)
variable (apart : (s : Set (OAI.NumberTheory.Beal.Slot K)).Pairwise fun i j => i.σ = j.σ →
  Disjoint (i.band : Set ℝ) (j.band : Set ℝ))
variable (hd : 0 ≤ d) (hd' : d ≤ H)
include hu inB apart hd hd'

theorem cap_cooled :
    (cooled T C c s d).cap = 2 * ((∑ i ∈ s, i.band.len) * (H-d)) := by
  rw [cooled, T.additive_slots ((discr_norm v).trans hu) (Nat.zero_le _)
    (by decide : 1 ≤ 2) le_rfl (fun i => emb v i.σ) (fun i => C.rect i.band H)]
  · rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [jet, T.jet_cool _ _ _ _ hd, T.cap_two _ (s := (0,_)) (Nat.zero_le _),
      C.area_cool (inB i hi) C.height le_rfl hd, max_eq_left (sub_nonneg.mpr hd')]
  · exact fun _ _ => cool_le _ _
  · intro i hi j hj h eq
    exact (C.flat (inB i hi) C.height le_rfl).onBand.disjoint
      (C.flat (inB j hj) C.height le_rfl).onBand
      (Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp (apart hi hj h (emb_inj v eq))
          (C.mem.mp h₁) (C.mem.mp h₂))

theorem joint (y : ScaledModel.sweepTile v → 𝓞 K) (hy : ∀ z, modO _ (y z) = z) :
    let tap : Read L.series (fun _ => Env.atom c.J (ScaledModel.sweepTile v)) :=
      Read.tap (up d) (fun _ => id)
    (tap ⊔ s.sup (fun i => (probe T C c i H).read (fun _ z => modO _ (y z)))).cost =
      tap.cost + Asymptotic.const L.U (c.J.mass * 2 * (∑ i ∈ s, i.band.len) * (H-d)) := by
  have he : ((s.sup (fun i => probe T C c i H)).cool d) =
      (cooled T C c s d).pull T.lit := by
    simp only [probe, cooled, cool_finset_sup, cool_pull, pull_finset_sup]
  dsimp only
  rw [← read_finset_sup, ← raise_cool _ _ hd, Read.cost_raise _ hd, he,
    T.cost_tile (Nat.zero_le _) le_rfl y hy C.full (cooled_le T C c inB d),
    cap_cooled T C c hu inB apart hd hd', add_comm, scale_apply]
  simp only [mul_assoc]

end

theorem stable (i : OAI.NumberTheory.Beal.Slot K) (t : ℝ) : (probe T C c i t).Stable :=
  (T.stable_jet _ _ _ _).pull T.literal

def pack [Profiles] (C : Chart b κ B H) (c : Cut) (h : Ready T)
    (hu : v.abv (discr K) = 1) : L.SweepPack c B H where
  N := v.resPrime.val ^ b.n
  jet i t := (probe T C c i t).raw
  floor _ _ _ _ _ := floor _
  ceil _ _ _ ht _ := (T.ceil_jet _ _ _ (C.wants ht).1).pull ht _
  stable i _ a _ _ _ := stable T C c i _ (fun _ => a)
  supply _ _ _ hx _ ht _ :=
    Frame.supply_lit (c := c) hx.typed hx.floor
      (h.feeds (Nat.zero_le _) hx (by rw [freq_zero]; exact C.wants ht))
  defect i _ _ hi hd ht ht' := by
    rw [defect_raw, defect T C c hi hd ht ht']
    simp only [mul_assoc]
  joint y hy inB apart hd hd' := joint T C c hu inB apart hd hd' y hy

end Sweep

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

theorem sweep [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    (c : Cut) (B : Band) (simple : B.hi ≤ v.resPrime.val * B.lo)
    (H : ℝ) (pos : 0 < H) :
    Nonempty (L.SweepPack c B H) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, room, _, _⟩ := available av L hk (need κ B H) 0 0
  exact ⟨Sweep.pack T ⟨hk, simple, pos.le, room⟩ c h hu⟩

end OAI.NumberTheory.Beal.Jets

end
end
end
