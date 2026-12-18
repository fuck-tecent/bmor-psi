import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part026

open Finsupp
open Matrix
open MeasureTheory
open MvPolynomial

namespace Port322
section Source152
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.MatrixApprox (piKronecker)
variable {I D b V A C F : Type} [Field F] {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tail (β : ℝ) (f g : Fin n → Matrix V b F) :
    Matrix (Fin n → V) (Fin n → b) F :=
  ∑ J : Finset (Fin n) with β * n < J.card,
    piKronecker (J.piecewise (f - g) g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev TailIdx (n : ℕ) (I D b V : Type) :=
  (Fin n → b) × (Fin n → D) × (I × (Fin n → D)) × (Fin n → V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tailTensor (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F) :
    TailIdx n I D b V → F :=
  fun (a, x, (i, y), v) =>
    (∏ j, R i j (y j) (x j)) *
      tail β (fun j => f (m (x j))) (fun j => g i j (l (y j))) v a
end OAI.NumberTheory.ABC.Cost
end
end
end Source152
section Source153
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure UpperPrice (F : Type) [Field F] where
  Cheap {X : Type} [Finite X] (L : Layout Plane X) (T : X → F) (b : ℝ) : Prop
  mono' {X : Type} [Finite X] {L : Layout Plane X} {T : X → F} {b b' : ℝ} :
    Cheap L T b → b ≤ b' → Cheap L T b'
  zero {X : Type} [Finite X] (L : Layout Plane X) (b : ℝ) :
    Cheap L 0 b
  tmul' {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
      {T : X → F} {U : Y → F} {b c : ℝ} :
    Cheap L T b → Cheap M U c → Cheap (L.prod M) (tmul T U) (b+c)
  res' {X Y : Type} [Finite X] [Finite Y] {L : Layout Plane X} {M : Layout Plane Y}
      {T : X → F} {U : Y → F} {b : ℝ} :
    Cheap L T b → L.Res T M U → Cheap M U b
  sum {X I : Type} [Finite X] [Fintype I] {L : Layout Plane X} {T : I → X → F}
      {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) {b : ℝ} :
    (∀ i, Cheap L (T i) b) →
      Cheap L (∑ i, T i) (b + Flat.width s * Real.log (Fintype.card I))
  tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
      {L : ∀ i, Layout Plane (X i)} {T : ∀ i, X i → F} {b : I → ℝ} :
    (∀ i, Cheap (L i) (T i) (b i)) → Cheap (Layout.pi L) (tpi T) (∑ i, b i)
  wire (a b : Plane) (X : Type) [Finite X] :
    Cheap (Layout.wire a b X) (wire X F) (dist a b * Real.log (Nat.card X))
namespace UpperPrice
variable {F : Type} [Field F] (R : UpperPrice F)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasMid (w : ℝ) (n : ℕ) : Prop :=
  ∀ {X I : Type} [Finite X] {L : Layout I X} {a b : I → Plane} {T : X → F} {u v : ℝ},
    R.Cheap (L.map a) T u → R.Cheap (L.map b) T v →
    ∀ {s : Finset Plane}, s.Nonempty → (L.map b).supp ⊆ s →
    Flat.width s ≤ w → Nat.card X ≤ n →
    R.Cheap (L.map ((2:ℝ)⁻¹ • a + (2:ℝ)⁻¹ • b)) T
      ((u + v + Flat.width s * Real.log 2)/2)
open NumberField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Recovers (w : ℝ) (n : ℕ) {K : Type} [Field K] [NumberField K]
    (H : ColdPrice K) (red : 𝓞 K →+* F)
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K) : Prop where
  mid : R.HasMid w n
  reduce {Y : Type} [Finite Y] {M : Layout Plane Y} {U : Y → 𝓞 K} {c : ℝ}
    (h : H.val M (algebraMap _ K ∘ U) ≤ ↑c) : R.Cheap M (red ∘ U) c
  recover {Y : Type} [Finite Y] [Nonempty Y] {a b : Plane} {c : ℝ}
    (h : R.Cheap (L.prod (Layout.wire a b Y))
      (tmul (red ∘ T) (OAI.NumberTheory.Transcendence.Tensor.wire Y F)) c)
    {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s) (ha : a ∈ s) (hb : b ∈ s)
    (hw : Flat.width s ≤ w) (hn : Nat.card X * (Nat.card Y)^2 ≤ n) :
    H.val L (algebraMap _ K ∘ T) + (↑(dist a b * Real.log (Nat.card Y)) : WithBot ℝ)
      ≤ ↑(c + Flat.width s * Real.log 2 + 1)
end UpperPrice
open NumberField Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Recovery {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → 𝓞 K) (w : ℝ) (D : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* ZMod p),
      ∃ R : UpperPrice (ZMod p), R.Recovers w (p^D) H red L T
end OAI.NumberTheory.ABC.Cost
end
end
end Source153
section Source154
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor NumberField
open Fintype (card)
open Real (log)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TailSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    letI := d.finD
    letI := r.finB
    letI := r.finV
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180)
end OAI.NumberTheory.ABC.Cost
end
end Source154
section Source155
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
variable {X H B V K : Type} [Fintype H] [Fintype V] [CommSemiring K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def act (f : X × H → B → V → K) (g : X × H → B → V → H → K)
    (Z : X × H → K) : (X × H) × B × B → K :=
  fun y => ∑ w, ∑ h, g y.1 y.2.2 w h * (f y.1 y.2.1 w * Z (y.1.1, h))
end OAI.NumberTheory.ABC.Cost
end
end
end Source155
section Source156
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
variable {S X R : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FocusIdx (m : ℕ) (X : Type) :=
  (Fin m × (Fin m → X)) × Fin m × Fin m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def focal (L : Layout S X) (M A T : S) (m : ℕ) : Layout S (FocusIdx m X) :=
  (wave L M m).prod (Layout.wire A T _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def focus [CommMonoidWithZero R] (m : ℕ) (U C : X → R)
    (y : FocusIdx m X) : R :=
  if y.2.1 = y.1.1 ∧ y.2.2 = y.1.1 then markedTensor m U C y.1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma focus_map [CommMonoidWithZero R] {R' : Type} [CommMonoidWithZero R']
    {F : Type*} [FunLike F R R'] [MonoidWithZeroHomClass F R R']
    (f : F) (m : ℕ) (U C : X → R) :
    f ∘ focus m U C = focus m (f ∘ U) (f ∘ C) := by
  funext y
  rw [Function.comp_apply, focus, focus]
  split
  · exact congrFun (markedTensor_map ..) _
  · exact map_zero _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma FocusIdx.wire_supp {A T : S} {s : Set S} (hA : A ∈ s) (hT : T ∈ s) :
    (Layout.wire A T X).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hA))
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hT)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma focal_supp {L : Layout S X} {M A T : S} (m : ℕ) {s : Set S}
    (hL : L.supp ⊆ s) (hM : M ∈ s) (hA : A ∈ s) (hT : T ∈ s) :
    (focal L M A T m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    (wave_supp _ hL hM) (FocusIdx.wire_supp hA hT))
end OAI.NumberTheory.ABC.Cost
end
end
end Source156
section Source157
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bonus (s cs : Finset Plane) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {I X : Type} [Fintype I] [Nonempty I] [Finite X]
    {L : Layout Plane X} {t : I → X → K} {b : ℝ},
    L.supp ⊆ s → IsBlock cs L t →
    (∀ i, (b : WithBot ℝ) ≤ p.val L (t i)) →
    ((b + Flat.width cs * Real.log (Fintype.card I) : ℝ) : WithBot ℝ) ≤ p.val L (∑ i, t i)
end OAI.NumberTheory.ABC.Cost
end
end Source157
section Source158
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasTest {k : Type} [Field k] {X H : Type} [Finite X] [Fintype H]
    (R : UpperPrice k) (A T : Plane) (B V : Type) [Finite B] [Fintype V]
    (L : Layout Plane (X × H)) (U C : X × H → k) (err : ℝ) : Prop :=
  ∃ (f : X × H → B → V → k) (g : X × H → B → V → H → k),
    L.At A f ∧ L.At T g ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g U) err ∧
    R.Cheap (L.prod (Layout.wire A T B)) (act f g C - tmul C (wire B k)) err
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Activation : Prop :=
  ∀ {K k : Type} [Field K] [NumberField K] [Field k]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
    {A M T : Plane} {s : Finset Plane}
    {m : ℕ} {L : Layout Plane (X × H)}
    {U C : X × H → 𝓞 K}
    {P : ColdPrice K} {R : UpperPrice k} {red : 𝓞 K →+* k}
    {u c fee err widthBudget : ℝ} {sizeBudget : ℕ}
    (_hm : 2 ≤ m)
    (_hA : A ∈ s) (_hM : M ∈ s) (_hT : T ∈ s)
    (_hBonus : Bonus s {A, M, T})
    (_hShape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (_hL : L.supp ⊆ s)
    (_hU : P.val L (algebraMap _ K ∘ U) = ↑u)
    (_hC : (↑c : WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
    (_hFee : 0 ≤ fee)
    (_hMarked : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * u + fee))
    (_hRec : R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
    (_hw : Flat.width s ≤ widthBudget)
    (_hn : Nat.card (FocusIdx m (X × H)) * Nat.card B ^ 2 ≤ sizeBudget)
    (_hTest : HasTest R A T B V L (red ∘ U) (red ∘ C) err),
    c + Flat.width {A, M, T} * Real.log m + dist A T * Real.log (Nat.card B) ≤
      fee + max
        (u + dist A T * Real.log m + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log m + Real.log 2)) +
      2 * Flat.width s * Real.log 2 + 1
end OAI.NumberTheory.ABC.Cost
end
end
end Source158
section Source159
section
namespace OAI.NumberTheory.ABC.Cost
open NumberField
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TestSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    letI := d.finMinus
    letI := d.finPlus
    letI := d.finD
    letI := d.altFin
    letI := d.colFin
    letI := d.rowFin
    letI := r.finB
    letI := r.finV
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    ∀ i : Fin σ.N,
    HasTest R σ.scene.A σ.scene.T (Fin σ.n → r.B) (Fin σ.n → r.V) d.layout
      (r.red ∘ d.U i.val) (r.red ∘ d.C i)
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180)
end OAI.NumberTheory.ABC.Cost
end
end Source159
section Source160
section
namespace OAI.NumberTheory.ABC.Cost
open Matrix
open scoped Kronecker
variable {R A K I J U V : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma leftInverse_detect [CommRing R] [CommRing A] [Nontrivial A] [Field K]
    [Fintype I] [Fintype J] [DecidableEq J]
    {q : R →+* A} (hq : Function.Surjective q)
    {i : R →+* K} (hi : Function.Injective i)
    {S : Matrix I J R} {B : Matrix J I A} (h : B * S.map q = 1) :
    ∃ C : Matrix J I K, C * S.map i = 1 := by
  obtain ⟨T, hT⟩ : ∃ T : Matrix J I R, T.map q = B :=
    ⟨B.map (fun a => (hq a).choose), Matrix.ext fun _ _ => (hq _).choose_spec⟩
  have hn : (T * S).det ≠ 0 := by
    intro hz
    have hd : ((T * S).map q).det = 0 :=
      (q.map_det _).symm.trans (by rw [hz, map_zero])
    rw [Matrix.map_mul, hT, h, Matrix.det_one] at hd
    exact one_ne_zero hd
  have hu : IsUnit ((T * S).map i).det := by
    rw [show ((T * S).map i).det = _ from (i.map_det _).symm, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff i hi).mpr hn
  refine ⟨((T * S).map i)⁻¹ * T.map i, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma leftInverse_of_kronecker [Semiring R] [Fintype U] [Fintype I]
    [DecidableEq V] [DecidableEq J] [Nonempty V]
    {P : Matrix U V R} {S : Matrix I J R} {B : Matrix (V × J) (U × I) R}
    (h : B * (P ⊗ₖ S) = 1) :
    ∃ C : Matrix J I R, C * S = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨Matrix.of (fun j i => ∑ u, B (v,j) (u,i) * P u v), ?_⟩
  ext j k
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e := congrArg (fun M => M (v,j) (v,k)) h
  simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Prod.mk.injEq, true_and, ← mul_assoc] using e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma leftInverse_sub [Ring R] [Fintype I] [DecidableEq J]
    {S T : Matrix I J R} (hST : ∀ i, (∀ j, S i j = 0) ∨ (∀ j, T i j = 0))
    {B : Matrix J I R} (h : B * S = 1) :
    ∃ C : Matrix J I R, C * (S - T) = 1 := by
  classical
  refine ⟨Matrix.of (fun j i => if ∀ k, T i k = 0 then B j i else 0), ?_⟩
  rw [← h]
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.of_apply, Matrix.sub_apply]
  split
  · next ht => rw [ht, sub_zero]
  · next ht => rw [zero_mul, ((hST i).resolve_right ht), mul_zero]
end OAI.NumberTheory.ABC.Cost
end
end Source160
section Source161
section
namespace OAI.NumberTheory.ABC.Cost.Data
open NumberField OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
namespace Residue
variable {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma card_B_le : @card r.B r.finB ≤ @card r.V r.finV := by
  let _ := r.finB
  let _ := r.finV
  let _ := r.decB
  let _ := d.inhMinus
  obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
  calc
    _ = (r.π * r.Fminus a).rank := by rw [r.proj_minus, Matrix.rank_one]
    _ ≤ r.π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ card r.V := Matrix.rank_le_card_width _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma left_inv_first_red (i : Fin σ.N) :
    letI := d.rowFin
    letI := d.colDec
    ∃ B : Matrix d.Col d.Row (ZMod p), B * (d.probe i d.first).map r.red = 1 := by
  let _ := d.rowFin
  let _ := d.colDec
  let _ := d.inhPlus
  let _ := r.inhB
  let _ := r.finV
  let _ := r.decB
  obtain ⟨m⟩ := (inferInstance : Nonempty (Fin σ.n → d.Plus))
  obtain ⟨D, hD⟩ := r.decode i m
  have hsmall : ((∅ : Finset (Fin σ.n)).card : ℝ) ≤ σ.beta * σ.n := by
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ σ.S := le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 10) σ.hS
    unfold Scale.beta
    positivity
  have h := (hD i (fun j => r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  exact leftInverse_of_kronecker h
end Residue
variable (d : Data K σ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma left_inv_first (h : d.Decodable) (i : Fin σ.N) :
    letI := d.rowFin
    letI := d.colDec
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first).map (algebraMap (𝓞 K) K) = 1 := by
  let _ := d.rowFin
  let _ := d.colDec
  let _ := d.colFin
  obtain ⟨_, hf⟩ := h
  obtain ⟨p, hp, r, -⟩ := hf.exists
  obtain ⟨_, hB⟩ := r.left_inv_first_red i
  exact leftInverse_detect (i := algebraMap (𝓞 K) K)
    (ZMod.ringHom_surjective r.red) Subtype.val_injective hB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma left_inv_diff (h : d.Decodable) (i : Fin σ.N) (l : d.Alt) (hl : l ≠ d.first) :
    letI := d.rowFin
    letI := d.colDec
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1 := by
  let _ := d.rowFin
  let _ := d.colDec
  obtain ⟨B, hB⟩ := d.left_inv_first h i
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  refine leftInverse_sub ?_ hB
  intro r
  simp only [Matrix.map_apply]
  by_cases hz : ∀ c, d.probe i d.first r c = 0
  · exact Or.inl (by simp only [hz, map_zero, implies_true])
  · obtain ⟨c, hc⟩ := not_forall.mp hz
    exact Or.inr (by simp only [d.disjoint i l hl r c hc, map_zero, implies_true])
end OAI.NumberTheory.ABC.Cost.Data
end
end Source161
section Source162
section
namespace OAI.NumberTheory.ABC.Cost.Data
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open OAI.NumberTheory.Transcendence.Tensor Filter
variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem select_residue (hd : d.Decodable)
    {H : ColdPrice K} (hH : Recovery H) (w : ℝ)
    {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 K) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : d.Residue p)
      (R : UpperPrice (ZMod p)) (b : ℕ),
      R.Recovers w b H r.red L F ∧
      Nat.card X * Nat.card (Fin σ.n → r.B) ^ 2 ≤ b ∧
      Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ b := by
  let _ := d.finD
  obtain ⟨e, he⟩ := hd
  let c := σ.N * (Nat.card d.D ^ σ.n)^2
  obtain ⟨p, ⟨hp, r, hr⟩, recov, hx, hc⟩ :=
    (he.and_eventually ((hH L F w (1 + e * σ.n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  let _ := r.finV
  let _ := r.finB
  obtain ⟨R, hR⟩ := recov r.red
  have hv : Nat.card r.V ≤ p ^ e := by rwa [Nat.card_eq_fintype_card]
  have hb : Nat.card r.B ≤ p ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact r.card_B_le.trans hr
  refine ⟨p, hp, r, R, _, hR, ?_, ?_⟩
  · simpa only [Nat.card_fun, Nat.card_fin, pow_add, pow_one, pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb σ.n) 2)
  · calc
      _ = c * (Nat.card r.B ^ σ.n * Nat.card r.V ^ σ.n) := by
        simp only [TailIdx, Nat.card_prod, Nat.card_fun, Nat.card_fin, c, pow_two]
        ac_rfl
      _ ≤ p * ((p ^ e)^σ.n * (p ^ e)^σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add, pow_one, pow_mul, pow_two]
end OAI.NumberTheory.ABC.Cost.Data
end
end Source162
section Source165
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.Scene
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Flat Cap
open scoped RealInnerProductSpace
variable (s : Scene)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma support_identity (v : Plane) :
    Cap.support s.sites v + Cap.support {s.A, s.M} v =
    Cap.support {s.A, s.M, s.T} v + Cap.support {s.A, s.M, s.L} v := by
  rw [show s.sites = {s.L, s.T, s.A, s.M} by ext; simp [sites]; tauto]
  rw [show ({s.A, s.M, s.T} : Finset Plane) = {s.T, s.A, s.M} by ext; simp; tauto]
  rw [show ({s.A, s.M, s.L} : Finset Plane) = {s.L, s.A, s.M} by ext; simp; tauto]
  rw [ins (Finset.insert_nonempty ..), ins (Finset.insert_nonempty ..),
      ins (Finset.insert_nonempty ..)]
  rcases le_total 0 (v 0) with hv|hv
  · have hl : ⟪s.L, v⟫ ≤ Cap.support {s.A, s.M} v := by
      refine le_trans ?_ (le_support (show s.M ∈ ({s.A, s.M} : Finset Plane) by simp) v)
      simp [L, M, pt, PiLp.inner_apply, Fin.sum_univ_two, hv]
    rw [max_eq_right (hl.trans (le_max_right ..)), max_eq_right hl]
  · have ht : ⟪s.T, v⟫ ≤ Cap.support {s.A, s.M} v := by
      refine le_trans ?_ (le_support (show s.A ∈ ({s.A, s.M} : Finset Plane) by simp) v)
      simp [T, A, pt, PiLp.inner_apply, Fin.sum_univ_two]
      linarith only [hv, mul_nonpos_of_nonpos_of_nonneg hv (zero_le_one.trans s.gone)]
    rw [max_eq_right ht, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma width_identity :
    width s.sites + dist s.A s.M =
    width {s.A, s.M, s.T} + width {s.A, s.M, s.L} := by
  rw [← width_pair, width_eq, width_eq, width_eq, width_eq, ← mul_add, ← mul_add,
      ← integral_add (Cap.integrable _) (Cap.integrable _),
      ← integral_add (Cap.integrable _) (Cap.integrable _)]
  exact congrArg _ (integral_congr_ae (.of_forall (support_identity s)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width_increment :
    width s.sites = width {s.A, s.M, s.T} +
      (dist s.A s.L + dist s.M s.L - dist s.A s.M) / 2 := by
  linarith only [s.width_identity, dist_comm s.L s.A,
    show width {s.A, s.M, s.L} = (dist s.A s.M + dist s.M s.L + dist s.L s.A) / 2
      from width_triangle ..]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width_eq_perimeter :
    width s.sites = (dist s.A s.L + 1 + dist s.M s.T + dist s.A s.T) / 2 := by
  rw [width_increment, width_triangle, perim3, dist_comm s.M s.L,
      dist_comm s.T s.A, dist_LM]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width_upper : width s.sites ≤ dist s.A s.T + s.t ^ 2 := by
  rw [width_eq_perimeter, dist_AT]
  linarith only [s.al.2, s.mt', sq_nonneg s.t,
    mul_le_mul_of_nonneg_left s.gone s.mt.1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width_lower :
    dist s.A s.T + s.t ^ 2 / 10 ≤ width {s.A, s.M, s.T} := by
  rw [width_triangle, perim3, dist_comm s.T s.A, dist_AT]
  linarith only [s.mt.1, s.am]
end OAI.NumberTheory.ABC.Cost.Scene
end
end Source165
section Source168
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Finset
open Real (exp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma markedTensor_pigeonhole {x : ℝ} {N : ℕ}
    (hx : 1 ≤ x) (hN : exp (1000*x) ≤ N)
    (f : ℕ → ℝ) (hf : f N - f 1 ≤ 100*x) :
    ∃ i : Fin N, 1 ≤ i.val ∧
      ∀ k : ℝ, 0 ≤ k → k ≤ 2 * exp (100*x) →
      k * f (i.val+1) ≤ k * f i.val + 1 := by
  have hnx : (1 : ℝ) < N := lt_of_lt_of_le
    ((lt_add_of_pos_left _ (by linarith : 0 < 1000*x)).trans_le (Real.add_one_le_exp _))
    hN
  have hn : 1 < N := by exact_mod_cast hnx
  have hxp : 1 ≤ exp (100*x) := Real.one_le_exp (by linarith)
  have h : (∑ i ∈ Ico 1 N, 2 * exp (100*x) * (f (i+1) - f i)) ≤
      ∑ _i ∈ Ico 1 N, (1 : ℝ) := by
    rw [← Finset.mul_sum, sum_Ico_sub _ hn.le, sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub hn.le, Nat.cast_one]
    calc
      _ ≤ 2 * exp (100*x) * (100*x) := by gcongr
      _ = (200*x + 1) * exp (100*x) - exp (100*x) := by ring
      _ ≤ exp (900*x) * exp (100*x) - 1 := by
        gcongr
        exact le_trans (by linarith) (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_add, show 900*x + 100*x = 1000*x by ring]
        gcongr
  obtain ⟨i,hi,hstep⟩ := exists_le_of_sum_le (nonempty_Ico.mpr hn) h
  obtain ⟨hip,hin⟩ := mem_Ico.mp hi
  refine ⟨⟨i,hin⟩,hip,fun k hk hku => ?_⟩
  rw [← sub_le_iff_le_add', ← mul_sub]
  rcases le_total 0 (f (i+1) - f i) with hpos|hneg
  · exact (mul_le_mul_of_nonneg_right hku hpos).trans hstep
  · exact (mul_nonpos_of_nonneg_of_nonpos hk hneg).trans zero_le_one
variable {K X : Type} [Field K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma markedTensor_abv {v : AbsoluteValue K ℝ} (m : ℕ) {U C : X → K} {e c : ℝ}
    (he : 0 ≤ e) (hU : ∀ x, v (U x) ≤ exp e)
    (hC : ∀ x, v (C x) ≤ exp c) (z : Fin m × (Fin m → X)) :
    v (markedTensor m U C z) ≤ exp (c + m * e) := by
  rcases z with ⟨k,x⟩
  rw [markedTensor_eq_mul_prod_erase, map_mul, map_prod, Real.exp_add]
  refine mul_le_mul (hC _) ?_ (prod_nonneg fun _ _ => v.nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ ∏ _j ∈ univ.erase k, exp e :=
      prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => hU _)
    _ = exp ((univ.erase k).card * e) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      gcongr
      exact (card_erase_le ..).trans_eq (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma markedTensor_price_le [Finite X]
    (H : ColdPrice K) (m : ℕ) (L : Layout Plane X) (M : Plane)
    (T U C : X → K) (f : Bool × X → X)
    (hf : ((Layout.atom M Bool).prod L).Local L f)
    (hU : ∀ x, U x = T (f (false,x)))
    (hC : ∀ x, C x = T (f (true,x))) :
    H.val (wave L M m) (markedTensor m U C) ≤ ↑((m : ℝ) * H.real L T) := by
  calc
    _ ≤ H.val (L.pow m) (tpow T m) := by
      refine H.val_le_of_pull (f := fun (k,x) j => f (decide (j = k), x j)) ?_ ?_
      · rintro a ⟨k,x⟩ ⟨k',x'⟩ ⟨hk,hx⟩ j
        exact hf a ⟨fun e => congrArg (fun i => decide (j = i)) (hk e), hx j⟩
      · rintro ⟨k,x⟩
        exact prod_congr rfl (fun j _ => by
          by_cases hj : j = k <;> simp [hj, hU, hC])
    _ = m • H.val L T := H.val_tpow L T m
    _ ≤ _ := by
      rw [← nsmul_eq_mul, WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (H.val_le_real L T) m
end OAI.NumberTheory.ABC.Cost
end Source168
section Source169
namespace OAI.NumberTheory.ABC.Scale
open Real (exp log)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma ceil_exp_le {x : ℝ} (hx : 0 ≤ x) :
    (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x :=
  Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma log_ceil_exp_le {x : ℝ} (hx : 0 ≤ x) :
    log ⌈exp x⌉₊ ≤ 1 + x := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.exp_pos x))),
    Real.exp_add]
  refine (ceil_exp_le hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos x).le)
  exact le_trans (by norm_num) (Real.add_one_le_exp 1)
section
variable (σ : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_le_S : 1 ≤ σ.S := σ.S_gt_one.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_le_B : 1 ≤ σ.B := one_le_pow₀ σ.one_le_S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_le_nB : 1 ≤ σ.n * σ.B :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) σ.one_le_B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mstar_le : σ.mstar ≤ 2 * exp (100 * σ.n * σ.B) :=
  ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_log_mstar : 100 * σ.n * σ.B ≤ log σ.mstar :=
  (Real.le_log_iff_exp_le (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.le_ceil _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_mstar_le : log σ.mstar ≤ 101 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_N_le : log σ.N ≤ 1001 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]
end
end OAI.NumberTheory.ABC.Scale
end Source169
section Source170
namespace OAI.NumberTheory.ABC.Cost.Final
open OAI.NumberTheory.Transcendence.Tensor Real
variable (σ : Scale)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma one : 1 ≤ (((σ.n : ℝ) * σ.S ^ 120)) :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) (one_le_pow₀ σ.one_le_S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma span : (dist σ.scene.A σ.scene.T) + 2 ≤ σ.S ^ 21 := by
  rw [Scene.dist_AT]
  calc
    _ ≤ 5 * σ.scene.g := by linarith only [σ.scene.gone]
    _ ≤ _ := σ.mul_power_le (by norm_num) (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma width : (Flat.width σ.scene.sites) + 1 ≤ σ.S ^ 21 := by
  have : σ.scene.t ^ 2 ≤ 1 := by
    nlinarith only [σ.scene.th.1, σ.scene.th.2]
  linear_combination σ.scene.width_upper + this + span σ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma fee : markingCost σ ≤ 2 * (((σ.n : ℝ) * σ.S ^ 120)) := by
  have := σ.one_le_S
  rw [markingCost, Scale.zeta, one_div, div_inv_eq_mul, two_mul]
  refine add_le_add (one σ) ?_
  calc
    _ ≤ σ.S ^ 21 * 300 * σ.S := by gcongr; exact width σ
    _ = 300 * σ.S ^ 22 := by ring
    _ ≤ σ.S ^ 120 := σ.mul_power_le (by norm_num) (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma bit : (Flat.width σ.scene.sites) * log 2 ≤ (((σ.n : ℝ) * σ.S ^ 120)) := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S ^ 21 * 1 := mul_le_mul
      (by linarith only [width σ])
      (by linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
      (log_nonneg (by norm_num)) (by positivity)
    _ ≤ σ.S ^ 120 := by rw [mul_one]; gcongr; decide
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast σ.hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma premium : (dist σ.scene.A σ.scene.T) * (σ.n * σ.S ^ 5) ≤ (((σ.n : ℝ) * σ.S ^ 120)) := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S ^ 21 * (σ.n * σ.S ^ 5) := by gcongr; linarith only [span σ]
    _ = σ.n * σ.S ^ 26 := by ring
    _ ≤ (((σ.n : ℝ) * σ.S ^ 120)) := by gcongr; decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma rate : σ.scene.t ^ 2 * σ.B = σ.S ^ 120 := by
  have := σ.S_pos
  change (1 / σ.S ^ 40) ^ 2 * σ.S ^ 200 = _
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma gain :
    (dist σ.scene.A σ.scene.T) * log σ.mstar + 10 * (((σ.n : ℝ) * σ.S ^ 120)) ≤ Flat.width {σ.scene.A, σ.scene.M, σ.scene.T} * log σ.mstar := by
  have : 0 ≤ log σ.mstar := log_natCast_nonneg _
  linear_combination
    log σ.mstar * σ.scene.width_lower +
    (σ.scene.t ^ 2 / 10) * σ.le_log_mstar -
    10 * (σ.n : ℝ) * rate σ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma full : (Flat.width σ.scene.sites) * log σ.mstar ≤ (dist σ.scene.A σ.scene.T) * log σ.mstar + σ.n * σ.S ^ 180 := by
  have : 0 ≤ log σ.mstar := log_natCast_nonneg _
  have small : 101 * σ.S ^ 120 ≤ σ.S ^ 180 := σ.mul_power_le (by norm_num) (by decide)
  linear_combination
    log σ.mstar * σ.scene.width_upper +
    σ.scene.t ^ 2 * σ.log_mstar_le +
    101 * (σ.n : ℝ) * rate σ + (σ.n : ℝ) * small
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mismatch {u P v b : ℝ} (hu : u ≤ P) (hv : v ≤ σ.n * σ.S ^ 5 + b) :
    markingCost σ +
        max
          (u + (dist σ.scene.A σ.scene.T) * log σ.mstar + (dist σ.scene.A σ.scene.T) * v)
          (P + (dist σ.scene.A σ.scene.T) * b - σ.n * σ.S ^ 180 + (Flat.width σ.scene.sites) * (log σ.mstar + log 2)) +
        2 * (Flat.width σ.scene.sites) * log 2 + 1 <
      P - 3 * σ.n * σ.S ^ 120 +
        Flat.width {σ.scene.A, σ.scene.M, σ.scene.T} * log σ.mstar + (dist σ.scene.A σ.scene.T) * b := by
  have upper :
      max
        (u + (dist σ.scene.A σ.scene.T) * log σ.mstar + (dist σ.scene.A σ.scene.T) * v)
        (P + (dist σ.scene.A σ.scene.T) * b - σ.n * σ.S ^ 180 + (Flat.width σ.scene.sites) * (log σ.mstar + log 2)) ≤
      P + (dist σ.scene.A σ.scene.T) * b + (dist σ.scene.A σ.scene.T) * log σ.mstar + (((σ.n : ℝ) * σ.S ^ 120)) :=
    max_le
      (by linear_combination hu + (dist σ.scene.A σ.scene.T) * hv + premium σ)
      (by linear_combination full σ + bit σ)
  have gap : 0 < (((σ.n : ℝ) * σ.S ^ 120)) := zero_lt_one.trans_le (one σ)
  linear_combination fee σ + upper + 2 * bit σ + one σ + gap + gain σ
end OAI.NumberTheory.ABC.Cost.Final
namespace OAI.NumberTheory.ABC.Cost
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma small_step {σ : Scale} (f : ℕ → ℝ)
    (bd : f σ.N - f 1 ≤ 3 * σ.n * σ.S ^ 120) :
    ∃ i : Fin σ.N, 1 ≤ i.val ∧ f (i.val + 1) ≤ f i.val + 1 / (2 * σ.mstar) := by
  have hs := σ.one_le_S
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  obtain ⟨i, hi, step⟩ := markedTensor_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _) (fun j => 2 * f j) (by
      calc
        _ ≤ 6 * σ.n * σ.S ^ 120 := by linear_combination 2 * bd
        _ ≤ 100 * (σ.n * σ.B) := by rw [← mul_assoc]; unfold Scale.B; gcongr <;> norm_num)
  specialize step σ.mstar hm.le (by rw [← mul_assoc]; exact σ.mstar_le)
  refine ⟨i, hi, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linear_combination step
end OAI.NumberTheory.ABC.Cost
end Source170
section Source173
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor Flat.Cap Filter Topology
open Real (log)
open scoped Classical
variable {K X I : Type} [Field K] [Finite X] [Fintype I] [DecidableEq I]
  {v : AbsoluteValue K ℝ} (p : PlanePrice v)
  {L : Layout Plane X} {a b c : Plane}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma switch
    {T U : X → K} {f g h : X → I}
    (hf : L.At a f) (hg : L.At b g) (hh : L.At c h)
    (he : ∀ x, T x ≠ 0 → f x = g x)
    (hU : ∀ x, U x = if f x = h x then T x else 0)
    {J : Finset ℕ} (hJ : J ⊆ Finset.range (Fintype.card I)) (free : ThreeAPFree (J : Set ℕ)) :
    let W := Fin (3 * Fintype.card I)
    p.val L U + p.val (Layout.shared ![a, b, c] J) (shared (Fin 3) J K) ≤
    p.val L T + (p.val (Layout.wire a c W) (wire W K) +
      p.val (Layout.wire b c W) (wire W K)) := by
  intro W
  let e := Fintype.equivFin I
  have bound (j : J) := Finset.mem_range.mp (hJ j.property)
  let m (x : I) (j : J) : W := ⟨(e x).val + j.val, by have := bound j; omega⟩
  let n (x : I) (j : J) : W := ⟨(e x).val + 2 * j.val, by have := bound j; omega⟩
  have match_iff (x y : I) (j : Fin 3 → J) :
      (m x (j 0) = m y (j 2) ∧ n x (j 1) = n y (j 2)) ↔ x = y ∧ ∀ a b, j a = j b := by
    constructor
    · simp only [m, n, W, Fin.mk.injEq]
      rintro ⟨hm, hn⟩
      have hj := free (j 0).property (j 1).property (j 2).property (by omega)
      have all (a) : j a = j 0 := by
        apply Subtype.ext
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl <;> omega
      exact ⟨e.injective (Fin.ext (by omega)), fun a b => (all a).trans (all b).symm⟩
    · rintro ⟨rfl, hj⟩
      rw [hj 0 2, hj 1 2]
      exact ⟨rfl, rfl⟩
  let pull (z : X × (Fin 3 → J)) := (z.1,
    (m (f z.1) (z.2 0), m (h z.1) (z.2 2)),
    (n (g z.1) (z.2 1), n (h z.1) (z.2 2)))
  simp only [← p.val_tmul]
  refine p.val_le_of_pull (f := pull) ?_ ?_
  · rintro s x y ⟨hxy, hj⟩
    refine ⟨hxy, ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro rfl; exact congrArg₂ m (hf _ _ hxy) (hj 0 rfl)
    · rintro rfl; exact congrArg₂ m (hh _ _ hxy) (hj 2 rfl)
    · rintro rfl; exact congrArg₂ n (hg _ _ hxy) (hj 1 rfl)
    · rintro rfl; exact congrArg₂ n (hh _ _ hxy) (hj 2 rfl)
  · rintro ⟨x, j⟩
    by_cases hx : T x = 0
    · simp [tmul_apply, pull, hU, hx]
    · simp only [tmul_apply, pull, hU, shared, wire, ← he x hx,
        mul_ite, mul_one, mul_zero, ← ite_and]
      exact if_congr (and_comm.trans ((match_iff _ _ _).symm.trans and_comm)) rfl rfl
variable [Nonempty I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma switch_estimate
    {T U : X → K} {f g h : X → I}
    (hf : L.At a f) (hg : L.At b g) (hh : L.At c h)
    (he : ∀ x, T x ≠ 0 → f x = g x)
    (hU : ∀ x, U x = if f x = h x then T x else 0) :
    let r := log (Fintype.card I)
    let w := Flat.width {a, b, c}
    p.val L U + (↑(w * (r - 4 * √r)) : WithBot ℝ) ≤
    p.val L T + (↑((dist a c + dist b c) * (log 3 + r)) : WithBot ℝ) := by
  intro r w
  obtain ⟨J, hJ, card, free⟩ := rothNumberNat_spec (Fintype.card I)
  have bound : (Fintype.card I : ℝ) * Real.exp (-4 * √r) ≤ J.card :=
    card ▸ Behrend.roth_lower_bound
  have hpos : 0 < (J.card : ℝ) := lt_of_lt_of_le (by positivity) bound
  have lower : r - 4 * √r ≤ log J.card := by
    have := Real.log_le_log (by positivity) bound
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_exp, neg_mul] at this
  have : Nonempty (J : Type) :=
    (Finset.card_pos.mp (by exact_mod_cast hpos)).to_subtype
  refine le_trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_left lower (p.width_nonneg _ (by simp))))) ?_
  have img : Finset.univ.image ![a, b, c] = {a, b, c} := by simp [Fin.univ_succ]
  have : NeZero (3 * Fintype.card I) := ⟨by positivity⟩
  have sw := switch p hf hg hh he hU hJ free
  dsimp only at sw
  rw [p.val_shared, p.val_wire, p.val_wire, img, width_pair, width_pair,
      ← WithBot.coe_add, ← add_mul] at sw
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
      (by positivity : (Fintype.card I : ℝ) ≠ 0)] using sw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma sublinear {x A B : ℝ} (h : ∀ n : ℕ, n * x ≤ A + B * √(n : ℝ)) :
    x ≤ 0 := by
  have ha : Tendsto (fun n : ℕ => A / n + B / √(n : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := A)).div_atTop tendsto_natCast_atTop_atTop).add
      ((tendsto_const_nhds (x := B)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine ge_of_tendsto ha ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [show B / √(n : ℝ) = B * √n / n by
    rw [div_eq_div_iff (by positivity) (by positivity),
      mul_assoc, ← sq, Real.sq_sqrt (by positivity)],
    ← add_div, le_div_iff₀' (by positivity)]
  exact h n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copy_filter_bound
    {T U : X → K} {f g h : X → I}
    (hf : L.At a f) (hg : L.At b g) (hh : L.At c h)
    (he : ∀ x, T x ≠ 0 → f x = g x)
    (hU : ∀ x, U x = if f x = h x then T x else 0) :
    p.val L U ≤ p.val L T +
      (↑((dist a c + dist b c - dist a b) / 2 * log (Fintype.card I)) : WithBot ℝ) := by
  by_cases hu : U = 0
  · rw [hu, p.val_zero]
    exact bot_le
  have ht : T ≠ 0 := by
    rintro rfl
    exact hu (funext fun x => by simp [hU])
  let w := Flat.width {a, b, c}
  let r := log (Fintype.card I)
  let d := dist a c + dist b c
  rw [p.val_eq_real _ ht, p.val_eq_real _ hu, ← WithBot.coe_add,
      WithBot.coe_le_coe,
      show (dist a c + dist b c - dist a b) / 2 = d - w by
        dsimp only [d, w]
        rw [width_triangle, perim3, dist_comm c a]; ring,
      ← sub_nonpos]
  refine sublinear (A := d * log 3) (B := w * 4 * √r) fun n => ?_
  have at_n {a : Plane} {f : X → I} (hf : L.At a f) :
      (L.pow n).At a (fun x => f ∘ x) :=
    fun _ _ h => funext fun i => hf _ _ (h i)
  have he_n (x) (hx : tpow T n x ≠ 0) : f ∘ x = g ∘ x := by
    simp [tpow_apply, Finset.prod_eq_zero_iff] at hx
    exact funext fun i => he _ (hx i)
  have hU_n (x) : tpow U n x = if f ∘ x = h ∘ x then tpow T n x else 0 := by
    split
    · rename_i eq
      rw [tpow_apply, tpow_apply]
      exact Finset.prod_congr rfl fun i _ =>
        (hU _).trans (ite_eq_left (congrFun eq i))
    · rename_i ne
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
      rw [tpow_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hU _).trans (ite_eq_right hi))
  have sw := switch_estimate p (at_n hf) (at_n hg) (at_n hh) he_n hU_n
  dsimp only at sw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
      Real.sqrt_mul (Nat.cast_nonneg _),
      p.val_tpow, p.val_tpow, p.val_eq_real _ ht, p.val_eq_real _ hu,
      ← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add, ← WithBot.coe_add,
      WithBot.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at sw
  linarith only [sw]
end OAI.NumberTheory.ABC.Cost
end
end Source173
section Source174
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma detector {K X I : Type} [Zero K] [Nonempty I] {L : Layout Plane X}
    {t : I → X → K} {s : Finset Plane} (block : IsBlock s L t) {a : Plane} (ha : a ∈ s) :
    ∃ f, L.At a f ∧ ∀ i x, t i x ≠ 0 → f x = i := by
  let ok (x : X) (i : I) := ∃ y, L.rel a x y ∧ t i y ≠ 0
  refine ⟨fun x => Classical.epsilon (ok x), ?_, ?_⟩
  · intro x y h
    refine congrArg _ (funext fun i => propext (exists_congr fun z => and_congr_left
      (fun _ => ⟨fun hx => L.trans (L.symm h) hx, fun hy => L.trans h hy⟩)))
  · intro i x h
    obtain ⟨y, hxy, hy⟩ := Classical.epsilon_spec
      (show ∃ i, ok x i from ⟨i, x, L.refl .., h⟩)
    exact block a ha _ _ _ _ (L.symm hxy) hy h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bonus_insert {s : Finset Plane} {a b c : Plane} (ha : a ∈ s) (hb : b ∈ s)
    (cap : Flat.width (insert c s) = Flat.width s + (dist a c + dist b c - dist a b) / 2) :
    Bonus (insert c s) s := by
  intro K _ v p I X _ _ _ L t z supp block cost
  let M := L.prod (Layout.atom c I)
  let T : X × I → K := (∑ i, t i) ∘ Prod.fst
  let u := fun i => tmul (t i) (fun j : I => if j = i then (1 : K) else 0)
  obtain ⟨f, hf, hf'⟩ := detector block ha
  obtain ⟨g, hg, hg'⟩ := detector block hb
  have upper : p.val M (∑ i, u i) ≤ p.val L (∑ i, t i) +
      (↑((dist a c + dist b c - dist a b) / 2 * Real.log (Fintype.card I)) : WithBot ℝ) := by
    have hd : p.val M T ≤ p.val L (∑ i, t i) :=
      p.val_pull_le _ (fun _ _ _ r => r.1)
    refine le_trans ?_ (add_le_add hd le_rfl)
    refine copy_filter_bound (f := f ∘ Prod.fst) (g := g ∘ Prod.fst) (h := Prod.snd) p
      (fun _ _ r => hf _ _ r.1) (fun _ _ r => hg _ _ r.1) (fun _ _ r => r.2 rfl) ?_ ?_
    · rintro ⟨x, j⟩ h
      obtain ⟨i, hi⟩ : ∃ i, t i x ≠ 0 := by
        by_contra! hh
        exact h (by simp [T, hh])
      exact (hf' i x hi).trans (hg' i x hi).symm
    · rintro ⟨x, j⟩
      simp only [Finset.sum_apply, u, T, tmul_apply, Function.comp_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      split
      · rename_i he
        subst j
        refine (Finset.sum_eq_single (f x)
          (fun i _ hi => Classical.byContradiction fun h => hi (hf' i x h).symm)
          (by simp)).symm
      · rename_i he
        exact Classical.byContradiction fun h => he (hf' j x h)
  have suppM : M.supp ⊆ (insert c s : Finset Plane) :=
    (L.supp_prod _).trans (Set.union_subset supp
      ((Layout.supp_atom ..).trans
        (Set.singleton_subset_iff.mpr (Finset.mem_insert_self ..))))
  have direct : IsBlock (insert c s) M u := by
    intro z hz i j x y r hx hy
    simp [u, tmul_apply] at hx hy
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx.1.symm.trans ((r.2 rfl).trans hy.1)
    · exact block _ hz _ _ _ _ r.1 hx.2 hy.2
  have lower :
      (z : WithBot ℝ) + ↑(Flat.width (insert c s) * Real.log (Fintype.card I)) ≤
        p.val M (∑ i, u i) := by
    rw [p.direct (Finset.insert_nonempty ..) suppM direct, ← soft_const]
    apply soft_mono (p.width_nonneg _ (Finset.insert_nonempty ..))
    intro i
    simpa only [M, u, p.val_tmul, p.val_delta, add_zero] using cost i
  rw [cap, add_mul, WithBot.coe_add, ← add_assoc, ← WithBot.coe_add] at lower
  exact (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (lower.trans upper)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Scene.bonus (s : Scene) : Bonus s.sites {s.A, s.M, s.T} := by
  have e : s.sites = insert s.L {s.A, s.M, s.T} := Finset.insert_comm ..
  rw [e]
  refine @bonus_insert {s.A, s.M, s.T} s.A s.M s.L (by simp) (by simp) ?_
  rw [← e]
  exact s.width_increment
end OAI.NumberTheory.ABC.Cost
end
end Source174
section Source175
section
namespace OAI.NumberTheory.ABC.Cost
open Real (log)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_nat_card_prod (X : Type*) (Y : Type*) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    log (Nat.card (X × Y)) = log (Nat.card X) + log (Nat.card Y) := by
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_nat_card_fun (X : Type*) (Y : Type*) [Finite X] :
    log (Nat.card (X → Y)) = Nat.card X * log (Nat.card Y) := by
  rw [Nat.card_fun, Nat.cast_pow, Real.log_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_card_prod (X : Type*) (Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    log (Fintype.card (X × Y)) = log (Fintype.card X) + log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_prod X Y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma log_card_fun (X : Type*) (Y : Type*) [DecidableEq X] [Fintype X] [Fintype Y] :
    log (Fintype.card (X → Y)) = Fintype.card X * log (Fintype.card Y) := by
  simpa only [Nat.card_eq_fintype_card] using log_nat_card_fun X Y
end OAI.NumberTheory.ABC.Cost
end
end Source175
section Source176
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma aspect176 {σ : Scale} {K : Type} [Field K] [NumberField K] {d : Data K σ}
    {p : ℕ} [Fact p.Prime] (r : d.Residue p) :
    log (Nat.card (Fin σ.n → r.V)) ≤
      σ.n * σ.S ^ 5 + log (Nat.card (Fin σ.n → r.B)) := by
  let _ := r.finV
  let _ := r.finB
  rw [log_nat_card_fun, log_nat_card_fun, Nat.card_fin, ← mul_add,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact mul_le_mul_of_nonneg_left r.aspect (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PriceJump : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K) (_menu : HeightPrice.Menu H) (_recover : Recovery H)
    (i : Fin σ.N) (_ipos : 1 ≤ i.val) (_wins : d.Wins i)
    (_tall : d.Tall (threshold σ)) (_dec : d.Decodable),
    letI := d.finiteX
    H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar <
      H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price_jump_of (stack : BoundSpec) (marked : MarkedBound)
    (test : TestSpec) (activate : Activation) :
    PriceJump := by
  intro K _ _ σ d H menu recover i ipos wins tall decodes
  let _ := d.finMinus
  let _ := d.finPlus
  let _ := d.finD
  let _ := d.altFin
  let _ := d.colFin
  let _ := d.rowFin
  by_contra! low
  have fee := marked d H i tall menu wins low
  obtain ⟨hU, hC⟩ := stack d H decodes
  specialize hU i.val ipos
  specialize hC i
  obtain ⟨p, hp, r, R, b, back, focalSize, tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (focus σ.mstar (d.U i.val) (d.C i))
  let _ := r.finV
  let _ := r.finB
  let _ := r.inhB
  have testOK := test d r R back.mid (le_max_left ..) tailSize i
  refine (Final.mismatch σ hU.upper (aspect176 r)).not_ge ?_
  refine activate σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout, rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold markingCost
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem noTransport_of
    (prices : ∀ K : Type, ∀ [Field K] [NumberField K],
      ∃ H : ColdPrice K, HeightPrice.Menu H ∧ Recovery H)
    (stack : BoundSpec) (jump : PriceJump) :
    NoTransport := by
  intro σ
  refine ⟨threshold σ, ?_⟩
  intro K _ _ d wins tall decodes
  let _ := d.finiteX
  obtain ⟨H, menu, recover⟩ := prices K
  obtain ⟨hU, _⟩ := stack d H decodes
  obtain ⟨i, ipos, step⟩ := small_step (σ := σ)
    (fun j => H.real d.layout (algebraMap _ K ∘ d.U j)) (by
      linear_combination (hU _ σ.N_pos).upper + (hU 1 zero_lt_one).lower)
  refine (jump d H menu recover i ipos (wins i) tall decodes).not_ge (step.trans ?_)
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  gcongr
  exact le_mul_of_one_le_left hm.le (by norm_num)
end OAI.NumberTheory.ABC.Cost
end Source176
end Port322
namespace Port322
section Source221
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
noncomputable section
open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel
variable (v : Profile) {X I : Type} [Fintype I]
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def fee (L : Layout Plane X) (T : X → ℂ) : WithBot ℝ :=
  if Nonempty X then logBot (v.ρ L T) else ⊥
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma fee_empty [IsEmpty X] (L : Layout Plane X) (T) :
    fee v L T = ⊥ := ite_eq_right (not_nonempty_iff.mpr inferInstance)
variable [Finite X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma fee_zero (L : Layout Plane X) : fee v L 0 = ⊥ := by
  rcases isEmpty_or_nonempty X with h | h
  · exact fee_empty ..
  · rw [fee, ite_eq_left h, v.zero, logBot_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma exp_fee [Nonempty X] (L : Layout Plane X) (T) :
    expBot (fee v L T) = v.ρ L T := by
  rw [fee, ite_eq_left (by infer_instance), expBot_logBot (v.nonneg ..)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma fee_eq_log (L : Layout Plane X) {T : X → ℂ} (h : T ≠ 0) :
    fee v L T = Real.log (v.ρ L T) := by
  have : Nonempty X := (Function.ne_iff.mp h).nonempty
  have hpos := zero_lt_one.trans_le (v.one_le L h)
  rw [fee, ite_eq_left this, logBot_of_ne_zero hpos.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def flex : FlexPrice Plane (trivAV ℂ) where
  val := fee v
  ultra := trivAV_ultra _
  val_eq_bot := by
    intro X _ L T
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · simp [fee_eq_log _ _ h, h]
  val_tmul := by
    intro X Y _ _ L M T U
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_eq_expBot, expBot_add, exp_fee, exp_fee, exp_fee, v.mul]
  val_smul := by
    intro X _ L c T
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases eq_or_ne c 0 with rfl | h
    · simp [fee_zero, logBot_zero]
    rw [trivAV_eq_one h, logBot_one, zero_add, ← expBot_eq_expBot, exp_fee, exp_fee]
    refine (v.smul_le ..).antisymm ?_
    simpa [inv_smul_smul₀ h] using v.smul_le L (c • T) c⁻¹
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    rcases isEmpty_or_nonempty X with hX | hX
    · have hU : U = 0 := funext (by simp [h])
      simp [hU, fee_zero]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    exact v.mono ((L.res_iff M ..).mpr ⟨f, hf, h⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma exp_scaleBot {a : ℝ} (ha : 0 < a) (x : WithBot ℝ) :
    expBot (scaleBot a x) = expBot x ^ a := by
  induction x with
  | bot => simp [ha.ne', scaleBot_bot, expBot_bot]
  | coe x =>
    rw [scaleBot_coe, expBot_coe, expBot_coe, ← Real.exp_mul, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma direct_fee {s : Finset Plane} {L : Layout Plane X} {T : I → X → ℂ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (h : Profile.Block s L T) :
    fee v L (∑ i, T i) = soft (v.overhead s) (fun i => fee v L (T i)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [fee_empty, soft_bot]
  rcases (v.overhead_nn s).lt_or_eq with hw | hw
  · apply scaleBot_injective (inv_ne_zero hw.ne')
    apply expBot_injective
    rw [expBot_soft hw.ne']
    simpa only [exp_scaleBot (inv_pos.mpr hw), exp_fee] using v.direct h hs hL hw
  rw [← hw, soft_zero]
  apply le_antisymm
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [fee_zero]
    obtain ⟨i, hi⟩ := v.sum hL T
    refine le_trans ?_ (Finset.le_sup (f := fun i => fee v L (T i)) (Finset.mem_univ i))
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    simpa [← hw] using hi
  ·
    refine Finset.sup_le fun i _ => ?_
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    have hm := v.mono (h.extract hs hL hL (fun _ : Unit => i)
      (Function.injective_of_subsingleton _) (fun _ => L.res_refl _))
    simpa only [v.mul, v.sh_eq_exp, ← hw, zero_mul, Real.rpow_zero, mul_one] using hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def cold (ht : v.Tight) (hv : Score.Conic v) : ColdPrice ℂ where
  toFlexPrice := flex v
  width_nonneg s _ := by rw [← ht.overhead]; exact v.overhead_nn s
  width_singleton x := by rw [← ht.overhead, v.overhead_subsingleton (by simp)]
  direct hs hL h := by rw [← ht.overhead]; exact direct_fee _ hs hL h
  hom := by
    intro X _ L T a ha
    change fee v _ T = scaleBot a (fee v L T)
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero, scaleBot_bot]
    · have : Nonempty X := (Function.ne_iff.mp h).nonempty
      have he : v.log (L.map (a • ·)) T = a * v.log L T := by
        simpa only [id_eq, Layout.map_id] using hv.log_smul L T id ha.le
      rw [fee_eq_log _ _ h, fee_eq_log _ _ h, scaleBot_coe,
        Score.logρ_eq, Score.logρ_eq, he, mul_assoc]
variable (ht : v.Tight) (hv : Score.Conic v) {K : Subfield ℂ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma tpUpper : ((cold v ht hv).restrict K.subtype).tpUpper := by
  intro X _ L T p hp
  rw [ColdPrice.restrict_val]
  change fee v _ _ ≤ _
  rcases isEmpty_or_nonempty X with h | h
  · simp [fee_empty]
  rw [← expBot_le_expBot, exp_fee, expBot_coe, mul_comm,
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ht.good.tp hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma archOnly [NumberField K] (hf : ThermalPrice.Height K v) :
    ArchOnly ((cold v ht hv).restrict K.subtype) := by
  intro X _ L T hT hi hall
  let := Fintype.ofFinite X
  have : Nonempty X := (Function.ne_iff.mp hT).nonempty
  let H := (cold v ht hv).restrict K.subtype
  have hice : ThermalPrice.ice v L (K.subtype ∘ T) = H.real L T := by
    have h : K.subtype ∘ T ≠ 0 := by simpa [funext_iff] using hT
    apply WithBot.coe_eq_coe.mp
    rw [← H.val_eq_real L hT]
    exact (fee_eq_log _ _ h).symm
  have hmean : ∑ _σ : K →+* ℂ, (-1 + 0 : ℝ) < 0 :=
    Finset.sum_neg (by simp) Finset.univ_nonempty
  apply hf L T hT hi (fun _ => -1) 0 1 zero_lt_one hmean
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨E, Z, heq, he, hz⟩ := hall n
  dsimp only
  constructor
  ·
    intro σ
    refine ⟨E, ?_, ?_⟩
    · rw [heq, add_sub_cancel_left, hice, ← exp_fee]
      exact expBot_strictMono.monotone hz
    · simpa only [ThermalPrice.eu, archEu_mk, mul_neg_one] using he (.mk σ)
  ·
    refine ⟨tpow T n, ?_, 0, 1, odd_one, by simp, fun x => ?_⟩
    · rw [sub_self, show K.subtype ∘ (0 : (Fin n → X) → K) = 0 from funext (by simp), v.zero]
      positivity
    · simp only [neg_zero, zpow_zero, mul_one, Nat.cast_one]
      exact IsIntegral.prod _ (fun i _ => hi (x i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_of_heightObstruction (hp : TensorHeight.HeightObstruction)
    (K : Subfield ℂ) [NumberField K] (h : Complex.I ∈ K) :
    ∃ H : ColdPrice K, ArchOnly H ∧ H.tpUpper := by
  obtain ⟨v', ht', hv', hf⟩ := hp K h
  exact ⟨_, archOnly v' ht' hv' hf, tpUpper v' ht' hv'⟩
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end Source221
end Port322
namespace Port322
section Source094
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
variable {s : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Slot (s : ℕ) where
  root : Root s
  idx : Fin s
  lt : idx.val < root.step
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Slot.ext {x y : Slot s} (hr : x.root = y.root) (hi : x.idx = y.idx) : x = y := by
  cases x
  cases y
  cases hr
  cases hi
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Slot.code_injective : Function.Injective (fun v : Slot s => (v.root, v.idx)) :=
  fun _ _ e => Slot.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Slot.eqDec : DecidableEq (Slot s) :=
  letI := @Root.eqDec
  Slot.code_injective.decidableEq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Slot.enum : Fintype (Slot s) :=
  letI := @Root.enum
  Fintype.ofInjective _ Slot.code_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Slot.central [NeZero s] (j : Fin s) : Slot s :=
  ⟨Root.top s, j, by simp [Root.step, Root.top]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def smallWt (p : ℕ) (v : Slot s) : ℝ :=
  (p : ℝ)^v.idx.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def carnot (p : ℕ) (v : Slot s) : ℝ :=
  v.root.step * smallWt p v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Ambient (p s q : ℕ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (s:ℝ)^2 * q * (p:ℝ)^(s-1)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Aperture (p s q : ℕ) (a : ℝ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}
end OAI.NumberTheory.ABC.Decoder
end
end
end Source094
section Source095
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial Port322.MvPolynomial OAI.NumberTheory.ABC.Witt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def centerVar (p s : ℕ) [NeZero s] :
    W p s (MvPolynomial (Slot s) (ZMod p)) :=
  W.mk fun j => X (Slot.central j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Orbit (p s : ℕ) [Fact p.Prime] [NeZero s] where
  point : G s ℤ → Slot s → MvPolynomial (Slot s) (ZMod p)
  deg g v : Deg (carnot p) (carnot p v) (point g v)
  tri g (n m : Slot s →₀ ℕ) :
    letI := @Slot.eqDec
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      coeff m (aeval (point g) (monomial n (1 : ZMod p))) = if n = m then 1 else 0
  center (g : G s ℤ) :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    letI := @W.ringData.{0}
    ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
    WDeg (carnot p) s θ ∧ ∀ y : ℤ,
      W.map (aeval (point (g * central s y))) θ = y + centerVar p s
  line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (g * simple i x) v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def OrbitStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s], Nonempty (Orbit p s)
end OAI.NumberTheory.ABC.Decoder
end
end
end Source095
section Source096
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.NormalForm
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
universe u v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev WG (p s : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :=
  letI := @W.ringData.{u}
  G s (W p s R)
variable {p s : ℕ} [Fact p.Prime]
  {R : Type u} {S : Type v} {F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
variable {l h : WG p s R}
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsL (l : WG p s R) : Prop :=
  letI := @W.ringData.{u}
  ∀ (r : Root s) (j : Fin s), r.step ≤ j.val → (entry l r).slot j = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsH (h : WG p s R) : Prop :=
  letI := @W.ringData.{u}
  ∀ r : Root s, W.Starts r.step (entry h r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsL.one :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  IsL (1 : WG p s R) :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    intro r j _
    rw [entry_one, W.slot_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsH.one :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  IsH (1 : WG p s R) :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    intro r
    rw [entry_one]
    exact W.Starts.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsL.map (hl : IsL l) (f : F) :
  letI := @W.ringData.{u}
  letI := @W.ringData.{v}
  IsL (Unitriangular.map (W.map f) l) :=
  letI := @W.ringData.{u}
  letI := @W.ringData.{v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{v}
  by
    intro r j hj
    rw [entry_map, W.slot_map, hl r j hj, map_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsH.map (hh : IsH h) (f : F) :
  letI := @W.ringData.{u}
  letI := @W.ringData.{v}
  IsH (Unitriangular.map (W.map f) h) :=
  letI := @W.ringData.{u}
  letI := @W.ringData.{v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{v}
  by
    intro r j hj
    rw [entry_map, W.slot_map, hh r j hj, map_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsL.central_mul [NeZero s] (hl : IsL l) (y : W p s R) :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  IsL (central s y * l) :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    intro r j hj
    have h : Root.top s ≠ r := by
      rintro rfl
      rw [Root.step_top] at hj
      exact j.isLt.not_ge hj
    rw [entry_central_mul, ite_eq_right h, zero_add, hl r j hj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isH_simple [NeZero s] (i : Fin s) {x : W p s R} (hx : W.base x = 0) :
  letI := @W.ringData.{u}
  IsH (simple i x) :=
  letI := @W.ringData.{u}
  by
    intro r
    rw [entry_simple]
    split
    · next e => rw [← e, Root.step_simple, W.starts_one_iff, hx]
    · exact W.Starts.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsH.mul [CharP R p] {h₁ h₂ : WG p s R}
    (hh₁ : IsH h₁) (hh₂ : IsH h₂) :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  IsH (h₁ * h₂) :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    intro r
    rw [entry_mul]
    refine ((hh₁ r).add (hh₂ r)).add (W.Starts.sum fun k _ => ?_)
    rw [← r.step_add k]
    exact (hh₁ _).mul (hh₂ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def lo (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then x.slot j else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def hi (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then 0 else x.slot j
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_lo (n : ℕ) (x : W p s R) (j : Fin s) :
    (lo n x).slot j = if j.val < n then x.slot j else 0 := rfl
omit [Fact p.Prime] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_hi (n : ℕ) (x : W p s R) (j : Fin s) :
    (hi n x).slot j = if j.val < n then 0 else x.slot j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lo_add_hi (n : ℕ) (x : W p s R) :
  letI := @W.ringData.{u}
  lo n x + hi n x = x :=
  letI := @W.ringData.{u}
  by
    apply W.ext; intro j
    rw [W.slot_add_of_disjoint, slot_lo, slot_hi]
    · split
      · exact add_zero _
      · exact zero_add _
    · intro j
      rw [slot_lo, slot_hi]
      split
      · exact .inr rfl
      · exact .inl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lo_hi_add {n : ℕ} {x y : W p s R}
    (hx : ∀ j : Fin s, n ≤ j.val → x.slot j = 0)
    (hy : W.Starts n y) :
  letI := @W.ringData.{u}
  lo n (x + y) = x ∧ hi n (x + y) = y :=
  letI := @W.ringData.{u}
  by
    have hd : ∀ j, x.slot j = 0 ∨ y.slot j = 0 := by
      intro j
      rcases lt_or_ge j.val n with h | h
      · exact .inr (hy j h)
      · exact .inl (hx j h)
    constructor
    · apply W.ext; intro j
      rw [slot_lo, W.slot_add_of_disjoint _ _ hd]
      split
      · next h => rw [hy j h, add_zero]
      · next h => rw [hx j (not_lt.mp h)]
    · apply W.ext; intro j
      rw [slot_hi, W.slot_add_of_disjoint _ _ hd]
      split
      · next h => rw [hy j h]
      · next h => rw [hx j (not_lt.mp h), zero_add]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def splice (g : WG p s R) (r : Root s) : W p s R :=
  letI := @W.ringData.{u}
  entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
    hi (r.right k).step (splice g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem splice_eq (g : WG p s R) (r : Root s) :
  letI := @W.ringData.{u}
  splice g r = entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
    hi (r.right k).step (splice g (r.right k)) :=
  letI := @W.ringData.{u}
  by
    rw [splice]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def N (g : WG p s R) : WG p s R :=
  letI := @W.ringData.{u}
  G.ofEntry fun r => lo r.step (splice g r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tail (g : WG p s R) : WG p s R :=
  letI := @W.ringData.{u}
  G.ofEntry fun r => hi r.step (splice g r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_N (g : WG p s R) (r : Root s) :
  letI := @W.ringData.{u}
  entry (N g) r = lo r.step (splice g r) :=
  letI := @W.ringData.{u}
  entry_ofEntry _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_tail (g : WG p s R) (r : Root s) :
  letI := @W.ringData.{u}
  entry (tail g) r = hi r.step (splice g r) :=
  letI := @W.ringData.{u}
  entry_ofEntry _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isL_N (g : WG p s R) : IsL (N g) := by
  let _data0 := @W.ringData.{u}
  intro r j hj
  rw [entry_N, slot_lo, ite_eq_right hj.not_gt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isH_tail (g : WG p s R) : IsH (tail g) := by
  let _data0 := @W.ringData.{u}
  intro r j hj
  rw [entry_tail, slot_hi, ite_eq_left hj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factor (g : WG p s R) :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  N g * tail g = g :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    apply entry_ext
    intro r
    rw [entry_mul]
    simp only [entry_N, entry_tail]
    rw [lo_add_hi, splice_eq, sub_add_cancel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem splice_mul (hl : IsL l) (hh : IsH h) (r : Root s) :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  splice (l * h) r = entry l r + entry h r :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    induction r using (measure Root.step).wf.induction with
    | h r ih =>
      rw [splice_eq, entry_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [ih _ (r.step_left_lt k), ih _ (r.step_right_lt k),
        (lo_hi_add (hl _) (hh _)).1, (lo_hi_add (hl _) (hh _)).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem N_unique (hl : IsL l) (hh : IsH h) :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  N (l * h) = l :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    apply entry_ext
    intro r
    rw [entry_N, splice_mul hl hh, (lo_hi_add (hl _) (hh _)).1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tail_unique (hl : IsL l) (hh : IsH h) :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  tail (l * h) = h :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    have hf := factor (l * h)
    rw [N_unique hl hh] at hf
    exact mul_left_cancel hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_N (f : F) (g : WG p s R) :
  letI := @W.ringData.{u}
  letI := @W.ringData.{v}
  Unitriangular.map (W.map f) (N g) = N (Unitriangular.map (W.map f) g) :=
  letI := @W.ringData.{u}
  letI := @W.ringData.{v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{v}
  by
    have hf := N_unique ((isL_N g).map f) ((isH_tail g).map f)
    rw [← map_mul, factor] at hf
    exact hf.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsL.N_eq_self (hl : IsL l) : N l = l := by
  let _data0 := @W.ringData.{u}
  let _data1 := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  simpa only [mul_one] using N_unique hl .one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem N_one :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  N (1 : WG p s R) = 1 :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  IsL.one.N_eq_self
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isH_of_N_eq_one {g : WG p s R} (h : letI := @W.ringData.{u}; letI := @Unitriangular.groupData.{u}; N g = 1) : IsH g := by
  let _data0 := @W.ringData.{u}
  let _data1 := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  rw [← factor g, h, one_mul]
  exact isH_tail g
section
variable [CharP R p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem N_mul_right (g : WG p s R) (hh : IsH h) :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  N (g * h) = N g :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    have hf := N_unique (isL_N g) ((isH_tail g).mul hh)
    rw [← mul_assoc, factor] at hf
    exact hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem N_mul_N (g g' : WG p s R) :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  N (g * N g') = N (g * g') :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    rw [← N_mul_right _ (isH_tail g'), mul_assoc, factor]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsH.inv (hh : IsH h) :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  IsH h⁻¹ :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  by
    apply isH_of_N_eq_one
    rw [← N_mul_right _ hh, inv_mul_cancel, N_one]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coords (g : WG p s R) (v : Slot s) : R :=
  letI := @W.ringData.{u}
  (entry g v.root).slot v.idx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cell (p : ℕ) [Fact p.Prime] (x : Slot s → R) : WG p s R :=
  letI := @W.ringData.{u}
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < r.step then x ⟨r, j, h⟩ else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_cell (x : Slot s → R) (r : Root s) (j : Fin s) :
  letI := @W.ringData.{u}
  (entry (cell p x) r).slot j = if h : j.val < r.step then x ⟨r, j, h⟩ else 0 :=
  letI := @W.ringData.{u}
  by
    rw [cell, entry_ofEntry]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isL_cell (x : Slot s → R) : IsL (cell p x) := by
  intro r j hj
  rw [slot_cell, dite_eq_right hj.not_gt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coords_cell (x : Slot s → R) : coords (cell p x) = x := by
  funext v
  rw [coords, slot_cell, dite_eq_left v.lt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsL.cell_coords (hl : IsL l) : cell p (coords l) = l := by
  let _data0 := @W.ringData.{u}
  apply entry_ext
  intro r
  apply W.ext; intro j
  rw [slot_cell]
  split
  · rfl
  · next h => exact (hl _ _ (not_lt.mp h)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem N_cell (x : Slot s → R) : N (cell p x) = cell p x :=
  (isL_cell x).N_eq_self
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cell_coords_N (g : WG p s R) :
    cell p (coords (N g)) = N g :=
  (isL_N _).cell_coords
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_coords (f : F) (g : WG p s R) (v : Slot s) :
  letI := @W.ringData.{u}
  letI := @W.ringData.{v}
  f (coords g v) = coords (Unitriangular.map (W.map f) g) v :=
  letI := @W.ringData.{u}
  letI := @W.ringData.{v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{v}
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_cell (f : F) (x : Slot s → R) :
  letI := @W.ringData.{u}
  letI := @W.ringData.{v}
  Unitriangular.map (W.map f) (cell p x) = cell p (fun v => f (x v)) :=
  letI := @W.ringData.{u}
  letI := @W.ringData.{v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{v}
  by
    apply entry_ext
    intro r
    apply W.ext; intro j
    rw [entry_map, W.slot_map, slot_cell, slot_cell]
    split
    · rfl
    · rw [map_zero]
end OAI.NumberTheory.ABC.Decoder.NormalForm
end
end
end Source096
section Source097
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
universe u v
variable {σ : Type v} {R : Type u} [CommRing R]
variable {p s : ℕ} [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HasDegree (w : σ → ℝ) (g : WG p s (MvPolynomial σ R)) : Prop :=
  letI := @W.ringData.{max u v}
  ∀ r : Root s, WDeg w r.step (entry g r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsSmall (w : σ → ℝ) (g : WG p s (MvPolynomial σ R)) : Prop :=
  letI := @W.ringData.{max u v}
  ∀ r : Root s, WLow w 1 (entry g r)
variable {w : σ → ℝ} {g h : WG p s (MvPolynomial σ R)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_N {d : Root s → ℝ}
    (hg : letI := @W.ringData.{max u v}; ∀ r, WDeg w (d r) (entry g r))
    (hd : ∀ (r : Root s) k, d (r.left k) + d (r.right k) ≤ d r) :
  letI := @W.ringData.{max u v}
  ∀ r, WDeg w (d r) (entry (N g) r) :=
  letI := @W.ringData.{max u v}
  by
    have hlo {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (lo n x) := by
      intro j; rw [slot_lo]
      split
      · exact hx j
      · exact Deg.zero
    have hhi {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (hi n x) := by
      intro j; rw [slot_hi]
      split
      · exact Deg.zero
      · exact hx j
    have bound (r) : WDeg w (d r) (splice g r) := by
      induction r using (measure Root.step).wf.induction with
      | h r ih =>
        rw [splice_eq]
        refine (hg r).sub (WDeg.sum fun k _ => ?_)
        exact ((hlo (ih _ (r.step_left_lt k)) _).mul
          (hhi (ih _ (r.step_right_lt k)) _)).mono (hd r k)
    intro r
    rw [entry_N]
    exact hlo (bound r) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem HasDegree.normal (hg : HasDegree w g) : HasDegree w (N g) := by
  let _data0 := @W.ringData.{max u v}
  apply degree_N hg
  intro r k
  rw [← Nat.cast_add, r.step_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsSmall.normal (hg : IsSmall w g) : IsSmall w (N g) := by
  let _data0 := @W.ringData.{max u v}
  simp only [IsSmall, wlow_iff_wdeg_neg] at *
  apply degree_N hg
  intros
  norm_num
variable {x : Slot s → MvPolynomial σ R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem HasDegree.mul (hg : HasDegree w g) (hh : HasDegree w h) :
  letI := @W.ringData.{max u v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{max u v}
  HasDegree w (g * h) :=
  letI := @W.ringData.{max u v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{max u v}
  by
    intro r
    rw [entry_mul]
    refine ((hg r).add (hh r)).add (WDeg.sum fun k _ => ?_)
    rw [← r.step_add k, Nat.cast_add]
    exact (hg _).mul (hh _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem HasDegree.onSlot (hg : HasDegree w g) (v : Slot s) :
    Deg w (carnot p v) (coords g v) :=
  hg v.root v.idx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasDegree_cell (hx : ∀ v, Deg w (carnot p v) (x v)) :
    HasDegree w (cell p x) := by
  let _data0 := @W.ringData.{max u v}
  intro r j
  rw [slot_cell]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Deg.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasDegree_simple (i : Fin s) {y : W p s (MvPolynomial σ R)}
    (hy : WDeg w 1 y) :
  letI := @W.ringData.{max u v}
  HasDegree w (simple i y) :=
  letI := @W.ringData.{max u v}
  by
    intro r
    rw [entry_simple]
    split
    next e => rwa [← e, Root.step_simple, Nat.cast_one]
    · exact WDeg.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsSmall.mul (hg : IsSmall w g) (hh : IsSmall w h) :
  letI := @W.ringData.{max u v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{max u v}
  IsSmall w (g * h) :=
  letI := @W.ringData.{max u v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{max u v}
  by
    intro r
    rw [entry_mul]
    refine ((hg r).add (hh r)).add (WLow.sum fun k _ => ?_)
    exact ((hg _).mul (hh _)).mono (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsSmall.onSlot (hg : IsSmall w g) (v : Slot s) :
    Low w (smallWt p v) (coords g v) := by
  let _data0 := @W.ringData.{max u v}
  simpa only [one_mul, smallWt, coords] using hg v.root v.idx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isSmall_cell (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (cell p x) := by
  let _data0 := @W.ringData.{max u v}
  intro r j
  rw [slot_cell, one_mul]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Low.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isSmall_simple (i : Fin s) {y : W p s (MvPolynomial σ R)}
    (hy : WLow w 1 y) :
  letI := @W.ringData.{max u v}
  IsSmall w (simple i y) :=
  letI := @W.ringData.{max u v}
  by
    intro r
    rw [entry_simple]
    split
    · exact hy
    · exact WLow.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsSmall.conj (hg : IsSmall w g) (hw : ∀ i, 0 ≤ w i)
    (h : WG p s (MvPolynomial σ R)) :
  letI := @W.ringData.{max u v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{max u v}
  IsSmall w (h * g * h⁻¹) :=
  letI := @W.ringData.{max u v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{max u v}
  by
    let I : Ideal (W p s (MvPolynomial σ R)) := {
      carrier := {y | WLow w 1 y}
      , add_mem' := WLow.add
      zero_mem' := WLow.zero
      smul_mem' := by
        intro x y hy
        change WLow w 1 (x * y)
        rw [← zero_add (1 : ℝ)]
        exact (WLow.any hw).mul hy
    }
    have criterion (a) : IsSmall w a ↔ Unitriangular.map (Ideal.Quotient.mk I) a = 1 := by
      constructor
      · intro ha
        apply entry_ext
        intro r
        rw [entry_map, entry_one, Ideal.Quotient.eq_zero_iff_mem]
        exact ha r
      · intro ha r
        change entry a r ∈ I
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← entry_map, ha, entry_one]
    rw [criterion, map_mul, map_mul, map_inv, (criterion g).mp hg, mul_one, mul_inv_cancel]
end OAI.NumberTheory.ABC.Decoder.NormalForm
end
end
end Source097
section Source098
section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial
variable {σ R : Type*} [CommSemiring R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optionEquivRight_monomial (m : Option σ →₀ ℕ) (a : R) :
    optionEquivRight R σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply, aeval_monomial, Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none, Option.elim_some, Erdos322Aux.rootAlias04, Polynomial.algebraMap_eq,
      map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optionEquivRight_coeff_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (n : ℕ) :
    ((optionEquivRight R σ f).coeff m).coeff n = f.coeff (Finsupp.optionElim n m) := by
  classical
  rw [← optionEquivLeft_coeff_coeff]
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [optionEquivRight_monomial, optionEquivLeft_monomial]
    by_cases h : j.some = m <;> by_cases h' : j none = n <;>
      simp [coeff_monomial, Polynomial.coeff_monomial, h, h']
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hf, hg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optionEquivRight_eval_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    ((optionEquivRight R σ f).coeff m).eval x =
      (aeval (fun i => Option.elim i (C x) X) f).coeff m := by
  have e : (mapAlgHom (Polynomial.aeval x)).comp (optionEquivRight R σ).toAlgHom =
      aeval (fun i => Option.elim i (C x) X) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply]
  rw [← e, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optionEquivRight_taylor_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    Polynomial.taylor x ((optionEquivRight R σ f).coeff m) =
      (optionEquivRight R σ
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j))) f)).coeff m := by
  have e : (mapAlgHom (Polynomial.taylorAlgHom x)).comp (optionEquivRight R σ).toAlgHom =
      (optionEquivRight R σ).toAlgHom.comp
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j)))) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply, add_comm]
  apply_fun fun g => (g f).coeff m at e
  rw [AlgHom.comp_apply, mapAlgHom_apply, coeff_map] at e
  exact e
end OAI.NumberTheory.ABC.Decoder
end
end Source098
section Source099
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R : Type*} [CommSemiring R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_option (w : σ → ℝ) (m : σ →₀ ℕ) (n : ℕ) :
    Finsupp.weight (fun i => Option.elim i 1 w) (Finsupp.optionElim n m) =
      n + Finsupp.weight w m := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index, Finsupp.weight_apply]
  · simp
  · simp
  · intros; exact add_smul _ _ _
variable {w : σ → ℝ} {f : MvPolynomial (Option σ) R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem option_degree_le {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} {k : ℕ} (h : d ≤ k + Finsupp.weight w m) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [optionEquivRight_coeff_coeff]
  apply hf.coeff_eq_zero
  rw [weight_option]
  refine h.trans_lt ?_
  gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem option_degree_coarse {d : ℕ} (hw : ∀ i, 0 ≤ w i)
    (hf : Deg (fun i => Option.elim i 1 w) (d : ℝ) f) (m : σ →₀ ℕ) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ d :=
  option_degree_le hf (le_add_of_nonneg_right (Witt.weight_nonneg hw m))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem option_leading {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} (hm : d ≤ Finsupp.weight w m) (x y : R) :
    (aeval (fun i => Option.elim i (C x) X) f).coeff m =
      (aeval (fun i => Option.elim i (C y) X) f).coeff m := by
  have h := option_degree_le hf (k := 0) (m := m) (by simpa)
  rw [← optionEquivRight_eval_coeff, ← optionEquivRight_eval_coeff,
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),
    Polynomial.eval_C, Polynomial.eval_C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem option_tri [DecidableEq σ]
    {y : σ → MvPolynomial σ R} (z : σ → MvPolynomial (Option σ) R)
    (hz : ∀ i, Deg (fun j => Option.elim j 1 w) (w i) (z i))
    (h0 : ∀ i, aeval (fun j => Option.elim j (0 : MvPolynomial σ R) X) (z i) = X i)
    (h1 : ∀ i, aeval (fun j => Option.elim j 1 X) (z i) = y i)
    (n m : σ →₀ ℕ) (h : Finsupp.weight w n ≤ Finsupp.weight w m) :
    (aeval y (monomial n (1 : R))).coeff m = if n = m then 1 else 0 := by
  have hf : Deg w (Finsupp.weight w n) (monomial n (1 : R)) := Deg.monomial le_rfl
  have he := option_leading (hf.aeval hz) h 1 0
  simpa only [map_one, map_zero, ← AlgHom.comp_apply, comp_aeval, h1, h0,
    aeval_X_left_apply, coeff_monomial] using he
end OAI.NumberTheory.ABC.Decoder
end
end
end Source099
section Source100
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
namespace NormalForm
open OAI.LinearAlgebra MvPolynomial Port322.MvPolynomial OAI.NumberTheory.ABC.Witt
universe u v w
variable (p : ℕ) {s : ℕ} [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def liftZ {R : Type u} [CommRing R] :
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  G s ℤ →* WG p s R :=
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  Unitriangular.map (Int.castRingHom (W p s R))
section
variable {R : Type u} {S : Type w} {σ : Type v} [CommRing R] [CommRing S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem entry_liftZ (g : G s ℤ) (r : Root s) :
  letI := @W.ringData.{u}
  (entry (liftZ p g) r : W p s R) = (entry g r : ℤ) :=
  letI := @W.ringData.{u}
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem liftZ_simple (i : Fin s) (x : ℤ) :
  letI := @W.ringData.{u}
  liftZ p (simple i x) = simple i (x : W p s R) :=
  letI := @W.ringData.{u}
  map_simple (Int.castRingHom (W p s R)) i x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem liftZ_central [NeZero s] (x : ℤ) :
  letI := @W.ringData.{u}
  liftZ p (central s x) = central s (x : W p s R) :=
  letI := @W.ringData.{u}
  map_central s (Int.castRingHom (W p s R)) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem map_liftZ (f : letI := @W.ringData.{u}; letI := @W.ringData.{w}; W p s R →+* W p s S) (g : G s ℤ) :
  letI := @W.ringData.{u}
  letI := @W.ringData.{w}
  Unitriangular.map f (liftZ p g) = liftZ p g :=
  letI := @W.ringData.{u}
  letI := @W.ringData.{w}
  by
    apply entry_ext
    intro r
    rw [entry_map, entry_liftZ, entry_liftZ, map_intCast]
variable {w : σ → ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem degree_int (z : ℤ) :
  letI := @W.ringData.{max u v}
  WDeg w 0 (z : W p s (MvPolynomial σ R)) :=
  letI := @W.ringData.{max u v}
  letI := @W.ringData.{u}
  by
    rw [← map_intCast (W.map (p := p) (s := s) (C (σ := σ) (R := R)))]
    exact WDeg.map_C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hasDegree_liftZ (g : G s ℤ) :
    HasDegree w (liftZ p g : WG p s (MvPolynomial σ R)) := by
  let _data0 := @W.ringData.{max u v}
  intro r
  rw [entry_liftZ]
  exact (degree_int p _).mono (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hasDegree_scaled (g : G s ℤ)
    {z : W p s (MvPolynomial σ R)} (hz : WDeg w 1 z) :
  letI := @W.ringData.{max u v}
  HasDegree w (Unitriangular.scale z (liftZ p g)) :=
  letI := @W.ringData.{max u v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{max u v}
  by
    intro r
    change WDeg _ _ (z ^ r.step * entry (liftZ p g) r)
    rw [entry_liftZ]
    simpa only [mul_one, add_zero] using (hz.pow r.step).mul (degree_int p (entry g r))
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def translate (g : G s ℤ) : WG p s (MvPolynomial (Slot s) (ZMod p)) :=
  letI := @W.ringData.{0}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  N (liftZ p g * cell p X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def point (g : G s ℤ) : Slot s → MvPolynomial (Slot s) (ZMod p) :=
  coords (translate p g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hasDegree_translate (g : G s ℤ) :
    HasDegree (carnot p) (translate p g) :=
  ((hasDegree_liftZ p g).mul (hasDegree_cell (fun _ => Deg.X le_rfl))).normal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem aeval_translate {R : Type u} [CommRing R] [Algebra (ZMod p) R]
    (g : G s ℤ) (x : Slot s → R) :
  letI := @W.ringData.{0}
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  Unitriangular.map (W.map (aeval (R := ZMod p) x)) (translate p g) =
    N (liftZ p g * cell p x) :=
  letI := @W.ringData.{0}
  letI := @W.ringData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{u}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    simp only [translate, map_N, map_mul, map_liftZ, map_cell, aeval_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem center [NeZero s] (g : G s ℤ) :
  letI := @W.ringData.{0}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
    WDeg (carnot p) s θ ∧ ∀ y : ℤ,
      W.map (aeval (point p (g * central s y))) θ = y + centerVar p s :=
  letI := @W.ringData.{0}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    refine ⟨entry (translate p g⁻¹) (Root.top s), ?_, ?_⟩
    · simpa only [Root.step_top] using hasDegree_translate p g⁻¹ (Root.top s)
    intro y
    rw [← entry_map, aeval_translate, point, translate, cell_coords_N, N_mul_N,
      map_inv, map_mul, liftZ_central, mul_assoc, inv_mul_cancel_left,
      ((isL_cell _).central_mul _).N_eq_self, entry_central_mul, ite_eq_left rfl]
    congr 1
    apply W.ext
    intro j
    have hj : j.val < (Root.top s).step := by rw [Root.step_top]; exact j.isLt
    rw [slot_cell, dite_eq_left hj]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tri (g : G s ℤ) (n m : Slot s →₀ ℕ) :
  letI := @Slot.eqDec
  Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
    (aeval (point p g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0 :=
  letI := @Slot.eqDec
  letI := @W.ringData.{0}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    apply option_tri (coords (N (Unitriangular.scale (W.teich (X none)) (liftZ p g) *
      cell p (fun v => X (some v)))))
    · apply HasDegree.onSlot
      apply HasDegree.normal
      apply HasDegree.mul
      · exact hasDegree_scaled p g (WDeg.teich (Deg.X le_rfl))
      · exact hasDegree_cell fun _ => Deg.X le_rfl
    · intro v
      simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
        Option.elim_none, map_zero, Unitriangular.scale_zero, one_mul,
        map_cell, Option.elim_some, N_cell, coords_cell]
    · intro v
      simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
        Option.elim_none, map_one, Unitriangular.scale_one, map_liftZ,
        map_cell, Option.elim_some, point, translate]
variable [NeZero s]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem exists_change (g : G s ℤ) (i : Fin s) (x : ℤ)
    {σ : Type v} {w : σ → ℝ} (hw : ∀ j, 0 ≤ w j)
    {Δ : WG p s (MvPolynomial σ (ZMod p))} (hΔ : IsSmall w Δ)
    {u z : W p s (MvPolynomial σ (ZMod p))}
    (hu : WLow w 1 u) (hz : letI := @W.ringData.{v}; W.base z = x + W.base u) :
  letI := @W.ringData.{v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  ∃ change : Slot s → MvPolynomial σ (ZMod p),
    (∀ v, Low w (smallWt p v) (change v)) ∧
    ∀ v, coords (N (liftZ p g * simple i z * Δ)) v =
      aeval change (point p (g * simple i x) v) :=
  letI := @W.ringData.{v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{v}
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    let h := simple i (z - (x + u))
    have hh : IsH h := isH_simple i (by rw [map_sub, map_add, map_intCast, hz, sub_self])
    have hz' : simple i z = simple i (x : W p s _) * simple i u * h := by
      unfold h
      rw [← simple_add, ← simple_add, add_sub_cancel]
    let δ := simple i u * (h * Δ * h⁻¹)
    have hδ : IsSmall w δ := (isSmall_simple i hu).mul (hΔ.conj hw h)
    have he : liftZ p g * simple i z * Δ = liftZ p (g * simple i x) * δ * h := by
      rw [hz', map_mul, liftZ_simple]
      simp only [δ, ← mul_assoc, inv_mul_cancel_right]
    refine ⟨coords (N δ), hδ.normal.onSlot, ?_⟩
    intro v
    rw [he, N_mul_right _ hh, point, map_coords, aeval_translate, cell_coords_N, N_mul_N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem line (g : G s ℤ) (i : Fin s) (t : ℤ) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
    (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
    (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
      point p (g * simple i t) v) ∧
    ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
      ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
        (fun u => X (some u))) (path v) =
          aeval change (point p (g * simple i x) v) :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @W.ringData.{0}
  by
    let z : W p s (MvPolynomial (Option (Slot s)) (ZMod p)) :=
      (t : W p s _) + W.teich (X none - C (t : ZMod p))
    refine ⟨coords (N (liftZ p g * simple i z *
      cell p (fun v => X (some v)))), ?_, ?_, ?_⟩
    · apply HasDegree.onSlot
      apply HasDegree.normal
      apply HasDegree.mul
      · refine (hasDegree_liftZ p g).mul (hasDegree_simple i ?_)
        exact ((degree_int p t).mono zero_le_one).add
          (WDeg.teich ((Deg.X le_rfl).sub (Deg.C zero_le_one)))
      · exact hasDegree_cell fun _ => Deg.X le_rfl
    · intro v
      simp only [z, map_coords, map_N, map_mul, map_liftZ, map_simple, map_add, map_intCast,
        W.map_teich, map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some,
        sub_self, map_zero, add_zero, point, translate, liftZ_simple]
    · intro x
      simp only [z, map_coords, map_N, map_mul, map_liftZ, map_simple, map_add, map_intCast,
        W.map_teich, map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some]
      refine exists_change p g i x (u := W.teich (X none)) ?_ ?_ ?_ ?_
      · rintro (_ | j)
        · exact zero_le_one
        · exact pow_nonneg (Nat.cast_nonneg p) _
      · exact isSmall_cell fun _ => Low.X le_rfl
      · exact WLow.teich (Low.X le_rfl)
      · rw [map_add, map_intCast, W.base_teich, add_sub_cancel, W.base_teich]
end NormalForm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem orbitStatement : OrbitStatement := by
  intro p s _ _
  exact ⟨{
    point := NormalForm.point p
    deg g := (NormalForm.hasDegree_translate p g).onSlot
    tri := NormalForm.tri p
    center := NormalForm.center p
    line := NormalForm.line p
  }⟩
end OAI.NumberTheory.ABC.Decoder
end
end Source100
section Source101
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {s : ℕ} (p : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Slot.central_root [NeZero s] (i : Fin s) :
    (Slot.central i).root = Root.top s := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Slot.central_idx [NeZero s] (i : Fin s) :
    (Slot.central i).idx = i := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Slot.card_le (s : ℕ) :
  letI := @Slot.enum
  Fintype.card (Slot s) ≤ s^3 :=
  letI := @Slot.enum
  letI := @Root.enum
  by
    calc
      _ ≤ Fintype.card (Root s × Fin s) := Fintype.card_le_of_injective
        (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      _ ≤ _ := by
        rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
        exact Nat.mul_le_mul_right _ (Root.card_le s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smallWt_nonneg (v : Slot s) : 0 ≤ smallWt p v := by unfold smallWt; positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smallWt_le_carnot (v : Slot s) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carnot_le (v : Slot s) : carnot p v ≤ s * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_smallWt_le (m : Slot s →₀ ℕ) :
    weight (smallWt p) m ≤ weight (carnot p) m :=
  Witt.weight_mono (smallWt_le_carnot p) m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weight_carnot_le (m : Slot s →₀ ℕ) :
    weight (carnot p) m ≤ s * weight (smallWt p) m := by
  rw [← Witt.weight_smul]
  exact Witt.weight_mono (fun v => carnot_le p v) m
variable {p} {q : ℕ} {a : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p s q a) :
    weight (carnot p) m.val ≤ (s:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg s)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (s:ℝ) ≤ s^2 := by exact_mod_cast show s ≤ s^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Aperture.embed (ha : a ≤ 1) : Aperture p s q a ↪ Ambient p s q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p s q => v.val) h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p s q a) :
    (Aperture.embed ha m).val = m.val := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Ambient.inh : Nonempty (Ambient p s q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Aperture.nonempty (ha : 0 ≤ a) : Nonempty (Aperture p s q a) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
variable (p) [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_smallWt (v : Slot s) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smallWt_le (v : Slot s) : smallWt p v ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (Nat.le_pred_of_lt v.idx.isLt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_le_carnot (v : Slot s) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def degreeBox {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (d : ℝ) :
    {m : ι →₀ ℕ // weight w m ≤ d} ↪ (ι → Fin (⌊d⌋₊ + 1)) where
  toFun m i := ⟨m.val i, by
    apply Nat.lt_succ_of_le
    refine (le_degree _ _).trans ?_
    apply Nat.le_floor
    rw [← Witt.weight_one]
    exact (Witt.weight_mono (v := w) hw m.val).trans m.property⟩
  inj' _ _ h := Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Ambient.enum : Fintype (Ambient p s q) :=
  letI := @Slot.eqDec
  letI := @Slot.enum
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Aperture.enum : Fintype (Aperture p s q a) :=
  letI := @Slot.eqDec
  letI := @Slot.enum
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ambient.card_le :
  letI := @Ambient.enum
  Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^(s-1) + 1)^(s^3) :=
  letI := @Ambient.enum
  letI := @Slot.eqDec
  letI := @Slot.enum
  by
    refine le_trans (Fintype.card_le_of_injective _
      (degreeBox (one_le_carnot p) _).injective) ?_
    rw [Fintype.card_fun, Fintype.card_fin,
      ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_pow,
      ← Nat.cast_mul, Nat.floor_natCast]
    exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Slot.card_le s)
end OAI.NumberTheory.ABC.Decoder
end
end
end Source101
section Source102
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial Port322.MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Orbit.pointMat (o : Orbit p s) (q : ℕ) (g : G s ℤ) :
    Matrix (Ambient p s q) (Ambient p s q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def testProj (p s q : ℕ) (a : ℝ) :
    Matrix (Aperture p s q a) (Ambient p s q) (ZMod p) :=
  letI := @Slot.eqDec
  .of fun b v => if b.val = v.val then 1 else 0
omit [NeZero s] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p s q a) (v : Ambient p s q) :
  letI := @Slot.eqDec
  testProj p s q a b v = if Aperture.embed ha b = v then 1 else 0 :=
  letI := @Slot.eqDec
  by
    rw [testProj, Matrix.of_apply]
    exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure FrameData (o : Orbit p s) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p s q a)
  frame : G s ℤ → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)
  left_inv (g : G s ℤ) :
    letI := @Slot.eqDec
    letI := @Ambient.enum
    testProj p s q a * frame g = 1
  liftAmbient (g : G s ℤ)
      (P : Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)) :
    letI := @Ambient.enum
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p s q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FrameData.packet {o : Orbit p s} {q : ℕ} {a : ℝ}
    (d : FrameData o q a) : Packet (G s ℤ) p :=
  letI := @Slot.eqDec
  letI := @Ambient.enum
  letI := @Aperture.enum
  letI := @Ambient.inh
  {
    V := Ambient p s q
    B := Aperture p s q a
    inhB := d.nonempty
    π := testProj p s q a
    F := d.frame
    left_inv := d.left_inv }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FrameStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s] (o : Orbit p s)
    (q : ℕ) (a : ℝ), 2 ≤ s → s^3 ≤ q → 0 < a → a ≤ 1/4 →
    ∃ d : FrameData o q a, d.packet.Strong a q
end OAI.NumberTheory.ABC.Decoder
end
end
end Source102
section Source103
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {ι X : Type*} [Fintype ι] {w : ι → ℝ} {f : X → ι →₀ ℕ} {a : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem subdivide
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    {m n : ℕ} [NeZero m] [NeZero n]
    (h : ∀ x, (weight w (f x) + ∑ i, w i) * n ≤ a * m) :
    Nonempty ((X × (ι → Fin n)) ↪ ({t : ι →₀ ℕ // weight w t ≤ a} × (ι → Fin m))) := by
  let e : (ℕ × Fin n) ≃ (ℕ × Fin m) :=
    (Nat.divModEquiv n).symm.trans (Nat.divModEquiv m)
  let g (p : X × (ι → Fin n)) : ι →₀ ℕ :=
    equivFunOnFinite.symm fun i => (e (f p.1 i, p.2 i)).1
  have hval (p : X × (ι → Fin n)) (i) :
      g p i * m ≤ (f p.1 i + 1) * n := by
    exact (Nat.div_mul_le_self (f p.1 i * n + (p.2 i).val) m).trans (by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (p.2 i).isLt.le _)
  have hg (p : X × (ι → Fin n)) : weight w (g p) ≤ a := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (m:ℝ) by exact_mod_cast NeZero.pos m)
    refine le_trans ?_ (h p.1)
    rw [weight_apply, weight_apply, sum_fintype _ _ (by simp), sum_fintype _ _ (by simp),
      ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [nsmul_eq_mul, ← add_one_mul]
    rw [mul_right_comm, mul_right_comm _ (w i) (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hval p i) (hw i)
  refine ⟨⟨fun p => (⟨g p, hg p⟩, fun i => (e (f p.1 i, p.2 i)).2), ?_⟩⟩
  intro p q hpq
  have hp (i) : (f p.1 i, p.2 i) = (f q.1 i, q.2 i) :=
    e.injective (Prod.ext
      (congrArg (fun t => t.1.val i) hpq)
      (congrArg (fun t => t.2 i) hpq))
  exact Prod.ext (hf (Finsupp.ext fun i => congrArg Prod.fst (hp i)))
    (funext fun i => congrArg Prod.snd (hp i))
open Filter in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem count_ratio [Fintype X] [Fintype {t : ι →₀ ℕ // weight w t ≤ a}]
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    (ha : 0 ≤ a) {C : ℝ} (hC : 0 < C)
    (h : ∀ x, weight w (f x) + ∑ i, w i ≤ a * C) :
    (Fintype.card X : ℝ) ≤ C ^ Fintype.card ι * Fintype.card {t : ι →₀ ℕ // weight w t ≤ a} := by
  classical
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((((tendsto_nat_ceil_mul_div_atTop hC.le).comp tendsto_natCast_atTop_atTop).pow _).mul_const _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let m := ⌈C * (n:ℝ)⌉₊
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(Nat.ceil_pos.mpr (by positivity)).ne'⟩
  obtain ⟨e⟩ := subdivide hw hf (a := a) (m := m) (n := n) fun x =>
    (mul_le_mul_of_nonneg_right (h x) (Nat.cast_nonneg n)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha)
  simp only [Function.comp_apply]
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((m:ℝ)^_)]
  norm_cast
  simpa using Fintype.card_le_of_embedding e
end OAI.NumberTheory.ABC.Decoder
end
end
end Source103
section Source104
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {s q : ℕ} (p : ℕ) [Fact p.Prime] {a : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ambient.pop :
  letI := @Ambient.enum
  Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^s + 1)^(s^3) :=
  letI := @Ambient.enum
  by
    apply (Ambient.card_le _).trans
    have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    gcongr
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem ratio
    {I : Type*} [Fintype I]
    (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C)
    {f : I → (Slot s →₀ ℕ)} (hf : Function.Injective f)
    {d : ℝ} (hd : ∀ i, weight (smallWt p) (f i) ≤ d * (p:ℝ)^(s-1))
    (hcost : d + (s:ℝ)^3 ≤ a * q * C) :
  letI := @Aperture.enum
  (Fintype.card I : ℝ) ≤ C^(s^3 : ℕ) * Fintype.card (Aperture p s q a) :=
  letI := @Aperture.enum
  letI := @Slot.eqDec
  letI := @Slot.enum
  by
    apply le_trans (b := C^Fintype.card (Slot s) * Fintype.card (Aperture p s q a)) _ (by
      gcongr
      exact Slot.card_le s)
    refine count_ratio (smallWt_nonneg p) hf (by positivity) (zero_lt_one.trans_le hC) ?_
    intro i
    calc
      _ ≤ d * (p:ℝ)^(s-1) + Fintype.card (Slot s) * (p:ℝ)^(s-1) :=
        (add_le_add) (hd i) (by
          simpa using Finset.sum_le_sum (s := Finset.univ) fun (v : Slot s) _ => smallWt_le p v)
      _ ≤ (a * q * C) * (p:ℝ)^(s-1) := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl ?_).trans hcost) (by positivity)
        exact_mod_cast Slot.card_le s
      _ = _ := mul_right_comm _ _ _
variable [NeZero s]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Ambient.dim (ha : 0 < a) (ha' : a ≤ 1) (hq : s^3 ≤ q) :
  letI := @Ambient.enum
  letI := @Aperture.enum
  (Fintype.card (Ambient p s q) : ℝ) ≤
    (8 * (s:ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card (Aperture p s q a) :=
  letI := @Ambient.enum
  letI := @Aperture.enum
  by
    have h1 : 1 ≤ (s:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos s)
    refine ratio p ha ((le_div_iff₀ ha).2 (by linarith))
      (f := Subtype.val) Subtype.val_injective (d := 4 * (s:ℝ)^2 * q)
      (fun m => (weight_smallWt_le ..).trans m.property) ?_
    calc
      _ ≤ 4 * (s:ℝ)^2 * q + 4 * s^2 * q :=
        (add_le_add) le_rfl ((show (s:ℝ)^3 ≤ q by exact_mod_cast hq).trans
          (le_mul_of_one_le_left (by positivity) (by linarith)))
      _ = _ := by field_simp; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem pow_small {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : n * x ≤ 1) :
    (1+x)^n ≤ 1 + 2 * (n * x) := by
  have h0 : 0 ≤ n * x := by positivity
  calc
    _ ≤ Real.exp x ^ n := pow_le_pow_left₀ (by positivity) (by
      rw [add_comm]
      exact Real.add_one_le_exp x) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := (Real.exp_le_two_add_div_two_sub h0 (by linarith)).trans (by
      rw [div_le_iff₀ (by linarith)]
      nlinarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Aperture.grow {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (s:ℝ)^3)) (hq : (s:ℝ)^3 ≤ σ * q) :
  letI := @Aperture.enum
  (Fintype.card (Aperture p s q (a + σ)) : ℝ) ≤
    (1 + 4 * (s:ℝ)^3 * σ / a) * Fintype.card (Aperture p s q a) :=
  letI := @Aperture.enum
  by
    have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
    rw [le_div_iff₀ (by positivity)] at hσ'
    have h1 : 1 ≤ 1 + 2 * σ / a := le_add_of_nonneg_right (by positivity)
    have hcost : (a + σ) * q + (s:ℝ)^3 ≤ a * q * (1 + 2 * σ / a) := by
      exact (add_le_add le_rfl hq).trans_eq (by field_simp; ring)
    refine (ratio p ha h1 (f := Subtype.val) Subtype.val_injective
      (fun (m : Aperture p s q (a + σ)) => m.property) hcost).trans ?_
    refine mul_le_mul_of_nonneg_right ((pow_small (by positivity) ?_).trans_eq ?_) (by positivity)
    · push_cast
      rwa [← mul_div_assoc, div_le_one ha, ← mul_assoc,
        mul_comm _ σ, mul_comm _ 2]
    · push_cast
      ring
end OAI.NumberTheory.ABC.Decoder
end
end
end Source104
end Port322
namespace Port322
section Source223
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module Matrix
open scoped InnerProductSpace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gaussian : Subring ℂ := GaussianInt.toComplex.range
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_gaussian {z : ℂ} :
    z ∈ gaussian ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, _, GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩, GaussianInt.toComplex_def' ..⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem I_mem_gaussian : Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0, 1, by simp⟩
class TransferLaws : Prop where
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source223

end Port322
