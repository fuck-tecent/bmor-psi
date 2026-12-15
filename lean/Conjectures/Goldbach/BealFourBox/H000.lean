import Mathlib
import Conjectures.Goldbach.BealFourBox.A000
import Conjectures.Goldbach.BealFourBox.A003
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B001
import Conjectures.Goldbach.BealFourBox.B006
import Conjectures.Goldbach.BealFourBox.L004
import Conjectures.Goldbach.BealFourBox.W001
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithLocal
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.JetBounds.JetLaws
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
instance instSweepPackNe {L : ScaledModel v κ} {c : Cut} {P : Band} {H : ℝ}
    (a : SweepPack L c P H) : NeZero a.N := a.ne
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
instance instLeafPackNe {L : ScaledModel v κ} {hk : 0 < κ} {s : Spectral.Input K}
    {I : Sector} {t loss : ℝ} (a : LeafPack L hk s I t loss) : NeZero a.N := a.ne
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

-- OAI.NumberTheory.Beal.JetBounds.MarkerReadings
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

-- OAI.NumberTheory.Beal.Jets.Prism
section
section
noncomputable section
open NumberField
namespace OAI.NumberTheory.Beal.Jets
variable (p : Nat.Primes) (E : Type) [Field E] [NumberField E]
scoped instance : Fact (Nat.Prime p) := ⟨p.prop⟩
abbrev Slot := ℕ × (E →+* ℂ_[p])
structure Prism where
  R : Type
  [ring : CommRing R]
  of : 𝓞 E →+* R
  ev : Slot p E → R →+* ℂ_[p]
  ev_of (i) (x : 𝓞 E) : ev i (of x) = i.2 x
  norm_ev_le_one (i) (x : R) : ‖ev i x‖ ≤ 1
  isTeich : R → Prop
  teich_zero : isTeich 0
  teich_one : isTeich 1
  teich_mul {x y} : isTeich x → isTeich y → isTeich (x * y)
  teich_ne {x} : isTeich x → x ≠ 0 → ∀ i, ev i x ≠ 0
  teich_consistent {x} (hx : isTeich x) (s n : ℕ) (σ τ) :
    ev (s+n, τ) x = (ev (s, σ) x) ^ (p.val ^ n)
  teich : ℕ → ℂ_[p] → R
  isTeich_teich (s x) : isTeich (teich s x)
  ev_teich (s σ x) : ‖x‖ ≤ 1 → ev (s, σ) (teich s x) = x
  xi : ℕ → R
  xi_def (s) : xi s = p.val - teich s p.val
  eta : Slot p E → R
  xi_eq_prod (s) : xi s = ∏ σ, eta (s, σ)
  xi_regular (s) : xi s ∈ nonZeroDivisors _
  ker (i x) : ev i x = 0 ↔ eta i ∣ x
  ev_eta_ne {i j} : i ≠ j → ev i (eta j) ≠ 0
  D : ℂ_[p] → ℂ_[p]
  D_zero : D 0 = 0
  D_add (x y) : ‖D (x+y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  D_mul (x y) : ‖D (x*y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖
  clear (i : Slot p E) (a b : 𝓞 E) (x z : ℂ_[p]) (hx : ‖x‖ ≤ 1)
      (hz : ‖z‖ ≤ 1) (h : ‖z * D x‖ ≤ 1)
      (he : i.2 b = i.2 a * x) :
    eta i ^ 2 ∣ teich i.1 z * of b -
      of a * (teich i.1 z * teich i.1 x + xi i.1 * teich i.1 (z * D x))
  contact_discr [LinearOrder (E →+* ℂ_[p])] (s) :
    Real.log ‖(discr E : ℂ_[p])‖ ≥
      2 * ∑ σ, ∑ τ ∈ Finset.univ.filter (· < σ), Real.log ‖ev (s, σ) (eta (s, τ))‖
  contact_unram (hu : ‖(discr E : ℂ_[p])‖ = 1)
      (s) {σ τ} (hne : σ ≠ τ) :
    ‖ev (s, σ) (eta (s, τ))‖ = 1
  contact_frob (hu : ‖(discr E : ℂ_[p])‖ = 1)
      (s) (σ τ : E →+* ℂ_[p])
      (hf : ∀ x : 𝓞 E, ‖τ x - σ x ^ p.val‖ < 1) :
    ‖ev (s + 1, τ) (eta (s, σ))‖ = ‖(p.val : ℂ_[p])‖
instance instPrismCommRing {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
    (P : Prism p E) : CommRing P.R := P.ring
namespace Prism
variable {p E} (P : Prism p E)
def w (i : Slot p E) (x : P.R) : ℝ := -Real.log ‖P.ev i x‖ / p.val ^ i.1
lemma w_nonneg (i : Slot p E) (x : P.R) : 0 ≤ P.w i x :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (P.norm_ev_le_one ..)))
    (by positivity)
@[simp] lemma w_one (i : Slot p E) : P.w i 1 = 0 := by
  simp [w]
lemma w_mul {i : Slot p E} {x y : P.R} (hx : P.ev i x ≠ 0) (hy : P.ev i y ≠ 0) :
    P.w i (x * y) = P.w i x + P.w i y := by
  unfold w
  rw [map_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),
    neg_add, add_div]
@[simp] lemma w_pow (i : Slot p E) (x : P.R) (n : ℕ) :
    P.w i (x ^ n) = n * P.w i x := by
  unfold w
  rw [map_pow, norm_pow, Real.log_pow, ← mul_div_assoc, mul_neg]
lemma teich_w {x} (hx : P.isTeich x) (i j : Slot p E) :
    P.w i x = P.w j x := by
  obtain ⟨s,σ⟩ := i
  obtain ⟨n,τ⟩ := j
  unfold w
  dsimp
  rw [← zero_add s, ← zero_add n,
    P.teich_consistent hx _ _ σ, P.teich_consistent hx _ _ σ]
  simp
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  field_simp
lemma eta_dvd_xi (i : Slot p E) : P.eta i ∣ P.xi i.1 := by
  rw [P.xi_eq_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i.2)
lemma eta_regular (i : Slot p E) : P.eta i ∈ nonZeroDivisors _ := by
  obtain ⟨y, hy⟩ := P.eta_dvd_xi i
  have := P.xi_regular i.1
  rw [hy, mul_mem_nonZeroDivisors] at this
  exact this.1
@[simp] lemma ev_eta_self (i : Slot p E) : P.ev i (P.eta i) = 0 := (P.ker ..).mpr dvd_rfl
lemma eta_prime (i : Slot p E) : Prime (P.eta i) := by
  have : Nontrivial P.R := (P.ev i).domain_nontrivial
  refine ⟨nonZeroDivisors.ne_zero (P.eta_regular _), ?_, fun a b => ?_⟩
  · exact fun h => (h.map (P.ev i)).ne_zero (P.ev_eta_self _)
  · simp only [← P.ker, map_mul, mul_eq_zero]
    exact id
lemma teich_pow {x} (hx : P.isTeich x) (n : ℕ) : P.isTeich (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using P.teich_one
  | succ n ih => rw [pow_succ]; exact P.teich_mul ih hx
lemma teich_prod {ι : Type*} (s : Finset ι) (x : ι → P.R) (h : ∀ i ∈ s, P.isTeich (x i)) :
    P.isTeich (∏ i ∈ s, x i) :=
  Finset.prod_induction x P.isTeich (fun _ _ => P.teich_mul) P.teich_one h
lemma w_prod {ι : Type*} (s : Finset ι) (x : ι → P.R) (i)
    (h : ∀ j ∈ s, P.ev i (x j) ≠ 0) :
    P.w i (∏ j ∈ s, x j) = ∑ j ∈ s, P.w i (x j) := by
  unfold w
  rw [map_prod, norm_prod, Real.log_prod (fun j hj => norm_ne_zero_iff.mpr (h j hj)),
    ← Finset.sum_neg_distrib, Finset.sum_div]
lemma common_teich {ι : Type*} (s : Finset ι) (f : ι → Slot p E) (n : ℕ) (c : P.R)
    (h : ∀ i ∈ s, P.ev (f i) c ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      (∀ j, P.w j z = n * ∑ i ∈ s, P.w (f i) c) ∧
      (∏ i ∈ s, P.eta (f i)) ^ n ∣ z - c * b := by
  let t (i : ι) := P.teich (f i).1 (P.ev (f i) c)
  have tt i : P.isTeich (t i) := P.isTeich_teich ..
  have et i : P.ev (f i) (t i) = P.ev (f i) c :=
    P.ev_teich _ (f i).2 _ (P.norm_ev_le_one ..)
  have nt j i (hi : i ∈ s) : P.ev j (t i) ≠ 0 := by
    apply P.teich_ne (tt i)
    intro h0
    exact h i hi ((et i).symm.trans (by rw [h0, map_zero]))
  obtain ⟨b, hb⟩ : c ∣ (∏ i ∈ s, t i) ^ n - (∏ i ∈ s, (t i - c)) ^ n := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    simp [map_prod]
  refine ⟨(∏ i ∈ s, t i) ^ n, b, P.teich_pow (P.teich_prod s t (fun i _ => tt i)) _, ?_, ?_, ?_⟩
  · intro h0
    let i : Slot p E := (0, Classical.ofNonempty)
    have := congrArg (P.ev i) h0
    rw [map_pow, map_prod, map_zero] at this
    exact (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (nt i))) this
  · intro j
    rw [w_pow, P.w_prod s t j (nt j)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.teich_w (tt i) j (f i)]
    simp [w, et]
  · rw [← hb, sub_sub_cancel]
    refine pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => ?_)) _
    rw [← P.ker, map_sub, et, sub_self]
open scoped Classical
def coeta (i : Slot p E) : P.R := ∏ τ ∈ Finset.univ.erase i.2, P.eta (i.1, τ)
lemma coeta_mul (i) : P.coeta i * P.eta i = P.xi i.1 := by
  rw [mul_comm, P.xi_eq_prod]
  exact Finset.mul_prod_erase _ (fun τ => P.eta (i.1, τ)) (Finset.mem_univ i.2)
lemma ev_coeta_self (i) : P.ev i (P.coeta i) ≠ 0 := by
  rw [coeta, map_prod, Finset.prod_ne_zero_iff]
  intro τ hτ
  refine P.ev_eta_ne fun h => (Finset.mem_erase.mp hτ).1 ?_
  exact (congrArg Prod.snd h).symm
lemma ev_coeta_other {σ τ : E →+* ℂ_[p]} (h : σ ≠ τ) (s) :
    P.ev (s, σ) (P.coeta (s, τ)) = 0 := by
  rw [P.ker]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
lemma bezout (s : ℕ) (c : P.R) (hc : ∀ σ, P.ev (s, σ) c ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      P.xi s ^ n ∣ z - ∑ σ, P.coeta (s, σ) ^ n * c * b := by
  let x := ∑ σ, P.coeta (s, σ) ^ n * c
  have hx σ : P.ev (s, σ) x ≠ 0 := by
    unfold x
    rw [map_sum, Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)]
    · rw [map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero _ (P.ev_coeta_self _)) (hc _)
    · rintro τ _ h
      rw [map_mul, map_pow, P.ev_coeta_other (Ne.symm h), zero_pow hn, zero_mul]
  obtain ⟨z, b, hz, hnz, _, hd⟩ := P.common_teich Finset.univ (fun σ => (s, σ)) n x (fun σ _ => hx σ)
  refine ⟨z, b, hz, hnz, ?_⟩
  rw [P.xi_eq_prod, ← Finset.sum_mul]
  exact hd
end Prism
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.Jets.PrismLift
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Jets
open NumberField
abbrev OC (p : Nat.Primes) := OAI.NumberTheory.Transcendence.Arith.Local.integers ℂ_[p]
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
structure Prism.Lifts (P : Prism p K) : Prop where
  lift (m : ℕ) {A B : Type} [CommRing A] [CommRing B]
    (hp : (p.val : B) = 0) (c : OC p →+* B)
    (o : 𝓞 K →+* A) (f : WittVector p B →+* A) :
    ∃ φ : P.R →+* A, (∀ x, φ (P.of x) = o x) ∧
      ∀ x, P.isTeich x → ∃ z : OC p,
        φ x = f (WittVector.teichmuller p (c z)) ∧
        ∀ σ, P.ev (0, σ) x = (z : ℂ_[p]) ^ (p.val ^ m)
  hom_ext {A : Type} [CommRing A] (hp : IsNilpotent (p.val : A)) (f g : P.R →+* A)
    (ho : ∀ x, f (P.of x) = g (P.of x))
    (ht : ∀ x, P.isTeich x → f x = g x) :
    f = g
def Prisms (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ p : Nat.Primes, ∃ P : Prism p K, P.Lifts
end OAI.NumberTheory.Beal.Jets
end
end
end

-- OAI.NumberTheory.Beal.JetBounds.Descent
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Probe
open Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {a b : Plane} {P : Probe L I X} {F G : Probe L I Y}
variable (f : ∀ i, X i →+ Y i)
theorem exists_descend (hp : tap a ≤ P) (hc : P ≤ tap b)
    (hab : ∀ r ∈ I, temp r a ≤ temp r b)
    (hk : ∀ (W : World L) (x : W.Val X), W.Has (tap a : Probe L I X) x →
      (∀ i w, f i (x i w) = 0) → W.Has P x) :
    ∃ F : Probe L I Y, tap a ≤ F ∧ F ≤ tap b ∧ F.pull a f = P := by
  refine exists_pull_interval f _ _ (tap_mono hab) ?_ ?_
  · simpa only [pull_tap]
  refine le_iff.mpr fun W x h => ?_
  obtain ⟨hx, hf⟩ := World.has_pull.mp h
  let g := fun i => Function.invFun (f i)
  let z : W.Val X := fun i w => g i (f i (x i w))
  have hz : W.Has (tap b : Probe L I X) z :=
    World.has_tap.mpr ⟨hf.typed.map g, (World.has_tap.mp hf).2.map g⟩
  have hd := hk W (x-z) (hx.sub (hz.mono (tap_mono hab))) (by
    intro i w
    simp only [z, g, Pi.sub_apply, map_sub, sub_eq_zero]
    exact (Function.invFun_eq ⟨_, rfl⟩).symm)
  simpa only [sub_add_cancel] using hd.add (hz.mono hc)
theorem defect_pull_of_surjective (h : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull a f).defect (G.pull a f) = F.defect G := by
  simp only [defect, ← pull_sup]
  simpa only [cap, sub_sub_sub_cancel_right] using
    congrArg₂ (· - ·) (cap_pull_of_surjective f (F ⊔ G) (h.trans le_sup_right) hf)
      (cap_pull_of_surjective f G h hf)
theorem pull_le_iff_of_surjective (h : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull a f ≤ G.pull a f ↔ F ≤ G := by
  rw [← defect_eq_zero, defect_pull_of_surjective f h hf, defect_eq_zero]
theorem pull_eq_iff_of_surjective (h : tap a ≤ F) (h' : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull a f = G.pull a f ↔ F = G := by
  simp_rw [le_antisymm_iff, pull_le_iff_of_surjective f h hf,
    pull_le_iff_of_surjective f h' hf]
end OAI.NumberTheory.Beal.ProbeCalculus.Probe
end
end
end
