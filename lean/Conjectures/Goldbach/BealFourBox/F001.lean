import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B005
import Conjectures.Goldbach.BealFourBox.F000
import Conjectures.Goldbach.BealFourBox.L000
import Conjectures.Goldbach.BealFourBox.L004

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Profile.Raster
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
open Profile Cone ProbeCalculus MeasureTheory Filter
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)
def μShape (I : Sector) (S : Shape) (b : ℝ) : Measure ℝ :=
  Measure.sum (fun d => L.μ I (b / S.w d))
@[simp] lemma μShape_id (I : Sector) (b : ℝ) :
    L.μShape I .id b = L.μ I b := by
  simp [μShape, Shape.id]
abbrev Screen (I : Sector) (S : Shape) : Type 1 :=
  Probe L.series I (fun i => S.X (L.R i))
abbrev Raster : Type 1 :=
  ∀ (I : Sector) (S : Shape), ℝ → (ℝ → ℝ) → L.Screen I S
structure RasterLaws (W : L.Raster) : Prop where
  const {I S a} : W I S a (fun _ => a) = Probe.tap (up a)
  hinge {I S a b} {s : ℝ} (hs : 0 < s) :
    W I S a (fun r => max a (b - s / r)) = L.query I S (up a) (up b) s
  defect {I S a f g} (hf : Radial a f) (hg : Radial a g) :
    (W I S a f).defect (W I S a g) =
      Asymptotic.const (U B) (∫ r, max (f r - g r) 0 ∂L.μShape I S 1)
  tilt {I S a b f} (hf : Radial a f) (hab : a ≤ b)
    {c : B} {k : ℝ} (hc : c ∈ L.O) (hk : L.av c = Real.exp (-k)) :
      (W I S a f).pull (up b) (fun i => S.scale (L.red i c)) =
        W I S b (fun r => max b (f r - k / r))
  res {I J : Sector} {S a f} (hf : Radial a f) (h : J ≤ I) :
    (W I S a f).res J = W J S a f
  shift {I S a f} (hf : Radial a f) (t : ℝ) :
    (W I S a f).shift (up t) = W I S (a + t) (fun r => f r + t)
private theorem raster_nonempty : Nonempty L.Raster :=
  ⟨fun _ _ a _ => Probe.tap (up a)⟩
def raster : L.Raster :=
  haveI := L.raster_nonempty
  Classical.epsilon L.RasterLaws
theorem raster_choice (h : ∃ W, L.RasterLaws W) : L.RasterLaws L.raster :=
  Classical.epsilon_spec h
end OAI.NumberTheory.Beal.LocalModel
end
end
end

-- OAI.NumberTheory.Beal.Profile.Definitions
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
def win (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Probe Z.series I (fun j => S.X (Z.R j)) :=
  Probe.pack Z.u (fun i => (Z.lab i).raster I S a (fun r => f (Z.b i * r)))
lemma win_def (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Z.win I S a f = Probe.pack Z.u (fun i => (Z.lab i).raster I S a (fun r => f (Z.b i * r))) := by
  rw [win]
def view (c : Cut) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Probe Z.series c.I (fun j => S.X (Z.R j)) :=
  (Z.win c.J S a f).focus _ (up a)
end OAI.NumberTheory.Beal.ScaledModel
end
end
end

-- OAI.NumberTheory.Beal.Profile.Rules
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
class WindowLaws : Prop where
  win_const {I S a} : Z.win I S a (fun _ => a) = Probe.tap (up a)
  win_mono_ae {I S a b f g} (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
      Z.win I S a f ≤ Z.win I S b g
  win_sup {I S a f g} (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊔ Z.win I S a g = Z.win I S a (fun r => max (f r) (g r))
  win_inf {I S a f g} (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊓ Z.win I S a g = Z.win I S a (fun r => min (f r) (g r))
  win_raise {I S a b f} (hf : Radial a f) (hab : a ≤ b) :
    Z.win I S a f ⊔ Probe.tap (up b) = Z.win I S b (fun r => max b (f r))
  win_res {I J : Sector} {S a f} (hf : Radial a f) (h : J ≤ I) :
    (Z.win I S a f).res J = Z.win J S a f
  win_shift {I S a f} (hf : Radial a f) (t : ℝ) :
    (Z.win I S a f).shift (up t) = Z.win I S (a + t) (fun r => f r + t)
  win_len_sub {I : Sector} {S : Shape} {a f g} (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
      (Z.win I S a f).len - (Z.win I S a g).len =
        Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - g r ∂logHaar)
  win_cap_μ {I S a f} (hf : Radial a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.mk Z.U (fun j => ∫ r, f r - a ∂(Z.lab j.1).μShape I S (Z.b j.1))
  win_hinge {I S a b} {s : ℝ} (hs : 0 < s) :
    Z.win I S a (fun r => max a (b - s / r)) =
      Probe.pack Z.u (fun i => (Z.lab i).query I S (up a) (up b) (s / Z.b i))
  win_pull_scale {I S a f} (hf : Radial a f) {c d} (hc : Z.Val c d) :
    (Z.win I S a f).pull (up a) (fun j => S.scale (c j)) =
      Z.win I S a (fun r => max a (f r - d / r))
  win_pull_unary_le {I S T m n a f} (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) :
      (Z.win I T a f).pull (up a) (fun _ => g.f) ≤
        Z.win I S a (fun r => f ((n : ℝ) / m * r))
  win_pull_unary {I S T m n a f} (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) (hg : g.Reflects) :
      (Z.win I T a f).pull (up a) (fun _ => g.f) =
        Z.win I S a (fun r => f ((n : ℝ) / m * r))
  win_pull_bilin_le {I S T V a f} (hf : Radial a f) (g : Shape.Bilin S T V)
    (c : ∀ j, S.X (Z.R j)) :
      (Z.win I V a f).pull (up a) (fun j => g.f (c j)) ≤ Z.win I T a f
  has_view_bilin_mixed {I J : Sector} {c : Cut} {S T V : Shape} {u v' a f g h}
    (hf : Radial u f) (hg : Radial v' g) (hh : Radial a h) (hu : a ≤ u) (hv : a ≤ v')
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    (β : Shape.Bilin S T V) {W : World Z.series}
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
      W.Has (Z.view c V a h) (fun j ω => β.f (x j ω) (y j ω))
  has_win_frob {I a f} (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * Real.log v.resPrime.val)
    (q : ℕ) (hq : ∃ n : ℕ, q = v.resPrime.val ^ n)
    {W : World Z.series} {x : W.Val Z.R}
    (hx : W.Has (Z.win I .id a (fun r => f (q * r))) x) :
      W.Has (Z.win I .id a f) (fun j ω => x j ω ^ q)
  at_of_win {F : Type} [Finite F] [Nonempty F]
    {I : Sector} {s : Set ℝ} {q : ℕ}
    (hs : IsBand s) (hq : ∃ n : ℕ, 0 < n ∧ q = v.resPrime.val ^ n)
    (hc : Covers q s)
    (l : Z.I → F → Z.B)
    (hl : ∀ᶠ i in Z.u,
      (∀ x, l i x ∈ (Z.lab i).O) ∧
      (∀ x, (Z.lab i).av (l i x ^ q - l i x) < 1) ∧
      (∀ x y, x ≠ y → (Z.lab i).av (l i x - l i y) = 1))
    {W : World Z.series} {x : W.Val (fun _ => F)} {t : ℝ}
    (hx : W.Has (Z.win I .id 0 (rise 0 t s))
      (fun j ω => Z.red j (l j.1 (x j ω)))) :
      W.At (up t) x
  interp_view {c : Cut} {S : Shape} {a b m f g h} {t : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (ht : t ∈ Set.Icc 0 1)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {x : ∀ j, X j → S.X (Z.R j)}
    (hx : ∀ᶠ j in Z.U, (A j).Typed c.I (x j)) :
      Read.Interp t ((Z.view c S a f).read x : Read Z.series A)
        ((Z.view c S b g).read x) ((Z.view c S m h).read x)
export WindowLaws (win_const win_mono_ae win_sup win_inf win_raise win_res win_shift win_len_sub
  win_cap_μ win_hinge
  win_pull_scale win_pull_unary_le win_pull_unary win_pull_bilin_le
  has_view_bilin_mixed has_win_frob at_of_win interp_view)
end OAI.NumberTheory.Beal.ScaledModel
namespace OAI.NumberTheory.Beal
class Profiles : Prop where
  laws {K : Type} [Field K] [NumberField K] {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) : Z.WindowLaws
instance [Profiles] {K : Type} [Field K] [NumberField K]
    {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) : Z.WindowLaws := Profiles.laws Z
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Profile.Laws
namespace OAI.NumberTheory.Beal.Profile.Shape
@[simp] lemma card_id : Nat.card Shape.id.D = 1 := by
  change Nat.card Unit = 1
  simp
end OAI.NumberTheory.Beal.Profile.Shape
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {W : World Z.series}
variable {I J : Sector} {c : Cut} {S T V : Shape}
variable {a b t : ℝ} {f g h : ℝ → ℝ}
omit [WindowLaws Z] in
lemma view_full : Z.view (.full I) S a f = Z.win I S a f :=
  Probe.focus_self ..
lemma win_mono₂ (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S b g :=
  win_mono_ae hf hg hab (logHaar_ae_pos.mono h)
lemma win_mono (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S a g :=
  win_mono₂ hf hg le_rfl h
lemma win_congr_ae (hf : Radial a f) (hg : Radial a g)
    (h : f =ᵐ[logHaar] g) :
    Z.win I S a f = Z.win I S a g :=
  le_antisymm (win_mono_ae hf hg le_rfl h.le) (win_mono_ae hg hf le_rfl h.ge)
lemma win_congr (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r = g r) :
    Z.win I S a f = Z.win I S a g :=
  win_congr_ae hf hg (logHaar_ae_pos.mono h)
lemma tap_le_win (hf : Radial a f) :
    Probe.tap (up a) ≤ Z.win I S a f :=
  win_const.ge.trans (win_mono (.const _) hf (fun _ hr => hf.le hr))
lemma tap_le_win_zero (hf : Radial 0 f) :
    Probe.tap 0 ≤ Z.win I S 0 f :=
  up_zero ▸ tap_le_win hf
lemma win_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ t) :
    Z.win I S a f ≤ Probe.tap (up t) :=
  (win_mono₂ hf (.const _) ((hf.le one_pos).trans (h _ one_pos)) h).trans win_const.le
lemma view_const : Z.view c S a (fun _ => a) = Probe.tap (up a) := by
  rw [view, win_const, Probe.focus_tap _ c.le]
omit [WindowLaws Z] in
lemma view_res : (Z.view c S a f).res c.J = Z.win c.J S a f :=
  Probe.res_focus _ _ c.le
lemma tap_le_view (hf : Radial a f) :
    Probe.tap (up a) ≤ Z.view c S a f := by
  rw [view, ← Probe.focus_tap (up a) c.le]
  exact Probe.focus_mono c.le (tap_le_win hf)
lemma tap_le_view_zero (hf : Radial 0 f) :
    Probe.tap 0 ≤ Z.view c S 0 f :=
  up_zero ▸ tap_le_view hf
lemma view_le_win (hf : Radial a f) :
    Z.view c S a f ≤ Z.win c.I S a f := by
  apply (Probe.focus_le_iff c.le (tap_le_win hf)).mpr
  exact (win_res hf c.le).ge
lemma view_le_mask (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ t) :
    Z.view c S a f ≤ Probe.mask c.J (up a) (up t) :=
  Probe.focus_mono c.le (win_le_tap hf h)
lemma view_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ t) :
    Z.view c S a f ≤ Probe.tap (up t) :=
  (view_le_win hf).trans (win_le_tap hf h)
lemma view_mono_ae (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b)
    (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
    Z.view c S a f ≤ Z.view c S b g := by
  apply (Probe.focus_le_iff c.le ((Probe.tap_mono ?_).trans (tap_le_view hg))).mpr
  · rw [view_res]
    exact win_mono_ae hf hg hab h
  · simpa only [temp_up] using fun _ _ => hab
lemma view_mono₂ (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.view c S a f ≤ Z.view c S b g :=
  view_mono_ae hf hg hab (logHaar_ae_pos.mono h)
lemma view_mono (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r ≤ g r) :
    Z.view c S a f ≤ Z.view c S a g :=
  view_mono₂ hf hg le_rfl h
lemma view_congr_ae (hf : Radial a f) (hg : Radial a g)
    (h : f =ᵐ[logHaar] g) :
    Z.view c S a f = Z.view c S a g :=
  le_antisymm (view_mono_ae hf hg le_rfl h.le) (view_mono_ae hg hf le_rfl h.ge)
lemma view_congr (hf : Radial a f) (hg : Radial a g)
    (h : ∀ r, 0 < r → f r = g r) :
    Z.view c S a f = Z.view c S a g :=
  view_congr_ae hf hg (logHaar_ae_pos.mono h)
lemma view_sup (hf : Radial a f) (hg : Radial a g) :
    Z.view c S a f ⊔ Z.view c S a g = Z.view c S a (fun r => max (f r) (g r)) := by
  unfold view
  rw [← Probe.focus_sup _ _ _ c.le, win_sup hf hg]
lemma view_inf (hf : Radial a f) (hg : Radial a g) :
    Z.view c S a f ⊓ Z.view c S a g = Z.view c S a (fun r => min (f r) (g r)) := by
  unfold view
  rw [← Probe.focus_inf _ _ _ c.le, win_inf hf hg]
lemma view_raise (hf : Radial a f) (hab : a ≤ b) :
    Z.view c S a f ⊔ Probe.tap (up b) = Z.view c S b (fun r => max b (f r)) := by
  unfold view
  rw [Probe.focus_raise _ c.le, win_raise hf hab]
  simpa only [temp_up] using fun _ _ => hab
lemma view_shift (hf : Radial a f) (t : ℝ) :
    (Z.view c S a f).shift (up t) = Z.view c S (a + t) (fun r => f r + t) := by
  unfold view
  rw [Probe.shift_focus _ _ _ c.le, win_shift hf, up_add]
lemma view_pull_scale (hf : Radial a f) {x d} (hx : Z.Val x d) :
    (Z.view c S a f).pull (up a) (fun j => S.scale (x j)) =
      Z.view c S a (fun r => max a (f r - d / r)) := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le, win_pull_scale hf hx]
lemma view_pull_unary_le (hf : Radial a f) {m n} (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) :
    (Z.view c T a f).pull (up a) (fun _ => g.f) ≤
      Z.view c S a (fun r => f ((n : ℝ) / m * r)) := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le]
  exact Probe.focus_mono c.le (win_pull_unary_le hf g hm hn)
lemma view_pull_unary (hf : Radial a f) {m n} (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) (hg : g.Reflects) :
    (Z.view c T a f).pull (up a) (fun _ => g.f) =
      Z.view c S a (fun r => f ((n : ℝ) / m * r)) := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le, win_pull_unary hf g hm hn hg]
lemma view_pull_bilin_le (hf : Radial a f) (g : Shape.Bilin S T V)
    (x : ∀ j, S.X (Z.R j)) :
    (Z.view c V a f).pull (up a) (fun j => g.f (x j)) ≤ Z.view c T a f := by
  unfold view
  rw [Probe.pull_focus _ _ _ c.le]
  exact Probe.focus_mono c.le (win_pull_bilin_le hf g x)
lemma has_view_bilin_const (hf : Radial a f) (g : Shape.Bilin S T V)
    (x : ∀ j, S.X (Z.R j)) {y}
    (hy : W.Has (Z.view c T a f) y) :
    W.Has (Z.view c V a f) (fun j ω => g.f (x j) (y j ω)) :=
  (World.has_pull.mp (hy.mono (view_pull_bilin_le hf g x))).2
lemma has_view_const_mul (hf : Radial a f) (x : ∀ j, Z.R j) {y : W.Val Z.R}
    (hy : W.Has (Z.view c .id a f) y) :
    W.Has (Z.view c .id a f) (fun j ω => x j * y j ω) :=
  has_view_bilin_const hf Shape.mul x hy
lemma has_view_scale (hf : Radial a f) {x d} (hx : Z.Val x d) {y}
    (hy : W.Has (Z.view c S a (fun r => max a (f r - d / r))) y) :
    W.Has (Z.view c S a f) (fun j ω => S.scale (x j) (y j ω)) :=
  (World.has_pull.mp (hy.mono (view_pull_scale hf hx).le)).2
lemma has_view_bilin (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    (β : Shape.Bilin S T V)
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S a f) x) (hy : W.Has (Z.win J T a g) y) :
    W.Has (Z.view c V a h) (fun j ω => β.f (x j ω) (y j ω)) :=
  has_view_bilin_mixed hf hg hh le_rfl le_rfl hI hJ he β hx hy
lemma has_view_mul_mixed {u v' : ℝ} (hf : Radial u f) (hg : Radial v' g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v') (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    {x y : W.Val Z.R}
    (hx : W.Has (Z.win I .id u f) x) (hy : W.Has (Z.win J .id v' g) y) :
    W.Has (Z.view c .id a h) (x * y) :=
  has_view_bilin_mixed hf hg hh hu hv hI hJ he Shape.mul hx hy
lemma has_view_mul (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    {x y : W.Val Z.R}
    (hx : W.Has (Z.win I .id a f) x) (hy : W.Has (Z.win J .id a g) y) :
    W.Has (Z.view c .id a h) (x * y) :=
  has_view_bilin hf hg hh hI hJ he Shape.mul hx hy
lemma view_pull_scale_tap (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d) :
    (Z.view c S a f).pull (up a) (fun j => S.scale (x j)) = Probe.tap (up a) := by
  rw [view_pull_scale hf hx, ← view_const]
  apply view_congr (hf.tilt hx.nonneg) (.const _)
  exact fun r hr => max_eq_left <| sub_le_comm.mpr <| (le_div_iff₀' hr).mpr (he r hr)
lemma has_view_of_range (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d)
    {y : W.Val (fun j => S.X (Z.R j))}
    (hy : W.Typed c.I y) (hy' : W.At (up a) y)
    (hr : ∀ᶠ j in Z.U, ∀ ω, y j ω ∈ Set.range (S.scale (x j))) :
    W.Has (Z.view c S a f) y := by
  let t := fun j => Function.invFun (S.scale (x j))
  have hh := (World.has_pull.mp (show W.Has ((Z.view c S a f).pull (up a) (fun j => S.scale (x j)))
      (fun j ω => t j (y j ω)) from by
        rw [view_pull_scale_tap hf hx he]
        exact World.has_tap.mpr ⟨hy.map t, hy'.map t⟩)).2
  apply hh.congr
  exact hr.mono fun _ hj => funext fun _ => Function.invFun_eq (hj _)
lemma has_view_of_dvd (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d)
    {y : W.Val Z.R} (hy : W.Typed c.I y) (hy' : W.At (up a) y)
    (hr : ∀ᶠ j in Z.U, ∀ ω, x j ∣ y j ω) :
    W.Has (Z.view c .id a f) y :=
  has_view_of_range hf hx he hy hy'
    (hr.mono fun _ hj ω => (hj ω).imp fun _ h => h.symm)
lemma has_view_congr (hf : Radial a f) {x d} (hx : Z.Val x d)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ d)
    {y z : W.Val Z.R} (hy : W.Has (Z.view c .id a f) y)
    (hz : W.Typed c.I z) (hz' : W.At (up a) z)
    (hr : ∀ᶠ j in Z.U, ∀ ω, x j ∣ z j ω - y j ω) :
    W.Has (Z.view c .id a f) z := by
  have hy' := (World.has_tap.mp (hy.mono (tap_le_view hf))).2
  rw [← sub_add_cancel z y]
  exact (has_view_of_dvd hf hx he (hz.sub hy.typed) (hz'.sub hy') hr).add hy
lemma view_len_sub (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
    (Z.view c S a f).len - (Z.view c S a g).len =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - g r ∂logHaar) := by
  rw [← sub_sub_sub_cancel_right _ _ (Probe.tap (up a) : Probe Z.series c.I
    (fun j => S.X (Z.R j))).len, ← Probe.cap, ← Probe.cap,
    view, view, Probe.cap_focus _ _ c.le, Probe.cap_focus _ _ c.le,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, win_len_sub hf hg hi]
lemma win_defect (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => max (f r - g r) 0) logHaar) :
    (Z.win I S a f).defect (Z.win I S a g) =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, max (f r - g r) 0 ∂logHaar) := by
  have e : (fun r => max (f r - g r) 0) = (fun r => max (f r) (g r) - g r) := by
    ext r
    rw [← max_sub_sub_right, sub_self]
  rw [e] at hi ⊢
  rw [Probe.defect, win_sup hf hg, win_len_sub (hf.sup hg) hg hi]
lemma view_defect (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => max (f r - g r) 0) logHaar) :
    (Z.view c S a f).defect (Z.view c S a g) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, max (f r - g r) 0 ∂logHaar) := by
  rw [view, view, Probe.defect_focus _ _ _ c.le, win_defect hf hg hi]
lemma win_cap (hf : Window a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - a ∂logHaar) := by
  rw [Probe.cap, ← win_const]
  exact win_len_sub hf.toRadial (.const _) hf.logIntegrable
lemma view_cap (hf : Window a f) :
    (Z.view c S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - a ∂logHaar) := by
  rw [view, Probe.cap_focus _ _ c.le, win_cap hf]
lemma win_cap_zero (hf : Window 0 f) :
    (Z.win I S 0 f).cap 0 =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r ∂logHaar) := by
  simpa only [up_zero, sub_zero] using Z.win_cap (I := I) (S := S) hf
lemma view_cap_zero (hf : Window 0 f) :
    (Z.view c S 0 f).cap 0 =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r ∂logHaar) := by
  simpa only [up_zero, sub_zero] using Z.view_cap (c := c) (S := S) hf
lemma win_cap_up (D : Band) :
    (Z.win I .id a (D.up a t)).cap (up a) =
      Asymptotic.const Z.U (I.mass * D.len * (max a t - a)) := by
  rw [win_cap (D.window_up ..), D.integral_up, Shape.card_id, Nat.cast_one, one_mul, mul_assoc]
lemma view_cap_up (D : Band) :
    (Z.view c .id a (D.up a t)).cap (up a) =
      Asymptotic.const Z.U (c.J.mass * D.len * (max a t - a)) := by
  rw [view, Probe.cap_focus _ _ c.le, win_cap_up]
lemma view_defect_up (D : Band) (hb : a ≤ b) (ht : b ≤ t) :
    (Z.view c .id a (D.up a t)).defect (Z.view c .id a (D.up a b)) =
      Asymptotic.const Z.U (c.J.mass * D.len * (t - b)) := by
  rw [Probe.defect_of_ge, ← sub_sub_sub_cancel_right _ _
      (Probe.tap (up a) : Probe Z.series c.I Z.R).len,
    ← Probe.cap, ← Probe.cap, view_cap_up, view_cap_up, ← map_sub,
    max_eq_right hb, max_eq_right (hb.trans ht), ← mul_sub, sub_sub_sub_cancel_right]
  apply view_mono (D.window_up ..).toRadial (D.window_up ..).toRadial
  intro r _
  by_cases h : r ∈ D
  · rw [D.up_of_mem _ _ h, D.up_of_mem _ _ h]; exact max_le_max_left _ ht
  · rw [D.up_of_notMem _ _ h, D.up_of_notMem _ _ h]
lemma view_cap_lid (D : Band) (ht : ∀ r ∈ D, a ≤ t + b / r) :
    (Z.view c .id a (D.lid a t b)).cap (up a) =
      Asymptotic.const Z.U (c.J.mass * (D.len * (t - a) + b * D.width)) := by
  rw [view_cap (D.window_lid ..), D.integral_lid _ _ _ ht, Shape.card_id, Nat.cast_one, one_mul]
lemma interp_win {m : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (ht : t ∈ Set.Icc 0 1)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {x : ∀ j, X j → S.X (Z.R j)}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j)) :
    Read.Interp t ((Z.win I S a f).read x : Read Z.series A)
      ((Z.win I S b g).read x) ((Z.win I S m h).read x) := by
  simpa only [view_full] using! (interp_view (c := Cut.full I) hf hg hh ht hle hx)
end OAI.NumberTheory.Beal.ScaledModel
end
end
end

-- OAI.NumberTheory.Beal.Profile.RasterBasic
-- Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
-- Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h s t k : ℝ} {f g j : ℝ → ℝ}
def bend (h k : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun r => max h (f r - k / r)
def line (a b s : ℝ) : ℝ → ℝ :=
  bend a s (fun _ => b)
lemma radial_line (hs : 0 < s) : Radial a (line a b s) :=
  .hinge _ _ hs
lemma radial_bend_pos (hf : Radial a f) (hk : 0 < k) :
    Radial h (bend h k f) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine (Radial.hinge h M hk).of_le ?_ (fun _ _ => le_max_left ..)
    (fun r hr => max_le_max_left _ (sub_le_sub_right (hM r hr) _))
  unfold bend
  exact measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id'))
lemma radial_bend (hf : Radial a f) (hh : a ≤ h) (hk : 0 ≤ k) :
    Radial h (bend h k f) := by
  obtain hk | rfl := hk.lt_or_eq
  · exact radial_bend_pos hf hk
  · unfold bend
    simpa only [zero_div, sub_zero] using hf.raise hh
lemma bend_bend (hh : a ≤ h) (hk : 0 ≤ k) {r : ℝ} (hr : 0 < r) :
    bend h k (bend a s f) r = bend h (s + k) f r := by
  unfold bend
  rw [← max_sub_sub_right, ← max_assoc, max_eq_left ((sub_le_self a (div_nonneg hk hr.le)).trans hh),
    sub_sub, add_div]
lemma bend_sup (h k : ℝ) (f g : ℝ → ℝ) :
    bend h k (f ⊔ g) = bend h k f ⊔ bend h k g := by
  funext r
  simp only [bend, Pi.sup_apply, ← max_sub_sub_right]
  ac_rfl
lemma bend_shift (h k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    bend (h + t) k (fun r => f r + t) = fun r => bend h k f r + t := by
  funext r; unfold bend
  rw [add_sub_right_comm, max_add_add_right]
class Spectrum (μ : Measure ℝ) : Prop where
  positive : ∀ᵐ r ∂μ, 0 < r
  tail (l : ℝ) : 0 < l → μ (Ici l) < ∞
variable (μ : Measure ℝ)
def cost (f g : ℝ → ℝ) : ℝ :=
  ∫ r, max (f r - g r) 0 ∂μ
lemma cost_nonneg : 0 ≤ cost μ f g := integral_nonneg fun _ => le_max_right ..
@[simp] lemma cost_self (f : ℝ → ℝ) : cost μ f f = 0 := by simp [cost]
lemma cost_shift (f g : ℝ → ℝ) (t : ℝ) :
    cost μ (fun r => f r + t) (fun r => g r + t) = cost μ f g := by simp [cost]
section
variable [Spectrum μ]
lemma integral_congr (h : ∀ r, 0 < r → f r = g r) : ∫ r, f r ∂μ = ∫ r, g r ∂μ :=
  integral_congr_ae (Spectrum.positive.mono h)
lemma cost_congr {F G : ℝ → ℝ}
    (h : ∀ r, 0 < r → max (f r - g r) 0 = max (F r - G r) 0) :
    cost μ f g = cost μ F G :=
  integral_congr μ h
lemma cost_of_le (h : ∀ r, 0 < r → f r ≤ g r) : cost μ f g = 0 := by
  rw [← cost_self μ g]
  exact cost_congr μ fun r hr => by rw [max_eq_right (sub_nonpos.mpr (h r hr)), sub_self, max_self]
lemma integral_le (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ r, 0 < r → f r ≤ g r) : ∫ r, f r ∂μ ≤ ∫ r, g r ∂μ :=
  integral_mono_ae hf hg (Spectrum.positive.mono h)
lemma cost_of_ge (h : ∀ r, 0 < r → g r ≤ f r) :
    cost μ f g = ∫ r, f r - g r ∂μ :=
  integral_congr μ fun r hr => max_eq_left (sub_nonneg.mpr (h r hr))
lemma cost_base (hf : Radial a f) :
    cost μ f (fun _ => a) = ∫ r, f r - a ∂μ :=
  cost_of_ge μ fun _ hr => hf.le hr
lemma integrable_base (hf : Radial a f) :
    Integrable (fun r => f r - a) μ :=
  hf.integrable Spectrum.positive Spectrum.tail
lemma cost_int_of_le (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b) :
    Integrable (fun r => max (f r - g r) 0) μ := by
  apply (integrable_base μ hf).mono'
    ((hf.measurable.sub hg.measurable).max measurable_const).aestronglyMeasurable
  filter_upwards [Spectrum.positive (μ := μ)] with r hr
  change ‖max (f r - g r) 0‖ ≤ f r - a
  rw [Real.norm_of_nonneg (le_max_right ..)]
  exact max_le (sub_le_sub_left (hab.trans (hg.le hr)) _) (sub_nonneg.mpr (hf.le hr))
lemma cost_int (hf : Radial a f) (hg : Radial a g) :
    Integrable (fun r => max (f r - g r) 0) μ :=
  cost_int_of_le μ hf hg le_rfl
lemma cost_triangle (hf : Radial a f) (hg : Radial a g) (hj : Radial a j) :
    cost μ f j ≤ cost μ f g + cost μ g j := by
  rw [cost, cost, cost, ← integral_add (cost_int μ hf hg) (cost_int μ hg hj)]
  apply integral_le μ (cost_int μ hf hj) ((cost_int μ hf hg).add (cost_int μ hg hj))
  exact fun _ _ => max_le
    (le_trans (sub_add_sub_cancel _ _ _).symm.le (add_le_add (le_max_left ..) (le_max_left ..)))
    (add_nonneg (le_max_right ..) (le_max_right ..))
lemma cost_bend_le (hf : Radial a f) (hg : Radial a g) (hh : a ≤ h) (hk : 0 ≤ k) :
    cost μ (bend h k f) (bend h k g) ≤ cost μ f g := by
  apply integral_le μ (cost_int μ (radial_bend hf hh hk) (radial_bend hg hh hk)) (cost_int μ hf hg)
  intro r _
  apply max_le _ (le_max_right ..)
  unfold bend
  rw [← max_sub_sub_right]
  exact max_le
    ((sub_nonpos.mpr (le_max_left ..)).trans (le_max_right ..))
    ((sub_le_sub_left (le_max_right ..) _).trans (by rw [sub_sub_sub_cancel_right]; exact le_max_left ..))
lemma cost_mono_measure (hf : Radial a f) (hg : Radial a g) {ν : Measure ℝ} (h : ν ≤ μ) :
    cost ν f g ≤ cost μ f g :=
  integral_mono_measure h (Eventually.of_forall fun _ => le_max_right ..) (cost_int μ hf hg)
lemma cost_sup_add_inf (hf : Radial a f) (hg : Radial a g) :
    cost μ (f ⊔ g) (fun _ => a) + cost μ (f ⊓ g) (fun _ => a) =
      cost μ f (fun _ => a) + cost μ g (fun _ => a) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  have hi : Radial a (f ⊓ g) := hf.inf hg
  rw [cost_base μ hs, cost_base μ hi, cost_base μ hf, cost_base μ hg,
    ← integral_add (integrable_base μ hs) (integrable_base μ hi),
    ← integral_add (integrable_base μ hf) (integrable_base μ hg)]
  apply integral_congr
  intro r _
  rw [Pi.sup_apply, Pi.inf_apply, sub_add_sub_comm, max_add_min, ← sub_add_sub_comm]
lemma cost_eq_sub (hf : Radial a f) (hg : Radial a g) :
    cost μ f g = cost μ (f ⊔ g) (fun _ => a) - cost μ g (fun _ => a) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  rw [cost_base μ hs, cost_base μ hg,
    ← integral_sub (integrable_base μ hs) (integrable_base μ hg)]
  apply integral_congr
  intro r _
  rw [Pi.sup_apply, sub_sub_sub_cancel_right, ← max_sub_sub_right, sub_self]
end
section
variable [Bose]
instance : Spectrum (L.μShape I S b) where
  positive := Measure.ae_sum_iff.mpr fun _ =>
    ae_mono (L.bose.μ_le_logHaar _ _) logHaar_ae_pos
  tail l hl := by
    let := Fintype.ofFinite S.D
    rw [μShape, Measure.sum_apply _ measurableSet_Ici, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => L.bose.μ_Ici_lt_top _ _ hl
lemma μ_mono (h : J ≤ I) : L.μ J b ≤ L.μ I b := by
  induction h using Sector.subsector_induction with
  | self => exact le_rfl
  | split v _ _ ih =>
    apply ih.trans
    rcases v with v | v <;> rw [L.bose.μ_split v]
    · intro s; rw [Measure.add_apply]; exact le_self_add
    · intro s; rw [Measure.add_apply]; exact le_add_self
lemma μShape_mono (h : J ≤ I) : L.μShape J S b ≤ L.μShape I S b := by
  let := Fintype.ofFinite S.D
  rw [μShape, μShape, Measure.sum_fintype, Measure.sum_fintype]
  exact Finset.sum_le_sum fun _ _ => μ_mono h
end
abbrev q (L : LocalModel B p) (I : Sector) (S : Shape) (a b s : ℝ) : L.Screen I S :=
  L.query I S (up a) (up b) s
lemma up_le (hh : a ≤ h) : ∀ r ∈ I, temp r (up a) ≤ temp r (up h) := by
  intros; simpa using hh
section
variable [Bose]
lemma tap_le_q (hs : 0 ≤ s) : Probe.tap (up a) ≤ (q L I S) a b s :=
  L.bose.tap_le_query hs
lemma q_floor (hs : 0 ≤ s) (hh : a ≤ h) :
    (q L I S) a b s ⊔ Probe.tap (up h) = (q L I S) h b s :=
  L.bose.query_floor hs (up_le hh)
lemma q_le_tap (hs : 0 ≤ s) (ha : a ≤ h) (hb : b ≤ h) :
    (q L I S) a b s ≤ Probe.tap (up h) :=
  (L.bose.query_le_taps hs).trans
    (sup_le (Probe.tap_mono (up_le ha)) (Probe.tap_mono (up_le hb)))
lemma q_eq_tap (hs : 0 ≤ s) (h : b ≤ a) :
    (q L I S) a b s = Probe.tap (up a) :=
  le_antisymm (q_le_tap hs le_rfl h) (tap_le_q hs)
lemma q_mono (hb : b ≤ h) (ht : 0 ≤ t) (hs : t ≤ s) :
    (q L I S) a b s ≤ (q L I S) a h t :=
  L.bose.query_mono ht hs (up_le hb)
lemma shift_q (hs : 0 ≤ s) (t : ℝ) :
    ((q L I S) a b s).shift (up t) = (q L I S) (a + t) (b + t) s := by
  unfold q
  rw [L.bose.shift_query hs, up_add, up_add]
lemma res_q (hs : 0 ≤ s) (h : J ≤ I) : ((q L I S) a b s).res J = q L J S a b s :=
  L.bose.res_query hs h
lemma cap_q (hs : 0 < s) :
    ((q L I S) a b s).cap (up a) =
      Asymptotic.const (U B) (cost (L.μShape I S 1) (line a b s) (fun _ => a)) := by
  let := Fintype.ofFinite S.D
  have he : cost (L.μShape I S 1) (line a b s) (fun _ => a) =
      ∫ r, max (b - a - s / r) 0 ∂L.μShape I S 1 := by
    rw [cost_base _ (radial_line hs)]
    refine integral_congr _ fun r _ => ?_
    unfold line bend
    rw [← max_sub_sub_right, sub_self, sub_right_comm, max_comm]
  unfold q
  rw [he, μShape, Measure.sum_fintype,
    integral_finsetSum_measure (fun _ _ => L.bose.integrable_hinge _ _ _ hs),
    map_sum, L.bose.cap_query S hs.le]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hw : (0 : ℝ) < S.w d := by exact_mod_cast S.pos d
  simpa only [up_sub, add_sub_cancel, div_one, div_div_eq_mul_div, mul_comm s]
    using L.bose.cap_ask I (up a) (b - a) (one_div_pos.mpr hw) hs
lemma defect_q_tap (hs : 0 < s) (hh : a ≤ h) :
    ((q L I S) a b s).defect (Probe.tap (up h)) =
      Asymptotic.const (U B) (cost (L.μShape I S 1) (line a b s) (fun _ => h)) := by
  rw [Probe.defect, q_floor hs.le hh, ← Probe.cap, cap_q hs]
  refine congrArg _ (cost_congr _ fun r _ => ?_)
  unfold line bend
  rw [← max_sub_sub_right, ← max_sub_sub_right]
  grind
end
section
variable {α : Type} {u : Ultrafilter α} {s : Series u}
  {X Y Z : α → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
  [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
lemma probe_ext {P R : Probe s I X}
    (h : ∀ (W : World s) x, W.Has P x ↔ W.Has R x) : P = R :=
  le_antisymm (Probe.le_iff.mpr fun W x => (h W x).mpr) (Probe.le_iff.mpr fun W x => (h W x).mp)
lemma pull_id (P : Probe s I X) (a : Plane) :
    P.pull a (fun i => AddMonoidHom.id (X i)) = P ⊔ Probe.tap a := by
  apply probe_ext
  intro W x
  rw [World.has_pull, World.has_sup]
  exact and_comm
lemma pull_comp (P : Probe s I Z) (a : Plane) (g : ∀ i, Y i →+ Z i)
    (f : ∀ i, X i →+ Y i) (j : ∀ i, X i →+ Z i)
    (h : ∀ᶠ i in u, ∀ x, g i (f i x) = j i x) :
    (P.pull a g).pull a f = P.pull a j := by
  apply probe_ext
  intro W x
  rw [World.has_pull, World.has_pull, World.has_pull, and_congr_right_iff]
  intro hx
  rw [and_iff_right]
  · have he : ∀ᶠ i in u, (fun w => g i (f i (x i w))) = (fun w => j i (x i w)) :=
      h.mono fun _ hi => funext fun _ => hi _
    exact ⟨fun hx => hx.congr he, fun hx => hx.congr (he.mono fun _ => Eq.symm)⟩
  · rw [World.has_tap] at hx ⊢
    exact ⟨hx.1.map _, hx.2.map _⟩
end
structure Score (L : LocalModel B p) (c : B) (k : ℝ) : Prop where
  mem : c ∈ L.O
  av : L.av c = Real.exp (-k)
variable {c d : B}
lemma Score.nonneg (hc : Score L c k) : 0 ≤ k := by
  simpa [hc.av] using L.av_le_one hc.mem
lemma Score.mul (hc : Score L c k) (hd : Score L d t) : Score L (c * d) (k + t) := by
  refine ⟨L.O.mul_mem hc.mem hd.mem, ?_⟩
  rw [map_mul, hc.av, hd.av, neg_add, Real.exp_add]
lemma score_one : Score L 1 0 :=
  ⟨L.O.one_mem, by simp⟩
lemma exists_score (L : LocalModel B p) (hk : 0 < k) : ∃ c, Score L c k := by
  obtain ⟨c, hc⟩ := L.onto _ (Real.exp_pos (-k))
  exact ⟨c, L.mem_O_of_lt (by simpa [hc] using hk), hc⟩
abbrev sc (L : LocalModel B p) (S : Shape) (c : B) (i : ι B) :
    S.X (L.R i) →+ S.X (L.R i) :=
  S.scale (L.red i c)
lemma pull_one (P : L.Screen I S) (a : ℝ) :
    P.pull (up a) (sc L S 1) = P ⊔ Probe.tap (up a) := by
  rw [← pull_id]
  congr 1
  funext i
  ext x
  simp [sc]
lemma pull_sc_mul (hc : Score L c k) (hd : Score L d t) (P : L.Screen I S) (a : ℝ) :
    (P.pull (up a) (sc L S c)).pull (up a) (sc L S d) =
      P.pull (up a) (sc L S (c * d)) := by
  apply pull_comp
  filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd x
  rw [sc, sc, sc, L.red_mul hc hd, S.scale_mul_apply]
lemma pull_sc_raise (hh : a ≤ h) (P : L.Screen I S) (c : B) :
    P.pull (up h) (sc L S c) = P.pull (up a) (sc L S c) ⊔ Probe.tap (up h) :=
  Probe.pull_raise _ _ (up_le hh)
lemma pull_sc_sup_tap (hh : a ≤ h) (P : L.Screen I S) (c : B) :
    (P ⊔ Probe.tap (up a)).pull (up h) (sc L S c) = P.pull (up h) (sc L S c) := by
  rw [Probe.pull_sup, sup_eq_left]
  exact (Probe.pull_mono _ (Probe.tap_mono (up_le hh))).trans
    ((Probe.pull_tap _ _).le.trans (Probe.tap_le_pull _ _ _))
lemma pull_q [Bose] (hc : Score L c k) (hs : 0 ≤ s) :
    ((q L I S) a b s).pull (up a) (sc L S c) = (q L I S) a b (s + k) :=
  L.bose.pull_query_scale hs hc.mem hc.av
end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

-- OAI.NumberTheory.Beal.Profile.RasterExpression
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
lemma le_const_of_tendsto {α β : Type*} {u : Ultrafilter α} {x : Asymptotic u}
    {l : Filter β} [l.NeBot] {y : β → ℝ} (hy : Tendsto y l (𝓝 a))
    (h : ∀ᶠ i in l, x ≤ Asymptotic.const u (y i)) :
    x ≤ Asymptotic.const u a := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨i, hi, hy⟩ := (h.and (hy.eventually (ge_mem_nhds (lt_add_of_pos_right a hε)))).exists
  rw [← map_add]
  exact hi.trans (Asymptotic.const_le.mpr hy)
lemma tendsto_cost (μ : Measure ℝ) [Spectrum μ]
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {j : α → ℝ → ℝ}
    (hf : Radial a f) (hj : ∀ᶠ i in l, Measurable (j i) ∧ ∀ r, 0 < r → a ≤ j i r)
    (h : ∀ r, 0 < r → Tendsto (fun i => max (f r - j i r) 0) l (𝓝 (max (f r - g r) 0))) :
    Tendsto (fun i => cost μ f (j i)) l (𝓝 (cost μ f g)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (integrable_base μ hf)
    (Spectrum.positive.mono h)
  · exact hj.mono fun i hi =>
      ((hf.measurable.sub hi.1).max measurable_const).aestronglyMeasurable
  · refine hj.mono fun i hi => Spectrum.positive.mono fun r hr => ?_
    rw [Real.norm_of_nonneg (le_max_right ..)]
    exact max_le (sub_le_sub_left (hi.2 r hr) _) (sub_nonneg.mpr (hf.le hr))
inductive Span (a : ℝ) : (ℝ → ℝ) → L.Screen I S → Prop
  | atom {b s : ℝ} (hs : 0 < s) : Span a (fun u => b - s * u) ((q L I S) a b s)
  | hi {f g : _} {P R : _} : Span a f P → Span a g R → Span a (f ⊔ g) (P ⊔ R)
  | lo {f g : _} {P R : _} : Span a f P → Span a g R → Span a (f ⊓ g) (P ⊓ R)
def clip (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun r => max a (f r⁻¹)
lemma clip_hi : clip a (f ⊔ g) = clip a f ⊔ clip a g := by
  funext r; simp only [Pi.sup_apply, clip]; ac_rfl
lemma clip_lo : clip a (f ⊓ g) = clip a f ⊓ clip a g :=
  funext fun _ => sup_inf_left ..
lemma clip_atom : clip a (fun u => b - s * u) = line a b s :=
  funext fun r => by rw [clip, line, bend, div_eq_mul_inv]
namespace Span
lemma radial (hf : Span a f P) : Radial h (clip h f) := by
  induction hf with
  | atom hs => rw [clip_atom]; exact radial_line hs
  | hi _ _ x y => rw [clip_hi]; exact x.sup y
  | lo _ _ x y => rw [clip_lo]; exact x.inf y
lemma anti (hf : Span a f P) : Antitone f := by
  induction hf with
  | atom hs => exact fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left h hs.le) _
  | hi _ _ x y => exact x.max y
  | lo _ _ x y => exact x.min y
lemma cross (hf : Span a f P) (h : ℝ) : ∃ u, f u = h := by
  induction hf with
  | @atom b s hs =>
    exact ⟨(b - h) / s, by dsimp only;  rw [mul_div_cancel₀ (b - h) hs.ne', sub_sub_cancel]⟩
  | hi hf hg x y =>
    obtain ⟨x, rfl⟩ := x
    obtain ⟨y, hy⟩ := y
    rcases le_total y x with h | h
    · exact ⟨x, max_eq_left ((hg.anti h).trans_eq hy)⟩
    · exact ⟨y, (max_eq_right ((hf.anti h).trans_eq hy.symm)).trans hy⟩
  | lo hf hg x y =>
    obtain ⟨x, rfl⟩ := x
    obtain ⟨y, hy⟩ := y
    rcases le_total x y with h | h
    · exact ⟨x, min_eq_left (hy.ge.trans (hg.anti h))⟩
    · exact ⟨y, (min_eq_right (hy.le.trans (hf.anti h))).trans hy⟩
lemma lipschitz (hf : Span a f P) : ∀ᶠ s in atTop, Monotone (fun u => f u + s * u) := by
  induction hf with
  | @atom b t _ =>
    filter_upwards [eventually_ge_atTop t] with s hs x y h
    dsimp only
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
  | hi _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa only [Pi.sup_apply, ← max_add_add_right] using x.max y
  | lo _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa only [Pi.inf_apply, ← min_add_add_right] using x.min y
variable [Bose]
lemma tap_le (hf : Span a f P) : Probe.tap (up a) ≤ P := by
  induction hf with
  | atom hs => exact tap_le_q hs.le
  | hi _ _ x _ => exact x.trans le_sup_left
  | lo _ _ x y => exact le_inf x y
lemma res (hf : Span a f P) (h : J ≤ I) : Span a f (P.res J) := by
  induction hf with
  | atom hs => rw [res_q hs.le h]; exact atom hs
  | hi _ _ x y => rw [Probe.res_sup _ _ h]; exact hi x y
  | lo _ _ x y => rw [Probe.res_inf _ _ h]; exact lo x y
omit [Bose] in
lemma adjust (hf : Span a f P) (h : ∀ r, f r = g r) : Span a g P :=
  funext h ▸ hf
lemma shift (hf : Span a f P) (t : ℝ) :
    Span (a + t) (fun u => f u + t) (P.shift (up t)) := by
  induction hf with
  | atom hs =>
    rw [shift_q hs.le]
    exact (atom hs).adjust fun u => add_sub_right_comm ..
  | hi _ _ x y =>
    rw [Probe.shift_sup]
    exact (hi x y).adjust fun _ => max_add_add_right ..
  | lo _ _ x y =>
    rw [Probe.shift_inf]
    exact (lo x y).adjust fun _ => min_add_add_right ..
lemma majorant (hf : Span a f P) (hh : a ≤ h) {u : ℝ} (hu : f u ≤ h) :
    ∀ᶠ s in atTop, P ≤ (q L I S) h (h + s * u) s := by
  induction hf with
  | hi _ _ x y =>
    obtain ⟨x', y'⟩ := max_le_iff.mp hu
    filter_upwards [x x', y y'] with s x y using sup_le x y
  | lo _ _ x y =>
    rcases min_le_iff.mp hu with h | h
    · exact (x h).mono fun _ x => inf_le_left.trans x
    · exact (y h).mono fun _ y => inf_le_right.trans y
  | @atom b t ht =>
    filter_upwards [eventually_ge_atTop t] with s hts
    have hs := ht.trans_le hts
    have hfrac : t / s ∈ Icc (0 : ℝ) 1 := ⟨(div_pos ht hs).le, (div_le_one hs).mpr hts⟩
    calc
      _ ≤ (q L I S) h b t := le_sup_left.trans_eq (q_floor ht.le hh)
      _ ≤ (q L I S) h (h + t * u) t := q_mono (sub_le_iff_le_add.mp hu) ht.le le_rfl
      _ ≤ (q L I S) h h 0 ⊔ (q L I S) h (h + s * u) s := by
        have he : (1 - t / s) * h + t / s * (h + s * u) = h + t * u := by
          rw [mul_add, ← mul_assoc _ s u, div_mul_cancel₀ _ hs.ne']
          ring
        have H := L.bose.query_interp (I := I) (S := S) (a := up h)
          (c := up h) (d := up (h + s * u)) le_rfl hs.le hfrac
        rw [← up_mul, ← up_mul, ← up_add, he, mul_zero, zero_add, div_mul_cancel₀ _ hs.ne'] at H
        exact H
      _ ≤ _ := by rw [q_eq_tap le_rfl le_rfl]; exact sup_le (tap_le_q hs.le) le_rfl
lemma le_tap (hf : Span a f P) (hh : a ≤ h) (hu : f 0 ≤ h) :
    P ≤ Probe.tap (up h) := by
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop 0).and (hf.majorant hh hu)).exists
  rwa [mul_zero, add_zero, q_eq_tap hs le_rfl] at hs'
omit [Bose] in
lemma layer_mono {X Y : L.Screen I S} (h : P ≤ R) (hxy : X ≤ Y) :
    P.defect X - P.defect Y ≤ R.defect X - R.defect Y := by
  have e : ∀ Z, R.defect (P ⊔ Z) = R.defect Z - P.defect Z := by
    intro Z; unfold Probe.defect
    rw [← sup_assoc, sup_eq_left.mpr h, sub_sub_sub_cancel_right]
  have he : R.defect (P ⊔ Y) ≤ R.defect (P ⊔ X) :=
    Probe.defect_mono le_rfl (sup_le_sup_left hxy _)
  rw [e, e] at he
  linear_combination (norm := abel_nf) he
  exact le_rfl
omit [Bose] in
lemma layer_pt {u r δ : ℝ} (hf : Antitone f) (hu : f u = h) (hs : 0 ≤ s) (hd : 0 ≤ δ) :
    max (line h (h + s * u) s r - h) 0 - max (line h (h + s * u) s r - (h + δ)) 0 ≤
      max (clip b f r - (h - δ)) 0 - max (clip b f r - h) 0 := by
  rcases le_total r⁻¹ u with hl | hr
  · have : h ≤ clip b f r := (hu.ge.trans (hf hl)).trans (le_max_right ..)
    grind
  · have : line h (h + s * u) s r = h :=
      max_eq_left (by rw [div_eq_mul_inv, sub_le_iff_le_add]
                      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hs))
    grind
lemma lag (hf : Span a f P) {δ : ℝ} (hd : 0 < δ) (hb : b ≤ a - δ) (hh : a ≤ h) :
    P.defect (Probe.tap (up h)) ≤ (Asymptotic.const (U B)) (cost (L.μShape I S 1) (clip b f) (fun _ => h - δ)) := by
  obtain ⟨n, hn⟩ := Archimedean.arch (f 0 - h) hd
  induction n generalizing h with
  | zero =>
    rw [zero_smul, sub_nonpos] at hn
    rw [Probe.defect_eq_zero.mpr (hf.le_tap hh hn)]
    exact Asymptotic.const_nonneg.mpr (cost_nonneg (L.μShape I S 1))
  | succ n ih =>
    have hh' : h ≤ h + δ := le_add_of_nonneg_right hd.le
    specialize ih (hh.trans hh') (by rw [← sub_sub, sub_le_iff_le_add, ← succ_nsmul]; exact hn)
    rw [add_sub_cancel_right] at ih
    apply sub_le_sub_iff_right _ |>.mp
    apply le_trans _ (sub_le_sub_left ih _)
    obtain ⟨u, hu⟩ := hf.cross h
    obtain ⟨s, hs, hq⟩ := ((eventually_gt_atTop 0).and (hf.majorant hh hu.le)).exists
    apply (layer_mono hq (Probe.tap_mono (up_le hh'))).trans
    rw [defect_q_tap hs le_rfl, defect_q_tap hs hh', ← map_sub, ← map_sub, Asymptotic.const_le]
    have hb' : b ≤ h - δ := hb.trans (sub_le_sub_right hh _)
    have hr : Radial h (line h (h + s * u) s) := radial_line hs
    have h₁ := cost_int (L.μShape I S 1) hr (.const _)
    have h₂ := cost_int_of_le (L.μShape I S 1) hr (.const _) hh'
    have h₃ := cost_int_of_le (L.μShape I S 1) hf.radial (.const _) hb'
    have h₄ := cost_int_of_le (L.μShape I S 1) hf.radial (.const _) (hb'.trans (sub_le_self _ hd.le))
    unfold cost
    rw [← integral_sub h₁ h₂, ← integral_sub h₃ h₄]
    exact integral_le (L.μShape I S 1) (h₁.sub h₂) (h₃.sub h₄) fun _ _ => layer_pt hf.anti hu hs.le hd.le
lemma cap_le (hf : Span a f P) :
    P.cap (up a) ≤ (Asymptotic.const (U B)) (cost (L.μShape I S 1) (clip a f) (fun _ => a)) := by
  obtain ⟨b, hb⟩ := exists_lt a
  have he : cost (L.μShape I S 1) (clip a f) (fun _ => a) = cost (L.μShape I S 1) (clip b f) (fun _ => a) := by
    refine cost_congr _ fun _ _ => ?_
    unfold clip
    grind
  rw [he, ← Probe.defect_tap_right hf.tap_le]
  have hl : Tendsto (fun δ => a - δ) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (@tendsto_id ℝ (𝓝 0)).const_sub a
  have hb' := hl.eventually (le_mem_nhds hb)
  refine le_const_of_tendsto (tendsto_cost _ hf.radial
    (hb'.mono fun δ hd => ⟨measurable_const, fun _ _ => hd⟩)
    (fun _ _ => (hl.const_sub _).max tendsto_const_nhds)) ?_
    (y := fun δ => cost (L.μShape I S 1) (clip b f) (fun _ => a - δ))
  exact (hb'.and self_mem_nhdsWithin).mono fun _ hd => hf.lag hd.2 hd.1 le_rfl
private lemma cap_step (hf : Span a f P) (hg : Span a g R)
    (hp : P.cap (up a) = (Asymptotic.const (U B)) (cost (L.μShape I S 1) (clip a f) (fun _ => a)))
    (hr : R.cap (up a) = (Asymptotic.const (U B)) (cost (L.μShape I S 1) (clip a g) (fun _ => a))) :
    (P ⊔ R).cap (up a) = (Asymptotic.const (U B)) (cost (L.μShape I S 1) (clip a (f ⊔ g)) (fun _ => a)) ∧
    (P ⊓ R).cap (up a) = (Asymptotic.const (U B)) (cost (L.μShape I S 1) (clip a (f ⊓ g)) (fun _ => a)) := by
  apply (add_eq_add_iff_eq_and_eq (hi hf hg).cap_le (lo hf hg).cap_le).mp
  rw [← map_add, clip_hi, clip_lo, cost_sup_add_inf _ hf.radial hg.radial, map_add, ← hp, ← hr]
  unfold Probe.cap
  rw [sub_add_sub_comm, Probe.len_sup_add_len_inf, ← sub_add_sub_comm]
lemma cap (hf : Span a f P) :
    P.cap (up a) = (Asymptotic.const (U B)) (cost (L.μShape I S 1) (clip a f) (fun _ => a)) := by
  induction hf with
  | atom hs => rw [clip_atom]; exact cap_q hs
  | hi hf hg x y => exact (cap_step hf hg x y).1
  | lo hf hg x y => exact (cap_step hf hg x y).2
lemma defect (hf : Span a f P) (hg : Span a g R) :
    P.defect R = (Asymptotic.const (U B)) (cost (L.μShape I S 1) (clip a f) (clip a g)) := by
  rw [cost_eq_sub (L.μShape I S 1) hf.radial hg.radial, map_sub, ← clip_hi, ← (hi hf hg).cap, ← hg.cap]
  unfold Probe.defect Probe.cap
  rw [sub_sub_sub_cancel_right]
lemma pull_le (hf : Span a f P) (hh : a ≤ h) (hc : Score L c k) :
    ∃ R, Span h (fun u => f u - k * u) R ∧ P.pull (up h) (sc L S c) ≤ R := by
  induction hf with
  | atom hs =>
    rw [pull_sc_raise hh, pull_q hc hs.le, q_floor (add_nonneg hs.le hc.nonneg) hh]
    exact ⟨_, (atom (add_pos_of_pos_of_nonneg hs hc.nonneg)).adjust
      (fun u => by dsimp only; rw [add_mul, sub_sub]), le_rfl⟩
  | hi _ _ x y =>
    obtain ⟨_, hx, hx'⟩ := x
    obtain ⟨_, hy, hy'⟩ := y
    rw [Probe.pull_sup]
    exact ⟨_, (hi hx hy).adjust (fun _ => max_sub_sub_right ..), sup_le_sup hx' hy'⟩
  | lo _ _ x y =>
    obtain ⟨_, hx, hx'⟩ := x
    obtain ⟨_, hy, hy'⟩ := y
    exact ⟨_, (lo hx hy).adjust (fun _ => min_sub_sub_right ..), le_inf
      ((Probe.pull_mono _ inf_le_left).trans hx') ((Probe.pull_mono _ inf_le_right).trans hy')⟩
omit [Bose] in
lemma through {x r : ℝ}
    (hh : a ≤ h) (hk : 0 ≤ k) (ha : Antitone (fun u => f u - k * u))
    (hx : f x - k * x = h) (hs : Monotone (fun u => f u + s * u))
    (hb : b = f x + s * x) (hr : 0 < r) :
    max (clip a (fun u => b - s * u) r - clip a f r) 0 =
      (clip h (fun u => b - (s + k) * u) r - h) - (clip h (fun u => f u - k * u) r - h) := by
  simp only [clip]
  rw [add_mul, ← sub_sub, sub_sub_sub_cancel_right]
  rcases le_total r⁻¹ x with hl | hl
  · have h₁ : h ≤ f r⁻¹ - k * r⁻¹ := hx.ge.trans (ha hl)
    have h₂ : f r⁻¹ ≤ b - s * r⁻¹ := le_sub_iff_add_le.mpr ((hs hl).trans_eq hb.symm)
    have h₃ : a ≤ f r⁻¹ :=
      hh.trans (h₁.trans (sub_le_self _ (mul_nonneg hk (inv_nonneg.mpr hr.le))))
    rw [max_eq_right h₃, max_eq_right (h₃.trans h₂), max_eq_right h₁,
      max_eq_right (h₁.trans (sub_le_sub_right h₂ _)),
      sub_sub_sub_cancel_right, max_eq_left (sub_nonneg.mpr h₂)]
  · have h₁ : f r⁻¹ - k * r⁻¹ ≤ h := (ha hl).trans_eq hx
    have h₂ : b - s * r⁻¹ ≤ f r⁻¹ := sub_le_iff_le_add.mpr (hb.le.trans (hs hl))
    rw [max_eq_left h₁, max_eq_left ((sub_le_sub_right h₂ _).trans h₁), sub_self,
      max_eq_right (sub_nonpos.mpr (max_le_max_left _ h₂))]
lemma pull (hf : Span a f P) (hh : a ≤ h) (hc : Score L c k) :
    Span h (fun u => f u - k * u) (P.pull (up h) (sc L S c)) := by
  obtain ⟨R, hg, hl⟩ := hf.pull_le hh hc
  suffices R.len ≤ (P.pull (up h) (sc L S c)).len by
    rwa [Probe.eq_of_len_le hl this]
  obtain ⟨x, hx⟩ := hg.cross h
  obtain ⟨s, hpos, hs⟩ := ((eventually_gt_atTop 0).and hf.lipschitz).exists
  let b := f x + s * x
  have hk := add_pos_of_pos_of_nonneg hpos hc.nonneg
  have hq : Span a (fun u => b - s * u) ((q L I S) a b s) := atom hpos
  have hq' : Span h (fun u => b - (s + k) * u) ((q L I S) h b (s + k)) := atom hk
  apply (sub_le_sub_iff_left ((q L I S) h b (s + k)).len).mp
  apply (Probe.len_sub_le_defect _ _).trans
  have he : ((q L I S) a b s).pull (up h) (sc L S c) = (q L I S) h b (s + k) := by
    rw [pull_sc_raise hh, pull_q hc hpos.le, q_floor hk.le hh]
  rw [← he]
  apply (Probe.defect_pull_le _ _ _ _).trans_eq
  rw [he, hq.defect hf,
    show ((q L I S) h b (s + k)).len - R.len = ((q L I S) h b (s + k)).cap (up h) - R.cap (up h) from
      (sub_sub_sub_cancel_right ..).symm,
    hq'.cap, hg.cap, ← map_sub,
    cost_base _ (hq'.radial (h := h)), cost_base _ (hg.radial (h := h)),
    ← integral_sub (integrable_base (L.μShape I S 1) (hq'.radial (h := h))) (integrable_base (L.μShape I S 1) (hg.radial (h := h)))]
  exact congrArg _ <| integral_congr _ fun _ => through hh hc.nonneg hg.anti hx hs rfl
end Span
def Rep (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop :=
  ∃ e, Span a e P ∧ ∀ r, 0 < r → clip a e r = f r
namespace Rep
lemma congr (hf : Rep a f P) (h : ∀ r, 0 < r → f r = g r) : Rep a g P := by
  obtain ⟨e, he, he'⟩ := hf
  exact ⟨e, he, fun r hr => (he' r hr).trans (h r hr)⟩
lemma atom (hs : 0 < s) : Rep a (line a b s) ((q L I S) a b s) :=
  ⟨_, .atom hs, fun _ _ => congrFun clip_atom _⟩
lemma sup (hf : Rep a f P) (hg : Rep a g R) :
    Rep a (f ⊔ g) (P ⊔ R) := by
  obtain ⟨_, he, he'⟩ := hf
  obtain ⟨_, hj, hj'⟩ := hg
  exact ⟨_, .hi he hj, fun r hr => by rw [clip_hi, Pi.sup_apply, Pi.sup_apply, he' r hr, hj' r hr]⟩
lemma inf (hf : Rep a f P) (hg : Rep a g R) :
    Rep a (f ⊓ g) (P ⊓ R) := by
  obtain ⟨_, he, he'⟩ := hf
  obtain ⟨_, hj, hj'⟩ := hg
  exact ⟨_, .lo he hj, fun r hr => by rw [clip_lo, Pi.inf_apply, Pi.inf_apply, he' r hr, hj' r hr]⟩
variable [Bose]
lemma defect (hf : Rep a f P) (hg : Rep a g R) :
    P.defect R = (Asymptotic.const (U B)) (cost (L.μShape I S 1) f g) := by
  obtain ⟨_, he, he'⟩ := hf
  obtain ⟨_, hj, hj'⟩ := hg
  rw [he.defect hj]
  exact congrArg _ <| cost_congr _ fun r hr => by rw [he' r hr, hj' r hr]
lemma le (hf : Rep a f P) (hg : Rep a g R) (h : ∀ r, 0 < r → f r ≤ g r) :
    P ≤ R := by
  rw [← Probe.defect_eq_zero, hf.defect hg, cost_of_le _ h, map_zero]
lemma res (hf : Rep a f P) (h : J ≤ I) : Rep a f (P.res J) := by
  obtain ⟨_, he, he'⟩ := hf
  exact ⟨_, he.res h, he'⟩
lemma shift (hf : Rep a f P) (t : ℝ) :
    Rep (a + t) (fun r => f r + t) (P.shift (up t)) := by
  obtain ⟨_, he, he'⟩ := hf
  exact ⟨_, he.shift t, fun r hr => by dsimp only; rw [← he' r hr]; exact max_add_add_right ..⟩
lemma pull (hf : Rep a f P) (hh : a ≤ h) (hc : Score L c k) :
    Rep h (bend h k f) (P.pull (up h) (sc L S c)) := by
  obtain ⟨_, he, he'⟩ := hf
  refine ⟨_, he.pull hh hc, fun r hr => ?_⟩
  rw [bend, ← he' r hr, clip, clip, ← max_sub_sub_right, ← max_assoc,
    max_eq_left ((sub_le_self _ (div_nonneg hc.nonneg hr.le)).trans hh), div_eq_mul_inv]
lemma raise (hf : Rep a f P) (hh : a ≤ h) :
    Rep h (fun r => max h (f r)) (P ⊔ Probe.tap (up h)) := by
  rw [← pull_one]
  exact (hf.pull hh score_one).congr (by intros; simp [bend])
end Rep
end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

-- OAI.NumberTheory.Beal.Profile.RasterInverse
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
lemma bend_line :
    bend b k (line a h s) = line b a k ⊔ line b h (s + k) := by
  funext r
  rw [Pi.sup_apply]
  dsimp only [line, bend]
  rw [← max_sub_sub_right, sub_sub, add_div]
  ac_rfl
lemma eventual_cost_bend (μ : Measure ℝ) [Spectrum μ]
    (hf : Radial a f) (hg : Radial a g) (hk : 0 ≤ k) :
    ∀ᶠ b in atBot, cost μ (bend b k f) (bend b k g) = cost μ f g := by
  obtain ⟨l, hl, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  filter_upwards [eventually_le_atBot (a - k / l)] with b hb
  refine cost_congr _ fun r hr => ?_
  dsimp only [bend]
  rcases lt_or_ge r l with h | h
  · obtain ⟨hf', hg'⟩ := he ⟨hr, h⟩
    rw [hf', hg', sub_self, sub_self]
  · have hd : k / r ≤ k / l := div_le_div_of_nonneg_left hk hl h
    rw [max_eq_right (hb.trans (sub_le_sub (hf.le hr) hd)),
      max_eq_right (hb.trans (sub_le_sub (hg.le hr) hd)), sub_sub_sub_cancel_right]
lemma exists_majorant (hf : Radial a f) (hs : 0 ≤ s) :
    ∃ h, ∀ r, 0 < r → f r ≤ line a h s r := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨l, hl, he⟩ := hf.lower
  refine ⟨M + s / l, fun r hr => ?_⟩
  rcases lt_or_ge r l with h | h
  · rw [he r hr h]
    exact le_max_left ..
  · exact le_max_of_le_right <| le_sub_iff_add_le.mpr
      (add_le_add (hM r hr) (div_le_div_of_nonneg_left hs hl h))
def Test (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S)
    (h s : ℝ) (c : B) (k b : ℝ) : Prop :=
  ∃ X,
    (q L I S) b a 0 ≤ X ∧
    X ≤ (q L I S) b a 0 ⊔ (q L I S) b h s ∧
    X ⊔ Probe.tap (up a) = P ∧
    Rep b (bend b k f) (X.pull (up b) (sc L S c))
structure Cert (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop where
  radial : Radial a f
  test : ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧
    ∀ᶠ b in atBot, Test a f P h s c k b
variable [Bose]
lemma gap (hb : b ≤ a) (hs : 0 < s) :
    ((q L I S) b a 0 ⊔ (q L I S) b h s).len - ((q L I S) b a 0).len = ((q L I S) a h s).cap (up a) := by
  rw [sup_comm, ← Probe.defect, ← q_floor hs.le hb, Probe.cap, ← Probe.defect]
  apply le_antisymm _ (Probe.defect_mono le_rfl (q_le_tap le_rfl hb le_rfl))
  rw [defect_q_tap hs hb]
  have ht : Tendsto (fun t => cost (L.μShape I S 1) (line b h s) (line b a t)) (𝓝[>] (0 : ℝ))
      (𝓝 (cost (L.μShape I S 1) (line b h s) (fun _ => a))) := by
    apply tendsto_cost _ (radial_line hs)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨(radial_line ht).measurable, fun _ _ => le_max_left ..⟩
    · intro r _
      apply Tendsto.max _ tendsto_const_nhds
      apply Tendsto.const_sub
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa [line, bend, hb] using
        tendsto_const_nhds (x := b) |>.max (((@tendsto_id ℝ (𝓝 0)).div_const r).const_sub a)
  apply le_const_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  exact le_trans (Probe.defect_mono le_rfl (q_mono le_rfl le_rfl ht.le))
    ((Rep.atom hs).defect (Rep.atom ht)).le
lemma gap_raise (hb : b ≤ a) (hs : 0 < s) :
    (((q L I S) b a 0 ⊔ (q L I S) b h s).pull (up a) (sc L S 1)).len -
      (((q L I S) b a 0).pull (up a) (sc L S 1)).len =
    ((q L I S) b a 0 ⊔ (q L I S) b h s).len - ((q L I S) b a 0).len := by
  rw [gap hb hs, Probe.pull_sup, pull_one, pull_one, q_floor le_rfl hb, q_floor hs.le hb,
    q_eq_tap le_rfl le_rfl, sup_eq_right.mpr (tap_le_q hs.le), Probe.cap]
lemma lower_pull (hc : Score L c k) (hk : 0 < k) :
    Rep b (bend b k (fun _ => a)) (((q L I S) b a 0).pull (up b) (sc L S c)) := by
  rw [pull_q hc le_rfl, zero_add]
  exact .atom hk
lemma upper_pull (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    Rep b (bend b k (line a h s)) (((q L I S) b a 0 ⊔ (q L I S) b h s).pull (up b) (sc L S c)) := by
  rw [Probe.pull_sup, pull_q hc hs.le, bend_line]
  exact (lower_pull hc hk).sup (.atom (add_pos hs hk))
lemma eventual_gap_pull (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    ∀ᶠ b in atBot,
    (((q L I S) b a 0 ⊔ (q L I S) b h s).pull (up b) (sc L S c)).len -
      (((q L I S) b a 0).pull (up b) (sc L S c)).len =
    ((q L I S) b a 0 ⊔ (q L I S) b h s).len - ((q L I S) b a 0).len := by
  filter_upwards [eventually_le_atBot a,
    eventual_cost_bend (L.μShape I S 1) (radial_line (a := a) (b := h) hs) (.const _) hk.le] with b hb he
  rw [← Probe.defect_of_ge (Probe.pull_mono _ le_sup_left),
    (upper_pull hs hc hk).defect (lower_pull hc hk), he, gap hb hs, cap_q hs]
lemma eventual_test_defect (hf : Radial a f) (hg : Radial a g)
    (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    ∀ᶠ b in atBot, ∀ {P R : L.Screen I S},
      Test a f P h s c k b → Test a g R h s c k b → P.defect R = (Asymptotic.const (U B)) (cost (L.μShape I S 1) f g) := by
  filter_upwards [eventually_le_atBot a,
    eventual_gap_pull (I := I) (S := S) (a := a) (h := h) hs hc hk,
    eventual_cost_bend (L.μShape I S 1) hf hg hk.le] with b hb he he'
  rintro P R ⟨X, xl, xu, rfl, xp⟩ ⟨Y, yl, yu, rfl, yp⟩
  rw [← pull_one, ← pull_one, Probe.defect_pull_interval _ _ _ (gap_raise hb hs) xl xu yl yu,
    ← Probe.defect_pull_interval _ _ _ he xl xu yl yu, xp.defect yp, he']
lemma Test.expand (hf : Test a f P h s c k b) (hc : Score L c k)
    {d : B} {j t h' : ℝ} (hd : Score L d j) (hh : h ≤ h') (ht : 0 < t) (hs : t ≤ s) :
    Test a f P h' t (c * d) (k + j) b := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X, xl, xu.trans (sup_le_sup le_rfl (q_mono hh ht.le hs)), xa, ?_⟩
  rw [← pull_sc_mul hc hd]
  exact (xp.pull le_rfl hd).congr fun _ => bend_bend le_rfl hd.nonneg
lemma Cert.common (hf : Cert a f P) (hg : Cert a g R) :
    ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧
      ∀ᶠ b in atBot, Test a f P h s c k b ∧ Test a g R h s c k b := by
  obtain ⟨h, s, c, k, hs, hc, hk, hf⟩ := hf.test
  obtain ⟨h', t, d, j, ht, hd, hj, hg⟩ := hg.test
  refine ⟨max h h', _, _, _, lt_min hs ht, hc.mul hd, add_pos hk hj, ?_⟩
  filter_upwards [hf, hg] with b hf hg
  refine ⟨hf.expand hc hd (le_max_left ..) (lt_min hs ht) (min_le_left ..), ?_⟩
  rw [mul_comm, add_comm]
  exact hg.expand hd hc (le_max_right ..) (lt_min hs ht) (min_le_right ..)
lemma Cert.defect (hf : Cert a f P) (hg : Cert a g R) :
    P.defect R = (Asymptotic.const (U B)) (cost (L.μShape I S 1) f g) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.common hg
  obtain ⟨b, ⟨hx, hy⟩, hd⟩ := (he.and
    (eventual_test_defect (h := h) (I := I) (S := S) hf.radial hg.radial hs hc hk)).exists
  exact hd hx hy
lemma Cert.sup (hf : Cert a f P) (hg : Cert a g R) : Cert a (f ⊔ g) (P ⊔ R) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.common hg
  refine ⟨hf.radial.sup hg.radial, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he]
  rintro b ⟨⟨X, xl, xu, xa, xp⟩, ⟨Y, _, yu, ya, yp⟩⟩
  refine ⟨X ⊔ Y, xl.trans le_sup_left, sup_le xu yu, ?_, ?_⟩
  · rw [← xa, ← ya]
    ac_rfl
  · rw [Probe.pull_sup, bend_sup]
    exact xp.sup yp
lemma exists_test (hf : Radial a f) (hh : ∀ r, 0 < r → f r ≤ line a h s r)
    (hs : 0 < s) (hc : Score L c k) (hk : 0 < k)
    (hrep : ∃ Y : L.Screen I S, Rep b (bend b k f) Y) :
    ∃ P : L.Screen I S, Test a f P h s c k b := by
  obtain ⟨Y, hy⟩ := hrep
  obtain ⟨X, xl, xu, xp⟩ := Probe.exists_pull_interval (sc L S c)
    ((q L I S) b a 0) ((q L I S) b a 0 ⊔ (q L I S) b h s) le_sup_left
    ((lower_pull hc hk).le hy (fun _ hr =>
      max_le_max_left _ (sub_le_sub_right (hf.le hr) _)))
    (hy.le (upper_pull hs hc hk) (fun r hr =>
      max_le_max_left _ (sub_le_sub_right (hh r hr) _)))
  exact ⟨_, X, xl, xu, rfl, xp.symm ▸ hy⟩
lemma Test.raise (hf : Test a f P h s c k b) (hs : 0 < s)
    {b' : ℝ} (hb : b ≤ b') (ha : b' ≤ a) :
    Test a f P h s c k b' := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X ⊔ Probe.tap (up b'), ?_, ?_, ?_, ?_⟩
  · rw [← q_floor le_rfl hb]
    exact sup_le_sup xl le_rfl
  · rw [← q_floor le_rfl hb, ← q_floor hs.le hb]
    exact sup_le
      (xu.trans (sup_le_sup le_sup_left le_sup_left))
      (le_sup_right.trans le_sup_right)
  · rw [sup_assoc, sup_eq_right.mpr (Probe.tap_mono (up_le ha)), xa]
  · rw [pull_sc_sup_tap le_rfl, pull_sc_raise hb]
    refine (xp.raise hb).congr fun r _ => ?_
    simp only [bend]
    rw [← max_assoc, max_eq_left hb]
lemma exists_cert (hf : Radial a f) (hk : 0 < k)
    (hrep : ∀ b, ∃ Y : L.Screen I S, Rep b (bend b k f) Y) :
    ∃ P : L.Screen I S, Cert a f P := by
  obtain ⟨c, hc⟩ := exists_score L hk
  obtain ⟨h, hh⟩ := exists_majorant hf zero_le_one
  obtain ⟨b, hb, huniq⟩ := ((eventually_le_atBot a).and
    (eventual_test_defect (h := h) (I := I) (S := S) hf hf one_pos hc hk)).exists
  obtain ⟨P, hp⟩ := exists_test hf hh one_pos hc hk (hrep b)
  refine ⟨P, hf, h, 1, c, k, one_pos, hc, hk, ?_⟩
  filter_upwards [eventually_le_atBot b] with b' hb'
  obtain ⟨R, hr⟩ := exists_test hf hh one_pos hc hk (hrep b')
  have hr' := hr.raise one_pos hb' hb
  have : P = R := le_antisymm (by simpa using huniq hp hr') (by simpa using huniq hr' hp)
  rwa [this]
lemma Cert.line (hs : 0 < s) : Cert a (G.line a h s) ((q L I S) a h s) := by
  obtain ⟨c, hc⟩ := exists_score L one_pos
  refine ⟨radial_line hs, h, s, c, 1, hs, hc, one_pos, ?_⟩
  filter_upwards [eventually_le_atBot a] with b hb
  refine ⟨_, le_sup_left, le_rfl, ?_, upper_pull hs hc one_pos⟩
  rw [sup_comm ((q L I S) b a 0), sup_assoc,
    sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl), q_floor hs.le hb]
lemma Cert.const : Cert a (fun _ => a) (Probe.tap (up a) : L.Screen I S) := by
  obtain ⟨c, hc⟩ := exists_score L one_pos
  refine ⟨.const _, a, 1, c, 1, one_pos, hc, one_pos, ?_⟩
  filter_upwards [eventually_le_atBot a] with b hb
  exact ⟨_, le_rfl, le_sup_left, sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl),
    lower_pull hc one_pos⟩
lemma Cert.res (hf : Cert a f P) (hj : J ≤ I) : Cert a f (P.res J) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨hf.radial, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he]
  rintro b ⟨X, xl, xu, xa, xp⟩
  refine ⟨X.res J, ?_, ?_, ?_, ?_⟩
  · rw [← res_q le_rfl hj]
    exact Probe.res_mono hj xl
  · rw [← res_q le_rfl hj, ← res_q hs.le hj, ← Probe.res_sup _ _ hj]
    exact Probe.res_mono hj xu
  · rw [← xa, Probe.res_sup _ _ hj, Probe.res_tap _ hj]
  · rw [← Probe.res_pull _ _ _ hj]
    exact xp.res hj
lemma Test.shift (hf : Test a f P h s c k b) (hs : 0 < s) (t : ℝ) :
    Test (a + t) (fun r => f r + t) (P.shift (up t)) (h + t) s c k (b + t) := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X.shift (up t), ?_, ?_, ?_, ?_⟩
  · rwa [← shift_q le_rfl, Probe.shift_le_shift_iff]
  · rwa [← shift_q le_rfl, ← shift_q hs.le, ← Probe.shift_sup, Probe.shift_le_shift_iff]
  · rw [← xa, up_add, Probe.shift_sup, Probe.shift_tap]
  · rw [up_add, ← Probe.shift_pull, bend_shift]
    exact xp.shift t
lemma Cert.shift (hf : Cert a f P) (t : ℝ) :
    Cert (a + t) (fun r => f r + t) (P.shift (up t)) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨hf.radial.shift t, h + t, s, c, k, hs, hc, hk, ?_⟩
  have ht : Tendsto (fun b => b - t) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually he] with b hb
  simpa only [sub_add_cancel] using hb.shift hs t
lemma Cert.pull (hf : Cert a f P)
    {a' : ℝ} (ha : a ≤ a') {d : B} (hd : Score L d t) :
    Cert a' (bend a' t f) (P.pull (up a') (sc L S d)) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨radial_bend hf.radial ha hd.nonneg, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he, eventually_le_atBot a']
  rintro b ⟨X, _, xu, xa, xp⟩ hb
  refine ⟨(q L I S) b a' 0 ⊔ X.pull (up b) (sc L S d), le_sup_left, ?_, ?_, ?_⟩
  · apply sup_le le_sup_left
    apply (Probe.pull_mono _ xu).trans
    rw [Probe.pull_sup, pull_q hd le_rfl, pull_q hd hs.le]
    exact sup_le_sup
      (q_mono ha le_rfl (le_add_of_nonneg_right hd.nonneg))
      (q_mono le_rfl hs.le (le_add_of_nonneg_right hd.nonneg))
  · rw [sup_comm ((q L I S) b a' 0), sup_assoc,
      sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl),
      ← xa, pull_sc_sup_tap ha, ← pull_sc_raise hb]
  · rw [Probe.pull_sup, pull_sc_mul hd hc, mul_comm d c, ← pull_sc_mul hc hd]
    refine ((lower_pull hc hk).sup (xp.pull le_rfl hd)).congr fun r hr => ?_
    rw [Pi.sup_apply, bend_bend le_rfl hd.nonneg hr, add_comm k t]
    simp only [bend, add_div]
    rw [← max_sub_sub_right, sub_sub]
    ac_rfl
end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

-- OAI.NumberTheory.Beal.Profile.RasterDensity
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
section
variable (μ : Measure ℝ) [Spectrum μ] {ε : ℝ}
lemma approx_of_countable (hf : Radial a f) (p : (ℝ → ℝ) → Prop)
    (hsup : ∀ {g h}, Radial a g → Radial a h → p g → p h → p (g ⊔ h))
    {α : Type*} [Countable α] [Nonempty α] (g : α → ℝ → ℝ)
    (hg : ∀ i, Radial a (g i) ∧ p (g i))
    (h : ∀ r, 0 < r → ∀ t, a < t → t < f r → ∃ i, t ≤ g i r)
    (hε : 0 < ε) :
    ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε := by
  obtain ⟨e, he⟩ := exists_surjective_nat α
  let j := Nat.rec (motive := fun _ => ℝ → ℝ) (g (e 0)) (fun n j => j ⊔ g (e (n + 1)))
  have hj (n : ℕ) : Radial a (j n) ∧ p (j n) := by
    induction n with
    | zero => exact hg _
    | succ n ih =>
      obtain ⟨g₁, g₂⟩ := hg (e (n + 1))
      exact ⟨ih.1.sup g₁, hsup ih.1 g₁ ih.2 g₂⟩
  have hm : Monotone j := monotone_nat_of_le_succ fun _ => le_sup_left
  have he' (n) : g (e n) ≤ j n := by cases n; exact le_rfl; exact le_sup_right
  have ht : Tendsto (fun n => cost μ f (j n)) atTop (𝓝 0) := by
    rw [← cost_self μ f]
    refine tendsto_cost μ hf
      (Eventually.of_forall fun n => ⟨(hj n).1.measurable, fun _ hr => (hj n).1.le hr⟩)
      (fun r hr => ?_)
    rw [sub_self, max_self, tendsto_order]
    refine ⟨fun _ ht => Eventually.of_forall fun _ => ht.trans_le (le_max_right ..),
      fun δ hδ => ?_⟩
    obtain ⟨t, ht, ht'⟩ := exists_between (sub_lt_self (f r) hδ)
    have hx : ∀ᶠ n in atTop, t ≤ j n r := by
      rcases le_or_gt t a with h | ha
      · exact Eventually.of_forall fun n => h.trans ((hj n).1.le hr)
      · obtain ⟨i, hi⟩ := h r hr t ha ht'
        obtain ⟨m, rfl⟩ := he i
        exact (eventually_ge_atTop m).mono fun n hn => hi.trans (((he' m).trans (hm hn)) r)
    exact hx.mono fun _ hn => max_lt (sub_lt_comm.mpr (ht.trans_le hn)) hδ
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  exact ⟨_, (hj n).1, (hj n).2, hn⟩
lemma approx_of_local (hf : Radial a f) (p : (ℝ → ℝ) → Prop)
    (hc : p (fun _ => a))
    (hsup : ∀ {g h}, Radial a g → Radial a h → p g → p h → p (g ⊔ h))
    (h : ∀ r, 0 < r → ∀ t, a < t → t < f r →
      ∃ g, Radial a g ∧ p g ∧ ∀ᶠ x in 𝓝 r, t ≤ g x)
    (hε : 0 < ε) :
    ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε := by
  let s := {x : ℝ × ℝ | 0 < x.1 ∧ a < x.2 ∧ x.2 < f x.1}
  let V (g : {g // Radial a g ∧ p g}) :=
    interior {x : ℝ × ℝ | x.2 ≤ g.val x.1}
  have : Nonempty {g // Radial a g ∧ p g} := ⟨_, .const _, hc⟩
  have hcov : s ⊆ ⋃ g, V g := by
    rintro x ⟨hr, ha, hf⟩
    obtain ⟨t, ht, ht'⟩ := exists_between hf
    obtain ⟨g, hg, hp, ht'⟩ := h _ hr t (ha.trans ht) ht'
    refine mem_iUnion.mpr ⟨⟨g, hg, hp⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [continuousAt_fst.tendsto.eventually ht',
      continuousAt_snd.tendsto.eventually (ge_mem_nhds ht)] with y h k
    exact k.trans h
  obtain ⟨g, hg⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    V (fun _ => isOpen_interior) hcov
  refine approx_of_countable μ hf p hsup (fun n => (g n).val) (fun n => (g n).property) ?_ hε
  intro r hr t ha ht
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hg (show (r, t) ∈ s from ⟨hr, ha, ht⟩))
  have hx := interior_subset hn
  exact ⟨n, hx⟩
lemma exists_lsc (hf : Radial a f) (hε : 0 < ε) :
    ∃ g, Radial a g ∧ LowerSemicontinuous g ∧
      (∀ r, 0 < r → f r ≤ g r) ∧ cost μ g f ≤ ε := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨d, hd, he⟩ := hf.lower
  obtain ⟨l, hl, hl'⟩ := exists_between hd
  let ρ := μ.restrict (Ioi l)
  have : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono Ioi_subset_Ici_self).trans_lt (Spectrum.tail _ hl)).ne
  have int (j) (hj : Radial a j) : Integrable j ρ := by
    simpa only [Pi.add_def, sub_add_cancel] using
      ((integrable_base μ hj).mono_measure (show ρ ≤ μ from Measure.restrict_le_self)).add
        (integrable_const a)
  obtain ⟨F, hF, hFl, hFi, hFt, hFε⟩ :=
    exists_lt_lowerSemicontinuous_integral_lt f (int _ hf) hε
  let g (r : ℝ) := if l < r then (min (F r) (M : EReal)).toReal else a
  have hbot (r) : ⊥ < F r := (EReal.bot_lt_coe _).trans (hF r)
  have ge {r} (hr : l < r) : (g r : EReal) = min (F r) M := by
    rw [show g r = _ from ite_eq_left hr]
    exact EReal.coe_toReal
      ((min_le_right ..).trans_lt (EReal.coe_lt_top _)).ne
      (lt_min (hbot _) (EReal.bot_lt_coe _)).ne'
  have hgf (r : ℝ) (hr : 0 < r) : f r ≤ g r := by
    by_cases h : l < r
    · rw [← EReal.coe_le_coe_iff, ge h]
      exact le_min (hF r).le (EReal.coe_le_coe_iff.mpr (hM r hr))
    · exact le_of_eq ((he r hr ((not_lt.mp h).trans_lt hl')).trans (ite_eq_right h).symm)
  have ga (r) : a ≤ g r := by
    by_cases h : l < r
    · exact (hf.le (hl.trans h)).trans (hgf _ (hl.trans h))
    · exact (show g r = a from ite_eq_right h).ge
  have hgl : LowerSemicontinuous g := by
    intro r t ht
    change t < g r at ht
    by_cases h : l < r
    · rw [← EReal.coe_lt_coe_iff, ge h, lt_min_iff] at ht
      filter_upwards [hFl r _ ht.1, lt_mem_nhds h] with x hx kx
      change t < g x
      rw [← EReal.coe_lt_coe_iff, ge kx]
      exact lt_min hx ht.2
    · rw [show g r = a from ite_eq_right h] at ht
      exact Eventually.of_forall fun x => ht.trans_le (ga x)
  have hg : Radial a g := by
    refine ⟨hgl.measurable, fun r _ => ga r, ⟨M, ?_⟩, ?_⟩
    · intro r hr
      by_cases h : l < r
      · rw [← EReal.coe_le_coe_iff, ge h]
        exact min_le_right ..
      · rw [show g r = a from ite_eq_right h]
        exact (hf.le hr).trans (hM _ hr)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hl)]
      exact fun r hr => ite_eq_right (not_lt.mpr hr)
  refine ⟨g, hg, hgl, hgf, ?_⟩
  rw [cost_of_ge μ hgf, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ioi l)]
  · rw [integral_sub (int _ hg) (int _ hf), sub_le_iff_le_add']
    apply le_trans _ hFε.le
    apply integral_mono_ae (int _ hg) hFi
    filter_upwards [hFt, ae_restrict_mem measurableSet_Ioi] with r hr h
    change g r ≤ (F r).toReal
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hr.ne (hbot r).ne', ge h]
    exact min_le_left ..
  · refine Spectrum.positive.mono fun r hr hlo => ?_
    rw [show g r = a from ite_eq_right hlo, he r hr ((not_lt.mp hlo).trans_lt hl'), sub_self]
end
lemma radial_tent (hs : 0 < s) : Radial a (line a b s ⊓ line a h (-s)) := by
  apply (radial_line hs).of_le
  · simp only [Pi.inf_def, line, bend]
    fun_prop
  · exact fun _ _ => le_min (le_max_left ..) (le_max_left ..)
  · exact fun _ _ => min_le_left ..
variable [Bose]
lemma cert_tent (hs : 0 < s) :
    ∃ P : L.Screen I S, Cert a (line a b s ⊓ line a h (-s)) P := by
  obtain ⟨k, hk⟩ := exists_gt s
  have hk' := hs.trans hk
  refine exists_cert ?_ hk' ?_
  · exact radial_tent hs
  · intro d
    have be : ∀ f g, bend d k (f ⊓ g) = bend d k f ⊓ bend d k g := by
      intro f g; funext r
      simp only [bend, Pi.inf_apply]
      rw [← min_sub_sub_right, sup_inf_left]
    rw [be, bend_line, bend_line]
    exact ⟨_, ((Rep.atom hk').sup (.atom (add_pos hs hk'))).inf
      ((Rep.atom hk').sup (.atom (show 0 < -s + k by linarith)))⟩
omit [Bose] in
lemma local_tent (hf : Radial a f) (hf' : LowerSemicontinuous f)
    {r : ℝ} (hr : 0 < r) (ha : a < t) (ht : t < f r) :
    ∃ j, (∃ b h s, 0 < s ∧ j = line a b s ⊓ line a h (-s)) ∧
      (∀ x, 0 < x → j x ≤ f x) ∧
      ∀ᶠ x in 𝓝 r, t ≤ j x := by
  obtain ⟨h, hh, hh'⟩ := exists_between ht
  have hi := tendsto_inv₀ (inv_ne_zero hr.ne')
  rw [inv_inv] at hi
  obtain ⟨δ, hd, hf'⟩ := Metric.eventually_nhds_iff.mp (hi.eventually (hf' r _ hh'))
  let s := (h - a) / δ
  have hs : 0 < s := div_pos (sub_pos.mpr (ha.trans hh)) hd
  let j (x : ℝ) := max a (h - s * |x⁻¹ - r⁻¹|)
  refine ⟨j, ?_, ?_, ?_⟩
  · have he : j = line a (h + s * r⁻¹) s ⊓ line a (h - s * r⁻¹) (-s) := by
      funext x
      simp only [j, line, bend, Pi.inf_apply]
      rw [← sup_inf_left, abs_eq_max_neg, mul_max_of_nonneg _ _ hs.le,
        ← min_sub_sub_left, div_eq_mul_inv, div_eq_mul_inv]
      ring_nf
    exact ⟨_, _, _, hs, he⟩
  · intro x hx
    refine max_le (hf.le hx) ?_
    rcases lt_or_ge |x⁻¹ - r⁻¹| δ with hd' | hd'
    · have hhx : h < f x := by
        simpa using hf' (y := x⁻¹) (by rwa [Real.dist_eq])
      exact (sub_le_self _ (mul_nonneg hs.le (abs_nonneg _))).trans hhx.le
    · have he : s * δ = h - a := div_mul_cancel₀ _ hd.ne'
      exact (sub_le_comm.mpr (he.ge.trans (mul_le_mul_of_nonneg_left hd' hs.le))).trans (hf.le hx)
  · have hj : ContinuousAt j r := by unfold j; fun_prop (disch := exact hr.ne')
    have ht : t < j r := by simp [j, hh]
    exact hj.tendsto.eventually (le_mem_nhds ht)
lemma cert_dense (hf : Radial a f) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, (∃ P : L.Screen I S, Cert a j P) ∧
      cost (L.μShape I S 1) f j ≤ ε ∧ cost (L.μShape I S 1) j f ≤ ε := by
  obtain ⟨g, hg, hg', hgf, hgε⟩ := exists_lsc (L.μShape I S 1) hf hε
  let p j := (∃ P : L.Screen I S, Cert a j P) ∧ ∀ r, 0 < r → j r ≤ g r
  have hp : ∃ j, Radial a j ∧ p j ∧ cost (L.μShape I S 1) f j ≤ ε := by
    refine approx_of_local _ hf p ⟨⟨_, .const⟩, fun _ hr => hg.le hr⟩ ?_ ?_ hε
    · rintro _ _ _ _ ⟨⟨_, c⟩, h⟩ ⟨⟨_, d⟩, k⟩
      exact ⟨⟨_, c.sup d⟩, fun _ hr => max_le (h _ hr) (k _ hr)⟩
    · intro r hr t ha ht
      obtain ⟨_, ⟨_, _, _, hs, rfl⟩, h, k⟩ :=
        local_tent hg hg' hr ha (ht.trans_le (hgf _ hr))
      exact ⟨_, radial_tent hs, ⟨cert_tent hs, h⟩, k⟩
  obtain ⟨j, hj, ⟨c, h⟩, k⟩ := hp
  refine ⟨_, c, k, (cost_triangle (L.μShape I S 1) hj hg hf).trans ?_⟩
  rwa [cost_of_le _ h, zero_add]
end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

-- OAI.NumberTheory.Beal.Profile.RasterComplete
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
structure Completion (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop where
  radial : Radial a f
  step (ε : ℝ) (hε : 0 < ε) :
    ∃ g R, Cert a g R ∧ cost (L.μShape I S 1) f g ≤ ε ∧ cost (L.μShape I S 1) g f ≤ ε ∧ R.Close P ((Asymptotic.const (U B)) ε)
variable [Bose]
namespace Completion
omit [Bose] in
lemma of_cert (hf : Cert a f P) : Completion a f P := by
  refine ⟨hf.radial, fun ε hε => ⟨_, _, hf, ?_⟩⟩
  simp [Probe.Close, hε.le]
lemma ex (hf : Radial a f) : ∃ P : L.Screen I S, Completion a f P := by
  obtain ⟨δ, hδ, hδt⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex (n : ℕ) : ∃ g, ∃ R : L.Screen I S,
      Cert a g R ∧ cost (L.μShape I S 1) f g ≤ δ n ∧ cost (L.μShape I S 1) g f ≤ δ n := by
    obtain ⟨g, ⟨R, c⟩, h⟩ := cert_dense (L := L) (I := I) (S := S) hf (hδt.1 n)
    exact ⟨_, _, c, h⟩
  choose g R hc hfε hgε using hex
  have hcauchy (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N, (R m).defect (R n) ≤ (Asymptotic.const (U B)) ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hδt.2.eventually (ge_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [(hc m).defect (hc n), Asymptotic.const_le]
    exact (cost_triangle (L.μShape I S 1) (hc m).radial hf (hc n).radial).trans
      (add_halves ε ▸ add_le_add ((hgε m).trans (hN m hm)) ((hfε n).trans (hN n hn)))
  obtain ⟨P, hp⟩ := Probe.exists_limit ⟨_, tendsto_prec⟩ R hcauchy
  refine ⟨P, hf, fun ε hε => ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((hδt.2.eventually (ge_mem_nhds hε)).and (hp ε hε)).exists
  exact ⟨_, _, hc n, (hfε n).trans hn, (hgε n).trans hn, hn'⟩
lemma defect (hf : Completion a f P) (hg : Completion a g R) :
    P.defect R = (Asymptotic.const (U B)) (cost (L.μShape I S 1) f g) := by
  apply Asymptotic.eq_of_forall_abs_sub_le_const
  intro ε hε
  let d := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have he : d + d + d + d = ε := by dsimp [d]; ring
  obtain ⟨f', P', cf, ff, ff', pf, pf'⟩ := hf.step d hd
  obtain ⟨g', R', cg, gg, gg', pg, pg'⟩ := hg.step d hd
  have pc {p r p' r' : L.Screen I S} (h₁ : p.defect p' ≤ (Asymptotic.const (U B)) d) (h₂ : r'.defect r ≤ (Asymptotic.const (U B)) d) :
      p.defect r ≤ (Asymptotic.const (U B)) d + (p'.defect r' + (Asymptotic.const (U B)) d) :=
    (Probe.defect_triangle _ _ _).trans (add_le_add h₁
      ((Probe.defect_triangle _ _ _).trans (add_le_add le_rfl h₂)))
  have cc {x y x' y' : ℝ → ℝ} (hx : Radial a x) (hy : Radial a y)
      (hx' : Radial a x') (hy' : Radial a y')
      (h₁ : cost (L.μShape I S 1) x x' ≤ d) (h₂ : cost (L.μShape I S 1) y' y ≤ d) :
      (Asymptotic.const (U B)) (cost (L.μShape I S 1) x y) ≤ (Asymptotic.const (U B)) d + ((Asymptotic.const (U B)) (cost (L.μShape I S 1) x' y') + (Asymptotic.const (U B)) d) := by
    rw [← map_add, ← map_add, Asymptotic.const_le]
    exact (cost_triangle (L.μShape I S 1) hx hx' hy).trans (add_le_add h₁
      ((cost_triangle (L.μShape I S 1) hx' hy' hy).trans (add_le_add le_rfl h₂)))
  rw [← he, map_add, map_add, map_add, abs_le]
  have hm := cf.defect cg
  constructor
  · rw [neg_le, neg_sub, sub_le_iff_le_add]
    apply (cc hf.radial hg.radial cf.radial cg.radial ff gg').trans
    rw [← hm]
    exact (add_le_add le_rfl (add_le_add (pc pf pg') le_rfl)).trans_eq (by abel)
  · rw [sub_le_iff_le_add]
    apply (pc pf' pg).trans
    rw [hm]
    exact (add_le_add le_rfl (add_le_add
      (cc cf.radial cg.radial hf.radial hg.radial ff' gg) le_rfl)).trans_eq (by abel)
lemma uniq (hf : Completion a f P) (hg : Completion a f R) : P = R :=
  le_antisymm (by simpa using hf.defect hg) (by simpa using hg.defect hf)
lemma res (hf : Completion a f P) (h : J ≤ I) : Completion a f (P.res J) := by
  refine ⟨hf.radial, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.res h,
    (cost_mono_measure _ hf.radial cg.radial (μShape_mono h)).trans h₁,
    (cost_mono_measure _ cg.radial hf.radial (μShape_mono h)).trans h₂,
    (Probe.defect_res_le _ _ h).trans h₃,
    (Probe.defect_res_le _ _ h).trans h₄⟩
lemma pull (hf : Completion a f P) (hh : a ≤ h) (hc : Score L c k) :
    Completion h (bend h k f) (P.pull (up h) (sc L S c)) := by
  refine ⟨radial_bend hf.radial hh hc.nonneg, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.pull hh hc,
    (cost_bend_le _ hf.radial cg.radial hh hc.nonneg).trans h₁,
    (cost_bend_le _ cg.radial hf.radial hh hc.nonneg).trans h₂,
    (Probe.defect_pull_le _ _ _ _).trans h₃,
    (Probe.defect_pull_le _ _ _ _).trans h₄⟩
lemma shift (hf : Completion a f P) (t : ℝ) :
    Completion (a + t) (fun r => f r + t) (P.shift (up t)) := by
  refine ⟨hf.radial.shift _, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃⟩ := hf.step ε hε
  refine ⟨_, _, cg.shift t, ?_, ?_, ?_⟩
  · rwa [cost_shift]
  · rwa [cost_shift]
  · simpa only [Probe.Close, Probe.defect_shift]
end Completion
end OAI.NumberTheory.Beal.LocalModel.G
namespace OAI.NumberTheory.Beal.LocalModel
open G Cone Profile ProbeCalculus MeasureTheory Filter Set
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} [Bose]
lemma raster_laws (L : LocalModel B p) : L.RasterLaws L.raster := by
  have key (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
      ∃ P : L.Screen I S, Radial a f → Completion a f P := by
    by_cases hf : Radial a f
    · obtain ⟨P, hp⟩ := Completion.ex (L := L) (I := I) (S := S) hf
      exact ⟨P, fun _ => hp⟩
    · exact ⟨Probe.tap (up a), fun h => (hf h).elim⟩
  choose W hW using key
  have un {I : Sector} {S : Shape} {a f} {P : L.Screen I S} (c : Completion a f P) :
      W I S a f = P :=
    (hW _ _ _ _ c.radial).uniq c
  exact L.raster_choice ⟨W, {
    const := un (.of_cert .const)
    hinge hs := un (.of_cert (.line hs))
    defect hf hg := (hW _ _ _ _ hf).defect (hW _ _ _ _ hg)
    tilt hf hh _ _ hc hk := (un ((hW _ _ _ _ hf).pull hh ⟨hc, hk⟩)).symm
    res hf h := (un ((hW _ _ _ _ hf).res h)).symm
    shift hf t := (un ((hW _ _ _ _ hf).shift t)).symm
  }⟩
end OAI.NumberTheory.Beal.LocalModel
end
end
end

-- OAI.NumberTheory.Beal.Profile.RasterLaws
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
open G
abbrev layer (L : LocalModel B p) (D : Cut) (S : Shape) (a : ℝ) (f : ℝ → ℝ) : L.Screen D.I S :=
  (L.raster D.J S a f).focus D.I (up a)
variable {a b k s t : ℝ} {f g : ℝ → ℝ} {c : B} {D : Cut}
variable [Bose]
lemma raster_const : (L.raster I S) a (fun _ => a) = Probe.tap (up a) :=
  L.raster_laws.const
lemma raster_line (hs : 0 < s) : (L.raster I S) a (line a b s) = q L I S a b s :=
  L.raster_laws.hinge hs
lemma raster_defect (hf : Radial a f) (hg : Radial a g) :
    ((L.raster I S) a f).defect ((L.raster I S) a g) = Asymptotic.const (U B) (cost (L.μShape I S 1) f g) :=
  L.raster_laws.defect hf hg
lemma raster_pull (hf : Radial a f) (hab : a ≤ b) (hc : Score L c k) :
    ((L.raster I S) a f).pull (up b) (sc L S c) = (L.raster I S) b (bend b k f) :=
  L.raster_laws.tilt hf hab hc.mem hc.av
lemma raster_raise (hf : Radial a f) (hab : a ≤ b) :
    (L.raster I S) a f ⊔ Probe.tap (up b) = (L.raster I S) b (fun r => max b (f r)) := by
  rw [← pull_one, raster_pull hf hab score_one]
  unfold bend
  simp
lemma raster_mono_ae (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂(L.μShape I S 1), f r ≤ g r) :
    (L.raster I S) a f ≤ (L.raster I S) b g := by
  apply (le_sup_left (b := Probe.tap (up b))).trans
  rw [raster_raise hf hab, ← Probe.defect_eq_zero, raster_defect (hf.raise hab) hg,
    Asymptotic.const_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [h, Spectrum.positive] with r h hr
  exact max_eq_right (sub_nonpos.mpr (max_le (hg.le hr) h))
omit [Bose] in
lemma floor_le (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    a ≤ b := by
  obtain ⟨r, e, hr⟩ := (hg.near.and self_mem_nhdsWithin).exists
  exact (hf.le hr).trans ((h r hr).trans_eq e)
lemma raster_mono (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    (L.raster I S) a f ≤ (L.raster I S) b g :=
  raster_mono_ae hf hg (floor_le hf hg h) (Spectrum.positive.mono h)
lemma raster_congr (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r = g r) :
    (L.raster I S) a f = (L.raster I S) b g :=
  le_antisymm (raster_mono hf hg fun _ hr => (h _ hr).le)
    (raster_mono hg hf fun _ hr => (h _ hr).ge)
lemma tap_le_raster (hf : Radial a f) : Probe.tap (up a) ≤ (L.raster I S) a f := by
  rw [← raster_const]
  exact raster_mono (.const _) hf (fun _ hr => hf.le hr)
lemma raster_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ b) :
    (L.raster I S) a f ≤ Probe.tap (up b) := by
  rw [← raster_const]
  exact raster_mono hf (.const _) h
lemma raster_cap' (hf : Radial a f) :
    ((L.raster I S) a f).cap (up a) = Asymptotic.const (U B) (cost (L.μShape I S 1) f (fun _ => a)) := by
  rw [← Probe.defect_tap_right (tap_le_raster hf), ← raster_const, raster_defect hf (.const _)]
lemma raster_cap (hf : Radial a f) :
    ((L.raster I S) a f).cap (up a) = Asymptotic.const (U B) (∫ r, f r - a ∂(L.μShape I S 1)) := by
  rw [raster_cap' hf, cost_base (L.μShape I S 1) hf]
lemma raster_sup (hf : Radial a f) (hg : Radial a g) :
    (L.raster I S) a f ⊔ (L.raster I S) a g = (L.raster I S) a (f ⊔ g) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  apply Probe.eq_of_len (sup_le
    (raster_mono hf hs fun _ _ => le_max_left ..)
    (raster_mono hg hs fun _ _ => le_max_right ..))
  apply sub_left_inj (a := ((L.raster I S) a g).len) |>.mp
  rw [← Probe.defect, raster_defect hf hg, cost_eq_sub (L.μShape I S 1) hf hg,
    map_sub, ← raster_cap' hs, ← raster_cap' hg, Probe.cap, Probe.cap, sub_sub_sub_cancel_right]
lemma raster_inf (hf : Radial a f) (hg : Radial a g) :
    (L.raster I S) a f ⊓ (L.raster I S) a g = (L.raster I S) a (f ⊓ g) := by
  have hs : Radial a (f ⊓ g) := hf.inf hg
  have hl : (L.raster I S) a (f ⊓ g) ≤ (L.raster I S) a f := raster_mono hs hf fun _ _ => min_le_left ..
  symm
  apply Probe.eq_of_len (le_inf hl (raster_mono hs hg fun _ _ => min_le_right ..))
  apply (sub_right_inj (a := ((L.raster I S) a f).len)).mp
  rw [← Probe.defect_of_ge hl, ← Probe.defect_eq_sub_inf, raster_defect hf hs, raster_defect hf hg]
  exact congrArg _ <| cost_congr _ fun _ _ => by
    rw [Pi.inf_apply, ← max_sub_sub_left, sub_self]
    rw [max_comm 0 _, max_assoc, max_self]
lemma layer_const : (L.layer D S) a (fun _ => a) = Probe.tap (up a) := by
  rw [layer, raster_const, Probe.focus_tap _ D.le]
lemma layer_shift (hf : Radial a f) (t : ℝ) :
    ((L.layer D S) a f).shift (up t) = (L.layer D S) (a + t) (fun r => f r + t) := by
  rw [layer, Probe.shift_focus _ _ _ D.le, L.raster_laws.shift hf, ← up_add]
lemma layer_raise (hf : Radial a f) (hab : a ≤ b) :
    (L.layer D S) a f ⊔ Probe.tap (up b) = (L.layer D S) b (fun r => max b (f r)) := by
  rw [layer, Probe.focus_raise _ D.le (up_le hab), raster_raise hf hab]
lemma layer_mono (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    (L.layer D S) a f ≤ (L.layer D S) b g := by
  have hab := floor_le hf hg h
  apply (le_sup_left (b := Probe.tap (up b))).trans
  rw [layer_raise hf hab]
  exact Probe.focus_mono D.le (raster_mono (hf.raise hab) hg fun r hr => max_le (hg.le hr) (h r hr))
lemma layer_sup (hf : Radial a f) (hg : Radial a g) :
    (L.layer D S) a f ⊔ (L.layer D S) a g = (L.layer D S) a (f ⊔ g) := by
  unfold layer
  rw [← Probe.focus_sup _ _ _ D.le, raster_sup hf hg]
lemma layer_defect (hf : Radial a f) (hg : Radial a g) :
    ((L.layer D S) a f).defect ((L.layer D S) a g) = Asymptotic.const (U B) (cost (L.μShape D.J S 1) f g) := by
  unfold layer
  rw [Probe.defect_focus _ _ _ D.le, raster_defect hf hg]
lemma layer_pull (hf : Radial a f) (hab : a ≤ b) (hc : Score L c k) :
    ((L.layer D S) a f).pull (up b) (sc L S c) = (L.layer D S) b (bend b k f) := by
  unfold layer
  rw [pull_sc_raise hab, Probe.pull_focus _ _ _ D.le, Probe.focus_raise _ D.le (up_le hab),
    ← pull_sc_raise hab, raster_pull hf hab hc]
end OAI.NumberTheory.Beal.LocalModel
end
end
end
