import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart07
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Erdos.Oai14Beal.ProfilePart02
import Conjectures.Erdos.Oai14Beal.Projection

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Profile/Energy.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open Cone

def EnergyLe (I J K : Sector) (f g h : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, ∀ r₁ r₂ r : ℝ,
    0 ≤ r₁ → 0 ≤ r₂ → 0 < r → r₁ + r₂ = r → r₁ * x + r₂ * y = r * z →
      r * h r ≤ r₁ * f r₁ + r₂ * g r₂

variable {I J K : Sector} {f g h f' g' h' : ℝ → ℝ}

lemma EnergyLe.swap (e : EnergyLe I J K f g h) : EnergyLe J I K g f h := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  rw [add_comm]
  exact e y hy x hx z hz _ _ _ h₂ h₁ hr ((add_comm ..).trans hadd) ((add_comm ..).trans hs)

lemma weight_mono {r : ℝ} (hr : 0 ≤ r) (h : ∀ r, 0 < r → f r ≤ g r) : r * f r ≤ r * g r := by
  rcases hr.eq_or_lt with rfl|hr
  · simp
  · exact mul_le_mul_of_nonneg_left (h r hr) hr.le

lemma EnergyLe.mono (e : EnergyLe I J K f g h)
    (hf : ∀ r, 0 < r → f r ≤ f' r) (hg : ∀ r, 0 < r → g r ≤ g' r)
    (hh : ∀ r, 0 < r → h' r ≤ h r) : EnergyLe I J K f' g' h' := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  exact (weight_mono hr.le hh).trans ((e x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs).trans
    (add_le_add (weight_mono h₁ hf) (weight_mono h₂ hg)))

lemma EnergyLe.sector {I' J' K' : Sector} (e : EnergyLe I J K f g h)
    (hI : I' ≤ I) (hJ : J' ≤ J) (hK : K' ≤ K) : EnergyLe I' J' K' f g h :=
  fun x hx y hy z hz => e x (hI hx) y (hJ hy) z (hK hz)

lemma EnergyLe.const (t : ℝ) : EnergyLe I J K (fun _ => t) (fun _ => t) (fun _ => t) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hadd _
  rw [← add_mul, hadd]

lemma EnergyLe.add (e : EnergyLe I J K f g h) (e' : EnergyLe I J K f' g' h') :
    EnergyLe I J K (fun r => f r + f' r) (fun r => g r + g' r) (fun r => h r + h' r) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  rw [mul_add, mul_add, mul_add, add_add_add_comm]
  exact add_le_add (e x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs)
    (e' x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs)

lemma EnergyLe.dilate (e : EnergyLe I J K f g h) {t : ℝ} (ht : 0 < t) :
    EnergyLe I J K (fun r => f (t * r)) (fun r => g (t * r)) (fun r => h (t * r)) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply e x hx y hy z hz _ _ _ (mul_nonneg ht.le h₁) (mul_nonneg ht.le h₂) (mul_pos ht hr)
  · rw [← mul_add, hadd]
  · rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add, hs]

end OAI.NumberTheory.Beal.Profile

end
end
end

/- OAI/NumberTheory/Beal/Profile/Definitions.lean -/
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

/- OAI/NumberTheory/Beal/Profile/Rules.lean -/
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

instance instNumberTheoryBealProfileRulesProfileslaws : OAI.fieldType (@Profiles.laws) := @Profiles.laws

end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Profile/Hinge.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] [Bose]

variable {I : Sector} {t s : ℝ}

lemma realizes_hinge (hs : 0 < s)
    {u : Z.I → Z.B} (hu : ∀ᶠ i in Z.u, (Z.lab i).av (u i) = Real.exp (-(s / Z.b i)))
    {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}
    {x : ∀ j, X j → Z.B}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j) ∧ ∀ z, x j z ∈ (Z.lab j.1).S j.2) :
    ((Z.win I .id 0 (fun r => max 0 (t - s / r))).read (fun j z => Z.red j (x j z))
        : Read Z.series A).Realizes
      (fun j => (Leg.power (Z.series.lab j) (fun z => u j.1 * x j z)).atSite (up t)) := by
  rw [win_hinge hs]
  rw [← Read.pack_read
    (A := fun i k => A (i, k))
    (f := fun i k z => Z.red (i, k) (x (i, k) z))]
  · simp only [up_zero]
    refine Read.realizes_pack
      (b := fun i k => (Leg.power ((Z.lab i).series.lab k)
        (fun z => u i * x (i, k) z)).atSite (up t)) ?_
    filter_upwards [hu, Z.eventually_iff.mp hx] with i hu hx
    exact (Z.lab i).bose.realizes_read_ask hx hu (div_pos hs (Z.b_pos i)).le
  · filter_upwards [Z.eventually_iff.mp hx] with i hx
    filter_upwards [hx] with k hx
    intro z z' h
    exact congrArg _ (hx.1 h)

end OAI.NumberTheory.Beal.ScaledModel

end
end
end

/- OAI/NumberTheory/Beal/Profile/Laws.lean -/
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

@[simp] lemma Shape.card_id : Nat.card Shape.id.D = 1 := by
  change Nat.card Unit = 1
  simp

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

/- OAI/NumberTheory/Beal/Profile/RasterLaws.lean -/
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

/- OAI/NumberTheory/Beal/Profile/ProductTransfer.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {c : B} {f g : ℝ → ℝ}
variable [Bose]

namespace H

def transferred (k : ℝ) (f g : ℝ → ℝ) (r : ℝ) :=
  min (f r) (g r + k / r)

omit [Bose] in
lemma radial_transferred (hk : 0 ≤ k) (hf : Radial a f) (hg : Radial a g) :
    Radial a (transferred k f g) :=
  hf.of_le (hf.measurable.min (hg.measurable.add (measurable_const.div measurable_id')))
    (fun _ hr => le_min (hf.le hr) ((hg.le hr).trans (le_add_of_nonneg_right (div_nonneg hk hr.le))))
    (fun _ _ => min_le_left ..)

end H
open H

lemma raster_transfer (hf : Radial a f) (hg : Radial a g) (hc : Score L c k) :
    ((L.raster I S) a f).transfer (sc L S c) ((L.raster I S) a g) = (L.raster I S) a (transferred k f g) := by
  have h := radial_transferred hc.nonneg hf hg
  have hl : (L.raster I S) a (transferred k f g) ≤ (L.raster I S) a f :=
    raster_mono h hf (fun _ _ => min_le_left ..)
  symm
  apply Probe.eq_of_len
  · rw [Probe.le_transfer_iff _ _ _ (tap_le_raster hg), raster_pull h le_rfl hc]
    exact ⟨hl, raster_mono (radial_bend h le_rfl hc.nonneg) hg
      (fun _ hr => max_le (hg.le hr) (sub_le_iff_le_add.mpr (min_le_right ..)))⟩
  · rw [Probe.len_transfer _ _ (tap_le_raster hg), eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
      ← Probe.defect_of_ge hl,
      raster_pull hf le_rfl hc, raster_defect hf h, raster_defect (radial_bend hf le_rfl hc.nonneg) hg]
    refine congrArg _ <| cost_congr _ fun r hr => ?_
    unfold bend transferred
    have := hg.le hr
    grind

lemma eventual_transfer (hc : Score L c k) (hs : 0 < s)
    (hm : Measurable f) (hf : ∀ b, Radial b (bend b k f)) :
    ∀ᶠ b in atBot,
      ((L.raster I S) b (line b h s)).transfer (sc L S c) ((L.raster I S) b (bend b k f)) ⊔ Probe.tap (up a) =
        (L.raster I S) a (line a h s ⊓ fun r => max a (f r)) := by
  have hd : Radial a (line a h s) := radial_line hs
  obtain ⟨l, hl, he⟩ := hd.lower
  filter_upwards [eventually_le_atBot a, eventually_le_atBot (a - k / l)] with b ha hb
  have he' : Radial b (line b h s) := radial_line hs
  have hr : Radial a (line a h s ⊓ fun r => max a (f r)) :=
    hd.of_le (hd.measurable.min (measurable_const.max hm))
      (fun _ hp => le_min (hd.le hp) (le_max_left ..)) (fun _ _ => min_le_left ..)
  have ht := radial_transferred hc.nonneg he' (hf b)
  rw [raster_transfer he' (hf b) hc, raster_raise ht ha]
  refine raster_congr (ht.raise ha) hr fun r hp => ?_
  simp only [Pi.inf_apply, transferred, line, bend]
  rw [← max_add_add_right, sub_add_cancel, sup_inf_left, ← max_assoc a b, max_eq_left ha]
  rcases lt_or_ge r l with hlt | hrl
  · have : max a (h - s / r) = a := he r hp hlt
    rw [this, min_eq_left (le_max_left ..), min_eq_left (le_max_left ..)]
  · have : b + k / r ≤ a := (add_le_add le_rfl (div_le_div_of_nonneg_left hc.nonneg hl hrl)).trans
      (le_sub_iff_add_le.mp hb)
    rw [← max_assoc, max_eq_left this]

lemma eventual_transfer_le (hf : Radial a f) (hc : Score L c k) (hk : 0 < k) (hs : 0 < s) :
    ∀ᶠ b in atBot, ((L.raster I S) b (line b h s)).transfer (sc L S c) ((L.raster I S) b (bend b k f)) ≤ (L.raster I S) a f := by
  filter_upwards [eventual_transfer (I := I) (S := S) (a := a) (h := h)
    hc hs hf.measurable (fun _ => radial_bend_pos hf hk)] with b hb
  refine (le_sup_left.trans_eq hb).trans (raster_mono ?_ hf ?_)
  · exact (radial_line hs).inf (hf.raise le_rfl)
  · exact fun _ hr => (min_le_right ..).trans (max_le (hf.le hr) le_rfl)

lemma eventual_transfer_lines (hc : Score L c k) (hs : 0 < s) (ht : 0 < t + k) {j : ℝ} :
    ∀ᶠ b in atBot,
      ((L.raster I S) b (line b h s)).transfer (sc L S c) ((L.raster I S) b (line b j (t + k))) ⊔ Probe.tap (up a) =
        (L.raster I S) a (line a h s ⊓ line a j t) := by
  let f := fun r => j - t / r
  have he : ∀ b, bend b k f = line b j (t + k) := by
    intro b; funext r
    dsimp only [f, bend, line]
    rw [sub_sub, add_div]
  simpa only [he] using!
    eventual_transfer (I := I) (S := S) (a := a) (h := h) (f := f) hc hs (by fun_prop)
      (fun b => (he b).symm ▸ radial_line ht)

end OAI.NumberTheory.Beal.LocalModel

end
end
end

/- OAI/NumberTheory/Beal/Profile/RasterInterpolation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
open G

variable [Bose]

lemma interp_layer {D : Cut} {a b m : ℝ} {f g h : ℝ → ℝ} {t : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {x : ∀ i, X i → S.X (L.R i)}
    (hx : ∀ᶠ i in U B, (A i).Typed D.I (x i)) :
    Read.Interp t ((L.layer D S a f).read x : Read L.series A)
      ((L.layer D S b g).read x) ((L.layer D S m h).read x) := by
  let p (P : L.Screen D.I S) :=
    Read.Interp t ((L.layer D S a f).read x : Read L.series A)
      ((L.layer D S b g).read x) (P.read x)
  have psup {P R} (hp : p P) (hr : p R) : p (P ⊔ R) := by
    unfold p at *
    rw [Probe.read_sup hx]
    simpa only [sup_idem] using hp.sup hr

  have fit {n j} (hj : Radial n j) (d : ℝ)
      (h₀ : ∀ r, 0 < r → j r ≤ f r + t * d)
      (h₁ : ∀ r, 0 < r → j r ≤ g r + (t - 1) * d) :
      p (L.layer D S n j) := by
    have e : (0 : Plane) = (1 - t) • Cone.up (-(t * d)) + t • Cone.up (-((t - 1) * d)) := by
      rw [← Cone.up_mul, ← Cone.up_mul, ← Cone.up_add, show (1 - t) * (-(t * d)) + t * (-((t - 1) * d)) = 0 by ring, Cone.up_zero]
    have h := Read.interp_read_shift hx (L.layer D S n j) e
    rw [Probe.shift_zero, layer_shift hj, layer_shift hj] at h
    exact h.mono
      (Probe.read_mono hx (layer_mono (hj.shift _) hf fun r hr => sub_le_iff_le_add.mpr (h₀ r hr)))
      (Probe.read_mono hx (layer_mono (hj.shift _) hg fun r hr => sub_le_iff_le_add.mpr (h₁ r hr)))
      le_rfl

  have tap : p (Probe.tap (Cone.up m)) := by
    obtain ⟨r, ea, eb, em, hr⟩ := (hf.near.and (hg.near.and (hh.near.and self_mem_nhdsWithin))).exists
    have hm := hle r hr
    rw [ea, eb, em] at hm
    rw [← layer_const (L := L) (D := D) (S := S)]
    exact fit (.const _) (b - a) (fun r hr => by linarith only [hf.le hr, hm])
      (fun r hr => by linarith only [hg.le hr, hm])

  let j (d r : ℝ) := min (h r) (min (f r + t * d) (g r + (t - 1) * d))
  let j' d r := max m (j d r)
  have hj (d : ℝ) : Radial m (j' d) ∧ p (L.layer D S m (j' d)) := by
    have hj : Radial (min m (min (a + t * d) (b + (t - 1) * d))) (j d) :=
      hh.inf₂ ((hf.shift _).inf₂ (hg.shift _))
    refine ⟨hj.raise (min_le_left ..), ?_⟩
    unfold j'
    rw [← layer_raise hj (min_le_left ..)]
    exact psup (fit hj d
      (fun _ _ => (min_le_right ..).trans (min_le_left ..))
      (fun _ _ => (min_le_right ..).trans (min_le_right ..))) tap

  have hcov (r) (hr : 0 < r) (y) (_ : m < y) (hy : y < h r) :
      ∃ d : ℚ, y ≤ j' d r := by
    have hs : IsOpen {d | y < j' d r} := isOpen_lt continuous_const (by unfold j' j; fun_prop)
    obtain ⟨d, hd⟩ := Rat.denseRange_cast.exists_mem_open hs
      ⟨g r - f r, lt_max_of_lt_right <| lt_min hy (lt_min
        (show y < f r + t * (g r - f r) by linarith only [hy, hle r hr])
        (show y < g r + (t - 1) * (g r - f r) by linarith only [hy, hle r hr]))⟩
    exact ⟨d, le_of_lt hd⟩

  apply Read.interp_of_approx
  intro ε hε
  obtain ⟨j, hj, hp, he⟩ := approx_of_countable (L.μShape D.J S 1) hh
    (fun j => p (L.layer D S m j))
    (by
      intro f g hf hg p₁ p₂
      rw [← layer_sup hf hg]
      exact psup p₁ p₂)
    (fun d : ℚ => j' d) (fun d => hj d) hcov hε
  have he' : 0 ≤ Asymptotic.const (U B) ε := Asymptotic.const_nonneg.mpr hε.le
  refine ⟨_, _, _, hp, (Read.ub_refl _).weaken he', (Read.ub_refl _).weaken he',
    (Probe.read_ub hx ..).weaken ?_⟩
  rwa [layer_defect hh hj, Asymptotic.const_le]

end OAI.NumberTheory.Beal.LocalModel

end
end
end

/- OAI/NumberTheory/Beal/Profile/ProductLocalize.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a : ℝ} {f : ℝ → ℝ}
variable {D : Type} [Finite D]

private lemma common {α : Type*} (R : α → α → Prop) [IsTrans α R]
    (p : α → Prop) (hp : ∃ x, p x)
    (hdir : ∀ x y, p x → p y → ∃ z, p z ∧ R x z ∧ R y z)
    (x : D → α) (hx : ∀ i, p (x i)) :
    ∃ z, p z ∧ ∀ i, R (x i) z := by
  have : Nonempty {x // p x} := ⟨hp.choose, hp.choose_spec⟩
  have hd : Directed R (fun x : {x // p x} => x.val) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨z, hz, h⟩ := hdir x y hx hy
    exact ⟨⟨z, hz⟩, h⟩
  obtain ⟨z, hz⟩ := hd.finite_le (fun i => ⟨x i, hx i⟩)
  exact ⟨_, z.property, hz⟩

lemma lattice_rule (hf : Radial a f) (good : (ℝ → ℝ) → Prop)
    (mono : ∀ g, Radial a g → good g → (∀ r, 0 < r → g r ≤ f r) → good f)
    (inf : ∀ u v, Radial a u → Radial a v → good u → good v → good (u ⊓ v))
    (g : D → ℝ → ℝ) (hg : ∀ i, Radial a (g i))
    (h : ∀ r, 0 < r → ∀ j, Radial a j → (∀ i, g i r ≤ f r → g i ≤ j) → good j) :
    good f := by
  let sig (r : ℝ) := {i | g i r ≤ f r}
  have cover (d : Set D) (hd : d ∈ sig '' Ioi 0) :
      ∃ j, Radial a j ∧ good j ∧ ∀ r, 0 < r → sig r = d → j r ≤ f r := by
    let p j := Radial a j ∧ ∀ r, 0 < r → sig r = d → j r ≤ f r
    have hp : ∃ x, p x := ⟨_, .const _, fun _ hr _ => hf.le hr⟩
    have hdir : ∀ x y, p x → p y → ∃ z, p z ∧ x ≤ z ∧ y ≤ z := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨x ⊔ y, ⟨hx.sup hy, fun r hr e => max_le (hx' r hr e) (hy' r hr e)⟩, le_sup_left, le_sup_right⟩
    obtain ⟨j, ⟨hj, hj'⟩, hij⟩ := common (· ≤ ·) p hp hdir (fun i : d => g i)
      (fun i => ⟨hg _, fun r _ e => show i.val ∈ sig r from e.symm ▸ i.property⟩)
    obtain ⟨r, hr, rfl⟩ := hd
    exact ⟨j, hj, h r hr j hj (fun i hi => hij ⟨i, hi⟩), hj'⟩
  choose j hj hc hle using fun d : sig '' Ioi 0 => cover d d.property
  let p v := Radial a v ∧ good v
  have hp : ∃ x, p x :=
    ⟨_, hj ⟨_, 1, mem_Ioi.mpr one_pos, rfl⟩, hc _⟩
  have hdir : ∀ x y, p x → p y → ∃ z, p z ∧ x ≥ z ∧ y ≥ z := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨x ⊓ y, ⟨hx.inf hy, inf x y hx hy hx' hy'⟩, inf_le_left, inf_le_right⟩
  obtain ⟨z, ⟨hz, hz'⟩, hzj⟩ := common (· ≥ ·) p hp hdir j (fun d => ⟨hj d, hc d⟩)
  exact mono z hz hz' fun r hr => (hzj ⟨_, r, hr, rfl⟩ r).trans (hle _ r hr rfl)

structure Demand where
  height : ℝ
  score : ℝ

def Demand.eligible (d : Demand) (f : ℝ → ℝ) (r : ℝ) : Prop :=
  r * (d.height - f r) < d.score

abbrev Val (W : World L.series) (S : Shape) :=
  W.Val (fun i => S.X (L.R i))

def Ready (W : World L.series) (I : Sector) (S : Shape) (f : ℝ → ℝ)
    (d : D → Demand) (b r k : ℝ) (x : Val W S) : Prop :=
  ∀ j, (d j).eligible f r →
    0 < (d j).score + k ∧ W.Has (q L I S b (d j).height ((d j).score + k)) x

variable [Bose]

theorem localize (hf : Radial a f) (d : D → Demand)
    (W : World L.series) (I : Sector) (S : Shape) :
    ∀ᶠ b in atBot,
      ∀ (p : Val W S → Prop),
      (∀ x y, p x → p y → p (x + y)) →
      (∀ r, 0 ≤ r → ∀ c k, Score L c k → ∀ x, Ready W I S f d b r k x →
        p (fun i w => sc L S c i (x i w))) →
      ∀ x, W.Has (L.raster I S a f) x → p x := by

  have : ∀ᶠ k in (atTop : Filter ℝ), ∀ j, 0 < (d j).score + k := by
    rw [eventually_all]
    exact fun j => (eventually_gt_atTop (-(d j).score)).mono fun _ h => by linarith
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and this).exists
  obtain ⟨c, hc⟩ := exists_score L hk

  obtain ⟨h, hh⟩ := Finite.exists_le (fun j => (d j).height)
  have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, 0 < (d j).score → s ≤ (d j).score := by
    rw [eventually_all]
    exact fun j => eventually_imp_distrib_left.mpr fun h => ge_mem_nhds h
  obtain ⟨s, hs, hs'⟩ :=
    ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (this.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [eventual_transfer_le (I := I) (S := S) (h := h) hf hc hk hs]
    with b hb p add test x hx
  obtain ⟨y, hy, hy'⟩ := World.has_transfer.mp (hx.mono hb)

  let scale (z : Val W S) : Val W S := fun i w => sc L S c i (z i w)
  have hr : p (x - scale y) := by
    rw [raster_line hs] at hy'
    have rd : Ready W I S f d b 0 0 (x - scale y) := by
      intro j e
      have hj : 0 < (d j).score := by simpa [Demand.eligible] using e
      rw [add_zero]
      exact ⟨hj, hy'.mono (q_mono (hh _) hs.le (hs' _ hj))⟩
    simpa [sc] using! test 0 le_rfl 1 0 score_one _ rd

  let good g := ∀ z, W.Has (L.raster I S b g) z → p (scale z)
  suffices good (bend b k f) by
    simpa using add _ _ hr (this y hy)
  have hf' : Radial b (bend b k f) := radial_bend_pos hf hk
  refine lattice_rule hf' good ?_ ?_
    (fun j => line b (d j).height ((d j).score + k)) (fun j => radial_line (hk' j)) ?_
  · exact fun _ hg h hle z hz => h z (hz.mono (raster_mono hg hf' hle))
  · intro u v hu hv u' v' z hz
    rw [← raster_inf hu hv, World.has_inf] at hz
    obtain ⟨w, uw, vw⟩ := hz
    have he : scale (z - w) + scale w = scale z := by
      funext i x
      simp [scale]
    exact he ▸ add _ _ (v' _ vw) (u' _ uw)
  · intro r hr g hg h z hz
    apply test r hr.le c k hc z
    intro j hj
    refine ⟨hk' j, ?_⟩
    rw [← raster_line (hk' j)]
    apply hz.mono
    apply raster_mono (radial_line (hk' j)) hg
    intro x _
    apply h j _ x
    unfold line bend
    apply max_le_max_left
    unfold Demand.eligible at hj
    rw [add_div, ← sub_sub]
    exact sub_le_sub_right (sub_le_comm.mpr ((le_div_iff₀' hr).mpr hj.le)) _

end OAI.NumberTheory.Beal.LocalModel.H

end
end
end

/- OAI/NumberTheory/Beal/Profile/ProductUnary.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {T : Shape} {a d : ℝ} {f : ℝ → ℝ}

def re (d : ℝ) (f : ℝ → ℝ) (r : ℝ) := f (d * r)

lemma re_line (a b s d : ℝ) :
    re d (line a b s) = line a b (s / d) := by
  funext r
  unfold re line bend
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

variable (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i))

structure Law (I : Sector) (d : ℝ) (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i)) : Prop where
  pos : 0 < d
  pull {a b s : ℝ} (hs : 0 < s) :
    (q L I T a b s).pull (up a) φ ≤ q L I S a b (s / d)
  homogeneous {k : ℝ} (hk : 0 < k) :
    ∃ c c', Score L c k ∧ Score L c' (k / d) ∧
      ∀ᶠ i in U B, ∀ x, φ i (sc L S c' i x) = sc L T c i (φ i x)

variable {φ}
variable [Bose]

namespace Law
variable (law : Law I d φ)
include law

lemma has_line {s b : ℝ} (hs : 0 < s) {W : World L.series} {x}
    (hx : W.Has ((L.raster I S) a (line a b (s / d))) x) :
    W.Has ((L.raster I T) a (line a b s)) (fun i w => φ i (x i w)) := by
  rw [raster_line hs]
  rw [raster_line (div_pos hs law.pos)] at hx
  exact (World.has_pull.mp (hx.mono (law.pull hs))).2

lemma tent_le {s b h : ℝ} (hs : 0 < s) :
    ((L.raster I T) a (line a b s ⊓ line a h (-s))).pull (up a) φ ≤
      (L.raster I S) a (re d (line a b s ⊓ line a h (-s))) := by
  change _ ≤ (L.raster I S) a (re d (line a b s) ⊓ re d (line a h (-s)))
  rw [re_line, re_line]
  obtain ⟨k, hk⟩ := exists_gt s
  obtain ⟨c, c', hc, hc', scale⟩ := law.homogeneous (hs.trans hk)
  have hk : 0 < -s + k := by linarith
  obtain ⟨e, h₁, h₂⟩ :=
    ((eventual_transfer_lines (I := I) (S := T) (a := a) (h := b) (j := h) hc hs hk).and
     (eventual_transfer_lines (I := I) (S := S) (a := a) (h := b) (j := h) (t := -s / d)
       hc' (div_pos hs law.pos) (by rw [← add_div]; exact div_pos hk law.pos))).exists
  rw [← h₁, ← h₂, ← add_div, Probe.le_iff]
  intro W x
  rw [World.has_pull, World.has_sup, World.has_sup,
    World.has_transfer, World.has_transfer, World.has_tap, World.has_tap]
  rintro ⟨⟨y, hy, hx⟩, ht⟩
  refine ⟨ht, ⟨_, law.has_line hk hy, (law.has_line hs hx).congr ?_⟩,
    ht.1.map _, ht.2.map _⟩
  filter_upwards [scale] with i hi
  funext w
  rw [map_sub, hi]

lemma lsc_le (hf : Radial a f) (hf' : LowerSemicontinuous f) :
    ((L.raster I T) a f).pull (up a) φ ≤ (L.raster I S) a (re d f) := by
  rw [Probe.le_iff]
  intro W x hx
  have hf₂ : Radial a (re d f) := hf.dilate law.pos
  have ht := hx.mono (tap_le_raster hf₂)
  rw [World.has_pull]
  refine ⟨ht, World.has_of_approx (hx.typed.map _) fun ε hε => ?_⟩
  let μ := L.μShape I T 1
  let p j := W.Has ((L.raster I T) a j) (fun i w => φ i (x i w))
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    refine ⟨_, hj', ?_⟩
    rw [raster_defect hf hj, Asymptotic.const_le]
    exact hc
  refine approx_of_local μ hf p ?_ ?_ ?_ hε
  · unfold p; rw [raster_const, World.has_tap]
    exact ⟨hx.typed.map _, (World.has_tap.mp ht).2.map _⟩
  · intro _ _ hg hj pg pj
    unfold p; rw [← raster_sup hg hj, World.has_sup]
    exact ⟨pg, pj⟩
  · intro r hr t ha ht
    obtain ⟨_, ⟨_, _, _, hs, rfl⟩, hle, k⟩ := local_tent hf hf' hr ha ht
    exact ⟨_, radial_tent hs, (World.has_pull.mp (hx.mono
      ((law.tent_le hs).trans (raster_mono ((radial_tent hs).dilate law.pos) hf₂
         fun _ hr => hle _ (mul_pos law.pos hr))))).2, k⟩

lemma le (hf : Radial a f) :
    ((L.raster I T) a f).pull (up a) φ ≤ (L.raster I S) a (re d f) := by
  rw [← Probe.defect_eq_zero]
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Probe.defect_nonneg _ _)
  have hf' : Radial a (re d f) := hf.dilate law.pos
  obtain ⟨g, hg, hg', hle, hc⟩ := exists_lsc (L.μShape I S 1) hf' hε
  apply le_trans (Probe.defect_mono (P' := (L.raster I S) a g) ?_ le_rfl)
  · rw [raster_defect hg hf', zero_add, Asymptotic.const_le]
    exact hc
  have hd := inv_pos.mpr law.pos
  have he : re d (re d⁻¹ g) = g := funext fun _ => by unfold re; rw [inv_mul_cancel_left₀ law.pos.ne']
  rw [← he]
  have hg₂ : Radial a (re d⁻¹ g) := hg.dilate hd
  refine (Probe.pull_mono φ (raster_mono hf hg₂ ?_)).trans
    (law.lsc_le hg₂ (hg'.comp (continuous_const.mul continuous_id')))
  intro r hr
  simpa only [re, mul_inv_cancel_left₀ law.pos.ne'] using hle _ (mul_pos hd hr)

lemma piece {g h : ℝ → ℝ} (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (ns : ∀ r, 0 < r → max (g r) (h r) = f r)
    (ni : ∀ r, 0 < r → min (g r) (h r) = a)
    (exact : (L.raster I S) a (re d f) ≤ ((L.raster I T) a f).pull (up a) φ) :
    (L.raster I S) a (re d g) ≤ ((L.raster I T) a g).pull (up a) φ := by
  have e : (L.raster I T) a f = (L.raster I T) a g ⊔ (L.raster I T) a h := by
    rw [raster_sup hg hh]
    exact (raster_congr (hg.sup hh) hf ns).symm
  rw [e, Probe.pull_sup] at exact
  have hg' : Radial a (re d g) := hg.dilate law.pos
  have hh' : Radial a (re d h) := hh.dilate law.pos
  have hl : (L.raster I S) a (re d g) ≤ (L.raster I S) a (re d f) :=
    raster_mono hg' (hf.dilate law.pos) (fun _ hr =>
      (le_max_left ..).trans_eq (ns _ (mul_pos law.pos hr)))
  have hu := (hl.trans exact).trans (sup_le_sup le_rfl (law.le hh))
  have hd : (L.raster I S) a (re d g) ⊓ (L.raster I S) a (re d h) = Probe.tap (up a) := by
    rw [raster_inf hg' hh', ← raster_const]
    exact raster_congr (hg'.inf hh') (.const _) (fun _ hr => ni _ (mul_pos law.pos hr))
  have he := Probe.modular ((L.raster I S) a (re d h)) (law.le hg)
  rw [inf_comm, hd, sup_eq_left.mpr (Probe.tap_le_pull _ _ _), inf_of_le_right hu] at he
  exact he.ge

omit law [Bose] in
lemma radial_piecewise {g : ℝ → ℝ} (hf : Radial a f) (hg : Radial a g)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    Radial a (s.piecewise f g) := by
  apply (hf.sup hg).of_le (hf.measurable.piecewise hs hg.measurable)
  · intro r hr
    exact iteInduction (fun _ => hf.le hr) (fun _ => hg.le hr)
  · intro r hr
    simp only [Set.piecewise]
    split <;> simp

lemma eq (hf : Radial a f)
    (ex : ∀ b, (q L I T a b 1).pull (up a) φ = q L I S a b (1 / d)) :
    ((L.raster I T) a f).pull (up a) φ = (L.raster I S) a (re d f) := by
  classical
  let line' (b : ℚ) := line a b 1
  let s b := {r | line' b r ≤ f r}
  let g b := (s b).piecewise (line' b) (fun _ => a)
  apply le_antisymm (law.le hf)
  rw [← Probe.defect_le_zero]
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let p j := (L.raster I S) a j ≤ ((L.raster I T) a f).pull (up a) φ
  have hf' : Radial a (re d f) := hf.dilate law.pos
  suffices ∃ j, Radial a j ∧ p j ∧ cost (L.μShape I S 1) (re d f) j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    apply le_trans (Probe.defect_mono le_rfl hj')
    rwa [raster_defect hf' hj, zero_add, Asymptotic.const_le]
  refine approx_of_countable _ hf' p ?_ (fun b => re d (g b)) ?_ ?_ hε
  · intro _ _ hi hj pi pj
    unfold p; rw [← raster_sup hi hj]
    exact sup_le pi pj
  · intro b
    have hl : Radial a (line' b) := radial_line one_pos
    have hs : MeasurableSet (s b) := measurableSet_le hl.measurable hf.measurable
    have hg : Radial a (g b) := radial_piecewise hl (.const _) hs
    have le : (L.raster I T) a (g b) ≤ (L.raster I T) a f := by
      refine raster_mono hg hf fun r hr => ?_
      simp only [g, Set.piecewise]
      split
      · exact ‹r ∈ s b›
      · exact hf.le hr
    have he : (L.raster I S) a (re d (line' b)) ≤ ((L.raster I T) a (line' b)).pull (up a) φ := by
      unfold line'
      rw [re_line, raster_line one_pos, raster_line (one_div_pos.mpr law.pos), ex]
    refine ⟨hg.dilate law.pos, (law.piece hl hg
      (radial_piecewise (.const _) hl hs) ?_ ?_ he).trans (Probe.pull_mono _ le)⟩
    all_goals
      intro r hr
      simp only [g, Set.piecewise]
      split <;> simp [hl.le hr]
  · intro r hr t _ ht
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (add_lt_add_left ht (1 / (d * r)))
    have hx : d * r ∈ s b :=
      max_le (hf.le (mul_pos law.pos hr)) (sub_le_iff_le_add.mpr hb'.le)
    refine ⟨b, ?_⟩
    unfold re g
    rw [piecewise_eq_of_mem _ _ _ hx]
    exact (le_sub_iff_add_le.mpr hb.le).trans (le_max_right ..)

end Law

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)

omit [Bose] in
lemma score_pow {c : B} {k : ℝ} (hc : Score L c k) (n : ℕ) :
    Score L (c ^ n) (n * k) :=
  ⟨L.O.pow_mem hc.mem _, by rw [map_pow, hc.av, ← Real.exp_nat_mul, mul_neg]⟩

omit [Bose] in
private lemma rescale (m n s : ℝ) : s / (n / m) = m * (s / n) := by
  rw [div_div_eq_mul_div, mul_comm s, mul_div_assoc]

include hm hn in
lemma unary_law (g : Shape.Unary m n S T) :
    Law (L := L) I ((n : ℝ) / m) (fun _ => g.f) where
  pos := by positivity
  pull {a b s} hs := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
      L.bose.pull_query_unary_le (I := I) (a := up a) (c := up b) g (div_pos hs hn).le
  homogeneous {k} hk := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨c, hc⟩ := exists_score L (div_pos hk hn)
    rw [rescale]
    refine ⟨c ^ n, _, ?_, score_pow hc m, ?_⟩
    · simpa only [mul_div_cancel₀ _ hn.ne'] using score_pow hc n
    · filter_upwards [L.eventually_mem_S hc.mem] with i hi x
      rw [sc, sc, L.red_pow hi, L.red_pow hi, g.f_scale]

include hm hn in
lemma raster_pull_unary_le (hf : Radial a f) (g : Shape.Unary m n S T) :
    ((L.raster I T) a f).pull (up a) (fun _ => g.f) ≤ (L.raster I S) a (fun r => f ((n : ℝ) / m * r)) :=
  (unary_law hm hn g).le hf

include hm hn in
lemma raster_pull_unary (hf : Radial a f) (g : Shape.Unary m n S T) (hg : g.Reflects) :
    ((L.raster I T) a f).pull (up a) (fun _ => g.f) = (L.raster I S) a (fun r => f ((n : ℝ) / m * r)) := by
  refine (unary_law hm hn g).eq hf fun b => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
    L.bose.pull_query_unary (I := I) (a := up a) (c := up b) hg (one_div_pos.mpr hn).le

lemma raster_pull_bilin_le {V : Shape} (hf : Radial a f) (g : Shape.Bilin V S T)
    (c : ∀ i, V.X (L.R i)) :
    ((L.raster I T) a f).pull (up a) (fun i => g.f (c i)) ≤ (L.raster I S) a f := by
  suffices Law I 1 (fun i => g.f (c i)) by
    simpa only [show re 1 f = f by funext r; simp [re]] using this.le hf
  refine ⟨one_pos, ?_, ?_⟩
  · intro a b s hs
    rw [div_one, Probe.le_iff]
    intro W x hx
    refine World.has_pull.mpr ⟨hx.mono (tap_le_q hs.le), ?_⟩
    simpa only [zero_add] using L.bose.has_query_bilin g le_rfl hs.le (W.has_const _ c) hx
  · intro k hk
    obtain ⟨_, h⟩ := exists_score L hk
    rw [div_one]
    exact ⟨_, _, h, h, Eventually.of_forall fun _ _ => g.scale_r ..⟩

end OAI.NumberTheory.Beal.LocalModel.H

end
end
end
