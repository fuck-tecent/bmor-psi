import Mathlib
import Conjectures.Goldbach.BealFourBox.A000
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.F000
import Conjectures.Goldbach.BealFourBox.G001
import Conjectures.Goldbach.BealFourBox.T000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Degree.PowerBody
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Body
open Real
variable {L : PriceModel} {X Y : Type} [Finite X] {f : X → L.K}
theorem slide_power_scl {s₀ s₁ sm t : ℝ} {a₀ a₁ am : Plane}
    (hs : sm = (1-t)*s₀ + t*s₁)
    (ha : am = (1-t) • a₀ + t • a₁)
    (h₀ : ∀ x, L.av (f x) ≤ exp s₀)
    (h₁ : ∀ x, L.av (f x) ≤ exp s₁)
    (hm : ∀ x, L.av (f x) ≤ exp sm) :
    Slide t ((Leg.power L (L.scl s₀ • f)).atSite a₀)
      ((Leg.power L (L.scl s₁ • f)).atSite a₁)
      ((Leg.power L (L.scl sm • f)).atSite am) := by
  have int {s : ℝ} (h : ∀ x, L.av (f x) ≤ exp s) (x) : L.av (L.scl s * f x) ≤ 1 := by
    rw [map_mul, L.av_scl, exp_neg]
    exact (inv_mul_le_one₀ (exp_pos _)).mpr (h x)
  subst am
  let c (s : ℝ) (i : Fin (Nat.card X)) := L.scl s ^ i.val
  have ne (s) (i) : c s i ≠ 0 := pow_ne_zero _ (L.scl_ne_zero s)
  refine Slide.leg (fun i : Fin (Nat.card X) => f ^ i.val) (c s₀) (c s₁) (c sm) _ _
    (ne _) (ne _) (ne _) (Leg.gen_power_smul_card (int h₀))
    (Leg.gen_power_smul_card (int h₁)) (Leg.gen_power_smul_card (int hm)) ?_
  intro i
  simp only [c, map_pow, L.av_scl, log_pow, log_exp, hs]
  ring
theorem wire_power [Costs] {v : X → Y} {s : ℝ}
    (hv : ∀ x y, v x = v y → f x = f y)
    (hs : 0 < s) (hf : ∀ x, L.av (f x) ≤ exp (-s)) (a p : Plane) :
    (tap L a v + (Leg.power L f).atSite p).FrameLE (tap L a v)
      (boseCost (dist a p) s) := by
  by_cases h : a = p
  · subst p
    rw [dist_self, boseCost_zero_left]
    apply frameLE_of_le
    rw [← Leg.tap_atSite, ← Leg.atSite_add]
    exact Leg.atSite_mono ((Leg.closed_tap v).add_le le_rfl (Leg.power_le_tap hv)) _
  have g := Leg.gen_power_card (fun x => (hf x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)))
  refine (Costs.wire g v ?_ (fun i => i.val * s) ?_ h).mono ?_
  · intro x y e i
    simp only [Pi.pow_apply, hv x y e]
  · intro i x
    rw [Pi.pow_apply, map_pow, ← mul_neg, exp_nat_mul]
    exact pow_le_pow_left₀ (L.av.nonneg _) (hf x) _
  · simpa only [← Fin.sum_univ_eq_sum_range] using geom_le_boseCost
      (d := dist a p) dist_nonneg hs (Nat.card X)
section
omit [Finite X]
theorem frameLE_context_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f g : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE (b + g i) (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE (b + ∑ i ∈ S, g i) (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _ _
    simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc,
      ← add_assoc b]
    refine ((h a (Finset.mem_insert_self ..)).add_right _).trans ?_
    rw [add_comm b (g a), add_assoc, add_assoc]
    exact (ih fun i hi => h i (Finset.mem_insert_of_mem hi)).add_left _
theorem frameLE_pay_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE b (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE b (∑ i ∈ S, e i) := by
  simpa using frameLE_context_sum S b (f := f) (e := e) (g := fun _ => 0)
    (fun i hi => (add_zero b).symm ▸ h i hi)
variable [Costs] {a b c d : Body L X} {e : ℝ}
theorem FrameLE.sandwich (h : b.FrameLE c e) (hab : a ≤ b) (hcd : c ≤ d) :
    a.FrameLE d e := by
  simpa using ((frameLE_of_le hab).trans h).trans (frameLE_of_le hcd)
theorem FrameLE.context {g : Body L X} (h : (b + a).FrameLE (b + c) e) (hg : g + b ≤ g) :
    (g + a).FrameLE (g + c) e :=
  (h.add_left g).sandwich
    (add_le_add le_rfl (le_add_of_nonneg_left b.nonneg))
    (by rw [← add_assoc]; exact add_le_add hg le_rfl)
theorem FrameLE.pay_context {g : Body L X} (h : (b + a).FrameLE b e) (hg : g + b ≤ g) :
    (g + a).FrameLE g e :=
  (h.add_left g).sandwich (add_le_add le_rfl (le_add_of_nonneg_left b.nonneg)) hg
end
end OAI.NumberTheory.Beal.Cone.Body
end
end
end

-- OAI.NumberTheory.Beal.Degree.DegreeBound
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open OAI.Combinatorics
open Real Filter Cone
open scoped Topology BigOperators
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
def Rate {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ) : Prop :=
  Tendsto b u atTop ∧
    ∃ C : ℝ, ∀ᶠ ω in u, b ω * (-log ((L ω).av p.val)) ≤ C
abbrev flat (B : Type) {Ω : Type} (u : Ultrafilter Ω) : Ultrafilter (Ω × LocalModel.ι B) :=
  u.bind fun ω => (LocalModel.U B).map (Prod.mk ω)
section determinant
variable {J I : Type} [Fintype J]
variable {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
def oneCost (S : Sector) (d : Plane) (h : J → Plane) (s : J → ℝ) : Asymptotic (flat B u) :=
  Asymptotic.mk _ fun z =>
    let l := L z.1
    let line j := Leg.power l.lab ((l.lab.scl (s j / b z.1)) • l.lift z.2)
    (Body.tap l.lab d id + ∑ j, (line j).atSite (h j)).cost (Env.atom S _)
def Exposed [DecidableEq J] (S : Sector) (d : Plane) (h : J → Plane)
    (s a : J → ℝ) : Prop :=
  ∀ j : J, ∃ f, HasDerivAt f (-a j) 0 ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
    oneCost u L b S d h (s + Pi.single j t) - oneCost u L b S d h s =
      Asymptotic.const _ (f t)
abbrev Legs (J I : Type) (L : Ω → LocalModel B p) :=
  ∀ z : Ω × LocalModel.ι B, J → Leg (L z.1).lab (I → (L z.1).R z.2)
variable [Fintype I]
def multiCost (S : I → Sector) (d : Plane) (h : J → Plane) (M : Legs J I L) :
    Asymptotic (flat B u) := Asymptotic.mk _ fun z =>
  (Body.tap (L z.1).lab d id + ∑ j, (M z j).atSite (h j)).cost
    (Env.pi fun i => Env.atom (S i) _)
def valAt (s : I → J → ℝ) (z : Ω × LocalModel.ι B) (j : J) (i : I) :
    (I → (L z.1).R z.2) → B :=
  fun x => (L z.1).lab.scl (s i j / b z.1) * (L z.1).lift z.2 (x i)
def plain (s : I → J → ℝ) : Legs J I L :=
  fun z j => ∑ i, Leg.power (L z.1).lab (valAt L b s z j i)
def Bonus (s : I → J → ℝ) (M : Legs J I L)
    (g : Ω → J → (I → ℕ) → ℝ) : Prop :=
  ∀ᶠ z in flat B u, ∀ j k,
    (L z.1).lab.scl (-g z.1 j k) • ∏ i, valAt L b s z j i ^ k i ∈ (M z j).space
end determinant
def segreCount {K : ℕ} (k : Bool × Fin K → ℕ) : ℕ :=
  min ((∑ i, k (false,i)) - K) (∑ i, k (true,i))
class SegreTheory : Prop where
  bound {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
      {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
      (rate : Rate u L b)
      {J : Type} [Fintype J] [DecidableEq J]
      {K : ℕ} (S : Bool × Fin K → Sector) (d : Plane) (h : J → Plane)
      (s a e : J → ℝ)
      (M : Legs J (Bool × Fin K) L)
      (hs : ∀ j, 0 < s j)
      (hes : ∀ j, e j ≤ s j) (he : ∀ j, 0 ≤ e j) (ha : ∀ j, 0 ≤ a j)
      (hex : ∀ i, Exposed u L b (S i) d h s a)
      (bonus : Bonus u L b (fun _ => s) M (fun ω j k => e j / b ω * segreCount k)) :
    Asymptotic.const _ ((2*(K:ℝ) - √(2*(K:ℝ)))/2 * ∑ j, e j * a j) ≤
      multiCost u L S d h M - multiCost u L S d h (plain L b (fun _ => s))
class PenaltyTheory : Prop where
  bound {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
      {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
      (rate : Rate u L b)
      {X : Ω → Type} [∀ ω, Finite (X ω)] [∀ ω, Nonempty (X ω)]
      (A : ∀ ω, Env (X ω)) (c : ∀ ω, Body (L ω).lab (X ω))
      (S : Sector) (Z : ∀ ω, X ω → B)
      (d h s : ℝ) (hd : d < h) (hs : 0 < s)
      (pen : Ω → ℕ → ℝ) (G : ℝ × ℝ → ℝ) (ct : ContinuousAt G (0, (h-d)*S.mass/s))
      (ok : ∀ᶠ ω in u, (c ω).Sep ∧ (A ω).Typed S (Z ω) ∧
        (∀ x, (L ω).av (Z ω x) < exp (-(s / b ω))) ∧
        pen ω 0 = 0 ∧ Monotone (pen ω) ∧
        ∀ n [NeZero n] k, (𝔼 w : WeakComposition n k, pen ω (w.val 0)) ≤ G (1/b ω, (k:ℝ)/n/b ω)) :
    Asymptotic.mk u (fun ω =>
      (c ω + (Leg.series _ (Z ω) 0).atSite (up h)).cost (A ω)) ≤
      Asymptotic.mk u (fun ω =>
        (c ω + (Leg.series _ (Z ω) (pen ω)).atSite (up h) +
          Body.tap _ (up d) (Z ω)).cost (A ω)) +
      Asymptotic.const u (G (0, (h-d)*S.mass/s))
end OAI.NumberTheory.Beal.Degree
end
end
end

-- OAI.NumberTheory.Beal.Segre.Roof
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open Profile Filter MeasureTheory Set
open scoped Topology
variable {J : Type*} [Fintype J] [Nonempty J]
variable (h s : J → ℝ)
def roof (r : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => max 0 (h j - s j / r)
lemma hinge_le_roof (j : J) (r : ℝ) : max 0 (h j - s j / r) ≤ roof h s r :=
  Finset.le_sup' (fun j => max 0 (h j - s j / r)) (Finset.mem_univ j)
lemma line_le_roof (j : J) (r : ℝ) : h j - s j / r ≤ roof h s r :=
  (le_max_right ..).trans (hinge_le_roof h s j r)
lemma roof_nonneg (r : ℝ) : 0 ≤ roof h s r :=
  (le_max_left ..).trans (hinge_le_roof h s (Classical.ofNonempty) r)
lemma roof_choice (r : ℝ) : roof h s r = 0 ∨ ∃ j, roof h s r = h j - s j / r := by
  unfold roof
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => max 0 (h j - s j / r))
  rw [hj]
  rcases max_choice (0:ℝ) (h j - s j / r) with ht | ht
  · exact .inl ht
  · exact .inr ⟨j,ht⟩
lemma roof_le {r c : ℝ} (hc : 0 ≤ c) (he : ∀ j, h j - s j / r ≤ c) : roof h s r ≤ c :=
  Finset.sup'_le _ _ fun j _ => max_le hc (he j)
lemma roof_as_sup : roof h s =
    Finset.univ.sup' Finset.univ_nonempty (fun j r => max 0 (h j - s j / r)) :=
  funext fun _ => by rw [Finset.sup'_apply]; rfl
lemma radial_roof (hs : ∀ j, 0 < s j) : Radial 0 (roof h s) := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (fun _ hx _ hy => hx.sup hy) (fun j _ => .hinge _ _ (hs j))
lemma continuousAt_roof {r : ℝ} (hr : 0 < r) : ContinuousAt (roof h s) r := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (p := fun f => ContinuousAt f r) (fun _ hx _ hy => hx.max hy)
    (fun _ _ => continuousAt_const.max (continuousAt_const.sub
      (continuousAt_const.div continuousAt_id hr.ne')))
lemma measurable_roof : Measurable (roof h s) := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (fun _ hx _ hy => hx.max hy)
    (fun _ _ => measurable_const.max (measurable_const.sub (measurable_const.div measurable_id')))
def load (j : J) (r : ℝ) : ℝ := if roof h s r = h j - s j / r then r⁻¹ else 0
lemma measurable_load (j : J) : Measurable (load h s j) :=
  Measurable.ite (measurableSet_eq_fun (measurable_roof ..) (by fun_prop)) measurable_inv measurable_const
lemma load_nonneg (j : J) {r : ℝ} (hr : 0 < r) : 0 ≤ load h s j r := by
  unfold load; split
  · exact (inv_pos.mpr hr).le
  · exact le_rfl
section exposure
variable [DecidableEq J]
private def rest (j : J) := roof (Function.update h j 0) (Function.update s j 0)
private lemma roof_single (j : J) (t r : ℝ) :
    roof h (s + Pi.single j t) r =
      max (rest h s j r) (h j - (s j + t)/r) := by
  unfold rest
  apply le_antisymm
  · apply roof_le _ _ (le_max_of_le_left (roof_nonneg ..))
    intro i
    rcases eq_or_ne i j with rfl | hij
    · simp
    · apply le_max_of_le_left
      refine le_trans ?_ (line_le_roof _ _ i _)
      simp [hij]
  · apply max_le
    · apply roof_le _ _ (roof_nonneg ..)
      intro i
      rcases eq_or_ne i j with rfl | hij
      · simp [roof_nonneg]
      · refine le_trans ?_ (line_le_roof _ _ i _)
        simp [hij]
    · refine le_trans ?_ (line_le_roof _ _ j _)
      simp
lemma roof_lip (j : J) (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    |roof h (s + Pi.single j t) r - roof h (s + Pi.single j u) r| ≤ |t-u|/r := by
  rw [roof_single, roof_single]
  rw [max_comm, max_comm _ (h j - (s j + u) / r)]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [abs_sub_comm, sub_sub_sub_cancel_left, ← sub_div, add_sub_add_left_eq_sub,
    abs_div, abs_of_pos hr]
private lemma ae_no_tie_aux (a b c d : ℝ) (h : a ≠ c) :
    ∀ᵐ r ∂logHaar, a - b/r ≠ c - d/r := by
  have hn : ∀ᵐ r ∂logHaar, r ≠ (b-d)/(a-c) := by
    rw [ae_iff]; simp
  filter_upwards [hn, logHaar_ae_pos] with r hr hr'
  intro he
  field_simp at he
  exact hr ((eq_div_iff (sub_ne_zero.mpr h)).mpr (by linear_combination he))
private lemma ae_no_tie (hh : Function.Injective h) (j : J) (hp : 0 < h j) :
    ∀ᵐ r ∂logHaar, h j - s j / r ≠ rest h s j r := by
  have H : ∀ᵐ r ∂logHaar, ∀ i,
      h j - s j / r ≠ Function.update h j 0 i - Function.update s j 0 i / r := by
    apply ae_all_iff.mpr
    intro i
    apply ae_no_tie_aux
    rcases eq_or_ne i j with rfl | hij
    · simpa using hp.ne'
    · simpa [hij] using hh.ne hij.symm
  filter_upwards [H] with r hr
  unfold rest
  rcases roof_choice (Function.update h j 0) (Function.update s j 0) r with he | ⟨i,he⟩
  · rw [he]
    simpa using hr j
  · rw [he]
    exact hr i
private lemma deriv_roof (hh : Function.Injective h) (j : J) (hp : 0 < h j) :
    ∀ᵐ r ∂logHaar,
      HasDerivAt (fun t => roof h (s + Pi.single j t) r) (-load h s j r) 0 := by
  filter_upwards [ae_no_tie h s hh j hp] with r hr
  let f (t : ℝ) := h j - (s j + t)/r
  have hf : HasDerivAt f (-r⁻¹) 0 := by
    simpa using ((((hasDerivAt_id' 0).const_add (s j)).div_const r).const_sub (h j))
  have hf0 : f 0 = h j - s j / r := by simp [f]
  have he : roof h s r = max (rest h s j r) (f 0) := by
    simpa only [Pi.single_zero, add_zero, f] using roof_single h s j 0 r
  rw [load, he, ← hf0]
  rw [← hf0] at hr
  rcases hr.lt_or_gt with hr | hr
  · rw [max_eq_left hr.le, ite_eq_right hr.ne', neg_zero]
    refine (hasDerivAt_const 0 (rest h s j r)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hr] with t ht
    exact (roof_single ..).trans (max_eq_left ht.le)
  · rw [max_eq_right hr.le, ite_eq_left rfl]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hr] with t ht
    exact (roof_single ..).trans (max_eq_right ht.le)
lemma exposure (hh : Function.Injective h) (j : J) (hp : 0 < h j) (hs : 0 < s j) :
    Integrable (load h s j) logHaar ∧
    HasDerivAt (fun t => ∫ r, roof h (s + Pi.single j t) r - roof h s r ∂logHaar)
      (-∫ r, load h s j r ∂logHaar) 0 := by
  let l := (s j / 2) / h j
  have hl : 0 < l := div_pos (half_pos hs) hp
  rw [← integrable_neg_iff, ← integral_neg]
  refine hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := (Ici l).indicator (fun r => r⁻¹))
    (s := Ici (-(s j/2))) (Ici_mem_nhds (neg_lt_zero.mpr (half_pos hs)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ =>
      ((measurable_roof ..).sub (measurable_roof ..)).aestronglyMeasurable
  · simp
  · exact (measurable_load ..).neg.aestronglyMeasurable
  · filter_upwards [logHaar_ae_pos] with r hr
    refine .of_dist_le_mul fun t ht u hu => ?_
    rw [dist_sub_right, Real.coe_nnabs]
    rcases lt_or_ge r l with hr' | hr'
    · have he (v) (hv : -(s j/2) ≤ v) : roof h (s + Pi.single j v) r = rest h s j r := by
        rw [roof_single]
        apply max_eq_left
        have hh' : h j ≤ (s j + v) / r := by
          refine (le_div_iff₀ hr).mpr ?_
          linarith only [(lt_div_iff₀ hp).mp hr',hv]
        exact (sub_nonpos.mpr hh').trans (roof_nonneg ..)
      rw [he _ ht, he _ hu, dist_self]
      exact mul_nonneg (abs_nonneg _) dist_nonneg
    · rw [indicator_of_mem (mem_Ici.mpr hr')]
      rw [abs_of_pos (inv_pos.mpr hr), Real.dist_eq, Real.dist_eq, mul_comm, ← div_eq_mul_inv]
      exact roof_lip _ _ _ _ _ hr
  · exact (integrable_indicator_iff measurableSet_Ici).mpr (logHaar_integrableOn_Ici_inv hl)
  · filter_upwards [deriv_roof h s hh j hp] with r hr
    exact hr.sub_const _
end exposure
end OAI.NumberTheory.Beal.Segre
end
end
end
