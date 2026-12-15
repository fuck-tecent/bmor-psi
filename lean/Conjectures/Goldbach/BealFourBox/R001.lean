import Mathlib
import Conjectures.Goldbach.BealFourBox.W001
import Conjectures.Goldbach.BealFourBox.W002

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.WindowPrice.CostReduction
section
namespace OAI.NumberTheory.Beal.WindowPrice.Unbill
section
variable {ι : Type} {u : Ultrafilter ι}
variable {x y : ℝ} {a b : Asymptotic u}
theorem le (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    a ≤ b → x ≤ y := by rw [← h, ← k, Asymptotic.const_le]; exact id
theorem eq (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    a = b → x = y := by rw [← h, ← k, Asymptotic.const_inj]; exact id
theorem refl (u : Ultrafilter ι) (x : ℝ) : Asymptotic.const u x = Asymptotic.const u x := rfl
theorem zero (u : Ultrafilter ι) : Asymptotic.const u 0 = 0 := map_zero _
theorem add (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    Asymptotic.const u (x + y) = a + b := by rw [map_add, h, k]
theorem sub (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    Asymptotic.const u (x - y) = a - b := by rw [map_sub, h, k]
theorem neg (h : Asymptotic.const u x = a) :
    Asymptotic.const u (-x) = -a := by rw [map_neg, h]
theorem left (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (c * x) = c • a := by rw [Asymptotic.const_mul, h]
theorem right (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (x * c) = c • a := by rw [mul_comm, left c h]
theorem div (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (x / c) = c⁻¹ • a := by rw [div_eq_mul_inv, right _ h]
theorem sum {α : Type*} (s : Finset α) {x : α → ℝ} {a : α → Asymptotic u}
    (h : ∀ i, Asymptotic.const u (x i) = a i) :
    Asymptotic.const u (∑ i ∈ s, x i) = ∑ i ∈ s, a i := by simp only [map_sum, h]
end
end OAI.NumberTheory.Beal.WindowPrice.Unbill
end

-- OAI.NumberTheory.Beal.WindowPrice.Price
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
namespace TestPrice.At
variable {b : TestPrice K} (hb : b.At v κ)
include hb
theorem cost_congr {t t' : Test K A}
    (h : ∀ L : ScaledModel v κ, t.read L = t'.read L) :
    b.cost t = b.cost t' := by
  refine TestPrice.transferEq (hb) _ _ (.cost _) (.cost _) ?_
  intro L
  exact L.testPrice_congr (h L)
variable [pr : Profiles]
include pr
theorem cost_le {t t' : Test K A}
    (h : ∀ L : ScaledModel v κ, t.read L ≤ t'.read L) :
    b.cost t ≤ b.cost t' := by
  refine TestPrice.transferLE (hb) _ _ (.cost _) (.cost _) ?_
  intro L
  exact L.testPrice_le (h L)
theorem cost_le_of_ub {t t' : Test K A} {c : ℝ}
    (h : ∀ L : ScaledModel v κ, (t.read L).UB (t'.read L) (Asymptotic.const L.U c)) :
    b.cost t ≤ b.cost t' + c := by
  refine TestPrice.transferLE (hb) _ _ (.cost _) (.add (.cost _) (.const _)) ?_
  intro L
  exact L.testPrice_le_of_ub (h L)
theorem cost_zero : b.cost (0 : Test K A) = 0 := by
  refine TestPrice.transferEq (hb) _ _ (.cost _) (.const 0) ?_
  intro L
  refine Unbill.eq (L.const_testPrice _) (Unbill.zero L.U) ?_
  simp
theorem cost_nonneg (t : Test K A) : 0 ≤ b.cost t :=
  hb.cost_zero (A := A) ▸ hb.cost_le (by simp)
theorem cost_mono {t t' : Test K A} (h : t ≤ t') : b.cost t ≤ b.cost t' := by
  obtain ⟨x, rfl⟩ := exists_add_of_le h
  exact hb.cost_le (by simp)
theorem cost_interp {t₀ t₁ t : Test K A} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ L : ScaledModel v κ, Read.Interp s (t₀.read L) (t₁.read L) (t.read L)) :
    b.cost t ≤ (1-s)*b.cost t₀ + s*b.cost t₁ := by
  refine TestPrice.transferLE (hb) _ _ (.cost _) (.add (.const_mul (1-s) (.cost t₀)) (.const_mul s (.cost t₁))) ?_
  intro L
  refine Unbill.le (L.const_testPrice t) (Unbill.add (Unbill.left (1-s) (L.const_testPrice t₀)) (Unbill.left s (L.const_testPrice t₁))) ?_
  exact (h L).cost hs
theorem cost_pi {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
    (t : ∀ i, Test K (A i)) :
    b.cost (∑ i, (t i).pull (show (Env.pi A).Local (A i) (fun x => x i) from
        fun _ _ _ h => h i)) = ∑ i, b.cost (t i) := by
  refine TestPrice.transferEq (hb) _ _ (.cost _) (.sum Finset.univ (f := fun c i => c.cost (t i)) (fun i _ => .cost (t i))) ?_
  intro L
  refine Unbill.eq (L.const_testPrice _) (Unbill.sum Finset.univ (fun i => L.const_testPrice (t i))) ?_
  simp only [Test.read_sum, Test.read_pull]
  exact Read.cost_pi (fun i => (t i).read L)
variable {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y}
theorem cost_iso {f : Y ≃ X} (hf : E.IsIso A f) (t : Test K A) :
    b.cost (t.pull hf.local) = b.cost t := by
  refine TestPrice.transferEq (hb) _ _ (.cost _) (.cost _) ?_
  intro L
  refine Unbill.eq (L.const_testPrice _) (L.const_testPrice t) ?_
  rw [Test.read_pull]
  exact Read.cost_comap (.of_forall fun _ => hf) _
theorem cost_prod (t : Test K A) (t' : Test K E) :
    b.cost (t.pull Env.local_fst + t'.pull Env.local_snd) = b.cost t + b.cost t' := by
  refine TestPrice.transferEq (hb) _ _ (.cost _) (.add (.cost _) (.cost _)) ?_
  intro L
  refine Unbill.eq (L.const_testPrice _) (Unbill.add (L.const_testPrice t) (L.const_testPrice t')) ?_
  rw [Test.read_add, Test.read_pull, Test.read_pull]
  exact Read.cost_prod ..
theorem cost_fst (t : Test K A) :
    b.cost (t.pull (Env.local_fst (B := E))) = b.cost t := by
  simpa only [map_zero, hb.cost_zero, add_zero] using hb.cost_prod (E := E) t 0
theorem cost_snd (t : Test K E) :
    b.cost (t.pull (Env.local_snd (A := A))) = b.cost t := by
  simpa only [map_zero, hb.cost_zero, zero_add] using hb.cost_prod (A := A) 0 t
end TestPrice.At
end WindowPrice
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.WindowPrice.Mix
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
namespace WindowPrice
open Filter
variable {X : Type} {A : Env X}
namespace Test
inductive Mix (a b : ℝ) : Test K A → Test K A → Test K A → Prop
  | zero : Mix a b 0 0 0
  | run {c : Cmd K A} {h h' H : ℝ} (hle : H ≤ a*h + b*h') :
      Mix a b (run c h) (run c h') (run c H)
  | add {x y z x' y' z'} :
      Mix a b x y z → Mix a b x' y' z' → Mix a b (x+x') (y+y') (z+z')
namespace Mix
omit [NumberField K]
variable {a b : ℝ}
theorem sum {ι : Type*} {s : Finset ι} {x y z : ι → Test K A}
    (h : ∀ i ∈ s, Mix a b (x i) (y i) (z i)) :
    Mix a b (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (by simp [hj]))
theorem scale (x : Test K A) {r s t : ℝ} (h : t = a*r + b*s) :
    Mix a b (x.scale r) (x.scale s) (x.scale t) := by
  induction x using Test.induct with
  | zero => simpa using (Mix.zero (K := K) (A := A) (a := a) (b := b))
  | run =>
    simp only [scale_run, h]
    exact .run (le_of_eq (by ring))
  | add x y hx hy => simpa using hx.add hy
theorem refl (x : Test K A) (s : ℝ) : Mix (1-s) s x x x := by
  simpa using scale (a := 1-s) (b := s) (r := 1) (s := 1) (t := 1) x (by ring)
theorem pad_left (x : Test K A) : Mix 1 1 (x.scale 0) x x := by
  simpa using scale (a := 1) (b := 1) (r := 0) (s := 1) (t := 1) x (by ring)
theorem pad_right (x : Test K A) : Mix 1 1 x (x.scale 0) x := by
  simpa using scale (a := 1) (b := 1) (r := 1) (s := 0) (t := 1) x (by ring)
variable {x y z : Test K A}
theorem pull {Y : Type} {B : Env Y} {f : Y → X} (h : Mix a b x y z)
    (hf : B.Local A f) : Mix a b (x.pull hf) (y.pull hf) (z.pull hf) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | run h => simp only [pull_run]; exact .run h
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy
theorem rescale (h : Mix a b x y z) {a' b' i j : ℝ} (hi : a = a'*i) (hj : b = b'*j) :
    Mix a' b' (x.scale i) (y.scale j) z := by
  induction h with
  | zero => simp only [map_zero]; exact .zero
  | run h => simp only [scale_run]; exact .run (by rw [← mul_assoc, ← hi, ← mul_assoc, ← hj]; exact h)
  | add _ _ hx hy => simp only [map_add]; exact hx.add hy
end Mix
end Test
variable [Finite X] [Nonempty X] {x y z : Test K A} {a s : ℝ}
theorem Test.Mix.interp [L.WindowLaws] (h : Test.Mix (1-s) s x y z)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Read.Interp s (x.read L) (y.read L) (z.read L) := by
  induction h with
  | zero => exact Read.interp_refl s ((0 : Test K A).read L)
  | run h =>
    rw [Test.read_run, Test.read_run, Test.read_run]
    exact Cmd.interp_read L _ hs h
  | add _ _ hx hy => simpa using hx.sup hy
namespace TestPrice.At
variable [Profiles] {b : TestPrice K} (hb : b.At v κ)
include hb
theorem mix (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : Test.Mix (1-s) s x y z) :
    b.cost z ≤ (1-s)*b.cost x + s*b.cost y :=
  hb.cost_interp hs fun L => h.interp L hs
theorem convex_cost {t : ℝ → Test K A}
    (ht : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 →
      Test.Mix (1-s) s (t x) (t y) (t ((1-s)*x + s*y))) :
    ConvexOn ℝ Set.univ (fun x => b.cost (t x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a s ha hs h
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  obtain rfl : a = 1-s := by linarith
  exact hb.mix hs' (ht x y s hs')
theorem continuous_cost {t : ℝ → Test K A}
    (ht : ∀ x y s, s ∈ Set.Icc (0 : ℝ) 1 →
      Test.Mix (1-s) s (t x) (t y) (t ((1-s)*x + s*y))) :
    Continuous (fun x => b.cost (t x)) :=
  continuousOn_univ.mp ((hb.convex_cost ht).continuousOn isOpen_univ)
end TestPrice.At
theorem Test.read_scale_zero_of [L.WindowLaws]
    (hx : x.All (fun w => w.slope v κ = 0)) :
    (x.scale 0).read L = ⊥ := by
  induction x using Test.induct2 <;> simp_all
theorem Test.Pure.read_scale_zero [L.WindowLaws] (hx : x.Pure) :
    (x.scale 0).read L = ⊥ :=
  Test.read_scale_zero_of L fun _ _ _ h => Win.slope_one (hx _ _ _ h).1
theorem Test.read_scale_zero (L : ScaledModel v 0) [L.WindowLaws] (x : Test K A) :
    (x.scale 0).read L = ⊥ :=
  Test.read_scale_zero_of L fun _ _ _ _ => Win.slope_zero _
namespace GHZSystem
variable [Profiles] (P : GHZSystem K)
theorem C_scale_nonneg (ha : 0 ≤ a) (x : Test K A) :
    P.C.cost (x.scale a) = a * P.C.cost x := by
  rcases ha.eq_or_lt with rfl | h
  · refine TestPrice.transferEq (P.C_transfer) _ _ (.cost _) (.const_mul 0 (.cost x)) ?_
    intro L
    rw [zero_mul]
    refine Unbill.eq (L.const_testPrice _) (Unbill.zero L.U) ?_
    rw [x.read_scale_zero, Read.cost_bot]
  · exact P.C_scale h x
theorem C_mix (ha : 0 ≤ a) (hs : 0 ≤ s) (h : Test.Mix a s x y z) :
    P.C.cost z ≤ a*P.C.cost x + s*P.C.cost y := by
  have h' := P.C_transfer.mix (s := 1/2) (by constructor <;> norm_num)
    (h.rescale (i := 2*a) (j := 2*s) (by ring) (by ring))
  rw [P.C_scale_nonneg (by positivity), P.C_scale_nonneg (by positivity)] at h'
  exact h'.trans_eq (by ring)
theorem C_add_scale_zero (x y : Test K A) :
    P.C.cost (x + y.scale 0) = P.C.cost x :=
  P.C_transfer.cost_congr (by intro L; rw [Test.read_add, y.read_scale_zero, sup_bot_eq])
theorem C_scale_zero_add (x y : Test K A) :
    P.C.cost (x.scale 0 + y) = P.C.cost y := by
  rw [add_comm, P.C_add_scale_zero]
theorem C_add_le (x y : Test K A) :
    P.C.cost (x+y) ≤ P.C.cost x + P.C.cost y := by
  simpa only [one_mul, C_add_scale_zero, C_scale_zero_add] using
    P.C_mix zero_le_one zero_le_one
      ((Test.Mix.pad_right x).add (Test.Mix.pad_left y))
end GHZSystem
end WindowPrice
end OAI.NumberTheory.Beal
end
end
end
