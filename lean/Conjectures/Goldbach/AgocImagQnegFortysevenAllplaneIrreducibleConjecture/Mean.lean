import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Mean.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

/-- A finite positive linear functional. -/
structure Weight (X : Type*) where
  val : (X → ℝ) →ₗ[ℝ] ℝ
  pos : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → 0 ≤ val f

namespace Weight

variable {X Y : Type*}

instance : CoeFun (Weight X) (fun _ => (X → ℝ) → ℝ) := ⟨fun u => u.val⟩

variable (u : Weight X) (f g : X → ℝ)

theorem nonneg (hf : ∀ x, 0 ≤ f x) : 0 ≤ u f := u.pos f hf

theorem congr {f g : X → ℝ} (h : ∀ x, f x = g x) : u f = u g := congrArg u (funext h)

theorem zero : u (fun _ => 0) = 0 := map_zero u.val
theorem add : u (fun x => f x + g x) = u f + u g := map_add u.val f g
theorem sub : u (fun x => f x - g x) = u f - u g := map_sub u.val f g
theorem mul (c : ℝ) : u (fun x => c * f x) = c * u f := map_smul u.val c f
theorem const_mul (c : ℝ) : u (fun x => f x * c) = u f * c := by
  simp only [mul_comm _ c, u.mul]
theorem divide (c : ℝ) : u (fun x => f x / c) = u f / c := by
  simp only [div_eq_mul_inv,u.const_mul]

theorem const (c : ℝ) : u (fun _ => c) = c * u (fun _ => 1) := by
  simpa only [mul_one] using u.mul (fun _ => 1) c

theorem sum {ι : Type*} (s : Finset ι) (F : ι → X → ℝ) :
    u (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, u (F i) := by
  simpa only [← Finset.sum_apply, show (fun f => u f) = u.val from rfl] using map_sum u.val F s

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : u f ≤ u g := by
  have h₀ := u.nonneg (fun x => g x - f x) fun x => sub_nonneg.mpr (h x)
  rwa [u.sub,sub_nonneg] at h₀

theorem abs : |u f| ≤ u (fun x => |f x|) := by
  rw [abs_le]
  refine ⟨neg_le.mp ?_,u.mono fun _ => le_abs_self _⟩
  rw [← neg_one_mul, ← u.mul]
  exact u.mono (f:=fun x => (-1) * f x) (g:=fun x => |f x|)
      (fun x => by simpa only [neg_one_mul] using neg_le_abs (f x))

def On (P : X → Prop) : Prop :=
  ∀ f g : X → ℝ, (∀ x, P x → f x ≤ g x) → u f ≤ u g

theorem On.congr {P : X → Prop} {u : Weight X} (h : u.On P)
    {f g : X → ℝ} (he : ∀ x, P x → f x = g x) : u f = u g :=
  le_antisymm (h f g fun x hx => (he x hx).le) (h g f fun x hx => (he x hx).ge)

def weighted (s : Finset X) (w : X → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) : Weight X where
  val := {
    toFun := fun f => ∑ x ∈ s, w x * f x
    map_add' := by intro x y; simp only [Pi.add_apply,mul_add,sum_add_distrib]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _ }
  pos := by
    intro f hf
    exact sum_nonneg fun x hx => mul_nonneg (hw x hx) (hf x)

def counting (s : Finset X) : Weight X := weighted s (fun _ => 1) (by simp)

theorem count (s : Finset X) : counting s f = ∑ x ∈ s, f x := by
  change (∑ x ∈ s, 1 * f x) = _
  simp

theorem count_on (s : Finset X) : (counting s).On (· ∈ s) := by
  intro f g h
  rw [count,count]
  exact sum_le_sum h

def pull (v : X → Y) : Weight Y where
  val := {
    toFun := fun f => u (fun x => f (v x))
    map_add' := by intro f g; exact u.add _ _
    map_smul' := by intro c f; exact u.mul _ c }
  pos := fun f hf => u.nonneg _ (fun x => hf (v x))

def scale (c : ℝ) (hc : 0 ≤ c) : Weight X where
  val := c • u.val
  pos := fun f hf => mul_nonneg hc (u.pos f hf)

def restrict (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) : Weight X where
  val := {
    toFun := fun f => u (fun x => w x * f x)
    map_add' := by intro f g; simp only [Pi.add_apply,mul_add,u.add]
    map_smul' := by
      intro c f
      simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul, ← u.mul]
      exact u.congr fun i => mul_left_comm _ _ _ }
  pos := fun f hf => u.nonneg _ fun i => mul_nonneg (hw i) (hf i)

end Weight
end Disc47
