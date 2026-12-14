import Conjectures.Goldbach.Anon16Fermat5p7.Part023
import Conjectures.Goldbach.Anon16Fermat5p7.Part025

namespace Fermat57.DSeptic
open NumberField Polynomial Module Algebra Fermat57.Descent
open scoped NumberField
local instance dprimeSpan : Fact (Irreducible (septic (5^9))) := ⟨d7_irred⟩

local instance p11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance p23 : Fact (Nat.Prime 23) := ⟨by decide⟩

def select {p : ℕ} (u v w : ZMod p) (s : Bits) : ZMod p :=
  (if s.1 then u else 1) * ((if s.2.1 then v else 1) * (if s.2.2 then w else 1))

private theorem mapped {p : ℕ} [Fact p.Prime] (φ : 𝓞 D7Field →+* ZMod p)
    (h : (32:ZMod p) ≠ 0) (r : ℕ) (hr : φ a = r)
    (v : Vec) (b : ZMod p) (hb : (v.eval32 r : ZMod p) = 32*b) : φ v.int = b := by
  apply mul_left_cancel₀ h
  rw [← hb]
  have hm := congrArg φ v.scale
  simpa only [map_add,map_mul,map_pow,map_ofNat,map_intCast,hr,Vec.eval32,Int.cast_add,
    Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] using hm

private theorem mapped_rep {p : ℕ} (φ : 𝓞 D7Field →+* ZMod p) (u v w : ZMod p)
    (hu : φ V₁.int = u) (hv : φ V₂.int = v) (hw : φ V₃.int = w) (s : Bits) :
    φ (rep s : 𝓞 D7Field) = select u v w s := by
  unfold rep select
  split_ifs <;> simp only [Units.val_mul, Units.val_one, map_mul, map_one, eps₁_val,
    eps₂_val, eps₃_val, hu,hv,hw]

theorem detect3 {s t : Bits} {z : U} (e : rep s = rep t*z^2) : s.2.2 = t.2.2 := by
  obtain ⟨φ⟩ := place3
  have he : (φ a)^7 = 320 := by rw [← map_pow,a_power,map_ofNat]
  have hr : φ a = ((2:ℕ):ZMod 3) :=
    (by decide +kernel : ∀ x : ZMod 3, x^7 = 320 → x = ((2:ℕ):ZMod 3)) _ he
  have h := mapped φ (by decide +kernel) 2 hr
  have hm := mapped_rep φ 1 1 2 (h V₁ _ (by decide +kernel))
    (h V₂ _ (by decide +kernel)) (h V₃ _ (by decide +kernel))
  have eq := congrArg (fun y : U => φ (y:𝓞 D7Field)) e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hm] at eq
  have finiteCheck : ∀ s t : Bits, ∀ y : ZMod 3,
      select 1 1 2 s = select 1 1 2 t * y^2 → s.2.2 = t.2.2 := by decide +kernel
  exact finiteCheck s t _ eq

theorem detect11 {s t : Bits} {z : U} (e : rep s = rep t*z^2) : s.2.1 = t.2.1 := by
  obtain ⟨φ⟩ := place11
  have he : (φ a)^7 = 320 := by rw [← map_pow,a_power,map_ofNat]
  have hr : φ a = ((1:ℕ):ZMod 11) :=
    (by decide +kernel : ∀ x : ZMod 11, x^7 = 320 → x = ((1:ℕ):ZMod 11)) _ he
  have h := mapped φ (by decide +kernel) 1 hr
  have hm := mapped_rep φ 3 8 9 (h V₁ _ (by decide +kernel))
    (h V₂ _ (by decide +kernel)) (h V₃ _ (by decide +kernel))
  have eq := congrArg (fun y : U => φ (y:𝓞 D7Field)) e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hm] at eq
  have finiteCheck : ∀ s t : Bits, ∀ y : ZMod 11,
      select 3 8 9 s = select 3 8 9 t * y^2 → s.2.1 = t.2.1 := by decide +kernel
  exact finiteCheck s t _ eq

theorem detect23 {s t : Bits} {z : U} (e : rep s = rep t*z^2) : s.1 = t.1 := by
  obtain ⟨φ⟩ := place23
  have he : (φ a)^7 = 320 := by rw [← map_pow,a_power,map_ofNat]
  have hr : φ a = ((20:ℕ):ZMod 23) :=
    (by decide +kernel : ∀ x : ZMod 23, x^7 = 320 → x = ((20:ℕ):ZMod 23)) _ he
  have h := mapped φ (by decide +kernel) 20 hr
  have hm := mapped_rep φ 7 2 1 (h V₁ _ (by decide +kernel))
    (h V₂ _ (by decide +kernel)) (h V₃ _ (by decide +kernel))
  have eq := congrArg (fun y : U => φ (y:𝓞 D7Field)) e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hm] at eq
  have finiteCheck : ∀ s t : Bits, ∀ y : ZMod 23,
      select 7 2 1 s = select 7 2 1 t * y^2 → s.1 = t.1 := by decide +kernel
  exact finiteCheck s t _ eq

theorem rep_independent {s t : Bits} {z : U} (e : rep s = rep t*z^2) : s = t :=
  Prod.ext (detect23 e) (Prod.ext (detect11 e) (detect3 e))

theorem rep_colors : Function.Bijective (fun s : Bits => color (rep s)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro s t he
    obtain ⟨z,hz⟩ := same_color he (rep_norm s) (rep_norm t)
    exact rep_independent hz
  · simp [Bits,Ex,unitRank]

theorem unit_span (x : U) (h : Algebra.norm ℤ (x : 𝓞 D7Field) = 1) :
    ∃ s : Bits, ∃ z : U, x = rep s*z^2 := by
  obtain ⟨s,hs⟩ := rep_colors.2 (color x)
  exact ⟨s,same_color hs.symm h (rep_norm s)⟩

theorem field_span {x : D7Field}
    (h : ∃ u : U, Algebra.norm ℤ (u : 𝓞 D7Field) = 1 ∧
      ∃ y : D7Field, x = ((u:𝓞 D7Field):D7Field) * y^2) :
    ∃ s : Bits, ∃ y : D7Field, x = ((rep s:𝓞 D7Field):D7Field) * y^2 := by
  obtain ⟨u,hu,y,hy⟩ := h
  obtain ⟨s,z,hz⟩ := unit_span u hu
  refine ⟨s,((z:𝓞 D7Field):D7Field)*y,?_⟩
  rw [hy,hz,mul_pow,←mul_assoc]
  rfl

end Fermat57.DSeptic
