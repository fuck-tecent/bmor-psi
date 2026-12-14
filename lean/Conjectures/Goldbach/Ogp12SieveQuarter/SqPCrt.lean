import Conjectures.Goldbach.Ogp12SieveQuarter.SqPEight

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
namespace QRay
open SRay Finset GaussianChen
noncomputable section

def mod8G (S : Finset ℕ) : GaussianInt := ((8 * ∏ p ∈ S,p : ℕ) : GaussianInt)

def proj (S : Finset ℕ) : GMod (mod8G S) →+* GMod (modG S) :=
  gModMap (by rw [mod8G,Nat.cast_mul]; exact dvd_mul_left _ _)

def pt8 (S : Finset ℕ) (x : GMod (mod8G S)) : Pair 8 :=
  pt 8 ((gModMk_surjective (mod8G S) x).choose)

def parts (S : Finset ℕ) (x : GMod (mod8G S)) := (proj S x, pt8 S x)

variable {S : Finset ℕ}

lemma mod8G_ne (hs : ∀ p ∈ S, Nat.Prime p) : mod8G S ≠ 0 := by
  rw [mod8G,Nat.cast_mul]
  exact mul_ne_zero (by norm_num) (modG_ne hs)

lemma proj_mk (S : Finset ℕ) (w : GaussianInt) :
    proj S (gModMk (mod8G S) w) = gModMk (modG S) w := rfl

lemma pt8_mk (S : Finset ℕ) (w : GaussianInt) :
    pt8 S (gModMk (mod8G S) w) = pt 8 w := by
  apply (pt_eq _ _ _).mpr
  apply (div_coord 8 _).mp
  apply dvd_trans _ (gModMk_eq_iff.mp ((gModMk_surjective (mod8G S) _).choose_spec))
  rw [mod8G,Nat.cast_mul]
  exact dvd_mul_right _ _

lemma pt8_mul (x y : GMod (mod8G S)) :
    pt8 S (x*y) = times (pt8 S x) (pt8 S y) := by
  obtain ⟨x,rfl⟩ := gModMk_surjective _ x
  obtain ⟨y,rfl⟩ := gModMk_surjective _ y
  rw [← map_mul,pt8_mk,pt8_mk,pt8_mk,pt_mul]

lemma pt8_one (S : Finset ℕ) : pt8 S 1 = (1,0) := by
  rw [← map_one (gModMk (mod8G S)),pt8_mk,pt_one]

lemma parts_inj (h : Nat.Coprime 8 (∏ p ∈ S,p)) : Function.Injective (parts S) := by
  intro x y he
  obtain ⟨x,rfl⟩ := gModMk_surjective _ x
  obtain ⟨y,rfl⟩ := gModMk_surjective _ y
  rw [parts,parts,Prod.mk.injEq,proj_mk,proj_mk,pt8_mk,pt8_mk,gModMk_eq_iff,modG,div_coord,pt_eq] at he
  have hd (n : ℤ) (h₈ : ((8:ℕ):ℤ) ∣ n) (h₁ : ((∏ p ∈ S,p:ℕ):ℤ) ∣ n) :
      ((8 * ∏ p ∈ S,p:ℕ):ℤ) ∣ n :=
    Int.natCast_dvd.mpr (h.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h₈) (Int.natCast_dvd.mp h₁))
  rw [gModMk_eq_iff,mod8G,div_coord]
  exact ⟨hd _ he.2.1 he.1.1,hd _ he.2.2 he.1.2⟩

lemma parts_bij (hs : ∀ p ∈ S, Nat.Prime p) (h : Nat.Coprime 8 (∏ p ∈ S,p)) :
    Function.Bijective (parts S) := by
  let : Fintype (GMod (mod8G S)) := fintypeGMod (mod8G_ne hs)
  let : Fintype (GMod (modG S)) := fintypeGMod (modG_ne hs)
  apply (Fintype.bijective_iff_injective_and_card (parts S)).mpr
  refine ⟨parts_inj h,?_⟩
  rw [Fintype.card_prod,card_gMod (mod8G_ne hs),card_gMod (modG_ne hs),
    mod8G,modG,gnorm_natCast,gnorm_natCast]
  simp only [Pair,Fintype.card_prod,ZMod.card]
  ring

lemma unit_proj (x : (GMod (mod8G S))ˣ) : unit8 (pt8 S x.val) := by
  have h := congrArg (fun z => parity (nrm (pt8 S z))) x.val_inv
  change parity (nrm (pt8 S (x.val*x.inv))) = parity (nrm (pt8 S 1)) at h
  rw [pt8_mul,nrm_times,map_mul,pt8_one] at h
  intro hn
  rw [hn,zero_mul] at h
  simp [nrm] at h

lemma unit_glue (hs : ∀ p ∈ S, Nat.Prime p) (h : Nat.Coprime 8 (∏ p ∈ S,p))
    (x : GMod (mod8G S)) (hx : IsUnit (proj S x)) (hy : unit8 (pt8 S x)) : IsUnit x := by
  obtain ⟨y,he⟩ := unit8_inv _ hy
  obtain ⟨z,hz⟩ := (parts_bij hs h).2 (hx.unit.inv,y)
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hz
  have he' : x*z = 1 := by
    apply parts_inj h
    apply Prod.ext
    · change proj S (x*z) = proj S 1
      rw [map_mul,h₁,map_one]
      exact hx.unit.val_inv
    · change pt8 S (x*z) = pt8 S 1
      rw [pt8_mul,h₂,he,pt8_one]
  exact ⟨⟨x,z,he',(mul_comm _ _).trans he'⟩,rfl⟩

lemma parts_card (hs : ∀ p ∈ S, Nat.Prime p) (h : Nat.Coprime 8 (∏ p ∈ S,p))
    (A : GMod (modG S) → Prop) (B : Pair 8 → Prop) (hb : ∀ x, B x → unit8 x) :
    Nat.card {u : (GMod (mod8G S))ˣ // A (proj S u.val) ∧ B (pt8 S u.val)} =
      Nat.card {u : (GMod (modG S))ˣ // A u.val} * Nat.card {v : Pair 8 // B v} := by
  let F : {u : (GMod (mod8G S))ˣ // A (proj S u.val) ∧ B (pt8 S u.val)} →
      {u : (GMod (modG S))ˣ // A u.val} × {v : Pair 8 // B v} :=
    fun u => (⟨Units.map (proj S).toMonoidHom u.val,u.property.1⟩,
      ⟨pt8 S u.val.val,u.property.2⟩)
  have hf : Function.Bijective F := by
    constructor
    · intro u v e
      apply Subtype.ext
      apply Units.ext
      apply parts_inj h
      exact Prod.ext (congrArg (fun t => t.1.val.val) e) (congrArg (fun t => t.2.val) e)
    · rintro ⟨u,v⟩
      obtain ⟨x,hx⟩ := (parts_bij hs h).2 (u.val.val,v.val)
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hx
      have hu : IsUnit (proj S x) := h₁.symm ▸ u.val.isUnit
      have hv : unit8 (pt8 S x) := h₂.symm ▸ hb _ v.property
      have hw := unit_glue hs h x hu hv
      refine ⟨⟨hw.unit,?_⟩,?_⟩
      · rw [hw.unit_spec,h₁,h₂]
        exact ⟨u.property,v.property⟩
      · apply Prod.ext
        · apply Subtype.ext
          apply Units.ext
          change proj S hw.unit.val = u.val.val
          rw [hw.unit_spec,h₁]
        · apply Subtype.ext
          change pt8 S hw.unit.val = v.val
          rw [hw.unit_spec,h₂]
  rw [Nat.card_congr (Equiv.ofBijective F hf),Nat.card_prod]

lemma all_card (hs : ∀ p ∈ S, Nat.Prime p) (h : Nat.Coprime 8 (∏ p ∈ S,p)) :
    Nat.card (GMod (mod8G S))ˣ = Nat.card (GMod (modG S))ˣ * 32 := by
  have ht := parts_card hs h (fun _ => True) unit8 (fun _ hu => hu)
  let e : (GMod (mod8G S))ˣ ≃ {u : (GMod (mod8G S))ˣ // True ∧ unit8 (pt8 S u.val)} :=
    ⟨fun u => ⟨u,trivial,unit_proj u⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  let d : (GMod (modG S))ˣ ≃ {u : (GMod (modG S))ˣ // True} :=
    ⟨fun u => ⟨u,trivial⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_congr d]
  rwa [unit8_card] at ht

end
end QRay
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
