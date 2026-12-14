import Mathlib

namespace MerelTower

open Module

variable {L : Type} [AddCommGroup L]

private lemma clear_inverse (E : Submodule ℤ (Module.End ℤ L)) [Module.Finite ℤ E] [Module.Free ℤ E]
    (hone : 1 ∈ E) (hmul : ∀ a b : E, a.val * b.val ∈ E)
    (hc : ∀ a b : E, b ≠ 0 → a.val * b.val = 0 → a = 0) (b : E) (hb : b ≠ 0) :
    ∃ a : E, ∃ m : ℤ, m ≠ 0 ∧ a.val * b.val = m • (1 : Module.End ℤ L) := by
  let unit : E := ⟨1,hone⟩
  let F : E × ℤ →+ E := AddMonoidHom.mk'
    (fun p => (⟨p.1.val * b.val, hmul _ _⟩ : E) - p.2 • unit) (by
      rintro ⟨x,i⟩ ⟨y,j⟩
      apply Subtype.ext
      change (x.val+y.val)*b.val - (i+j) • unit.val =
        x.val*b.val - i • unit.val + (y.val*b.val - j • unit.val)
      rw [add_mul,add_smul]
      abel)
  have hi : ¬ Function.Injective F := by
    intro h
    have hl := (LinearMap.range F.toIntLinearMap).finrank_le
    rw [LinearMap.finrank_range_of_inj (show Function.Injective F.toIntLinearMap from h),
      Module.finrank_prod,CommSemiring.finrank_self] at hl
    omega
  have hn : ¬ ∀ p : E × ℤ, F p = 0 → p = 0 :=
    fun h => hi ((injective_iff_map_eq_zero F).mpr h)
  push Not at hn
  obtain ⟨⟨a,m⟩,h,hne⟩ := hn
  have h' : a.val * b.val = m • (1 : Module.End ℤ L) := by
    apply sub_eq_zero.mp
    exact congrArg Subtype.val h
  refine ⟨a,m,?_,h'⟩
  intro hm
  subst m
  rw [zero_smul] at h'
  exact hne (Prod.ext (hc _ _ hb h') rfl)

private lemma augment (E : Submodule ℤ (Module.End ℤ L))
    (hmul : ∀ a b : E, a.val * b.val ∈ E)
    (hi : ∀ b : E, b ≠ 0 → ∃ a : E, ∃ m : ℤ, m ≠ 0 ∧
      a.val * b.val = m • (1 : Module.End ℤ L))
    (W : Submodule ℤ L) [Module.Finite ℤ W] [Module.Free ℤ W] [Module.Finite ℤ E] [Module.Free ℤ E]
    (hw : ∀ a : E, ∀ x ∈ W, a.val x ∈ W)
    (x : L) (hx : ∀ m : ℤ, m ≠ 0 → m • x ∉ W) :
    ∃ V : Submodule ℤ L, (∀ a : E, ∀ z ∈ V, a.val z ∈ V) ∧
      finrank ℤ V = finrank ℤ W + finrank ℤ E := by
  let F : W × E →+ L := AddMonoidHom.mk'
    (fun p => p.1.val + p.2.val x) (by
      rintro ⟨y,a⟩ ⟨z,b⟩
      change (y.val+z.val) + (a.val x+b.val x) = y.val+a.val x+(z.val+b.val x)
      abel)
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y,b⟩ h
    change y.val + b.val x = 0 at h
    have hb : b = 0 := by
      by_contra hb
      obtain ⟨a,m,hm,he⟩ := hi b hb
      apply hx m hm
      have hbx : b.val x ∈ W := by
        rw [eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h : b.val x + y.val = 0)]
        exact W.neg_mem y.property
      have hu : (a.val * b.val) x ∈ W := hw a _ hbx
      rw [he] at hu
      exact hu
    subst b
    exact Prod.ext (Subtype.ext (by simpa using h)) rfl
  refine ⟨LinearMap.range F.toIntLinearMap,?_,?_⟩
  · rintro a _ ⟨⟨y,b⟩,rfl⟩
    refine ⟨(⟨a.val y.val,hw a _ y.property⟩,⟨_,hmul a b⟩),?_⟩
    exact (map_add a.val y.val (b.val x)).symm
  · rw [LinearMap.finrank_range_of_inj
      (show Function.Injective F.toIntLinearMap from hinj), Module.finrank_prod]

lemma divides [Module.Finite ℤ L] [Module.Free ℤ L] (E : Submodule ℤ (Module.End ℤ L))
    [Module.Finite ℤ E] [Module.Free ℤ E] (he : 0 < finrank ℤ E)
    (hone : 1 ∈ E) (hmul : ∀ a b : E, a.val * b.val ∈ E)
    (hc : ∀ a b : E, b ≠ 0 → a.val * b.val = 0 → a = 0) :
    finrank ℤ E ∣ finrank ℤ L := by
  let r := finrank ℤ E
  have step (n : ℕ) : ∀ W : Submodule ℤ L, (∀ a : E, ∀ x ∈ W, a.val x ∈ W) →
      r ∣ finrank ℤ W → finrank ℤ L ≤ finrank ℤ W + n → r ∣ finrank ℤ L := by
    induction n with
    | zero =>
      intro W _ hd h
      rwa [show finrank ℤ L = finrank ℤ W from le_antisymm (by omega) W.finrank_le]
    | succ n ih =>
      intro W hw hd h
      rcases W.finrank_le.eq_or_lt with hh|hh
      · rwa [← hh]
      obtain ⟨x,hx⟩ := W.exists_of_finrank_lt hh
      obtain ⟨V,hv,hk⟩ := augment E hmul (clear_inverse E hone hmul hc) W hw x hx
      have hd' : r ∣ finrank ℤ V := by
        rw [hk]
        exact dvd_add hd (dvd_refl _)
      exact ih V hv hd' (by omega)
  exact step (finrank ℤ L) ⊥ (by simp) (by simp) (by simp)

end MerelTower
