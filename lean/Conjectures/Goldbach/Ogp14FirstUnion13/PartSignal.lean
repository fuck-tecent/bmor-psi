import Conjectures.Goldbach.Ogp14FirstUnion13.PartShape

-- Adapted from the local Ogp14SixEnergy PartGlobal.
open OAI.NumberTheory.Transcendence Arith Local
open Artin ArtinLines FiniteLevel Filter DivisionAux
open scoped Classical
noncomputable section
namespace SixFields.Kummer

-- A character trivial on every inertia group cuts out a number field
-- of absolute discriminant one.
lemma char_trivial {F : Type} [Monoid F] (χ : GQ →* F)
    (hc : IsLocallyConstant χ)
    (hu : ∀ p : Nat.Primes, UnramifiedAt p (fun σ => χ σ = 1)) :
    ∀ σ, χ σ = 1 := by
  obtain ⟨L,hL,hker⟩ := exists_GK_eq χ.ker (hc {1})
  have hn : Module.finrank ℚ L = 1 := by
    have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
    by_contra hne
    have hd := NumberField.abs_discr_gt_two (K := L) (by omega)
    rw [← Int.natCast_natAbs] at hd
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd
      (show (NumberField.discr L).natAbs ≠ 1 by omega)
    let : Fact p.Prime := ⟨hp⟩
    apply (not_dvd_discr_iff p L).mpr _ (Int.natCast_dvd.mpr hpd)
    intro ι s hs
    rw [mem_localGal,hker,MonoidHom.mem_ker]
    exact hu ⟨p,hp⟩ ι s hs
  rw [← index_GK,hker,Subgroup.index_eq_one,MonoidHom.ker_eq_top_iff] at hn
  rw [hn]
  exact fun _ => rfl

variable {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 6 l)

structure Signal (ι : EmbP l) (χ : GQ →* ZMod l.val) : Prop where
  lc : IsLocallyConstant χ
  at_l : ∀ s ∈ inertia l.val, χ (resQ ι s) = 1
  unip : ∀ σ, (∀ x, L.g σ (L.g σ x - x) = L.g σ x - x) → χ σ = 1
  fixed : ∀ σ, χ σ = 1 → ∃ x ≠ 0, L.g σ x = x

-- This treats a subspace and a quotient at once. In either case,
-- a unit eigenvalue on a one-dimensional factor gives a fixed vector.
set_option maxHeartbeats 800000 in
lemma subquot_character (ι : EmbP l) (Y Z : Submodule (ZMod l.val) (V l.val))
    (hY : ∀ σ : GQ, ∀ x ∈ Y, L.g σ x ∈ Y)
    (hZ : ∀ σ : GQ, ∀ x ∈ Z, L.g σ x ∈ Z)
    (hd : Z = ⊥ ∨ Y = ⊤)
    (v : V l.val) (hv : v ∈ Y) (hz : v ∉ Z)
    (hspan : ∀ x ∈ Y, ∃ a : ZMod l.val, x - a • v ∈ Z)
    (hi : ∀ s ∈ inertia l.val, L.g (resQ ι s) v - v ∈ Z) :
    ∃ χ, Signal L ι χ := by
  choose c hc using fun σ => hspan _ (hY σ v hv)
  have nv : Z.mkQ v ≠ 0 := fun h => hz ((Submodule.Quotient.mk_eq_zero Z).mp h)
  have he (σ : GQ) : Z.mkQ (L.g σ v) = c σ • Z.mkQ v := by
    rw [← map_smul]
    exact (Submodule.Quotient.eq Z).mpr (hc σ)
  have act (σ : GQ) (x) (hx : x ∈ Y) : Z.mkQ (L.g σ x) = c σ • Z.mkQ x := by
    obtain ⟨a,ha⟩ := hspan x hx
    have h1 : Z.mkQ x = Z.mkQ (a • v) := (Submodule.Quotient.eq Z).mpr ha
    have h2 := hZ σ _ ha
    rw [map_sub,show L.g σ (a • v) = a • L.g σ v from map_smul (linearPart L σ) a v] at h2
    have h3 : Z.mkQ (L.g σ x) = Z.mkQ (a • L.g σ v) := (Submodule.Quotient.eq Z).mpr h2
    rw [h3,map_smul,he,h1,map_smul,smul_comm]
  let χ : GQ →* ZMod l.val := {
    toFun := c
    map_one' := smul_left_injective (ZMod l.val) nv (by
      change c 1 • Z.mkQ v = (1 : ZMod l.val) • Z.mkQ v
      rw [← he,one_linear L _,one_smul])
    map_mul' := fun σ τ => smul_left_injective (ZMod l.val) nv (by
      change c (σ * τ) • Z.mkQ v = (c σ * c τ) • Z.mkQ v
      rw [← he,L.lin,act σ _ (hY τ v hv),he,mul_smul]) }
  refine ⟨χ,?_,?_,?_,?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [L.lc.eventually_eq σ] with τ ht
    have ht' : L.g τ = L.g σ := congrArg Prod.fst ht
    apply smul_left_injective (ZMod l.val) nv
    change c τ • Z.mkQ v = c σ • Z.mkQ v
    rw [← he,← he,ht']
  · intro s hs
    apply smul_left_injective (ZMod l.val) nv
    change c (resQ ι s) • Z.mkQ v = (1 : ZMod l.val) • Z.mkQ v
    rw [← he,one_smul]
    exact (Submodule.Quotient.eq Z).mpr (hi s hs)
  · intro σ hu
    have h := act σ _ (Y.sub_mem (hY σ v hv) hv)
    rw [hu,map_sub,he,← one_smul (ZMod l.val) (Z.mkQ v),← mul_smul,mul_one,← sub_smul,
      ← mul_smul] at h
    have hh := smul_left_injective (ZMod l.val) nv h
    apply sub_eq_zero.mp
    change c σ - 1 = 0
    apply sq_eq_zero_iff.mp
    linear_combination -hh
  · intro σ hσ
    have hm (x) (hx : x ∈ Y) : L.g σ x - x ∈ Z := by
      apply (Submodule.Quotient.eq Z).mp
      change Z.mkQ _ = Z.mkQ _
      rw [act σ x hx,show c σ = 1 from hσ,one_smul]
    rcases hd with h|h
    · refine ⟨v,fun heq => hz (heq.symm ▸ Z.zero_mem),?_⟩
      simpa [h,sub_eq_zero] using hm v hv
    · by_contra! hn
      have hinj : Function.Injective (fun x => L.g σ x - x) := by
        intro x y hh
        by_contra hne
        apply hn (x-y) (sub_ne_zero.mpr hne)
        rw [map_sub]
        change L.g σ x - x = L.g σ y - y at hh
        rw [sub_eq_iff_eq_add.mp hh]
        abel
      obtain ⟨x,hx⟩ := Finite.injective_iff_surjective.mp hinj v
      exact hz (hx ▸ hm x (by rw [h]; trivial))

lemma signal_of_line (ι : EmbP l) (hs : Shape L ι)
    (U : Submodule (ZMod l.val) (V l.val)) (hU : ∀ σ, ∀ x ∈ U, L.g σ x ∈ U)
    (hb : U ≠ ⊥) (ht : U ≠ ⊤) :
    ∃ χ, Signal L ι χ := by
  obtain ⟨J,_,hd,ho⟩ := hs
  have h2 : Module.finrank (ZMod l.val) (V l.val) = 2 := by
    unfold V; rw [Module.finrank_pi,Fintype.card_fin]
  have hr : Module.finrank (ZMod l.val) U = 1 := by
    have := Submodule.finrank_lt ht
    have := mt Submodule.finrank_eq_zero.mp hb
    omega
  by_cases h : J ≤ U
  · obtain ⟨v,hv⟩ : ∃ v, v ∉ U := by
      by_contra! he
      exact ht (top_unique (fun x _ => he x))
    refine subquot_character L ι ⊤ U (fun _ _ _ => trivial) hU (.inr rfl) v
      (by trivial) hv ?_ (fun s hi => h (hd s hi v))
    have hv' : U.mkQ v ≠ 0 := fun heq => hv ((Submodule.Quotient.mk_eq_zero U).mp heq)
    have hr' : Module.finrank (ZMod l.val) (V l.val ⧸ U) = 1 := by
      have := U.finrank_quotient_add_finrank
      omega
    have hm := (finrank_eq_one_iff_of_ne_zero (U.mkQ v) hv').mp hr'
    intro x _
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      (show U.mkQ x ∈ Submodule.span (ZMod l.val) {U.mkQ v} by rw [hm]; trivial)
    exact ⟨a,(Submodule.Quotient.eq U).mp (show U.mkQ x = U.mkQ (a • v) by rw [map_smul,ha])⟩
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  refine subquot_character L ι U ⊥ hU
    (fun σ x hx => by change x = 0 at hx; simp [hx])
    (.inl rfl) v hv hv' ?_ ?_
  · have hm := (finrank_eq_one_iff_of_ne_zero (⟨v,hv⟩ : U)
      (fun e => hv' (congrArg Subtype.val e))).mp hr
    intro x hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
      (show (⟨x,hx⟩ : U) ∈ Submodule.span (ZMod l.val) {(⟨v,hv⟩ : U)} by rw [hm]; trivial)
    exact ⟨a,show x - a • v = 0 from sub_eq_zero.mpr (congrArg Subtype.val ha.symm)⟩
  · intro s hi
    change L.g (resQ ι s) v - v = 0
    by_contra he
    apply h
    intro x hx
    by_cases hz : x = 0
    · rw [hz]; exact U.zero_mem
    obtain ⟨g,hg,hx'⟩ := ho _ (hd s hi v) x hx he hz
    exact hx' ▸ hU _ _ (U.sub_mem (hU _ _ hv) hv)


end SixFields.Kummer
