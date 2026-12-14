import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Shear

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Matrix Finset
open scoped Classical
noncomputable section
namespace SecondUnion.Geometry.Shear

variable {q t : ℕ} [Fact q.Prime] [Fact t.Prime]

def hasFixed (A : L q) := ∃ x : V q, x ≠ 0 ∧ A.val *ᵥ x = x

abbrev NZ (q : ℕ) := {x : V q // x ≠ 0}

def onNZ (g : L q) (x : NZ q) : NZ q :=
  ⟨g.val *ᵥ x.val, by
    intro h
    have e := congrArg (fun v => (g⁻¹).val *ᵥ v) h
    apply x.property
    simpa only [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec,
      mulVec_zero] using e⟩

lemma onNZ_mul (g h : L q) (x : NZ q) :
    onNZ (g*h) x = onNZ g (onNZ h x) :=
  Subtype.ext (mulVec_mulVec x.val g.val h.val).symm

lemma onNZ_one (x : NZ q) : onNZ 1 x = x := Subtype.ext (one_mulVec x.val)

lemma nz_card : Nat.card (NZ q) = q^2 - 1 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x : V q => x = 0),
    Fintype.card_subtype_eq]
  simp [V,ZMod.card]

lemma nz_inhabited : Nonempty (NZ q) := ⟨⟨1,one_ne_zero⟩⟩

-- Orbit-stabilizer and Burnside for the one nonempty orbit of this action.
lemma count_action {G X : Type} [Group G] [Fintype G] [Nonempty X] [Finite X]
    (f : G → X → X) (ho : ∀ x, f 1 x = x) (hm : ∀ g h x, f (g*h) x = f g (f h x))
    (ht : ∀ x y, ∃ g, f g x = y) :
    Nat.card X ∣ Nat.card G ∧
    (∑ g : G, Nat.card {x : X // f g x = x}) = Nat.card G := by
  let : MulAction G X := { smul := f, one_smul := ho, mul_smul := hm }
  have h : MulAction.IsPretransitive G X := ⟨ht⟩
  obtain ⟨u⟩ := (MulAction.pretransitive_iff_unique_quotient_of_nonempty G X).mp h
  constructor
  · obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have he := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)
    have hX : Nat.card (MulAction.orbit G x) = Nat.card X :=
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun y => ht x y))
    rw [Nat.card_prod,hX] at he
    exact ⟨_,he.symm⟩
  · have he := Nat.card_congr (MulAction.sigmaFixedByEquivOrbitsProdGroup G X)
    rw [Nat.card_sigma,Nat.card_prod,Nat.card_unique,one_mul] at he
    exact he

abbrev fixNZ (g : L q) := {x : NZ q // onNZ g x = x}

lemma fixed_card {g : L q} (h : hasFixed g) :
    q - 1 ≤ Nat.card (fixNZ g) ∧ (g ≠ 1 → Nat.card (fixNZ g) ≤ q-1) := by
  obtain ⟨x,hx,hg⟩ := h
  let f : (ZMod q)ˣ → fixNZ g := fun c =>
    ⟨⟨c.val • x,smul_ne_zero c.ne_zero hx⟩,Subtype.ext (by
      change g.val *ᵥ (c.val • x) = _
      rw [mulVec_smul,hg])⟩
  have hinj : Function.Injective f := fun _ _ he =>
    Units.ext (smul_left_injective (ZMod q) hx (congrArg (fun y => y.val.val) he))
  have hc : Nat.card (ZMod q)ˣ = q - 1 := by rw [Nat.card_eq_fintype_card,ZMod.card_units]
  rw [← hc]
  refine ⟨Nat.card_le_card_of_injective _ hinj,fun hn =>
    Nat.card_le_card_of_surjective f ?_⟩
  intro y
  have hd : D x y.val.val = 0 := by
    by_contra h
    exact hn (eq_one h hg (congrArg Subtype.val y.property))
  obtain ⟨a,ha⟩ := eq_smul hx hd
  have ha' : a ≠ 0 := by
    rintro rfl
    exact y.val.property (ha.trans (zero_smul _ _))
  exact ⟨Units.mk0 a ha',Subtype.ext (Subtype.ext ha.symm)⟩

lemma sum_flag {G : Type} [Fintype G] (P : G → Prop) [DecidablePred P] (a : ℕ) :
    (∑ g : G, if P g then a else 0) = Nat.card {g // P g} * a := by
  rw [← sum_filter, sum_const, smul_eq_mul, Nat.card_eq_fintype_card,Fintype.card_subtype]

lemma freq_one (G : Subgroup (L q)) (h : transitive G) (hd : q ∣ Nat.card G) :
    (q:ℝ)⁻¹ ≤ (Nat.card {g : G // hasFixed g.val} : ℝ) / Nat.card G := by
  have : Nonempty (NZ q) := nz_inhabited
  let := Fintype.ofFinite G
  have htrans (x y : NZ q) : ∃ g : G, onNZ g.val x = y := by
    obtain ⟨g,hg,he⟩ := h _ _ x.property y.property
    exact ⟨⟨g,hg⟩,Subtype.ext he⟩
  obtain ⟨hdiv,hburn⟩ := count_action (fun g : G => onNZ g.val) onNZ_one
    (fun g f => onNZ_mul _ _) htrans
  rw [nz_card] at hdiv
  have hp := (Fact.out : q.Prime)
  have hx : 1 ≤ q ^ 2 := one_le_pow₀ hp.one_le
  have hco : Nat.Coprime q (q^2-1) := by
    rw [hp.coprime_iff_not_dvd]
    intro h
    have h' := Nat.dvd_sub (dvd_pow_self q two_ne_zero) h
    rw [Nat.sub_sub_self hx] at h'
    exact hp.not_dvd_one h'
  have hsize := Nat.le_of_dvd Nat.card_pos (hco.mul_dvd_of_dvd_of_dvd hd hdiv)
  have hbound : Nat.card G ≤ Nat.card {g : G // hasFixed g.val} * (q-1) + (q^2-1) := by
    calc
      _ = ∑ g : G, Nat.card (fixNZ g.val) := hburn.symm
      _ ≤ ∑ g : G, ((if hasFixed g.val then q-1 else 0) +
          (if g = 1 then q^2-1 else 0)) := by
        refine sum_le_sum fun g _ => ?_
        by_cases hg : g = 1
        · rw [ite_eq_left hg, ← nz_card]
          exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
            (Nat.le_add_left _ _)
        rw [ite_eq_right hg,add_zero]
        split
        next hf => exact (fixed_card hf).2 fun e => hg (Subtype.ext e)
        next hf =>
          have : IsEmpty (fixNZ g.val) :=
            ⟨fun x => hf ⟨_,x.val.property,congrArg Subtype.val x.property⟩⟩
          simp
      _ = _ := by rw [sum_add_distrib,sum_flag]; simp
  have hq : 1 < (q:ℝ) := by exact_mod_cast hp.one_lt
  have hG : 0 < (Nat.card G:ℝ) := by exact_mod_cast Nat.card_pos
  have hs : (q:ℝ)*(q^2-1) ≤ Nat.card G := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr hsize
    rwa [Nat.cast_mul,Nat.cast_sub hx,Nat.cast_pow,Nat.cast_one] at hh
  have hb := Nat.cast_le (α := ℝ) |>.mpr hbound
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_sub hx,
    Nat.cast_pow,Nat.cast_one] at hb
  rw [← one_div,div_le_div_iff₀ (by linarith) hG]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hq)
  linarith only [hs,mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ (q:ℝ))]

lemma freq_two (G : Subgroup (L q × L t))
    (h : ∀ x y : V q, ∀ z w : V t, x ≠ 0 → y ≠ 0 → z ≠ 0 → w ≠ 0 →
      ∃ g ∈ G, g.1.val *ᵥ x = y ∧ g.2.val *ᵥ z = w) :
    (Nat.card {g : G // hasFixed g.val.1 ∧ hasFixed g.val.2} : ℝ) / Nat.card G ≤
      1/((q:ℝ)-1)/((t:ℝ)-1) := by
  have : Nonempty (NZ q) := nz_inhabited
  have : Nonempty (NZ t) := nz_inhabited
  let := Fintype.ofFinite G
  let f (g : G) (x : NZ q × NZ t) := (onNZ g.val.1 x.1, onNZ g.val.2 x.2)
  have htrans (x y) : ∃ g, f g x = y := by
    obtain ⟨g,hg,he,he'⟩ := h _ _ _ _ x.1.property y.1.property x.2.property y.2.property
    exact ⟨⟨g,hg⟩,Prod.ext (Subtype.ext he) (Subtype.ext he')⟩
  have hburn := (count_action f (fun x => Prod.ext (onNZ_one _) (onNZ_one _))
    (fun g k x => Prod.ext (onNZ_mul _ _ _) (onNZ_mul _ _ _)) htrans).2
  let P := fun g : G => hasFixed g.val.1 ∧ hasFixed g.val.2
  have hbound : Nat.card {g // P g} * ((q-1)*(t-1)) ≤ Nat.card G := by
    rw [← sum_flag, ← hburn]
    refine sum_le_sum fun g _ => ?_
    split
    next hp =>
      let d : fixNZ g.val.1 × fixNZ g.val.2 → {x // f g x = x} :=
        fun x => ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
      have hd : Function.Injective d := by
        intro x y he
        exact Prod.ext (Subtype.ext (congrArg (fun a => a.val.1) he))
          (Subtype.ext (congrArg (fun a => a.val.2) he))
      have he := Nat.card_le_card_of_injective d hd
      rw [Nat.card_prod] at he
      exact (Nat.mul_le_mul (fixed_card hp.1).1 (fixed_card hp.2).1).trans he
    next => exact Nat.zero_le _
  have hq := (Fact.out : q.Prime)
  have ht := (Fact.out : t.Prime)
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq.one_lt
  have ht' : 1 < (t:ℝ) := by exact_mod_cast ht.one_lt
  have hG : 0 < (Nat.card G:ℝ) := by exact_mod_cast Nat.card_pos
  rw [div_div,div_le_div_iff₀ hG (mul_pos (sub_pos.mpr hq') (sub_pos.mpr ht')),one_mul]
  have hb := Nat.cast_le (α := ℝ) |>.mpr hbound
  rwa [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq.one_le,Nat.cast_sub ht.one_le,Nat.cast_one] at hb

end SecondUnion.Geometry.Shear
end
