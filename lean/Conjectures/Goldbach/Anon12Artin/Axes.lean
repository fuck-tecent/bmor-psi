import Conjectures.Goldbach.Anon12Artin.GaussianMod

namespace Conjectures.Goldbach.Anon12Artin_aux.Ray

open QuadraticAlgebra Selberg

noncomputable section

variable {n : ℕ}

lemma unit_re (u : (Res n)ˣ) (h : u.val.im = 0) : IsUnit u.val.re := by
  have hn := isUnit_iff_norm_isUnit.mp u.isUnit
  simpa [res_norm,h] using hn

lemma unit_im (u : (Res n)ˣ) (h : u.val.re = 0) : IsUnit u.val.im := by
  have hn := isUnit_iff_norm_isUnit.mp u.isUnit
  simpa [res_norm,h] using hn

def axis (either : Bool) (n : ℕ) : Subgroup (Res n)ˣ where
  carrier := {u | u.val.im = 0 ∨ either = true ∧ u.val.re = 0}
  one_mem' := .inl rfl
  mul_mem' := by
    rintro a b (ha | ⟨he,ha⟩) (hb | ⟨hf,hb⟩)
    · exact Or.inl (by simp [ha,hb])
    · exact Or.inr ⟨hf,by simp [ha,hb]⟩
    · exact Or.inr ⟨he,by simp [ha,hb]⟩
    · exact Or.inl (by simp [ha,hb])
  inv_mem' := by
    intro u hu
    have he := congrArg QuadraticAlgebra.im u.val_inv
    rw [QuadraticAlgebra.im_mul] at he
    rcases hu with ha | ⟨ha,hb⟩
    · exact Or.inl ((unit_re u ha).mul_left_cancel (by simpa [ha] using he))
    · exact Or.inr ⟨ha,(unit_im u hb).mul_left_cancel (by simpa [hb] using he)⟩

lemma mem_axis (u : (Res n)ˣ) (either : Bool) :
    u ∈ axis either n ↔ u.val.im = 0 ∨ either = true ∧ u.val.re = 0 := Iff.rfl

def rotate (n : ℕ) : (Res n)ˣ :=
  ⟨⟨0,1⟩,⟨0,-1⟩,by ext <;> simp,by ext <;> simp⟩

def scalar (n : ℕ) : (ZMod n)ˣ →* (Res n)ˣ :=
  Units.map (algebraMap (ZMod n) (Res n)).toMonoidHom

lemma scalar_val (u : (ZMod n)ˣ) : (scalar n u).val = ⟨u.val,0⟩ := rfl

lemma rotate_val (u : (ZMod n)ˣ) : (rotate n * scalar n u).val = ⟨0,u.val⟩ := by
  rw [Units.val_mul,scalar_val]
  ext <;> simp [rotate]

lemma axis_card (either : Bool) (n : ℕ) [NeZero n] :
    Nat.card (axis either n) = (if either = true ∧ n ≠ 1 then 2 else 1) * n.totient := by
  split_ifs with h
  · have : Nontrivial (ZMod n) := by
      have : Fact (1 < n) := ⟨by have := NeZero.ne n; omega⟩
      infer_instance
    let f : Bool × (ZMod n)ˣ → axis either n := fun pt =>
      if pt.1 then ⟨rotate n * scalar n pt.2, (mem_axis _ _).mpr (.inr ⟨h.1,by rw [rotate_val]⟩)⟩
      else ⟨scalar n pt.2,.inl rfl⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨a,u⟩ ⟨b,v⟩ he
        have he' := congrArg (fun w : axis either n => w.val.val) he
        cases a <;> cases b <;> simp only [f,Bool.false_eq_true,ite_false,ite_true,scalar_val,
          rotate_val,QuadraticAlgebra.mk.injEq,true_and,and_true] at he'
        · exact Prod.ext rfl (Units.ext he')
        · exact (u.ne_zero he'.1).elim
        · exact (v.ne_zero he'.1.symm).elim
        · exact Prod.ext rfl (Units.ext he')
      · rintro ⟨u,hu⟩
        rcases (mem_axis _ _).mp hu with ha | ⟨_,hb⟩
        · refine ⟨(false,(unit_re u ha).unit),Subtype.ext (Units.ext ?_)⟩
          exact QuadraticAlgebra.ext rfl ha.symm
        · refine ⟨(true,(unit_im u hb).unit),Subtype.ext (Units.ext ?_)⟩
          change (rotate n * scalar n _).val = u.val
          rw [rotate_val]
          exact QuadraticAlgebra.ext hb.symm rfl
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod,unit_size]
    simp
  · let f : (ZMod n)ˣ → axis either n := fun u => ⟨scalar n u,.inl rfl⟩
    have hf : Function.Bijective f := by
      constructor
      · exact fun _ _ he => Units.ext (congrArg (fun w : axis either n => w.val.val.re) he)
      · rintro ⟨u,hu⟩
        have ha : u.val.im = 0 := by
          rcases (mem_axis _ _).mp hu with ht | ⟨ht,_⟩
          · exact ht
          · have hn : n = 1 := by by_contra hn; exact h ⟨ht,hn⟩
            subst n
            exact Subsingleton.elim ..
        exact ⟨(unit_re u ha).unit,Subtype.ext (Units.ext (QuadraticAlgebra.ext rfl ha.symm))⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), unit_size,one_mul]

abbrev Line (either : Bool) (n : ℕ) := (Res n)ˣ ⧸ axis either n

def line (either : Bool) (n : ℕ) : (Res n)ˣ →* Line either n := QuotientGroup.mk' _

lemma line_eq_one (either : Bool) (u : (Res n)ˣ) :
    line either n u = 1 ↔ u.val.im = 0 ∨ either = true ∧ u.val.re = 0 :=
  QuotientGroup.eq_one_iff _

lemma line_card (either : Bool) (hd : Squarefree n) (hr : ∀ r ∈ n.primeFactors, 3 < r) :
    (Nat.card (Line either n) : ℝ)⁻¹ =
      (if either = true ∧ n ≠ 1 then 2 else 1) * localMass (probability false) n := by
  have : NeZero n := ⟨hd.ne_zero⟩
  have ht : 0 < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))
  have hc := card_mass hd hr
  rw [(axis either n).card_eq_card_quotient_mul_card_subgroup,axis_card] at hc
  change ((↑(Nat.card (Line either n) * _) : ℝ) * _) = _ at hc
  push_cast at hc
  apply inv_eq_of_mul_eq_one_right
  apply mul_right_cancel₀ ht.ne'
  split_ifs at hc ⊢ <;> linarith only [hc]

lemma line_le (either : Bool) (n : ℕ) [NeZero n] : Nat.card (Line either n) ≤ n^2 := by
  have ht := Nat.le_mul_of_pos_right (Nat.card (Line either n)) (Nat.card_pos (α := axis either n))
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup] at ht
  rw [← res_size n]
  exact ht.trans (Nat.card_le_card_of_injective Units.val (fun _ _ => Units.ext))

end

end Conjectures.Goldbach.Anon12Artin_aux.Ray
