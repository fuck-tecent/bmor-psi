import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget_P03
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedRemainder
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression_P02
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.SmoothExplicitFormula.MellinDirichletIdentity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore_P03

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical Topology

open Complex MeasureTheory Set Filter ArithmeticFunction

noncomputable section

private lemma crtUnitLeft_cast_right {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (x : (ZMod m)ˣ) :
    Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom (crtUnitLeft hcop x) = 1 := by
  apply Units.ext
  change ZMod.castHom (dvd_mul_left n m) (ZMod n)
    ((ZMod.chineseRemainder hcop).symm ((x : ZMod m), (1 : ZMod n))) = (1 : ZMod n)
  rw [← chineseRemainder_snd hcop, RingEquiv.apply_symm_apply]

private lemma crtUnitRight_cast_left {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (y : (ZMod n)ˣ) :
    Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom (crtUnitRight hcop y) = 1 := by
  apply Units.ext
  change ZMod.castHom (dvd_mul_right m n) (ZMod m)
    ((ZMod.chineseRemainder hcop).symm ((1 : ZMod m), (y : ZMod n))) = (1 : ZMod m)
  rw [← chineseRemainder_fst hcop, RingEquiv.apply_symm_apply]

private lemma crtUnitRight_cast_right {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (y : (ZMod n)ˣ) :
    Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom (crtUnitRight hcop y) = y := by
  apply Units.ext
  change ZMod.castHom (dvd_mul_left n m) (ZMod n)
    ((ZMod.chineseRemainder hcop).symm ((1 : ZMod m), (y : ZMod n))) = (y : ZMod n)
  rw [← chineseRemainder_snd hcop, RingEquiv.apply_symm_apply]

private lemma crtUnit_mul_decomp {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n)
    (z : (ZMod (m * n))ˣ) :
    crtUnitLeft hcop (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z) *
    crtUnitRight hcop (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z) = z := by
  apply Units.ext
  apply (ZMod.chineseRemainder hcop).injective
  rw [Units.val_mul, map_mul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_mul, chineseRemainder_fst hcop]
    have h1 : ZMod.castHom (dvd_mul_right m n) (ZMod m)
        (crtUnitLeft hcop (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z)).val =
        ZMod.castHom (dvd_mul_right m n) (ZMod m) z.val :=
      congrArg Units.val (crtUnitLeft_cast_left hcop
        (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z))
    have h2 : ZMod.castHom (dvd_mul_right m n) (ZMod m)
        (crtUnitRight hcop (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z)).val = 1 :=
      congrArg Units.val (crtUnitRight_cast_left hcop
        (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z))
    rw [h1, h2, mul_one]
  · simp only [Prod.snd_mul, chineseRemainder_snd hcop]
    have h1 : ZMod.castHom (dvd_mul_left n m) (ZMod n)
        (crtUnitLeft hcop (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z)).val = 1 :=
      congrArg Units.val (crtUnitLeft_cast_right hcop
        (Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z))
    have h2 : ZMod.castHom (dvd_mul_left n m) (ZMod n)
        (crtUnitRight hcop (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z)).val =
        ZMod.castHom (dvd_mul_left n m) (ZMod n) z.val :=
      congrArg Units.val (crtUnitRight_cast_right hcop
        (Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z))
    rw [h1, h2, one_mul]

def coprimeDirichletCharLeft {m n : ℕ} (hcop : Nat.Coprime m n)
    (ψ : DirichletCharacter ℂ (m * n)) : DirichletCharacter ℂ m :=
  MulChar.ofUnitHom (ψ.toUnitHom.comp (crtUnitLeft hcop))

def coprimeDirichletCharRight {m n : ℕ} (hcop : Nat.Coprime m n)
    (ψ : DirichletCharacter ℂ (m * n)) : DirichletCharacter ℂ n :=
  MulChar.ofUnitHom (ψ.toUnitHom.comp (crtUnitRight hcop))

theorem coprimeDirichletCharMul_eval_nat {m n : ℕ}
    (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n)
    {a : ℕ} (ha : Nat.Coprime a (m * n)) :
    coprimeDirichletCharMul χ₁ χ₂ (a : ZMod (m * n)) = χ₁ (a : ZMod m) * χ₂ (a : ZMod n) := by
  unfold coprimeDirichletCharMul
  simp only [MulChar.mul_apply]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a (m * n)).mpr ha
  rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right m n) u,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left n m) u,
    hu, ZMod.cast_natCast (dvd_mul_right m n), ZMod.cast_natCast (dvd_mul_left n m)]

theorem coprimeDirichletCharMul_eval_unit {m n : ℕ}
    (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) (u : (ZMod (m * n))ˣ) :
    coprimeDirichletCharMul χ₁ χ₂ u.val =
      χ₁ (ZMod.castHom (dvd_mul_right m n) (ZMod m) u.val) *
      χ₂ (ZMod.castHom (dvd_mul_left n m) (ZMod n) u.val) := by
  unfold coprimeDirichletCharMul
  simp only [MulChar.mul_apply,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right m n) u,
    DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left n m) u,
    ZMod.castHom_apply]

def coprimeDirichletCharEquiv {m n : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n) :
    DirichletCharacter ℂ m × DirichletCharacter ℂ n ≃ DirichletCharacter ℂ (m * n) where
  toFun p := coprimeDirichletCharMul p.1 p.2
  invFun ψ := (coprimeDirichletCharLeft hcop ψ, coprimeDirichletCharRight hcop ψ)
  left_inv p := by
    rcases p with ⟨χ₁, χ₂⟩
    refine Prod.ext ?_ ?_
    · ext x
      change coprimeDirichletCharLeft hcop (coprimeDirichletCharMul χ₁ χ₂) x.val = χ₁ x.val
      unfold coprimeDirichletCharLeft
      rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe, MonoidHom.comp_apply,
        MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom, coprimeDirichletCharMul_eval_unit]
      have h1 : ZMod.castHom (dvd_mul_right m n) (ZMod m) (crtUnitLeft hcop x).val = x.val :=
        congrArg Units.val (crtUnitLeft_cast_left hcop x)
      have h2 : ZMod.castHom (dvd_mul_left n m) (ZMod n) (crtUnitLeft hcop x).val = 1 :=
        congrArg Units.val (crtUnitLeft_cast_right hcop x)
      rw [h1, h2, map_one, mul_one]
    · ext y
      change coprimeDirichletCharRight hcop (coprimeDirichletCharMul χ₁ χ₂) y.val = χ₂ y.val
      unfold coprimeDirichletCharRight
      rw [MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe, MonoidHom.comp_apply,
        MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom, coprimeDirichletCharMul_eval_unit]
      have h1 : ZMod.castHom (dvd_mul_right m n) (ZMod m) (crtUnitRight hcop y).val = 1 :=
        congrArg Units.val (crtUnitRight_cast_left hcop y)
      have h2 : ZMod.castHom (dvd_mul_left n m) (ZMod n) (crtUnitRight hcop y).val = y.val :=
        congrArg Units.val (crtUnitRight_cast_right hcop y)
      rw [h1, h2, map_one, one_mul]
  right_inv ψ := by
    ext z
    change coprimeDirichletCharMul (coprimeDirichletCharLeft hcop ψ)
      (coprimeDirichletCharRight hcop ψ) z.val = ψ z.val
    rw [coprimeDirichletCharMul_eval_unit]
    set z1 : (ZMod m)ˣ := Units.map (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toMonoidHom z
    set z2 : (ZMod n)ˣ := Units.map (ZMod.castHom (dvd_mul_left n m) (ZMod n)).toMonoidHom z
    have h1 : ZMod.castHom (dvd_mul_right m n) (ZMod m) z.val = z1.val := rfl
    have h2 : ZMod.castHom (dvd_mul_left n m) (ZMod n) z.val = z2.val := rfl
    rw [h1, h2]
    unfold coprimeDirichletCharLeft coprimeDirichletCharRight
    rw [MulChar.ofUnitHom_eq, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe,
      MulChar.equivToUnitHom_symm_coe, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MulChar.toUnitHom_eq, MulChar.coe_equivToUnitHom, MulChar.coe_equivToUnitHom,
      ← map_mul, ← Units.val_mul, crtUnit_mul_decomp hcop z]

theorem coprimeDirichletCharMul_conductor {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : Nat.Coprime m n) (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) :
    (coprimeDirichletCharMul χ₁ χ₂).conductor = χ₁.conductor * χ₂.conductor := by
  have hmn : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  set ψ := coprimeDirichletCharMul χ₁ χ₂
  have hcop_c : Nat.Coprime χ₁.conductor χ₂.conductor :=
    hcop.coprime_dvd_left χ₁.conductor_dvd_level |>.coprime_dvd_right χ₂.conductor_dvd_level
  have hdvd1 : ψ.conductor ∣ χ₁.conductor * χ₂.conductor := by
    have h1 := DirichletCharacter.conductor_mul_dvd_lcm_conductor
      (DirichletCharacter.changeLevel (dvd_mul_right m n) χ₁)
      (DirichletCharacter.changeLevel (dvd_mul_left n m) χ₂)
    rw [DirichletCharacter.conductor_changeLevel χ₁ (dvd_mul_right m n),
      DirichletCharacter.conductor_changeLevel χ₂ (dvd_mul_left n m),
      hcop_c.lcm_eq_mul] at h1
    exact h1
  have hdvd2 : χ₁.conductor * χ₂.conductor ∣ ψ.conductor := by
    set c := ψ.conductor
    set c₁ := Nat.gcd c m
    set c₂ := Nat.gcd c n
    have hc_dvd : c ∣ m * n := ψ.conductor_dvd_level
    have hc_eq : c = c₁ * c₂ := by
      have hg : Nat.gcd c (m * n) = c := Nat.gcd_eq_left hc_dvd
      rw [← hg, hcop.gcd_mul]
    have hc1_dvd : c₁ ∣ m := Nat.gcd_dvd_right c m
    have hc2_dvd : c₂ ∣ n := Nat.gcd_dvd_right c n
    have hcop_c12 : Nat.Coprime c₁ c₂ :=
      hcop.coprime_dvd_left hc1_dvd |>.coprime_dvd_right hc2_dvd
    have hc_ne : c ≠ 0 := by
      intro hc0
      have := (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero).mp hc0
      exact NeZero.ne (m * n) this
    have hc1_ne : NeZero c₁ := ⟨fun h => hc_ne (by rw [hc_eq, h, zero_mul])⟩
    have hc2_ne : NeZero c₂ := ⟨fun h => hc_ne (by rw [hc_eq, h, mul_zero])⟩

    have hsplit : ∃ (ψ₁ : DirichletCharacter ℂ c₁) (ψ₂ : DirichletCharacter ℂ c₂),
        DirichletCharacter.changeLevel (Nat.mul_dvd_mul hc1_dvd hc2_dvd)
          (coprimeDirichletCharMul ψ₁ ψ₂) = ψ := by
      have hcast : ∀ {d : ℕ} (hd : d = c₁ * c₂) (hdmn : d ∣ m * n) (ψ₀ : DirichletCharacter ℂ d),
          DirichletCharacter.changeLevel hdmn ψ₀ = ψ →
          ∃ (ψ₁ : DirichletCharacter ℂ c₁) (ψ₂ : DirichletCharacter ℂ c₂),
            DirichletCharacter.changeLevel (Nat.mul_dvd_mul hc1_dvd hc2_dvd)
              (coprimeDirichletCharMul ψ₁ ψ₂) = ψ := by
        intro d hd hdmn ψ₀ hψ₀
        subst hd
        refine ⟨coprimeDirichletCharLeft hcop_c12 ψ₀, coprimeDirichletCharRight hcop_c12 ψ₀, ?_⟩
        have heq := (coprimeDirichletCharEquiv hcop_c12).right_inv ψ₀
        change coprimeDirichletCharMul (coprimeDirichletCharLeft hcop_c12 ψ₀)
          (coprimeDirichletCharRight hcop_c12 ψ₀) = ψ₀ at heq
        rw [heq]; exact hψ₀
      exact hcast hc_eq hc_dvd ψ.primitiveCharacter ψ.changeLevel_primitiveCharacter
    obtain ⟨ψ₁, ψ₂, hψ_eq⟩ := hsplit
    have hcl_mul :
        DirichletCharacter.changeLevel (Nat.mul_dvd_mul hc1_dvd hc2_dvd)
          (coprimeDirichletCharMul ψ₁ ψ₂) =
        coprimeDirichletCharMul
          (DirichletCharacter.changeLevel hc1_dvd ψ₁)
          (DirichletCharacter.changeLevel hc2_dvd ψ₂) := by
      unfold coprimeDirichletCharMul
      rw [map_mul, ← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans,
        ← DirichletCharacter.changeLevel_trans, ← DirichletCharacter.changeLevel_trans]
    have hmul_eq :
        coprimeDirichletCharMul (DirichletCharacter.changeLevel hc1_dvd ψ₁)
          (DirichletCharacter.changeLevel hc2_dvd ψ₂) = coprimeDirichletCharMul χ₁ χ₂ :=
      hcl_mul.symm.trans hψ_eq
    have hχ₁_eq : DirichletCharacter.changeLevel hc1_dvd ψ₁ = χ₁ := by
      have h := congrArg (coprimeDirichletCharLeft hcop) hmul_eq
      have hl1 : coprimeDirichletCharLeft hcop
          (coprimeDirichletCharMul (DirichletCharacter.changeLevel hc1_dvd ψ₁)
            (DirichletCharacter.changeLevel hc2_dvd ψ₂)) =
          DirichletCharacter.changeLevel hc1_dvd ψ₁ :=
        congrArg Prod.fst ((coprimeDirichletCharEquiv hcop).left_inv
          (DirichletCharacter.changeLevel hc1_dvd ψ₁, DirichletCharacter.changeLevel hc2_dvd ψ₂))
      have hl2 : coprimeDirichletCharLeft hcop (coprimeDirichletCharMul χ₁ χ₂) = χ₁ :=
        congrArg Prod.fst ((coprimeDirichletCharEquiv hcop).left_inv (χ₁, χ₂))
      exact hl1.symm.trans (h.trans hl2)
    have hχ₂_eq : DirichletCharacter.changeLevel hc2_dvd ψ₂ = χ₂ := by
      have h := congrArg (coprimeDirichletCharRight hcop) hmul_eq
      have hr1 : coprimeDirichletCharRight hcop
          (coprimeDirichletCharMul (DirichletCharacter.changeLevel hc1_dvd ψ₁)
            (DirichletCharacter.changeLevel hc2_dvd ψ₂)) =
          DirichletCharacter.changeLevel hc2_dvd ψ₂ :=
        congrArg Prod.snd ((coprimeDirichletCharEquiv hcop).left_inv
          (DirichletCharacter.changeLevel hc1_dvd ψ₁, DirichletCharacter.changeLevel hc2_dvd ψ₂))
      have hr2 : coprimeDirichletCharRight hcop (coprimeDirichletCharMul χ₁ χ₂) = χ₂ :=
        congrArg Prod.snd ((coprimeDirichletCharEquiv hcop).left_inv (χ₁, χ₂))
      exact hr1.symm.trans (h.trans hr2)
    have h1 : χ₁.conductor ∣ c₁ := by
      rw [← hχ₁_eq, DirichletCharacter.conductor_changeLevel]; exact ψ₁.conductor_dvd_level
    have h2 : χ₂.conductor ∣ c₂ := by
      rw [← hχ₂_eq, DirichletCharacter.conductor_changeLevel]; exact ψ₂.conductor_dvd_level
    rw [hc_eq]
    exact Nat.mul_dvd_mul h1 h2
  exact Nat.dvd_antisymm hdvd1 hdvd2

theorem coprimeDirichletCharMul_isPrimitive_iff {m n : ℕ} [NeZero m] [NeZero n]
    (hcop : Nat.Coprime m n) (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) :
    (coprimeDirichletCharMul χ₁ χ₂).IsPrimitive ↔ χ₁.IsPrimitive ∧ χ₂.IsPrimitive := by
  simp only [DirichletCharacter.isPrimitive_def, coprimeDirichletCharMul_conductor hcop]
  constructor
  · intro heq
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have h1 : χ₁.conductor ≤ m := Nat.le_of_dvd hm_pos χ₁.conductor_dvd_level
    have h2 : χ₂.conductor ≤ n := Nat.le_of_dvd hn_pos χ₂.conductor_dvd_level
    have h1_pos : 0 < χ₁.conductor := by
      by_contra h0; have : χ₁.conductor = 0 := by lia
      rw [this, zero_mul] at heq; exact Nat.mul_ne_zero hm_pos.ne' hn_pos.ne' heq.symm
    have h2_pos : 0 < χ₂.conductor := by
      by_contra h0; have : χ₂.conductor = 0 := by lia
      rw [this, mul_zero] at heq; exact Nat.mul_ne_zero hm_pos.ne' hn_pos.ne' heq.symm
    constructor
    · by_contra hne
      have hlt : χ₁.conductor < m := lt_of_le_of_ne h1 hne
      have : χ₁.conductor * χ₂.conductor < m * n :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt h2_pos) (Nat.mul_le_mul_left m h2)
      lia
    · by_contra hne
      have hlt : χ₂.conductor < n := lt_of_le_of_ne h2 hne
      have : χ₁.conductor * χ₂.conductor < m * n :=
        lt_of_le_of_lt (Nat.mul_le_mul_right χ₂.conductor h1) (Nat.mul_lt_mul_of_pos_left hlt hm_pos)
      lia
  · rintro ⟨h1, h2⟩; rw [h1, h2]

lemma zmod_eq_iff_dvd_natAbs {ℓ p q : ℕ} :
    (p : ZMod ℓ) = (q : ZMod ℓ) ↔ ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) := by
  rw [← Int.natCast_dvd]
  have h1 : ((p : ZMod ℓ) = (q : ZMod ℓ)) ↔ (((p : ℤ) - (q : ℤ) : ℤ) : ZMod ℓ) = 0 := by
    push_cast; rw [sub_eq_zero]
  rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem sum_primitive_char_prod_primes (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime)
    {p q : ℕ} (hp : Nat.Coprime p (∏ ℓ ∈ U, ℓ)) (hq : Nat.Coprime q (∏ ℓ ∈ U, ℓ)) :
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ))).filter (·.IsPrimitive),
        ψ (p : ZMod (∏ ℓ ∈ U, ℓ)) * star (ψ (q : ZMod (∏ ℓ ∈ U, ℓ))) =
      ∏ ℓ ∈ U, (if ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1) := by
  induction U using Finset.induction_on with
  | empty =>
    change ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive),
        ψ (p : ZMod 1) * star (ψ (q : ZMod 1)) = 1
    have h1 : (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive) = {1} := by
      ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; exact Subsingleton.elim ψ 1
      · rintro rfl
        rw [DirichletCharacter.isPrimitive_def]
        exact DirichletCharacter.conductor_one
    rw [h1, Finset.sum_singleton]
    have hu_p : IsUnit (p : ZMod 1) := (ZMod.isUnit_iff_coprime p 1).mpr (Nat.coprime_one_right p)
    have hu_q : IsUnit (q : ZMod 1) := (ZMod.isUnit_iff_coprime q 1).mpr (Nat.coprime_one_right q)
    rw [MulChar.one_apply hu_p, MulChar.one_apply hu_q]; simp
  | @insert ℓ s hℓs ih =>
    have hℓ_pr : ℓ.Prime := hU ℓ (Finset.mem_insert_self ℓ s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr => hU r (Finset.mem_insert_of_mem hr)
    have hcop_ℓs : Nat.Coprime ℓ (∏ r ∈ s, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hℓ_pr (hs_pr r hr)).mpr (fun heq => hℓs (heq ▸ hr))
    have hprod_eq : ∏ r ∈ insert ℓ s, r = ℓ * ∏ r ∈ s, r := Finset.prod_insert hℓs
    have hℓ_ne : NeZero ℓ := ⟨hℓ_pr.ne_zero⟩
    have hs_ne : NeZero (∏ r ∈ s, r) := ⟨(prod_primes_pos hs_pr).ne'⟩
    have hFact : Fact ℓ.Prime := ⟨hℓ_pr⟩
    rw [hprod_eq] at hp hq
    have hp_ℓ : Nat.Coprime p ℓ := hp.coprime_dvd_right (dvd_mul_right ℓ _)
    have hp_s : Nat.Coprime p (∏ r ∈ s, r) := hp.coprime_dvd_right (dvd_mul_left _ ℓ)
    have hq_ℓ : Nat.Coprime q ℓ := hq.coprime_dvd_right (dvd_mul_right ℓ _)
    have hq_s : Nat.Coprime q (∏ r ∈ s, r) := hq.coprime_dvd_right (dvd_mul_left _ ℓ)

    have hrew : ∀ {m : ℕ} (hm : m = ℓ * ∏ r ∈ s, r),
        (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (·.IsPrimitive),
            ψ (p : ZMod m) * star (ψ (q : ZMod m))) =
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (ℓ * ∏ r ∈ s, r))).filter (·.IsPrimitive),
            ψ (p : ZMod (ℓ * ∏ r ∈ s, r)) * star (ψ (q : ZMod (ℓ * ∏ r ∈ s, r))) := by
      rintro m rfl; rfl
    rw [hrew hprod_eq, Finset.prod_insert hℓs]

    set Pℓ := (Finset.univ : Finset (DirichletCharacter ℂ ℓ)).filter (·.IsPrimitive)
    set Ps := (Finset.univ : Finset (DirichletCharacter ℂ (∏ r ∈ s, r))).filter (·.IsPrimitive)
    set Pprod := (Finset.univ : Finset (DirichletCharacter ℂ (ℓ * ∏ r ∈ s, r))).filter (·.IsPrimitive)
    have hbij :
        ∑ ψ ∈ Pprod, ψ (p : ZMod (ℓ * ∏ r ∈ s, r)) * star (ψ (q : ZMod (ℓ * ∏ r ∈ s, r))) =
        ∑ pair ∈ Pℓ ×ˢ Ps,
          (pair.1 (p : ZMod ℓ) * star (pair.1 (q : ZMod ℓ))) *
          (pair.2 (p : ZMod (∏ r ∈ s, r)) * star (pair.2 (q : ZMod (∏ r ∈ s, r)))) := by
      symm
      refine Finset.sum_nbij (fun pair : DirichletCharacter ℂ ℓ × DirichletCharacter ℂ (∏ r ∈ s, r) =>
          coprimeDirichletCharMul pair.1 pair.2) ?_ ?_ ?_ ?_
      · intro pair hpair
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpair
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (coprimeDirichletCharMul_isPrimitive_iff hcop_ℓs pair.1 pair.2).mpr
            ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩
      · intro a _ b _ heq
        exact (coprimeDirichletCharEquiv hcop_ℓs).injective heq
      · intro ψ hψ
        have hψ_pr : ψ.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_coe.mp hψ)).2
        set pre := (coprimeDirichletCharEquiv hcop_ℓs).symm ψ
        have heq : coprimeDirichletCharMul pre.1 pre.2 = ψ :=
          (coprimeDirichletCharEquiv hcop_ℓs).apply_symm_apply ψ
        have hpr12 : pre.1.IsPrimitive ∧ pre.2.IsPrimitive :=
          (coprimeDirichletCharMul_isPrimitive_iff hcop_ℓs pre.1 pre.2).mp (heq ▸ hψ_pr)
        exact ⟨pre, Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr12.1⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr12.2⟩⟩), heq⟩
      · intro pair _
        rw [coprimeDirichletCharMul_eval_nat pair.1 pair.2 hp,
          coprimeDirichletCharMul_eval_nat pair.1 pair.2 hq, star_mul']
        ring
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum]
    congr 1
    · obtain ⟨up, hup⟩ := (ZMod.isUnit_iff_coprime p ℓ).mpr hp_ℓ
      obtain ⟨uq, huq⟩ := (ZMod.isUnit_iff_coprime q ℓ).mpr hq_ℓ
      have hsum_ℓ := sum_primitive_char_prime (ℓ := ℓ) up uq
      have hiff : up = uq ↔ ℓ ∣ Int.natAbs ((p : ℤ) - (q : ℤ)) := by
        rw [← Units.val_inj, hup, huq, zmod_eq_iff_dvd_natAbs]
      simp only [hup, huq] at hsum_ℓ
      simpa only [hiff] using hsum_ℓ
    · exact ih hs_pr hp_s hq_s

theorem card_primitive_char_prod_primes (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime) :
    (((Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ))).filter (·.IsPrimitive)).card : ℝ) =
      ∏ ℓ ∈ U, ((ℓ : ℝ) - 2) := by
  have h1 := sum_primitive_char_prod_primes U hU (p := 1) (q := 1) (Nat.coprime_one_left _) (Nat.coprime_one_left _)
  have hlhs :
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ))).filter (·.IsPrimitive),
          ψ (1 : ZMod (∏ ℓ ∈ U, ℓ)) * star (ψ (1 : ZMod (∏ ℓ ∈ U, ℓ))) =
      ((((Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ U, ℓ))).filter (·.IsPrimitive)).card : ℝ) : ℂ) := by
    simp
  have hrhs :
      (∏ ℓ ∈ U, (if ℓ ∣ Int.natAbs ((1 : ℤ) - (1 : ℤ)) then ((ℓ - 2 : ℕ) : ℂ) else -1)) =
      ((∏ ℓ ∈ U, ((ℓ : ℝ) - 2) : ℝ) : ℂ) := by
    simp only [sub_self, Int.natAbs_zero, dvd_zero, ↓reduceIte]
    push_cast
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    have h2 : 2 ≤ ℓ := (hU ℓ hℓ).two_le
    rw [Nat.cast_sub h2, Nat.cast_ofNat]
  simp only [Nat.cast_one] at h1
  rw [hlhs, hrhs] at h1
  exact Complex.ofReal_injective h1

def effDiagFactor (prim : Bool) (U : Finset ℕ) : ℝ :=
  if prim then primDiagFactor U else 1

def effSpaceFactor (prim : Bool) (U : Finset ℕ) : ℝ :=
  if prim then primSpaceFactor U else 1 / (∏ ℓ ∈ U, (ℓ : ℝ))

def effInterpWeight (prim : Bool) (σ : ℝ) (U : Finset ℕ) : ℝ :=
  (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) * (effDiagFactor prim U) ^ (1 - σ) * (effSpaceFactor prim U) ^ σ

theorem effDiagFactor_nonneg (prim : Bool) {U : Finset ℕ} (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) :
    0 ≤ effDiagFactor prim U := by
  cases prim
  · simp [effDiagFactor]
  · exact primDiagFactor_nonneg hU

theorem effSpaceFactor_nonneg (prim : Bool) {U : Finset ℕ} (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) :
    0 ≤ effSpaceFactor prim U := by
  cases prim
  · simp only [effSpaceFactor, Bool.false_eq_true, ↓reduceIte]
    exact div_nonneg zero_le_one (Finset.prod_nonneg fun ℓ hℓ => Nat.cast_nonneg ℓ)
  · exact primSpaceFactor_nonneg hU

theorem effInterpWeight_nonneg (prim : Bool) {σ : ℝ} {U : Finset ℕ} (hU : ∀ ℓ ∈ U, 3 ≤ ℓ) :
    0 ≤ effInterpWeight prim σ U := by
  unfold effInterpWeight
  have h1 : 0 ≤ ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := Finset.prod_nonneg fun ℓ hℓ => by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hU ℓ hℓ
    linarith
  exact mul_nonneg (mul_nonneg h1 (Real.rpow_nonneg (effDiagFactor_nonneg prim hU) _))
    (Real.rpow_nonneg (effSpaceFactor_nonneg prim hU) _)

theorem effInterpWeight_true_eq (σ : ℝ) (U : Finset ℕ) :
    effInterpWeight true σ U = primInterpWeight σ U := rfl

theorem effInterpWeight_false_eq {σ : ℝ} {U : Finset ℕ} :
    effInterpWeight false σ U = (∏ ℓ ∈ U, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ U, (ℓ : ℝ)) ^ (-σ) := by
  unfold effInterpWeight effDiagFactor effSpaceFactor
  simp only [Bool.false_eq_true, ↓reduceIte, Real.one_rpow, mul_one, one_div]
  rw [Real.inv_rpow (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg ℓ), Real.rpow_neg
    (Finset.prod_nonneg fun ℓ _ => Nat.cast_nonneg ℓ)]

end

end BuchstabSwitchingK2.FiniteSlabs
