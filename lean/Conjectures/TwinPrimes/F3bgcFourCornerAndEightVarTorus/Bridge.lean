import Mathlib
import Conjectures.Goldbach.TgfqtShort.ToricWeight
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.Part2AlphaZero
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.Part2AlphaNonzero

/-
Bridge from arbitrary finite field F of characteristic 3 with a nontrivial
additive homomorphism tr : F ->+ ZMod 3 to the Ext 3 d 1 torus exponential
sum bounds alpha_zero_torus_bound and alpha_nonzero_torus_bound.
-/

noncomputable section

namespace F3bgcFourCorner

open Finset Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical BigOperators

section Char3Bridge

def exp3 (r : ZMod 3) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((r.val : ℕ) : ℂ) / 3)

lemma exp3_eq_pow (r : ZMod 3) : exp3 r = (expTwoPiI 3) ^ r.val := by
  rw [exp3, expTwoPiI, ← Complex.exp_nat_mul]
  congr 1; ring

lemma exp3_zero : exp3 0 = 1 := by
  rw [exp3_eq_pow, ZMod.val_zero, pow_zero]

lemma exp3_add (a b : ZMod 3) : exp3 (a + b) = exp3 a * exp3 b := by
  rw [exp3_eq_pow, exp3_eq_pow, exp3_eq_pow, ZMod.val_add]
  have hmod : ∀ n : ℕ, (expTwoPiI 3) ^ (n % 3) = (expTwoPiI 3) ^ n := fun n => by
    conv_rhs => rw [(Nat.div_add_mod n 3).symm, pow_add, pow_mul, expTwoPiI_pow (by decide),
      one_pow, one_mul]
  exact (hmod (a.val + b.val)).trans (pow_add _ _ _)

lemma exp3_neg (r : ZMod 3) : exp3 (-r) = star (exp3 r) := by
  rw [exp3_eq_pow, exp3_eq_pow, star_pow, star_expTwoPiI, inv_pow]
  have h1 : exp3 (-r) * exp3 r = 1 := by rw [← exp3_add, neg_add_cancel, exp3_zero]
  rw [exp3_eq_pow, exp3_eq_pow] at h1
  exact eq_inv_of_mul_eq_one_left h1

lemma exp3_ne_one {r : ZMod 3} (hr : r ≠ 0) : exp3 r ≠ 1 := by
  rw [exp3_eq_pow]
  have hne : expTwoPiI 3 ≠ 1 := expTwoPiI_ne_one (by decide)
  have hlt := r.val_lt
  have h0 : r.val ≠ 0 := fun h => hr ((ZMod.val_eq_zero r).mp h)
  have h12 : r.val = 1 ∨ r.val = 2 := by omega
  rcases h12 with h | h <;> rw [h]
  · simpa using hne
  · intro h2
    have h3 : (expTwoPiI 3) ^ 3 = 1 := expTwoPiI_pow (by decide)
    have h1 : expTwoPiI 3 = 1 := by
      have : (expTwoPiI 3) ^ 2 * expTwoPiI 3 = 1 := by simpa [pow_succ] using h3
      rw [h2, one_mul] at this
      exact this
    exact hne h1

def trChar {F : Type} [Field F] (tr : F →+ ZMod 3) : AddChar F ℂ where
  toFun x := exp3 (tr x)
  map_zero_eq_one' := by rw [map_zero, exp3_zero]
  map_add_eq_mul' x y := by rw [map_add, exp3_add]

lemma trChar_ne_one {F : Type} [Field F] (tr : F →+ ZMod 3) (htr : ∃ x : F, tr x ≠ 0) :
    trChar tr ≠ 1 := by
  obtain ⟨x, hx⟩ := htr
  intro h1
  have := DFunLike.congr_fun h1 x
  exact exp3_ne_one hx this

lemma addChar_sum_eq_zero {F : Type} [Field F] [Fintype F]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ x : F, ψ x = 0 := by
  have hex : ∃ a : F, ψ a ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ (AddChar.ext _ _ h)
  obtain ⟨a, ha⟩ := hex
  have hshift : ψ a * ∑ x : F, ψ x = ∑ x : F, ψ x := by
    rw [mul_sum]
    refine (sum_congr rfl fun x _ => (ψ.map_add_eq_mul a x).symm).trans ?_
    exact Equiv.sum_comp (Equiv.addLeft a) ψ
  have hsub : (ψ a - 1) * ∑ x : F, ψ x = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha)

private lemma addChar_map_sum {G R : Type*} [AddCommMonoid G] [CommMonoid R]
    {ι : Type*} (ψ : AddChar G R) (s : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | cons a s ha ih => rw [sum_cons, prod_cons, AddChar.map_add_eq_mul, ih]

private lemma mem_nz {F : Type} [Field F] [Fintype F] {w : F} :
    w ∈ @Finset.filter F (fun w => w ≠ 0) (Classical.decPred _) Finset.univ ↔ w ≠ 0 := by
  rw [@Finset.mem_filter F (fun w => w ≠ 0) (Classical.decPred _) Finset.univ w]
  exact and_iff_right (mem_univ w)

lemma ksum_inner_real {F : Type} [Field F] [Fintype F] (tr : F →+ ZMod 3) (c k : F) :
    (((∑ w ∈ @Finset.filter F (fun w => w ≠ 0) (Classical.decPred _) Finset.univ,
      trChar tr (c / w + k * w)).re : ℂ)) =
      ∑ w ∈ @Finset.filter F (fun w => w ≠ 0) (Classical.decPred _) Finset.univ,
        trChar tr (c / w + k * w) := by
  set S := ∑ w ∈ @Finset.filter F (fun w => w ≠ 0) (Classical.decPred _) Finset.univ,
    trChar tr (c / w + k * w)
  have hconj : star S = S := by
    dsimp only [S]
    rw [star_sum]
    refine Finset.sum_bij (fun w _ => -w)
      (fun w hw => mem_nz.mpr (neg_ne_zero.mpr (mem_nz.mp hw)))
      (fun _ _ _ _ h => neg_inj.mp h)
      (fun w hw => ⟨-w, mem_nz.mpr (neg_ne_zero.mpr (mem_nz.mp hw)), neg_neg w⟩)
      fun w _ => ?_
    change star (exp3 (tr (c / w + k * w))) = exp3 (tr (c / (-w) + k * (-w)))
    rw [← exp3_neg, ← map_neg]
    congr 2; ring
  have him : S.im = 0 := by
    have h1 := congrArg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at h1
    linarith
  exact Complex.ext rfl him.symm

lemma ksum_inner_zero {F : Type} [Field F] [Fintype F] (tr : F →+ ZMod 3)
    (htr : ∃ x : F, tr x ≠ 0) {c : F} (hc : c ≠ 0) :
    (∑ w ∈ @Finset.filter F (fun w => w ≠ 0) (Classical.decPred _) Finset.univ,
      trChar tr (c / w + 0 * w)) = -1 := by
  have hbij : (∑ w ∈ @Finset.filter F (fun w => w ≠ 0) (Classical.decPred _) Finset.univ,
        trChar tr (c / w + 0 * w)) =
      ∑ u ∈ @Finset.filter F (fun u => u ≠ 0) (Classical.decPred _) Finset.univ, trChar tr u := by
    refine Finset.sum_bij (fun w _ => c / w)
      (fun w hw => mem_nz.mpr (div_ne_zero hc (mem_nz.mp hw)))
      (fun w₁ hw₁ w₂ hw₂ h => by
        have h1 := mem_nz.mp hw₁
        have h2 := mem_nz.mp hw₂
        exact (mul_left_cancel₀ hc ((div_eq_div_iff h1 h2).mp h)).symm)
      (fun u hu => ⟨c / u, mem_nz.mpr (div_ne_zero hc (mem_nz.mp hu)),
        by field_simp [hc, mem_nz.mp hu]⟩)
      fun w _ => by simp
  rw [hbij]
  have hall := addChar_sum_eq_zero (trChar_ne_one tr htr)
  have hsplit := (@Finset.sum_filter_add_sum_filter_not F ℂ _ Finset.univ
    (fun u : F => u ≠ 0) (Classical.decPred _) _ (fun u => trChar tr u))
  have hzero_set : ∀ d : DecidablePred (fun u : F => ¬ u ≠ 0),
      @Finset.filter F (fun u => ¬ u ≠ 0) d Finset.univ = {0} := fun d => by
    ext u
    rw [@Finset.mem_filter F (fun u => ¬ u ≠ 0) d Finset.univ u]
    simp
  rw [hzero_set _, Finset.sum_singleton, AddChar.map_zero_eq_one, hall] at hsplit
  linear_combination hsplit

theorem part2_four_corner :
    ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (tr : F →+ ZMod 3),
      ringChar F = 3 → (∃ x : F, tr x ≠ 0) →
      let Q : ℕ := Fintype.card F
      let Ksum : F → F → ℝ := fun c k =>
        ((Q : ℝ) ^ (-(1 : ℝ) / 2)) * (∑ w ∈ (@Finset.filter F (fun w => w ≠ 0) (Classical.decPred _) Finset.univ),
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((tr (c / w + k * w)).val : ℕ) : ℂ) / 3)).re
      ∀ (c₁₁ c₁₂ c₂₁ c₂₂ α : F),
        c₁₁ ≠ 0 → c₁₂ ≠ 0 → c₂₁ ≠ 0 → c₂₂ ≠ 0 →
        c₁₁ ≠ c₁₂ → c₁₁ ≠ c₂₁ → c₁₁ ≠ c₂₂ → c₁₂ ≠ c₂₁ → c₁₂ ≠ c₂₂ → c₂₁ ≠ c₂₂ →
        c₁₁ + c₂₂ = c₁₂ + c₂₁ →
        |∑ k : F, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((tr (α * k)).val : ℕ) : ℂ) / 3)).re *
          (Ksum c₁₁ k * Ksum c₁₂ k * Ksum c₂₁ k * Ksum c₂₂ k)| ≤ C₁ * Real.sqrt (Q : ℝ) := by
  refine ⟨max ((fan0.bound : ℝ) + 1) 17, by positivity, ?_⟩
  intro F _ _ _ tr hchar htr Q Ksum c₁₁ c₁₂ c₂₁ c₂₂ α hc11 hc12 hc21 hc22 h12 h13 h14 h23 h24 h34 hcsum
  obtain ⟨p, hcharp, d, hp_prime, hcard⟩ := FiniteField.card' F
  have hp3 : p = 3 := by
    have h1 := CharP.ringChar_of_prime_eq_zero hp_prime (CharP.cast_eq_zero F p)
    omega
  subst hp3
  have hd : 1 ≤ (d : ℕ) := d.pos
  have hQ_eq : Q = 3 ^ (d : ℕ) := hcard
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    rw [hQ_eq]; positivity
  have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by
    rw [hQ_eq]; exact_mod_cast Nat.one_le_pow (d : ℕ) 3 (by decide)
  let S_K : F → F → ℂ := fun c k =>
    ∑ w ∈ @Finset.filter F (fun w => w ≠ 0) (Classical.decPred _) Finset.univ,
      trChar tr (c / w + k * w)
  have hKsum_eq : ∀ c k, Ksum c k = ((Q : ℝ) ^ (-(1 : ℝ) / 2)) * (S_K c k).re := fun _ _ => rfl
  have hQpow4 : ((Q : ℝ) ^ (-(1 : ℝ) / 2)) ^ 4 = ((Q : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast ((Q : ℝ) ^ (-(1 : ℝ) / 2)) 4, ← Real.rpow_mul hQ_pos.le]
    have h2 : (-(1 : ℝ) / 2) * (4 : ℕ) = -((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_neg hQ_pos.le, Real.rpow_natCast]
  have hsum_re : (∑ k : F, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((tr (α * k)).val : ℕ) : ℂ) / 3)).re *
        (Ksum c₁₁ k * Ksum c₁₂ k * Ksum c₂₁ k * Ksum c₂₂ k)) =
      ((Q : ℝ) ^ 2)⁻¹ * (∑ k : F, trChar tr (α * k) *
        (S_K c₁₁ k * S_K c₁₂ k * S_K c₂₁ k * S_K c₂₂ k)).re := by
    rw [Complex.re_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hKsum_eq, hKsum_eq, hKsum_eq, hKsum_eq]
    have hprod_re : (trChar tr (α * k) * (S_K c₁₁ k * S_K c₁₂ k * S_K c₂₁ k * S_K c₂₂ k)).re =
        (trChar tr (α * k)).re * ((S_K c₁₁ k).re * (S_K c₁₂ k).re * (S_K c₂₁ k).re * (S_K c₂₂ k).re) := by
      have hr1 : ((S_K c₁₁ k).re : ℂ) = S_K c₁₁ k := ksum_inner_real tr c₁₁ k
      have hr2 : ((S_K c₁₂ k).re : ℂ) = S_K c₁₂ k := ksum_inner_real tr c₁₂ k
      have hr3 : ((S_K c₂₁ k).re : ℂ) = S_K c₂₁ k := ksum_inner_real tr c₂₁ k
      have hr4 : ((S_K c₂₂ k).re : ℂ) = S_K c₂₂ k := ksum_inner_real tr c₂₂ k
      rw [← hr1, ← hr2, ← hr3, ← hr4, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul]
      simp [Complex.mul_re]
    rw [hprod_re]
    change (trChar tr (α * k)).re * _ = _
    have h4 : ((Q : ℝ) ^ (-(1 : ℝ) / 2) * (S_K c₁₁ k).re * ((Q : ℝ) ^ (-(1 : ℝ) / 2) * (S_K c₁₂ k).re) *
        ((Q : ℝ) ^ (-(1 : ℝ) / 2) * (S_K c₂₁ k).re) * ((Q : ℝ) ^ (-(1 : ℝ) / 2) * (S_K c₂₂ k).re)) =
        ((Q : ℝ) ^ (-(1 : ℝ) / 2)) ^ 4 * ((S_K c₁₁ k).re * (S_K c₁₂ k).re * (S_K c₂₁ k).re * (S_K c₂₂ k).re) := by
      ring
    rw [h4, hQpow4]; ring
  rw [hsum_re, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hQ_pos 2))]
  have hre_le : |(∑ k : F, trChar tr (α * k) * (S_K c₁₁ k * S_K c₁₂ k * S_K c₂₁ k * S_K c₂₂ k)).re| ≤
      ‖∑ k : F, trChar tr (α * k) * (S_K c₁₁ k * S_K c₁₂ k * S_K c₂₁ k * S_K c₂₂ k)‖ :=
    Complex.abs_re_le_norm _
  have hsplit_k : (∑ k : F, trChar tr (α * k) * (S_K c₁₁ k * S_K c₁₂ k * S_K c₂₁ k * S_K c₂₂ k)) =
      1 + ∑ k : Fˣ, trChar tr (α * (k : F)) *
        (S_K c₁₁ (k : F) * S_K c₁₂ (k : F) * S_K c₂₁ (k : F) * S_K c₂₂ (k : F)) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F))]
    congr 1
    · rw [mul_zero, AddChar.map_zero_eq_one, one_mul]
      dsimp only [S_K]
      rw [ksum_inner_zero tr htr hc11, ksum_inner_zero tr htr hc12,
        ksum_inner_zero tr htr hc21, ksum_inner_zero tr htr hc22]
      norm_num
    · refine Finset.sum_bij (fun k hk => Units.mk0 k (mem_erase.mp hk).1)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg Units.val h)
        (fun u _ => ⟨u.val, mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩, Units.ext rfl⟩)
        fun _ _ => rfl
  let cF : Fin 4 → F := ![c₁₁, c₁₂, c₂₁, c₂₂]
  have hprod_expand : (∑ k : Fˣ, trChar tr (α * (k : F)) *
        (S_K c₁₁ (k : F) * S_K c₁₂ (k : F) * S_K c₂₁ (k : F) * S_K c₂₂ (k : F))) =
      ∑ k : Fˣ, ∑ w : Fin 4 → Fˣ,
        trChar tr (α * (k : F) + ∑ i : Fin 4, (cF i / (w i : F) + (k : F) * (w i : F))) := by
    refine sum_congr rfl fun k _ => ?_
    have hSK_u : ∀ c : F, S_K c (k : F) = ∑ u : Fˣ, trChar tr (c / (u : F) + (k : F) * (u : F)) :=
      fun c => Finset.sum_bij (fun w hw => Units.mk0 w (mem_nz.mp hw))
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg Units.val h)
        (fun u _ => ⟨u.val, mem_nz.mpr u.ne_zero, Units.ext rfl⟩)
        fun _ _ => rfl
    have hprod4 : S_K c₁₁ (k : F) * S_K c₁₂ (k : F) * S_K c₂₁ (k : F) * S_K c₂₂ (k : F) =
        ∏ i : Fin 4, ∑ u : Fˣ, trChar tr (cF i / (u : F) + (k : F) * (u : F)) := by
      rw [Fin.prod_univ_four, hSK_u, hSK_u, hSK_u, hSK_u]; rfl
    rw [hprod4, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [← addChar_map_sum (trChar tr), ← AddChar.map_add_eq_mul]
  -- Now transport to Ext 3 d 1
  let e : F ≃+* Ext 3 (d : ℕ) 1 :=
    FiniteField.ringEquivOfCardEq (by rw [hcard, card_fqSubfield 3 (d : ℕ) 1 hd le_rfl, mul_one])
  obtain ⟨ι⟩ := PhasePath.cp_equiv 3
  let ψ' : AddChar (Ext 3 (d : ℕ) 1) ℂ := (trChar tr).compAddMonoidHom e.symm.toAddMonoidHom
  have hψ'_ne : ψ' ≠ 1 := fun h1 => trChar_ne_one tr htr (AddChar.ext _ _ fun x => by
    have := DFunLike.congr_fun h1 (e x)
    simpa [ψ'] using this)
  let ψ₀ : AddChar (Ext 3 (d : ℕ) 1) ℂ := Spin.castPhase ι (d : ℕ) 1
  have hψ₀_ne : ψ₀ ≠ 1 := Spin.nontriv ι (d : ℕ) 1
  have hshift_bij : Function.Bijective (fun β : Ext 3 (d : ℕ) 1 => ψ₀.mulShift β) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one hψ₀_ne),
       AddChar.card_eq.symm⟩
  obtain ⟨β, hβ_eq⟩ := hshift_bij.2 ψ'
  have hβ_nz : β ≠ 0 := fun h0 => by
    subst h0; dsimp only at hβ_eq; rw [AddChar.mulShift_zero] at hβ_eq; exact hψ'_ne hβ_eq.symm
  have htr_bridge : ∀ x : F, trChar tr x = ι (phaseChar 3 (d : ℕ) 1 (β * e x)) := by
    intro x
    have h1 := DFunLike.congr_fun hβ_eq (e x)
    simpa [ψ', ψ₀, Spin.castPhase, AddChar.mulShift_apply] using h1.symm
  let βu : (Ext 3 (d : ℕ) 1)ˣ := Units.mk0 β hβ_nz
  let eU : Fˣ ≃* (Ext 3 (d : ℕ) 1)ˣ := Units.mapEquiv e.toMulEquiv
  let c' : Fin 4 → Ext 3 (d : ℕ) 1 := fun i => β * e (cF i)
  let α' : Ext 3 (d : ℕ) 1 := e α
  let torEquiv : (Fˣ × (Fin 4 → Fˣ)) ≃ Tor (Fin 5) 3 (d : ℕ) 1 :=
    { toFun := fun p => Fin.cases (βu * eU p.1) (fun i => (βu * eU p.1) * eU (p.2 i))
      invFun := fun t => (eU.symm (βu⁻¹ * t 0), fun i => eU.symm ((t 0)⁻¹ * t i.succ))
      left_inv := fun ⟨k, w⟩ => by
        ext
        · simp [mul_assoc]
        · simp [mul_assoc]
      right_inv := fun t => by
        funext j
        cases j using Fin.cases with
        | zero => simp
        | succ i => simp }
  have htor_eq : (∑ k : Fˣ, ∑ w : Fin 4 → Fˣ,
        trChar tr (α * (k : F) + ∑ i : Fin 4, (cF i / (w i : F) + (k : F) * (w i : F)))) =
      ∑ t : Tor (Fin 5) 3 (d : ℕ) 1,
        ι (phaseChar 3 (d : ℕ) 1 (α' * (t 0 : Ext 3 (d : ℕ) 1) +
          ∑ i : Fin 4, ((t i.succ : Ext 3 (d : ℕ) 1) +
            c' i * (t 0 : Ext 3 (d : ℕ) 1) * (t i.succ : Ext 3 (d : ℕ) 1)⁻¹))) := by
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp torEquiv.symm]
    refine sum_congr rfl fun t _ => ?_
    rw [htr_bridge]
    congr 2
    have hk_val : e ((torEquiv.symm t).1 : F) = β⁻¹ * (t 0 : Ext 3 (d : ℕ) 1) := by
      change (eU (eU.symm (βu⁻¹ * t 0)) : Ext 3 (d : ℕ) 1) = _
      rw [MulEquiv.apply_symm_apply]; simp [βu]
    have hw_val : ∀ i : Fin 4, e ((torEquiv.symm t).2 i : F) =
        (t 0 : Ext 3 (d : ℕ) 1)⁻¹ * (t i.succ : Ext 3 (d : ℕ) 1) := fun i => by
      change (eU (eU.symm ((t 0)⁻¹ * t i.succ)) : Ext 3 (d : ℕ) 1) = _
      rw [MulEquiv.apply_symm_apply]; simp
    rw [map_add, map_mul, map_sum, mul_add, ← mul_assoc, hk_val,
      show β * e α * (β⁻¹ * (t 0 : Ext 3 (d : ℕ) 1)) = α' * (t 0 : Ext 3 (d : ℕ) 1) by
        dsimp only [α']; field_simp [hβ_nz]]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_add, map_div₀, map_mul, hk_val, hw_val i]
    have ht0 : (t 0 : Ext 3 (d : ℕ) 1) ≠ 0 := (t 0).ne_zero
    have hti : (t i.succ : Ext 3 (d : ℕ) 1) ≠ 0 := (t i.succ).ne_zero
    dsimp only [c']
    field_simp [hβ_nz, ht0, hti]
    ring
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun ⟨v, hv⟩ =>
    match v, hv with
    | 0, _ => Or.inl rfl
    | 1, _ => Or.inr (Or.inl rfl)
    | 2, _ => Or.inr (Or.inr (Or.inl rfl))
    | 3, _ => Or.inr (Or.inr (Or.inr rfl))
  have hc'_nz : ∀ i : Fin 4, c' i ≠ 0 := fun i => by
    refine mul_ne_zero hβ_nz ((map_ne_zero e).mpr ?_)
    rcases hfin4 i with rfl | rfl | rfl | rfl
    · exact hc11
    · exact hc12
    · exact hc21
    · exact hc22
  have hc'_dist : ∀ i j : Fin 4, i ≠ j → c' i ≠ c' j := fun i j hij h => by
    have h1 : cF i = cF j := e.injective (mul_left_cancel₀ hβ_nz h)
    rcases hfin4 i with rfl | rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl
    · exact absurd rfl hij
    · exact h12 h1
    · exact h13 h1
    · exact h14 h1
    · exact h12 h1.symm
    · exact absurd rfl hij
    · exact h23 h1
    · exact h24 h1
    · exact h13 h1.symm
    · exact h23 h1.symm
    · exact absurd rfl hij
    · exact h34 h1
    · exact h14 h1.symm
    · exact h24 h1.symm
    · exact h34 h1.symm
    · exact absurd rfl hij
  have hc'_sum : c' 0 + c' 3 = c' 1 + c' 2 := by
    dsimp only [c', cF]
    rw [← mul_add, ← mul_add, ← map_add, ← map_add]
    exact congrArg (fun x => β * e x) hcsum
  have htor_bound : ‖∑ t : Tor (Fin 5) 3 (d : ℕ) 1,
        ι (phaseChar 3 (d : ℕ) 1 (α' * (t 0 : Ext 3 (d : ℕ) 1) +
          ∑ i : Fin 4, ((t i.succ : Ext 3 (d : ℕ) 1) +
            c' i * (t 0 : Ext 3 (d : ℕ) 1) * (t i.succ : Ext 3 (d : ℕ) 1)⁻¹)))‖ ≤
      max (fan0.bound : ℝ) 16 * Real.sqrt (Q : ℝ) ^ 5 := by
    rw [hQ_eq]
    by_cases hα0 : α' = 0
    · rw [hα0]
      simp only [zero_mul, zero_add]
      exact (alpha_zero_torus_bound hd ι c' hc'_nz hc'_dist hc'_sum).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (alpha_nonzero_torus_bound hd ι α' hα0 c' hc'_nz).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hnorm_le : ‖∑ k : F, trChar tr (α * k) * (S_K c₁₁ k * S_K c₁₂ k * S_K c₂₁ k * S_K c₂₂ k)‖ ≤
      1 + max (fan0.bound : ℝ) 16 * Real.sqrt (Q : ℝ) ^ 5 := by
    rw [hsplit_k, hprod_expand, htor_eq]
    exact (norm_add_le _ _).trans (by rw [norm_one]; exact add_le_add le_rfl htor_bound)
  have hfinal_alg : ((Q : ℝ) ^ 2)⁻¹ * (1 + max (fan0.bound : ℝ) 16 * Real.sqrt (Q : ℝ) ^ 5) ≤
      max ((fan0.bound : ℝ) + 1) 17 * Real.sqrt (Q : ℝ) := by
    have hsq : Real.sqrt (Q : ℝ) ^ 2 = (Q : ℝ) := Real.sq_sqrt hQ_pos.le
    have hpow5 : ((Q : ℝ) ^ 2)⁻¹ * Real.sqrt (Q : ℝ) ^ 5 = Real.sqrt (Q : ℝ) := by
      have h5 : Real.sqrt (Q : ℝ) ^ 5 = (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) := by
        calc Real.sqrt (Q : ℝ) ^ 5 = (Real.sqrt (Q : ℝ) ^ 2) ^ 2 * Real.sqrt (Q : ℝ) := by ring
          _ = (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) := by rw [hsq]
      rw [h5, inv_mul_cancel_left₀ (pow_ne_zero 2 hQ_pos.ne')]
    have h1le : ((Q : ℝ) ^ 2)⁻¹ * 1 ≤ Real.sqrt (Q : ℝ) := by
      rw [mul_one]
      have hinv : ((Q : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have hsqrt : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hQ_ge1
      exact hinv.trans hsqrt
    have hmax : max (fan0.bound : ℝ) 16 + 1 = max ((fan0.bound : ℝ) + 1) 17 := by
      rw [← max_add_add_right]; norm_num
    calc ((Q : ℝ) ^ 2)⁻¹ * (1 + max (fan0.bound : ℝ) 16 * Real.sqrt (Q : ℝ) ^ 5)
        = ((Q : ℝ) ^ 2)⁻¹ * 1 + max (fan0.bound : ℝ) 16 * (((Q : ℝ) ^ 2)⁻¹ * Real.sqrt (Q : ℝ) ^ 5) := by ring
      _ = ((Q : ℝ) ^ 2)⁻¹ * 1 + max (fan0.bound : ℝ) 16 * Real.sqrt (Q : ℝ) := by rw [hpow5]
      _ ≤ Real.sqrt (Q : ℝ) + max (fan0.bound : ℝ) 16 * Real.sqrt (Q : ℝ) := by linarith
      _ = (max (fan0.bound : ℝ) 16 + 1) * Real.sqrt (Q : ℝ) := by ring
      _ = max ((fan0.bound : ℝ) + 1) 17 * Real.sqrt (Q : ℝ) := by rw [hmax]
  exact (mul_le_mul_of_nonneg_left (hre_le.trans hnorm_le) (by positivity)).trans hfinal_alg

end Char3Bridge

end F3bgcFourCorner
