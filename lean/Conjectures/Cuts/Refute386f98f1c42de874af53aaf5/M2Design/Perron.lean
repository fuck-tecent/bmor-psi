import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M2Design.ProjPlane

/-!
# Alphabet Encoding, Turn Matrix, and Perron Decay for PG(2, 64) + Fano Design

Helper submodule for `M2Design`:
1. Explicit bijection `letterEquiv : SignedLetter (Fin 2084) ≃ Pt64 ⊕ Fin 7` pairing the
   7 Fano extra letters with the first 7 ordinary points so no two extra letters are inverses.
2. Turn matrix `designWMat` with `wMin = 1 / 65`.
3. Perron vector `perronPhi ∈ {1, 4}` giving contraction factor `124 / 125` and
   exponential decay `∑ w, (wordWeight designWMat w)^2 ≤ exp (-2 * δ * h)` for `h ≥ 3102`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M2Design

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section AlphabetEncoding

/-- Generator alphabet of size `2084` (`|SignedLetter DesignS| = 4168 = 4161 + 7`). -/
abbrev DesignS : Type := Fin 2084

/-- Explicit bijection `SignedLetter DesignS ≃ Fin 4161 ⊕ Fin 7`.
    - For `s < 7`: `(s, true) ↦ inl s`, `(s, false) ↦ inr s`.
    - For `s ≥ 7`: `(s, true) ↦ inl (7 + 2*(s - 7))`, `(s, false) ↦ inl (7 + 2*(s - 7) + 1)`. -/
def idxEquiv : SignedLetter DesignS ≃ Fin 4161 ⊕ Fin 7 where
  toFun := fun p =>
    if h : p.1.1 < 7 then
      if p.2 then Sum.inl ⟨p.1.1, by omega⟩ else Sum.inr ⟨p.1.1, h⟩
    else
      if p.2 then Sum.inl ⟨7 + 2 * (p.1.1 - 7), by omega⟩
      else Sum.inl ⟨7 + 2 * (p.1.1 - 7) + 1, by omega⟩
  invFun := fun x =>
    match x with
    | Sum.inr e => (⟨e.1, by omega⟩, false)
    | Sum.inl p =>
      if h : p.1 < 7 then (⟨p.1, by omega⟩, true)
      else if (p.1 - 7) % 2 = 0 then (⟨7 + (p.1 - 7) / 2, by omega⟩, true)
      else (⟨7 + (p.1 - 7) / 2, by omega⟩, false)
  left_inv := fun ⟨s, b⟩ => by
    by_cases h : s.1 < 7
    · cases b <;> simp [h]
    · cases b <;> simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      · have h1 : ¬ (7 + 2 * (s.1 - 7) + 1 < 7) := by omega
        have h2 : (7 + 2 * (s.1 - 7) + 1 - 7) % 2 ≠ 0 := by omega
        simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
        ext
        · change 7 + (7 + 2 * (s.1 - 7) + 1 - 7) / 2 = s.1; omega
        · rfl
      · have h1 : ¬ (7 + 2 * (s.1 - 7) < 7) := by omega
        have h2 : (7 + 2 * (s.1 - 7) - 7) % 2 = 0 := by omega
        simp only [h1, ↓reduceDIte, h2, ↓reduceIte]
        ext
        · change 7 + (7 + 2 * (s.1 - 7) - 7) / 2 = s.1; omega
        · rfl
  right_inv := fun x => by
    rcases x with p | e
    · by_cases h : p.1 < 7
      · simp only [h, ↓reduceDIte, ↓reduceIte]
      · by_cases hp : (p.1 - 7) % 2 = 0
        · simp only [h, ↓reduceDIte, hp, ↓reduceIte]
          have h1 : ¬ (7 + (p.1 - 7) / 2 < 7) := by omega
          simp only [h1, ↓reduceDIte]
          congr 1; ext; change 7 + 2 * (7 + (p.1 - 7) / 2 - 7) = p.1; omega
        · simp only [h, ↓reduceDIte, hp, ↓reduceIte]
          have h1 : ¬ (7 + (p.1 - 7) / 2 < 7) := by omega
          simp only [h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
          congr 1; ext; change 7 + 2 * (7 + (p.1 - 7) / 2 - 7) + 1 = p.1; omega
    · have h1 : e.1 < 7 := e.2
      simp only [h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]

/-- Equivalence `SignedLetter DesignS ≃ Pt64 ⊕ Fin 7`. -/
noncomputable def letterEquiv : SignedLetter DesignS ≃ Pt64 ⊕ Fin 7 :=
  idxEquiv.trans (Equiv.sumCongr pt64Equiv.symm (Equiv.refl (Fin 7)))

/-- Whether a signed letter represents one of the 7 extra Fano letters. -/
def isExtra (t : SignedLetter DesignS) : Bool :=
  (idxEquiv t).isRight

lemma isExtra_eq_decide (t : SignedLetter DesignS) :
    isExtra t = decide (t.1.1 < 7 ∧ t.2 = false) := by
  rcases t with ⟨s, b⟩
  unfold isExtra idxEquiv
  by_cases h : s.1 < 7
  · cases b <;> simp [h]
  · cases b <;> simp [h]

lemma isExtra_iff (t : SignedLetter DesignS) :
    isExtra t = true ↔ t.1.1 < 7 ∧ t.2 = false := by
  rw [isExtra_eq_decide, decide_eq_true_iff]

lemma isExtra_inv_iff (t : SignedLetter DesignS) :
    isExtra (invLetter t) = true ↔ t.1.1 < 7 ∧ t.2 = true := by
  rw [isExtra_iff]
  rcases t with ⟨s, b⟩
  cases b <;> simp [invLetter]

lemma isExtra_inv_of_isExtra {t : SignedLetter DesignS} (h : isExtra t = true) :
    isExtra (invLetter t) = false := by
  rw [isExtra_iff] at h
  rw [Bool.eq_false_iff]
  intro hinv
  rw [isExtra_inv_iff] at hinv
  have : false = true := h.2.symm.trans hinv.2
  cases this

lemma isExtra_letterEquiv_isRight (t : SignedLetter DesignS) :
    (letterEquiv t).isRight = isExtra t := by
  unfold letterEquiv isExtra
  change (Equiv.sumCongr pt64Equiv.symm (Equiv.refl (Fin 7)) (idxEquiv t)).isRight =
    (idxEquiv t).isRight
  cases idxEquiv t <;> rfl

/-- The 7 extra signed letters. -/
def extraLetters : Finset (SignedLetter DesignS) :=
  Finset.univ.image (fun e : Fin 7 => idxEquiv.symm (Sum.inr e))

/-- The 4161 ordinary signed letters. -/
def ordLetters : Finset (SignedLetter DesignS) :=
  Finset.univ.image (fun p : Fin 4161 => idxEquiv.symm (Sum.inl p))

lemma mem_extraLetters {t : SignedLetter DesignS} :
    t ∈ extraLetters ↔ isExtra t = true := by
  simp only [extraLetters, Finset.mem_image, Finset.mem_univ, true_and, isExtra]
  constructor
  · rintro ⟨e, rfl⟩
    simp
  · intro h
    cases hx : idxEquiv t with
    | inl p => simp [hx] at h
    | inr e => exact ⟨e, by rw [← hx, idxEquiv.symm_apply_apply]⟩

lemma mem_ordLetters {t : SignedLetter DesignS} :
    t ∈ ordLetters ↔ isExtra t = false := by
  simp only [ordLetters, Finset.mem_image, Finset.mem_univ, true_and, isExtra]
  constructor
  · rintro ⟨p, rfl⟩
    simp
  · intro h
    cases hx : idxEquiv t with
    | inl p => exact ⟨p, by rw [← hx, idxEquiv.symm_apply_apply]⟩
    | inr e => simp [hx] at h

lemma card_extraLetters : extraLetters.card = 7 := by
  unfold extraLetters
  rw [Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (idxEquiv.symm.injective h)),
    Finset.card_univ, Fintype.card_fin]

lemma card_ordLetters : ordLetters.card = 4161 := by
  unfold ordLetters
  rw [Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (idxEquiv.symm.injective h)),
    Finset.card_univ, Fintype.card_fin]

lemma disjoint_extra_ord : Disjoint extraLetters ordLetters := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  rw [mem_extraLetters] at ht1
  rw [mem_ordLetters] at ht2
  rw [ht1] at ht2
  cases ht2

lemma extra_union_ord : extraLetters ∪ ordLetters = Finset.univ := by
  ext t
  simp only [Finset.mem_union, mem_extraLetters, mem_ordLetters, Finset.mem_univ, iff_true]
  cases isExtra t <;> simp

end AlphabetEncoding

section TurnMatrixAndPerron

/-- Turn weight matrix `wMat` of the `PG(2, 64)` + Fano design. -/
noncomputable def designWMat (a b : SignedLetter DesignS) : ℝ :=
  if b = invLetter a then 0
  else
    match isExtra (invLetter a), isExtra b with
    | false, false => (1 : ℝ) / 65
    | true, true => (1 : ℝ) / 2
    | _, _ => (65 : ℝ) / 4161

lemma designWMat_nonneg (a b : SignedLetter DesignS) : 0 ≤ designWMat a b := by
  unfold designWMat
  split_ifs
  · exact le_rfl
  · cases isExtra (invLetter a) <;> cases isExtra b <;> norm_num

lemma designWMat_le_one (a b : SignedLetter DesignS) : designWMat a b ≤ 1 := by
  unfold designWMat
  split_ifs
  · norm_num
  · cases isExtra (invLetter a) <;> cases isExtra b <;> norm_num

lemma designWMat_inv_zero (a : SignedLetter DesignS) : designWMat a (invLetter a) = 0 := by
  simp [designWMat]

lemma designWMat_ge_wMin {a b : SignedLetter DesignS} (hne : b ≠ invLetter a) :
    (1 : ℝ) / 65 ≤ designWMat a b := by
  unfold designWMat
  rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h))]
  cases isExtra (invLetter a) <;> cases isExtra b <;> norm_num

/-- Perron weight vector: `4` if `invLetter a` is extra, `1` if `invLetter a` is ordinary. -/
def perronPhi (a : SignedLetter DesignS) : ℝ :=
  if isExtra (invLetter a) = true then 4 else 1

lemma one_le_perronPhi (a : SignedLetter DesignS) : (1 : ℝ) ≤ perronPhi a := by
  unfold perronPhi
  split_ifs <;> norm_num

lemma perronPhi_of_isExtra {b : SignedLetter DesignS} (hb : isExtra b = true) :
    perronPhi b = 1 := by
  unfold perronPhi
  rw [isExtra_inv_of_isExtra hb]
  simp

lemma sum_perronPhi_extra : ∑ b ∈ extraLetters, perronPhi b = 7 := by
  have heq : ∀ b ∈ extraLetters, perronPhi b = 1 := fun b hb =>
    perronPhi_of_isExtra (mem_extraLetters.mp hb)
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one, card_extraLetters]
  norm_num

lemma sum_perronPhi : ∑ a : SignedLetter DesignS, perronPhi a = 4189 := by
  let invExtra : Finset (SignedLetter DesignS) := extraLetters.image invLetter
  have hmem_inv : ∀ a : SignedLetter DesignS, a ∈ invExtra ↔ isExtra (invLetter a) = true := by
    intro a
    simp only [invExtra, Finset.mem_image, mem_extraLetters]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · intro h
      exact ⟨invLetter a, h, invLetter_invLetter a⟩
  have hcard_inv : invExtra.card = 7 := by
    unfold invExtra
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg invLetter h; simpa using this), card_extraLetters]
  have h1 : ∀ a : SignedLetter DesignS,
      perronPhi a = 1 + if a ∈ invExtra then (3 : ℝ) else 0 := by
    intro a
    simp only [perronPhi, hmem_inv]
    split_ifs <;> norm_num
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcard_inv]
  have hcard : Fintype.card (SignedLetter DesignS) = 4168 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [hcard]
  norm_num

lemma sum_perronPhi_ord : ∑ b ∈ ordLetters, perronPhi b = 4182 := by
  have htot := sum_perronPhi
  rw [← extra_union_ord, Finset.sum_union disjoint_extra_ord, sum_perronPhi_extra] at htot
  linarith

/-- One-step Perron contraction: `∑_b (wMat a b)^2 * φ(b) ≤ (124 / 125) * φ(a)`. -/
lemma perron_step (a : SignedLetter DesignS) :
    ∑ b : SignedLetter DesignS, (designWMat a b) ^ 2 * perronPhi b ≤
      (124 / 125 : ℝ) * perronPhi a := by
  rw [← extra_union_ord, Finset.sum_union disjoint_extra_ord]
  cases ha : isExtra (invLetter a)
  · -- Case 1: `invLetter a` is ordinary (`perronPhi a = 1`)
    have hphiA : perronPhi a = 1 := by simp [perronPhi, ha]
    rw [hphiA, mul_one]
    have hExt : ∑ b ∈ extraLetters, (designWMat a b) ^ 2 * perronPhi b =
        7 * ((65 : ℝ) / 4161) ^ 2 := by
      have hterm : ∀ b ∈ extraLetters, (designWMat a b) ^ 2 * perronPhi b =
          ((65 : ℝ) / 4161) ^ 2 := by
        intro b hb
        have hbE : isExtra b = true := mem_extraLetters.mp hb
        have hne : b ≠ invLetter a := by
          intro heq; rw [heq, ha] at hbE; cases hbE
        rw [perronPhi_of_isExtra hbE, mul_one]
        unfold designWMat
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h)), ha, hbE]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_extraLetters]
      norm_num
    have hOrd : ∑ b ∈ ordLetters, (designWMat a b) ^ 2 * perronPhi b ≤
        4181 * ((1 : ℝ) / 65) ^ 2 := by
      have hmem : invLetter a ∈ ordLetters := mem_ordLetters.mpr ha
      rw [← Finset.add_sum_erase _ _ hmem, designWMat_inv_zero, zero_pow (by norm_num), zero_mul,
        zero_add]
      have hterm : ∀ b ∈ ordLetters.erase (invLetter a),
          (designWMat a b) ^ 2 * perronPhi b = ((1 : ℝ) / 65) ^ 2 * perronPhi b := by
        intro b hb
        have hne : b ≠ invLetter a := (Finset.mem_erase.mp hb).1
        have hbO : isExtra b = false := mem_ordLetters.mp (Finset.mem_erase.mp hb).2
        unfold designWMat
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h)), ha, hbO]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum_er : ∑ b ∈ ordLetters.erase (invLetter a), perronPhi b ≤ 4181 := by
        have h1 : perronPhi (invLetter a) + ∑ b ∈ ordLetters.erase (invLetter a), perronPhi b =
            4182 := by
          rw [Finset.add_sum_erase _ _ hmem, sum_perronPhi_ord]
        have h2 : (1 : ℝ) ≤ perronPhi (invLetter a) := one_le_perronPhi _
        linarith
      have hsq : (0 : ℝ) ≤ ((1 : ℝ) / 65) ^ 2 := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hsum_er hsq
      linarith
    rw [hExt]
    linarith [show (7 : ℝ) * ((65 : ℝ) / 4161) ^ 2 + 4181 * ((1 : ℝ) / 65) ^ 2 ≤ 124 / 125 by
      norm_num]
  · -- Case 2: `invLetter a` is extra (`perronPhi a = 4`)
    have hphiA : perronPhi a = 4 := by simp [perronPhi, ha]
    rw [hphiA]
    have hExt : ∑ b ∈ extraLetters, (designWMat a b) ^ 2 * perronPhi b = (3 : ℝ) / 2 := by
      have hmem : invLetter a ∈ extraLetters := mem_extraLetters.mpr ha
      rw [← Finset.add_sum_erase _ _ hmem, designWMat_inv_zero, zero_pow (by norm_num), zero_mul,
        zero_add]
      have hterm : ∀ b ∈ extraLetters.erase (invLetter a),
          (designWMat a b) ^ 2 * perronPhi b = ((1 : ℝ) / 2) ^ 2 := by
        intro b hb
        have hne : b ≠ invLetter a := (Finset.mem_erase.mp hb).1
        have hbE : isExtra b = true := mem_extraLetters.mp (Finset.mem_erase.mp hb).2
        rw [perronPhi_of_isExtra hbE, mul_one]
        unfold designWMat
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h)), ha, hbE]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hmem, card_extraLetters]
      norm_num
    have hOrd : ∑ b ∈ ordLetters, (designWMat a b) ^ 2 * perronPhi b =
        4182 * ((65 : ℝ) / 4161) ^ 2 := by
      have hterm : ∀ b ∈ ordLetters,
          (designWMat a b) ^ 2 * perronPhi b = ((65 : ℝ) / 4161) ^ 2 * perronPhi b := by
        intro b hb
        have hbO : isExtra b = false := mem_ordLetters.mp hb
        have hne : b ≠ invLetter a := by
          intro heq; rw [heq, ha] at hbO; cases hbO
        unfold designWMat
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hne h)), ha, hbO]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_perronPhi_ord]
      ring
    rw [hExt, hOrd]
    norm_num

/-- Weighted word-weight squared sum bound by induction on word length `k + 1`. -/
lemma weighted_wordWeight_sq_sum_le (k : ℕ) :
    ∑ w : Fin (k + 1) → SignedLetter DesignS,
      (wordWeight designWMat w) ^ 2 * perronPhi (w ⟨k, Nat.lt_succ_self k⟩) ≤
        ((124 : ℝ) / 125) ^ k * 4189 := by
  induction k with
  | zero =>
    have h1 : ∀ w : Fin 1 → SignedLetter DesignS,
        (wordWeight designWMat w) ^ 2 * perronPhi (w ⟨0, Nat.lt_succ_self 0⟩) =
          perronPhi (w 0) := by
      intro w
      simp [wordWeight]
    simp_rw [h1]
    have heq : (∑ w : Fin 1 → SignedLetter DesignS, perronPhi (w 0)) =
        ∑ a : SignedLetter DesignS, perronPhi a := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (SignedLetter DesignS)) _ _ ?_
      intro w; rfl
    rw [heq, sum_perronPhi, pow_zero, one_mul]
  | succ k ih =>
    let snocFun : (Fin (k + 1) → SignedLetter DesignS) → SignedLetter DesignS →
        (Fin (k + 2) → SignedLetter DesignS) :=
      fun u b i => if h : i.1 < k + 1 then u ⟨i.1, h⟩ else b
    let e : (Fin (k + 1) → SignedLetter DesignS) × SignedLetter DesignS ≃
        (Fin (k + 2) → SignedLetter DesignS) :=
      { toFun := fun p => snocFun p.1 p.2
        invFun := fun w => (fun i => w ⟨i.1, by omega⟩, w ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
        left_inv := fun ⟨u, b⟩ => by
          apply Prod.ext
          · funext i
            simp only [snocFun, i.2, ↓reduceDIte]
          · simp only [snocFun, lt_irrefl, ↓reduceDIte]
        right_inv := fun w => by
          funext i
          by_cases hi : i.1 < k + 1
          · simp only [snocFun, hi, ↓reduceDIte]
          · have hlast : i = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by
              have hi2 : i.1 < k + 2 := i.2
              change i.1 = k + 1
              omega)
            simp only [snocFun, hi, ↓reduceDIte]
            rw [hlast] }
    have hrew : ∑ w : Fin (k + 2) → SignedLetter DesignS,
        (wordWeight designWMat w) ^ 2 * perronPhi (w ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
        ∑ p : (Fin (k + 1) → SignedLetter DesignS) × SignedLetter DesignS,
          (wordWeight designWMat (snocFun p.1 p.2)) ^ 2 * perronPhi p.2 := by
      refine (Fintype.sum_equiv e _ _ ?_).symm
      rintro ⟨u, b⟩
      have hlast : e (u, b) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = b := by
        simp only [e, Equiv.coe_fn_mk, snocFun, lt_irrefl, ↓reduceDIte]
      change (wordWeight designWMat (snocFun u b)) ^ 2 * perronPhi b =
        (wordWeight designWMat (e (u, b))) ^ 2 * perronPhi (e (u, b) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)
      rw [hlast]
      rfl
    have hfactor : ∀ (u : Fin (k + 1) → SignedLetter DesignS) (b : SignedLetter DesignS),
        wordWeight designWMat (snocFun u b) =
          wordWeight designWMat u * designWMat (u ⟨k, Nat.lt_succ_self k⟩) b := by
      intro u b
      unfold wordWeight
      change (∏ i : Fin (k + 1),
          designWMat (snocFun u b (⟨i.1, by omega⟩ : Fin (k + 2)))
            (snocFun u b (⟨i.1 + 1, by omega⟩ : Fin (k + 2)))) =
        (∏ i : Fin k,
          designWMat (u (⟨i.1, by omega⟩ : Fin (k + 1)))
            (u (⟨i.1 + 1, by omega⟩ : Fin (k + 1)))) *
          designWMat (u ⟨k, Nat.lt_succ_self k⟩) b
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl ?_
        intro i _
        have h1 : i.castSucc.1 < k + 1 := by simp only [Fin.val_castSucc]; omega
        have h2 : i.castSucc.1 + 1 < k + 1 := by simp only [Fin.val_castSucc]; omega
        simp only [snocFun, h1, h2, ↓reduceDIte]
        rfl
      · have h1 : (Fin.last k).1 < k + 1 := by simp
        have h2 : ¬ ((Fin.last k).1 + 1 < k + 1) := by simp
        simp only [snocFun, h1, h2, ↓reduceDIte]
        rfl
    rw [hrew, Fintype.sum_prod_type]
    have hinner : ∀ u : Fin (k + 1) → SignedLetter DesignS,
        ∑ b : SignedLetter DesignS,
          (wordWeight designWMat (snocFun u b)) ^ 2 * perronPhi b ≤
        ((124 : ℝ) / 125) *
          ((wordWeight designWMat u) ^ 2 * perronPhi (u ⟨k, Nat.lt_succ_self k⟩)) := by
      intro u
      have hterm : ∀ b : SignedLetter DesignS,
          (wordWeight designWMat (snocFun u b)) ^ 2 * perronPhi b =
            (wordWeight designWMat u) ^ 2 *
              ((designWMat (u ⟨k, Nat.lt_succ_self k⟩) b) ^ 2 * perronPhi b) := by
        intro b
        rw [hfactor u b]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hstep := perron_step (u ⟨k, Nat.lt_succ_self k⟩)
      have hsq : 0 ≤ (wordWeight designWMat u) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hstep hsq
      linarith
    calc
      ∑ u : Fin (k + 1) → SignedLetter DesignS,
          ∑ b : SignedLetter DesignS, (wordWeight designWMat (snocFun u b)) ^ 2 * perronPhi b
        ≤ ∑ u : Fin (k + 1) → SignedLetter DesignS,
            ((124 : ℝ) / 125) *
              ((wordWeight designWMat u) ^ 2 * perronPhi (u ⟨k, Nat.lt_succ_self k⟩)) :=
        Finset.sum_le_sum (fun u _ => hinner u)
      _ = ((124 : ℝ) / 125) *
            ∑ u : Fin (k + 1) → SignedLetter DesignS,
              (wordWeight designWMat u) ^ 2 * perronPhi (u ⟨k, Nat.lt_succ_self k⟩) := by
        rw [← Finset.mul_sum]
      _ ≤ ((124 : ℝ) / 125) * (((124 : ℝ) / 125) ^ k * 4189) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((124 : ℝ) / 125) ^ (k + 1) * 4189 := by
        rw [pow_succ']
        ring

/-- Exponential decay rate `δ = -log(124/125) / 4 > 0`. -/
noncomputable def designDelta : ℝ := -Real.log ((124 : ℝ) / 125) / 4

lemma designDelta_pos : 0 < designDelta := by
  unfold designDelta
  have hlt : Real.log ((124 : ℝ) / 125) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- Main Perron exponential decay theorem for `h ≥ 3102`. -/
theorem wordWeight_sq_sum_le_design (h : ℕ) (hh : 3102 ≤ h) :
    ∑ w : Fin h → SignedLetter DesignS, (wordWeight designWMat w) ^ 2 ≤
      Real.exp (-2 * designDelta * (h : ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, h = k + 1 := ⟨h - 1, by omega⟩
  have hk : 3101 ≤ k := by omega
  have hle_weighted :
      ∑ w : Fin (k + 1) → SignedLetter DesignS, (wordWeight designWMat w) ^ 2 ≤
        ∑ w : Fin (k + 1) → SignedLetter DesignS,
          (wordWeight designWMat w) ^ 2 * perronPhi (w ⟨k, Nat.lt_succ_self k⟩) := by
    refine Finset.sum_le_sum ?_
    intro w _
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_perronPhi _)
  have hbound := le_trans hle_weighted (weighted_wordWeight_sq_sum_le k)
  refine le_trans hbound ?_
  set ρ : ℝ := (124 : ℝ) / 125
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  have hρ_le1 : ρ ≤ 1 := by norm_num [ρ]
  have hrhs_pos : 0 ≤ Real.exp (-2 * designDelta * ((k + 1 : ℕ) : ℝ)) :=
    le_of_lt (Real.exp_pos _)
  suffices hsq : (ρ ^ k * 4189) ^ 2 ≤ (Real.exp (-2 * designDelta * ((k + 1 : ℕ) : ℝ))) ^ 2 by
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hrhs_pos hsq
  have hrhs_sq :
      (Real.exp (-2 * designDelta * ((k + 1 : ℕ) : ℝ))) ^ 2 = ρ ^ (k + 1) := by
    rw [sq, ← Real.exp_add]
    have hexp :
        -2 * designDelta * ((k + 1 : ℕ) : ℝ) + -2 * designDelta * ((k + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * Real.log ρ := by
      unfold designDelta
      ring
    rw [hexp, Real.exp_nat_mul, Real.exp_log hρ_pos]
  rw [hrhs_sq]
  have hpow_eq : (ρ ^ k * 4189) ^ 2 = ρ ^ (k + 1) * (ρ ^ (k - 1) * 4189 ^ 2) := by
    have hadd : (k + 1) + (k - 1) = k + k := by omega
    calc
      (ρ ^ k * 4189) ^ 2 = (ρ ^ k * ρ ^ k) * 4189 ^ 2 := by ring
      _ = ρ ^ (k + k) * 4189 ^ 2 := by rw [← pow_add]
      _ = ρ ^ ((k + 1) + (k - 1)) * 4189 ^ 2 := by rw [hadd]
      _ = ρ ^ (k + 1) * (ρ ^ (k - 1) * 4189 ^ 2) := by rw [pow_add]; ring
  rw [hpow_eq]
  suffices hsmall : ρ ^ (k - 1) * 4189 ^ 2 ≤ 1 by
    exact mul_le_of_le_one_right (pow_nonneg (le_of_lt hρ_pos) _) hsmall
  have hmono : ρ ^ (k - 1) ≤ ρ ^ 3100 :=
    pow_le_pow_of_le_one (le_of_lt hρ_pos) hρ_le1 (by omega)
  have hbern : (2 : ℝ) ≤ (1 + (1 : ℝ) / 124) ^ 124 := by
    have h2 : (2 : ℝ) = 1 + ((124 : ℕ) : ℝ) * ((1 : ℝ) / 124) := by norm_num
    rw [h2]
    exact one_add_mul_le_pow (a := (1 : ℝ) / 124) (by norm_num) 124
  have hinv_pow : (4189 : ℝ) ^ 2 ≤ ((125 : ℝ) / 124) ^ 3100 := by
    have h125 : (125 : ℝ) / 124 = 1 + (1 : ℝ) / 124 := by norm_num
    have h25 : (2 : ℝ) ^ 25 ≤ (((1 : ℝ) + 1 / 124) ^ 124) ^ 25 :=
      pow_le_pow_left₀ (by norm_num) hbern 25
    rw [← pow_mul, ← h125] at h25
    have h4189 : (4189 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 25 := by norm_num
    exact le_trans h4189 h25
  have hprod : ρ ^ 3100 * ((125 : ℝ) / 124) ^ 3100 = 1 := by
    rw [← mul_pow]
    have h1 : ρ * ((125 : ℝ) / 124) = 1 := by norm_num [ρ]
    rw [h1, one_pow]
  have h3100 : ρ ^ 3100 * 4189 ^ 2 ≤ 1 := by
    calc
      ρ ^ 3100 * 4189 ^ 2 ≤ ρ ^ 3100 * ((125 : ℝ) / 124) ^ 3100 :=
        mul_le_mul_of_nonneg_left hinv_pow (pow_nonneg (le_of_lt hρ_pos) _)
      _ = 1 := hprod
  exact le_trans (mul_le_mul_of_nonneg_right hmono (sq_nonneg _)) h3100

end TurnMatrixAndPerron

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M2Design
