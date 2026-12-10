import Mathlib
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Defs
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MajorBase
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MajorStruct

-- Adapted from lean/Conjectures/Goldbach/KcTargetThm26BilinearV2/Major/Smooth.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

/- B-Maj, the arithmetic inputs of a layer (paper, Section 4, Steps 2, 5 and 6):
the rational phase is expanded into characters modulo q; a character modulo Q (Q dividing qN)
is either exceptional (it agrees with a character modulo q on the integers prime to qN) or
every twist of it is a non-principal character modulo Nq, and then the weighted sum over a
convex piece of A is small by Hypothesis P (after cutting the smooth weight into boxes). -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace KcMaj

theorem cvx_trans {A a s : Finset ℕ} (ha : cvx A a) (hs : cvx a s) : cvx A s := by
  refine ⟨hs.1.trans ha.1, fun x hx y hy z hz hxz hzy => ?_⟩
  exact hs.2 x hx y hy z (ha.2 x (hs.1 hx) y (hs.1 hy) z hz hxz hzy) hxz hzy

theorem AY_cvx_sum {N k : ℕ} {lam : ℕ → ℝ} {Y : ℕ} (F : ℕ → ℂ) (B : ℝ)
    (hB : ∀ lo hi, Y ≤ lo → lo ≤ hi → hi ≤ 4 * Y →
      ‖∑ b ∈ (Icc lo hi).filter (KcThm26.InA N k lam), F b‖ ≤ B) (hB0 : 0 ≤ B)
    (s : Finset ℕ) (hs : cvx (KcThm26.AY N k lam Y) s) : ‖∑ b ∈ s, F b‖ ≤ B := by
  rcases s.eq_empty_or_nonempty with h | hne
  · simp [h, hB0]
  have hmin := hs.1 (s.min'_mem hne)
  have hmax := hs.1 (s.max'_mem hne)
  unfold KcThm26.AY at hmin hmax
  obtain ⟨h1, _⟩ := mem_filter.mp hmin
  obtain ⟨h2, _⟩ := mem_filter.mp hmax
  rw [mem_Icc] at h1 h2
  have heq : s = (Icc (s.min' hne) (s.max' hne)).filter (KcThm26.InA N k lam) := by
    ext b
    simp only [mem_filter, mem_Icc]
    constructor
    · intro hb
      have hbA := hs.1 hb
      unfold KcThm26.AY at hbA
      exact ⟨⟨s.min'_le b hb, s.le_max' b hb⟩, (mem_filter.mp hbA).2⟩
    · rintro ⟨⟨h3, h4⟩, hb⟩
      have hbA : b ∈ KcThm26.AY N k lam Y := by
        unfold KcThm26.AY
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hb⟩
      exact hs.2 _ (s.min'_mem hne) _ (s.max'_mem hne) b hbA h3 h4
  rw [heq]
  exact hB _ _ h1.1 (s.min'_le_max' hne) h2.2

/-- Exceptional characters modulo `Q`: inverse to a character modulo `q` on units. -/
def exc (q N Q : ℕ) : Finset (DirichletCharacter ℂ Q) :=
  univ.filter (fun χ => ∃ ξ : DirichletCharacter ℂ q, ∀ b : ℕ, b.Coprime (q * N) →
    χ (b : ZMod Q) * ξ (b : ZMod q) = 1)

theorem exc_card (q N Q : ℕ) [NeZero q] [NeZero (q * N)] (hQ : Q ∣ q * N) :
    ((exc q N Q).card : ℝ) ≤ q := by
  have h1 : (exc q N Q).card ≤ (univ : Finset (DirichletCharacter ℂ q)).card := by
    let f : DirichletCharacter ℂ Q → DirichletCharacter ℂ q := fun χ =>
      if h : ∃ ξ : DirichletCharacter ℂ q, ∀ b : ℕ, b.Coprime (q * N) →
        χ (b : ZMod Q) * ξ (b : ZMod q) = 1 then h.choose else 1
    refine Finset.card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_
    intro χ₁ h₁ χ₂ h₂ heq
    unfold exc at h₁ h₂
    rw [Finset.mem_coe, mem_filter] at h₁ h₂
    have e₁ := h₁.2.choose_spec
    have e₂ := h₂.2.choose_spec
    have hf₁ : f χ₁ = h₁.2.choose := dif_pos h₁.2
    have hf₂ : f χ₂ = h₂.2.choose := dif_pos h₂.2
    apply MulChar.ext
    intro x
    obtain ⟨y, hy⟩ := ZMod.unitsMap_surjective hQ x
    have hb : ((y : ZMod (q * N)).val).Coprime (q * N) := ZMod.val_coe_unit_coprime y
    have hbx : (((y : ZMod (q * N)).val : ℕ) : ZMod Q) = (x : ZMod Q) := by
      rw [ZMod.natCast_val, ← hy, ZMod.unitsMap_val]
    have k₁ := e₁ _ hb
    have k₂ := e₂ _ hb
    rw [← hf₁, heq, hf₂] at k₁
    have hne : h₂.2.choose (((y : ZMod (q * N)).val : ℕ) : ZMod q) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at k₂
      exact zero_ne_one k₂
    rw [← hbx]
    exact mul_right_cancel₀ hne (k₁.trans k₂.symm)
  have h2 : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have h3 := Nat.totient_le q
  exact_mod_cast (h1.trans (h2.le.trans h3))

theorem card_chars_le (q : ℕ) [NeZero q] :
    ((univ : Finset (DirichletCharacter ℂ q)).card : ℝ) ≤ q := by
  have h2 : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [h2]
  exact_mod_cast Nat.totient_le q

theorem exc_char {q N Q : ℕ} {χ : DirichletCharacter ℂ Q} (hχ : χ ∈ exc q N Q) :
    ∃ ξ : DirichletCharacter ℂ q, ∀ b : ℕ, b.Coprime (q * N) → χ (b : ZMod Q) = ξ (b : ZMod q) := by
  obtain ⟨ξ, hξ⟩ := (mem_filter.mp hχ).2
  refine ⟨ξ⁻¹, fun b hb => ?_⟩
  have hu : IsUnit (b : ZMod q) :=
    (ZMod.isUnit_iff_coprime b q).mpr (Nat.Coprime.coprime_mul_right_right hb)
  have h1 : ξ⁻¹ (b : ZMod q) * ξ (b : ZMod q) = 1 := by
    rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply hu]
  have h2 := hξ b hb
  have hne : ξ (b : ZMod q) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

theorem twist_val {Q q N : ℕ} (hQ : Q ∣ N * q) (χ : DirichletCharacter ℂ Q)
    (ξ : DirichletCharacter ℂ q) (b : ℕ) (hb : b.Coprime (q * N)) :
    (DirichletCharacter.changeLevel hQ χ *
        DirichletCharacter.changeLevel (dvd_mul_left q N) ξ) (b : ZMod (N * q)) =
      χ (b : ZMod Q) * ξ (b : ZMod q) := by
  have hb' : IsCoprime (b : ℤ) ((N * q : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime, mul_comm]
    exact hb
  rw [MulChar.mul_apply]
  have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hQ hb'
  have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ (dvd_mul_left q N) hb'
  simp only [Int.cast_natCast] at e1 e2
  rw [e1, e2]

theorem twist_ne {Q q N : ℕ} (hQ : Q ∣ N * q) (χ : DirichletCharacter ℂ Q)
    (hχ : χ ∉ exc q N Q) (ξ : DirichletCharacter ℂ q) :
    DirichletCharacter.changeLevel hQ χ *
      DirichletCharacter.changeLevel (dvd_mul_left q N) ξ ≠ 1 := by
  intro h
  apply hχ
  refine mem_filter.mpr ⟨mem_univ _, ξ, fun b hb => ?_⟩
  rw [← twist_val hQ χ ξ b hb, h]
  apply MulChar.one_apply
  exact (ZMod.isUnit_iff_coprime b (N * q)).mpr (by rw [mul_comm]; exact hb)

theorem ee_expand (q : ℕ) [NeZero q] (j : ℤ) : ∃ c : DirichletCharacter ℂ q → ℂ,
    (∀ ξ, ‖c ξ‖ ≤ 1) ∧ ∀ b : ℕ, b.Coprime q →
      ee (-(j : ℝ) * (b : ℝ) / q) = ∑ ξ : DirichletCharacter ℂ q, c ξ * ξ (b : ZMod q) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let T := (range q).filter (fun x => q.Coprime x)
  have hT : T.card = q.totient := rfl
  have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have htC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  let a : ℕ → ℂ := fun x => ee (-(j : ℝ) * (x : ℝ) / q)
  refine ⟨fun ξ => ((q.totient : ℂ))⁻¹ * ∑ x ∈ T, a x * star (ξ (x : ZMod q)), ?_, ?_⟩
  · intro ξ
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (q.totient : ℝ)⁻¹ * ∑ _x ∈ T, (1 : ℝ) := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
        rw [norm_mul, ee_size, one_mul, norm_star]
        exact DirichletCharacter.norm_le_one ξ _
      _ = 1 := by
        rw [sum_const, nsmul_eq_mul, mul_one, hT]
        field_simp
  · intro b hb
    have hbq : b % q ∈ T := by
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
      have h := fiber_gcd_mod q b
      exact Nat.Coprime.symm (by unfold Nat.Coprime; rw [h]; exact hb)
    have hR : (∑ ξ : DirichletCharacter ℂ q,
        (((q.totient : ℂ))⁻¹ * ∑ x ∈ T, a x * star (ξ (x : ZMod q))) * ξ (b : ZMod q)) =
        ((q.totient : ℂ))⁻¹ * ∑ x ∈ T, a x *
          ∑ ξ : DirichletCharacter ℂ q, star (ξ (x : ZMod q)) * ξ (b : ZMod q) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun ξ _ => by ring
    rw [hR]
    have hO : ∀ x ∈ T, a x * ∑ ξ : DirichletCharacter ℂ q,
        star (ξ (x : ZMod q)) * ξ (b : ZMod q) =
        if x = b % q then a x * (q.totient : ℂ) else 0 := by
      intro x hx
      obtain ⟨hxr, hxc⟩ := mem_filter.mp hx
      rw [fiber_character_orthogonal (Nat.Coprime.symm hxc),
        Nat.mod_eq_of_lt (mem_range.mp hxr)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hO, Finset.sum_ite_eq' T (b % q), ite_eq_left hbq]
    have hm := ee_mod (-j) b q hq
    push_cast at hm
    simp only [a]
    rw [show -(j : ℝ) * (b : ℝ) / q = -↑j * ↑b / ↑q from rfl, hm]
    field_simp

/-- Removing the smooth weight on boxes. -/
theorem smooth_sum {Y K : ℕ} (hY : 0 < Y) (hK : 0 < K) {A a : Finset ℕ}
    (hA : A ⊆ Icc Y (4 * Y)) (ha : cvx A a) (η : ℝ → ℝ) (Cη : ℝ)
    (hlip : ∀ x y, |η x - η y| ≤ Cη * |x - y|)
    (hη : ∀ x, |η x| ≤ 1) (W δ : ℝ) (hW : 0 ≤ W) (hδ : |δ| ≤ 2 * W / (Y : ℝ))
    (χ : ℕ → ℂ) (hχ : ∀ b, ‖χ b‖ ≤ 1) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ s, cvx A s → ‖∑ b ∈ s, χ b‖ ≤ B) :
    ‖∑ b ∈ a, ((η ((b : ℝ) / Y) : ℝ) : ℂ) * ee (-δ * b) * χ b‖ ≤
      (4 * Y + 1) * ((Cη + 16 * W) / K) + (4 * K + 1) * B := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hC : 0 ≤ Cη := by
    have h := hlip 1 0
    have h' : 0 ≤ Cη * |(1 : ℝ) - 0| := (abs_nonneg _).trans h
    simpa using h'
  let g : ℝ → ℂ := fun x => ((η (x / Y) : ℝ) : ℂ) * ee (-δ * x)
  let bi : ℕ → ℕ := box_index K Y
  let c : ℕ → ℝ := fun i => Y * box_center K i
  have hmaps : ∀ b ∈ a, bi b ∈ range (4 * K + 1) := fun b hb =>
    box_index_mem hY (mem_Icc.mp (hA (ha.1 hb))).2
  have hsplit : (∑ b ∈ a, ((η ((b : ℝ) / Y) : ℝ) : ℂ) * ee (-δ * b) * χ b) =
      (∑ i ∈ range (4 * K + 1), g (c i) * ∑ b ∈ a.filter (fun b => bi b = i), χ b) +
      ∑ b ∈ a, (g b - g (c (bi b))) * χ b := by
    have h1 : (∑ i ∈ range (4 * K + 1), g (c i) * ∑ b ∈ a.filter (fun b => bi b = i), χ b) =
        ∑ b ∈ a, g (c (bi b)) * χ b := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [(mem_filter.mp hb).2]
    rw [h1, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [g]
    ring
  have hgn : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    simp only [g]
    rw [norm_mul, ee_size, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hη _
  have herr : ∀ b ∈ a, ‖(g b - g (c (bi b))) * χ b‖ ≤ (Cη + 16 * W) / K := by
    intro b hb
    obtain ⟨h0, hle, hgap⟩ := box_center_bounds (T := Y) (n := b) hK
    have hcY : c (bi b) / Y = box_center K (box_index K Y b) := by
      simp only [c, bi]
      field_simp
    have hd1 : |(b : ℝ) / Y - c (bi b) / Y| ≤ 1 / K := by
      rw [hcY, abs_of_nonneg (by linarith)]
      exact hgap
    have hd2 : |(b : ℝ) - c (bi b)| ≤ Y / K := by
      have : (b : ℝ) - c (bi b) = Y * ((b : ℝ) / Y - c (bi b) / Y) := by field_simp
      rw [this, abs_mul, abs_of_pos hY']
      calc (Y : ℝ) * |(b : ℝ) / Y - c (bi b) / Y| ≤ Y * (1 / K) :=
            mul_le_mul_of_nonneg_left hd1 hY'.le
        _ = Y / K := by ring
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hχ b)).trans ?_
    have hsplit2 : g b - g (c (bi b)) =
        ((η ((b : ℝ) / Y) - η (c (bi b) / Y) : ℝ) : ℂ) * ee (-δ * b) +
          ((η (c (bi b) / Y) : ℝ) : ℂ) * (ee (-δ * b) - ee (-δ * c (bi b))) := by
      simp only [g]
      push_cast
      ring
    rw [hsplit2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, ee_size, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have t1 : |η ((b : ℝ) / Y) - η (c (bi b) / Y)| ≤ Cη / K := by
      refine (hlip _ _).trans ?_
      calc Cη * |(b : ℝ) / Y - c (bi b) / Y| ≤ Cη * (1 / K) := mul_le_mul_of_nonneg_left hd1 hC
        _ = Cη / K := by ring
    have t2 : ‖ee (-δ * b) - ee (-δ * c (bi b))‖ ≤ 16 * W / K := by
      refine (box_ee_sub _ _).trans ?_
      rw [show -δ * (b : ℝ) - -δ * c (bi b) = -δ * ((b : ℝ) - c (bi b)) by ring, abs_mul, abs_neg]
      calc 8 * (|δ| * |(b : ℝ) - c (bi b)|) ≤ 8 * (2 * W / Y * (Y / K)) := by
            gcongr
        _ = 16 * W / K := by field_simp; ring
    calc |η ((b : ℝ) / Y) - η (c (bi b) / Y)| +
          |η (c (bi b) / Y)| * ‖ee (-δ * b) - ee (-δ * c (bi b))‖ ≤
          Cη / K + 1 * (16 * W / K) := by
          gcongr
          exact hη _
      _ = (Cη + 16 * W) / K := by ring
  rw [hsplit]
  have hcardA : ((a.card : ℕ) : ℝ) ≤ 4 * Y + 1 := by
    have h := card_le_card (ha.1.trans hA)
    rw [Nat.card_Icc] at h
    have : a.card ≤ 4 * Y + 1 := by omega
    exact_mod_cast this
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  gcongr
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _b ∈ a, (Cη + 16 * W) / K := sum_le_sum herr
      _ = (a.card : ℝ) * ((Cη + 16 * W) / K) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcardA (by positivity)
  · refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range (4 * K + 1), B := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hgn _)).trans ?_
        exact hB _ (cvx_trans ha (box_index_cvx K Y a i))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- Step 5(c) and Step 6 of the paper: the weighted sum of a non-exceptional character over a
convex piece of `A_Y` is small. -/
theorem L_bound {A₀ A₁ : ℝ} {N k' Y q Q : ℕ} {lam : ℕ → ℝ} [NeZero q] [NeZero (N * q)]
    (hN : 1 ≤ N) (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hP : KcThm26.HypP N A₀ A₁ (lam 1)) (hq1 : 1 ≤ q) (hqL : (q : ℝ) ≤ Real.log N ^ A₀)
    (hN2 : Real.exp (2 * lam 1) ≤ N) (hY : 1 ≤ Y)
    (hcop : ∀ b ∈ KcThm26.AY N (k' + 1) lam Y, b.Coprime (q * N))
    (hQ : Q ∣ N * q) (χ : DirichletCharacter ℂ Q) (hχ : χ ∉ exc q N Q)
    (η : ℝ → ℝ) (Cη : ℝ) (hlip : ∀ x y, |η x - η y| ≤ Cη * |x - y|) (hη : ∀ x, |η x| ≤ 1)
    (K : ℕ) (hK : 0 < K) (W δ : ℝ) (hW : 0 ≤ W) (hδ : |δ| ≤ 2 * W / (Y : ℝ)) (j : ℤ) (θ : ℝ)
    (hθ : θ = (j : ℝ) / q + δ) (a : Finset ℕ) (ha : cvx (KcThm26.AY N (k' + 1) lam Y) a) :
    ‖∑ b ∈ a, ((η ((b : ℝ) / Y) : ℝ) : ℂ) * ee (-θ * b) * χ (b : ZMod Q)‖ ≤
      q * ((4 * Y + 1) * ((Cη + 16 * W) / K) +
        (4 * K + 1) * (3 * Real.log N ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y))))) := by
  obtain ⟨c, hc1, hc2⟩ := ee_expand q j
  have hY0 : 0 < Y := hY
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hA : KcThm26.AY N (k' + 1) lam Y ⊆ Icc Y (4 * Y) := filter_subset _ _
  let χ' : DirichletCharacter ℂ q → DirichletCharacter ℂ (N * q) := fun ξ =>
    DirichletCharacter.changeLevel hQ χ * DirichletCharacter.changeLevel (dvd_mul_left q N) ξ
  let B : ℝ := 3 * Real.log N ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y)))
  have hlog4 : 0 ≤ Real.log (4 * (Y : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ Y := by exact_mod_cast hY
                        linarith)
  have hB0 : 0 ≤ B := by positivity
  have hC : 0 ≤ Cη := by
    have h := hlip 1 0
    have h' : 0 ≤ Cη * |(1 : ℝ) - 0| := (abs_nonneg _).trans h
    simpa using h'
  have hterm : ∀ b ∈ a, ((η ((b : ℝ) / Y) : ℝ) : ℂ) * ee (-θ * b) * χ (b : ZMod Q) =
      ∑ ξ : DirichletCharacter ℂ q, c ξ *
        (((η ((b : ℝ) / Y) : ℝ) : ℂ) * ee (-δ * b) * χ' ξ (b : ZMod (N * q))) := by
    intro b hb
    have hbc := hcop b (ha.1 hb)
    have hbq : b.Coprime q := Nat.Coprime.coprime_mul_right_right hbc
    have hsplit : ee (-θ * b) = ee (-(j : ℝ) * (b : ℝ) / q) * ee (-δ * b) := by
      rw [← ee_plus, hθ]
      congr 1
      field_simp
      ring
    rw [hsplit, hc2 b hbq, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun ξ _ => ?_
    simp only [χ']
    rw [twist_val hQ χ ξ b hbc]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ ξ : DirichletCharacter ℂ q,
      ‖∑ b ∈ a, ((η ((b : ℝ) / Y) : ℝ) : ℂ) * ee (-δ * b) * χ' ξ (b : ZMod (N * q))‖ ≤
        (4 * Y + 1) * ((Cη + 16 * W) / K) + (4 * K + 1) * B := by
    intro ξ
    refine smooth_sum hY0 hK hA ha η Cη hlip hη W δ hW hδ (fun b => χ' ξ (b : ZMod (N * q)))
      (fun b => DirichletCharacter.norm_le_one _ _) B hB0 ?_
    intro s hs
    refine AY_cvx_sum _ B ?_ hB0 s hs
    intro lo hi h1 h2 h3
    have hlo : 1 ≤ lo := hY.trans h1
    have h := asum hN hpos hsep hP hq1 hqL (χ' ξ) (twist_ne hQ χ hχ ξ) hN2 lo hi hlo (by omega)
    refine h.trans ?_
    have hhi : (1 : ℝ) ≤ hi := by exact_mod_cast hlo.trans h2
    have hhi4 : (hi : ℝ) ≤ 4 * Y := by exact_mod_cast h3
    have hl1 : Real.log (hi : ℝ) ≤ Real.log (4 * Y) := Real.log_le_log (by linarith) hhi4
    have hl0 : 0 ≤ Real.log (hi : ℝ) := Real.log_nonneg hhi
    simp only [B]
    gcongr
  calc
    _ ≤ ∑ ξ : DirichletCharacter ℂ q, ‖c ξ * ∑ b ∈ a, ((η ((b : ℝ) / Y) : ℝ) : ℂ) *
          ee (-δ * b) * χ' ξ (b : ZMod (N * q))‖ := by
      simp only [← Finset.mul_sum]
      exact norm_sum_le _ _
    _ ≤ ∑ _ξ : DirichletCharacter ℂ q, ((4 * Y + 1) * ((Cη + 16 * W) / K) + (4 * K + 1) * B) := by
      refine sum_le_sum fun ξ _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc1 ξ)).trans (hinner ξ)
    _ = ((univ : Finset (DirichletCharacter ℂ q)).card : ℝ) *
          ((4 * Y + 1) * ((Cη + 16 * W) / K) + (4 * K + 1) * B) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_chars_le q) (by positivity)

end KcMaj
