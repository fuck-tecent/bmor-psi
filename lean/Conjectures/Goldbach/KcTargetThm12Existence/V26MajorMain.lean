import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.V26Defs
import Conjectures.Goldbach.KcTargetThm12Existence.V26MajorBase
import Conjectures.Goldbach.KcTargetThm12Existence.V26MajorStruct

-- From Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Smooth.
section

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

end
end

-- From Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Layer.
section

/- B-Maj, the energy bounds. majorC and majorC_bound are forked from CM55.major and
CM55.major_bound (Conjectures.Goldbach.ChowlaMajorArcBilinearForm, origin/main 94ecfa98c), with
a general complex coefficient u in place of the Moebius function. The layer bound replaces
CM55.Frame.each: exceptional characters are few and the m-sum is small on them; on the other
characters the sum over A is small. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate

namespace KcMaj

def etaW (η : ℝ → ℝ) (Y : ℕ) (b : ℕ) : ℂ := ((η ((b : ℝ) / Y) : ℝ) : ℂ)

def majorC (S : Set ℝ) (H Y : ℕ) (A I J : Finset ℕ) (η ψ : ℝ → ℝ) (u v : ℕ → ℂ) : ℂ :=
  ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      u m * star (u r) * v n * star (v s) * ker S ψ H Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

set_option maxHeartbeats 800000 in
theorem majorC_bound (H Y : ℕ) (A I J : Finset ℕ) (η ψ : ℝ → ℝ) (u v : ℕ → ℂ)
    (W E : ℝ) (hW : 1 ≤ W) (hH : 0 < H) (hY : 0 < Y)
    (hψ : ∀ x, |x| ≤ 4 → ψ x = 1)
    (hmn : ∀ b ∈ A, ∀ m ∈ I, ∀ n ∈ J, b*m*n ≤ 4*Y*H)
    (hE : 0 ≤ E)
    (hb : ∀ θ ∈ arcs W Y, eng H A I J (phase H (etaW η Y) u v θ) ≤ E) :
    ‖majorC (arcs W Y) H Y A I J η ψ u v‖ ≤ E * (16 * W^3 / Y) := by
  let S := arcs W Y
  have hS : S ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1,h.2.1⟩
  let f := phase H (etaW η Y) u v
  let g := fun a b m r n s (θ : ℝ) =>
    if b*m*n % H = a*r*s % H then f θ b m n * conj (f θ a r s) else 0
  have hg : ∀ a b m r n s, Continuous (g a b m r n s) := by
    intro a b m r n s
    unfold g
    by_cases h : b*m*n % H = a*r*s % H
    · simp only [h, ite_true, f, phase, ee]; fun_prop
    · simp only [h, ite_false]; exact continuous_const
  have he : majorC S H Y A I J η ψ u v = ∫ θ in S, (eng H A I J (f θ) : ℂ) := by
    have hex (θ : ℝ) : (eng H A I J (f θ) : ℂ) =
        ∑ a ∈ A, ∑ b ∈ A, ∑ m ∈ I, ∑ r ∈ I, ∑ n ∈ J, ∑ s ∈ J, g a b m r n s θ :=
      (expand_eng H hH A I J (f θ)).trans (swap6 A I J (fun a b m r n s => g a b m r n s θ))
    simp_rw [hex]
    rw [integrate6 A I J S hS g hg]
    unfold majorC
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb' =>
      sum_congr rfl fun m hm => sum_congr rfl fun r hr =>
      sum_congr rfl fun n hn => sum_congr rfl fun s hs => ?_
    refine Eq.trans ?_ (kernel_eval S ψ H Y (b*m*n) (a*r*s) a b hψ hH hY
      (hmn b hb' m hm n hn) (hmn a ha r hr s hs)
      (etaW η Y b * u m * v n) (etaW η Y a * u r * v s))
    simp only [Nat.cast_mul, etaW, map_mul, Complex.conj_ofReal, Complex.star_def,
      Complex.ofReal_mul]
    ring
  rw [he]
  refine (norm_setIntegral_le_of_norm_le_const
    ((measure_mono hS).trans_lt isCompact_Icc.measure_lt_top) ?_).trans
      (mul_le_mul_of_nonneg_left (arc_bound W Y hW hY) hE)
  intro θ hθ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ eng H A I J (f θ) by
    unfold eng; positivity)]
  exact hb θ hθ

/- Elementary arithmetic -/

theorem prod_sub_one_bound (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, p ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    have hm : m ∉ s := fun h => lt_irrefl m (hlt m h)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (mem_insert_of_mem hp)
    have hm2 : 2 ≤ m := hs m (mem_insert_self m s)
    have hcard : s.card ≤ m - 2 := by
      have hsub : s ⊆ Ico 2 m := fun p hp => mem_Ico.mpr ⟨hs' p hp, hlt p hp⟩
      have := card_le_card hsub
      rwa [Nat.card_Ico] at this
    rw [prod_insert hm, prod_insert hm, card_insert_of_notMem hm]
    have h1 := ih hs'
    set X := ∏ p ∈ s, (p - 1)
    calc m * ∏ p ∈ s, p ≤ m * ((s.card + 1) * X) := Nat.mul_le_mul_left m h1
      _ ≤ (s.card + 1 + 1) * ((m - 1) * X) := by
        have : m * (s.card + 1) ≤ (s.card + 1 + 1) * (m - 1) := by
          obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
          have : s.card ≤ t := by omega
          rw [show t + 2 - 1 = t + 1 by omega]
          nlinarith
        calc m * ((s.card + 1) * X) = (m * (s.card + 1)) * X := by ring
          _ ≤ ((s.card + 1 + 1) * (m - 1)) * X := Nat.mul_le_mul_right X this
          _ = _ := by ring

theorem le_totient_mul (n : ℕ) : n ≤ n.totient * (n.primeFactors.card + 1) := by
  rcases Nat.eq_zero_or_pos n with h | hn
  · simp [h]
  have h1 := Nat.totient_mul_prod_primeFactors n
  have h2 := prod_sub_one_bound n.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h3 : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos (fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
  have : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      (n.totient * (n.primeFactors.card + 1)) * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← h1]
    calc n.totient * ∏ p ∈ n.primeFactors, p ≤
        n.totient * ((n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this h3

theorem card_primeFactors_le_log (n : ℕ) (hn : 0 < n) : n.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem natlog_le_real (n : ℕ) (hn : 0 < n) : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have h2 : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast h1
  have h3 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]

/-- `Q ≤ φ(Q) (2 log Q + 1)`. -/
theorem totient_lower (Q : ℕ) (hQ : 0 < Q) :
    (Q : ℝ) ≤ (Q.totient : ℝ) * (2 * Real.log Q + 1) := by
  have h1 : (Q : ℝ) ≤ (Q.totient : ℝ) * ((Q.primeFactors.card : ℝ) + 1) := by
    exact_mod_cast le_totient_mul Q
  have h2 : (Q.primeFactors.card : ℝ) ≤ 2 * Real.log Q :=
    (by exact_mod_cast card_primeFactors_le_log Q hQ : (Q.primeFactors.card : ℝ) ≤ Nat.log 2 Q).trans
      (natlog_le_real Q hQ)
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem sum_inv_divisors_le (R : ℕ) :
    (∑ d ∈ R.divisors, (1 : ℝ) / d) ≤ 1 + Real.log R := by
  have hsub : R.divisors ⊆ Icc 1 R := by
    intro d hd
    obtain ⟨hdR, hR⟩ := Nat.mem_divisors.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdR (Nat.pos_of_ne_zero hR),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hR) hdR⟩
  calc _ ≤ ∑ d ∈ Icc 1 R, (1 : ℝ) / d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (harmonic R : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast
      refine sum_congr rfl fun d _ => by ring
    _ ≤ _ := harmonic_le_one_add_log R

theorem card_divset_le (J : Finset ℕ) (T d : ℕ) (hJ : J ⊆ Ioc T (2 * T)) (hd : 0 < d) :
    ((divset J d).card : ℝ) ≤ 2 * T / d := by
  have h1 : (divset J d).card ≤ (J.filter (fun n => d ∣ n)).card := card_image_le
  have h2 : J.filter (fun n => d ∣ n) ⊆ (Ioc 0 (2 * T)).filter (fun n => d ∣ n) := by
    intro n hn
    obtain ⟨hnJ, hdn⟩ := mem_filter.mp hn
    obtain ⟨h3, h4⟩ := mem_Ioc.mp (hJ hnJ)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, h4⟩, hdn⟩
  have h3 := card_le_card h2
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h3
  have h4 : ((divset J d).card : ℝ) ≤ ((2 * T / d : ℕ) : ℝ) := by exact_mod_cast h1.trans h3
  refine h4.trans ?_
  have := Nat.cast_div_le (α := ℝ) (m := 2 * T) (n := d)
  push_cast at this
  exact this

/- One layer -/

theorem layer_bound {Q : ℕ} [NeZero Q] (a i j : Finset ℕ) (w u v : ℕ → ℂ)
    (S : Finset (DirichletCharacter ℂ Q)) (Y M P Z s Tj : ℝ) (X : ℕ)
    (hY : 0 ≤ Y) (hM : 0 ≤ M) (hP : 0 ≤ P) (hZ : 0 < Z) (hTj : 0 ≤ Tj)
    (hw : ∀ b ∈ a, ‖w b‖ ≤ 1) (hacard : (a.card : ℝ) ≤ 4 * Y)
    (hu : ∀ m ∈ i, ‖u m‖ ≤ 1) (hv : ∀ l ∈ j, ‖v l‖ ≤ P) (hjc : (j.card : ℝ) ≤ Tj)
    (hmn : ∀ m ∈ i, ∀ l ∈ j, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l < Q)
    (hS : (S.card : ℝ) ≤ s) (hUS : ∀ χ ∈ S, ‖ch Q i u χ‖ ≤ M / Z)
    (hLS : ∀ χ, χ ∉ S → ‖ch Q a w χ‖ ≤ Y / Z) :
    layer Q a i j w u v ≤ (Y / Z) ^ 2 * (P ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) +
      (Q.totient : ℝ)⁻¹ * (s * (4 * Y * (M / Z) * (P * Tj)) ^ 2) := by
  have hL : ∀ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ‖ ≤ 4 * Y := by
    intro χ
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _b ∈ a, (1 : ℝ) := sum_le_sum fun b hb => by
            rw [norm_mul]
            exact mul_le_one₀ (hw b hb) (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
      _ = a.card := by simp
      _ ≤ _ := hacard
  have hV : ∀ χ : DirichletCharacter ℂ Q, ‖ch Q j v χ‖ ≤ P * Tj := by
    intro χ
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _b ∈ j, P := sum_le_sum fun b hb => by
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans
              (hv b hb)
      _ = j.card * P := by simp
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hjc hP
  let c : ℝ := (4 * Y * (M / Z) * (P * Tj)) ^ 2
  have hpt : ∀ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ * ch Q i u χ * ch Q j v χ‖ ^ 2 ≤
      (Y / Z) ^ 2 * ‖ch Q i u χ * ch Q j v χ‖ ^ 2 + (if χ ∈ S then c else 0) := by
    intro χ
    by_cases h : χ ∈ S
    · rw [if_pos h]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [norm_mul, norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      gcongr
      · exact hL χ
      · exact hUS χ h
      · exact hV χ
    · rw [if_neg h, add_zero, mul_assoc, norm_mul, mul_pow]
      gcongr
      exact hLS χ h
  have hpair := fiber_pair_bound Q X i j u v P hP hu hv hmn
  have hsum : (∑ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ * ch Q i u χ * ch Q j v χ‖ ^ 2) ≤
      (Y / Z) ^ 2 * (∑ χ : DirichletCharacter ℂ Q, ‖ch Q i u χ * ch Q j v χ‖ ^ 2) + s * c := by
    refine (sum_le_sum fun χ _ => hpt χ).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    gcongr
  unfold layer
  have hφ : 0 ≤ (Q.totient : ℝ)⁻¹ := by positivity
  calc (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ * ch Q i u χ * ch Q j v χ‖ ^ 2
      ≤ (Q.totient : ℝ)⁻¹ * ((Y / Z) ^ 2 *
          (∑ χ : DirichletCharacter ℂ Q, ‖ch Q i u χ * ch Q j v χ‖ ^ 2) + s * c) :=
        mul_le_mul_of_nonneg_left hsum hφ
    _ = (Y / Z) ^ 2 * ((Q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ Q, ‖ch Q i u χ * ch Q j v χ‖ ^ 2) +
        (Q.totient : ℝ)⁻¹ * (s * c) := by ring
    _ ≤ _ := by gcongr

/- All layers -/

theorem cell_bound (q N : ℕ) [NeZero q] [NeZero N] (a i j : Finset ℕ) (w u v : ℕ → ℂ)
    (Y M T : ℕ) (P Z : ℝ) (hY : 1 ≤ Y) (hP : 100 ≤ P) (hZ : 0 < Z)
    (ha : a ⊆ Icc Y (4 * Y)) (hw : ∀ b ∈ a, ‖w b‖ ≤ 1) (hab : ∀ b ∈ a, b.Coprime (q * N))
    (hi : i ⊆ Ioc M (2 * M)) (hu : ∀ m ∈ i, ‖u m‖ ≤ 1) (him : ∀ m ∈ i, m.Coprime (q * N))
    (hj : j ⊆ Ioc T (2 * T)) (hv : ∀ n, ‖v n‖ ≤ P)
    (hmn : ∀ m ∈ i, ∀ n ∈ j, m * n < N) (hMT : M * T ≤ N)
    (hD : ∀ X : ℕ, X ≤ 4 * M * T → (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hphi : ∀ Q : ℕ, 0 < Q → Q ∣ q * N → (Q : ℝ) ≤ Q.totient * P)
    (hsumd : (∑ d ∈ (q * N).divisors, (1 : ℝ) / d) ≤ P)
    (hq : (q : ℝ) ≤ P)
    (hU : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ ∈ exc q N Q, ‖ch Q i u χ‖ ≤ M / Z)
    (hL : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ, χ ∉ exc q N Q → ‖ch Q a w χ‖ ≤ Y / Z) :
    eng (q * N) a i j (fun b m n => w b * u m * v n) ≤
      P ^ 7 * (Y : ℝ) ^ 2 * ((M : ℝ) * T) / Z ^ 2 := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hR : 0 < q * N := Nat.mul_pos hq0 hN0
  have hP0 : 0 < P := by linarith
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hMTr : (M : ℝ) * T ≤ N := by exact_mod_cast hMT
  have hacard : (a.card : ℝ) ≤ 4 * Y := by
    have h := card_le_card ha
    rw [Nat.card_Icc] at h
    have : a.card ≤ 4 * Y := by omega
    exact_mod_cast this
  rw [fiber_eq (q * N) a i j w u v hR hab him]
  let cst : ℝ := (Y : ℝ) ^ 2 * ((M : ℝ) * T) / Z ^ 2
  have hcst : 0 ≤ cst := by positivity
  have hlay : ∀ d ∈ (q * N).divisors, lay (q * N) d a i j w u v ≤ P ^ 6 * cst * (1 / d) := by
    intro d hd
    obtain ⟨hdR, _⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdR hR
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    set Q := q * N / d with hQdef
    have hQ0 : 0 < Q := Nat.div_pos (Nat.le_of_dvd hR hdR) hd0
    have hdQ : d * Q = q * N := Nat.mul_div_cancel' hdR
    have hQR : Q ∣ q * N := ⟨d, by rw [← hdQ, mul_comm]⟩
    haveI : NeZero Q := ⟨hQ0.ne'⟩
    have hQr : (Q : ℝ) * d = q * N := by
      have : ((d * Q : ℕ) : ℝ) = ((q * N : ℕ) : ℝ) := by rw [hdQ]
      push_cast at this; linarith
    unfold lay
    rw [dif_neg hQ0.ne']
    let X := 4 * M * T / d
    have hXr : (X : ℝ) ≤ 4 * M * T / d := by
      have := Nat.cast_div_le (α := ℝ) (m := 4 * M * T) (n := d)
      push_cast at this
      exact this
    have hmn' : ∀ m ∈ i, ∀ l ∈ divset j d, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l < Q := by
      intro m hm l hl
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hl
      obtain ⟨hnj, hdn⟩ := mem_filter.mp hn
      obtain ⟨hm1, hm2⟩ := mem_Ioc.mp (hi hm)
      obtain ⟨hn1, hn2⟩ := mem_Ioc.mp (hj hnj)
      have he : m * (n / d) * d = m * n := by rw [mul_assoc, Nat.div_mul_cancel hdn]
      have hmn2 := hmn m hm n hnj
      refine ⟨?_, ?_, ?_⟩
      · have : 0 < m * n := Nat.mul_pos (by omega) (by omega)
        exact Nat.pos_of_mul_pos_right (show 0 < m * (n / d) * d by omega)
      · apply (Nat.le_div_iff_mul_le hd0).mpr
        rw [he]
        calc m * n ≤ (2 * M) * (2 * T) := Nat.mul_le_mul hm2 hn2
          _ = 4 * M * T := by ring
      · have h1 : m * (n / d) * d < Q * d := by
          rw [he, mul_comm Q d, hdQ]
          exact lt_of_lt_of_le hmn2 (Nat.le_mul_of_pos_left N hq0)
        exact Nat.lt_of_mul_lt_mul_right h1
    have hjc := card_divset_le j T d hj hd0
    have hlb := layer_bound a i (divset j d) w u (fun l => v (d * l)) (exc q N Q)
      (Y : ℝ) (M : ℝ) P Z P (2 * T / d) X (by positivity) (by positivity) hP0.le hZ
      (by positivity) hw hacard hu (fun l _ => hv _) hjc hmn'
      ((exc_card q N Q hQR).trans hq) (hU Q hQR) (hL Q hQR)
    refine hlb.trans ?_
    have hDX := hD X (Nat.div_le_self _ _)
    have hφ : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ0
    have hφ' : (Q.totient : ℝ)⁻¹ ≤ P * d / N := by
      have h1 := hphi Q hQ0 hQR
      rw [inv_le_iff_one_le_mul₀ hφ]
      have hqN : (N : ℝ) ≤ Q * d := by
        rw [hQr]
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
        nlinarith
      calc (1 : ℝ) = N / N := (div_self hNr.ne').symm
        _ ≤ (Q * d) / N := by gcongr
        _ ≤ (Q.totient * P) * d / N := by gcongr
        _ = _ := by ring
    have t1 : (Y / Z : ℝ) ^ 2 * (P ^ 2 * ∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤
        4 * P ^ 5 * cst * (1 / d) := by
      calc _ ≤ (Y / Z : ℝ) ^ 2 * (P ^ 2 * ((4 * M * T / d) * P ^ 3)) := by
            gcongr
            exact hDX.trans (mul_le_mul_of_nonneg_right hXr (by positivity))
        _ = _ := by simp only [cst]; field_simp
    have t2 : (Q.totient : ℝ)⁻¹ * (P * (4 * Y * (M / Z) * (P * (2 * T / d))) ^ 2) ≤
        64 * P ^ 4 * cst * (1 / d) := by
      calc _ ≤ (P * d / N) * (P * (4 * Y * (M / Z) * (P * (2 * T / d))) ^ 2) :=
            mul_le_mul_of_nonneg_right hφ' (by positivity)
        _ = 64 * P ^ 4 * cst * (1 / d) * ((M * T) / N) := by
            simp only [cst]; field_simp; ring
        _ ≤ 64 * P ^ 4 * cst * (1 / d) * 1 := by
            gcongr
            rw [div_le_one hNr]; exact hMTr
        _ = _ := by ring
    have hP2 : 4 * P ^ 5 + 64 * P ^ 4 ≤ P ^ 6 := by
      have h4 : 0 ≤ P ^ 4 := by positivity
      have h5 : 4 * P + 64 ≤ P ^ 2 := by nlinarith
      calc 4 * P ^ 5 + 64 * P ^ 4 = P ^ 4 * (4 * P + 64) := by ring
        _ ≤ P ^ 4 * P ^ 2 := mul_le_mul_of_nonneg_left h5 h4
        _ = P ^ 6 := by ring
    calc _ ≤ 4 * P ^ 5 * cst * (1 / d) + 64 * P ^ 4 * cst * (1 / d) := add_le_add t1 t2
      _ = (4 * P ^ 5 + 64 * P ^ 4) * (cst * (1 / d)) := by ring
      _ ≤ P ^ 6 * (cst * (1 / d)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ d ∈ (q * N).divisors, P ^ 6 * cst * (1 / d) := sum_le_sum hlay
    _ = P ^ 6 * cst * ∑ d ∈ (q * N).divisors, (1 : ℝ) / d := by rw [mul_sum]
    _ ≤ P ^ 6 * cst * P := by gcongr
    _ = _ := by simp only [cst]; ring

end KcMaj

end
end

-- From Conjectures.Goldbach.KcTargetThm26BilinearV2.Major.Main.
section

/- B-Maj, the major-arc estimate with all size conditions on N stated as hypotheses. The
assembly follows CM55.finish (Conjectures.Goldbach.ChowlaMajorArcBilinearForm). -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace KcMaj

theorem AY_coprime {N k' Y q : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hq1 : 1 ≤ q) (hq : (q : ℝ) < Real.exp (lam 1)) :
    ∀ b ∈ KcThm26.AY N (k' + 1) lam Y, b.Coprime (q * N) := by
  intro b hb
  have hA := (mem_filter.mp hb).2
  have hdis := mark_disj (N := N) hpos hsep
  obtain ⟨f, hf, rfl⟩ := exists_of_inP (KcThm26.markSet N (k' + 1) lam) hdis hA
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  have hp := mem_filter.mp (hf i)
  obtain ⟨_, hpr, hnd, hlo, _⟩ := hp
  have hl := lam_ge_first hpos hsep ((i : ℕ) + 1) (by omega) (by omega)
  have hqp : (q : ℝ) < f i := hq.trans ((Real.exp_le_exp.mpr hl).trans_lt hlo)
  have hqp' : q < f i := by exact_mod_cast hqp
  rw [Nat.Prime.coprime_iff_not_dvd hpr]
  intro hd
  rcases (Nat.Prime.dvd_mul hpr).mp hd with h | h
  · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  · exact hnd h

theorem AY_le {N k' Y : ℕ} {lam : ℕ → ℝ} (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hne : (KcThm26.AY N (k' + 1) lam Y).Nonempty) : Y ≤ N ^ (k' + 1) := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨hbI, hA⟩ := mem_filter.mp hb
  have h1 := (mem_Icc.mp hbI).1
  have h2 := prod_le_of_inP (KcThm26.markSet N (k' + 1) lam) (mark_disj hpos hsep) N
    (fun i p hp => mark_le i p hp) hA
  simpa using h1.trans h2

def BoxEst (C : ℝ) : Prop :=
    ∀ (H M N Y R K : ℕ) (A I J : Finset ℕ) (w u v : ℕ → ℂ)
      (W V E F δ : ℝ),
      0 < M → 0 < N → 0 < Y → 0 < K → 0 ≤ W → 0 ≤ V →
      0 ≤ E → 0 ≤ F → M * N ≤ H →
      A ⊆ Finset.Icc Y (4 * Y) → I ⊆ Finset.Ioc M (2 * M) →
      J ⊆ Finset.Ioc N (2 * N) →
      (∀ b ∈ A, ‖w b‖ ≤ 1) → (∀ m ∈ I, ‖u m‖ ≤ 1) →
      (∀ n ∈ J, ‖v n‖ ≤ V) → |δ| ≤ 2 * W / (Y : ℝ) →
      eng R A I J (fun _ _ _ => 1) ≤ F →
      (∀ a, cvx A a → ∀ i, cvx I i → ∀ j ⊆ J,
        eng R a i j (fun b m n => w b * u m * v n) ≤ E) →
      eng R A I J (fun b m n => w b * u m * v n * ee (δ * (↑(b * m * n) : ℝ) / H)) ≤
        C * ((K : ℝ)^6 * E + (W / K)^2 * V^2 * F)

theorem boxEst_exists : ∃ C : ℝ, 0 < C ∧ BoxEst C := box_phase

/-- The m-sum against an exceptional character, from condition (d). -/
theorem U_part {N q Q M₁ a b : ℕ} [NeZero q] {A₀ A₁ Z : ℝ} {α u : ℕ → ℂ} {cL : ℂ}
    (hu : ∀ m, u m = cL⁻¹ * α m) (I : Finset ℕ) (hIsub : I ⊆ Ioc a b)
    (hα0 : ∀ m, m ∉ I → α m = 0) (hcop : ∀ m ∈ I, m.Coprime (q * N))
    (ha1 : M₁ ≤ a) (hb1 : b ≤ 2 * M₁) (hM : KcThm26.CondM N A₀ A₁ M₁ α)
    (hqW : (q : ℝ) ≤ Real.log N ^ A₀) (hL0 : 0 ≤ Real.log (N : ℝ))
    (hcZ : ‖cL⁻¹‖ * Real.log N ^ (-A₁) ≤ 1 / Z)
    (i' : Finset ℕ) (hi' : cvx I i') (χ : DirichletCharacter ℂ Q) (hχ : χ ∈ exc q N Q) :
    ‖ch Q i' u χ‖ ≤ M₁ / Z := by
  have hZ : 0 ≤ 1 / Z := (by positivity : 0 ≤ ‖cL⁻¹‖ * Real.log N ^ (-A₁)).trans hcZ
  obtain ⟨ξ, hξ⟩ := exc_char hχ
  rcases i'.eq_empty_or_nonempty with he | hne'
  · simp only [ch, he, sum_empty, norm_zero]
    have : (0 : ℝ) ≤ M₁ * (1 / Z) := by positivity
    simpa [div_eq_mul_inv] using this
  have hlo : i'.min' hne' ∈ I := hi'.1 (min'_mem _ _)
  have hhi : i'.max' hne' ∈ I := hi'.1 (max'_mem _ _)
  obtain ⟨hlo1, _⟩ := mem_Ioc.mp (hIsub hlo)
  obtain ⟨_, hhi2⟩ := mem_Ioc.mp (hIsub hhi)
  have hsub' : i' ⊆ Ioc (i'.min' hne' - 1) (i'.max' hne') := fun m hm =>
    mem_Ioc.mpr ⟨by have := i'.min'_le m hm; omega, i'.le_max' m hm⟩
  have hsum : ch Q i' u χ = cL⁻¹ * ∑ m ∈ Ioc (i'.min' hne' - 1) (i'.max' hne'),
      α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ))) := by
    unfold ch
    have e1 : (∑ m ∈ i', u m * χ (m : ZMod Q)) = ∑ m ∈ i', cL⁻¹ *
        (α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ)))) := by
      refine sum_congr rfl fun m hm => ?_
      rw [hξ m (hcop m (hi'.1 hm)), hu m]
      simp only [Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one]
      ring
    rw [e1, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_subset hsub' (fun m hm hm' => ?_)
    have h0 : α m = 0 := by
      by_contra hα
      have hmI : m ∈ I := by
        by_contra h
        exact hα (hα0 m h)
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hm
      exact hm' (hi'.2 _ (min'_mem _ _) _ (max'_mem _ _) m hmI (by omega) h2)
    simp [h0]
  rw [hsum, norm_mul]
  have hc := hM q ξ hqW 0 (by simpa using Real.rpow_nonneg hL0 A₁) (i'.min' hne' - 1)
    (i'.max' hne') (by omega) (by omega)
  calc ‖cL⁻¹‖ * ‖∑ m ∈ Ioc (i'.min' hne' - 1) (i'.max' hne'), α m * ξ (m : ZMod q) *
        ((m : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ)))‖ ≤ ‖cL⁻¹‖ * (M₁ * Real.log N ^ (-A₁)) :=
        mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ = M₁ * (‖cL⁻¹‖ * Real.log N ^ (-A₁)) := by ring
    _ ≤ M₁ * (1 / Z) := mul_le_mul_of_nonneg_left hcZ (by positivity)
    _ = M₁ / Z := by ring

/-- Arithmetic for the sum over A. -/
theorem L_arith {q W Y Cη K₂ L A₁ Z kk : ℝ} (hq : q ≤ W) (hq0 : 0 ≤ q) (hY : 1 ≤ Y)
    (hC : 0 ≤ Cη) (hW : 0 ≤ W) (hK₂ : 0 < K₂) (hLA : 0 ≤ L ^ (-A₁))
    (hlogY : Real.log (4 * Y) ≤ 2 + kk) (hlog4 : 0 ≤ Real.log (4 * Y))
    (hsmall : W * (5 * ((Cη + 16 * W) / K₂) + (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * (3 + kk)))) ≤
      1 / Z) :
    q * ((4 * Y + 1) * ((Cη + 16 * W) / K₂) +
      (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y))))) ≤ Y / Z := by
  have h0 : 0 ≤ (Cη + 16 * W) / K₂ := by positivity
  have t1 : (4 * Y + 1) * ((Cη + 16 * W) / K₂) ≤ Y * (5 * ((Cη + 16 * W) / K₂)) := by nlinarith
  have t2 : 3 * L ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y))) ≤
      Y * (3 * L ^ (-A₁) * (4 * (3 + kk))) := by
    have : 4 * Y * (1 + Real.log (4 * Y)) ≤ Y * (4 * (3 + kk)) := by nlinarith
    calc 3 * L ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y))) ≤
        3 * L ^ (-A₁) * (Y * (4 * (3 + kk))) := by gcongr
      _ = _ := by ring
  calc q * ((4 * Y + 1) * ((Cη + 16 * W) / K₂) +
        (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y)))))
      ≤ W * (Y * (5 * ((Cη + 16 * W) / K₂)) +
        (4 * K₂ + 1) * (Y * (3 * L ^ (-A₁) * (4 * (3 + kk))))) := by
        gcongr
    _ = Y * (W * (5 * ((Cη + 16 * W) / K₂) +
        (4 * K₂ + 1) * (3 * L ^ (-A₁) * (4 * (3 + kk))))) := by ring
    _ ≤ Y * (1 / Z) := mul_le_mul_of_nonneg_left hsmall (by linarith)
    _ = Y / Z := by ring

theorem count_part {R M₁ M₂ Y : ℕ} {P : ℝ} (A I J : Finset ℕ) (hR : 0 < R) (hY : 1 ≤ Y)
    (hA4 : A ⊆ Icc Y (4 * Y)) (hAc : ∀ b ∈ A, b.Coprime R)
    (hprod : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂ ∧ m * n < R)
    (hD : (∑ x ∈ Icc 1 (4 * M₁ * M₂), (x.divisors.card : ℝ) ^ 2) ≤ (4 * M₁ * M₂ : ℕ) * P ^ 3) :
    eng R A I J (fun _ _ _ => 1) ≤ 64 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) := by
  refine (fiber_count_bound R (4 * M₁ * M₂) A I J hR hAc hprod).trans ?_
  have hAc' : (A.card : ℝ) ≤ 4 * Y := by
    have h := card_le_card hA4
    rw [Nat.card_Icc] at h
    have : A.card ≤ 4 * Y := by omega
    exact_mod_cast this
  have hP3 : 0 ≤ ((4 * M₁ * M₂ : ℕ) : ℝ) * P ^ 3 :=
    (by positivity : (0 : ℝ) ≤ ∑ x ∈ Icc 1 (4 * M₁ * M₂), (x.divisors.card : ℝ) ^ 2).trans hD
  calc (A.card : ℝ) ^ 2 * ∑ x ∈ Icc 1 (4 * M₁ * M₂), (x.divisors.card : ℝ) ^ 2
      ≤ (4 * Y) ^ 2 * (((4 * M₁ * M₂ : ℕ) : ℝ) * P ^ 3) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) hAc' 2) hD (by positivity) (by positivity)
    _ = 64 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) := by push_cast; ring

set_option maxHeartbeats 1600000 in
theorem arc_energy {N k' M₁ M₂ a b Y K K₂ : ℕ} [NeZero N] {lam : ℕ → ℝ}
    {A₀ A₁ Cη Cb P Z W kk : ℝ} {A I J : Finset ℕ} {α u β : ℕ → ℂ} {cL : ℂ} {η : ℝ → ℝ}
    (hA : A = KcThm26.AY N (k' + 1) lam Y)
    (hBox : BoxEst Cb) (hCb : 0 < Cb)
    (hlip : ∀ x y, |η x - η y| ≤ Cη * |x - y|) (hη1 : ∀ x, |η x| ≤ 1)
    (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hP : KcThm26.HypP N A₀ A₁ (lam 1)) (hexp2 : Real.exp (2 * lam 1) ≤ N)
    (hM : KcThm26.CondM N A₀ A₁ M₁ α) (hu : ∀ m, u m = cL⁻¹ * α m)
    (hα0 : ∀ m, m ∉ I → α m = 0) (hIsub : I ⊆ Ioc a b) (ha1 : M₁ ≤ a) (hb1 : b ≤ 2 * M₁)
    (hIM : I ⊆ Ioc M₁ (2 * M₁)) (hJM : J ⊆ Ioc M₂ (2 * M₂))
    (hu1 : ∀ m, ‖u m‖ ≤ 1) (hvP : ∀ n, ‖β n‖ ≤ P)
    (hmn : ∀ m ∈ I, ∀ n ∈ J, m * n < N) (hMN : M₁ * M₂ ≤ N)
    (hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hY : 1 ≤ Y) (hK : 0 < K) (hK₂ : 0 < K₂) (hM10 : 0 < M₁) (hM20 : 0 < M₂)
    (hL1 : 1 < Real.log N) (hW : W = Real.log N ^ A₀) (hW1 : 1 ≤ W) (hWP : W ≤ P) (hWN : W ≤ N)
    (hP100 : 100 ≤ P) (hP4 : 4 * Real.log N + 2 ≤ P) (hZ0 : 0 < Z)
    (hcZ : ‖cL⁻¹‖ * Real.log N ^ (-A₁) ≤ 1 / Z)
    (hIcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ m ∈ I, m.Coprime (q * N))
    (hAcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ b ∈ A, b.Coprime (q * N))
    (hlogY : Real.log (4 * Y) ≤ 2 + kk)
    (hLsmall : W * (5 * ((Cη + 16 * W) / K₂) +
        (4 * K₂ + 1) * (3 * Real.log N ^ (-A₁) * (4 * (3 + kk)))) ≤ 1 / Z)
    (θ : ℝ) (hθ : θ ∈ arcs W Y) :
    eng N A I J (phase N (etaW η Y) u β θ) ≤ (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) *
      (W * Cb * ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (W / K) ^ 2 * P ^ 2 * (64 * P ^ 3))) := by
  obtain ⟨_, _, q, hq, j, _, _, hδ⟩ := hθ
  obtain ⟨hq1, hq2⟩ := mem_Icc.mp hq
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : 1 ≤ N := hN0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hY0 : 0 < Y := hY
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hP0 : 0 < P := by linarith
  have hqW : (q : ℝ) ≤ W := (Nat.cast_le.mpr hq2).trans (Nat.floor_le (by linarith))
  have hqW' : (q : ℝ) ≤ Real.log N ^ A₀ := hW ▸ hqW
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero (N * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  haveI : NeZero (q * N) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hR : 0 < q * N := Nat.mul_pos (by omega) hN0
  have hA4 : A ⊆ Icc Y (4 * Y) := by rw [hA]; exact filter_subset _ _
  set δ := θ - (j : ℝ) / q with hδdef
  let w' : ℕ → ℂ := fun b => etaW η Y b * ee (-θ * b)
  have hw' : ∀ b ∈ A, ‖w' b‖ ≤ 1 := by
    intro b _
    simp only [w', etaW]
    rw [norm_mul, ee_size, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hη1 _
  have hlogqN : Real.log ((q * N : ℕ) : ℝ) ≤ 2 * Real.log N := by
    have hqN : (q : ℝ) * N ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right (hqW.trans hWN) hNr.le
    have h1 : Real.log ((q * N : ℕ) : ℝ) ≤ Real.log ((N : ℝ) * N) := by
      apply Real.log_le_log (by positivity)
      push_cast; exact hqN
    rw [Real.log_mul hNr.ne' hNr.ne'] at h1
    linarith
  have hphi : ∀ Q : ℕ, 0 < Q → Q ∣ q * N → (Q : ℝ) ≤ Q.totient * P := by
    intro Q hQ0 hQ
    refine (totient_lower Q hQ0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : Real.log (Q : ℝ) ≤ Real.log ((q * N : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hQ0) (by exact_mod_cast Nat.le_of_dvd hR hQ)
    linarith
  have hsumd : (∑ d ∈ (q * N).divisors, (1 : ℝ) / d) ≤ P :=
    (sum_inv_divisors_le (q * N)).trans (by linarith)
  have hprod : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂ ∧ m * n < q * N := by
    intro m hm n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.mp (hIM hm)
    obtain ⟨h3, h4⟩ := mem_Ioc.mp (hJM hn)
    refine ⟨Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
    · calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul h2 h4
        _ = 4 * M₁ * M₂ := by ring
    · exact (hmn m hm n hn).trans_le (Nat.le_mul_of_pos_left N (by omega))
  have hcount := count_part (P := P) A I J hR hY hA4 (hAcop q hq1 hqW) hprod (hD _ le_rfl)
  have hEc : ∀ a', cvx A a' → ∀ i', cvx I i' → ∀ j' ⊆ J,
      eng (q * N) a' i' j' (fun b m n => w' b * u m * β n) ≤
        P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2 := by
    intro a' ha' i' hi' j' hj'
    have hUq : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ ∈ exc q N Q,
        ‖ch Q i' u χ‖ ≤ M₁ / Z := fun Q _ _ χ hχ =>
      U_part hu I hIsub hα0 (hIcop q hq1 hqW) ha1 hb1 hM hqW' hL0.le hcZ i' hi' χ hχ
    have hLq : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ, χ ∉ exc q N Q →
        ‖ch Q a' w' χ‖ ≤ Y / Z := by
      intro Q _ hQ χ hχ
      have hQ' : Q ∣ N * q := by rw [mul_comm]; exact hQ
      have ha'' : cvx (KcThm26.AY N (k' + 1) lam Y) a' := hA ▸ ha'
      have h := L_bound (k' := k') hN1 hpos hsep hP hq1 hqW' hexp2 hY
        (hA ▸ hAcop q hq1 hqW) hQ' χ hχ η Cη hlip hη1 K₂ hK₂ W δ (by linarith) hδ j θ
        (by rw [hδdef]; ring) a' ha''
      have he : ch Q a' w' χ = ∑ b ∈ a', ((η ((b : ℝ) / Y) : ℝ) : ℂ) * ee (-θ * b) *
          χ (b : ZMod Q) := rfl
      rw [he]
      refine h.trans (L_arith hqW (by positivity) hYr ?_ (by linarith)
        (by exact_mod_cast hK₂) (Real.rpow_nonneg hL0.le _) hlogY
        (Real.log_nonneg (by linarith)) hLsmall)
      have h' := hlip 1 0
      have h'' : 0 ≤ Cη * |(1 : ℝ) - 0| := (abs_nonneg _).trans h'
      simpa using h''
    exact cell_bound q N a' i' j' w' u β Y M₁ M₂ P Z hY hP100 hZ0 (ha'.1.trans hA4)
      (fun b hb => hw' b (ha'.1 hb)) (fun b hb => hAcop q hq1 hqW b (ha'.1 hb))
      (hi'.1.trans hIM) (fun m _ => hu1 m) (fun m hm => hIcop q hq1 hqW m (hi'.1 hm))
      (hj'.trans hJM) hvP (fun m hm n hn => hmn m (hi'.1 hm) n (hj' hn)) hMN hD
      hphi hsumd (hqW.trans hWP) hUq hLq
  have hbx := hBox N M₁ M₂ Y (q * N) K A I J w' u β W P
    (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) (64 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))
    δ hM10 hM20 hY0 hK (by linarith) hP0.le (by positivity) (by positivity) hMN hA4 hIM hJM hw'
    (fun m _ => hu1 m) (fun n _ => hvP n) hδ hcount hEc
  calc eng N A I J (phase N (etaW η Y) u β θ)
      ≤ q * eng (q * N) A I J (fun b m n => etaW η Y b * ee (-θ * b) * u m * β n *
          ee ((θ - (j : ℝ) / q) * (↑(b * m * n) : ℝ) / N)) :=
        phase_le N q A I J (etaW η Y) u β j θ hN0 hq1
    _ ≤ q * (Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
          (W / K) ^ 2 * P ^ 2 * (64 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)))) :=
        mul_le_mul_of_nonneg_left hbx (by positivity)
    _ ≤ W * (Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
          (W / K) ^ 2 * P ^ 2 * (64 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)))) :=
        mul_le_mul_of_nonneg_right hqW (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem main_estimate {θ₂ ζ C E A₀ A₁ B₀ δc ηc Cη Cb C' P Z : ℝ} {N k' : ℕ} [NeZero N]
    {lam : ℕ → ℝ} {M₁ M₂ a b c₂ d₂ Y K K₂ : ℕ} {α β : ℕ → ℂ} {η ψ : ℝ → ℝ}
    (hBox : BoxEst Cb) (hCb : 0 < Cb)
    (hlip : ∀ x y, |η x - η y| ≤ Cη * |x - y|) (hηb : KcThm26.IsBump η)
    (hψb : KcThm26.IsCutoff ψ) (hA₀ : 0 < A₀)
    (hfam : KcThm26.Family N (k' + 1) lam B₀ θ₂)
    (hran : KcThm26.Ranges N δc ηc M₁ M₂ a b c₂ d₂) (hηc : 0 < ηc)
    (hco : KcThm26.Coeffs N C ζ a b c₂ d₂ α β)
    (hM : KcThm26.CondM N A₀ A₁ M₁ α) (hP : KcThm26.HypP N A₀ A₁ (lam 1))
    (hY : 1 ≤ Y) (hne : (KcThm26.AY N (k' + 1) lam Y).Nonempty)
    (hK : 0 < K) (hK₂ : 0 < K₂)
    (hL1 : 1 < Real.log N)
    (hpos : 0 < lam 1)
    (hWexp : Real.log N ^ A₀ < Real.exp (lam 1))
    (hWz : Real.log N ^ A₀ < Real.exp (Real.log N ^ ζ))
    (hexp2 : Real.exp (2 * lam 1) ≤ N)
    (hWN : Real.log N ^ A₀ ≤ N)
    (hP100 : 100 ≤ P) (hPC : Real.log N ^ C ≤ P) (hWP : Real.log N ^ A₀ ≤ P)
    (hP4 : 4 * Real.log N + 2 ≤ P) (hZ0 : 0 < Z)
    (hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hZU : (Real.log N ^ C)⁻¹ * Real.log N ^ (-A₁) ≤ 1 / Z)
    (hLsmall : Real.log N ^ A₀ * (5 * ((Cη + 16 * Real.log N ^ A₀) / K₂) +
        (4 * K₂ + 1) * (3 * Real.log N ^ (-A₁) * (4 * (3 + (k' + 1) * Real.log N)))) ≤ 1 / Z)
    (hfinal : (Real.log N ^ C) ^ 2 * (Real.log N ^ A₀ * Cb *
        ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (64 * P ^ 3))) *
          (16 * (Real.log N ^ A₀) ^ 3) ≤ C' * Real.log N ^ (-E)) :
    ‖KcThm26.QmajY N (k' + 1) lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E) := by
  obtain ⟨_, _, hsep⟩ := hfam
  obtain ⟨hM1, hM2, _, hX2, ha1, hb1, hc1, hd1, hmnR⟩ := hran
  obtain ⟨hαb, hβb, hαs, _⟩ := hco
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hW1 : 1 ≤ Real.log N ^ A₀ := Real.one_le_rpow hL1.le hA₀.le
  have hY0 : 0 < Y := hY
  have hNd : 0 < (N : ℝ) ^ δc := Real.rpow_pos_of_pos hNr _
  have hM10 : 0 < M₁ := by exact_mod_cast hNd.trans_le hM1
  have hM20 : 0 < M₂ := by exact_mod_cast hNd.trans_le hM2
  have hMN : M₁ * M₂ ≤ N := by exact_mod_cast hX2
  have hη1 : ∀ x, |η x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hηb.2.2 x).1]; exact (hηb.2.2 x).2
  have hmn : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c₂ d₂, m * n < N := by
    intro m hm n hn
    have h := hmnR m hm n hn
    have h2 : ((m * n : ℕ) : ℝ) < N := by
      push_cast at h ⊢
      nlinarith
    exact_mod_cast h2
  have hLC : 0 < Real.log (N : ℝ) ^ C := Real.rpow_pos_of_pos hL0 C
  set I := (Ioc a b).filter (fun m => (m = 1 ∨ Real.exp (Real.log N ^ ζ) < (m.minFac : ℝ)) ∧
    Nat.Coprime m N) with hIdef
  set cL : ℂ := ((Real.log N ^ C : ℝ) : ℂ) with hcLdef
  have hcL : cL ≠ 0 := by rw [hcLdef]; exact_mod_cast hLC.ne'
  set u : ℕ → ℂ := fun m => cL⁻¹ * α m with hudef
  have hα0 : ∀ m, m ∉ I → α m = 0 := by
    intro m hm
    apply hαs m
    rintro ⟨h1, h2, h3, h4⟩
    exact hm (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, h2⟩, h3, h4⟩)
  have hIsub : I ⊆ Ioc a b := filter_subset _ _
  have hIM : I ⊆ Ioc M₁ (2 * M₁) := fun m hm => by
    obtain ⟨h1, h2⟩ := mem_Ioc.mp (hIsub hm)
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hJM : Ioc c₂ d₂ ⊆ Ioc M₂ (2 * M₂) := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  have hcn : ‖cL⁻¹‖ = (Real.log N ^ C)⁻¹ := by
    rw [hcLdef, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLC]
  have hu1 : ∀ m, ‖u m‖ ≤ 1 := by
    intro m
    rw [hudef, norm_mul, hcn, inv_mul_le_iff₀ hLC, mul_one]
    exact hαb m
  have hIcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ A₀ → ∀ m ∈ I, m.Coprime (q * N) := by
    intro q hq1 hqW m hm
    obtain ⟨_, hr, hcN⟩ := mem_filter.mp hm
    refine Nat.Coprime.mul_right ?_ hcN
    rcases hr with h | h
    · rw [h]; exact Nat.coprime_one_left q
    · apply Nat.coprime_of_lt_minFac (by omega)
      have : (q : ℝ) < m.minFac := hqW.trans_lt (hWz.trans h)
      exact_mod_cast this
  have hAcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ A₀ →
      ∀ b ∈ KcThm26.AY N (k' + 1) lam Y, b.Coprime (q * N) :=
    fun q hq1 hqW => AY_coprime hpos hsep hq1 (hqW.trans_lt hWexp)
  have hYk : Y ≤ N ^ (k' + 1) := AY_le hpos hsep hne
  have hlogY : Real.log (4 * Y) ≤ 2 + (k' + 1) * Real.log N := by
    have h1 : Real.log (4 * (Y : ℝ)) = Real.log 4 + Real.log Y :=
      Real.log_mul (by norm_num) (by positivity)
    have h2 : Real.log (Y : ℝ) ≤ (k' + 1) * Real.log N := by
      have : (Y : ℝ) ≤ (N : ℝ) ^ (k' + 1) := by exact_mod_cast hYk
      have h3 := Real.log_le_log (by positivity) this
      rw [Real.log_pow] at h3
      push_cast at h3
      exact h3
    have h4 : Real.log (4 : ℝ) ≤ 2 := by
      have h5 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hsu : ∀ r, star (u r) = cL⁻¹ * star (α r) := by
    intro r
    rw [hudef, hcLdef]
    simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hker : ∀ t a' b', KcThm26.Hmaj N ψ A₀ Y t a' b' =
      ker (arcs (Real.log N ^ A₀) Y) ψ N Y t a' b' := fun _ _ _ => rfl
  have hQ : KcThm26.QmajY N (k' + 1) lam η ψ A₀ (Ioc a b) (Ioc c₂ d₂) α β Y =
      cL ^ 2 * majorC (arcs (Real.log N ^ A₀) Y) N Y (KcThm26.AY N (k' + 1) lam Y) I
        (Ioc c₂ d₂) η ψ u β := by
    unfold KcThm26.QmajY majorC
    rw [Finset.mul_sum]
    refine sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_subset hIsub (fun m _ hm => by simp [hα0 m hm]), Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_subset hIsub (fun r _ hr => by simp [hα0 r hr]), Finset.mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [hsu, hker, hudef]
    field_simp
  have hmn' : ∀ m ∈ I, ∀ n ∈ Ioc c₂ d₂, m * n < N := fun m hm n hn => hmn m (hIsub hm) n hn
  set Et : ℝ := (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) * (Real.log N ^ A₀ * Cb * ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 +
    (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (64 * P ^ 3))) with hEt
  have hEt0 : 0 ≤ Et := by
    have : 0 ≤ P := by linarith
    positivity
  have hb : ∀ θ ∈ arcs (Real.log N ^ A₀) Y,
      eng N (KcThm26.AY N (k' + 1) lam Y) I (Ioc c₂ d₂) (phase N (etaW η Y) u β θ) ≤ Et :=
    fun θ hθ => arc_energy rfl hBox hCb hlip hη1 hpos hsep hP hexp2 hM (fun m => rfl) hα0 hIsub
      ha1 hb1 hIM hJM hu1 (fun n => (hβb n).trans hPC) hmn' hMN hD hY hK hK₂ hM10 hM20 hL1 rfl
      hW1 hWP hWN hP100 hP4 hZ0 (by rw [hcn]; exact hZU) hIcop hAcop hlogY hLsmall θ hθ
  have hmn4 : ∀ b' ∈ KcThm26.AY N (k' + 1) lam Y, ∀ m ∈ I, ∀ n ∈ Ioc c₂ d₂,
      b' * m * n ≤ 4 * Y * N := by
    intro b' hb' m hm n hn
    rw [mul_assoc]
    exact Nat.mul_le_mul (mem_Icc.mp ((filter_subset _ _) hb')).2 (hmn' m hm n hn).le
  have hmaj := majorC_bound N Y (KcThm26.AY N (k' + 1) lam Y) I (Ioc c₂ d₂) η ψ u β
    (Real.log N ^ A₀) Et hW1 hN0 hY0 hψb.2.1 hmn4 hEt0 hb
  rw [hQ, norm_mul, norm_pow]
  have hcn' : ‖cL‖ = Real.log N ^ C := by
    rw [hcLdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLC]
  rw [hcn']
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY0
  calc (Real.log N ^ C) ^ 2 * ‖majorC (arcs (Real.log N ^ A₀) Y) N Y (KcThm26.AY N (k' + 1) lam Y)
        I (Ioc c₂ d₂) η ψ u β‖ ≤ (Real.log N ^ C) ^ 2 *
        (Et * (16 * (Real.log N ^ A₀) ^ 3 / Y)) :=
        mul_le_mul_of_nonneg_left hmaj (by positivity)
    _ = ((M₁ : ℝ) * M₂) * Y * ((Real.log N ^ C) ^ 2 * (Real.log N ^ A₀ * Cb *
          ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (64 * P ^ 3))) *
          (16 * (Real.log N ^ A₀) ^ 3)) := by
        rw [hEt]; field_simp
    _ ≤ ((M₁ : ℝ) * M₂) * Y * (C' * Real.log N ^ (-E)) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = _ := by ring

end KcMaj

end
end
