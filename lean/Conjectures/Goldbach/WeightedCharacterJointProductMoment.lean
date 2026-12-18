import Mathlib

open Finset

private def mismatch (q : ℕ) (a b : ℤ) : Prop :=
  (a : ZMod q) = (b : ZMod q) ∧ a ≠ b

open scoped Classical

private theorem mismatch_count {q : ℕ} (hq : 0 < q)
    {X : Finset ℤ} {u v B L Y H : ℤ} (hu : IsUnit (u : ZMod q))
    (hB : 0 < B) (hY : B ≤ Y) (hH : 0 ≤ H) (huB : B ≤ u) (hvB : B ≤ v)
    (hX : ∀ x ∈ X, L ≤ x ∧ x < L + Y)
    (hw : ∀ x ∈ X, ∀ y ∈ X, |u * x - v * y| ≤ H) :
    (((X ×ˢ X).filter fun p => mismatch q (u * p.1) (v * p.2)).card : ℝ) ≤
      4 * H * Y / ((q : ℝ) * B) := by
  let g : ℤ := Int.gcd u v
  have hg : 0 < g := by
    unfold g
    exact_mod_cast Int.gcd_pos_of_ne_zero_left v (hB.trans_le huB).ne'
  have hvg : g ∣ v := Int.gcd_dvd_right _ _
  have hug : g ∣ u := Int.gcd_dvd_left _ _
  have hgu : IsUnit (g : ZMod q) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod q)) hug) hu
  let T := (q : ℤ) * g
  have ht : 0 < T := by unfold T; positivity
  let d (p : ℤ × ℤ) := u * p.1 - v * p.2
  let A := (X ×ˢ X).filter fun p => mismatch q (u * p.1) (v * p.2)
  -- Since g is a unit modulo q, each nonzero displacement is a multiple of q*g.
  have hdiv (p : ℤ × ℤ) (hp : p ∈ A) : T ∣ d p := by
    have hc := (mem_filter.mp hp).2.1
    have hd : (d p : ZMod q) = 0 := by
      rw [show d p = u * p.1 - v * p.2 from rfl, Int.cast_sub, hc, sub_self]
    obtain ⟨k, hk⟩ := show g ∣ d p from
      dvd_sub (dvd_mul_of_dvd_left hug _) (dvd_mul_of_dvd_left hvg _)
    have hkq : (q : ℤ) ∣ k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      apply hgu.mul_left_cancel
      rw [← Int.cast_mul, ← hk, hd, mul_zero]
    rw [hk, show T = g * q from mul_comm _ _]
    exact mul_dvd_mul_left _ hkq
  let D := H / T
  let K := Y * g / B
  have hD : 0 ≤ D := Int.ediv_nonneg hH ht.le
  have hYp : 0 < Y := hB.trans_le hY
  have hK : 0 ≤ K := Int.ediv_nonneg (by positivity) hB.le
  -- At a fixed displacement, distinct x coordinates are spaced at least v/g apart.
  -- Thus their shifted and rescaled values give distinct integer bins.
  let code (p : ℤ × ℤ) := (d p / T, (p.1 - L) * g / B)
  have hc : A.card ≤ ((((Icc (-D) D).erase 0) ×ˢ Icc 0 K).card) := by
    apply card_le_card_of_injOn code
    · intro p hp
      have hmem := mem_product.mp (mem_filter.mp hp).1
      have he : d p / T * T = d p := Int.ediv_mul_cancel (hdiv p hp)
      have hne : d p ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hp).2.2
      have hx := hX p.1 hmem.1
      have hd : |d p| ≤ H := hw _ hmem.1 _ hmem.2
      change code p ∈ ((Icc (-D) D).erase 0) ×ˢ Icc 0 K
      refine mem_product.mpr ⟨mem_erase.mpr ⟨?_, mem_Icc.mpr ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
      · intro h
        change d p / T = 0 at h
        exact hne (by rw [← he, h, zero_mul])
      · apply abs_le.mp
        change |d p / T| ≤ H / T
        rw [Int.le_ediv_iff_mul_le ht]
        rw [← he, abs_mul, abs_of_pos ht] at hd
        exact hd
      · exact Int.ediv_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) hg.le) hB.le
      · change (p.1 - L) * g / B ≤ Y * g / B
        apply (Int.le_ediv_iff_mul_le hB).mpr
        exact (Int.ediv_mul_le _ hB.ne').trans
          (mul_le_mul_of_nonneg_right (by omega) hg.le)
    · intro p hp r hr hpr
      have hd : d p = d r :=
        (Int.ediv_mul_cancel (hdiv p hp)).symm.trans
          ((congrArg (· * T) (show d p / T = d r / T from congrArg Prod.fst hpr)).trans
            (Int.ediv_mul_cancel (hdiv r hr)))
      have hz : (p.1 - L) * g / B = (r.1 - L) * g / B := congrArg Prod.snd hpr
      have hsmall : |(p.1 - r.1) * g| < B := by
        have hp₁ := Int.ediv_mul_le ((p.1 - L) * g) hB.ne'
        have hp₂ := Int.lt_ediv_add_one_mul_self ((p.1 - L) * g) hB
        have hr₁ := Int.ediv_mul_le ((r.1 - L) * g) hB.ne'
        have hr₂ := Int.lt_ediv_add_one_mul_self ((r.1 - L) * g) hB
        rw [hz] at hp₁ hp₂
        rw [abs_lt]
        constructor <;> linarith
      have dvd : v ∣ (p.1 - r.1) * g := by
        refine ⟨(p.2 - r.2) * u.gcdA v + (p.1 - r.1) * u.gcdB v, ?_⟩
        rw [show g = _ from Int.gcd_eq_gcd_ab u v]
        dsimp [d] at hd
        linear_combination (u.gcdA v) * hd
      have hx : p.1 = r.1 := by
        have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by
          apply Int.ofNat_lt.mp
          rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos (hB.trans_le hvB)]
          exact hsmall.trans_le hvB)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hg.ne')
      refine Prod.ext hx (mul_left_cancel₀ (hB.trans_le hvB).ne' ?_)
      dsimp [d] at hd
      rw [hx] at hd
      exact (sub_right_inj).mp hd
  rw [card_product, card_erase_of_mem (mem_Icc.mpr (by omega)), Int.card_Icc, Int.card_Icc] at hc
  have hcard : (A.card : ℤ) ≤ 2 * D * (K + 1) := by
    have he := Int.ofNat_le.mpr hc
    rw [Nat.cast_mul] at he
    convert he using 2 <;> omega
  have hDb : D * T ≤ H := Int.ediv_mul_le _ ht.ne'
  have hKb : (K + 1) * B ≤ 2 * Y * g := by
    have h1 : K * B ≤ Y * g := Int.ediv_mul_le _ hB.ne'
    have h2 : Y * 1 ≤ Y * g := mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  have hmain : (A.card : ℤ) * (q * B) ≤ 4 * H * Y := by
    apply le_of_mul_le_mul_right _ hg
    calc
      _ ≤ 2 * D * (K + 1) * (q * B) * g := by gcongr
      _ = 2 * (D * T) * ((K + 1) * B) := by unfold T; ring
      _ ≤ 2 * H * (2 * Y * g) := by gcongr
      _ = _ := by ring
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast hmain

private theorem norm_pairs {α : Type} (S : Finset α) (w : α → ℂ) :
    ((‖∑ a ∈ S, w a‖ ^ 2 : ℝ) : ℂ) = ∑ a ∈ S, ∑ b ∈ S, star (w a) * w b := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum, sum_mul]
  simp_rw [mul_sum]

private theorem integer_pairs {α : Type} (S : Finset α) (m : α → ℤ) (w : α → ℂ) :
    ((∑ z ∈ S.image m, ‖∑ a ∈ S.filter (fun a => m a = z), w a‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, if m a = m b then star (w a) * w b else 0 := by
  rw [Complex.ofReal_sum]
  simp_rw [norm_pairs]
  rw [← sum_fiberwise_of_maps_to (g := m) (s := S) (t := S.image m)
    (fun a ha => mem_image_of_mem m ha) (fun a => ∑ b ∈ S,
      if m a = m b then star (w a) * w b else 0)]
  refine sum_congr rfl fun z _ => sum_congr rfl fun a ha => ?_
  rw [sum_filter, (mem_filter.mp ha).2]
  simp only [eq_comm]

private theorem modular_pairs {α : Type} (S : Finset α) (m : α → ℤ) (w : α → ℂ)
    (q : ℕ) [NeZero q] (hm : ∀ a ∈ S, IsUnit (m a : ZMod q)) :
    ((∑ χ : DirichletCharacter ℂ q, ‖∑ a ∈ S, w a * χ (m a : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
      (q.totient : ℂ) * ∑ a ∈ S, ∑ b ∈ S,
        if (m a : ZMod q) = (m b : ZMod q) then star (w a) * w b else 0 := by
  rw [Complex.ofReal_sum]
  simp_rw [norm_pairs]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have he (χ : DirichletCharacter ℂ q) :
      star (w a * χ (m a : ZMod q)) * (w b * χ (m b : ZMod q)) =
        (star (w a) * w b) * (χ ((m a : ZMod q)⁻¹) * χ (m b : ZMod q)) := by
    have hstar : star (χ (m a : ZMod q)) = χ ((m a : ZMod q)⁻¹) := by
      rw [MulChar.star_apply', MulChar.inv_apply]
      obtain ⟨u, hu⟩ := hm a ha
      rw [← hu, Ring.inverse_unit, ZMod.inv_coe_unit]
    rw [star_mul, hstar]
    ring
  simp_rw [he]
  rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hm a ha)]
  split <;> ring

-- Character orthogonality counts congruent products. Subtracting the integer energy
-- leaves exactly those pairs with distinct products in the same residue class.
private theorem pair_gap {α : Type} (S : Finset α) (m : α → ℤ) (w : α → ℂ)
    (q : ℕ) [NeZero q] (hm : ∀ a ∈ S, IsUnit (m a : ZMod q)) :
    (((∑ χ : DirichletCharacter ℂ q, ‖∑ a ∈ S, w a * χ (m a : ZMod q)‖ ^ 2) /
      (q.totient : ℝ) -
      ∑ z ∈ S.image m, ‖∑ a ∈ S.filter (fun a => m a = z), w a‖ ^ 2 : ℝ) : ℂ) =
    ∑ a ∈ S, ∑ b ∈ S, if mismatch q (m a) (m b) then star (w a) * w b else 0 := by
  have hq : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
    modular_pairs S m w q hm, mul_div_cancel_left₀ _ hq, integer_pairs, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : m a = m b
  · simp [mismatch, h]
  · simp [mismatch, h]

private theorem separate_axes (U X : Finset ℤ) (F : ℤ → ℤ → ℤ → ℤ → ℂ) :
    (∑ a ∈ U ×ˢ X, ∑ b ∈ U ×ˢ X, F a.1 b.1 a.2 b.2) =
      ∑ u ∈ U, ∑ v ∈ U, ∑ p ∈ X ×ˢ X, F u v p.1 p.2 := by
  simp_rw [sum_product]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Conjectures.Goldbach.WeightedCharacterJointProductMoment : (by
  classical
  exact
    let moment := fun (q : ℕ) (X U : Finset ℤ) (f g : ℤ → ℂ) =>
      (∑ χ : DirichletCharacter ℂ q,
        ‖∑ x ∈ X, f x * χ (x : ZMod q)‖ ^ 2 *
          ‖∑ u ∈ U, g u * χ (u : ZMod q)‖ ^ 2) / (q.totient : ℝ)
    let energy := fun (X U : Finset ℤ) (f g : ℤ → ℂ) =>
      ∑ z ∈ (U ×ˢ X).image (fun p => p.1 * p.2),
        ‖∑ p ∈ (U ×ˢ X).filter (fun p => p.1 * p.2 = z), f p.2 * g p.1‖ ^ 2
    ∀ (q : ℕ), 0 < q → ∀ (X U : Finset ℤ) (f g : ℤ → ℂ),
      (∀ x ∈ X, IsUnit (x : ZMod q)) → (∀ u ∈ U, IsUnit (u : ZMod q)) →
      ((∀ u ∈ U, ∀ v ∈ U, ∀ x ∈ X, ∀ y ∈ X, |u * x - v * y| < (q : ℤ)) →
        moment q X U f g = energy X U f g) ∧
      (∀ (B L Y H : ℤ) (M : ℝ), 0 < B → B ≤ Y → 0 ≤ H → 0 ≤ M →
        (∀ x ∈ X, L ≤ x ∧ x < L + Y) → (∀ u ∈ U, B ≤ u) →
        (∀ u ∈ U, ∀ v ∈ U, ∀ x ∈ X, ∀ y ∈ X, |u * x - v * y| ≤ H) →
        (∀ x ∈ X, ‖f x‖ ≤ M) →
        |moment q X U f g - energy X U f g| ≤
          (4 * H * Y / ((q : ℝ) * B)) * M ^ 2 * (∑ u ∈ U, ‖g u‖) ^ 2)) := by
  classical
  intro moment energy q hq X U f g hx hu
  have : NeZero q := ⟨hq.ne'⟩
  let m := fun a : ℤ × ℤ => a.1 * a.2
  let w := fun a : ℤ × ℤ => f a.2 * g a.1
  have hm : ∀ a ∈ U ×ˢ X, IsUnit (m a : ZMod q) := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := mem_product.mp ha
    dsimp [m]
    rw [Int.cast_mul]
    exact (hu _ h₁).mul (hx _ h₂)
  have hf (χ : DirichletCharacter ℂ q) :
      ‖∑ x ∈ X, f x * χ (x : ZMod q)‖ ^ 2 * ‖∑ u ∈ U, g u * χ (u : ZMod q)‖ ^ 2 =
      ‖∑ a ∈ U ×ˢ X, w a * χ (m a : ZMod q)‖ ^ 2 := by
    rw [mul_comm, ← mul_pow, ← norm_mul, sum_mul, sum_product]
    congr 2
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp [m, w]
    rw [Int.cast_mul, map_mul]
    ring
  let cross := fun (u v : ℤ) (p : ℤ × ℤ) =>
    star (f p.1 * g u) * (f p.2 * g v)
  let S := fun (u v : ℤ) => (X ×ˢ X).filter fun p => mismatch q (u * p.1) (v * p.2)
  have gap : ((moment q X U f g - energy X U f g : ℝ) : ℂ) =
      ∑ u ∈ U, ∑ v ∈ U, ∑ p ∈ S u v, cross u v p := by
    dsimp only [moment, energy]
    simp_rw [hf]
    rw [pair_gap (U ×ˢ X) m w q hm]
    unfold S
    simp_rw [sum_filter]
    exact separate_axes U X (fun u v x y => if mismatch q (u*x) (v*y)
      then star (f x * g u) * (f y * g v) else 0)
  constructor
  · intro hn
    apply sub_eq_zero.mp
    apply Complex.ofReal_injective
    rw [gap, Complex.ofReal_zero]
    refine sum_eq_zero fun u hu' => sum_eq_zero fun v hv' => sum_eq_zero fun p hp => ?_
    obtain ⟨hpX, he, hne⟩ := mem_filter.mp hp
    obtain ⟨hpx, hpy⟩ := mem_product.mp hpX
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp he.symm
    have ha := hn u hu' v hv' _ hpx _ hpy
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      apply Int.ofNat_lt.mp
      rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos (by positivity : 0 < (q : ℤ))]
      exact ha)
    exact (hne (sub_eq_zero.mp hzero)).elim
  · intro B L Y H M hB hY hH hM hX hU hw hF
    let C := 4 * H * Y / ((q : ℝ) * B)
    rw [← Real.norm_eq_abs, ← Complex.norm_real, gap]
    calc
      _ ≤ ∑ u ∈ U, ∑ v ∈ U, C * (M ^ 2 * (‖g u‖ * ‖g v‖)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun u hu' => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun v hv' => ?_)
        have hc : ((S u v).card : ℝ) ≤ C :=
          mismatch_count (L := L) hq (hu u hu') hB hY hH (hU u hu') (hU v hv') hX
            (hw u hu' v hv')
        calc
          _ ≤ ∑ _p ∈ S u v, M ^ 2 * (‖g u‖ * ‖g v‖) := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
            obtain ⟨hpx, hpy⟩ := mem_product.mp (mem_filter.mp hp).1
            dsimp only [cross]
            rw [norm_mul, norm_star, norm_mul, norm_mul, mul_mul_mul_comm, sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hF _ hpx) (hF _ hpy)
              (norm_nonneg _) hM) (by positivity)
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by
        dsimp only [C]
        rw [sq (∑ u ∈ U, ‖g u‖), sum_mul]
        simp_rw [mul_sum]
        apply sum_congr rfl
        intro u _
        apply sum_congr rfl
        intro v _
        ring
