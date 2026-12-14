import Mathlib

theorem Conjectures.Goldbach.Ms03Sl2MovingShiftRootTransportAndP1Fibers : (letI := Classical.propDecidable;
(∀ (a b : ℕ) (m k r s nu : ℤ),
  1 ≤ a → 1 ≤ b → Nat.Coprime a b →
  ((b : ℤ) * m * k - (a : ℤ) * r * s = nu * ((a : ℤ) - (b : ℤ)) ↔
    ∃ t : ℤ, m * k + nu = (a : ℤ) * t ∧ r * s + nu = (b : ℤ) * t)) ∧
(∀ (u v c' d' nu : ℤ),
  u * d' - c' * v = 1 → nu ≠ 0 →
  let T_map : ℤ × ℤ → ℤ × ℤ := fun z =>
    (u * z.1 - nu * c' * z.2, v * z.1 - nu * d' * z.2)
  (∀ z w : ℤ × ℤ,
    (T_map z).1 * (T_map w).2 - (T_map z).2 * (T_map w).1 =
      - nu * (z.1 * w.2 - z.2 * w.1)) ∧
  (∀ Q : ℤ × ℤ,
    (Int.gcd Q.1 Q.2 = 1 ∧ nu ∣ (u * Q.2 - v * Q.1)) ↔
      ∃! z : ℤ × ℤ, T_map z = Q ∧ Int.gcd z.1 z.2 = 1 ∧ Int.gcd z.1 nu = 1)) ∧
(∀ (p : ℕ) [NeZero p],
  p.Prime →
  let SL2_p : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
    Finset.univ.filter (fun M => M.1.1 * M.2.2 - M.1.2 * M.2.1 = 1)
  SL2_p.card = (p - 1) * p * (p + 1) ∧
  ∀ z : ZMod p × ZMod p, z ≠ (0, 0) →
    (SL2_p.filter (fun M => M.1.1 * z.1 + M.1.2 * z.2 = 0)).card = p * (p - 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b m k r s nu ha hb hab
    constructor
    · intro h
      have h' : (b : ℤ) * (m * k + nu) = (a : ℤ) * (r * s + nu) := by linear_combination h
      have hc : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
      have hd : (a : ℤ) ∣ (m * k + nu) * (b : ℤ) := ⟨r * s + nu, by linear_combination h'⟩
      obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_right hd
      refine ⟨t, ht, ?_⟩
      have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
      apply mul_left_cancel₀ ha0
      linear_combination -h' + (b : ℤ) * ht
    · rintro ⟨t, h1, h2⟩
      linear_combination (b : ℤ) * h1 - (a : ℤ) * h2
  · intro u v c' d' nu hdet hnu
    dsimp only
    constructor
    · intro z w
      linear_combination (-nu * (z.1 * w.2 - z.2 * w.1)) * hdet
    · intro Q
      constructor
      · rintro ⟨hg, k, hk⟩
        have hQ : IsCoprime Q.1 Q.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg
        obtain ⟨α, β, hαβ⟩ := hQ
        refine ⟨(d' * Q.1 - c' * Q.2, -k), ⟨?_, ?_, ?_⟩, ?_⟩
        · ext
          · simp only; linear_combination Q.1 * hdet - c' * hk
          · simp only; linear_combination Q.2 * hdet - d' * hk
        · apply Int.isCoprime_iff_gcd_eq_one.mp
          refine ⟨α * u + β * v, -(α * c' + β * d') * nu, ?_⟩
          simp only
          linear_combination hαβ + (α * Q.1 + β * Q.2) * hdet - (α * c' + β * d') * hk
        · apply Int.isCoprime_iff_gcd_eq_one.mp
          refine ⟨α * u + β * v, -(α * c' + β * d') * (-k), ?_⟩
          simp only
          linear_combination hαβ + (α * Q.1 + β * Q.2) * hdet - (α * c' + β * d') * hk
        · rintro ⟨y1, y2⟩ ⟨hy, -, -⟩
          have hy1 := congrArg Prod.fst hy
          have hy2 := congrArg Prod.snd hy
          simp only at hy1 hy2
          refine Prod.ext ?_ ?_
          · simp only
            linear_combination d' * hy1 - c' * hy2 - y1 * hdet
          · simp only
            apply mul_left_cancel₀ hnu
            linear_combination v * hy1 - u * hy2 - hk - nu * y2 * hdet
      · rintro ⟨z, ⟨hT, hg1, hg2⟩, -⟩
        subst hT
        have c1 : IsCoprime z.1 z.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg1
        have c2 : IsCoprime z.1 nu := Int.isCoprime_iff_gcd_eq_one.mpr hg2
        obtain ⟨α, β, hαβ⟩ := c1.mul_right c2
        constructor
        · apply Int.isCoprime_iff_gcd_eq_one.mp
          refine ⟨α * d' + β * v, -α * c' - β * u, ?_⟩
          linear_combination hαβ + (α * z.1 + β * (z.2 * nu)) * hdet
        · exact ⟨-z.2, by linear_combination (-nu * z.2) * hdet⟩
  · intro p _ hp
    intro SL2_p
    have : Fact p.Prime := ⟨hp⟩
    have G : ∀ a b c : ZMod p, (a, b) ≠ (0, 0) →
        (Finset.univ.filter (fun s : ZMod p × ZMod p => a * s.2 - b * s.1 = c)).card = p := by
      intro a b c hab
      by_cases ha : a = 0
      · have hb : b ≠ 0 := by
          rintro rfl; exact hab (by rw [ha])
        have : (Finset.univ.filter (fun s : ZMod p × ZMod p => a * s.2 - b * s.1 = c)) =
            Finset.univ.image (fun y : ZMod p => (-c / b, y)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq, ha, zero_mul, zero_sub]
          constructor
          · intro h; refine ⟨y, ?_, rfl⟩; rw [div_eq_iff hb]; linear_combination h
          · rintro ⟨y', h1, rfl⟩; rw [← h1]; field_simp
        rw [this, Finset.card_image_of_injective _ (fun y1 y2 h => (Prod.ext_iff.mp h).2), Finset.card_univ, ZMod.card]
      · have : (Finset.univ.filter (fun s : ZMod p × ZMod p => a * s.2 - b * s.1 = c)) =
            Finset.univ.image (fun x : ZMod p => (x, (c + b * x) / a)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · intro h; refine ⟨x, rfl, ?_⟩; field_simp; linear_combination -h
          · rintro ⟨x', rfl, rfl⟩; field_simp; ring
        rw [this, Finset.card_image_of_injective _ (fun y1 y2 h => (Prod.ext_iff.mp h).1), Finset.card_univ, ZMod.card]
    have hrow : ∀ r : ZMod p × ZMod p,
        (Finset.univ.filter (fun s : ZMod p × ZMod p => r.1 * s.2 - r.2 * s.1 = 1)).card =
          if r = (0, 0) then 0 else p := by
      intro r
      split_ifs with h
      · subst h; simp
      · exact G r.1 r.2 1 (by simpa using h)
    have hsum : ∀ S : Finset (ZMod p × ZMod p),
        (SL2_p.filter (fun M => M.1 ∈ S)).card = (S.filter (fun r => r ≠ (0, 0))).card * p := by
      intro S
      rw [Finset.card_filter, Finset.sum_filter, Fintype.sum_prod_type]
      have : ∀ r : ZMod p × ZMod p, (∑ s : ZMod p × ZMod p,
          if r.1 * s.2 - r.2 * s.1 = 1 then (if r ∈ S then 1 else 0) else 0) =
          if r ∈ S then (if r = (0, 0) then 0 else p) else 0 := by
        intro r
        rw [← hrow r, Finset.card_filter]
        split_ifs <;> simp
      simp only [this]
      rw [← Finset.sum_filter, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
        smul_eq_mul]
      congr 2
      ext r
      simp
    have hp2 := hp.two_le
    constructor
    · have h1 := hsum Finset.univ
      simp only [Finset.mem_univ, Finset.filter_true_of_mem, Finset.filter_true] at h1
      rw [h1, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, ZMod.card]
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have e : (q + 1) * (q + 1) - 1 = q * (q + 2) := by
        rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
      rw [e]; simp only [Nat.add_sub_cancel]; ring
    · intro z hz
      have key : (SL2_p.filter (fun M => M.1.1 * z.1 + M.1.2 * z.2 = 0)).card = p * (p - 1) := by
        have h1 := hsum (Finset.univ.filter (fun r : ZMod p × ZMod p => r.1 * z.1 + r.2 * z.2 = 0))
        have e : SL2_p.filter (fun M => M.1 ∈ (Finset.univ.filter
            (fun r : ZMod p × ZMod p => r.1 * z.1 + r.2 * z.2 = 0))) =
            SL2_p.filter (fun M => M.1.1 * z.1 + M.1.2 * z.2 = 0) := by
          simp
        rw [e] at h1
        rw [h1, Finset.filter_filter]
        have hG := G z.2 (-z.1) 0 (by
          intro h; apply hz; simp only [Prod.mk.injEq, neg_eq_zero] at h; ext <;> simp [h.1, h.2])
        have e2 : (Finset.univ.filter (fun r : ZMod p × ZMod p => r.1 * z.1 + r.2 * z.2 = 0 ∧ r ≠ (0, 0)))
            = (Finset.univ.filter (fun s : ZMod p × ZMod p => z.2 * s.2 - (-z.1) * s.1 = 0)).erase (0, 0) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h2, by linear_combination h1⟩
          · rintro ⟨h2, h1⟩; exact ⟨by linear_combination h1, h2⟩
        rw [e2, Finset.card_erase_of_mem (by simp), hG]
        ring
      convert key using 2
      ext M
      simp
