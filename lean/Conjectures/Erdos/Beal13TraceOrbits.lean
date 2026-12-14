import Mathlib

private def sqCnt17 (r : ZMod 17) : ℕ :=
  if r = 0 then 1 else if r ^ 8 = 1 then 2 else 0

private lemma sqCnt17_eq (r : ZMod 17) :
    ((Finset.univ : Finset (ZMod 17)).filter (fun y => y ^ 2 = r)).card = sqCnt17 r := by
  revert r
  decide

private def tr17 (A B : ZMod 17) : ℤ :=
  (17 : ℤ) - ((∑ x : ZMod 17, sqCnt17 (x ^ 3 + A * x + B) : ℕ) : ℤ)

private lemma card_ec_eq_sum_sqCnt17 (A B : ZMod 17)
    (p : DecidablePred fun P : ZMod 17 × ZMod 17 => P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B) :
    (@Finset.filter (ZMod 17 × ZMod 17)
      (fun P => P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B) p Finset.univ).card =
      ∑ x : ZMod 17, sqCnt17 (x ^ 3 + A * x + B) := by
  have hdec :
      (@Finset.filter (ZMod 17 × ZMod 17)
        (fun P => P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B) p Finset.univ).card =
      ((Finset.univ : Finset (ZMod 17 × ZMod 17)).filter
        (fun P => P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B)).card := by
    congr 1
  rw [hdec]
  have huniv : (Finset.univ : Finset (ZMod 17 × ZMod 17)) = Finset.univ ×ˢ Finset.univ := by
    ext ⟨x, y⟩
    simp
  rw [huniv, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter]
  simpa using sqCnt17_eq (x ^ 3 + A * x + B)

private def sqCnt29 (r : ZMod 29) : ℕ :=
  if r = 0 then 1 else if r ^ 14 = 1 then 2 else 0

private lemma sqCnt29_eq (r : ZMod 29) :
    ((Finset.univ : Finset (ZMod 29)).filter (fun y => y ^ 2 = r)).card = sqCnt29 r := by
  revert r
  decide

private def tr29 (A B : ZMod 29) : ℤ :=
  (29 : ℤ) - ((∑ x : ZMod 29, sqCnt29 (x ^ 3 + A * x + B) : ℕ) : ℤ)

private lemma card_ec_eq_sum_sqCnt29 (A B : ZMod 29)
    (p : DecidablePred fun P : ZMod 29 × ZMod 29 => P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B) :
    (@Finset.filter (ZMod 29 × ZMod 29)
      (fun P => P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B) p Finset.univ).card =
      ∑ x : ZMod 29, sqCnt29 (x ^ 3 + A * x + B) := by
  have hdec :
      (@Finset.filter (ZMod 29 × ZMod 29)
        (fun P => P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B) p Finset.univ).card =
      ((Finset.univ : Finset (ZMod 29 × ZMod 29)).filter
        (fun P => P.2 ^ 2 = P.1 ^ 3 + A * P.1 + B)).card := by
    congr 1
  rw [hdec]
  have huniv : (Finset.univ : Finset (ZMod 29 × ZMod 29)) = Finset.univ ×ˢ Finset.univ := by
    ext ⟨x, y⟩
    simp
  rw [huniv, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter]
  simpa using sqCnt29_eq (x ^ 3 + A * x + B)

private lemma tr17_ref : tr17 (-3) 6 = 4 := by decide

private lemma tr29_ref : tr29 24 (-16) = -8 := by decide

private lemma cube_inv_17 (y : ZMod 17) (hy : y ≠ 0) :
    ∃ u : ZMod 17, u ≠ 0 ∧ u ^ 3 * y = 1 ∧ ∀ v : ZMod 17, v ^ 3 * y = 1 → v = u := by
  revert y hy
  decide

private lemma cube_inv_29 (y : ZMod 29) (hy : y ≠ 0) :
    ∃ u : ZMod 29, u ≠ 0 ∧ u ^ 3 * y = 1 ∧ ∀ v : ZMod 29, v ^ 3 * y = 1 → v = u := by
  revert y hy
  decide

private lemma tr17_yzero (x : ZMod 17) (hx : x ≠ 0) :
    HMod.hMod (tr17 (3 * (2 : ZMod 17) ^ 2 * x) 0) (13 : ℤ) ≠ HMod.hMod (4 : ℤ) (13 : ℤ) := by
  revert x hx
  decide

private lemma tr17_norm (t : ZMod 17) (ht : t ^ 3 + 1 ≠ 0) :
    HMod.hMod (tr17 (3 * (2 : ZMod 17) ^ 2 * t) (-2 * (2 : ZMod 17) ^ 3)) (13 : ℤ) =
        HMod.hMod (4 : ℤ) (13 : ℤ) ↔
      t = 7 ∧ tr17 (3 * (2 : ZMod 17) ^ 2 * t) (-2 * (2 : ZMod 17) ^ 3) = 4 := by
  revert t ht
  decide

private lemma tr29_yzero (x : ZMod 29) (hx : x ≠ 0) :
    HMod.hMod (tr29 (3 * (-6 : ZMod 29) ^ 2 * x) 0) (13 : ℤ) ≠ HMod.hMod (-8 : ℤ) (13 : ℤ) := by
  revert x hx
  decide

private lemma tr29_norm (t : ZMod 29) (ht : t ^ 3 + 1 ≠ 0) :
    HMod.hMod (tr29 (3 * (-6 : ZMod 29) ^ 2 * t) (-2 * (-6 : ZMod 29) ^ 3)) (13 : ℤ) =
        HMod.hMod (-8 : ℤ) (13 : ℤ) ↔
      (t = 11 ∧ tr29 (3 * (-6 : ZMod 29) ^ 2 * t) (-2 * (-6 : ZMod 29) ^ 3) = 5) ∨
      (t = 17 ∧ tr29 (3 * (-6 : ZMod 29) ^ 2 * t) (-2 * (-6 : ZMod 29) ^ 3) = -8) := by
  revert t ht
  decide

theorem Conjectures.Erdos.Beal13TraceOrbits : (
by
  classical
  exact
    let tr := fun (q : ℕ) [Fact (Nat.Prime q)] (A B : ZMod q) =>
      (q : ℤ) - ((Finset.univ.filter (fun P : ZMod q × ZMod q =>
        P.2^2 = P.1^3 + A * P.1 + B)).card : ℤ)
    (∀ (q : ℕ) [Fact (Nat.Prime q)] (A B u : ZMod q), u ≠ 0 →
      tr q (u^4*A) (u^6*B) = tr q A B) ∧
    (∀ (q : ℕ) [Fact (Nat.Prime q)], (q = 17 ∨ q = 29) →
      let d : ZMod q := if q = 17 then 2 else -6
      let w : ℤ := if q = 17 then 4 else -8
      tr q (if q = 17 then -3 else 24) (if q = 17 then 6 else -16) = w ∧
      (-(q : ℤ)-1) % 13 ≠ w % 13 ∧
      ∀ x y : ZMod q, x^3 + y^4 ≠ 0 →
        let a := tr q (3*d^2*x) (-2*d^3*y^2)
        (a % 13 = w % 13 ↔ ∃ u : ZMod q, u ≠ 0 ∧ u^3*y = 1 ∧
          ((q = 17 ∧ u^4*x = 7 ∧ a = 4) ∨
           (q = 29 ∧ u^4*x = 11 ∧ a = 5) ∨
           (q = 29 ∧ u^4*x = 17 ∧ a = -8))))
) := by
  classical
  intro tr
  have hscale : ∀ (q : ℕ) [Fact (Nat.Prime q)] (A B u : ZMod q), u ≠ 0 →
      tr q (u ^ 4 * A) (u ^ 6 * B) = tr q A B := by
    intro q _ A B u hu
    dsimp only [tr]
    congr 2
    symm
    refine Finset.card_bij (fun P _ => (u ^ 2 * P.1, u ^ 3 * P.2)) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      calc
        (u ^ 3 * P.2) ^ 2 = u ^ 6 * P.2 ^ 2 := by ring
        _ = u ^ 6 * (P.1 ^ 3 + A * P.1 + B) := by rw [hP]
        _ = (u ^ 2 * P.1) ^ 3 + u ^ 4 * A * (u ^ 2 * P.1) + u ^ 6 * B := by ring
    · intro P1 _ P2 _ heq
      have h1 : u ^ 2 * P1.1 = u ^ 2 * P2.1 := congrArg Prod.fst heq
      have h2 : u ^ 3 * P1.2 = u ^ 3 * P2.2 := congrArg Prod.snd heq
      exact Prod.ext
        (mul_left_cancel₀ (pow_ne_zero 2 hu) h1)
        (mul_left_cancel₀ (pow_ne_zero 3 hu) h2)
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      refine ⟨((u ^ 2)⁻¹ * Q.1, (u ^ 3)⁻¹ * Q.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hu2 : u ^ 2 * ((u ^ 2)⁻¹ * Q.1) = Q.1 :=
          mul_inv_cancel_left₀ (pow_ne_zero 2 hu) Q.1
        have hu3 : u ^ 3 * ((u ^ 3)⁻¹ * Q.2) = Q.2 :=
          mul_inv_cancel_left₀ (pow_ne_zero 3 hu) Q.2
        apply mul_left_cancel₀ (pow_ne_zero 6 hu)
        calc
          u ^ 6 * ((u ^ 3)⁻¹ * Q.2) ^ 2
              = (u ^ 3 * ((u ^ 3)⁻¹ * Q.2)) ^ 2 := by ring
          _ = Q.2 ^ 2 := by rw [hu3]
          _ = Q.1 ^ 3 + u ^ 4 * A * Q.1 + u ^ 6 * B := hQ
          _ = (u ^ 2 * ((u ^ 2)⁻¹ * Q.1)) ^ 3 + u ^ 4 * A * (u ^ 2 * ((u ^ 2)⁻¹ * Q.1)) +
                u ^ 6 * B := by rw [hu2]
          _ = u ^ 6 * (((u ^ 2)⁻¹ * Q.1) ^ 3 + A * ((u ^ 2)⁻¹ * Q.1) + B) := by ring
      · exact Prod.ext
          (mul_inv_cancel_left₀ (pow_ne_zero 2 hu) Q.1)
          (mul_inv_cancel_left₀ (pow_ne_zero 3 hu) Q.2)
  refine ⟨hscale, ?_⟩
  intro q hq_prime hq d w
  rcases hq with rfl | rfl
  · have htr17 : ∀ A B : ZMod 17, tr 17 A B = tr17 A B := by
      intro A B
      dsimp only [tr, tr17]
      rw [card_ec_eq_sum_sqCnt17 A B _]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [w, ite_true]
      rw [htr17]
      exact tr17_ref
    · simp only [w, ite_true]
      decide
    · intro x y hxy a
      have ha_def : a = tr 17 (3 * (2 : ZMod 17) ^ 2 * x) (-2 * (2 : ZMod 17) ^ 3 * y ^ 2) := by
        simp [a, d]
      by_cases hy : y = 0
      · subst hy
        have hx : x ≠ 0 := by
          intro hx0
          apply hxy
          simp [hx0]
        have ha_val : a = tr17 (3 * (2 : ZMod 17) ^ 2 * x) 0 := by
          rw [ha_def, htr17]
          simp
        constructor
        · intro hmod
          exfalso
          apply tr17_yzero x hx
          simpa [ha_val, w] using hmod
        · rintro ⟨u, _, huy, _⟩
          simp at huy
      · obtain ⟨u, hu_ne, huy, hu_uniq⟩ := cube_inv_17 y hy
        set t : ZMod 17 := u ^ 4 * x
        have ht : t ^ 3 + 1 ≠ 0 := by
          intro ht0
          apply hxy
          apply mul_left_cancel₀ (pow_ne_zero 12 hu_ne)
          calc
            u ^ 12 * (x ^ 3 + y ^ 4)
                = (u ^ 4 * x) ^ 3 + (u ^ 3 * y) ^ 4 := by ring
            _ = t ^ 3 + 1 := by rw [huy]; ring
            _ = 0 := ht0
            _ = u ^ 12 * 0 := by ring
        have ha_norm : a = tr17 (3 * (2 : ZMod 17) ^ 2 * t) (-2 * (2 : ZMod 17) ^ 3) := by
          have h1 := hscale 17 (3 * (2 : ZMod 17) ^ 2 * x) (-2 * (2 : ZMod 17) ^ 3 * y ^ 2) u hu_ne
          have heq1 : u ^ 4 * (3 * (2 : ZMod 17) ^ 2 * x) = 3 * (2 : ZMod 17) ^ 2 * t := by
            dsimp [t]; ring
          have heq2 : u ^ 6 * (-2 * (2 : ZMod 17) ^ 3 * y ^ 2) = -2 * (2 : ZMod 17) ^ 3 := by
            calc
              u ^ 6 * (-2 * (2 : ZMod 17) ^ 3 * y ^ 2)
                  = -2 * (2 : ZMod 17) ^ 3 * (u ^ 3 * y) ^ 2 := by ring
              _ = -2 * (2 : ZMod 17) ^ 3 := by rw [huy]; ring
          rw [ha_def, ← h1, heq1, heq2, htr17]
        constructor
        · intro hmod
          have hiff := (tr17_norm t ht).mp (by simpa [ha_norm, w] using hmod)
          refine ⟨u, hu_ne, huy, Or.inl ⟨rfl, hiff.1, ?_⟩⟩
          rw [ha_norm, hiff.2]
        · rintro ⟨v, _, hvy, hcases⟩
          have hv : v = u := hu_uniq v hvy
          subst hv
          rcases hcases with ⟨_, ht7, ha4⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩
          · simp only [w, ite_true, ha4]
          · norm_num at hbad
          · norm_num at hbad
  · have htr29 : ∀ A B : ZMod 29, tr 29 A B = tr29 A B := by
      intro A B
      dsimp only [tr, tr29]
      rw [card_ec_eq_sum_sqCnt29 A B _]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [w, show (29 : ℕ) ≠ 17 by decide, ite_false]
      rw [htr29]
      exact tr29_ref
    · simp only [w, show (29 : ℕ) ≠ 17 by decide, ite_false]
      decide
    · intro x y hxy a
      have ha_def : a = tr 29 (3 * (-6 : ZMod 29) ^ 2 * x) (-2 * (-6 : ZMod 29) ^ 3 * y ^ 2) := by
        simp [a, d]
      by_cases hy : y = 0
      · subst hy
        have hx : x ≠ 0 := by
          intro hx0
          apply hxy
          simp [hx0]
        have ha_val : a = tr29 (3 * (-6 : ZMod 29) ^ 2 * x) 0 := by
          rw [ha_def, htr29]
          simp
        constructor
        · intro hmod
          exfalso
          apply tr29_yzero x hx
          simpa [ha_val, w] using hmod
        · rintro ⟨u, _, huy, _⟩
          simp at huy
      · obtain ⟨u, hu_ne, huy, hu_uniq⟩ := cube_inv_29 y hy
        set t : ZMod 29 := u ^ 4 * x
        have ht : t ^ 3 + 1 ≠ 0 := by
          intro ht0
          apply hxy
          apply mul_left_cancel₀ (pow_ne_zero 12 hu_ne)
          calc
            u ^ 12 * (x ^ 3 + y ^ 4)
                = (u ^ 4 * x) ^ 3 + (u ^ 3 * y) ^ 4 := by ring
            _ = t ^ 3 + 1 := by rw [huy]; ring
            _ = 0 := ht0
            _ = u ^ 12 * 0 := by ring
        have ha_norm : a = tr29 (3 * (-6 : ZMod 29) ^ 2 * t) (-2 * (-6 : ZMod 29) ^ 3) := by
          have h1 := hscale 29 (3 * (-6 : ZMod 29) ^ 2 * x) (-2 * (-6 : ZMod 29) ^ 3 * y ^ 2) u hu_ne
          have heq1 : u ^ 4 * (3 * (-6 : ZMod 29) ^ 2 * x) = 3 * (-6 : ZMod 29) ^ 2 * t := by
            dsimp [t]; ring
          have heq2 : u ^ 6 * (-2 * (-6 : ZMod 29) ^ 3 * y ^ 2) = -2 * (-6 : ZMod 29) ^ 3 := by
            calc
              u ^ 6 * (-2 * (-6 : ZMod 29) ^ 3 * y ^ 2)
                  = -2 * (-6 : ZMod 29) ^ 3 * (u ^ 3 * y) ^ 2 := by ring
              _ = -2 * (-6 : ZMod 29) ^ 3 := by rw [huy]; ring
          rw [ha_def, ← h1, heq1, heq2, htr29]
        constructor
        · intro hmod
          have hiff := (tr29_norm t ht).mp (by simpa [ha_norm, w] using hmod)
          rcases hiff with ⟨ht11, ha5⟩ | ⟨ht17, ha8⟩
          · refine ⟨u, hu_ne, huy, Or.inr (Or.inl ⟨rfl, ht11, ?_⟩)⟩
            rw [ha_norm, ha5]
          · refine ⟨u, hu_ne, huy, Or.inr (Or.inr ⟨rfl, ht17, ?_⟩)⟩
            rw [ha_norm, ha8]
        · rintro ⟨v, _, hvy, hcases⟩
          have hv : v = u := hu_uniq v hvy
          subst hv
          rcases hcases with ⟨hbad, _, _⟩ | ⟨_, _, ha5⟩ | ⟨_, _, ha8⟩
          · norm_num at hbad
          · simp only [w, show (29 : ℕ) ≠ 17 by decide, ite_false, ha5]
            decide
          · simp only [w, show (29 : ℕ) ≠ 17 by decide, ite_false, ha8]
