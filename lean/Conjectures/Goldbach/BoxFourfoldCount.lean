import Mathlib

private lemma card_interval_shift (c : ℤ) (y : ℕ) (_hc : |c| ≤ 2 * (y : ℤ) + 1) :
    ((Finset.Icc (-(y : ℤ)) (y : ℤ)).filter (fun t : ℤ => |c - t| ≤ (y : ℤ))).card =
      2 * y + 1 - c.natAbs := by
  have hset :
      (Finset.Icc (-(y : ℤ)) (y : ℤ)).filter (fun t : ℤ => |c - t| ≤ (y : ℤ)) =
        Finset.Icc (max (-(y : ℤ)) (c - (y : ℤ))) (min (y : ℤ) (c + (y : ℤ))) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, abs_le, le_min_iff, max_le_iff]
    omega
  rw [hset, Int.card_Icc]
  omega

theorem Conjectures.Goldbach.BoxFourfoldCount : (by
    classical
    exact ∀ (d : ℤ) (f1 f0 : Zsqrtd d) (y : ℕ),
      |f1.re| ≤ 2 * (y : ℤ) + 1 → |f1.im| ≤ 2 * (y : ℤ) + 1 →
      |f0.re| ≤ 2 * (y : ℤ) + 1 → |f0.im| ≤ 2 * (y : ℤ) + 1 →
      ((Finset.Icc (-(y : ℤ)) y ×ˢ Finset.Icc (-(y : ℤ)) y ×ˢ
        Finset.Icc (-(y : ℤ)) y ×ˢ Finset.Icc (-(y : ℤ)) y).filter
          (fun t : ℤ × ℤ × ℤ × ℤ =>
            |f1.re - t.1| ≤ (y : ℤ) ∧ |f1.im - t.2.1| ≤ (y : ℤ) ∧
            |f0.re - t.2.2.1| ≤ (y : ℤ) ∧ |f0.im - t.2.2.2| ≤ (y : ℤ))).card
        = (2 * y + 1 - f1.re.natAbs) * (2 * y + 1 - f1.im.natAbs) *
          (2 * y + 1 - f0.re.natAbs) * (2 * y + 1 - f0.im.natAbs)) := by
  classical
  intro d f1 f0 y h1 h2 h3 h4
  let I : Finset ℤ := Finset.Icc (-(y : ℤ)) (y : ℤ)
  have hprod :
      (I ×ˢ I ×ˢ I ×ˢ I).filter
        (fun t : ℤ × ℤ × ℤ × ℤ =>
          |f1.re - t.1| ≤ (y : ℤ) ∧ |f1.im - t.2.1| ≤ (y : ℤ) ∧
          |f0.re - t.2.2.1| ≤ (y : ℤ) ∧ |f0.im - t.2.2.2| ≤ (y : ℤ)) =
      (I.filter (fun t : ℤ => |f1.re - t| ≤ (y : ℤ))) ×ˢ
      ((I.filter (fun t : ℤ => |f1.im - t| ≤ (y : ℤ))) ×ˢ
      ((I.filter (fun t : ℤ => |f0.re - t| ≤ (y : ℤ))) ×ˢ
       (I.filter (fun t : ℤ => |f0.im - t| ≤ (y : ℤ))))) := by
    ext ⟨a, b, c, e⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  change ((I ×ˢ I ×ˢ I ×ˢ I).filter _).card = _
  rw [hprod, Finset.card_product, Finset.card_product, Finset.card_product]
  rw [card_interval_shift f1.re y h1, card_interval_shift f1.im y h2,
      card_interval_shift f0.re y h3, card_interval_shift f0.im y h4]
  ring
