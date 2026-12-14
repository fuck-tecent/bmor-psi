import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace CubicFiberHist

lemma two_ne_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma three_ne_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

lemma disc_factor {p : ℕ} (a x : ZMod p) :
    4 * a ^ 3 + 27 * (-(x ^ 3 + a * x)) ^ 2 = (a + 3 * x ^ 2) ^ 2 * (4 * a + 3 * x ^ 2) := by
  ring

lemma disc_of_roots {p : ℕ} (x y : ZMod p) :
    let a : ZMod p := -(x ^ 2 + x * y + y ^ 2)
    let b : ZMod p := x * y * (x + y)
    4 * a ^ 3 + 27 * b ^ 2 = -((x - y) * (2 * x + y) * (x + 2 * y)) ^ 2 := by
  dsimp only
  ring

lemma cubic_factor {p : ℕ} (x y z : ZMod p) :
    let a : ZMod p := -(x ^ 2 + x * y + y ^ 2)
    let b : ZMod p := x * y * (x + y)
    z ^ 3 + a * z + b = (z - x) * (z - y) * (z + x + y) := by
  dsimp only
  ring

lemma coeff_of_two_roots {p : ℕ} [Fact p.Prime] {a b x y : ZMod p}
    (hxy : x ≠ y) (hx : x ^ 3 + a * x + b = 0) (hy : y ^ 3 + a * y + b = 0) :
    a = -(x ^ 2 + x * y + y ^ 2) ∧ b = x * y * (x + y) := by
  have hdiff : (x - y) * (x ^ 2 + x * y + y ^ 2 + a) = 0 := by
    linear_combination hx - hy
  have h1 : x ^ 2 + x * y + y ^ 2 + a = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hxy)
  have ha : a = -(x ^ 2 + x * y + y ^ 2) := by linear_combination h1
  have hb : b = x * y * (x + y) := by linear_combination hy - y * ha
  exact ⟨ha, hb⟩

lemma roots_eq_triple {p : ℕ} [Fact p.Prime] {a b x y : ZMod p}
    (hxy : x ≠ y) (hx : x ^ 3 + a * x + b = 0) (hy : y ^ 3 + a * y + b = 0) :
    (Finset.univ : Finset (ZMod p)).filter (fun z => z ^ 3 + a * z + b = 0) =
      {x, y, -(x + y)} := by
  obtain ⟨rfl, rfl⟩ := coeff_of_two_roots hxy hx hy
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [cubic_factor]
  simp only [mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((rfl | rfl) | hz)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by linear_combination hz))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (by ring)

lemma roots_card_eq_three {p : ℕ} [Fact p.Prime] {a b x y : ZMod p}
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hxy : x ≠ y) (hx : x ^ 3 + a * x + b = 0) (hy : y ^ 3 + a * y + b = 0) :
    ((Finset.univ : Finset (ZMod p)).filter (fun z => z ^ 3 + a * z + b = 0)).card = 3 := by
  rw [roots_eq_triple hxy hx hy]
  obtain ⟨rfl, rfl⟩ := coeff_of_two_roots hxy hx hy
  rw [disc_of_roots] at hdisc
  have hprod : (x - y) * (2 * x + y) * (x + 2 * y) ≠ 0 := by
    intro h
    apply hdisc
    rw [h]
    ring
  have h1 : x ≠ -(x + y) := by
    intro h
    apply hprod
    have : 2 * x + y = 0 := by linear_combination h
    rw [this]; ring
  have h2 : y ≠ -(x + y) := by
    intro h
    apply hprod
    have : x + 2 * y = 0 := by linear_combination h
    rw [this]; ring
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · intro h; exact h2 (Finset.mem_singleton.mp h)
  · intro h
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact hxy rfl
    · exact h1 (Finset.mem_singleton.mp h')

lemma card_singular {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 = 0)).card = p := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero hp
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero hp
  have hbij : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 = 0)) =
      Finset.image (fun t : ZMod p => (-3 * t ^ 2, 2 * t ^ 3)) Finset.univ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      by_cases ha : a = 0
      · subst ha
        have hb : b = 0 := by
          have : (27 : ZMod p) * b ^ 2 = 0 := by linear_combination h
          have h27 : (27 : ZMod p) ≠ 0 := by
            have : (27 : ZMod p) = 3 * 3 * 3 := by ring
            rw [this]
            exact mul_ne_zero (mul_ne_zero h3 h3) h3
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left h27)
        exact ⟨0, by simp, by simp [hb]⟩
      · refine ⟨-3 * b * (2 * a)⁻¹, ?_, ?_⟩
        · have h2a : (2 : ZMod p) * a ≠ 0 := mul_ne_zero h2 ha
          have hsq : (-3 * b * (2 * a)⁻¹) ^ 2 = -a * (3 : ZMod p)⁻¹ := by
            have hinv : (2 * a) * (2 * a)⁻¹ = 1 := mul_inv_cancel₀ h2a
            have h3inv : (3 : ZMod p) * (3 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h3
            have h1 : (2 * a) ^ 2 * (3 : ZMod p) * (-3 * b * (2 * a)⁻¹) ^ 2 =
                27 * b ^ 2 := by
              calc
                (2 * a) ^ 2 * 3 * (-3 * b * (2 * a)⁻¹) ^ 2
                    = 27 * b ^ 2 * ((2 * a) * (2 * a)⁻¹) ^ 2 := by ring
                _ = 27 * b ^ 2 := by rw [hinv]; ring
            have h2' : (2 * a) ^ 2 * (3 : ZMod p) * (-a * (3 : ZMod p)⁻¹) =
                -4 * a ^ 3 := by
              calc
                (2 * a) ^ 2 * 3 * (-a * (3 : ZMod p)⁻¹)
                    = -4 * a ^ 3 * (3 * (3 : ZMod p)⁻¹) := by ring
                _ = -4 * a ^ 3 := by rw [h3inv]; ring
            have hne : (2 * a) ^ 2 * (3 : ZMod p) ≠ 0 :=
              mul_ne_zero (pow_ne_zero 2 h2a) h3
            apply mul_left_cancel₀ hne
            rw [h1, h2']
            linear_combination h
          rw [hsq]
          have h3inv : (3 : ZMod p) * (3 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h3
          calc
            -3 * (-a * (3 : ZMod p)⁻¹) = a * (3 * (3 : ZMod p)⁻¹) := by ring
            _ = a := by rw [h3inv]; ring
        · have h2a : (2 : ZMod p) * a ≠ 0 := mul_ne_zero h2 ha
          have hsq : (-3 * b * (2 * a)⁻¹) ^ 2 = -a * (3 : ZMod p)⁻¹ := by
            have hinv : (2 * a) * (2 * a)⁻¹ = 1 := mul_inv_cancel₀ h2a
            have h3inv : (3 : ZMod p) * (3 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h3
            have hne : (2 * a) ^ 2 * (3 : ZMod p) ≠ 0 :=
              mul_ne_zero (pow_ne_zero 2 h2a) h3
            apply mul_left_cancel₀ hne
            calc
              (2 * a) ^ 2 * 3 * (-3 * b * (2 * a)⁻¹) ^ 2
                  = 27 * b ^ 2 * ((2 * a) * (2 * a)⁻¹) ^ 2 := by ring
              _ = 27 * b ^ 2 := by rw [hinv]; ring
              _ = -4 * a ^ 3 := by linear_combination h
              _ = -4 * a ^ 3 * (3 * (3 : ZMod p)⁻¹) := by rw [h3inv]; ring
              _ = (2 * a) ^ 2 * 3 * (-a * (3 : ZMod p)⁻¹) := by ring
          have hinv : (2 * a) * (2 * a)⁻¹ = 1 := mul_inv_cancel₀ h2a
          have h3inv : (3 : ZMod p) * (3 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h3
          calc
            2 * (-3 * b * (2 * a)⁻¹) ^ 3
                = 2 * (-3 * b * (2 * a)⁻¹) * (-3 * b * (2 * a)⁻¹) ^ 2 := by ring
            _ = 2 * (-3 * b * (2 * a)⁻¹) * (-a * (3 : ZMod p)⁻¹) := by rw [hsq]
            _ = b * ((2 * a) * (2 * a)⁻¹) * (3 * (3 : ZMod p)⁻¹) := by ring
            _ = b := by rw [hinv, h3inv]; ring
    · rintro ⟨t, rfl, rfl⟩
      ring
  rw [hbij, Finset.card_image_of_injective]
  · simp [ZMod.card]
  · intro t₁ t₂ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hA, hB⟩
    have hsq : t₁ ^ 2 = t₂ ^ 2 := by
      have : (-3 : ZMod p) * (t₁ ^ 2 - t₂ ^ 2) = 0 := by linear_combination hA
      have hneg3 : (-3 : ZMod p) ≠ 0 := neg_ne_zero.mpr h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hneg3)
    have hcb : t₁ ^ 3 = t₂ ^ 3 := by
      have : (2 : ZMod p) * (t₁ ^ 3 - t₂ ^ 3) = 0 := by linear_combination hB
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
    by_cases ht : t₁ = 0
    · subst ht
      have ht2 : t₂ = 0 := by simpa using hsq.symm
      exact ht2.symm
    · have hsq_ne : t₁ ^ 2 ≠ 0 := pow_ne_zero 2 ht
      apply mul_left_cancel₀ hsq_ne
      calc
        t₁ ^ 2 * t₁ = t₁ ^ 3 := by ring
        _ = t₂ ^ 3 := hcb
        _ = t₂ ^ 2 * t₂ := by ring
        _ = t₁ ^ 2 * t₂ := by rw [hsq]

lemma card_S {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)).card = p ^ 2 - p := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p × ZMod p)))
    (p := fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)
  have htot : (Finset.univ : Finset (ZMod p × ZMod p)).card = p ^ 2 := by
    simp [ZMod.card, sq]
  have hsing : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => ¬(4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0))).card = p := by
    simpa [not_not] using card_singular hp
  omega

lemma sum_roots_card {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    let S := (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)
    let n := fun a : ZMod p × ZMod p =>
      ((Finset.univ : Finset (ZMod p)).filter (fun x => x ^ 3 + a.1 * x + a.2 = 0)).card
    ∑ a ∈ S, n a = (p - 1) ^ 2 := by
  intro S n
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero hp
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero hp
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hsum : ∑ a ∈ S, n a =
      ∑ x : ZMod p,
        ((Finset.univ : Finset (ZMod p)).filter
          (fun a1 => (a1 + 3 * x ^ 2) ^ 2 * (4 * a1 + 3 * x ^ 2) ≠ 0)).card := by
    calc
      ∑ a ∈ S, n a
          = ∑ a ∈ S, ∑ x : ZMod p, if x ^ 3 + a.1 * x + a.2 = 0 then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [n, Finset.card_filter]
      _ = ∑ x : ZMod p, ∑ a ∈ S, if x ^ 3 + a.1 * x + a.2 = 0 then 1 else 0 := Finset.sum_comm
      _ = ∑ x : ZMod p,
            ((Finset.univ : Finset (ZMod p)).filter
              (fun a1 => (a1 + 3 * x ^ 2) ^ 2 * (4 * a1 + 3 * x ^ 2) ≠ 0)).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.card_filter]
            refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
            · intro ⟨a1, a2⟩ ha
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
              have ha2 : a2 = -(x ^ 3 + a1 * x) := by linear_combination ha.2
              rw [ha2, disc_factor] at ha
              exact ha.1
            · intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb h1
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              dsimp at h1
              subst h1
              ext
              · rfl
              · linear_combination ha.2 - hb.2
            · intro a1 ha1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1
              refine ⟨(a1, -(x ^ 3 + a1 * x)), ?_, rfl⟩
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, by ring⟩
              rw [disc_factor]
              exact ha1
  rw [hsum]
  have hfiber : ∀ x : ZMod p,
      ((Finset.univ : Finset (ZMod p)).filter
        (fun a1 => (a1 + 3 * x ^ 2) ^ 2 * (4 * a1 + 3 * x ^ 2) ≠ 0)).card =
      if x = 0 then p - 1 else p - 2 := by
    intro x
    split_ifs with hx
    · subst hx
      have heq : (Finset.univ : Finset (ZMod p)).filter
          (fun a1 => (a1 + 3 * (0 : ZMod p) ^ 2) ^ 2 * (4 * a1 + 3 * (0 : ZMod p) ^ 2) ≠ 0) =
          Finset.univ.erase 0 := by
        ext a1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · intro h ha1; apply h; rw [ha1]; ring
        · intro ha1
          have : (a1 + 3 * (0 : ZMod p) ^ 2) ^ 2 * (4 * a1 + 3 * (0 : ZMod p) ^ 2) =
              4 * a1 ^ 3 := by ring
          rw [this]
          exact mul_ne_zero h4 (pow_ne_zero 3 ha1)
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    · have hne : (-3 * x ^ 2 : ZMod p) ≠ -(3 * 4⁻¹ * x ^ 2) := by
        intro heq
        have : (9 : ZMod p) * 4⁻¹ * x ^ 2 = 0 := by
          have h4inv : (4 : ZMod p) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
          have hstep : -3 * x ^ 2 - -(3 * 4⁻¹ * x ^ 2) = 0 := sub_eq_zero.mpr heq
          calc
            9 * 4⁻¹ * x ^ 2 = -(3 * (4 * 4⁻¹) - 3 * 4⁻¹) * (-x ^ 2) := by ring
            _ = -(3 * 1 - 3 * 4⁻¹) * (-x ^ 2) := by rw [h4inv]
            _ = -(-3 * x ^ 2 - -(3 * 4⁻¹ * x ^ 2)) := by ring
            _ = 0 := by rw [hstep]; ring
        have h9 : (9 : ZMod p) ≠ 0 := by
          have : (9 : ZMod p) = 3 * 3 := by ring
          rw [this]; exact mul_ne_zero h3 h3
        have hcoeff : (9 : ZMod p) * 4⁻¹ * x ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero h9 (inv_ne_zero h4)) (pow_ne_zero 2 hx)
        exact hcoeff this
      have heq : (Finset.univ : Finset (ZMod p)).filter
          (fun a1 => (a1 + 3 * x ^ 2) ^ 2 * (4 * a1 + 3 * x ^ 2) ≠ 0) =
          (Finset.univ.erase (-3 * x ^ 2)).erase (-(3 * 4⁻¹ * x ^ 2)) := by
        ext a1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        have h4inv : (4 : ZMod p) * 4⁻¹ = 1 := mul_inv_cancel₀ h4
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · intro ha; apply h; rw [ha]
            have : 4 * -(3 * 4⁻¹ * x ^ 2) + 3 * x ^ 2 = 3 * x ^ 2 * (1 - 4 * 4⁻¹) := by ring
            rw [this, h4inv]; ring
          · intro ha; apply h; rw [ha]; ring
        · rintro ⟨h1, h2'⟩
          apply mul_ne_zero
          · apply pow_ne_zero 2
            intro hc; exact h2' (by linear_combination hc)
          · intro hc
            apply h1
            have : 4 * (a1 + 3 * 4⁻¹ * x ^ 2) = 0 := by
              calc
                4 * (a1 + 3 * 4⁻¹ * x ^ 2) = 4 * a1 + 3 * x ^ 2 * (4 * 4⁻¹) := by ring
                _ = 4 * a1 + 3 * x ^ 2 := by rw [h4inv]; ring
                _ = 0 := hc
            have hsum0 := (mul_eq_zero.mp this).resolve_left h4
            linear_combination hsum0
      rw [heq, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
      · omega
      · exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  calc
    ∑ x : ZMod p,
        ((Finset.univ : Finset (ZMod p)).filter
          (fun a1 => (a1 + 3 * x ^ 2) ^ 2 * (4 * a1 + 3 * x ^ 2) ≠ 0)).card
        = ∑ x : ZMod p, if x = 0 then p - 1 else p - 2 :=
          Finset.sum_congr rfl fun x _ => hfiber x
    _ = (p - 1) + (p - 1) * (p - 2) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          have hc1 : (Finset.univ.filter (fun x : ZMod p => x = 0)).card = 1 := by
            have : Finset.univ.filter (fun x : ZMod p => x = 0) = {0} := by ext; simp
            rw [this, Finset.card_singleton]
          have hc2 : (Finset.univ.filter (fun x : ZMod p => ¬x = 0)).card = p - 1 := by
            have : Finset.univ.filter (fun x : ZMod p => ¬x = 0) = Finset.univ.erase 0 := by
              ext; simp
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
          rw [hc1, hc2, smul_eq_mul, smul_eq_mul, one_mul]
    _ = (p - 1) ^ 2 := by
          have hp1 : 1 ≤ p := by omega
          have hp2 : 2 ≤ p := by omega
          zify [hp1, hp2]
          ring

lemma card_S3 {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    let S := (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)
    let n := fun a : ZMod p × ZMod p =>
      ((Finset.univ : Finset (ZMod p)).filter (fun x => x ^ 3 + a.1 * x + a.2 = 0)).card
    6 * (S.filter (fun a => n a = 3)).card = (p - 1) * (p - 2) := by
  intro S n
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero hp
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero hp
  let P : Finset (ZMod p × ZMod p) :=
    (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun xy => xy.1 ≠ xy.2 ∧ 2 * xy.1 + xy.2 ≠ 0 ∧ xy.1 + 2 * xy.2 ≠ 0)
  have hP_card : P.card = (p - 1) * (p - 2) := by
    have hsplit : P.card = ∑ x : ZMod p,
        ((Finset.univ : Finset (ZMod p)).filter
          (fun y => x ≠ y ∧ 2 * x + y ≠ 0 ∧ x + 2 * y ≠ 0)).card := by
      simp only [P, Finset.card_filter, Fintype.sum_prod_type]
    rw [hsplit]
    have hrow : ∀ x : ZMod p,
        ((Finset.univ : Finset (ZMod p)).filter
          (fun y => x ≠ y ∧ 2 * x + y ≠ 0 ∧ x + 2 * y ≠ 0)).card =
        if x = 0 then p - 1 else p - 3 := by
      intro x
      split_ifs with hx
      · subst hx
        have heq : (Finset.univ : Finset (ZMod p)).filter
            (fun y => (0 : ZMod p) ≠ y ∧ 2 * 0 + y ≠ 0 ∧ 0 + 2 * y ≠ 0) =
            Finset.univ.erase 0 := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨h1, _, _⟩; exact h1.symm
          · intro hy
            exact ⟨hy.symm, by simpa using hy, by simpa using mul_ne_zero h2 hy⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      · have h2inv : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
        have hne1 : (-2 * x : ZMod p) ≠ x := by
          intro h; exact mul_ne_zero h3 hx (by linear_combination -h)
        have hne2 : (-(2⁻¹ * x) : ZMod p) ≠ x := by
          intro h
          have : 3 * x = 0 := by
            calc
              3 * x = 2 * (x - -(2⁻¹ * x)) + (1 - 2 * 2⁻¹) * x := by ring
              _ = 2 * 0 + (1 - 1) * x := by rw [h, sub_self, h2inv]
              _ = 0 := by ring
          exact mul_ne_zero h3 hx this
        have hne3 : (-(2⁻¹ * x) : ZMod p) ≠ -2 * x := by
          intro h
          have : 3 * x = 0 := by
            calc
              3 * x = 2 * (-(2⁻¹ * x) - -2 * x) + (2 * 2⁻¹ - 1) * x := by ring
              _ = 2 * 0 + (1 - 1) * x := by rw [h, sub_self, h2inv]
              _ = 0 := by ring
          exact mul_ne_zero h3 hx this
        have heq : (Finset.univ : Finset (ZMod p)).filter
            (fun y => x ≠ y ∧ 2 * x + y ≠ 0 ∧ x + 2 * y ≠ 0) =
            ((Finset.univ.erase x).erase (-2 * x)).erase (-(2⁻¹ * x)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro ⟨hxy, h1, h2'⟩
            refine ⟨?_, ?_, hxy.symm⟩
            · intro hy; apply h2'; rw [hy]
              calc
                x + 2 * -(2⁻¹ * x) = (1 - 2 * 2⁻¹) * x := by ring
                _ = 0 := by rw [h2inv]; ring
            · intro hy; apply h1; rw [hy]; ring
          · rintro ⟨hy1, hy2, hy3⟩
            refine ⟨hy3.symm, ?_, ?_⟩
            · intro h; exact hy2 (by linear_combination h)
            · intro h
              apply hy1
              have : 2 * (y + 2⁻¹ * x) = 0 := by
                calc
                  2 * (y + 2⁻¹ * x) = (2 * 2⁻¹) * x + 2 * y := by ring
                  _ = x + 2 * y := by rw [h2inv]; ring
                  _ = 0 := h
              linear_combination (mul_eq_zero.mp this).resolve_left h2
        rw [heq, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        · omega
        · exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨hne3, Finset.mem_erase.mpr ⟨hne2, Finset.mem_univ _⟩⟩
    calc
      ∑ x : ZMod p,
          ((Finset.univ : Finset (ZMod p)).filter
            (fun y => x ≠ y ∧ 2 * x + y ≠ 0 ∧ x + 2 * y ≠ 0)).card
          = ∑ x : ZMod p, if x = 0 then p - 1 else p - 3 :=
            Finset.sum_congr rfl fun x _ => hrow x
      _ = (p - 1) + (p - 1) * (p - 3) := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
            have hc1 : (Finset.univ.filter (fun x : ZMod p => x = 0)).card = 1 := by
              have : Finset.univ.filter (fun x : ZMod p => x = 0) = {0} := by ext; simp
              rw [this, Finset.card_singleton]
            have hc2 : (Finset.univ.filter (fun x : ZMod p => ¬x = 0)).card = p - 1 := by
              have : Finset.univ.filter (fun x : ZMod p => ¬x = 0) = Finset.univ.erase 0 := by
                ext; simp
              rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
            rw [hc1, hc2, smul_eq_mul, smul_eq_mul, one_mul]
      _ = (p - 1) * (p - 2) := by
            have hp1 : 1 ≤ p := by omega
            have hp2 : 2 ≤ p := by omega
            have hp3 : 3 ≤ p := by omega
            zify [hp1, hp2, hp3]
            ring
  let φ : ZMod p × ZMod p → ZMod p × ZMod p :=
    fun xy => (-(xy.1 ^ 2 + xy.1 * xy.2 + xy.2 ^ 2), xy.1 * xy.2 * (xy.1 + xy.2))
  have hmaps : ∀ xy ∈ P, φ xy ∈ S.filter (fun a => n a = 3) := by
    intro ⟨x, y⟩ hxy
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    rcases hxy with ⟨hne, h1, h2'⟩
    have hdisc : 4 * (φ (x, y)).1 ^ 3 + 27 * (φ (x, y)).2 ^ 2 ≠ 0 := by
      dsimp [φ]
      rw [disc_of_roots]
      exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne) h1) h2'))
    have hx : x ^ 3 + (φ (x, y)).1 * x + (φ (x, y)).2 = 0 := by dsimp [φ]; ring
    have hy : y ^ 3 + (φ (x, y)).1 * y + (φ (x, y)).2 = 0 := by dsimp [φ]; ring
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hdisc, roots_card_eq_three hdisc hne hx hy⟩
  have hfib : ∀ a ∈ S.filter (fun a => n a = 3),
      (P.filter (fun xy => φ xy = a)).card = 6 := by
    intro a ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨hdisc, hcard3⟩
    let R : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter
      (fun x => x ^ 3 + a.1 * x + a.2 = 0)
    have hR : R.card = 3 := hcard3
    have hpre : P.filter (fun xy => φ xy = a) = R.offDiag := by
      ext ⟨x, y⟩
      simp only [P, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hne, _, _⟩, hφ⟩
        rw [← hφ]
        refine ⟨?_, ?_, hne⟩ <;> (dsimp [φ]; ring)
      · rintro ⟨hx, hy, hne⟩
        obtain ⟨ha1, ha2⟩ := coeff_of_two_roots hne hx hy
        have hφ : φ (x, y) = a := Prod.ext ha1.symm ha2.symm
        rw [← hφ] at hdisc
        dsimp [φ] at hdisc
        rw [disc_of_roots] at hdisc
        have hprod : (x - y) * (2 * x + y) * (x + 2 * y) ≠ 0 := by
          intro h; apply hdisc; rw [h]; ring
        have h1 : 2 * x + y ≠ 0 := fun h => hprod (by rw [h]; ring)
        have h2' : x + 2 * y ≠ 0 := fun h => hprod (by rw [h]; ring)
        exact ⟨⟨hne, h1, h2'⟩, hφ⟩
    rw [hpre, Finset.offDiag_card, hR]
  have hcount : P.card = ∑ a ∈ S.filter (fun a => n a = 3), (P.filter (fun xy => φ xy = a)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext xy
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hxy; exact ⟨φ xy, Finset.mem_filter.mp (hmaps xy hxy), hxy, rfl⟩
      · rintro ⟨_, _, hxy, _⟩; exact hxy
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro xy h1 h2'
      simp only [Finset.mem_filter] at h1 h2'
      exact hne (h1.2.symm.trans h2'.2)
  have h6 : P.card = 6 * (S.filter (fun a => n a = 3)).card := by
    rw [hcount, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end CubicFiberHist

theorem Conjectures.PrimeCertificates.UpperCubicRootFiberHistogram : (by
  classical
  exact ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    let S := (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4*a.1^3+27*a.2^2 ≠ 0)
    let n := fun a : ZMod p × ZMod p =>
      ((Finset.univ : Finset (ZMod p)).filter (fun x => x^3+a.1*x+a.2=0)).card
    (∀ a ∈ S, n a = 0 ∨ n a = 1 ∨ n a = 3) ∧
      3*(S.filter (fun a => n a = 0)).card = p^2-1 ∧
      2*(S.filter (fun a => n a = 1)).card = p*(p-1) ∧
      6*(S.filter (fun a => n a = 3)).card = (p-1)*(p-2)) := by
  classical
  intro p _ hp S n
  have htrich : ∀ a ∈ S, n a = 0 ∨ n a = 1 ∨ n a = 3 := by
    intro a ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    by_cases h0 : n a = 0
    · exact Or.inl h0
    · by_cases h1 : n a = 1
      · exact Or.inr (Or.inl h1)
      · right; right
        have hgt : 1 < n a := by omega
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact CubicFiberHist.roots_card_eq_three ha hxy hx hy
  have hS : S.card = p ^ 2 - p := CubicFiberHist.card_S hp
  have hsum : ∑ a ∈ S, n a = (p - 1) ^ 2 := CubicFiberHist.sum_roots_card hp
  have h3 : 6 * (S.filter (fun a => n a = 3)).card = (p - 1) * (p - 2) :=
    CubicFiberHist.card_S3 hp
  let c0 := (S.filter (fun a => n a = 0)).card
  let c1 := (S.filter (fun a => n a = 1)).card
  let c3 := (S.filter (fun a => n a = 3)).card
  have htot_eq : S.card = c0 + c1 + c3 := by
    have hdisj01 : Disjoint (S.filter (fun a => n a = 0)) (S.filter (fun a => n a = 1)) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp at h1 h2; omega
    have hdisj013 : Disjoint (S.filter (fun a => n a = 0) ∪ S.filter (fun a => n a = 1))
        (S.filter (fun a => n a = 3)) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp at h1 h2; rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hunion : S = (S.filter (fun a => n a = 0) ∪ S.filter (fun a => n a = 1)) ∪
        S.filter (fun a => n a = 3) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ha
        rcases htrich a ha with h | h | h
        · exact Or.inl (Or.inl ⟨ha, h⟩)
        · exact Or.inl (Or.inr ⟨ha, h⟩)
        · exact Or.inr ⟨ha, h⟩
      · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj013, Finset.card_union_of_disjoint hdisj01]
  have hsum_eq : ∑ a ∈ S, n a = c1 + 3 * c3 := by
    have hdisj01 : Disjoint (S.filter (fun a => n a = 0)) (S.filter (fun a => n a = 1)) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp at h1 h2; omega
    have hdisj013 : Disjoint (S.filter (fun a => n a = 0) ∪ S.filter (fun a => n a = 1))
        (S.filter (fun a => n a = 3)) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp at h1 h2; rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hunion : S = (S.filter (fun a => n a = 0) ∪ S.filter (fun a => n a = 1)) ∪
        S.filter (fun a => n a = 3) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ha
        rcases htrich a ha with h | h | h
        · exact Or.inl (Or.inl ⟨ha, h⟩)
        · exact Or.inl (Or.inr ⟨ha, h⟩)
        · exact Or.inr ⟨ha, h⟩
      · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj013, Finset.sum_union hdisj01]
    have s0 : ∑ a ∈ S.filter (fun a => n a = 0), n a = 0 :=
      Finset.sum_eq_zero fun a ha => (Finset.mem_filter.mp ha).2
    have s1 : ∑ a ∈ S.filter (fun a => n a = 1), n a = c1 := by
      rw [Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2, Finset.sum_const, smul_eq_mul, mul_one]
    have s3 : ∑ a ∈ S.filter (fun a => n a = 3), n a = 3 * c3 := by
      rw [Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [s0, s1, s3, zero_add]
  have hp1 : 1 ≤ p := by omega
  have hp2 : 2 ≤ p := by omega
  have h1 : 2 * c1 = p * (p - 1) := by
    have hz : (2 * c1 : ℤ) = (p * (p - 1) : ℤ) := by
      have h3z : (6 * c3 : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) - 2) := by
        have := congrArg (Nat.cast (R := ℤ)) h3
        push_cast [hp1, hp2] at this
        exact this
      have hsz : ((c1 : ℤ) + 3 * (c3 : ℤ)) = ((p : ℤ) - 1) ^ 2 := by
        have := congrArg (Nat.cast (R := ℤ)) (hsum_eq.symm.trans hsum)
        push_cast [hp1] at this
        exact this
      have hpz : ((p * (p - 1) : ℕ) : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
        push_cast [hp1]; rfl
      linarith
    exact_mod_cast hz
  have h0 : 3 * c0 = p ^ 2 - 1 := by
    have hp2_ge : 1 ≤ p ^ 2 := by nlinarith
    have hz : (3 * c0 : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := by
      have h3z : (6 * c3 : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) - 2) := by
        have := congrArg (Nat.cast (R := ℤ)) h3
        push_cast [hp1, hp2] at this
        exact this
      have h1z : (2 * c1 : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
        have := congrArg (Nat.cast (R := ℤ)) h1
        push_cast [hp1] at this
        exact this
      have htz : (c0 : ℤ) + (c1 : ℤ) + (c3 : ℤ) = (p : ℤ) ^ 2 - (p : ℤ) := by
        have hpp : p ≤ p ^ 2 := by nlinarith
        have := congrArg (Nat.cast (R := ℤ)) (htot_eq.symm.trans hS)
        push_cast [hpp] at this
        exact this
      have hsub : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
        push_cast [hp2_ge]; rfl
      linarith
    exact_mod_cast hz
  exact ⟨htrich, h0, h1, h3⟩
