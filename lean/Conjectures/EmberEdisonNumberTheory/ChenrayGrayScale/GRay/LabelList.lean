import Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.GRay.MassPair
import Mathlib.Algebra.Order.Floor.Semiring

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/tree/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay
Adapted for Goldbach Proofs.
-/

namespace Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.GRay

open Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.SieveFunctions

noncomputable def fchain (Z et : ℝ) : ℕ → ℕ → ℝ → List Seg
  | 0, c, lo => [⟨c, lo, et⟩]
  | n + 1, c, lo => ⟨c, lo, ((c + 1 : ℕ) : ℝ) / Z⟩ :: fchain Z et n (c + 1) (((c + 1 : ℕ) : ℝ) / Z)

lemma fchain_chain {Z et : ℝ} (hZ : 0 < Z) : ∀ (n c : ℕ) (lo : ℝ), ((c + n : ℕ) : ℝ) ≤ Z * et →
    lo ≤ et → (0 < n → lo ≤ ((c + 1 : ℕ) : ℝ) / Z) → Chain lo et (fchain Z et n c lo)
  | 0, c, lo, _, h2, _ => ⟨rfl, h2, rfl⟩
  | n + 1, c, lo, h1, _, h3 => by
    refine ⟨rfl, h3 (Nat.succ_pos n), fchain_chain hZ n (c + 1) _ (by
      rw [show c + 1 + n = c + (n + 1) by ring]; exact h1) ?_ ?_⟩
    · rw [div_le_iff₀ hZ]
      have : ((c + 1 : ℕ) : ℝ) ≤ ((c + (n + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    · intro _
      apply div_le_div_of_nonneg_right _ hZ.le
      exact_mod_cast (by omega)

lemma fchain_ok {Z et e' : ℝ} (hZ : 0 < Z) : ∀ (n c : ℕ) (lo : ℝ), (c : ℝ) ≤ Z * lo →
    Z * e' - 1 < c → ∀ s ∈ fchain Z et n c lo, SegOK Z e' s
  | 0, c, lo, h1, h2, s, hs => by
    simp only [fchain, List.mem_singleton] at hs; subst hs; exact ⟨h1, h2⟩
  | n + 1, c, lo, h1, h2, s, hs => by
    simp only [fchain, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨h1, h2⟩
    · refine fchain_ok hZ n (c + 1) _ ?_ ?_ s hs
      · rw [mul_div_cancel₀ _ hZ.ne']
      · push_cast; linarith

noncomputable def labItem (Z e' et : ℝ) : Item :=
  ⟨chainParts e' (fchain Z et (⌊Z * et⌋₊ - ⌊Z * e'⌋₊) ⌊Z * e'⌋₊ e')⟩

noncomputable def labs (Z : ℝ) (e : ℕ → ℝ) : ℕ → ℕ → List Item
  | _, 0 => []
  | i, m + 1 => labItem Z (e (i + 1)) (e i) :: labs Z e (i + 1) m

lemma labItem_chain {Z e' et : ℝ} (hZ : 0 < Z) (he' : 0 < e') (hlt : e' < et) :
    Chain e' et (fchain Z et (⌊Z * et⌋₊ - ⌊Z * e'⌋₊) ⌊Z * e'⌋₊ e') ∧
    ∀ s ∈ fchain Z et (⌊Z * et⌋₊ - ⌊Z * e'⌋₊) ⌊Z * e'⌋₊ e', SegOK Z e' s := by
  have h0 : 0 ≤ Z * e' := by positivity
  have hmono : ⌊Z * e'⌋₊ ≤ ⌊Z * et⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hlt.le hZ.le)
  have hfl := Nat.floor_le h0
  have hlt1 := Nat.lt_floor_add_one (Z * e')
  refine ⟨fchain_chain hZ _ _ _ ?_ hlt.le ?_, fchain_ok hZ _ _ _ hfl (by linarith)⟩
  · rw [Nat.add_sub_cancel' hmono]; exact Nat.floor_le (by nlinarith)
  · intro _
    rw [le_div_iff₀ hZ]; push_cast; linarith

lemma labs_good {Z δ η : ℝ} (hZ : 0 < Z) (hη : 0 ≤ η) {e : ℕ → ℝ} (he : StrictAnti e)
    (hpos : ∀ i, 0 < e i) : ∀ (m i : ℕ), 1 ≤ Z * e (i + m) * δ →
    Good Z δ η (e i) (η * ((e i / e (i + m)) ^ 2 - 1)) (labs Z e i m)
  | 0, i, _ => by
    simp only [labs, add_zero, div_self (hpos i).ne', one_pow, sub_self, mul_zero]
    exact .nil (hpos i) le_rfl
  | m + 1, i, hd => by
    have hlt : e (i + 1) < e i := he (Nat.lt_succ_self i)
    have hb : e (i + (m + 1)) ≤ e (i + 1) := he.antitone (by omega)
    have hd' : 1 ≤ Z * e (i + 1 + m) * δ := by
      rw [show i + 1 + m = i + (m + 1) by ring]; exact hd
    have ih := labs_good hZ hη he hpos m (i + 1) hd'
    rw [show i + 1 + m = i + (m + 1) by ring] at ih
    have hδ : 0 ≤ δ := by
      by_contra h; push Not at h
      have : Z * e (i + (m + 1)) * δ < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hZ (hpos _)) h
      linarith
    have hd1 : 1 ≤ Z * e (i + 1) * δ := by
      have : Z * e (i + (m + 1)) * δ ≤ Z * e (i + 1) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hZ.le) hδ
      linarith
    obtain ⟨hch, hok⟩ := labItem_chain hZ (hpos (i + 1)) hlt
    exact .cons ih (hpos _) hlt hd1 hch hok (good_err hη (hpos _) hb hlt)

lemma V_labs {Z : ℝ} (hZ : 0 < Z) {e : ℕ → ℝ} (he : StrictAnti e) (hpos : ∀ i, 0 < e i) :
    ∀ (m i : ℕ), V (labs Z e i m) = e (i + m) / e i
  | 0, i => by simp [labs, V, div_self (hpos i).ne']
  | m + 1, i => by
    have hlt : e (i + 1) < e i := he (Nat.lt_succ_self i)
    have ih := V_labs hZ he hpos m (i + 1)
    have hg : Item.g (labItem Z (e (i + 1)) (e i)) = 1 - e (i + 1) / e i := by
      unfold Item.g labItem
      rw [chain_g (labItem_chain hZ (hpos (i + 1)) hlt).1]
      field_simp [(hpos (i + 1)).ne', (hpos i).ne']
    simp only [labs, V, hg, ih, show i + 1 + m = i + (m + 1) by ring]
    field_simp [(hpos (i + 1)).ne', (hpos i).ne']
    ring

theorem labs_mass {A δ : ℝ} {F f : ℝ → ℝ} (hF : LinearSieveFns A F f)
    (hB : ClassicalBounds F f) (hA : 3 ≤ A) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {e : ℕ → ℝ} (he : StrictAnti e) (hpos : ∀ i, 0 < e i) {Z : ℝ} (hZ : 0 < Z) (n : ℕ)
    (hZn : 1 ≤ Z * e n * δ) (k : ℤ) :
    let ε := A / (1 - δ) * δ / (2 - δ)
    let s := (k : ℝ) / (Z * e 0)
    (1 ≤ s → W true k (labs Z e 0 n) ≤ e n / e 0 * (F s + ε * ((e 0 / e n) ^ 2 - 1))) ∧
    (2 ≤ s → e n / e 0 * (f s - ε * ((e 0 / e n) ^ 2 - 1)) ≤ W false k (labs Z e 0 n)) := by
  intro ε s
  have hε : 0 ≤ ε := div_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith))
    hδ0.le) (by linarith)
  have hG := labs_good hZ hε he hpos n 0 (by simpa using hZn)
  simp only [zero_add] at hG
  have h := mass_bound_classical hF hB hA hδ0 hδ hZ le_rfl hG k
  have hV := V_labs hZ he hpos n 0
  simp only [zero_add] at hV
  rw [hV] at h
  exact h

noncomputable def labsN (Z : ℝ) (e : ℕ → ℝ) (del : ℕ → Prop) [DecidablePred del] :
    ℕ → ℕ → List Item
  | _, 0 => []
  | i, m + 1 => if del i then labsN Z e del (i + 1) m
      else labItem Z (e (i + 1)) (e i) :: labsN Z e del (i + 1) m

lemma labsN_good {Z δ η : ℝ} (hZ : 0 < Z) (hη : 0 ≤ η) {e : ℕ → ℝ} (he : StrictAnti e)
    (hpos : ∀ i, 0 < e i) (del : ℕ → Prop) [DecidablePred del] : ∀ (m i : ℕ),
    1 ≤ Z * e (i + m) * δ →
    Good Z δ η (e i) (η * ((e i / e (i + m)) ^ 2 - 1)) (labsN Z e del i m)
  | 0, i, _ => by
    simp only [labsN, add_zero, div_self (hpos i).ne', one_pow, sub_self, mul_zero]
    exact .nil (hpos i) le_rfl
  | m + 1, i, hd => by
    have hlt : e (i + 1) < e i := he (Nat.lt_succ_self i)
    have hb : e (i + (m + 1)) ≤ e (i + 1) := he.antitone (by omega)
    have hd' : 1 ≤ Z * e (i + 1 + m) * δ := by
      rw [show i + 1 + m = i + (m + 1) by ring]; exact hd
    have ih := labsN_good hZ hη he hpos del m (i + 1) hd'
    rw [show i + 1 + m = i + (m + 1) by ring] at ih
    unfold labsN
    split_ifs with hdel
    · refine .skip ih hlt.le (mul_le_mul_of_nonneg_left ?_ hη)
      have h0 := hpos (i + (m + 1))
      have : e (i + 1) / e (i + (m + 1)) ≤ e i / e (i + (m + 1)) :=
        div_le_div_of_nonneg_right hlt.le h0.le
      have : 0 ≤ e (i + 1) / e (i + (m + 1)) := div_nonneg (hpos _).le h0.le
      nlinarith
    · have hδ : 0 ≤ δ := by
        by_contra h; push Not at h
        have : Z * e (i + (m + 1)) * δ < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hZ (hpos _)) h
        linarith
      have hd1 : 1 ≤ Z * e (i + 1) * δ := by
        have : Z * e (i + (m + 1)) * δ ≤ Z * e (i + 1) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hZ.le) hδ
        linarith
      obtain ⟨hch, hok⟩ := labItem_chain hZ (hpos (i + 1)) hlt
      exact .cons ih (hpos _) hlt hd1 hch hok (good_err hη (hpos _) hb hlt)

theorem labsN_mass {A δ : ℝ} {F f : ℝ → ℝ} (hF : LinearSieveFns A F f)
    (hB : ClassicalBounds F f) (hA : 3 ≤ A) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {e : ℕ → ℝ} (he : StrictAnti e) (hpos : ∀ i, 0 < e i) {Z : ℝ} (hZ : 0 < Z) (n : ℕ)
    (hZn : 1 ≤ Z * e n * δ) (del : ℕ → Prop) [DecidablePred del] (k : ℤ) :
    let ε := A / (1 - δ) * δ / (2 - δ)
    let s := (k : ℝ) / (Z * e 0)
    let L := labsN Z e del 0 n
    (1 ≤ s → W true k L ≤ V L * (F s + ε * ((e 0 / e n) ^ 2 - 1))) ∧
    (2 ≤ s → V L * (f s - ε * ((e 0 / e n) ^ 2 - 1)) ≤ W false k L) := by
  intro ε s L
  have hε : 0 ≤ ε := div_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith))
    hδ0.le) (by linarith)
  have hG := labsN_good hZ hε he hpos del n 0 (by simpa using hZn)
  simp only [zero_add] at hG
  exact mass_bound_classical hF hB hA hδ0 hδ hZ le_rfl hG k

end Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.GRay
