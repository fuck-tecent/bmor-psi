import Mathlib

/-
Coloring construction adapted from Cinna Davis and repository contributors,
https://github.com/1337isnot1337/solved-conjectures
commit dadaaae8c4a91f953740c790566281c5850c27d4, lean/Conjectures/Ruzsa*.
Combined the coloring modules, removed unrelated density results, and specialized to four terms.
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

namespace RuzsaUniform


def AtMostOneRepeatedPair (H N : ℕ) (χ : ℤ → ℕ) : Prop :=
  ∀ u d : ℤ, d ≠ 0 → ∀ i j i' j' : ℕ, i < j → j ≤ H → i' < j' → j' ≤ H →
    (1 ≤ u + i * d ∧ u + i * d ≤ N) → (1 ≤ u + j * d ∧ u + j * d ≤ N) →
    (1 ≤ u + i' * d ∧ u + i' * d ≤ N) → (1 ≤ u + j' * d ∧ u + j' * d ≤ N) →
    χ (u + i * d) = χ (u + j * d) → χ (u + i' * d) = χ (u + j' * d) →
    i = i' ∧ j = j'


def ColoringTheorem : Prop :=
  ∀ H : ℕ, 3 ≤ H → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ (K : ℕ) (χ : ℤ → ℕ), (∀ x : ℤ, 1 ≤ x → x ≤ N → χ x < K) ∧
      (K : ℝ) ≤ Real.exp (C * Real.log N / Real.log (Real.log N)) ∧
      AtMostOneRepeatedPair H N χ

end RuzsaUniform

namespace RuzsaUniform.Coloring



lemma pow_mul_add_le (H : ℕ) : ∀ e : ℕ, H ^ e * (H + e) ≤ (H + 1) ^ e * H
  | 0 => by simp
  | e + 1 => by
    have ih := pow_mul_add_le H e
    have h2 : H ^ e ≤ (H + 1) ^ e := Nat.pow_le_pow_left (Nat.le_succ H) e
    calc H ^ (e + 1) * (H + (e + 1)) = H * (H ^ e * (H + e)) + H ^ e * H := by ring
      _ ≤ H * ((H + 1) ^ e * H) + (H + 1) ^ e * H := by gcongr
      _ = (H + 1) ^ (e + 1) * H := by ring

lemma exists_flog (H x : ℕ) (hH : 1 ≤ H) : ∃ e : ℕ, x * H ^ e < (H + 1) ^ e := by
  refine ⟨x * H, ?_⟩
  have h := pow_mul_add_le H (x * H)
  have hpos : 0 < H ^ (x * H) := pow_pos (by omega) _
  have : x * H ^ (x * H) * H < (H + 1) ^ (x * H) * H := by
    calc x * H ^ (x * H) * H < H ^ (x * H) * (H + x * H) := by nlinarith
      _ ≤ _ := h
  exact lt_of_mul_lt_mul_right this (Nat.zero_le _)


noncomputable def flog (H x : ℕ) : ℕ :=
  if hH : 1 ≤ H then Nat.find (exists_flog H x hH) else 0

lemma flog_spec {H : ℕ} (hH : 1 ≤ H) (x : ℕ) : x * H ^ flog H x < (H + 1) ^ flog H x := by
  unfold flog; rw [dite_eq_left hH]; exact Nat.find_spec (exists_flog H x hH)

lemma flog_min {H : ℕ} (hH : 1 ≤ H) (x e : ℕ) (he : e < flog H x) :
    (H + 1) ^ e ≤ x * H ^ e := by
  unfold flog at he; rw [dite_eq_left hH] at he
  exact not_lt.mp (Nat.find_min (exists_flog H x hH) he)

lemma flog_le {H : ℕ} (hH : 1 ≤ H) (x e : ℕ) (he : x * H ^ e < (H + 1) ^ e) :
    flog H x ≤ e := by
  unfold flog; rw [dite_eq_left hH]; exact Nat.find_min' (exists_flog H x hH) he

lemma one_le_flog {H : ℕ} (hH : 1 ≤ H) {x : ℕ} (hx : 1 ≤ x) : 1 ≤ flog H x := by
  by_contra h
  push Not at h
  have := flog_spec hH x
  have h0 : flog H x = 0 := by omega
  rw [h0] at this
  simp at this
  omega


lemma flog_lt_flog {H : ℕ} (hH : 1 ≤ H) {x y : ℕ} (hx : 1 ≤ x) (hxy : x * (H + 1) ≤ y * H) :
    flog H x < flog H y := by
  have hxy' : x ≤ y := by nlinarith
  by_contra hcon
  push Not at hcon
  
  set f := flog H x with hf
  have hf1 : 1 ≤ f := one_le_flog hH hx
  have hfeas : (H + 1) ^ f ≤ y * H ^ f := by
    have h1 := flog_min hH x (f - 1) (by omega)
    have hpow : f = (f - 1) + 1 := by omega
    rw [hpow, pow_succ, pow_succ]
    calc (H + 1) ^ (f - 1) * (H + 1) ≤ x * H ^ (f - 1) * (H + 1) := by gcongr
      _ = H ^ (f - 1) * (x * (H + 1)) := by ring
      _ ≤ H ^ (f - 1) * (y * H) := by gcongr
      _ = y * (H ^ (f - 1) * H) := by ring
  have hspec := flog_spec hH y
  rcases Nat.eq_or_lt_of_le hcon with h | h
  · rw [h] at hspec; omega
  · have := flog_min hH x (flog H y) h
    have : (H + 1) ^ flog H y ≤ y * H ^ flog H y := by
      calc (H + 1) ^ flog H y ≤ x * H ^ flog H y := this
        _ ≤ y * H ^ flog H y := by gcongr
    omega


lemma two_mul_add_one_pow_le (H : ℕ) (hH : 1 ≤ H) :
    (2 * H + 1) * H ^ (2 * H ^ 2) ≤ (H + 1) ^ (2 * H ^ 2) := by
  have h := pow_mul_add_le H (2 * H ^ 2)
  have hpos : 0 < H := by omega
  have : (2 * H + 1) * H ^ (2 * H ^ 2) * H ≤ (H + 1) ^ (2 * H ^ 2) * H := by
    calc (2 * H + 1) * H ^ (2 * H ^ 2) * H = H ^ (2 * H ^ 2) * (H + 2 * H ^ 2) := by ring
      _ ≤ _ := h
  exact le_of_mul_le_mul_right this hpos


lemma flog_le_flog_add {H : ℕ} (hH : 1 ≤ H) {x y : ℕ} (hyx : y ≤ (2 * H + 1) * x) :
    flog H y ≤ flog H x + 2 * H ^ 2 := by
  apply flog_le hH
  have hs := flog_spec hH x
  have hc := two_mul_add_one_pow_le H hH
  set f := flog H x
  set c := 2 * H ^ 2
  rw [pow_add, pow_add]
  calc y * (H ^ f * H ^ c) ≤ (2 * H + 1) * x * (H ^ f * H ^ c) := by gcongr
    _ = (x * H ^ f) * ((2 * H + 1) * H ^ c) := by ring
    _ ≤ (x * H ^ f) * (H + 1) ^ c := by gcongr
    _ < (H + 1) ^ f * (H + 1) ^ c := by
        apply Nat.mul_lt_mul_of_pos_right hs
        exact pow_pos (by omega) _


def bmod (H : ℕ) : ℕ := 2 * H ^ 2 + 1


lemma flog_mod_ne {H : ℕ} (hH : 1 ≤ H) {x y : ℕ} (hx : 1 ≤ x) (hxy : x * (H + 1) ≤ y * H)
    (hyx : y ≤ (2 * H + 1) * x) : flog H x % bmod H ≠ flog H y % bmod H := by
  have h1 := flog_lt_flog hH hx hxy
  have h2 := flog_le_flog_add hH hyx
  intro h
  have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have hd : 0 < flog H y - flog H x := by omega
  have hd' : flog H y - flog H x < bmod H := by unfold bmod; omega
  have := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero this) hd'
  omega




noncomputable def dcolor (H q : ℕ) (z : ℤ) : ℤ × ℤ × ℕ × ℕ :=
  (z % (Nat.factorial H : ℤ), 4 * H * z / q, flog H (z + 1).toNat % bmod H,
    flog H ((q : ℤ) - z).toNat % bmod H)


def digit (q : ℕ) (p : ℕ) (X : ℤ) : ℤ := X / (q : ℤ) ^ p % q

lemma digit_zero (q : ℕ) (X : ℤ) : digit q 0 X = X % q := by simp [digit]

lemma digit_succ (q : ℕ) (p : ℕ) (X : ℤ) : digit q (p + 1) X = digit q p (X / q) := by
  unfold digit
  rw [Int.ediv_ediv_of_nonneg (by positivity), pow_succ, mul_comm]



lemma abs_sub_lt_of_ediv_eq {q : ℤ} (hq : 0 < q) {a b : ℤ} (h : a / q = b / q) :
    |a - b| < q := by
  have ha := Int.emod_add_ediv_mul a q
  have hb := Int.emod_add_ediv_mul b q
  have h1 := Int.emod_nonneg a hq.ne'
  have h2 := Int.emod_lt_of_pos a hq
  have h3 := Int.emod_nonneg b hq.ne'
  have h4 := Int.emod_lt_of_pos b hq
  rw [abs_lt]; constructor <;> nlinarith


lemma bin_close {H q : ℕ} (hq : 0 < q) {z₁ z₂ : ℤ}
    (h : 4 * (H : ℤ) * z₁ / q = 4 * H * z₂ / q) : 4 * (H : ℤ) * |z₁ - z₂| < q := by
  have := abs_sub_lt_of_ediv_eq (by exact_mod_cast hq) h
  have hH : (0 : ℤ) ≤ 4 * H := by positivity
  calc 4 * (H : ℤ) * |z₁ - z₂| = |4 * H * z₁ - 4 * H * z₂| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hH]
    _ < q := this


lemma eq_zero_of_dvd_of_abs_lt {q x : ℤ} (hd : q ∣ x) (hx : |x| < q) : x = 0 := by
  obtain ⟨c, rfl⟩ := hd
  have hq : 0 < q := lt_of_le_of_lt (abs_nonneg _) hx
  rw [abs_mul, abs_of_pos hq] at hx
  have : |c| < 1 := by
    by_contra h; push Not at h; nlinarith
  have : c = 0 := by rw [abs_lt] at this; omega
  simp [this]



section Units

variable {H q : ℕ}


lemma gap_dvd_of_mod_eq {z₁ z₂ : ℤ} {g : ℕ} (hg : 1 ≤ g) (hgH : g ≤ H)
    (h : z₁ % (Nat.factorial H : ℤ) = z₂ % (Nat.factorial H : ℤ)) : (g : ℤ) ∣ z₁ - z₂ := by
  have h1 : (Nat.factorial H : ℤ) ∣ z₁ - z₂ := Int.ModEq.dvd h.symm
  exact dvd_trans (by exact_mod_cast Nat.dvd_factorial (by omega) hgH) h1


lemma flog_mod_ne_int {H : ℕ} (hH : 1 ≤ H) {x y : ℤ} (hx : 1 ≤ x)
    (hxy : x * (H + 1) ≤ y * H) (hyx : y ≤ (2 * H + 1) * x) :
    flog H x.toNat % bmod H ≠ flog H y.toNat % bmod H := by
  have hHz : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have hy : 1 ≤ y := by nlinarith
  apply flog_mod_ne hH
  · omega
  · zify [show (0 : ℤ) ≤ x by omega, show (0 : ℤ) ≤ y by omega]
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact hxy
  · zify [show (0 : ℤ) ≤ x by omega, show (0 : ℤ) ≤ y by omega]
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    exact hyx


lemma ratio_bounds {H : ℤ} {x g h s : ℤ} (hH : 1 ≤ H) (hg : 1 ≤ g) (hgH : g ≤ H)
    (hh : 0 ≤ h) (hs : 1 ≤ s) (hsH : s ≤ H) (hxg : x ≤ g * h) (hgx : g * h < 2 * x) :
    x * (H + 1) ≤ (x + s * h) * H ∧ x + s * h ≤ (2 * H + 1) * x := by
  have h1 : g * h ≤ H * h := mul_le_mul_of_nonneg_right hgH hh
  have h2 : H * h ≤ H * (s * h) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have h3 : h ≤ g * h := by nlinarith
  have h4 : s * h ≤ H * h := mul_le_mul_of_nonneg_right hsH hh
  have h5 : H * h ≤ H * (2 * x) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  constructor
  · have : x * (H + 1) - (x + s * h) * H = x - H * (s * h) := by ring
    linarith
  · have : (2 * H + 1) * x - (x + s * h) = H * (2 * x) - s * h := by ring
    linarith


lemma no_wrap_core (hH : 1 ≤ H) (hq : 0 < q) {za zb zc ze h : ℤ} {s t w : ℕ}
    (hs : 1 ≤ s) (hsH : s ≤ H) (ht : 1 ≤ t) (htH : t ≤ H) (hwH : w ≤ H)
    (ha0 : 0 ≤ za) (haq : za < q) (hbq : zb < q)
    (hc0 : 0 ≤ zc) (hcq : zc < q)
    (hh : 0 ≤ h) (hb : zb = za + s * h) (he : ze = zc + t * h)
    (hdvd : (q : ℤ) ∣ zc - za - w * h) (hbin : 4 * (H : ℤ) * (s * h) < q)
    (hA : flog H ((q : ℤ) - za).toNat % bmod H = flog H ((q : ℤ) - zb).toNat % bmod H)
    (hC : flog H (zc + 1).toNat % bmod H = flog H (ze + 1).toNat % bmod H) :
    zc = za + w * h := by
  have hHz : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have hsz : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hsHz : (s : ℤ) ≤ H := by exact_mod_cast hsH
  have htz : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have htHz : (t : ℤ) ≤ H := by exact_mod_cast htH
  have hwHz : (w : ℤ) ≤ H := by exact_mod_cast hwH
  have hw0 : (0 : ℤ) ≤ w := by positivity
  have hwh : (w : ℤ) * h ≤ H * (s * h) := by
    have h1 : (w : ℤ) * h ≤ H * h := mul_le_mul_of_nonneg_right hwHz hh
    have h2 : (H : ℤ) * h ≤ H * (s * h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  have hwh0 : 0 ≤ (w : ℤ) * h := mul_nonneg hw0 hh
  have hHsh : (H : ℤ) * (s * h) * 4 < q := by linarith
  obtain ⟨c, hc⟩ := hdvd
  
  have hc_lo : -1 ≤ c := by
    by_contra hlt
    have : c ≤ -2 := by omega
    have : (q : ℤ) * c ≤ (q : ℤ) * (-2) := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hc_hi : c ≤ 0 := by
    by_contra hlt
    have : 1 ≤ c := by omega
    have : (q : ℤ) * 1 ≤ (q : ℤ) * c := mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  rcases (show c = 0 ∨ c = -1 by omega) with h0 | h1
  · rw [h0] at hc; linarith
  exfalso
  rw [h1] at hc
  
  have hr1 : 1 ≤ (q : ℤ) - zb := by omega
  have hv1 : 1 ≤ zc + 1 := by omega
  have hrv : ((q : ℤ) - zb) + (zc + 1) = ((w : ℤ) - s) * h + 1 := by
    rw [hb]; linarith
  have hpos : 1 ≤ ((w : ℤ) - s) * h := by linarith
  have hws : (1 : ℤ) ≤ w - s := by
    by_contra hlt
    have : ((w : ℤ) - s) * h ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ hh; omega
    linarith
  have hwsH : (w : ℤ) - s ≤ H := by linarith
  rcases le_total (zc + 1) ((q : ℤ) - zb) with hvr | hrv'
  · 
    have hq_eq : (q : ℤ) - za = ((q : ℤ) - zb) + s * h := by rw [hb]; ring
    obtain ⟨hxy, hyx⟩ := ratio_bounds hHz hws hwsH hh hsz hsHz
      (x := (q : ℤ) - zb) (by linarith) (by linarith)
    apply flog_mod_ne_int hH hr1 (y := (q : ℤ) - za) _ _ hA.symm
    · rw [hq_eq]; exact hxy
    · rw [hq_eq]; exact hyx
  · 
    have he_eq : ze + 1 = (zc + 1) + t * h := by rw [he]; ring
    obtain ⟨hxy, hyx⟩ := ratio_bounds hHz hws hwsH hh htz htHz
      (x := zc + 1) (by linarith) (by linarith)
    apply flog_mod_ne_int hH hv1 (y := ze + 1) _ _ hC
    · rw [he_eq]; exact hxy
    · rw [he_eq]; exact hyx


lemma emod_eq_sub (q : ℕ) (X : ℤ) : X % (q : ℤ) = X - q * (X / q) := Int.emod_def X q


lemma isCoprime_gap {H q : ℕ} (hcop : Nat.Coprime q (Nat.factorial H)) {g : ℕ} (hg : 1 ≤ g)
    (hgH : g ≤ H) : IsCoprime (g : ℤ) (q : ℤ) := by
  rw [Nat.isCoprime_iff_coprime]
  exact Nat.Coprime.coprime_dvd_left (Nat.dvd_factorial (by omega) hgH) hcop.symm


lemma units_affine_triple (hq : 0 < q) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hcH : c ≤ H)
    (U D : ℤ)
    (h1 : dcolor H q ((U + a * D) % q) = dcolor H q ((U + b * D) % q))
    (h2 : dcolor H q ((U + b * D) % q) = dcolor H q ((U + c * D) % q)) :
    ∃ z₀ h : ℤ, ∀ j ∈ ({a, b, c} : Finset ℕ), (U + j * D) % q = z₀ + j * h := by
  obtain ⟨za, hza⟩ : ∃ z, z = (U + a * D) % q := ⟨_, rfl⟩
  obtain ⟨zb, hzb⟩ : ∃ z, z = (U + b * D) % q := ⟨_, rfl⟩
  obtain ⟨zc, hzc⟩ : ∃ z, z = (U + c * D) % q := ⟨_, rfl⟩
  rw [← hza, ← hzb] at h1
  rw [← hzb, ← hzc] at h2
  simp only [dcolor, Prod.mk.injEq] at h1 h2
  obtain ⟨r1, b1, -, -⟩ := h1
  obtain ⟨r2, b2, -, -⟩ := h2
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have cab := bin_close hq b1
  have cac := bin_close hq (b1.trans b2)
  have hBA : (b : ℤ) - a ≤ H := by omega
  have hCA : (c : ℤ) - a ≤ H := by omega
  
  have hE : (q : ℤ) ∣ ((b : ℤ) - a) * (zc - za) - ((c : ℤ) - a) * (zb - za) := by
    rw [hza, hzb, hzc, emod_eq_sub, emod_eq_sub, emod_eq_sub]
    exact ⟨((c : ℤ) - a) * ((U + b * D) / q - (U + a * D) / q)
        - ((b : ℤ) - a) * ((U + c * D) / q - (U + a * D) / q), by ring⟩
  have hEabs : |((b : ℤ) - a) * (zc - za) - ((c : ℤ) - a) * (zb - za)| < q := by
    have e1 : |((b : ℤ) - a) * (zc - za)| ≤ H * |zc - za| := by
      rw [abs_mul, abs_of_pos (by omega)]
      exact mul_le_mul_of_nonneg_right hBA (abs_nonneg _)
    have e2 : |((c : ℤ) - a) * (zb - za)| ≤ H * |zb - za| := by
      rw [abs_mul, abs_of_pos (by omega)]
      exact mul_le_mul_of_nonneg_right hCA (abs_nonneg _)
    have e3 : |zc - za| = |za - zc| := abs_sub_comm _ _
    have e4 : |zb - za| = |za - zb| := abs_sub_comm _ _
    calc _ ≤ |((b : ℤ) - a) * (zc - za)| + |((c : ℤ) - a) * (zb - za)| := abs_sub _ _
      _ < q := by rw [e3] at e1; rw [e4] at e2; nlinarith [abs_nonneg (za - zc), abs_nonneg (za - zb)]
  have hE0 := eq_zero_of_dvd_of_abs_lt hE hEabs
  
  have hdiv : ((b - a : ℕ) : ℤ) ∣ za - zb := gap_dvd_of_mod_eq (by omega) (by omega) r1
  rw [Nat.cast_sub hab.le] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨za - a * (-k), -k, ?_⟩
  have hzb' : zb = za + ((b : ℤ) - a) * (-k) := by linarith
  have hzc' : zc = za + ((c : ℤ) - a) * (-k) := by
    rw [hzb'] at hE0
    have hne : ((b : ℤ) - a) ≠ 0 := by omega
    have : ((b : ℤ) - a) * (zc - za - ((c : ℤ) - a) * (-k)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · linarith
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · rw [← hza]; ring
  · rw [← hzb, hzb']; ring
  · rw [← hzc, hzc']; ring


lemma units_affine_pairs (hH : 1 ≤ H) (hq : 0 < q) (hcop : Nat.Coprime q (Nat.factorial H))
    {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a < c) (hbc : b ≠ c) (hbe : b ≠ e)
    (hbH : b ≤ H) (heH : e ≤ H) (U D : ℤ)
    (h1 : dcolor H q ((U + a * D) % q) = dcolor H q ((U + b * D) % q))
    (h2 : dcolor H q ((U + c * D) % q) = dcolor H q ((U + e * D) % q)) :
    ∃ z₀ h : ℤ, ∀ j ∈ ({a, b, c, e} : Finset ℕ), (U + j * D) % q = z₀ + j * h := by
  obtain ⟨za, hza⟩ : ∃ z, z = (U + a * D) % q := ⟨_, rfl⟩
  obtain ⟨zb, hzb⟩ : ∃ z, z = (U + b * D) % q := ⟨_, rfl⟩
  obtain ⟨zc, hzc⟩ : ∃ z, z = (U + c * D) % q := ⟨_, rfl⟩
  obtain ⟨ze, hze⟩ : ∃ z, z = (U + e * D) % q := ⟨_, rfl⟩
  rw [← hza, ← hzb] at h1
  rw [← hzc, ← hze] at h2
  simp only [dcolor, Prod.mk.injEq] at h1 h2
  obtain ⟨r1, b1, l1, m1⟩ := h1
  obtain ⟨-, b2, l2, m2⟩ := h2
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have cab := bin_close hq b1
  have cce := bin_close hq b2
  have ha0 : 0 ≤ za := by rw [hza]; exact Int.emod_nonneg _ (by omega)
  have haq : za < q := by rw [hza]; exact Int.emod_lt_of_pos _ hqz
  have hb0 : 0 ≤ zb := by rw [hzb]; exact Int.emod_nonneg _ (by omega)
  have hbq : zb < q := by rw [hzb]; exact Int.emod_lt_of_pos _ hqz
  have hc0 : 0 ≤ zc := by rw [hzc]; exact Int.emod_nonneg _ (by omega)
  have hcq : zc < q := by rw [hzc]; exact Int.emod_lt_of_pos _ hqz
  have he0 : 0 ≤ ze := by rw [hze]; exact Int.emod_nonneg _ (by omega)
  have heq : ze < q := by rw [hze]; exact Int.emod_lt_of_pos _ hqz
  
  obtain ⟨s, hs⟩ : ∃ n : ℕ, n = b - a := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ n : ℕ, n = e - c := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ n : ℕ, n = c - a := ⟨_, rfl⟩
  have hsz : (s : ℤ) = (b : ℤ) - a := by rw [hs, Nat.cast_sub hab.le]
  have htz : (t : ℤ) = (e : ℤ) - c := by rw [ht, Nat.cast_sub hce.le]
  have hwz : (w : ℤ) = (c : ℤ) - a := by rw [hw, Nat.cast_sub hac.le]
  have hsH : s ≤ H := by omega
  have htH : t ≤ H := by omega
  have hwH : w ≤ H := by omega
  have hs1 : 1 ≤ s := by omega
  have ht1 : 1 ≤ t := by omega
  
  have hdiv : (s : ℤ) ∣ zb - za := gap_dvd_of_mod_eq hs1 hsH r1.symm
  obtain ⟨h, hh⟩ := hdiv
  have hb_eq : zb = za + s * h := by linear_combination hh
  
  have hE : (q : ℤ) ∣ (t : ℤ) * (zb - za) - (s : ℤ) * (ze - zc) := by
    rw [hsz, htz, hza, hzb, hzc, hze, emod_eq_sub, emod_eq_sub, emod_eq_sub, emod_eq_sub]
    exact ⟨((b : ℤ) - a) * ((U + e * D) / q - (U + c * D) / q)
        - ((e : ℤ) - c) * ((U + b * D) / q - (U + a * D) / q), by ring⟩
  have hEabs : |(t : ℤ) * (zb - za) - (s : ℤ) * (ze - zc)| < q := by
    have hsHz : (s : ℤ) ≤ H := by exact_mod_cast hsH
    have htHz : (t : ℤ) ≤ H := by exact_mod_cast htH
    have e1 : |(t : ℤ) * (zb - za)| ≤ H * |zb - za| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right htHz (abs_nonneg _)
    have e2 : |(s : ℤ) * (ze - zc)| ≤ H * |ze - zc| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hsHz (abs_nonneg _)
    have e3 : |zb - za| = |za - zb| := abs_sub_comm _ _
    have e4 : |ze - zc| = |zc - ze| := abs_sub_comm _ _
    calc _ ≤ |(t : ℤ) * (zb - za)| + |(s : ℤ) * (ze - zc)| := abs_sub _ _
      _ < q := by rw [e3] at e1; rw [e4] at e2; nlinarith [abs_nonneg (za - zb), abs_nonneg (zc - ze)]
  have hE0 := eq_zero_of_dvd_of_abs_lt hE hEabs
  have he_eq : ze = zc + t * h := by
    rw [hb_eq] at hE0
    have hne : (s : ℤ) ≠ 0 := by omega
    have : (s : ℤ) * (ze - zc - t * h) = 0 := by linear_combination -hE0
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · linear_combination h'
  
  have hF : (q : ℤ) ∣ (s : ℤ) * (zc - za - w * h) := by
    have : (s : ℤ) * (zc - za - w * h) = (s : ℤ) * (zc - za) - (w : ℤ) * (zb - za) := by
      rw [hb_eq]; ring
    rw [this, hsz, hwz, hza, hzb, hzc, emod_eq_sub, emod_eq_sub, emod_eq_sub]
    exact ⟨((c : ℤ) - a) * ((U + b * D) / q - (U + a * D) / q)
        - ((b : ℤ) - a) * ((U + c * D) / q - (U + a * D) / q), by ring⟩
  have hF' : (q : ℤ) ∣ zc - za - w * h :=
    (isCoprime_gap hcop hs1 hsH).symm.dvd_of_dvd_mul_left hF
  
  have hbin : 4 * (H : ℤ) * |(s : ℤ) * h| < q := by
    have : (s : ℤ) * h = zb - za := by linear_combination -hh
    rw [this, abs_sub_comm]; exact cab
  have hc_eq : zc = za + w * h := by
    rcases le_total 0 h with hh0 | hh0
    · exact no_wrap_core hH hq hs1 hsH ht1 htH hwH ha0 haq hbq hc0 hcq hh0 hb_eq he_eq hF'
        (by rwa [abs_of_nonneg (mul_nonneg (by positivity) hh0)] at hbin) m1 l2
    · 
      have := no_wrap_core (za := q - 1 - za) (zb := q - 1 - zb) (zc := q - 1 - zc)
        (ze := q - 1 - ze) (h := -h) hH hq hs1 hsH ht1 htH hwH (by omega) (by omega) (by omega)
        (by omega) (by omega) (by linarith) (by rw [hb_eq]; ring) (by rw [he_eq]; ring)
        (by
          have : (q : ℤ) - 1 - zc - (q - 1 - za) - w * -h = -(zc - za - w * h) := by ring
          rw [this]; exact (dvd_neg).mpr hF')
        (by
          have : (s : ℤ) * -h = -((s : ℤ) * h) := by ring
          rw [this]
          have : |(s : ℤ) * h| = -((s : ℤ) * h) := by
            apply abs_of_nonpos; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hh0
          rw [← this]; exact hbin)
        (by
          have e1 : (q : ℤ) - (q - 1 - za) = za + 1 := by ring
          have e2 : (q : ℤ) - (q - 1 - zb) = zb + 1 := by ring
          rw [e1, e2]; exact l1)
        (by
          have e1 : (q : ℤ) - 1 - zc + 1 = q - zc := by ring
          have e2 : (q : ℤ) - 1 - ze + 1 = q - ze := by ring
          rw [e1, e2]; exact m2)
      linear_combination -this
  refine ⟨za - a * h, h, ?_⟩
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · rw [← hza]; ring
  · rw [← hzb, hb_eq, hsz]; ring
  · rw [← hzc, hc_eq, hwz]; ring
  · rw [← hze, he_eq, hc_eq, hwz, htz]; ring

end Units




theorem digits_affine_of_units {q : ℕ} (hq : 0 < q) (S : Finset ℕ) {j₁ j₂ : ℕ}
    (h₁ : j₁ ∈ S) (h₂ : j₂ ∈ S) (hcop : IsCoprime ((j₂ : ℤ) - j₁) (q : ℤ))
    (Pat : (ℕ → ℤ) → Prop) (hPat : ∀ f g : ℕ → ℤ, (∀ j ∈ S, f j = g j) → Pat f → Pat g)
    (unit : ∀ U D : ℤ, Pat (fun j => (U + j * D) % q) →
      ∃ z₀ h : ℤ, ∀ j ∈ S, (U + j * D) % q = z₀ + j * h) :
    ∀ (p : ℕ) (U D : ℤ), (∀ p' ≤ p, Pat (fun j => digit q p' (U + j * D))) →
      ∃ u v : ℤ, ∀ j ∈ S, digit q p (U + j * D) = u + j * v := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  intro p
  induction p with
  | zero =>
    intro U D hpat
    have := hpat 0 le_rfl
    simp only [digit_zero] at this ⊢
    exact unit U D this
  | succ p ih =>
    intro U D hpat
    have h0 := hpat 0 (Nat.zero_le _)
    simp only [digit_zero] at h0
    obtain ⟨z₀, h, hz⟩ := unit U D h0
    
    have hY : ∀ j ∈ S, (U - z₀) + j * (D - h) = q * ((U + j * D) / q) := by
      intro j hj
      have := hz j hj
      rw [emod_eq_sub] at this
      linear_combination this
    have hdvd : (q : ℤ) ∣ ((j₂ : ℤ) - j₁) * (D - h) :=
      ⟨(U + j₂ * D) / q - (U + j₁ * D) / q, by
        linear_combination (hY j₂ h₂) - (hY j₁ h₁)⟩
    obtain ⟨D', hD'⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd
    set U' := (U + j₁ * D) / q - j₁ * D' with hU'
    have hq' : ∀ j ∈ S, (U + j * D) / q = U' + j * D' := by
      intro j hj
      have e1 := hY j hj
      have e2 := hY j₁ h₁
      rw [hD'] at e1 e2
      have : (q : ℤ) * ((U + j * D) / q - (U' + j * D')) = 0 := by
        rw [hU']; linear_combination -e1 + e2
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hqz
      · linear_combination h'
    obtain ⟨u, v, huv⟩ := ih U' D' (by
      intro p' hp'
      refine hPat _ _ ?_ (hpat (p' + 1) (by omega))
      intro j hj
      simp only [digit_succ, hq' j hj])
    refine ⟨u, v, fun j hj => ?_⟩
    rw [digit_succ, hq' j hj]
    exact huv j hj


theorem digits_affine_triple {H q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime q (Nat.factorial H))
    {a b c : ℕ} (hab : a < b) (hbc : b < c) (hcH : c ≤ H) (U D : ℤ) (p : ℕ)
    (hcol : ∀ p' ≤ p, dcolor H q (digit q p' (U + a * D)) = dcolor H q (digit q p' (U + b * D)) ∧
      dcolor H q (digit q p' (U + b * D)) = dcolor H q (digit q p' (U + c * D))) :
    ∃ u v : ℤ, ∀ j ∈ ({a, b, c} : Finset ℕ), digit q p (U + j * D) = u + j * v := by
  refine digits_affine_of_units hq {a, b, c} (j₁ := a) (j₂ := b) (by simp) (by simp) ?_
    (fun f => dcolor H q (f a) = dcolor H q (f b) ∧ dcolor H q (f b) = dcolor H q (f c)) ?_ ?_
    p U D hcol
  · have := isCoprime_gap (g := b - a) hcop (by omega) (by omega)
    rwa [Nat.cast_sub hab.le] at this
  · intro f g hfg hf
    rw [← hfg a (by simp), ← hfg b (by simp), ← hfg c (by simp)]
    exact hf
  · intro U D hpat
    exact units_affine_triple hq hab hbc hcH U D hpat.1 hpat.2


theorem digits_affine_pairs {H q : ℕ} (hH : 1 ≤ H) (hq : 0 < q)
    (hcop : Nat.Coprime q (Nat.factorial H))
    {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a < c) (hbc : b ≠ c) (hbe : b ≠ e)
    (hbH : b ≤ H) (heH : e ≤ H) (U D : ℤ) (p : ℕ)
    (hcol : ∀ p' ≤ p, dcolor H q (digit q p' (U + a * D)) = dcolor H q (digit q p' (U + b * D)) ∧
      dcolor H q (digit q p' (U + c * D)) = dcolor H q (digit q p' (U + e * D))) :
    ∃ u v : ℤ, ∀ j ∈ ({a, b, c, e} : Finset ℕ), digit q p (U + j * D) = u + j * v := by
  refine digits_affine_of_units hq {a, b, c, e} (j₁ := a) (j₂ := b) (by simp) (by simp) ?_
    (fun f => dcolor H q (f a) = dcolor H q (f b) ∧ dcolor H q (f c) = dcolor H q (f e)) ?_ ?_
    p U D hcol
  · have := isCoprime_gap (g := b - a) hcop (by omega) (by omega)
    rwa [Nat.cast_sub hab.le] at this
  · intro f g hfg hf
    rw [← hfg a (by simp), ← hfg b (by simp), ← hfg c (by simp), ← hfg e (by simp)]
    exact hf
  · intro U D hpat
    exact units_affine_pairs hH hq hcop hab hce hac hbc hbe hbH heH U D hpat.1 hpat.2

end RuzsaUniform.Coloring

namespace RuzsaUniform.Coloring

open Finset

section Lists

variable {m l : ℕ}


def Inside (w : Fin l → Fin m) (S : Finset (Fin m)) : Prop := ∀ c, w c ∈ S


def Outside (w : Fin l → Fin m) (S : Finset (Fin m)) : Prop := ∀ c, w c ∉ S

instance (w : Fin l → Fin m) (S : Finset (Fin m)) : Decidable (Inside w S) := by
  unfold Inside; infer_instance

instance (w : Fin l → Fin m) (S : Finset (Fin m)) : Decidable (Outside w S) := by
  unfold Outside; infer_instance

lemma card_inside (S : Finset (Fin m)) :
    #(univ.filter fun w : Fin l → Fin m => Inside w S) = #S ^ l := by
  have : (univ.filter fun w : Fin l → Fin m => Inside w S) = Fintype.piFinset fun _ => S := by
    ext w; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]; rfl
  rw [this, Fintype.card_piFinset_const]

lemma card_outside (S : Finset (Fin m)) :
    #(univ.filter fun w : Fin l → Fin m => Outside w S) = (m - #S) ^ l := by
  have : (univ.filter fun w : Fin l → Fin m => Outside w S) =
      Fintype.piFinset fun _ => Sᶜ := by
    ext w; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]; rfl
  rw [this, Fintype.card_piFinset_const, card_compl, Fintype.card_fin]


lemma sum_ite_one {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℝ) else 0) = #(univ.filter p) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]


lemma card_inside_on {MR : ℕ} (X : Finset (Fin m)) (S : Finset (Fin MR)) :
    #(univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) =
      (#X ^ l) ^ #S * (m ^ l) ^ (MR - #S) := by
  classical
  have : (univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) =
      Fintype.piFinset fun j =>
        if j ∈ S then univ.filter (fun w : Fin l → Fin m => Inside w X) else univ := by
    ext b
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      split_ifs with hj
      · simpa using h j hj
      · simp
    · intro h j hj
      have := h j
      rw [ite_eq_left hj] at this
      simpa using this
  rw [this, Fintype.card_piFinset]
  simp only [apply_ite Finset.card]
  rw [Finset.prod_ite]
  simp only [card_inside, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const]
  congr 2
  · simp
  · rw [Finset.filter_not, Finset.card_sdiff_of_subset (by simp)]
    simp


lemma card_many_inside {MR : ℕ} (X : Finset (Fin m)) (t : ℕ) :
    #(univ.filter fun b : Fin MR → Fin l → Fin m =>
        t ≤ #(univ.filter fun j => Inside (b j) X)) ≤
      MR.choose t * ((#X ^ l) ^ t * (m ^ l) ^ (MR - t)) := by
  classical
  calc _ ≤ #((powersetCard t (univ : Finset (Fin MR))).biUnion fun S =>
        univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) := by
        apply card_le_card
        intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb
        obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hb
        simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
        refine ⟨S, ⟨subset_univ _, hcard⟩, fun j hj => ?_⟩
        have := hS hj
        simpa using this
    _ ≤ ∑ S ∈ powersetCard t (univ : Finset (Fin MR)),
        #(univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) :=
        card_biUnion_le
    _ = ∑ S ∈ powersetCard t (univ : Finset (Fin MR)), (#X ^ l) ^ t * (m ^ l) ^ (MR - t) := by
        apply sum_congr rfl
        intro S hS
        rw [mem_powersetCard] at hS
        rw [card_inside_on, hS.2]
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

end Lists

section Rules

variable {m l : ℕ}


def GoodL {ML MR : ℕ} (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m)
    (o : Fin ML → Fin MR → Bool) (X : Finset (Fin m)) (i : Fin ML) : Prop :=
  Outside (a i) X ∧ ∀ j, Inside (b j) X → o i j = true

instance {ML MR : ℕ} (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m)
    (o : Fin ML → Fin MR → Bool) (X : Finset (Fin m)) (i : Fin ML) :
    Decidable (GoodL a b o X i) := by unfold GoodL; infer_instance


lemma ite_inst {p : Prop} (i₁ i₂ : Decidable p) (a b : ℝ) :
    @ite ℝ p i₁ a b = @ite ℝ p i₂ a b := by
  rw [Subsingleton.elim i₁ i₂]


lemma sum_pi_boole {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (Q : ι → κ → Prop)
    [∀ i x, Decidable (Q i x)] :
    (∑ r : ι → κ, if ∀ i, Q i (r i) then (1 : ℝ) else 0) =
      ∏ i, ∑ x : κ, if Q i x then (1 : ℝ) else 0 := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro r _
  rw [Fintype.prod_boole]

lemma sum_bool_imp (P : Prop) [Decidable P] :
    (∑ x : Bool, if (P → x = true) then (1 : ℝ) else 0) = if P then 1 else 2 := by
  by_cases hP : P <;> simp [hP]


lemma sum_rows {MR : ℕ} (P : Fin MR → Prop) [DecidablePred P] :
    (∑ r : Fin MR → Bool, if ∀ j, P j → r j = true then (1 : ℝ) else 0) =
      2 ^ #(univ.filter fun j => ¬ P j) := by
  have h := sum_pi_boole (fun j (x : Bool) => P j → x = true)
  simp only [sum_bool_imp] at h
  rw [Finset.prod_ite] at h
  simp only [prod_const_one, prod_const, one_mul] at h
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h
  exact ite_inst _ _ _ _


lemma sum_one_left {MR : ℕ} (b : Fin MR → Fin l → Fin m) (X : Finset (Fin m)) :
    (∑ w : Fin l → Fin m, ∑ r : Fin MR → Bool,
      if ¬ (Outside w X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0) =
      (m : ℝ) ^ l * 2 ^ MR -
        ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X) := by
  have h1 : ∀ w : Fin l → Fin m, ∀ r : Fin MR → Bool,
      (if ¬ (Outside w X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0) =
      1 - (if Outside w X then (1 : ℝ) else 0) *
        (if ∀ j, Inside (b j) X → r j = true then (1 : ℝ) else 0) := by
    intro w r
    rw [ite_zero_mul_ite_zero, one_mul]
    split_ifs <;> simp_all
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const, nsmul_eq_mul,
    mul_one]
  rw [← Finset.sum_mul_sum, sum_ite_one, card_outside, sum_rows]
  push_cast
  ring


lemma sum_no_good {ML MR : ℕ} (b : Fin MR → Fin l → Fin m) (X : Finset (Fin m)) :
    (∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool,
      if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) =
      ((m : ℝ) ^ l * 2 ^ MR -
        ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X)) ^ ML := by
  rw [← sum_one_left b X]
  have h1 : ∀ a : Fin ML → Fin l → Fin m,
      (∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) =
      ∏ i, ∑ r : Fin MR → Bool,
        if ¬ (Outside (a i) X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0 := by
    intro a
    refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) (sum_pi_boole (fun i (r : Fin MR → Bool) =>
      ¬ (Outside (a i) X ∧ ∀ j, Inside (b j) X → r j = true)))
    exact ite_inst _ _ _ _
  simp only [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin ML) (w : Fin l → Fin m) => ∑ r : Fin MR → Bool,
        if ¬ (Outside w X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0)]
  simp


lemma one_left_le {MR t : ℕ} (hm : 0 < m) (ht : 1 ≤ t) (b : Fin MR → Fin l → Fin m)
    (X : Finset (Fin m)) (hb : #(univ.filter fun j => Inside (b j) X) < t) :
    (m : ℝ) ^ l * 2 ^ MR -
        ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X) ≤
      (m : ℝ) ^ l * 2 ^ MR * (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin MR))) (fun j => Inside (b j) X)
  rw [card_univ, Fintype.card_fin] at hsplit
  set A := #(univ.filter fun j => Inside (b j) X)
  set B := #(univ.filter fun j => ¬ Inside (b j) X)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (2 : ℝ) ^ MR = 2 ^ B * 2 ^ A := by rw [← pow_add, ← hsplit, add_comm]
  have h3 : (2 : ℝ) ^ A ≤ 2 ^ (t - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l = ((m - #X : ℕ) : ℝ) ^ l := by
    rw [div_pow, div_mul_cancel₀]; positivity
  have h5 : (0 : ℝ) ≤ ((m - #X : ℕ) : ℝ) ^ l * 2 ^ B := by positivity
  have h6 : ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) * ((m : ℝ) ^ l * 2 ^ MR) ≤
      ((m - #X : ℕ) : ℝ) ^ l * 2 ^ B := by
    rw [h2, ← h4]
    have : (0 : ℝ) < 2 ^ (t - 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ this]
    have h7 : (0 : ℝ) ≤ ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l * 2 ^ B := by positivity
    calc ((m - #X : ℕ) / (m : ℝ)) ^ l * ((m : ℝ) ^ l * (2 ^ B * 2 ^ A))
        = ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l * 2 ^ B * 2 ^ A := by ring
      _ ≤ ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l * 2 ^ B * 2 ^ (t - 1) :=
        mul_le_mul_of_nonneg_left h3 h7
  nlinarith

lemma rho_le_one (hm : 0 < m) (t : ℕ) (X : Finset (Fin m)) :
    ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) ≤ 1 := by
  have hX : #X ≤ m := by
    calc #X ≤ #(univ : Finset (Fin m)) := card_le_univ X
      _ = m := by simp
  have h1 : ((m - #X : ℕ) / (m : ℝ)) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast Nat.sub_le m #X
  have h2 : ((m - #X : ℕ) / (m : ℝ)) ^ l ≤ 1 := pow_le_one₀ (by positivity) h1
  have h3 : (1 : ℝ) ≤ 2 ^ (t - 1) := one_le_pow₀ (by norm_num)
  calc _ ≤ ((m - #X : ℕ) / (m : ℝ)) ^ l := div_le_self (by positivity) h3
    _ ≤ 1 := h2


lemma sum_badL_le {ML MR t : ℕ} (hm : 0 < m) (ht : 1 ≤ t) (X : Finset (Fin m)) :
    (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
      ∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤
      ((m : ℝ) ^ l) ^ ML * ((m : ℝ) ^ l) ^ MR * ((2 : ℝ) ^ MR) ^ ML *
        ((MR.choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) +
          (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ ML) := by
  set ρ := ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) with hρ
  have hρ1 : 0 ≤ 1 - ρ := by have := rho_le_one (l := l) hm t X; rw [hρ]; linarith
  set C := ((m : ℝ) ^ l) ^ ML * ((2 : ℝ) ^ MR) ^ ML with hC
  set Dd := ((m : ℝ) ^ l * 2 ^ MR * (1 - ρ)) ^ ML with hDd'
  have hDd : 0 ≤ Dd := by positivity
  rw [Finset.sum_comm]
  have hb : ∀ b : Fin MR → Fin l → Fin m,
      (∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool,
        if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤
      (if t ≤ #(univ.filter fun j => Inside (b j) X) then (1 : ℝ) else 0) * C + Dd := by
    intro b
    split_ifs with hbig
    · have : (∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool,
          if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤
          ∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro o _
        split_ifs <;> norm_num
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Fintype.card_bool, Finset.prod_const, nsmul_eq_mul, mul_one] at this
      calc _ ≤ _ := this
        _ = 1 * C + 0 := by rw [hC]; push_cast; ring
        _ ≤ 1 * C + Dd := by linarith
    · rw [sum_no_good b X]
      have := one_left_le (MR := MR) hm ht b X (by omega)
      have h0 : (0 : ℝ) ≤ (m : ℝ) ^ l * 2 ^ MR -
          ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X) := by
        rw [← sum_one_left b X]
        apply Finset.sum_nonneg; intro w _
        apply Finset.sum_nonneg; intro r _
        split_ifs <;> norm_num
      calc _ ≤ Dd := pow_le_pow_left₀ h0 this ML
        _ = 0 * C + Dd := by ring
  calc _ ≤ ∑ b : Fin MR → Fin l → Fin m,
        ((if t ≤ #(univ.filter fun j => Inside (b j) X) then (1 : ℝ) else 0) * C + Dd) :=
        Finset.sum_le_sum fun b _ => hb b
    _ = #(univ.filter fun b : Fin MR → Fin l → Fin m =>
          t ≤ #(univ.filter fun j => Inside (b j) X)) * C +
          ((m : ℝ) ^ l) ^ MR * Dd := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_ite_one]
        simp [Finset.card_univ, Fintype.card_pi]
    _ ≤ (MR.choose t * ((#X ^ l) ^ t * (m ^ l) ^ (MR - t)) : ℕ) * C +
          ((m : ℝ) ^ l) ^ MR * Dd := by
        gcongr
        exact_mod_cast card_many_inside X t
    _ = _ := by
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        have hsecond : ((m : ℝ) ^ l) ^ MR * Dd = ((m : ℝ) ^ l) ^ ML * ((m : ℝ) ^ l) ^ MR *
            ((2 : ℝ) ^ MR) ^ ML * (1 - ρ) ^ ML := by
          rw [hDd', mul_pow, mul_pow]; ring
        rcases Nat.lt_or_ge MR t with hlt | hle
        · rw [Nat.choose_eq_zero_of_lt hlt, hsecond]
          push_cast
          ring
        · have e1 : ((m : ℝ) ^ l) ^ MR = ((m : ℝ) ^ l) ^ (MR - t) * ((m : ℝ) ^ l) ^ t := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          have e2 : ((#X : ℝ) / m) ^ (l * t) * ((m : ℝ) ^ l) ^ t = ((#X : ℝ) ^ l) ^ t := by
            rw [pow_mul, ← mul_pow, ← mul_pow, div_mul_cancel₀ _ (by positivity)]
          have key : ((#X : ℝ) ^ l) ^ t * ((m : ℝ) ^ l) ^ (MR - t) =
              ((m : ℝ) ^ l) ^ MR * ((#X : ℝ) / m) ^ (l * t) := by
            rw [e1, ← e2]; ring
          rw [hsecond]
          push_cast
          rw [key, hC]
          ring

lemma sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] (S : Finset δ)
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ x ∈ S, F a b c x) = ∑ x ∈ S, ∑ a, ∑ b, ∑ c, F a b c x := by
  calc _ = ∑ a, ∑ b, ∑ x ∈ S, ∑ c, F a b c x := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          exact Finset.sum_comm
    _ = ∑ a, ∑ x ∈ S, ∑ b, ∑ c, F a b c x := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = _ := Finset.sum_comm


theorem exists_good_outcome {ML MR t x₀ y₀ : ℕ} (hm : 0 < m) (ht : 1 ≤ t) {εL εR : ℝ}
    (hεL0 : 0 ≤ εL) (hεR0 : 0 ≤ εR)
    (hL : ∀ X : Finset (Fin m), #X ≤ x₀ →
      (MR.choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) +
        (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ ML ≤ εL)
    (hR : ∀ Y : Finset (Fin m), #Y ≤ y₀ →
      (ML.choose t : ℝ) * ((#Y : ℝ) / m) ^ (l * t) +
        (1 - ((m - #Y : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ MR ≤ εR)
    (hε : 2 ^ m * (εL + εR) < 1) :
    ∃ (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m) (o : Fin ML → Fin MR → Bool),
      (∀ X : Finset (Fin m), #X ≤ x₀ → ∃ i, GoodL a b o X i) ∧
      (∀ Y : Finset (Fin m), #Y ≤ y₀ → ∃ j, GoodL b a (fun j i => !o i j) Y j) := by
  by_contra hcon
  push Not at hcon
  set SX := (univ : Finset (Finset (Fin m))).filter fun X => #X ≤ x₀
  set SY := (univ : Finset (Finset (Fin m))).filter fun Y => #Y ≤ y₀
  set Ω := ((m : ℝ) ^ l) ^ ML * ((m : ℝ) ^ l) ^ MR * ((2 : ℝ) ^ MR) ^ ML with hΩ
  have hΩpos : 0 < Ω := by positivity
  
  let e : (Fin ML → Fin MR → Bool) ≃ (Fin MR → Fin ML → Bool) :=
    { toFun := fun o j i => !o i j
      invFun := fun o' i j => !o' j i
      left_inv := fun o => by funext i j; simp
      right_inv := fun o' => by funext j i; simp }
  
  have hpt : ∀ (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m)
      (o : Fin ML → Fin MR → Bool),
      (1 : ℝ) ≤ (∑ X ∈ SX, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) +
        ∑ Y ∈ SY, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0 := by
    intro a b o
    have hn0 : ∀ (s : Finset (Finset (Fin m))) (P : Finset (Fin m) → Prop) [DecidablePred P],
        0 ≤ ∑ X ∈ s, if P X then (1 : ℝ) else 0 := by
      intro s P _; apply Finset.sum_nonneg; intro X _; split_ifs <;> norm_num
    by_cases hXall : ∀ X : Finset (Fin m), #X ≤ x₀ → ∃ i, GoodL a b o X i
    · obtain ⟨Y, hY, hbad⟩ := hcon a b o hXall
      have h1 : (1 : ℝ) ≤ ∑ Y ∈ SY, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0 := by
        have hmem : Y ∈ SY := by simp [SY, hY]
        have := Finset.single_le_sum
          (f := fun Y => if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0)
          (fun Y _ => by split_ifs <;> norm_num) hmem
        have hb' : ∀ j, ¬ GoodL b a (e o) Y j := hbad
        simpa [hb'] using this
      linarith [hn0 SX (fun X => ∀ i, ¬ GoodL a b o X i)]
    · push Not at hXall
      obtain ⟨X, hX, hbad⟩ := hXall
      have h1 : (1 : ℝ) ≤ ∑ X ∈ SX, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0 := by
        have hmem : X ∈ SX := by simp [SX, hX]
        have := Finset.single_le_sum (f := fun X => if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0)
          (fun X _ => by split_ifs <;> norm_num) hmem
        simpa [hbad] using this
      linarith [hn0 SY (fun Y => ∀ j, ¬ GoodL b a (e o) Y j)]
  
  have hXsum : ∀ X ∈ SX, (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
      ∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤ Ω * εL := by
    intro X hX
    have hX' : #X ≤ x₀ := by simpa [SX] using hX
    calc _ ≤ _ := sum_badL_le (ML := ML) (MR := MR) hm ht X
      _ ≤ Ω * εL := by rw [hΩ]; gcongr; exact hL X hX'
  
  have hYsum : ∀ Y ∈ SY, (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
      ∑ o : Fin ML → Fin MR → Bool, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0) ≤
      Ω * εR := by
    intro Y hY
    have hY' : #Y ≤ y₀ := by simpa [SY] using hY
    have hre : (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
        ∑ o : Fin ML → Fin MR → Bool, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0) =
        ∑ b : Fin MR → Fin l → Fin m, ∑ a : Fin ML → Fin l → Fin m,
          ∑ o' : Fin MR → Fin ML → Bool, if ∀ j, ¬ GoodL b a o' Y j then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a _
      exact Equiv.sum_comp e (fun o' => if ∀ j, ¬ GoodL b a o' Y j then (1 : ℝ) else 0)
    rw [hre]
    calc _ ≤ _ := sum_badL_le (ML := MR) (MR := ML) hm ht Y
      _ = Ω * ((ML.choose t : ℝ) * ((#Y : ℝ) / m) ^ (l * t) +
            (1 - ((m - #Y : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ MR) := by
          rw [hΩ]; ring
      _ ≤ Ω * εR := by gcongr; exact hR Y hY'
  
  have hcardS : ∀ (P : Finset (Fin m) → Prop) [DecidablePred P],
      (#((univ : Finset (Finset (Fin m))).filter P) : ℝ) ≤ 2 ^ m := by
    intro P _
    have := card_le_univ ((univ : Finset (Finset (Fin m))).filter P)
    simp only [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  have htot : Ω ≤ Ω * (2 ^ m * (εL + εR)) := by
    calc Ω = ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
          ∑ o : Fin ML → Fin MR → Bool, (1 : ℝ) := by
          simp [hΩ, Finset.card_univ, Fintype.card_pi]
          ring
      _ ≤ ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
          ∑ o : Fin ML → Fin MR → Bool,
            ((∑ X ∈ SX, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) +
              ∑ Y ∈ SY, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro b _
          apply Finset.sum_le_sum; intro o _
          exact hpt a b o
      _ = (∑ X ∈ SX, ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
            ∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) +
          ∑ Y ∈ SY, ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
            ∑ o : Fin ML → Fin MR → Bool, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0 := by
          simp only [Finset.sum_add_distrib]
          rw [sum_comm4, sum_comm4]
      _ ≤ (∑ X ∈ SX, Ω * εL) + ∑ Y ∈ SY, Ω * εR := by
          gcongr with X hX Y hY
          · exact hXsum X hX
          · exact hYsum Y hY
      _ = #SX * (Ω * εL) + #SY * (Ω * εR) := by simp
      _ ≤ 2 ^ m * (Ω * εL) + 2 ^ m * (Ω * εR) := by
          gcongr
          · exact hcardS _
          · exact hcardS _
      _ = Ω * (2 ^ m * (εL + εR)) := by ring
  have : Ω * (2 ^ m * (εL + εR)) < Ω := by
    calc Ω * (2 ^ m * (εL + εR)) < Ω * 1 := mul_lt_mul_of_pos_left hε hΩpos
      _ = Ω := mul_one Ω
  linarith


theorem exists_rule_of_eps {t x₀ y₀ ML MR : ℕ} (hm : 0 < m) (ht : 1 ≤ t) {εL εR : ℝ}
    (hεL0 : 0 ≤ εL) (hεR0 : 0 ≤ εR)
    (hL : ∀ X : Finset (Fin m), #X ≤ x₀ →
      (MR.choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) +
        (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ ML ≤ εL)
    (hR : ∀ Y : Finset (Fin m), #Y ≤ y₀ →
      (ML.choose t : ℝ) * ((#Y : ℝ) / m) ^ (l * t) +
        (1 - ((m - #Y : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ MR ≤ εR)
    (hε : 2 ^ m * (εL + εR) < 1) :
    ∃ L R : Finset (Fin m) → Finset (Fin m),
      (∀ X, #(L X) ≤ l) ∧ (∀ Y, #(R Y) ≤ l) ∧
      (∀ X, #X ≤ x₀ → Disjoint (L X) X) ∧ (∀ Y, #Y ≤ y₀ → Disjoint (R Y) Y) ∧
      (∀ X Y, #X ≤ x₀ → #Y ≤ y₀ → ¬ (L X ⊆ Y ∧ R Y ⊆ X)) := by
  classical
  obtain ⟨a, b, o, hX, hY⟩ :=
    exists_good_outcome (ML := ML) (MR := MR) hm ht hεL0 hεR0 hL hR hε
  let L : Finset (Fin m) → Finset (Fin m) := fun X =>
    if h : ∃ i, GoodL a b o X i then univ.image (a (Classical.choose h)) else ∅
  let R : Finset (Fin m) → Finset (Fin m) := fun Y =>
    if h : ∃ j, GoodL b a (fun j i => !o i j) Y j then univ.image (b (Classical.choose h))
    else ∅
  refine ⟨L, R, ?_, ?_, ?_, ?_, ?_⟩
  · intro X; simp only [L]; split_ifs
    · exact (card_image_le).trans (by simp)
    · simp
  · intro Y; simp only [R]; split_ifs
    · exact (card_image_le).trans (by simp)
    · simp
  · intro X hXs
    have h := hX X hXs
    simp only [L, dite_eq_left h]
    rw [Finset.disjoint_left]
    intro z hz hzX
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz
    exact (Classical.choose_spec h).1 c hzX
  · intro Y hYs
    have h := hY Y hYs
    simp only [R, dite_eq_left h]
    rw [Finset.disjoint_left]
    intro z hz hzY
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz
    exact (Classical.choose_spec h).1 c hzY
  · intro X Y hXs hYs ⟨hLY, hRX⟩
    have hx := hX X hXs
    have hy := hY Y hYs
    simp only [L, R, dite_eq_left hx, dite_eq_left hy] at hLY hRX
    set i := Classical.choose hx
    set j := Classical.choose hy
    have hi := Classical.choose_spec hx
    have hj := Classical.choose_spec hy
    have hin1 : Inside (a i) Y := fun c => hLY (Finset.mem_image_of_mem _ (mem_univ c))
    have hin2 : Inside (b j) X := fun c => hRX (Finset.mem_image_of_mem _ (mem_univ c))
    have e1 := hi.2 j hin2
    have e2 := hj.2 i hin1
    simp only [Bool.not_eq_true'] at e2
    exact absurd (e1.symm.trans e2) (by simp)



lemma one_sub_pow_le_exp {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(x * n)) := by
  have h : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ (by linarith) h n
    _ = Real.exp (-(x * n)) := by rw [← Real.exp_nat_mul]; ring_nf


def sampleSize (m l t z : ℕ) : ℕ := 2 ^ t * m * (m ^ l / (m - z) ^ l + 1)

lemma sampleSize_ge {m l t z : ℕ} (hz : z < m) :
    (2 ^ t * m : ℝ) * ((m : ℝ) / (m - z : ℕ)) ^ l ≤ sampleSize m l t z := by
  unfold sampleSize
  have hpos : (0 : ℝ) < ((m - z : ℕ) : ℝ) ^ l := by
    have : 0 < m - z := by omega
    exact pow_pos (by exact_mod_cast this) l
  push_cast
  rw [div_pow]
  gcongr
  have := Nat.lt_div_mul_add (a := m ^ l) (b := (m - z) ^ l) (pow_pos (by omega) l)
  rw [div_le_iff₀ hpos]
  have h2 : ((m ^ l : ℕ) : ℝ) < ((m ^ l / (m - z) ^ l : ℕ) : ℝ) * ((m - z) ^ l : ℕ) +
      ((m - z) ^ l : ℕ) := by exact_mod_cast this
  push_cast at h2
  nlinarith

lemma sampleSize_le {m l t z : ℕ} (hz : z < m) :
    (sampleSize m l t z : ℝ) ≤ 2 * (2 ^ t * m) * ((m : ℝ) / (m - z : ℕ)) ^ l := by
  unfold sampleSize
  have hpos : 0 < (m - z) ^ l := by
    have : 0 < m - z := by omega
    positivity
  have hge : 1 ≤ m ^ l / (m - z) ^ l :=
    (Nat.one_le_div_iff hpos).mpr (Nat.pow_le_pow_left (Nat.sub_le m z) l)
  have hdiv : ((m ^ l / (m - z) ^ l : ℕ) : ℝ) ≤ ((m : ℝ) / (m - z : ℕ)) ^ l := by
    rw [div_pow]
    have := Nat.cast_div_le (α := ℝ) (m := m ^ l) (n := (m - z) ^ l)
    push_cast at this
    exact this
  have h1 : ((m ^ l / (m - z) ^ l : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) / (m - z : ℕ)) ^ l := by
    have : (1 : ℝ) ≤ ((m ^ l / (m - z) ^ l : ℕ) : ℝ) := by exact_mod_cast hge
    linarith
  push_cast
  have h0 : (0 : ℝ) ≤ 2 ^ t * m := by positivity
  calc (2 : ℝ) ^ t * m * (((m ^ l / (m - z) ^ l : ℕ) : ℝ) + 1) ≤
      2 ^ t * m * (2 * ((m : ℝ) / (m - z : ℕ)) ^ l) := by
        gcongr
    _ = _ := by ring


lemma side_bound {t x₀ y₀ D : ℕ} (hm : 0 < m) (ht : 1 ≤ t) (hD : 1 ≤ D)
    (hxy : x₀ + y₀ + D ≤ m)
    (hkey : ((2 : ℝ) ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m))) ^ t ≤
      Real.exp (-(2 * m : ℝ)))
    (X : Finset (Fin m)) (hX : #X ≤ x₀) :
    ((sampleSize m l t y₀).choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) +
      (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ (sampleSize m l t x₀) ≤
      2 * Real.exp (-(2 * m : ℝ)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : y₀ < m := by omega
  have hx : x₀ < m := by omega
  have hmy : (0 : ℝ) < ((m - y₀ : ℕ) : ℝ) := by
    have : 0 < m - y₀ := by omega
    exact_mod_cast this
  
  have hratio : (x₀ : ℝ) / (m - y₀ : ℕ) ≤ 1 - (D : ℝ) / m := by
    rw [div_le_iff₀ hmy]
    have e : ((m - y₀ : ℕ) : ℝ) = (m : ℝ) - y₀ := by rw [Nat.cast_sub hy.le]
    rw [e]
    have hxyR : (x₀ : ℝ) + y₀ + D ≤ m := by exact_mod_cast hxy
    have : (D : ℝ) / m * ((m : ℝ) - y₀) ≤ D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmR]
      have : (0 : ℝ) ≤ y₀ := by positivity
      nlinarith
    nlinarith
  have hD1 : (D : ℝ) / m ≤ 1 := by
    rw [div_le_one hmR]; exact_mod_cast (show D ≤ m by omega)
  have hfirst : ((sampleSize m l t y₀).choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) ≤
      Real.exp (-(2 * m : ℝ)) := by
    have hc : ((sampleSize m l t y₀).choose t : ℝ) ≤ (sampleSize m l t y₀ : ℝ) ^ t := by
      exact_mod_cast Nat.choose_le_pow _ _
    have hXm : ((#X : ℝ) / m) ^ l ≤ ((x₀ : ℝ) / m) ^ l := by
      gcongr
    have hbase : (sampleSize m l t y₀ : ℝ) * ((#X : ℝ) / m) ^ l ≤
        2 ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m)) := by
      calc (sampleSize m l t y₀ : ℝ) * ((#X : ℝ) / m) ^ l
          ≤ (2 * (2 ^ t * m) * ((m : ℝ) / (m - y₀ : ℕ)) ^ l) * ((x₀ : ℝ) / m) ^ l := by
            gcongr
            exact sampleSize_le hy
        _ = 2 ^ (t + 1) * m * ((x₀ : ℝ) / (m - y₀ : ℕ)) ^ l := by
            have : (m : ℝ) / (m - y₀ : ℕ) * ((x₀ : ℝ) / m) = (x₀ : ℝ) / (m - y₀ : ℕ) := by
              field_simp
            rw [← this, mul_pow]; ring
        _ ≤ 2 ^ (t + 1) * m * (1 - (D : ℝ) / m) ^ l := by
            gcongr
        _ ≤ 2 ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m)) := by
            gcongr
            have := one_sub_pow_le_exp (x := (D : ℝ) / m) (by positivity) hD1 l
            calc _ ≤ _ := this
              _ = _ := by congr 1; ring
    calc ((sampleSize m l t y₀).choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t)
        ≤ (sampleSize m l t y₀ : ℝ) ^ t * (((#X : ℝ) / m) ^ l) ^ t := by
          rw [← pow_mul]; gcongr
      _ = ((sampleSize m l t y₀ : ℝ) * ((#X : ℝ) / m) ^ l) ^ t := by rw [mul_pow]
      _ ≤ (2 ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m))) ^ t := by gcongr
      _ ≤ _ := hkey
  
  have hsecond : (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ (sampleSize m l t x₀) ≤
      Real.exp (-(2 * m : ℝ)) := by
    have hρ1 := rho_le_one (l := l) hm t X
    have hmono : ((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) ≤
        ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) := by
      gcongr
    calc _ ≤ (1 - ((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ (sampleSize m l t x₀) := by
          apply pow_le_pow_left₀ (by linarith) (by linarith)
      _ ≤ Real.exp (-(((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) * sampleSize m l t x₀)) :=
          one_sub_pow_le_exp (by positivity) (le_trans hmono hρ1) _
      _ ≤ Real.exp (-(2 * m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hge := sampleSize_ge (l := l) (t := t) hx
          have hmx : (0 : ℝ) < ((m - x₀ : ℕ) : ℝ) := by
            have : 0 < m - x₀ := by omega
            exact_mod_cast this
          have hprod : ((m - x₀ : ℕ) / (m : ℝ)) ^ l * ((m : ℝ) / (m - x₀ : ℕ)) ^ l = 1 := by
            rw [← mul_pow, div_mul_div_comm, mul_comm, div_self (by positivity), one_pow]
          have h2t : (2 : ℝ) ^ t = 2 * 2 ^ (t - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hpos2 : (0 : ℝ) < 2 ^ (t - 1) := by positivity
          have : 2 * (m : ℝ) ≤ ((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) *
              sampleSize m l t x₀ := by
            calc 2 * (m : ℝ) = ((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) *
                ((2 ^ t * m : ℝ) * ((m : ℝ) / (m - x₀ : ℕ)) ^ l) := by
                  have e : ((m - x₀ : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) *
                      ((2 ^ t * m : ℝ) * ((m : ℝ) / (m - x₀ : ℕ)) ^ l) =
                      (((m - x₀ : ℕ) / (m : ℝ)) ^ l * ((m : ℝ) / (m - x₀ : ℕ)) ^ l) *
                        (2 ^ t / 2 ^ (t - 1)) * m := by ring
                  rw [e, hprod, h2t, mul_div_cancel_right₀ _ hpos2.ne']; ring
              _ ≤ _ := by gcongr
          linarith
  linarith

end Rules

section Final


theorem exists_rule {m l t D x₀ y₀ : ℕ} (hm : 3 ≤ m) (ht : 1 ≤ t) (hD : 1 ≤ D)
    (hxy : x₀ + y₀ + D ≤ m)
    (hkey : ((2 : ℝ) ^ (t + 1) * m * Real.exp (-((D : ℝ) * l / m))) ^ t ≤
      Real.exp (-(2 * m : ℝ))) :
    ∃ L R : Finset (Fin m) → Finset (Fin m),
      (∀ X, #(L X) ≤ l) ∧ (∀ Y, #(R Y) ≤ l) ∧
      (∀ X, #X ≤ x₀ → Disjoint (L X) X) ∧ (∀ Y, #Y ≤ y₀ → Disjoint (R Y) Y) ∧
      (∀ X Y, #X ≤ x₀ → #Y ≤ y₀ → ¬ (L X ⊆ Y ∧ R Y ⊆ X)) := by
  have hm0 : 0 < m := by omega
  have hxy' : y₀ + x₀ + D ≤ m := by omega
  refine exists_rule_of_eps (ML := sampleSize m l t x₀) (MR := sampleSize m l t y₀) hm0 ht
    (εL := 2 * Real.exp (-(2 * m : ℝ))) (εR := 2 * Real.exp (-(2 * m : ℝ)))
    (by positivity) (by positivity)
    (fun X hX => side_bound hm0 ht hD hxy hkey X hX)
    (fun Y hY => side_bound hm0 ht hD hxy' hkey Y hY) ?_
  
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : (2 : ℝ) ^ m * Real.exp (-(2 * m : ℝ)) ≤ (1 / 2) ^ m := by
    have : Real.exp (-(2 * m : ℝ)) = (Real.exp (-2)) ^ m := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [this, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
    rw [this]
    have h4 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have h2 : ((1 : ℝ) / 2) ^ m ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  nlinarith


lemma key_k {k : ℕ} (hk : 2 ≤ k) :
    ((2 : ℝ) ^ (k ^ 15 + 1) * ((k ^ 30 : ℕ) : ℝ) *
      Real.exp (-(((k ^ 25 : ℕ) : ℝ) * ((5 * k ^ 20 : ℕ) : ℝ) / ((k ^ 30 : ℕ) : ℝ)))) ^ (k ^ 15) ≤
      Real.exp (-(2 * ((k ^ 30 : ℕ) : ℝ))) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set t : ℕ := k ^ 15 with ht
  have hDl : ((k ^ 25 : ℕ) : ℝ) * ((5 * k ^ 20 : ℕ) : ℝ) / ((k ^ 30 : ℕ) : ℝ) = 5 * t := by
    rw [ht]; push_cast
    field_simp
  rw [hDl]
  
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (2 : ℝ) ^ (t + 1) ≤ Real.exp (t + 1) := by
    calc (2 : ℝ) ^ (t + 1) ≤ Real.exp 1 ^ (t + 1) := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp (t + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hkexp : (k : ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
  have hnat : 30 * k + 1 ≤ 2 * t := by
    have : 2 ^ 14 ≤ k ^ 14 := Nat.pow_le_pow_left hk 14
    have : t = k * k ^ 14 := by rw [ht]; ring
    nlinarith
  have hnatR : (30 * k : ℝ) + 1 ≤ 2 * t := by exact_mod_cast hnat
  have h3 : ((k ^ 30 : ℕ) : ℝ) ≤ Real.exp (2 * t - 1) := by
    calc ((k ^ 30 : ℕ) : ℝ) = (k : ℝ) ^ 30 := by push_cast; ring
      _ ≤ Real.exp k ^ 30 := pow_le_pow_left₀ hk0.le hkexp 30
      _ = Real.exp (30 * k) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp (2 * t - 1) := Real.exp_le_exp.mpr (by linarith)
  have hbase : (2 : ℝ) ^ (t + 1) * ((k ^ 30 : ℕ) : ℝ) * Real.exp (-(5 * t)) ≤
      Real.exp (-(2 * t)) := by
    calc (2 : ℝ) ^ (t + 1) * ((k ^ 30 : ℕ) : ℝ) * Real.exp (-(5 * t))
        ≤ Real.exp (t + 1) * Real.exp (2 * t - 1) * Real.exp (-(5 * t)) := by gcongr
      _ = Real.exp (-(2 * t)) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc _ ≤ Real.exp (-(2 * t)) ^ t := pow_le_pow_left₀ (by positivity) hbase t
    _ = Real.exp (-(2 * ((k ^ 30 : ℕ) : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; rw [ht]; push_cast; ring


theorem selection (k : ℕ) (hk : 2 ≤ k) :
    ∃ T : Finset (Fin (k ^ 30)) → Finset (Fin (k ^ 30)),
      (∀ A, #(T A) ≤ 10 * k ^ 25) ∧
      ∀ A B, A ⊆ B → 2 * k ^ 25 ≤ #(B \ A) → ((B \ A) ∩ (T A ∪ T B)).Nonempty := by
  classical
  set m := k ^ 30 with hm
  set D := k ^ 25 with hD
  set l := 5 * k ^ 20 with hl
  have hk5 : 1 ≤ k ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hmD : m = k ^ 5 * D := by rw [hm, hD]; ring
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hm3 : 3 ≤ m := by
    have : 2 ^ 30 ≤ k ^ 30 := Nat.pow_le_pow_left hk 30
    omega
  have hrule : ∀ p : Fin (k ^ 5), ∃ L R : Finset (Fin m) → Finset (Fin m),
      (∀ X, #(L X) ≤ l) ∧ (∀ Y, #(R Y) ≤ l) ∧
      (∀ X, #X ≤ p.1 * D → Disjoint (L X) X) ∧
      (∀ Y, #Y ≤ m - (p.1 + 1) * D → Disjoint (R Y) Y) ∧
      (∀ X Y, #X ≤ p.1 * D → #Y ≤ m - (p.1 + 1) * D → ¬ (L X ⊆ Y ∧ R Y ⊆ X)) := by
    intro p
    have hp : (p.1 + 1) * D ≤ m := by
      rw [hmD]; exact Nat.mul_le_mul_right _ p.2
    exact exists_rule (l := l) (t := k ^ 15) hm3 (Nat.one_le_pow _ _ (by omega)) hD1
      (by rw [Nat.add_mul] at hp ⊢; omega) (key_k hk)
  choose L R hLc hRc hLd hRd hLR using hrule
  refine ⟨fun A => univ.biUnion fun p => L p A ∪ R p Aᶜ, ?_, ?_⟩
  · intro A
    calc #(univ.biUnion fun p => L p A ∪ R p Aᶜ) ≤ ∑ p : Fin (k ^ 5), #(L p A ∪ R p Aᶜ) :=
          card_biUnion_le
      _ ≤ ∑ _p : Fin (k ^ 5), 2 * l := by
          apply sum_le_sum; intro p _
          calc #(L p A ∪ R p Aᶜ) ≤ #(L p A) + #(R p Aᶜ) := card_union_le _ _
            _ ≤ 2 * l := by have := hLc p A; have := hRc p Aᶜ; omega
      _ = 10 * k ^ 25 := by simp [hl]; ring
  · intro A B hAB hgap
    have hsd : #(B \ A) = #B - #A := card_sdiff_of_subset hAB
    have hB : #B ≤ m := by
      calc #B ≤ #(univ : Finset (Fin m)) := card_le_univ B
        _ = m := by simp
    have hAB' : #A + 2 * D ≤ #B := by omega
    set p := (#A + D - 1) / D with hp
    have hdm := Nat.div_add_mod (#A + D - 1) D
    have hmod := Nat.mod_lt (#A + D - 1) (show 0 < D by omega)
    have h1 : p * D + (#A + D - 1) % D = #A + D - 1 := by rw [mul_comm]; exact hdm
    have hpA : #A ≤ p * D := by omega
    have hpA' : p * D ≤ #A + D - 1 := by omega
    have hpk : p < k ^ 5 := by
      by_contra hcon
      push Not at hcon
      have : k ^ 5 * D ≤ p * D := Nat.mul_le_mul_right _ hcon
      omega
    have hBc : #Bᶜ ≤ m - (p + 1) * D := by
      rw [card_compl, Fintype.card_fin]
      rw [Nat.add_mul]
      omega
    have := hLR ⟨p, hpk⟩ A Bᶜ hpA hBc
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply this
    constructor
    · intro z hz
      rw [mem_compl]
      intro hzB
      have hzA : z ∉ A := Finset.disjoint_left.mp (hLd ⟨p, hpk⟩ A hpA) hz
      have : z ∈ (B \ A) ∩ ((univ.biUnion fun p => L p A ∪ R p Aᶜ) ∪
          (univ.biUnion fun p => L p B ∪ R p Bᶜ)) := by
        simp only [mem_inter, mem_sdiff, mem_union, mem_biUnion, mem_univ, true_and]
        exact ⟨⟨hzB, hzA⟩, Or.inl ⟨⟨p, hpk⟩, Or.inl hz⟩⟩
      rw [hne] at this
      simp at this
    · intro z hz
      by_contra hzA
      have hzB : z ∈ B := by
        have := Finset.disjoint_left.mp (hRd ⟨p, hpk⟩ Bᶜ hBc) hz
        simpa using this
      have : z ∈ (B \ A) ∩ ((univ.biUnion fun p => L p A ∪ R p Aᶜ) ∪
          (univ.biUnion fun p => L p B ∪ R p Bᶜ)) := by
        simp only [mem_inter, mem_sdiff, mem_union, mem_biUnion, mem_univ, true_and]
        exact ⟨⟨hzB, hzA⟩, Or.inr ⟨⟨p, hpk⟩, Or.inr hz⟩⟩
      rw [hne] at this
      simp at this

end Final

end RuzsaUniform.Coloring

noncomputable section
namespace RuzsaUniform.Blocks
open Finset

variable {m r : ℕ} {D : Type*} [Fintype D] [Nonempty D]

private def subword (S : Finset (Fin m)) (hs : S.card ≤ r) : (S → D) ↪ (Fin r → D) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_le_pow_right Fintype.card_pos hs))

def record (r : ℕ) (S : Finset (Fin m)) (x : Fin m → D) : Fin r → D :=
  if h : S.card ≤ r then subword S h (fun i => x i) else fun _ => Classical.arbitrary D

theorem record_eq {S : Finset (Fin m)} (hs : S.card ≤ r) {x y : Fin m → D}
    (h : record r S x = record r S y) {i} (hi : i ∈ S) : x i = y i := by
  simp only [record, dite_eq_left hs] at h
  exact congrFun ((subword S hs).injective h) ⟨i,hi⟩

variable [DecidableEq D]

def diff (x y : Fin m → D) := univ.filter fun i => x i ≠ y i

omit [Fintype D] [Nonempty D] in
theorem diff_comm (x y : Fin m → D) : diff x y = diff y x := by
  ext i; simp [diff, ne_comm]

private theorem neighbors (x : Fin m → D) (S : Finset (Fin m → D)) (r : ℕ) :
    (S.filter fun y => (diff x y).card ≤ r).card ≤ 2^m * (Fintype.card D)^r := by
  let enc (y : Fin m → D) := (diff x y, record r (diff x y) y)
  suffices Set.InjOn enc ↑(S.filter fun y => (diff x y).card ≤ r) by
    simpa [Fintype.card_fun] using
      card_le_card_of_injOn (t := univ) enc (fun _ _ => mem_univ _) this
  intro y hy z _ he
  obtain ⟨e,h⟩ := Prod.mk.inj he
  rw [← e] at h
  funext i
  by_cases hi : i ∈ diff x y
  · exact record_eq (mem_filter.mp hy).2 h hi
  · have hj := hi
    rw [e] at hj
    simp [diff] at hi hj
    exact hi.symm.trans hj


theorem hamming (m r : ℕ) :
    ∃ f : (Fin m → D) → Fin (2^m * (Fintype.card D)^r + 1),
      ∀ x y, f x = f y → (diff x y).card ≤ r → x = y := by
  classical
  let K := 2^m * (Fintype.card D)^r
  suffices ∀ S : Finset (Fin m → D), ∃ f : (Fin m → D) → Fin (K+1),
      ∀ x ∈ S, ∀ y ∈ S, f x = f y → (diff x y).card ≤ r → x = y by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨f,hf⟩ := ih
    let B := (S.filter fun y => (diff x y).card ≤ r).image f
    have hB : B.card ≤ K := card_image_le.trans (neighbors x S r)
    obtain ⟨c,hc⟩ : ∃ c : Fin (K+1), c ∉ B := by
      by_contra! h
      have e := card_le_card (show univ ⊆ B from fun i _ => h i)
      rw [card_univ, Fintype.card_fin] at e
      omega
    let g (y : Fin m → D) := if y = x then c else f y
    have hg (y) (hy : y ∈ S) : g y = f y := ite_eq_right (by rintro rfl; contradiction)
    have hne (y) (hy : y ∈ S) (he : g x = g y) (hd : (diff x y).card ≤ r) : False := by
      rw [hg y hy, show g x = c from ite_eq_left rfl] at he
      exact hc (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hd⟩,he.symm⟩)
    refine ⟨g, fun y hy z hz he hd => ?_⟩
    rcases mem_insert.mp hy with rfl|hyS <;> rcases mem_insert.mp hz with rfl|hzS
    · rfl
    · exact (hne _ hzS he hd).elim
    · exact (hne _ hyS he.symm (by rw [diff_comm]; exact hd)).elim
    · rw [hg y hyS, hg z hzS] at he
      exact hf y hyS z hzS he hd

end RuzsaUniform.Blocks

namespace RuzsaUniform.Blocks
open Finset

abbrev Block (n q : ℕ) := Fin n → Fin q
abbrev Word (m n q : ℕ) := Fin m → Block n q

variable {n q : ℕ}

def energy (x : Block n q) : ℤ := ∑ i, ((x i).val : ℤ)^2

theorem energy_bounds (x : Block n q) : 0 ≤ energy x ∧ energy x ≤ (n*q^2 : ℕ) := by
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  have h := sum_le_sum (s := univ) (f := fun i => ((x i).val : ℤ)^2)
    (g := fun _ => (q : ℤ)^2) (fun i _ => pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (x i).isLt.le : ((x i).val : ℤ) ≤ q) 2)
  simpa [energy] using h


theorem ordered {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a ≤ c)
    (hne : ¬ (a = c ∧ b = e)) (x y z w : Block n q)
    (hxy : energy x = energy y) (hzw : energy z = energy w)
    (hline : ∀ j, ∃ u v : ℤ,
      ((x j).val : ℤ) = u + a*v ∧ ((y j).val : ℤ) = u + b*v ∧
      ((z j).val : ℤ) = u + c*v ∧ ((w j).val : ℤ) = u + e*v) :
    (x = y ∧ z = w ∧ energy z = energy x) ∨
    (x ≠ y ∧ z ≠ w ∧ energy z < energy x) := by
  choose U V hx hy hz hw using hline
  by_cases hv : ∀ j, V j = 0
  · have ex : x = y := by
      funext j
      apply Fin.ext
      have h := (hx j).trans (show U j + a * V j = (y j).val by rw [hy, hv]; ring)
      exact_mod_cast h
    have ez : z = w := by
      funext j; apply Fin.ext
      have h := (hz j).trans (show U j + c * V j = (w j).val by rw [hw, hv]; ring)
      exact_mod_cast h
    have exz : z = x := by
      funext j; apply Fin.ext
      have h := (hz j).trans (show U j + c * V j = (x j).val by rw [hx, hv]; ring)
      exact_mod_cast h
    exact Or.inl ⟨ex,ez,congrArg energy exz⟩
  push Not at hv
  obtain ⟨j,hj⟩ := hv
  have ne {i l : ℕ} (hil : i < l) {X Y : Block n q}
      (hX : ((X j).val : ℤ) = U j + i * V j)
      (hY : ((Y j).val : ℤ) = U j + l * V j) : X ≠ Y := by
    rintro rfl
    exact (ne_of_lt hil) (by exact_mod_cast mul_right_cancel₀ hj (add_left_cancel (hX.symm.trans hY)))
  refine Or.inr ⟨ne hab (hx j) (hy j), ne hce (hz j) (hw j), ?_⟩
  let Q := ∑ i, V i ^ 2
  let R := ∑ i, 2 * U i * V i
  let S := ∑ i, U i ^ 2
  have hQ : 0 < Q := sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ j, sq_pos_of_ne_zero hj⟩
  have formula (t : ℕ) (X : Block n q)
      (hX : ∀ i, ((X i).val : ℤ) = U i + t*V i) :
      energy X = (t : ℤ)^2 * Q + t * R + S := by
    unfold energy Q R S
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [hX]; ring
  rw [formula a x hx, formula b y hy] at hxy
  rw [formula c z hz, formula e w hw] at hzw
  have h₁ : ((a : ℤ) + b)*Q + R = 0 :=
    (mul_eq_zero.mp (show ((a : ℤ)-b) * (((a : ℤ)+b)*Q+R) = 0 by linarith)).resolve_left (by omega)
  have h₂ : ((c : ℤ) + e)*Q + R = 0 :=
    (mul_eq_zero.mp (show ((c : ℤ)-e) * (((c : ℤ)+e)*Q+R) = 0 by linarith)).resolve_left (by omega)
  have hm := mul_right_cancel₀ hQ.ne' (add_right_cancel (h₁.trans h₂.symm))
  have h₃ : 0 < ((c : ℤ)-a)*((b : ℤ)-c)*Q :=
    mul_pos (mul_pos (by omega) (by omega)) hQ
  rw [formula c z hz, formula a x hx]
  linarith only [h₃, congrArg (fun v => ((c : ℤ) - a)*v) h₁]

end RuzsaUniform.Blocks

noncomputable section
namespace RuzsaUniform.Blocks
open Finset

variable {m n q r t d : ℕ}

def Selects (m t d : ℕ) (T : Finset (Fin m) → Finset (Fin m)) : Prop :=
  (∀ A, (T A).card ≤ t) ∧ ∀ A B, A ⊆ B → d ≤ (B \ A).card →
    ∃ i ∈ B \ A, i ∈ T A ∨ i ∈ T B

abbrev Level (n q : ℕ) := Fin (n*q^2+1)

def level (x : Block n q) : Level n q :=
  ⟨(energy x).toNat, by have := energy_bounds x; omega⟩

theorem level_eq {x y : Block n q} (h : level x = level y) : energy x = energy y := by
  have e : (energy x).toNat = (energy y).toNat := congrArg Fin.val h
  have := (energy_bounds x).1
  have := (energy_bounds y).1
  omega

def above (x : Word m n q) (j : Level n q) : Finset (Fin m) :=
  univ.filter fun i => (j.val : ℤ) ≤ energy (x i)

abbrev Aux (m n q r : ℕ) := Fin (2^m * (Fintype.card (Block n q))^r + 1)
abbrev Palette (m n q r t : ℕ) :=
  Aux m n q r × (Fin m → Level n q) × (Level n q → Fin t → Block n q)

variable [NeZero q]

def paint (T : Finset (Fin m) → Finset (Fin m)) (f : Word m n q → Aux m n q r)
    (t : ℕ) (x : Word m n q) : Palette m n q r t :=
  (f x, fun i => level (x i), fun j => record t (T (above x j)) x)

theorem paint_energy {T : Finset (Fin m) → Finset (Fin m)} {f : Word m n q → Aux m n q r}
    {x y : Word m n q} (h : paint T f t x = paint T f t y) (i : Fin m) :
    energy (x i) = energy (y i) :=
  level_eq (congrFun (congrArg (fun p => p.2.1) h) i)

theorem paint_read {T : Finset (Fin m) → Finset (Fin m)} (hT : Selects m t d T)
    {f : Word m n q → Aux m n q r} {x y : Word m n q} (h : paint T f t x = paint T f t y)
    (j : Level n q) {i : Fin m} (hi : i ∈ T (above x j)) : x i = y i := by
  have e : above x j = above y j := by ext k; simp [above, paint_energy h]
  have hr := congrFun (congrArg (fun p => p.2.2) h) j
  change record t (T (above x j)) x = record t (T (above y j)) y at hr
  rw [← e] at hr
  exact record_eq (hT.1 _) hr hi


theorem paint_unique {T : Finset (Fin m) → Finset (Fin m)} (hT : Selects m t d T)
    (hr : (n*q^2+1)*d ≤ r)
    {f : Word m n q → Aux m n q r} (hf : ∀ x y, f x = f y → (diff x y).card ≤ r → x = y)
    {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a ≤ c) (hne : ¬ (a = c ∧ b = e))
    {x y z w : Word m n q} (hxy : paint T f t x = paint T f t y)
    (hzw : paint T f t z = paint T f t w)
    (hl : ∀ i j, ∃ u v : ℤ,
      ((x i j).val : ℤ) = u + a*v ∧ ((y i j).val : ℤ) = u + b*v ∧
      ((z i j).val : ℤ) = u + c*v ∧ ((w i j).val : ℤ) = u + e*v) :
    x = y := by
  have ho (i : Fin m) := ordered hab hce hac hne _ _ _ _ (paint_energy hxy i)
    (paint_energy hzw i) (hl i)
  have hsub (j : Level n q) : above z j ⊆ above x j := by
    intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, h.trans ((ho i).elim (fun h => h.2.2.le) (fun h => h.2.2.le))⟩
  let D (j : Level n q) := above x j \ above z j
  have hsmall (j : Level n q) : (D j).card ≤ d := by
    by_contra! hn
    obtain ⟨i,hi,ht⟩ := hT.2 _ _ (hsub j) hn.le
    have hl : energy (z i) < energy (x i) := by
      simp [above] at hi
      exact hi.2.trans_le hi.1
    rcases ho i with h|h
    · exact hl.ne h.2.2
    · rcases ht with ht|ht
      · exact h.2.1 (paint_read hT hzw j ht)
      · exact h.1 (paint_read hT hxy j ht)
  have hc : diff x y ⊆ univ.biUnion D := by
    intro i hi
    have hne' := (mem_filter.mp hi).2
    have hlt := ((ho i).resolve_left (fun h => hne' h.1)).2.2
    refine mem_biUnion.mpr ⟨level (x i), mem_univ _, ?_⟩
    simp [D, above, level, Int.toNat_of_nonneg (energy_bounds (x i)).1, hlt]
  apply hf _ _ (congrArg Prod.fst hxy)
  refine (card_le_card hc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun j _ => hsmall j)).trans ?_
  simpa [Level] using hr

end RuzsaUniform.Blocks

noncomputable section
namespace RuzsaUniform.Blocks
open Coloring

variable {H m n q : ℕ} [NeZero q]

omit [NeZero q] in
private theorem digit_inj (hq : 0 < q) (l : ℕ) (x y : ℤ)
    (hx : 0 ≤ x ∧ x < (q : ℤ)^l) (hy : 0 ≤ y ∧ y < (q : ℤ)^l)
    (h : ∀ p < l, digit q p x = digit q p y) : x = y := by
  induction l generalizing x y with
  | zero => simp only [pow_zero] at hx hy; omega
  | succ l ih =>
    have he := h 0 (by omega)
    rw [digit_zero, digit_zero] at he
    have ht (z : ℤ) (hz : 0 ≤ z ∧ z < (q : ℤ)^(l+1)) :
        0 ≤ z / q ∧ z / q < (q : ℤ)^l := by
      exact ⟨Int.ediv_nonneg hz.1 (by positivity),
        (Int.ediv_lt_iff_lt_mul (by positivity : (0 : ℤ) < q)).mpr (by rw [← pow_succ]; exact hz.2)⟩
    have e := ih _ _ (ht x hx) (ht y hy) (fun p hp => by
      simpa only [digit_succ] using h (p+1) (by omega))
    exact (Int.emod_add_mul_ediv x q).symm.trans (by rw [he, e, Int.emod_add_mul_ediv])

def place (i : Fin m) (j : Fin n) := i.val*n + j.val

theorem place_lt (i : Fin m) (j : Fin n) : place i j < m*n := by
  have h := Nat.mul_le_mul_right n i.isLt
  unfold place
  rw [Nat.succ_mul] at h
  omega

theorem all_places (p : ℕ) (hp : p < m*n) :
    ∃ i : Fin m, ∃ j : Fin n, place i j = p := by
  have hn : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp
  exact ⟨⟨p/n,(Nat.div_lt_iff_lt_mul hn).mpr hp⟩, ⟨p % n,Nat.mod_lt _ hn⟩,
    by simp [place, Nat.div_add_mod, mul_comm]⟩

theorem digit_bounds (q : ℕ) [NeZero q] (p : ℕ) (x : ℤ) :
    0 ≤ digit q p x ∧ digit q p x < q :=
  ⟨Int.emod_nonneg _ (by exact_mod_cast NeZero.ne q),
   Int.emod_lt_of_pos _ (Int.natCast_pos.mpr (NeZero.pos q))⟩

def word (m n q : ℕ) [NeZero q] (x : ℤ) : Word m n q :=
  fun i j => ⟨(digit q (place i j) x).toNat, by have := digit_bounds q (place i j) x; omega⟩

theorem word_val (x : ℤ) (i : Fin m) (j : Fin n) :
    ((word m n q x i j).val : ℤ) = digit q (place i j) x :=
  Int.toNat_of_nonneg (digit_bounds _ _ _).1

theorem word_inj {x y : ℤ} (hx : 0 ≤ x ∧ x < (q : ℤ)^(m*n))
    (hy : 0 ≤ y ∧ y < (q : ℤ)^(m*n))
    (he : word m n q x = word m n q y) : x = y := by
  apply digit_inj (NeZero.pos q) _ _ _ hx hy
  intro p hp
  obtain ⟨i,j,rfl⟩ := all_places p hp
  rw [← word_val, ← word_val, he]

abbrev Shade (H : ℕ) := Fin H.factorial × Fin (4*H+1) × Fin (bmod H) × Fin (bmod H)

def shade (H q : ℕ) [NeZero q] (p : ℕ) (x : ℤ) : Shade H :=
  let z := digit q p x
  (⟨(z % (H.factorial : ℤ)).toNat, by
      have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr (Nat.factorial_pos H))
      have := Nat.factorial_pos H
      omega⟩,
    ⟨(4 * (H : ℤ) * z / q).toNat, by
      have h := digit_bounds q p x
      have he : 4 * (H : ℤ) * z / q < 4 * (H : ℤ) + 1 :=
        (Int.ediv_lt_iff_lt_mul (Int.natCast_pos.mpr (NeZero.pos q))).mpr
          (by unfold z; nlinarith)
      omega⟩,
    ⟨flog H (z+1).toNat % bmod H, Nat.mod_lt _ (by unfold bmod; omega)⟩,
    ⟨flog H ((q : ℤ)-z).toNat % bmod H, Nat.mod_lt _ (by unfold bmod; omega)⟩)

theorem shade_spec (H q : ℕ) [NeZero q] (p : ℕ) (x : ℤ) :
    let s := shade H q p x
    ((s.1.val : ℤ), (s.2.1.val : ℤ), s.2.2.1.val, s.2.2.2.val) =
      dcolor H q (digit q p x) := by
  have h := (digit_bounds q p x).1
  simp only [shade, dcolor, Int.toNat_of_nonneg (Int.emod_nonneg _
    (by exact_mod_cast (Nat.factorial_pos H).ne' : (H.factorial : ℤ) ≠ 0)),
    Int.toNat_of_nonneg (Int.ediv_nonneg (by positivity :
      0 ≤ 4 * (H : ℤ) * digit q p x) (Int.natCast_nonneg q))]

theorem shades_equal {x y : ℤ}
    (he : (fun p : Fin (m*n) => shade H q p x) = (fun p : Fin (m*n) => shade H q p y))
    (p : ℕ) (hp : p < m*n) :
    dcolor H q (digit q p x) = dcolor H q (digit q p y) := by
  have h : shade H q p x = shade H q p y := congrFun he ⟨p,hp⟩
  rw [← shade_spec, ← shade_spec, h]

end RuzsaUniform.Blocks

noncomputable section
namespace RuzsaUniform.Blocks
open Coloring Finset

variable {H m n q t r d : ℕ} [NeZero q]

private theorem both_pairs (hH : 1 ≤ H) (hc : Nat.Coprime q H.factorial)
    {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a ≤ c) (hne : ¬ (a = c ∧ b = e))
    (hb : b ≤ H) (he : e ≤ H) (U D : ℤ) (p : ℕ)
    (h : ∀ i ≤ p, dcolor H q (digit q i (U + a * D)) = dcolor H q (digit q i (U + b * D)) ∧
      dcolor H q (digit q i (U + c * D)) = dcolor H q (digit q i (U + e * D))) :
    ∃ u v : ℤ, digit q p (U + a * D) = u + a * v ∧ digit q p (U + b * D) = u + b * v ∧
      digit q p (U + c * D) = u + c * v ∧ digit q p (U + e * D) = u + e * v := by
  have hq := NeZero.pos q
  rcases hac.eq_or_lt with rfl|hac
  · rcases lt_or_gt_of_ne (show b ≠ e by omega) with hbe|heb
    · obtain ⟨u,v,hv⟩ := digits_affine_triple hq hc hab hbe he U D p (fun i hi =>
        ⟨(h i hi).1, (h i hi).1.symm.trans (h i hi).2⟩)
      exact ⟨u,v,hv _ (by simp),hv _ (by simp),hv _ (by simp),hv _ (by simp)⟩
    · obtain ⟨u,v,hv⟩ := digits_affine_triple hq hc hce heb hb U D p (fun i hi =>
        ⟨(h i hi).2, (h i hi).2.symm.trans (h i hi).1⟩)
      exact ⟨u,v,hv _ (by simp),hv _ (by simp),hv _ (by simp),hv _ (by simp)⟩
  by_cases hbc : b = c
  · subst b
    obtain ⟨u,v,hv⟩ := digits_affine_triple hq hc hac hce he U D p h
    exact ⟨u,v,hv _ (by simp),hv _ (by simp),hv _ (by simp),hv _ (by simp)⟩
  by_cases hbe : b = e
  · subst b
    obtain ⟨u,v,hv⟩ := digits_affine_triple hq hc hac hce he U D p (fun i hi =>
      ⟨(h i hi).1.trans (h i hi).2.symm, (h i hi).2⟩)
    exact ⟨u,v,hv _ (by simp),hv _ (by simp),hv _ (by simp),hv _ (by simp)⟩
  obtain ⟨u,v,hv⟩ := digits_affine_pairs hH hq hc hab hce hac hbc hbe hb he U D p h
  exact ⟨u,v,hv _ (by simp),hv _ (by simp),hv _ (by simp),hv _ (by simp)⟩

abbrev Colors (H m n q r t : ℕ) := (Fin (m*n) → Shade H) × Palette m n q r t

def color (H t : ℕ) (T : Finset (Fin m) → Finset (Fin m)) (f : Word m n q → Aux m n q r)
    (x : ℤ) : Colors H m n q r t :=
  (fun p => shade H q p x, paint T f t (word m n q x))

private theorem unique_ordered (hH : 1 ≤ H) (hc : Nat.Coprime q H.factorial)
    {T : Finset (Fin m) → Finset (Fin m)} (hT : Selects m t d T)
    (hr : (n*q^2+1)*d ≤ r)
    {f : Word m n q → Aux m n q r} (hf : ∀ x y, f x = f y → (diff x y).card ≤ r → x = y)
    (U D : ℤ) (hD : D ≠ 0)
    {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a ≤ c)
    (hb : b ≤ H) (he : e ≤ H)
    (h₁ : 0 ≤ U + a*D ∧ U + a*D < (q:ℤ)^(m*n))
    (h₂ : 0 ≤ U + b*D ∧ U + b*D < (q:ℤ)^(m*n))
    (hxy : color H t T f (U+a*D) = color H t T f (U+b*D))
    (hzw : color H t T f (U+c*D) = color H t T f (U+e*D)) :
    a = c ∧ b = e := by
  by_contra hn
  have h := paint_unique hT hr hf hab hce hac hn (congrArg Prod.snd hxy)
    (congrArg Prod.snd hzw) (by
      intro i j
      simp only [word_val]
      apply both_pairs hH hc hab hce hac hn hb he
      intro p hp
      have hl := hp.trans_lt (place_lt i j)
      exact ⟨shades_equal (congrArg Prod.fst hxy) p hl, shades_equal (congrArg Prod.fst hzw) p hl⟩)
  have hx := word_inj h₁ h₂ h
  exact hab.ne (by exact_mod_cast mul_right_cancel₀ hD (add_left_cancel hx))

omit [NeZero q] in
theorem finiteColoring (hH : 1 ≤ H) (hq : 0 < q) (hc : Nat.Coprime q H.factorial)
    {T : Finset (Fin m) → Finset (Fin m)} (hT : Selects m t d T)
    (hr : (n*q^2+1)*d ≤ r) (N : ℕ) (hN : N ≤ q^(m*n)) :
    ∃ χ : ℤ → ℕ, (∀ x, χ x < Fintype.card (Colors H m n q r t)) ∧
      AtMostOneRepeatedPair H N χ := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨f,hf⟩ := hamming (D := Block n q) m r
  let emb := Fintype.equivFin (Colors H m n q r t)
  let χ (x : ℤ) := (emb (color H t T f (x-1))).val
  refine ⟨χ,fun x => (emb _).isLt,?_⟩
  intro U D hD a b c e hab hb hce he h₁ h₂ h₃ h₄ hxy hzw
  have hbnd (i : ℕ) (hi : 1 ≤ U+i*D ∧ U+i*D ≤ N) :
      0 ≤ (U-1)+i*D ∧ (U-1)+i*D < (q:ℤ)^(m*n) := by
    have hN' : (N : ℤ) ≤ (q:ℤ)^(m*n) := by exact_mod_cast hN
    omega
  have eq (i j : ℕ) (h : χ (U+i*D) = χ (U+j*D)) :
      color H t T f (U-1+i*D) = color H t T f (U-1+j*D) := by
    rw [show U-1+i*D = U+i*D-1 by ring, show U-1+j*D = U+j*D-1 by ring]
    exact emb.injective (Fin.ext h)
  rcases le_total a c with h|h
  · exact unique_ordered hH hc hT hr hf _ _ hD hab hce h hb he
      (hbnd _ h₁) (hbnd _ h₂) (eq _ _ hxy) (eq _ _ hzw)
  · obtain ⟨h₅,h₆⟩ := unique_ordered hH hc hT hr hf _ _ hD hce hab h he hb
      (hbnd _ h₃) (hbnd _ h₄) (eq _ _ hzw) (eq _ _ hxy)
    exact ⟨h₅.symm,h₆.symm⟩

theorem paletteCard (H m n q r t : ℕ) :
    Fintype.card (Colors H m n q r t) = (Fintype.card (Shade H))^(m*n) *
      ((2^m*(q^n)^r+1) * ((n*q^2+1)^m * ((q^n)^t)^(n*q^2+1))) := by
  simp [Colors, Palette, Aux, Level, Block]

end RuzsaUniform.Blocks

namespace RuzsaUniform.Blocks
open Real

def cost (D V C : ℕ) := D + 2 + V + (2+2*V) + V*C*(V^2+1)

theorem levels_le {k V q : ℕ} (hk : 1 ≤ k) (hq : q ≤ V*k) :
    k*q^2 + 1 ≤ (V^2+1)*k^3 := by
  calc
    _ ≤ k*(V*k)^2 + k^3 := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)) (Nat.one_le_pow _ _ hk)
    _ = _ := by ring

theorem bits {k V q C D : ℕ} (hk : 1 ≤ k) (hq₀ : 1 ≤ q) (hq : q ≤ V*k) :
    D^(k^30*k) * ((2^(k^30)*(q^k)^(k^29)+1) *
      ((k*q^2+1)^(k^30) * ((q^k)^(C*k^26))^(k*q^2+1))) ≤
      2^(cost D V C * k^31) := by
  have hq' : q ≤ 2^(V*k) := hq.trans Nat.lt_two_pow_self.le
  have hlev : k*q^2+1 ≤ 2^((2+2*V)*k) := by
    calc
      _ ≤ 2*(k*q^2) := by have := Nat.one_le_pow 2 q hq₀; nlinarith
      _ ≤ 2*(2^k*(2^(V*k))^2) := by gcongr; exact Nat.lt_two_pow_self.le
      _ = 2^(1+(k+(V*k)*2)) := by rw [pow_add, pow_one, pow_add, ← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have haux : 2^(k^30)*(q^k)^(k^29)+1 ≤ 2^(k^30)*2^(k^30)*((2^(V*k))^k)^(k^29) := by
    have h : 0 < 2^(k^30)*(q^k)^(k^29) := by positivity
    calc
      _ ≤ 2*(2^(k^30)*(q^k)^(k^29)) := by omega
      _ = 2*2^(k^30)*(q^k)^(k^29) := (mul_assoc _ _ _).symm
      _ ≤ _ := by
        have he : 2 ≤ 2^(k^30) := Nat.le_self_pow (by positivity) _
        gcongr
  calc
    _ ≤ (2^D)^(k^30*k) *
        ((2^(k^30)*2^(k^30)*((2^(V*k))^k)^(k^29)) *
        ((2^((2+2*V)*k))^(k^30) * (((2^(V*k))^k)^(C*k^26))^((V^2+1)*k^3))) := by
      have hl := levels_le hk hq
      have hD := (Nat.lt_two_pow_self : D < 2^D).le
      apply Nat.mul_le_mul (Nat.pow_le_pow_left hD _)
      apply Nat.mul_le_mul haux
      apply Nat.mul_le_mul (Nat.pow_le_pow_left hlev _)
      exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hq' _) _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide)))) hl)
    _ ≤ _ := by
      simp only [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold cost
      have hp : k^30 ≤ k^31 := Nat.pow_le_pow_right hk (by decide)
      linarith

def size (F k : ℕ) := (1+F*k)^(k^30*k)

theorem between (F k₀ N : ℕ) (hF : 1 ≤ F) (hN : size F k₀ < N) :
    ∃ k, k₀ ≤ k ∧ size F k < N ∧ N ≤ size F (k+1) := by
  have hex : ∃ j : ℕ, k₀ ≤ j ∧ N ≤ size F j := by
    refine ⟨k₀+N, by omega, ?_⟩
    have hn : 0 < N := Nat.zero_lt_of_lt hN
    have hj : 0 < k₀+N := by omega
    exact le_trans (show N ≤ 1+F*(k₀+N) by nlinarith) (Nat.le_self_pow (by positivity) _)
  let j := Nat.find hex
  have hj : k₀ ≤ j ∧ N ≤ size F j := Nat.find_spec hex
  have hlt : k₀ < j := lt_of_le_of_ne hj.1 (by rintro he; rw [← he] at hj; omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  change j = k + 1 at hk
  refine ⟨k,by omega,?_,by rw [← hk]; exact hj.2⟩
  by_contra! h
  have : j ≤ k := Nat.find_min' hex ⟨by omega,h⟩
  omega

set_option maxHeartbeats 1200000 in

theorem cost_interpolate {F k D N : ℕ} (hF : 1 ≤ F) (hk : 3 ≤ k) (hf : F+1 ≤ k)
    (h₁ : size F k < N) (h₂ : N ≤ size F (k+1)) :
    (2 : ℝ)^(D*(k+1)^31) ≤
      exp (((D : ℝ)*2^31*65) * log N / log (log N)) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 1 < (k : ℝ) := by linarith
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt h₁)
  have hl : (k : ℝ)^31 * log k ≤ log N := by
    have hc : ((k : ℝ)^31) = ↑(k^30*k : ℕ) := by push_cast; ring
    have hb : (k : ℝ) ≤ (1+F*k : ℕ) := by exact_mod_cast (show k ≤ 1+F*k by nlinarith only [hF, Nat.zero_le k])
    rw [hc]
    refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) hb)
      (Nat.cast_nonneg _)).trans ?_
    rw [← log_pow, ← Nat.cast_pow]
    exact log_le_log (by positivity) (by exact_mod_cast h₁.le)
  have hu : log (log N) ≤ 65 * log k := by
    have hq : (1+F*(k+1) : ℕ) ≤ k^3 := by nlinarith only [hk, Nat.mul_le_mul_right (k+1) hf, Nat.mul_le_mul_right (k^2) hk]
    have h2 : (k+1 : ℕ) ≤ k^2 := by nlinarith only [hk]
    have h : log N ≤ (k : ℝ)^65 := by
      have he := log_le_log hn (Nat.cast_le.mpr h₂)
      unfold size at he
      rw [Nat.cast_pow, log_pow] at he
      apply he.trans
      have hp := (log_le_sub_one_of_pos (show 0 < ((1+F*(k+1) : ℕ) : ℝ) by positivity)).trans
        (sub_le_self _ zero_le_one)
      apply le_trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
      rw [← Nat.cast_mul, ← Nat.cast_pow, Nat.cast_le]
      calc
        _ ≤ ((k^2)^30*k^2)*k^3 := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.pow_le_pow_left h2 _) h2) hq
        _ = _ := by ring
    have hp := log_le_log (lt_of_lt_of_le (mul_pos (by positivity) (log_pos hk0)) hl) h
    simpa [log_pow] using hp
  have hbig : 1 < log N := by
    have hlog := log_inv (k : ℝ)
    have low := log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ)⁻¹)
    have hv : (k : ℝ)⁻¹ ≤ 1/3 := by rw [inv_eq_one_div]; gcongr
    have hp : 3 ≤ (k : ℝ)^31 := hk'.trans (le_self_pow₀ hk0.le (by decide))
    exact lt_of_lt_of_le (by linarith only [hlog, low, hv, mul_le_mul_of_nonneg_right hp (log_pos hk0).le]) hl
  have hD : ((D*(k+1)^31 : ℕ) : ℝ) ≤ (D : ℝ)*2^31*k^31 := by
    rw [mul_assoc, ← mul_pow]
    push_cast
    gcongr
    linarith
  apply le_trans (b := exp ((D*(k+1)^31 : ℕ) : ℝ))
  · rw [← mul_one ((D*(k+1)^31 : ℕ) : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1:ℝ)]) _
  rw [exp_le_exp, le_div_iff₀ (log_pos hbig)]
  calc
    _ ≤ ((D : ℝ)*2^31*k^31) * (65 * log k) := mul_le_mul hD hu (log_pos hbig).le (by positivity)
    _ = ((D : ℝ)*2^31*65) * (k^31 * log k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end RuzsaUniform.Blocks

namespace RuzsaUniform.Blocks

def PowerSelector : Prop :=
  ∃ C k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∃ T, Selects (k^30) (C*k^26) (2*k^25) T

private theorem at_size (H C k N : ℕ) (hH : 3 ≤ H)
    (hk : 2*((H.factorial+1)^2+1) ≤ k)
    (hs : ∃ T, Selects (k^30) (C*k^26) (2*k^25) T)
    (hN : N ≤ size H.factorial k) :
    ∃ (K : ℕ) (χ : ℤ → ℕ), (∀ x, χ x < K) ∧
      K ≤ 2^(cost (Fintype.card (Shade H)) (H.factorial+1) C * k^31) ∧
      AtMostOneRepeatedPair H N χ := by
  let V := H.factorial + 1
  let q := 1 + H.factorial*k
  have hk₀ : 1 ≤ k := by omega
  have hq : q ≤ V*k := by unfold q V; nlinarith only [hk₀]
  have hc : Nat.Coprime q H.factorial := (Nat.coprime_add_mul_left_left _ _ _).mpr (by simp)
  have hr : (k*q^2+1)*(2*k^25) ≤ k^29 := by
    calc
      _ ≤ ((V^2+1)*k^3)*(2*k^25) := Nat.mul_le_mul_right _ (levels_le hk₀ hq)
      _ = (2*(V^2+1)*k^3)*k^25 := by ring
      _ ≤ (k*k^3)*k^25 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
      _ = _ := by ring
  obtain ⟨T,hT⟩ := hs
  obtain ⟨χ,hχ,hpair⟩ := finiteColoring (by omega : 1 ≤ H) (by unfold q; omega : 0 < q)
    hc hT hr N hN
  refine ⟨_,χ,hχ,?_,hpair⟩
  rw [paletteCard]
  exact bits hk₀ (by unfold q; omega) hq

theorem coloring_of_selector (sel : PowerSelector) : ColoringTheorem := by
  obtain ⟨C,k₀,hsel⟩ := sel
  intro H hH
  let F := H.factorial
  let D := cost (Fintype.card (Shade H)) (F+1) C
  let K₀ := k₀ + 2*((F+1)^2+1) + F + 3
  have hD : 0 < D := by unfold D cost; omega
  have hF : 1 ≤ F := Nat.factorial_pos _
  refine ⟨(D:ℝ)*2^31*65, by positivity, size F K₀+1, fun N hN => ?_⟩
  obtain ⟨k,hk,h₁,h₂⟩ := between F K₀ N hF hN
  unfold K₀ at hk
  obtain ⟨K,χ,hχ,hbits,hpair⟩ := at_size H C (k+1) N hH
    (by change 2*((F+1)^2+1) ≤ k+1; omega) (hsel _ (by omega)) h₂
  refine ⟨K,χ,fun x _ _ => hχ x,?_,hpair⟩
  apply le_trans _ (cost_interpolate (D := D) hF (by omega : 3 ≤ k) (by omega) h₁ h₂)
  exact_mod_cast hbits

end RuzsaUniform.Blocks

namespace Conjectures.Ruzsa
open RuzsaUniform Filter Finset
open scoped Topology


theorem selector : Blocks.PowerSelector := by
  refine ⟨10,2,fun k hk => ?_⟩
  obtain ⟨T,ht,hd⟩ := Coloring.selection k hk
  refine ⟨T,fun A => (ht A).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by omega : 0 < k) (by decide : 25 ≤ 26))),fun A B hab hcard => ?_⟩
  obtain ⟨i,hi⟩ := hd A B hab hcard
  exact ⟨i,(mem_inter.mp hi).1,mem_union.mp (mem_inter.mp hi).2⟩


theorem coloring : ColoringTheorem := Blocks.coloring_of_selector selector

end Conjectures.Ruzsa


theorem Conjectures.BenGreen.SymmetricColouring : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∃ k : ℕ, (k : ℝ) ≤ (N : ℝ)^ε ∧ ∃ χ : ℕ → Fin k, ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → n+3*d ≤ N → ¬ (χ n = χ (n+3*d) ∧ χ (n+d) = χ (n+2*d))) := by
  intro ε hε
  obtain ⟨C,hC,N₀,hN₀⟩ := Conjectures.Ruzsa.coloring 3 le_rfl
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.exp (Real.exp (C / ε)))
  refine ⟨max N₀ M, fun N hN => ?_⟩
  obtain ⟨K,χ,hχ,hK,hpair⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hn : Real.exp (Real.exp (C / ε)) < (N : ℝ) :=
    hM.trans_le (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hn0 := (Real.exp_pos _).trans hn
  have hl := (Real.lt_log_iff_exp_lt hn0).mpr hn
  have hl0 := (Real.exp_pos _).trans hl
  have hll := (Real.lt_log_iff_exp_lt hl0).mpr hl
  have hll0 := (div_pos hC hε).trans hll
  have h1 : 1 ≤ N := by exact_mod_cast (show (0 : ℝ) < N from hn0)
  refine ⟨K, hK.trans ?_, fun n => ⟨χ (if 1 ≤ n ∧ n ≤ N then n else 1), hχ _ (by split <;> omega) (by split <;> omega)⟩, ?_⟩
  · rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp, div_le_iff₀ hll0]
    have hc := (div_lt_iff₀ hε).mp hll
    nlinarith [mul_lt_mul_of_pos_right hc hl0]
  · rintro n d hn' hd hnd ⟨u,v⟩
    have a := congrArg Fin.val u
    have b := congrArg Fin.val v
    simp only [ite_eq_left (show 1 ≤ n ∧ n ≤ N by omega), ite_eq_left (show 1 ≤ n+d ∧ n+d ≤ N by omega),
      ite_eq_left (show 1 ≤ n+2*d ∧ n+2*d ≤ N by omega), ite_eq_left (show 1 ≤ n+3*d ∧ n+3*d ≤ N by omega)] at a b
    have bad := hpair n d (by omega) 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by norm_num; omega) (by norm_num; omega) (by norm_num; omega) (by norm_num; omega)
      (by simpa using a) (by simpa using b)
    exact (by decide : (0 : ℕ) ≠ 1) bad.1
