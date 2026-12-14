import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

private lemma cover_step (e d c w : Zsqrtd 2) (k r : ℕ)
    (hr : k % 12 = r) (h₁ : d ∣ e ^ 12 - 1)
    (h₂ : d ∣ c - e ^ r) (h₃ : d ∣ (18480 : Zsqrtd 2)) :
    d ∣ c + 18480 * w - e ^ k := by
  have ht : d ∣ e ^ (12 * (k / 12)) - 1 :=
    h₁.trans (dvd_pow_sub_one_of_dvd (dvd_mul_right 12 (k / 12)))
  have hk : k = r + 12 * (k / 12) := hr ▸ (Nat.mod_add_div k 12).symm
  have h := dvd_sub (dvd_add h₂ (dvd_mul_of_dvd_left h₃ w))
    (dvd_mul_of_dvd_right ht (e ^ r))
  rw [hk, pow_add]
  convert h using 1
  ring

private lemma exclude_factor {p d : Zsqrtd 2} (hp : Prime p)
    (hn : p.norm % 16 = 1) (hd : d ∣ p)
    (ht : d.norm.natAbs ≠ 1 ∧ d.norm % 16 ≠ 1 ∧ (-d.norm) % 16 ≠ 1) : False := by
  let : Zsqrtd.Nonsquare 2 := ⟨by
    intro n he
    by_cases h : n ≤ 1
    · nlinarith
    · nlinarith⟩
  let : IsDomain (Zsqrtd 2) := inferInstanceAs (IsDomain (Zsqrtd (↑(2 : ℕ))))
  obtain ⟨x, hx⟩ := hd
  rcases hp.irreducible.isUnit_or_isUnit hx with hu | hu
  · exact ht.1 (Zsqrtd.norm_eq_one_iff.mpr hu)
  have hu' := Zsqrtd.norm_eq_one_iff.mpr hu
  rw [hx, Zsqrtd.norm_mul] at hn
  rcases (show x.norm = 1 ∨ x.norm = -1 by omega) with h | h
  · rw [h, mul_one] at hn
    exact ht.2.1 hn
  · rw [h, mul_neg_one] at hn
    exact ht.2.2 hn

theorem Conjectures.Goldbach.AgfRomanoffZsqrtTwoErdosCoveringProgression : (by
  classical
  exact ∀ w : Zsqrtd 2,
    let z : Zsqrtd 2 := ⟨3792, 15952⟩ + (18480 : Zsqrtd 2) * w
    Even z.re ∧
    ¬ ∃ (p : Zsqrtd 2) (k : ℕ),
      Prime p ∧ p + (⟨3, 2⟩ : Zsqrtd 2) ^ k = z) := by
  intro w z
  constructor
  · refine ⟨1896 + 9240 * w.re, ?_⟩
    change 3792 + (18480 * w.re + 2 * 0 * w.im) = _
    ring
  rintro ⟨p, k, hp, he⟩
  let e : Zsqrtd 2 := ⟨3, 2⟩
  have hep : p = z - e ^ k := eq_sub_of_add_eq he
  have hn : p.norm % 16 = 1 := by
    have hu : (e ^ k).norm = 1 := by
      clear he hep
      induction k with
      | zero => rw [pow_zero, Zsqrtd.norm_one]
      | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, one_mul]; rfl
    rw [hep]
    generalize e ^ k = x at hu ⊢
    rw [Zsqrtd.norm_def] at hu
    let a := 237 + 1155 * w.re
    let b := 997 + 1155 * w.im
    have ha : z.re = 16 * a := by
      change 3792 + (18480 * w.re + 2 * 0 * w.im) = _
      unfold a
      ring
    have hb : z.im = 16 * b := by
      change 15952 + (18480 * w.im + 0 * w.re) = _
      unfold b
      ring
    rw [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub, ha, hb]
    have hh : (16 * a - x.re) * (16 * a - x.re) - 2 * (16 * b - x.im) * (16 * b - x.im) =
        1 + 16 * (16*a*a - 2*a*x.re - 32*b*b + 4*b*x.im) := by
      rw [← hu]
      ring
    rw [hh, Int.add_mul_emod_self_left]
    decide
  have hk : k % 12 < 12 := Nat.mod_lt _ (by decide)
  by_cases h0 : k % 12 = 0
  · apply exclude_factor (d := ⟨3, 1⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨3, 1⟩ ⟨3792, 15952⟩ w k 0 h0
      ⟨⟨174073680, 123088680⟩, by decide⟩
      ⟨⟨-2933, 6295⟩, by decide⟩
      ⟨⟨7920, -2640⟩, by decide⟩
  by_cases h1 : k % 12 = 1
  · apply exclude_factor (d := ⟨3, -1⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨3, -1⟩ ⟨3792, 15952⟩ w k 1 h1
      ⟨⟨484553520, 342631080⟩, by decide⟩
      ⟨⟨6181, 7377⟩, by decide⟩
      ⟨⟨7920, 2640⟩, by decide⟩
  by_cases h2 : k % 12 = 2
  · apply exclude_factor (d := ⟨5, 0⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨5, 0⟩ ⟨3792, 15952⟩ w k 2 h2
      ⟨⟨153679680, 108667944⟩, by decide⟩
      ⟨⟨755, 3188⟩, by decide⟩
      ⟨⟨3696, 0⟩, by decide⟩
  by_cases h3 : k % 12 = 3
  · apply exclude_factor (d := ⟨3, 1⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨3, 1⟩ ⟨3792, 15952⟩ w k 3 h3
      ⟨⟨174073680, 123088680⟩, by decide⟩
      ⟨⟨-2955, 6279⟩, by decide⟩
      ⟨⟨7920, -2640⟩, by decide⟩
  by_cases h4 : k % 12 = 4
  · apply exclude_factor (d := ⟨3, -1⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨3, -1⟩ ⟨3792, 15952⟩ w k 4 h4
      ⟨⟨484553520, 342631080⟩, by decide⟩
      ⟨⟨5819, 7121⟩, by decide⟩
      ⟨⟨7920, 2640⟩, by decide⟩
  by_cases h5 : k % 12 = 5
  · apply exclude_factor (d := ⟨11, 0⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨11, 0⟩ ⟨3792, 15952⟩ w k 5 h5
      ⟨⟨69854400, 49394520⟩, by decide⟩
      ⟨⟨39, 1234⟩, by decide⟩
      ⟨⟨1680, 0⟩, by decide⟩
  by_cases h6 : k % 12 = 6
  · apply exclude_factor (d := ⟨3, 1⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨3, 1⟩ ⟨3792, 15952⟩ w k 6 h6
      ⟨⟨174073680, 123088680⟩, by decide⟩
      ⟨⟨-7373, 3155⟩, by decide⟩
      ⟨⟨7920, -2640⟩, by decide⟩
  by_cases h7 : k % 12 = 7
  · apply exclude_factor (d := ⟨3, -1⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨3, -1⟩ ⟨3792, 15952⟩ w k 7 h7
      ⟨⟨484553520, 342631080⟩, by decide⟩
      ⟨⟨-65859, -43563⟩, by decide⟩
      ⟨⟨7920, 2640⟩, by decide⟩
  by_cases h8 : k % 12 = 8
  · apply exclude_factor (d := ⟨5, 0⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨5, 0⟩ ⟨3792, 15952⟩ w k 8 h8
      ⟨⟨153679680, 108667944⟩, by decide⟩
      ⟨⟨-132413, -90976⟩, by decide⟩
      ⟨⟨3696, 0⟩, by decide⟩
  by_cases h9 : k % 12 = 9
  · apply exclude_factor (d := ⟨3, 1⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨3, 1⟩ ⟨3792, 15952⟩ w k 9 h9
      ⟨⟨174073680, 123088680⟩, by decide⟩
      ⟨⟨-882115, -615381⟩, by decide⟩
      ⟨⟨7920, -2640⟩, by decide⟩
  by_cases h10 : k % 12 = 10
  · apply exclude_factor (d := ⟨3, -1⟩) hp hn _ (by decide)
    rw [hep]
    exact cover_step ⟨3, 2⟩ ⟨3, -1⟩ ⟨3792, 15952⟩ w k 10 h10
      ⟨⟨484553520, 342631080⟩, by decide⟩
      ⟨⟨-14257741, -10078739⟩, by decide⟩
      ⟨⟨7920, 2640⟩, by decide⟩
  have h11 : k % 12 = 11 := by omega
  apply exclude_factor (d := ⟨3, 0⟩) hp hn _ (by decide)
  rw [hep]
  exact cover_step ⟨3, 2⟩ ⟨3, 0⟩ ⟨3792, 15952⟩ w k 11 h11
    ⟨⟨256132800, 181113240⟩, by decide⟩
    ⟨⟨-43944177, -31068802⟩, by decide⟩
    ⟨⟨6160, 0⟩, by decide⟩
