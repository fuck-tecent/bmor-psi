import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Packing

/-! Dependent lifts in Section 4 of FareyMax. Bezout reduces the two
integer triples to a common first coordinate `g = gcd s₁ s₃`. Thus all
partners use the same centre, even across different primitive directions. -/

namespace Worst23.Dependent

open Finset WnqmGoldbach19.Sample
open scoped Classical

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {s₁ s₃ t₁ t₃ A C q : ℕ} {j₁ j₃ : ℤ} {D Q x y ρ : ℝ}
  {S : Finset ℕ} {a : ℕ → ℕ}

private theorem scale_dvd {u v : ℤ} (h : (s₁ : ℤ) * v = s₃ * u) :
    (s₁ : ℤ) ∣ (s₁.gcd s₃ : ℤ) * u := by
  refine ⟨s₁.gcdA s₃ * u + s₁.gcdB s₃ * v, ?_⟩
  rw [Nat.gcd_eq_gcd_ab]
  linear_combination -(s₁.gcdB s₃) * h

/-- Only the first error is needed. The second triple supplies the two
divisibilities, including the one for the signed integer displacement. -/
theorem normalize (hA : 0 < A) (hD : 0 < D) (hs : A ≤ s₁)
    (ht : A ≤ t₁) (hu : t₁ ≤ C*A) (hst : s₁*t₃ = s₃*t₁)
    (hsj : (s₁ : ℤ)*j₃ = s₃*j₁) (herr : |s₁*x - t₁*y - j₁| ≤ 1/D) :
    ∃ e : ℕ, 0 < e ∧ e ≤ C*s₁.gcd s₃ ∧
      ‖e • (y : (AddCircle (1:ℝ))) - s₁.gcd s₃ • (x : (AddCircle (1:ℝ)))‖ ≤ (s₁.gcd s₃ : ℝ)/(A*D) := by
  let g := s₁.gcd s₃
  have hs₀ := hA.trans_le hs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s₃ hs₀
  obtain ⟨e, he⟩ : s₁ ∣ g*t₁ := by
    exact_mod_cast scale_dvd (s₁ := s₁) (s₃ := s₃) (u := t₁) (v := t₃) (by exact_mod_cast hst)
  obtain ⟨j, hj⟩ := scale_dvd hsj
  have he₀ : 0 < s₁*e := he ▸ Nat.mul_pos hg (hA.trans_le ht)
  refine ⟨e, Nat.pos_of_mul_pos_left he₀, Nat.le_of_mul_le_mul_left ?_ hs₀, ?_⟩
  · calc
      s₁*e = g*t₁ := he.symm
      _ ≤ g*(C*s₁) := Nat.mul_le_mul_left _ (hu.trans (Nat.mul_le_mul_left _ hs))
      _ = s₁*(C*g) := by ring
  have he' : (g : ℝ)*t₁ = s₁*e := by exact_mod_cast he
  have hj' : (g : ℝ)*j₁ = s₁*j := by exact_mod_cast hj
  have hscale : (s₁ : ℝ)*(g*x - e*y - j) = (g : ℝ)*(s₁*x - t₁*y - j₁) := by
    linear_combination y * he' + hj'
  rw [norm_sub_rev, ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    nsmul_eq_mul, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  apply (round_le _ j).trans
  rw [le_div_iff₀ (by positivity), ← mul_assoc, mul_comm _ (A : ℝ)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hs) (abs_nonneg _)) hD.le).trans
  rw [← abs_of_pos (Nat.cast_pos.mpr hs₀ : (0 : ℝ) < s₁), ← abs_mul, hscale,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg g), mul_assoc]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((le_div_iff₀ hD).mp herr)

/-- Packing projected onto denominators allows tags larger than the row.
Outside the zero arc reduce the tags modulo each denominator. Inside it,
a sufficiently narrow arc forces every tag to be a multiple of its row. -/
theorem pack_rows {F : ℕ} {W : ℝ} {z : (AddCircle (1:ℝ))} (hQ : 0 < Q) (hW : 0 ≤ W)
    (hrow : ∀ r ∈ S, 0 < r ∧ (r : ℝ) ≤ Q ∧ (a r).Coprime r)
    (htag : ∀ r ∈ S, ∃ e : ℕ, 0 < e ∧ e ≤ F ∧ ‖e • ratPoint id a r - z‖ ≤ W) :
    (S.card : ℝ) ≤ F + 4*W*Q^2 := by
  by_cases hw : 1 ≤ Q*(2*W)
  · have hi : S ⊆ Icc 1 ⌊Q⌋₊ := fun r hr =>
      mem_Icc.mpr ⟨(hrow r hr).1, Nat.le_floor (hrow r hr).2.1⟩
    have hc := card_le_card hi
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    apply ((Nat.cast_le.mpr hc).trans (Nat.floor_le hQ.le)).trans
    linarith only [mul_le_mul_of_nonneg_left hw hQ.le, hQ, (Nat.cast_nonneg F : (0 : ℝ) ≤ F)]
  have ho (r : ℕ) (hr : r ∈ S) : addOrderOf (ratPoint id a r) = r :=
    ratPoint_order (hrow r hr).1 (hrow r hr).2.2
  by_cases hz : ‖z‖ ≤ W
  · have hi : S ⊆ Icc 1 F := by
      intro r hr
      obtain ⟨hr₀, hrQ, _⟩ := hrow r hr
      obtain ⟨e, he₀, heF, he⟩ := htag r hr
      refine mem_Icc.mpr ⟨hr₀, le_trans (Nat.le_of_dvd he₀ ?_) heF⟩
      rw [← ho r hr, addOrderOf_dvd_iff_nsmul_eq_zero]
      by_contra hn
      have hd : addOrderOf (e • ratPoint id a r) ∣ r := (addOrderOf_smul_dvd e).trans (ho r hr).dvd
      have hf := addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hr₀)
      have hl := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf hn
      rw [nsmul_eq_mul] at hl
      have hu : ‖e • ratPoint id a r‖ ≤ 2*W := by
        rw [two_mul]
        exact (norm_le_norm_sub_add _ z).trans (add_le_add he hz)
      exact hw (hl.trans (mul_le_mul ((Nat.cast_le.mpr (Nat.le_of_dvd hr₀ hd)).trans hrQ)
        hu (norm_nonneg _) hQ.le))
    have hc := card_le_card hi
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_right (by positivity))
  choose! e he using htag
  let f (r : ℕ) := (r, e r % r)
  have hinj : Set.InjOn f S := fun _ _ _ _ h => congrArg Prod.fst h
  have harc (r : ℕ) (hr : r ∈ S) : ‖(e r % r) • ratPoint id a r - z‖ ≤ W := by
    have hm := mod_addOrderOf_nsmul (ratPoint id a r) (e r)
    rw [ho r hr] at hm
    rw [hm]
    exact (he r hr).2.2
  rw [← card_image_of_injOn hinj]
  apply packing (a := a) (z := z) hQ hW
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
    obtain ⟨hr₀, hrQ, hc⟩ := hrow r hr
    refine ⟨Nat.pos_of_ne_zero ?_, (Nat.mod_le _ _).trans (he r hr).2.1,
      Nat.mod_lt _ hr₀, hrQ, hc⟩
    intro hn
    have h := harc r hr
    change e r % r = 0 at hn
    rw [hn, zero_smul, zero_sub, norm_neg] at h
    exact hz h
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
    exact harc r hr

/-- Two integer lifts in one direction, at the fixed first and third marks. -/
def Partner (A C : ℕ) (D x y : ℝ) (s₁ s₃ : ℕ) : Prop :=
  ∃ t₁ ∈ Icc A (C*A), ∃ t₃ ∈ Icc A (C*A), ∃ j₁ j₃ : ℤ,
    s₁*t₃ = s₃*t₁ ∧ (s₁ : ℤ)*j₃ = s₃*j₁ ∧
    |s₁*x - t₁*y - j₁| ≤ 1/D ∧ |s₃*x - t₃*y - j₃| ≤ 1/D

/-- Below the integer gap, the determinant of the two label pairs alone
decides which branch to use. -/
theorem Partner.of_det (hsmall : (s₁ : ℝ) + s₃ < D)
    (ht₁ : t₁ ∈ Icc A (C*A)) (ht₃ : t₃ ∈ Icc A (C*A)) (hst : s₁*t₃ = s₃*t₁)
    (h₁ : |s₁*x - t₁*y - j₁| ≤ 1/D) (h₃ : |s₃*x - t₃*y - j₃| ≤ 1/D) :
    Partner A C D x y s₁ s₃ := by
  refine ⟨t₁, ht₁, t₃, ht₃, j₁, j₃, hst, ?_, h₁, h₃⟩
  let δ := (s₁ : ℤ)*j₃ - s₃*j₁
  have hD : 0 < D := lt_of_le_of_lt (by positivity) hsmall
  have he : (δ : ℝ) = s₃*(s₁*x - t₁*y - j₁) - s₁*(s₃*x - t₃*y - j₃) := by
    have hh : (s₁ : ℝ)*t₃ = s₃*t₁ := by exact_mod_cast hst
    unfold δ
    push_cast
    linear_combination -y * hh
  have hl : |(δ : ℝ)| < 1 := by
    rw [he]
    apply (abs_sub _ _).trans_lt
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg s₃ : (0 : ℝ) ≤ s₃),
      abs_of_nonneg (Nat.cast_nonneg s₁ : (0 : ℝ) ≤ s₁)]
    apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg s₃))
      (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg s₁))).trans_lt
    rw [← add_mul, ← mul_div_assoc, mul_one, div_lt_iff₀ hD, one_mul, add_comm]
    exact hsmall
  have hi : |δ| < 1 := by exact_mod_cast hl
  have hz : δ = 0 := by have := abs_lt.mp hi; omega
  exact sub_eq_zero.mp hz

/-- With perturbations only the partner row needs a drift bound. -/
theorem fibre_drift {θ : ℕ → ℝ} (hA : 0 < A) (hD : 0 < D) (hs : A ≤ s₁)
    (hQ : 0 < Q) (hρ : 0 ≤ ρ)
    (hrow : ∀ r ∈ S, 0 < r ∧ (r : ℝ) ≤ Q ∧ (a r).Coprime r)
    (hd : ∀ r ∈ S, ‖ratPoint id a r - (θ r : (AddCircle (1:ℝ)))‖ ≤ ρ)
    (hh : ∀ r ∈ S, Partner A C D x (θ r) s₁ s₃) :
    (S.card : ℝ) ≤ ((C*s₁.gcd s₃ : ℕ) : ℝ) +
      4*(((C*s₁.gcd s₃ : ℕ) : ℝ)*ρ + (s₁.gcd s₃ : ℝ)/(A*D))*Q^2 := by
  apply pack_rows (z := s₁.gcd s₃ • (x : (AddCircle (1:ℝ)))) hQ (by positivity) hrow
  intro r hr
  obtain ⟨_, ht, _, _, _, _, hst, hsj, herr, _⟩ := hh r hr
  obtain ⟨ht, hu⟩ := mem_Icc.mp ht
  obtain ⟨e, he, heF, heW⟩ := normalize hA hD hs ht hu hst hsj herr
  refine ⟨e, he, heF, (norm_sub_le_norm_sub_add_norm_sub _ (e • (θ r : (AddCircle (1:ℝ)))) _).trans
    (add_le_add ?_ heW)⟩
  rw [← smul_sub]
  exact norm_nsmul_le.trans (mul_le_mul (Nat.cast_le.mpr heF) (hd _ hr)
    (norm_nonneg _) (Nat.cast_nonneg _))

/-- Exact rational rows, including the diagonal. There is no divisor loss. -/
theorem fibre (hA : 0 < A) (hD : 0 < D) (hs : A ≤ s₁) (hQ : 0 < Q)
    (hrow : ∀ r ∈ S, 0 < r ∧ (r : ℝ) ≤ Q ∧ (a r).Coprime r)
    (hh : ∀ r ∈ S, Partner A C D (a q / (q : ℝ)) (a r / (r : ℝ)) s₁ s₃) :
    (S.card : ℝ) ≤ C*(s₁.gcd s₃ : ℝ) + 4*(s₁.gcd s₃ : ℝ)*Q^2/(A*D) := by
  apply (fibre_drift (θ := fun r => a r / (r : ℝ)) hA hD hs hQ le_rfl hrow
    (fun r _ => by simp [ratPoint]) hh).trans_eq
  rw [Nat.cast_mul]
  ring

/-- All partner denominators, counting a row once regardless of its witnesses. -/
noncomputable def partners (a : ℕ → ℕ) (q s₁ s₃ A C : ℕ) (D Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter fun r => (a r).Coprime r ∧
    Partner A C D (a q / (q : ℝ)) (a r / (r : ℝ)) s₁ s₃

theorem card_partners (a : ℕ → ℕ) (q s₃ C : ℕ)
    (hA : 0 < A) (hD : 0 < D) (hs : A ≤ s₁) (hQ : 0 < Q) :
    ((partners a q s₁ s₃ A C D Q).card : ℝ) ≤
      C*(s₁.gcd s₃ : ℝ) + 4*(s₁.gcd s₃ : ℝ)*Q^2/(A*D) := by
  apply fibre (a := a) (q := q) hA hD hs hQ
  · intro r hr
    obtain ⟨hr, hc, _⟩ := mem_filter.mp hr
    obtain ⟨hl, hu⟩ := mem_Icc.mp hr
    exact ⟨hl, (Nat.cast_le.mpr hu).trans (Nat.floor_le hQ.le), hc⟩
  · exact fun _ hr => (mem_filter.mp hr).2.2

/-- The divisor form of the bound in Section 4. -/
theorem card_partners_divisors (a : ℕ → ℕ) (q s₃ : ℕ)
    (hA : 0 < A) (hD : 0 < D) (hs : s₁ ∈ Icc A (C*A)) (hQ : 0 < Q) :
    ((partners a q s₁ s₃ A C D Q).card : ℝ) ≤ ((s₁.gcd s₃).divisors.card : ℝ) *
      (C*(s₁.gcd s₃ : ℝ) + 4*C*(s₁.gcd s₃ : ℝ)*Q^2/(A*D)) := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hs
  have hC : 1 ≤ C := Nat.le_of_mul_le_mul_right (by rw [one_mul]; exact hl.trans hu) hA
  have hg := Nat.gcd_pos_of_pos_left s₃ (hA.trans_le hl)
  have hd : (1 : ℝ) ≤ (s₁.gcd s₃).divisors.card := Nat.one_le_cast.mpr
    (card_pos.mpr ⟨_, Nat.mem_divisors.mpr ⟨dvd_refl _, hg.ne'⟩⟩)
  apply (card_partners a q s₃ C hA hD hl hQ).trans
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hd)
  have hc : (4 : ℝ) ≤ 4*C := le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.mpr hC)
  gcongr


end Worst23.Dependent
