import Conjectures.Goldbach.Ogp12ErdosDistinct.ShortGeometry

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

variable {X R Y T D F Z P σ : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ}
  {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {t : ℝ × ℝ}

structure RowsRange (R Y D F Z P σ : ℝ) : Prop where
  saving : 1 ≤ Z
  loss : 64 * Z ≤ F
  side : F ^ 2 ≤ Real.sqrt Y
  narrow : 6 * F ^ 2 * D * R ^ 2 < 1
  close : 10 * D * Real.sqrt Y * R * F ^ 4 < 1
  order : R * F ^ 4 ≤ P
  error : 32 * D * Z ≤ σ * Real.sqrt Y * R
  divisors : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ F ^ 2 * R * R → tau n ≤ F

lemma half_floor {x : ℝ} (hx : 1 ≤ x) : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have h₁ : 1 ≤ (⌊x⌋₊ : ℝ) := Nat.one_le_cast.mpr (Nat.floor_pos.mpr hx)
  linarith [Nat.lt_floor_add_one x]

lemma row_losses {B : ℝ} (hz : 1 ≤ Z) (hf : 64 * Z ≤ F) (hb : F ^ 2 ≤ B) :
    0 < ⌊B / (4 * Z)⌋₊ ∧
    (↑(2 * (⌊F⌋₊ * ((2 * ⌊B⌋₊ / ⌊F ^ 2⌋₊ + 1) * (2 * ⌊B⌋₊ + 1)))) : ℝ) ≤ B ^ 2 / Z ∧
    (↑(⌊B / (4 * Z)⌋₊ * (2 * ⌊B⌋₊ + 1)) : ℝ) ≤ B ^ 2 / Z := by
  have hp : 0 < Z := by linarith
  have hF : 1 ≤ F := by linarith
  have hF' := one_le_pow₀ hF (n := 2)
  have hB := hF'.trans hb
  have hB' : 0 < B := by linarith
  have hl : 1 ≤ B / (4 * Z) := (one_le_div (by positivity)).mpr (by nlinarith)
  have he : (↑(2 * ⌊B⌋₊ + 1) : ℝ) ≤ 3 * B := by push_cast; linarith [Nat.floor_le hB'.le]
  have hh : 0 < (⌊F ^ 2⌋₊ : ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hF')
  have hq : (↑(2 * ⌊B⌋₊ / ⌊F ^ 2⌋₊ + 1) : ℝ) ≤ 5 * B / F ^ 2 := by
    rw [Nat.cast_add, Nat.cast_one]
    refine (add_le_add_left Nat.cast_div_le _).trans ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    have hdiv : 2 * (⌊B⌋₊ : ℝ) / ⌊F ^ 2⌋₊ * F ^ 2 ≤ 4 * B := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hh]
      nlinarith only [mul_le_mul_of_nonneg_left (half_floor hF') hB'.le,
        mul_le_mul_of_nonneg_right (Nat.floor_le hB'.le) (sq_nonneg F)]
    linarith
  refine ⟨Nat.floor_pos.mpr hl, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul]
    refine le_trans (show _ ≤ 2 * (F * (5 * B / F ^ 2 * (3 * B))) by
      gcongr; exact Nat.floor_le (by linarith)) ?_
    have hfp : 0 < F := by linarith
    field_simp; linarith
  · rw [Nat.cast_mul]
    refine (mul_le_mul (Nat.floor_le (by positivity)) he (by positivity) (by positivity)).trans ?_
    field_simp; norm_num

lemma incident_approx (p : Packet X R Y T D Q c W f) {w : ℤ × ℤ} (hi : incident Q D w t) :
    ∃ r : ℚ, r.den ≤ ⌊R⌋₊ ∧ |t.1 * (turn w).1 + t.2 * (turn w).2 - r| ≤ 2 * D / R := by
  obtain ⟨q, hq, hh⟩ := hi
  obtain ⟨a, ha⟩ := near_turn.mp hh
  have hq' := p.pos q hq
  have hr := p.radius
  have hq₀ : 0 < (q : ℝ) := by positivity
  refine ⟨(a : ℚ) / q, (Nat.le_of_dvd hq' (Int.natCast_dvd_natCast.mp (by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd a q))).trans
      (Nat.le_floor (p.moduli q hq).1.2), ?_⟩
  push_cast
  rw [sub_div' hq₀.ne', abs_div, abs_of_pos hq₀, mul_comm _ (q : ℝ)]
  refine (div_le_div_of_nonneg_right ha hq₀.le).trans ((div_le_div_iff₀ hq₀ hr).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (p.moduli q hq).1.1 p.width.le]

theorem rows_scarce (p : Packet X R Y T D Q c W f) (b : RowsRange R Y D F Z P σ) :
    scarce (Y / Z) D Q W (covered P σ) := by
  intro t ht hn
  let S := W.filter fun w => incident Q D w t
  let B := Real.sqrt Y
  let H := ⌊F ^ 2⌋₊
  let L := ⌊B / (4 * Z)⌋₊
  let δ := 2 * D / R
  change (S.card : ℝ) ≤ _
  by_contra! hc
  apply hn
  have hr := p.radius
  have hd := p.width
  have hz : 0 < Z := by linarith [b.saving]
  have hf : 1 ≤ F := by linarith [b.loss, b.saving]
  have hF := one_le_pow₀ hf (n := 2)
  have hb : 1 ≤ B := hF.trans b.side
  have hB : 0 < B := by linarith
  have hh := Nat.floor_pos.mpr hF
  have hδ : 0 < δ := by unfold δ; positivity
  have hf' := Nat.floor_le (sq_nonneg F)
  have hR := Nat.floor_le hr.le
  have hnr : 3 * (H : ℝ) * δ * ⌊R⌋₊ ^ 3 < 1 := by
    refine lt_of_le_of_lt ?_ b.narrow
    calc
      _ ≤ 3 * F ^ 2 * δ * R ^ 3 := by unfold H; gcongr
      _ = _ := by unfold δ; field_simp; ring
  have hord : (↑(⌊R⌋₊ * H * H) : ℝ) ≤ R * F ^ 4 := by
    rw [Nat.cast_mul, Nat.cast_mul, show R * F ^ 4 = R * F ^ 2 * F ^ 2 by ring]
    unfold H; gcongr
  have hclose : (2 * δ * ⌊B⌋₊ + 2 * δ * ⌊B⌋₊ + δ) * ↑(⌊R⌋₊ * H * H) * ⌊R⌋₊ < 1 := by
    refine lt_of_le_of_lt ?_ b.close
    have he : 2 * δ * ⌊B⌋₊ + 2 * δ * ⌊B⌋₊ + δ ≤ 5 * δ * B := by
      nlinarith [mul_le_mul_of_nonneg_left (Nat.floor_le hB.le) hδ.le]
    calc
      _ ≤ 5 * δ * B * (R * F ^ 4) * R := by gcongr
      _ = _ := by unfold δ B; field_simp; ring
  have hdiv (n : ℕ) (hn : 0 < n) (h : n ≤ H * ⌊R⌋₊ * ⌊R⌋₊) : n.divisors.card ≤ ⌊F⌋₊ := by
    apply Nat.le_floor; apply b.divisors n hn
    refine (Nat.cast_le.mpr h).trans ?_
    unfold H; push_cast; gcongr
  have hxy (w : ℤ × ℤ) (hw : w ∈ S) : |(turn w).1| ≤ (⌊B⌋₊ : ℤ) ∧ |(turn w).2| ≤ (⌊B⌋₊ : ℤ) := by
    have h {a : ℤ} (ha : |(a : ℝ)| ≤ B) : |a| ≤ (⌊B⌋₊ : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast Nat.le_floor (by simpa using ha : (a.natAbs : ℝ) ≤ B)
    have he := turn_coords (p.norms w (mem_filter.mp hw).1).2.1
    exact ⟨h he.1, h he.2⟩
  choose! r hden he using fun w (hw : w ∈ S) => incident_approx p (show incident Q D w t from (mem_filter.mp hw).2)
  obtain ⟨hl, h₁, h₂⟩ := row_losses b.saving b.loss b.side
  rw [Real.sq_sqrt p.norm] at h₁ h₂
  obtain ⟨u, hu, hu', a, v, ha, hv, _⟩ := direction_covering S (fun w => (turn w).1)
    (fun w => (turn w).2) r hδ.le hnr hclose hh (Nat.floor_pos.mpr hf) hdiv turn_injective.injOn
    (fun w hw => (hxy w hw).1) (fun w hw => (hxy w hw).2) hden he
    (by exact_mod_cast h₁.trans_lt hc) hl (by exact_mod_cast h₂.trans_lt hc)
  have hl' : 1 ≤ B / (4 * Z) := (one_le_div (by positivity)).mpr (by
    have h : F ^ 2 ≤ B := b.side
    nlinarith [b.loss])
  have hl₀ : 0 < (L : ℝ) := Nat.cast_pos.mpr hl
  have hσ : 2 * δ ≤ σ * L := by
    have hσ : 0 < σ := pos_of_mul_pos_left (pos_of_mul_pos_left
      ((by positivity : 0 < 32 * D * Z).trans_le b.error) hr.le) hB.le
    have hB' : B ≤ 8 * L * Z := by linarith only [(div_le_iff₀ (by positivity : 0 < 4 * Z)).mp (half_floor hl')]
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 8 * Z * R)).mp
    have he' : 2 * δ * (8 * Z * R) = 32 * D * Z := by unfold δ; field_simp; ring
    rw [he']; apply b.error.trans
    change σ * B * R ≤ _
    linarith only [mul_le_mul_of_nonneg_left hB' (by positivity : 0 ≤ σ * R)]
  refine ⟨ht, u, hu, (Nat.cast_le.mpr hu').trans (hord.trans b.order), (a / (u : ℝ), v / (u : ℝ)), ?_, ?_⟩
  · exact ⟨⟨a, by dsimp; field_simp⟩, ⟨v, by dsimp; field_simp⟩⟩
  · exact max_le ((mul_le_mul_iff_left₀ hl₀).mp (ha.trans hσ)) ((mul_le_mul_iff_left₀ hl₀).mp (hv.trans hσ))

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
