import Mathlib

namespace KcSameLargest

/- The spacing argument is shared with KCSevenMinor.primitive_strip_card. -/
private theorem card_le_of_separated {Point : Type*} (S : Finset Point)
    (f : Point → ℝ) {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hbounds : ∀ z ∈ S, a ≤ f z ∧ f z ≤ b)
    (hsep : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → δ ≤ |f w - f v|) :
    (S.card : ℝ) ≤ 1 + (b - a) / δ := by
  classical
  let scaled (z : Point) := (f z - a) / δ
  let index (z : Point) := ⌊scaled z⌋₊
  have hnonneg {z : Point} (hz : z ∈ S) : 0 ≤ scaled z :=
    div_nonneg (sub_nonneg.mpr (hbounds z hz).1) hδ.le
  have hindex : (S.image index) ⊆ Finset.range (⌊(b - a) / δ⌋₊ + 1) := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    have h := Nat.floor_le_floor (div_le_div_of_nonneg_right
      (sub_le_sub_right (hbounds z hz).2 a) hδ.le)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  have hinj : Set.InjOn index (S : Set Point) := by
    intro v hv w hw h
    by_contra hne
    have hv1 := Nat.floor_le (hnonneg hv)
    have hv2 := Nat.lt_floor_add_one (scaled v)
    have hw1 := Nat.floor_le (hnonneg hw)
    have hw2 := Nat.lt_floor_add_one (scaled w)
    change ⌊scaled v⌋₊ = ⌊scaled w⌋₊ at h
    rw [h] at hv1 hv2
    have hdiff : |scaled w - scaled v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff' : |f w - f v| / δ < 1 := by
      simpa only [scaled, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ] using hdiff
    have hle := hsep v hv w hw hne
    have hlt := (div_lt_iff₀ hδ).mp hdiff'
    linarith
  have hcard : S.card ≤ ⌊(b - a) / δ⌋₊ + 1 := by
    calc
      S.card = (S.image index).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (⌊(b - a) / δ⌋₊ + 1)).card := Finset.card_le_card hindex
      _ = _ := Finset.card_range _
  have hfloor := Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hδ.le)
  exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ ⌊(b - a) / δ⌋₊ + 1).trans (by linarith)

private theorem card_le_mul_of_fiberwise {I J : Type*} [DecidableEq J]
    (S : Finset I) (f : I → J) (A B : ℝ) (hB : 0 ≤ B)
    (himage : ((S.image f).card : ℝ) ≤ A)
    (hfibre : ∀ q ∈ S.image f, ((S.filter (fun a => f a = q)).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ A * B := by
  rw [Finset.card_eq_sum_card_fiberwise (fun a ha => Finset.mem_image_of_mem f ha), Nat.cast_sum]
  calc
    _ ≤ ∑ _q ∈ S.image f, B := Finset.sum_le_sum hfibre
    _ = ((S.image f).card : ℝ) * B := by simp
    _ ≤ A * B := mul_le_mul_of_nonneg_right himage hB

private theorem card_fibre_eq_image_snd (S : Finset (ℕ × ℕ)) (a : ℕ) :
    (S.filter (fun p => p.1 = a)).card =
      ((S.filter (fun p => p.1 = a)).image Prod.snd).card := by
  symm
  apply Finset.card_image_of_injOn
  intro p hp q hq h
  exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h

private theorem card_le_one_add_of_nat_width (S : Finset ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hw : ∀ x ∈ S, ∀ y ∈ S, |(y : ℝ) - (x : ℝ)| ≤ D) :
    (S.card : ℝ) ≤ 1 + D := by
  by_cases hn : S.Nonempty
  · let a := S.min' hn
    have ha : a ∈ S := S.min'_mem hn
    have hbounds (z : ℕ) (hz : z ∈ S) : (a : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ a + D := by
      have hmin : (a : ℝ) ≤ z := by exact_mod_cast S.min'_le z hz
      have hc := hw a ha z hz
      rw [abs_of_nonneg (sub_nonneg.mpr hmin)] at hc
      exact ⟨hmin, by linarith⟩
    have hsep (x : ℕ) (_ : x ∈ S) (y : ℕ) (_ : y ∈ S) (hxy : x ≠ y) :
        (1 : ℝ) ≤ |(y : ℝ) - (x : ℝ)| := by
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hh : (x : ℝ) + 1 ≤ y := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hh : (y : ℝ) + 1 ≤ x := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonpos (by linarith)]
        linarith
    simpa using card_le_of_separated S (fun z => (z : ℝ)) (δ := 1) (by norm_num)
      (by linarith) hbounds hsep
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    linarith

/-- Count pairs with a small nonzero second coordinate, using (C.21) and the
consequence of (G1♯) that bounds `|τz - 1|` below. -/
theorem card_small_fibre (S : Finset (ℕ × ℕ))
    (Y : ℝ) (hY : 1 ≤ Y) (e b b' : ℕ) (he : 0 < e) (u : ℤ) (τ : ℝ)
    (τv : ℕ × ℕ → ℝ)
    (hsmall : |(u : ℝ)| ≤ Y ^ (39 / 100 : ℝ))
    (hsep : Y ^ (-51 / 100 : ℝ) / e ≤ |τ - 1|)
    (hE : ∀ p ∈ S, (e : ℝ) / 2 ≤ (p.1 : ℝ) ∧ p.1 < 2 * e)
    (hτ : ∀ p ∈ S, 0 ≤ τv p ∧ τv p ≤ 16)
    (hEq : ∀ p ∈ S, (u : ℝ) * τv p =
      (e : ℝ) * b * τ - (p.1 : ℝ) * b' + (1 - τ) * e * (p.1 : ℝ) * p.2) :
    (S.card : ℝ) ≤ 2 * e + 64 * Y ^ (9 / 10 : ℝ) := by
  have heR : 0 < (e : ℝ) := Nat.cast_pos.mpr he
  have hy0 := zero_lt_one.trans_le hY
  let D := 32 * Y ^ (9 / 10 : ℝ) / (e : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 < Y ^ (-51 / 100 : ℝ) * e / 2 := by positivity
  have hWidth (a : ℕ × ℕ) (ha : a ∈ S) (c : ℕ × ℕ) (hc : c ∈ S) (heq : a.1 = c.1) :
      |(c.2 : ℝ) - (a.2 : ℝ)| ≤ D := by
    have haEq := hEq a ha
    have hcEq := hEq c hc
    rw [← heq] at hcEq
    have hDiff : (1 - τ) * e * (a.1 : ℝ) * ((c.2 : ℝ) - (a.2 : ℝ)) =
        (u : ℝ) * (τv c - τv a) := by linear_combination haEq - hcEq
    have hτv : |τv c - τv a| ≤ 16 := abs_le.mpr ⟨by linarith [hτ a ha, hτ c hc],
      by linarith [hτ a ha, hτ c hc]⟩
    have hAbs := congrArg abs hDiff
    simp only [abs_mul, abs_of_nonneg heR.le, abs_of_nonneg (show (0 : ℝ) ≤ (a.1 : ℝ) by positivity)] at hAbs
    have hgap : Y ^ (-51 / 100 : ℝ) ≤ |1 - τ| * e := by
      rw [abs_sub_comm]
      exact (div_le_iff₀ heR).mp hsep
    have hfactor : Y ^ (-51 / 100 : ℝ) * e / 2 ≤ |1 - τ| * e * (a.1 : ℝ) := by
      rw [mul_div_assoc]
      exact mul_le_mul hgap (hE a ha).1 (by positivity) (by positivity)
    apply le_of_mul_le_mul_left _ hF
    calc
      _ ≤ |1 - τ| * e * (a.1 : ℝ) * |(c.2 : ℝ) - (a.2 : ℝ)| :=
        mul_le_mul_of_nonneg_right hfactor (abs_nonneg _)
      _ = |(u : ℝ)| * |τv c - τv a| := hAbs
      _ ≤ Y ^ (39 / 100 : ℝ) * 16 := mul_le_mul hsmall hτv (abs_nonneg _) (by positivity)
      _ = (Y ^ (-51 / 100 : ℝ) * e / 2) * D := by
        have heq : Y ^ (39 / 100 : ℝ) = Y ^ (-51 / 100 : ℝ) * Y ^ (9 / 10 : ℝ) := by
          rw [← Real.rpow_add hy0]
          norm_num
        rw [heq]
        dsimp only [D]
        field_simp
        ring
  have himage : ((S.image Prod.fst).card : ℝ) ≤ 2 * e := by
    have hsub : S.image Prod.fst ⊆ Finset.range (2 * e) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hE p hp).2
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have hfibre (a : ℕ) (_ : a ∈ S.image Prod.fst) :
      ((S.filter (fun p => p.1 = a)).card : ℝ) ≤ 1 + D := by
    rw [card_fibre_eq_image_snd]
    refine card_le_one_add_of_nat_width _ D hD ?_
    intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact hWidth p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1
      ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  have hcard := card_le_mul_of_fiberwise S Prod.fst (2 * e) (1 + D) (by positivity) himage hfibre
  exact hcard.trans_eq (by dsimp [D]; field_simp; ring)

private theorem card_le_of_mod_class (S : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (R : ℝ) (hR : 0 ≤ R) (hsize : ∀ a ∈ S, (a : ℝ) ≤ R)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, (a : ℤ) ≡ (b : ℤ) [ZMOD n]) :
    (S.card : ℝ) ≤ 1 + R / n := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simpa only [sub_zero] using card_le_of_separated S (fun a => (a : ℝ)) hnR hR
    (fun a ha => ⟨Nat.cast_nonneg _, hsize a ha⟩) (fun a ha b hb hab => by
      have hne : (b : ℤ) - (a : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
      have hd := Int.modEq_iff_dvd.mp (hmod a ha b hb)
      have h := Int.natAbs_le_of_dvd_ne_zero hd hne
      rw [Int.natAbs_natCast] at h
      calc
        (n : ℝ) ≤ (((b : ℤ) - (a : ℤ)).natAbs : ℝ) := by exact_mod_cast h
        _ = |(b : ℝ) - (a : ℝ)| := by
          simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast])

private theorem coprime_coeff_of_determinant (e E b b' s : ℕ) (u j x : ℤ)
    (hju : Int.gcd u j = 1) (he : e.Coprime (E * b')) (hE : E.Coprime (e * b))
    (hEq : u * x = j * (e : ℤ) * b - (E : ℤ) * b' + (1 - j) * e * E * s) :
    u.natAbs.Coprime (e * E) := by
  apply Nat.Coprime.mul_right
  · let t := u.natAbs.gcd e
    have htU : t ∣ u.natAbs := Nat.gcd_dvd_left _ _
    have hte : t ∣ e := Nat.gcd_dvd_right _ _
    have htu : (t : ℤ) ∣ u := Int.natCast_dvd.mpr htU
    have hte' : (t : ℤ) ∣ (e : ℤ) := Int.natCast_dvd_natCast.mpr hte
    have hEq' : (E : ℤ) * b' = (j * (b : ℤ)) * e + ((1 - j) * (E : ℤ) * s) * e - u * x := by
      linear_combination hEq
    have htEb : t ∣ E * b' := by
      apply Int.natCast_dvd_natCast.mp
      push_cast
      rw [hEq']
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hte' _) (dvd_mul_of_dvd_right hte' _))
        (dvd_mul_of_dvd_left htu _)
    change t = 1
    exact Nat.dvd_one.mp (he.gcd_eq_one ▸ Nat.dvd_gcd hte htEb)
  · let t := u.natAbs.gcd E
    have htU : t ∣ u.natAbs := Nat.gcd_dvd_left _ _
    have htE : t ∣ E := Nat.gcd_dvd_right _ _
    have htu : (t : ℤ) ∣ u := Int.natCast_dvd.mpr htU
    have htE' : (t : ℤ) ∣ (E : ℤ) := Int.natCast_dvd_natCast.mpr htE
    have hEq' : j * (e : ℤ) * b = u * x + (E : ℤ) * b' - ((1 - j) * e * s) * E := by
      linear_combination -hEq
    have htab : (t : ℤ) ∣ j * (e : ℤ) * b := by
      rw [hEq']
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_left htu _) (dvd_mul_of_dvd_left htE' _))
        (dvd_mul_of_dvd_right htE' _)
    have htj : t ∣ j.natAbs := (hE.of_dvd_left htE).dvd_of_dvd_mul_right
      (by simpa [Int.natAbs_mul, mul_assoc] using Int.natCast_dvd.mp htab)
    change t = 1
    exact Nat.dvd_one.mp (hju ▸ Nat.dvd_gcd htU htj)

/-- For a fixed position, the affine determinant identity (C.20) restricts each
coordinate of `(e', s)` to a residue class in the respective interval. -/
theorem card_large_fibre (S : Finset (ℕ × ℕ)) (Y : ℝ) (hY : 1 ≤ Y)
    (e b b' : ℕ) (he : 0 < e) (hb' : 0 < b') (u j : ℤ) (hu : u ≠ 0) (hju : Int.gcd u j = 1)
    (x : ℕ × ℕ → ℤ) (heb' : e.Coprime b')
    (hE : ∀ p ∈ S, p.1 ≤ 2 * e ∧ e.Coprime (p.1 * b') ∧ p.1.Coprime (e * b))
    (hs : ∀ p ∈ S, (p.2 : ℝ) ≤ 4 * Y / e)
    (hEq : ∀ p ∈ S, u * x p =
      j * (e : ℤ) * b - (p.1 : ℤ) * b' + (1 - j) * e * (p.1 : ℤ) * p.2) :
    (S.card : ℝ) ≤ 1 + 2 * e + (4 * Y / e) * ((Int.gcd u (j - 1) : ℝ) / |(u : ℝ)|) +
      8 * Y * (b.gcd b' : ℝ) / |(u : ℝ)| := by
  let U := u.natAbs
  let m := Int.gcd u (j - 1)
  let d := m.gcd b'
  have hU : 0 < U := Int.natAbs_pos.mpr hu
  have hm : 0 < m := Int.gcd_pos_of_ne_zero_left _ hu
  have hd : 0 < d := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hm.ne')
  have hmU : m ∣ U := Nat.gcd_dvd_left _ _
  have hdm : d ∣ m := Nat.gcd_dvd_left _ _
  have hdb' : d ∣ b' := Nat.gcd_dvd_right _ _
  have hmle : m ≤ U := Nat.le_of_dvd hU hmU
  have hdle : d ≤ m := Nat.le_of_dvd hm hdm
  have hUReal : (U : ℝ) = |(u : ℝ)| := by rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  have hmReal : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdReal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have heReal : 0 < (e : ℝ) := Nat.cast_pos.mpr he
  have hUpos : 0 < (U : ℝ) := Nat.cast_pos.mpr hU
  have hy0 := zero_lt_one.trans_le hY
  have hmDivU : (↑(U / m) : ℝ) = (U : ℝ) / m := Nat.cast_div hmU hmReal.ne'
  have hdDivm : (↑(m / d) : ℝ) = (m : ℝ) / d := Nat.cast_div hdm hdReal.ne'
  have hcongr (p : ℕ × ℕ) (hp : p ∈ S) :
      ((e : ℤ) * b) ≡ ((p.1 : ℤ) * b') [ZMOD m] := by
    apply Int.modEq_iff_dvd.mpr
    have hmj : (m : ℤ) ∣ j - 1 := Int.gcd_dvd_right _ _
    have hmu : (m : ℤ) ∣ u := Int.gcd_dvd_left _ _
    have heq : (p.1 : ℤ) * b' - (e : ℤ) * b =
        (j - 1) * ((e : ℤ) * b - (e : ℤ) * (p.1 : ℤ) * p.2) - u * x p := by
      linear_combination hEq p hp
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left hmj _) (dvd_mul_of_dvd_left hmu _)
  have hdg (p : ℕ × ℕ) (hp : p ∈ S) : d ∣ b.gcd b' := by
    have hdEb : d ∣ e * b := by
      apply Int.natCast_dvd_natCast.mp
      push_cast
      have hdE : (d : ℤ) ∣ (p.1 : ℤ) * b' :=
        dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdb') _
      have hdsub := (Int.natCast_dvd_natCast.mpr hdm).trans (Int.modEq_iff_dvd.mp (hcongr p hp))
      simpa only [sub_sub_cancel] using dvd_sub hdE hdsub
    exact Nat.dvd_gcd ((heb'.symm.of_dvd_left hdb').dvd_of_dvd_mul_left hdEb) hdb'
  have hEcount : ((S.image Prod.fst).card : ℝ) ≤ 1 + (2 * (e : ℝ) * d) / m := by
    have hgcdNat : Int.gcd (m : ℤ) (b' : ℤ) = d := Int.gcd_natCast_natCast _ _
    have hc := card_le_of_mod_class (S.image Prod.fst) (m / d) (Nat.div_pos hdle hd)
      (2 * e) (by positivity) (fun a ha => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        exact_mod_cast (hE p hp).1) (by
        intro a ha b hb
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
        have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
        have hh := Int.ModEq.cancel_right_div_gcd hmZ ((hcongr p hp).symm.trans (hcongr q hq))
        rw [hgcdNat, ← Int.natCast_ediv] at hh
        exact hh)
    rwa [hdDivm, div_div_eq_mul_div] at hc
  have hclass (p : ℕ × ℕ) (hp : p ∈ S) :
      (((1 - j) * (e : ℤ) * (p.1 : ℤ)) * (p.2 : ℤ)) ≡
        ((p.1 : ℤ) * b' - j * (e : ℤ) * b) [ZMOD U] := by
    apply Int.modEq_iff_dvd.mpr
    apply Int.natAbs_dvd.mpr
    have hEq' : (p.1 : ℤ) * b' - j * (e : ℤ) * b - (1 - j) * (e : ℤ) * (p.1 : ℤ) * p.2 =
        -u * x p := by linear_combination hEq p hp
    rw [hEq']
    exact dvd_mul_of_dvd_left (dvd_neg.mpr dvd_rfl) _
  have hscount (E : ℕ) (hE' : E ∈ S.image Prod.fst) :
      ((S.filter (fun p => p.1 = E)).card : ℝ) ≤ 1 + (4 * Y / e) * ((m : ℝ) / U) := by
    rw [card_fibre_eq_image_snd]
    obtain ⟨p, hp, hpE⟩ := Finset.mem_image.mp hE'
    have hCop : U.Coprime (e * E) := by
      rw [← hpE]
      exact coprime_coeff_of_determinant e p.1 b b' p.2 u j (x p) hju
        (hE p hp).2.1 (hE p hp).2.2 (hEq p hp)
    have hgcdInt : Int.gcd (U : ℤ) ((1 - j) * (e : ℤ) * (E : ℤ)) = m := by
      change U.gcd (((1 - j) * (e : ℤ) * (E : ℤ)).natAbs) = m
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        mul_assoc, ← neg_sub j 1, Int.natAbs_neg]
      exact hCop.symm.gcd_mul_right_cancel_right _
    have hc := card_le_of_mod_class ((S.filter (fun p => p.1 = E)).image Prod.snd)
      (U / m) (Nat.div_pos hmle hm)
      (4 * Y / e) (by positivity) (fun s hs' => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs'
        exact hs q (Finset.mem_filter.mp hq).1) (by
        intro a ha b hb
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
        have hc₁ := hclass v (Finset.mem_filter.mp hv).1
        have hc₂ := hclass w (Finset.mem_filter.mp hw).1
        rw [(Finset.mem_filter.mp hv).2] at hc₁
        rw [(Finset.mem_filter.mp hw).2] at hc₂
        have hUZ : 0 < (U : ℤ) := by exact_mod_cast hU
        have hh := Int.ModEq.cancel_left_div_gcd hUZ (hc₁.trans hc₂.symm)
        rw [hgcdInt, ← Int.natCast_ediv] at hh
        exact hh)
    rwa [hmDivU, div_div_eq_mul_div, mul_div_assoc] at hc
  have hcount := card_le_mul_of_fiberwise S Prod.fst _ _ (by positivity) hEcount hscount
  by_cases hn : S.Nonempty
  · obtain ⟨p, hp⟩ := hn
    have hdgR : (d : ℝ) ≤ (b.gcd b' : ℝ) := by
      have hBg : 0 < b.gcd b' := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hb'.ne')
      exact_mod_cast Nat.le_of_dvd hBg (hdg p hp)
    rw [← hUReal]
    have hfirst : 2 * (e : ℝ) * d / m ≤ 2 * e := (div_le_iff₀ hmReal).mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hdle) (by positivity))
    have hlast : 8 * Y * d / U ≤ 8 * Y * (b.gcd b' : ℝ) / U :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdgR (by positivity)) hUpos.le
    refine hcount.trans ?_
    calc
      _ = 1 + 2 * (e : ℝ) * d / m + (4 * Y / e) * ((m : ℝ) / U) + 8 * Y * d / U := by
        field_simp
        ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl hfirst) le_rfl) hlast
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero]
    positivity

end KcSameLargest
