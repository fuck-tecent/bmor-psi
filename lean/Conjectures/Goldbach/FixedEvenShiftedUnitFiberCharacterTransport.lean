import Mathlib

private theorem shift_eq_of_lt {a b m : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ℤ) ≡ b [ZMOD m]) : a = b := by
  have e : a % m = b % m := Int.natCast_modEq_iff.mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e

private theorem shift_phase (J b n s v y : ℕ) (k A : ℤ)
    (hJ : 0 < J) (hb : 0 < b) (hn : 0 < n) (hs : 0 < s)
    (h : (J : ℤ) * v + (n : ℤ) * s * A ≡ y [ZMOD (↑J : ℤ) * ↑(b*n*s)]) :
    let E := fun (d : ℕ) (u : ℤ) =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) / (d : ℂ))
    E (J*(b*n*s)) (k*y) = E (J*b) (k*A) * E (b*n*s) (k*v) := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp h
  dsimp only
  rw [ht, ← Complex.exp_add]
  have hp := Complex.exp_int_mul_two_pi_mul_I (k*t)
  conv_rhs => rw [← mul_one (Complex.exp _), ← hp, ← Complex.exp_add]
  congr 1
  push_cast
  have hJ0 : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  field_simp
  ring

theorem Conjectures.Goldbach.FixedEvenShiftedUnitFiberCharacterTransport : (by
  classical
  exact ∀ (J b n s : ℕ) (l k : ℤ) (W : ℤ → ℂ),
    0 < J → 0 < b → 0 < n → 0 < s →
    let c := b*n*s
    Nat.Coprime J c → Nat.Coprime b s →
    (b : ℤ) ∣ (s : ℤ)*l-1 →
    let z := fun y : ℕ => (y : ℤ)-(n : ℤ)*s*l
    let E := fun (d : ℕ) (v : ℤ) =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) / (d : ℂ))
    (∑ y ∈ (Finset.range (J*c)).filter (fun y : ℕ =>
        y % J = n % J ∧ Int.gcd (z y) (c : ℤ) = 1),
      W (z y % (c : ℤ)) * E (J*c) (k*y)) =
    E (J*b) (k * Int.gcdA (s : ℤ) (↑(J*b) : ℤ)) *
      ∑ v ∈ (Finset.range c).filter (fun v : ℕ => Nat.Coprime v c),
        W (((J : ℤ)*v) % (c : ℤ)) * E c (k*v)) := by
  classical
  intro J b n s l k W hJ hb hn hs c hJc hbs hl z E
  let A := Int.gcdA (s : ℤ) (↑(J*b) : ℤ)
  let D := (n : ℤ) * s * A
  have hc : 0 < c := Nat.mul_pos (Nat.mul_pos hb hn) hs
  have hJs : Nat.Coprime J s := Nat.Coprime.of_dvd_right (dvd_mul_left s (b*n)) hJc
  have hsJb : Nat.Coprime s (J*b) := hJs.symm.mul_right hbs.symm
  have hA : (s : ℤ) * A ≡ 1 [ZMOD (↑J : ℤ) * b] := by
    rw [← Nat.cast_mul]
    have h := Int.gcd_a_modEq s (J*b)
    rw [hsJb.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hD : D ≡ n [ZMOD J] := by
    simpa only [D, mul_assoc, mul_one] using (hA.of_mul_right (↑b : ℤ)).mul_left (↑n : ℤ)
  have hla : A ≡ l [ZMOD b] := by
    have hl' : (1 : ℤ) ≡ (s : ℤ) * l [ZMOD b] := Int.modEq_iff_dvd.mpr hl
    calc
      A ≡ (s : ℤ) * l * A [ZMOD b] := by simpa only [one_mul] using hl'.mul_right A
      _ = (s : ℤ) * A * l := by ring
      _ ≡ l [ZMOD b] := by
        simpa only [one_mul] using (hA.of_mul_left (↑J : ℤ)).mul_right l
  have hDc : D ≡ (n : ℤ) * s * l [ZMOD c] := by
    have he : (c : ℤ) = (n : ℤ) * s * b := by
      dsimp only [c]
      push_cast
      ring
    rw [he]
    exact hla.mul_left'
  have hm : (0 : ℤ) < ↑(J*c) := by exact_mod_cast Nat.mul_pos hJ hc
  choose f hf using fun v : ℕ =>
    Int.existsUnique_equiv_nat ((J : ℤ) * v + D) hm
  have hlt (v : ℕ) : f v < J*c := by exact_mod_cast (hf v).1
  have hf' (v : ℕ) : (f v : ℤ) ≡ (J : ℤ) * v + D [ZMOD (↑J : ℤ) * c] := by
    rw [← Nat.cast_mul J c]
    exact (hf v).2
  have hz (v : ℕ) : z (f v) ≡ (J : ℤ) * v [ZMOD c] := by
    have h := ((hf' v).of_mul_left (↑J : ℤ)).trans (hDc.add_left ((J : ℤ) * v))
    simpa only [z, add_sub_cancel_right] using h.sub_right ((n : ℤ) * s * l)
  have hg (v : ℕ) : Int.gcd (z (f v)) (c : ℤ) = 1 ↔ Nat.Coprime v c := by
    rw [← Int.gcd_emod, (hz v).eq, Int.gcd_emod, ← Nat.cast_mul, Int.gcd_natCast_natCast,
      ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_left]
    exact and_iff_right hJc
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun v _ => f v) ?_ ?_ ?_ ?_
  · intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt v), ?_,
      (hg v).mpr (Finset.mem_filter.mp hv).2⟩
    change f v ≡ n [MOD J]
    apply Int.natCast_modEq_iff.mp
    exact ((hf' v).of_mul_right (↑c : ℤ)).trans (Int.modulus_mul_add_modEq_iff.mpr hD)
  · intro v hv w hw he
    apply shift_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hw).1)
    have h := hf' v
    rw [he] at h
    exact Int.ModEq.mul_left_cancel' (show (J : ℤ) ≠ 0 by exact_mod_cast hJ.ne')
      ((h.symm.trans (hf' w)).add_right_cancel' D)
  · intro y hy
    obtain ⟨hym, hyn, hyg⟩ := Finset.mem_filter.mp hy
    change y ≡ n [MOD J] at hyn
    have hyD : D ≡ y [ZMOD J] := hD.trans (Int.natCast_modEq_iff.mpr hyn).symm
    obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp hyD
    obtain ⟨v, hv, hvq⟩ := Int.existsUnique_equiv_nat q (show (0 : ℤ) < c by exact_mod_cast hc)
    have he : f v = y := by
      apply shift_eq_of_lt (hlt v) (Finset.mem_range.mp hym)
      rw [Nat.cast_mul, hq, add_comm D]
      exact (hf' v).trans (Int.ModEq.add_right D hvq.mul_left')
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, (hg v).mp ?_⟩, he⟩
    · exact_mod_cast hv
    · rwa [he]
  · intro v _
    rw [(hz v).eq, show E (J*c) (k * ↑(f v)) = E (J*b) (k*A) * E c (k*v) from
      shift_phase J b n s v (f v) k A hJ hb hn hs (hf' v).symm]
    ring
