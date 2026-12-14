import Mathlib

theorem Conjectures.TwinPrimes.OddQuarterRotationAndArcSpacing : (by
  classical
  exact
    ∀ m : ℕ, Odd m →
    let U := (Finset.range (4*m)).filter (fun a => Nat.Coprime a (4*m))
    let V := U.image (fun a => (a+m)%(4*m))
    V = (Finset.range (4*m)).filter (fun b => Even b ∧ Nat.Coprime b m) ∧
    (∀ h ∈ ({2,4} : Finset ℕ), (V.filter (fun b => Nat.gcd b (4*m) = h)).card = m.totient) ∧
    ∀ (j a b : ℕ) (N : ℝ), Odd j → a ∈ U → b < 4*j → Nat.Coprime b (4*j) →
    4*(m:ℝ) ≤ N → 4*(j:ℝ) ≤ N →
    1/((m:ℝ)*N) - 2/N^2 + (1/((j:ℝ)*N) - 2/N^2) ≤ 1/(4*(m:ℝ)*j) ∧
    ∀ z : ℤ, 1/(4*(m:ℝ)*j) ≤ |((a:ℝ)+m)/(4*m) - (b:ℝ)/(4*j) - z|) := by
  classical
  intro m hm U V
  have mp : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have unit (x n : ℕ) : Nat.Coprime x (4*n) ↔ Odd x ∧ Nat.Coprime x n := by
    rw [Nat.coprime_comm, Nat.coprime_mul_iff_left, show (4 : ℕ) = 2^2 by decide,
      Nat.coprime_pow_left_iff (by decide : 0 < 2), Nat.coprime_two_left, Nat.coprime_comm]
  have red (x : ℕ) : Nat.Coprime (Nat.mod x (4*m)) m ↔ Nat.Coprime x m := by
    refine (ZMod.coprime_mod_iff_coprime (Nat.mod x (4*m)) m).symm.trans ?_
    refine Iff.trans ?_ (ZMod.coprime_mod_iff_coprime x m)
    exact iff_of_eq (congrArg (fun y => Nat.Coprime y m) (Nat.mod_mod_of_dvd x (dvd_mul_left m 4)))
  have parity (x : ℕ) : Nat.mod (Nat.mod x (4*m)) 2 = Nat.mod x 2 :=
    Nat.mod_mod_of_dvd x (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) m)
  have mem (x : ℕ) : x ∈ V ↔ x < 4*m ∧ Even x ∧ Nat.Coprime x m := by
    change x ∈ U.image (fun a => Nat.mod (a+m) (4*m)) ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨oa, ca⟩ := (unit a m).mp (Finset.mem_filter.mp ha).2
      refine ⟨Nat.mod_lt _ (by omega), ?_, (red _).mpr (Nat.coprime_add_self_left.mpr ca)⟩
      exact Nat.even_iff.mpr ((parity _).trans (Nat.even_iff.mp (oa.add_odd hm)))
    · rintro ⟨hx, ex, cx⟩
      refine ⟨Nat.mod (x+3*m) (4*m), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), (unit _ _).mpr ⟨?_, ?_⟩⟩, ?_⟩
      · have o : Odd (x + 3*m) := ex.add_odd ((by decide : Odd (3 : ℕ)).mul hm)
        exact Nat.odd_iff.mpr ((parity _).trans (Nat.odd_iff.mp o))
      · exact (red _).mpr ((Nat.coprime_add_mul_right_left x m 3).mpr cx)
      · refine (Nat.mod_add_mod _ _ _).trans ?_
        rw [show x + 3*m + m = x + 4*m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [mem, Finset.mem_filter, Finset.mem_range]
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    have h4 : h ∣ 4 := by
      rcases hh with rfl | rfl
      · decide
      · exact dvd_refl 4
    have hd : h ∣ 4*m := dvd_mul_of_dvd_left h4 m
    have hc : Nat.Coprime h m := by
      rcases hh with rfl | rfl
      · exact Nat.coprime_two_left.mpr hm
      · exact (Nat.coprime_two_left.mpr hm).pow_left 2
    have he : 2 ∣ h := by omega
    have eq : V.filter (fun b => Nat.gcd b (4*m) = h) =
        (Finset.range (4*m)).filter (fun b => Nat.gcd (4*m) b = h) := by
      ext b
      rw [Finset.mem_filter, mem, Finset.mem_filter, Finset.mem_range, Nat.gcd_comm b]
      refine ⟨fun t => ⟨t.1.1, t.2⟩, ?_⟩
      rintro ⟨hb, hg⟩
      refine ⟨⟨hb, even_iff_two_dvd.mpr (he.trans (hg ▸ Nat.gcd_dvd_right (4*m) b)), ?_⟩, hg⟩
      have d : Nat.gcd b m ∣ h := by
        rw [← hg]
        exact Nat.dvd_gcd ((Nat.gcd_dvd_right b m).trans (dvd_mul_left m 4))
          (Nat.gcd_dvd_left b m)
      apply Nat.coprime_iff_gcd_eq_one.mpr
      apply Nat.dvd_one.mp
      rw [← hc.gcd_eq_one]
      exact Nat.dvd_gcd d (Nat.gcd_dvd_right b m)
    rw [eq, ← Nat.totient_div_of_dvd hd]
    rcases hh with rfl | rfl
    · rw [show 4*m / 2 = 2*m by omega, Nat.totient_two_mul_of_odd hm]
    · rw [show 4*m / 4 = m by omega]
  · intro j a b N hj ha _ hb hN hJ
    have jp : 0 < j := by have := Nat.odd_iff.mp hj; omega
    have np : 0 < N := lt_of_lt_of_le (by positivity) hN
    constructor
    · field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hJ)]
    · intro z
      have castOdd (k : ℕ) (hk : Odd k) : Odd (k : ℤ) := by
        obtain ⟨l, hl⟩ := hk
        exact ⟨l, by exact_mod_cast hl⟩
      have oa := castOdd a ((unit a m).mp (Finset.mem_filter.mp ha).2).1
      have ob := castOdd b ((unit b j).mp hb).1
      have om := castOdd m hm
      let D : ℤ := ((a : ℤ) + (m : ℤ)) * (j : ℤ) - (b : ℤ) * (m : ℤ) -
        (4 : ℤ) * (m : ℤ) * (j : ℤ) * z
      have od : Odd D := (((oa.add_odd om).mul_right (j : ℤ)).sub_odd
        (ob.mul om)).sub_even ((((by decide : Even (4 : ℤ)).mul_right (m : ℤ)).mul_right
          (j : ℤ)).mul_right z)
      have hD : (1 : ℤ) ≤ |D| := by
        obtain ⟨k, hk⟩ := od
        rw [abs_eq_max_neg]
        omega
      rw [show ((a:ℝ)+m)/(4*m) - (b:ℝ)/(4*j) - z = (D : ℝ)/(4*m*j) by
            dsimp [D]
            push_cast
            field_simp,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4*m*j)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hD) (by positivity)
