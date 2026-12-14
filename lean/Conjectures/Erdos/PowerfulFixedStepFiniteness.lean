import Mathlib

private theorem stepRadSq {n k m d z : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hm : 0 < m) (hd : 0 < d)
    (pn : ∀ p ∈ n.primeFactors, p ^ 2 ∣ n)
    (pk : ∀ p ∈ k.primeFactors, p ^ 2 ∣ k)
    (pm : ∀ p ∈ m.primeFactors, p ^ 2 ∣ m)
    (hz : z ∣ n * k * d ^ 2 * m ^ 2) (hle : n * k ≤ m ^ 2) :
    (z.primeFactors.prod (fun p => p)) ^ 2 ≤ d ^ 2 * m ^ 3 := by
  have hdiv : (z.primeFactors.prod (fun p => p)) ^ 2 ∣ n * k * d ^ 2 * m := by
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_of_isRelPrime ?_ ?_
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes 2 2
        (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq)
    · intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      rcases h.dvd_mul.mp ((Nat.dvd_of_mem_primeFactors hp).trans hz) with ha | ha
      · apply dvd_mul_of_dvd_left
        rcases h.dvd_mul.mp ha with hb | hb
        · apply dvd_mul_of_dvd_left
          rcases h.dvd_mul.mp hb with hc | hc
          · exact dvd_mul_of_dvd_left (pn p (h.mem_primeFactors hc hn.ne')) _
          · exact dvd_mul_of_dvd_right (pk p (h.mem_primeFactors hc hk.ne')) _
        · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (h.dvd_of_dvd_pow hb) 2) _
      · exact dvd_mul_of_dvd_right (pm p (h.mem_primeFactors (h.dvd_of_dvd_pow ha) hm.ne')) _
  calc
    _ ≤ n * k * d ^ 2 * m := Nat.le_of_dvd (by positivity) hdiv
    _ ≤ m ^ 2 * d ^ 2 * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_right _ hle)
    _ = d ^ 2 * m ^ 3 := by ring

private theorem stepRealBound {m r D C : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    (hD : 0 ≤ D) (hC : 0 < C) (hs : r ^ 2 ≤ D * m ^ 3)
    (ha : m ^ 2 ≤ D * C * r ^ (1 + (1 : ℝ) / 5)) :
    m ≤ (D * C) ^ 5 * D ^ 3 := by
  have he : (r ^ (1 + (1 : ℝ) / 5)) ^ (5 : ℕ) = r ^ (6 : ℕ) := by
    rw [← Real.rpow_mul_natCast hr,
      show (1 + (1 : ℝ) / 5) * ((5 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  apply (mul_le_mul_iff_left₀ (pow_pos hm 9)).mp
  calc
    m * m ^ 9 = (m ^ 2) ^ 5 := by ring
    _ ≤ (D * C * r ^ (1 + (1 : ℝ) / 5)) ^ 5 := pow_le_pow_left₀ (sq_nonneg m) ha 5
    _ = (D * C) ^ 5 * (r ^ 2) ^ 3 := by rw [mul_pow, he]; ring
    _ ≤ (D * C) ^ 5 * (D * m ^ 3) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg r) hs 3) (by positivity)
    _ = (D * C) ^ 5 * D ^ 3 * m ^ 9 := by ring

theorem Conjectures.Erdos.PowerfulFixedStepFiniteness : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →
    let powerful : ℕ → Prop := fun a => ∀ p ∈ a.primeFactors, p^2 ∣ a
    ∀ d : ℕ, 0 < d → {n : ℕ | 0 < n ∧ powerful n ∧
      powerful (n+d) ∧ powerful (n+2*d)}.Finite) := by
  classical
  refine fun habc d hd => ?_
  obtain ⟨C, hC, hABC⟩ := habc (1 / 5) (by norm_num)
  let D : ℝ := ((d ^ 2 : ℕ) : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt ((D * C) ^ 5 * D ^ 3)
  refine (Set.finite_Iic N).subset ?_
  rintro n ⟨hn, pn, pm, pk⟩
  let m := n + d
  let k := n + 2 * d
  let a := n * k
  let b := d ^ 2
  have hm : 0 < m := Nat.add_pos_left hn _
  have hk : 0 < k := Nat.add_pos_left hn _
  have ha : 0 < a := Nat.mul_pos hn hk
  have hb : 0 < b := pow_pos hd 2
  have hid : a + b = m ^ 2 := by
    change n * (n + 2 * d) + d ^ 2 = (n + d) ^ 2
    ring
  let g := Nat.gcd a b
  let x := a / g
  let y := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hgb' : g ≤ b := Nat.le_of_dvd hb hgb
  have hx : 0 < x := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hy : 0 < y := Nat.div_pos hgb' hg
  have hc : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hg
  have ex : x * g = a := Nat.div_mul_cancel hga
  have ey : y * g = b := Nat.div_mul_cancel hgb
  have es : (x + y) * g = m ^ 2 := by rw [add_mul, ex, ey, hid]
  let z := x * y * (x + y)
  let r := z.primeFactors.prod (fun p => p)
  have hz : z ∣ a * b * m ^ 2 :=
    mul_dvd_mul (mul_dvd_mul (show x ∣ a from ⟨g, ex.symm⟩)
      (show y ∣ b from ⟨g, ey.symm⟩)) (show x + y ∣ m ^ 2 from ⟨g, es.symm⟩)
  have hs : r ^ 2 ≤ d ^ 2 * m ^ 3 :=
    stepRadSq hn hk hm hd pn pk pm hz ((Nat.le_add_right a b).trans_eq hid)
  have hu : ((x + y : ℕ) : ℝ) ≤ C * (r : ℝ) ^ (1 + (1 : ℝ) / 5) := hABC x y hx hy hc
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hbound : (m : ℝ) ≤ (D * C) ^ 5 * D ^ 3 := by
    refine stepRealBound (Nat.cast_pos.mpr hm) (Nat.cast_nonneg r) hD hC ?_ ?_
    · change (r : ℝ) ^ 2 ≤ ((d ^ 2 : ℕ) : ℝ) * (m : ℝ) ^ 3
      exact_mod_cast hs
    · calc
        (m : ℝ) ^ 2 = ((x + y : ℕ) : ℝ) * (g : ℝ) := by exact_mod_cast es.symm
        _ ≤ ((x + y : ℕ) : ℝ) * D :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgb') (Nat.cast_nonneg _)
        _ ≤ (C * (r : ℝ) ^ (1 + (1 : ℝ) / 5)) * D := mul_le_mul_of_nonneg_right hu hD
        _ = D * C * (r : ℝ) ^ (1 + (1 : ℝ) / 5) := by ring
  exact (Nat.le_add_right n d).trans (Nat.cast_le.mp (hbound.trans hN.le))
