import Mathlib

/- Adapted from yuukiyuri-code's PowerfulFixedStepFiniteness, Apache-2.0.
   Retain the exact common divisor and let the exponent depend on ε. -/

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

private theorem growBound {m d r g C ε : ℝ} (hm : 1 ≤ m) (hd : 0 < d)
    (hr : 0 < r) (hg : 0 < g) (he : 0 < ε) (hC : 0 < C)
    (hbound : C < m ^ (ε / 2)) (hle : d ≤ m)
    (hs : r ^ 2 ≤ d ^ 2 * m ^ 3)
    (ha : m ^ 2 ≤ C * r ^ (1 + ε / 6) * g) :
    m ^ (1 - 2 * ε) < d ^ 2 * g ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hrm : r ≤ m ^ 3 := by
    apply (pow_le_pow_iff_left₀ hr.le (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    calc
      _ ≤ d ^ 2 * m ^ 3 := hs
      _ ≤ m ^ 3 * m ^ 3 := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ hd.le hle 2).trans (pow_le_pow_right₀ hm (by decide))) (by positivity)
      _ = _ := by ring
  have hrδ : r ^ (ε / 6) ≤ m ^ (ε / 2) := by
    refine (Real.rpow_le_rpow hr.le hrm (show 0 ≤ ε / 6 by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hm0.le]
    congr 1
    norm_num
    ring
  have hmid : m ^ 2 < r * g * m ^ ε := by
    rw [Real.rpow_add hr, Real.rpow_one] at ha
    calc
      _ ≤ C * (r * r ^ (ε / 6)) * g := ha
      _ ≤ C * (r * m ^ (ε / 2)) * g := by gcongr
      _ < m ^ (ε / 2) * (r * m ^ (ε / 2)) * g := by gcongr
      _ = r * g * m ^ ε := by
        rw [show ε = ε/2+ε/2 by ring, Real.rpow_add hm0]
        ring_nf
  apply (mul_lt_mul_iff_left₀ (show 0 < m ^ 3 * (m ^ ε) ^ 2 by positivity)).mp
  calc
    _ = (m ^ 2) ^ 2 := by
      rw [← Real.rpow_mul_natCast hm0.le, ← Real.rpow_natCast m 3, ← Real.rpow_add hm0,
         ← Real.rpow_add hm0, show (1-2*ε) + ((↑(3:ℕ) : ℝ)+ ε * ↑(2:ℕ)) = ↑(4:ℕ) by norm_num; ring,
         Real.rpow_natCast]
      ring
    _ < (r * g * m ^ ε) ^ 2 := pow_lt_pow_left₀ hmid (by positivity) (by decide)
    _ = r ^ 2 * g ^ 2 * (m ^ ε) ^ 2 := by ring
    _ ≤ d ^ 2 * m ^ 3 * g ^ 2 * (m ^ ε) ^ 2 := by gcongr
    _ = _ := by ring

theorem Conjectures.Erdos.PowerfulTripleGrowingStepAbc : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →
    let powerful := fun n : ℕ => ∀ p : ℕ, Nat.Prime p → p ∣ n → p^2 ∣ n

    ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, 0 < d →
      powerful n → powerful (n+d) → powerful (n+2*d) →
      (n : ℝ)^(1/6-ε) < d ∧
        (Nat.Coprime n d → (n : ℝ)^(1/2-ε) < d)) := by
  intro rad habc powerful ε he hsmall
  obtain ⟨C, hC, hABC⟩ := habc (ε / 6) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop (show 0 < ε / 2 by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (Filter.eventually_gt_atTop C))
  refine ⟨N + 1, ?_⟩
  intro n hNn d hd pn pm pk
  have hn : 0 < n := by omega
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
    stepRadSq hn hk hm hd
      (fun p hp => pn p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
      (fun p hp => pk p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
      (fun p hp => pm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
      hz ((Nat.le_add_right a b).trans_eq hid)
  have hmn : (n : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_add_right _ _)
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hr : 0 < r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hma : (m : ℝ) ^ 2 ≤ C * (r : ℝ) ^ (1 + ε / 6) * (g : ℝ) := by
    calc
      _ = ((x+y : ℕ) : ℝ) * (g : ℝ) := by exact_mod_cast es.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hABC x y hx hy hc) (by positivity)
  have hfinal : (m : ℝ) ^ (1 - 2 * ε) < (d : ℝ) ^ 2 * (g : ℝ) ^ 2 :=
    growBound hm1 (by positivity) (by positivity) (by positivity) he hC
      (hN m (by unfold m; omega)) (by exact_mod_cast Nat.le_add_left d n)
      (by exact_mod_cast hs) hma
  have hdn : 0 ≤ (d : ℝ) := by positivity
  have hnn : 0 ≤ (n : ℝ) := by positivity
  constructor
  · apply (pow_lt_pow_iff_left₀ (by positivity) hdn (by decide : (6 : ℕ) ≠ 0)).mp
    calc
      _ = (n : ℝ)^((1/6-ε)*↑(6:ℕ)) := (Real.rpow_mul_natCast hnn _ _).symm
      _ ≤ (m : ℝ)^((1/6-ε)*↑(6:ℕ)) := Real.rpow_le_rpow hnn hmn (by norm_num; linarith)
      _ ≤ (m : ℝ) ^ (1 - 2 * ε) := Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num; linarith)
      _ < _ := hfinal
      _ ≤ (d : ℝ)^2 * ((d : ℝ)^2)^2 := by
        have hgd : (g : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast hgb'
        gcongr
      _ = _ := by ring
  · intro hcop
    have hg1 : g = 1 := ((hcop.mul_left ((Nat.coprime_add_mul_right_left n d 2).mpr hcop)).pow_right 2).gcd_eq_one
    rw [hg1, Nat.cast_one, one_pow, mul_one] at hfinal
    apply (pow_lt_pow_iff_left₀ (by positivity) hdn (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast hnn, show (1/2-ε)*↑(2:ℕ) = 1-2*ε by norm_num; ring]
    exact (Real.rpow_le_rpow hnn hmn (by linarith : 0 ≤ 1-2*ε)).trans_lt hfinal
