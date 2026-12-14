import Mathlib

/-!
# Radical-product lower bound for two composite translates under rational abc

Assuming the rational abc inequality `x + y ≤ K * rad(x * y * (x + y))^(1 + e)` for coprime
positive integers `x, y`, any finite set `H` of size at least 3 and diameter at most 184 with
at most one prime translate `n + h` (for `n ≥ 2`) contains `a < b` such that both `n + a` and
`n + b` are composite and `n ≤ C * (184 * rad(n + a) * rad(n + b))^(1 + ε)`.
-/

noncomputable section

namespace Conjectures.TwinPrimes.GapsAbcCompositeObstructorRadical_aux

private def rad (m : ℕ) : ℕ := m.primeFactors.prod (fun p => p)

private lemma rad_mul_le {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    rad (u * v) ≤ rad u * rad v := by
  unfold rad
  rw [Nat.primeFactors_mul hu hv]
  have hprod := Finset.prod_union_inter (s₁ := u.primeFactors) (s₂ := v.primeFactors)
    (f := fun p : ℕ => p)
  have hinter : 1 ≤ ∏ p ∈ u.primeFactors ∩ v.primeFactors, p := by
    refine Finset.one_le_prod fun p hp => ?_
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_lt.le
  calc
    ∏ p ∈ u.primeFactors ∪ v.primeFactors, p
        ≤ (∏ p ∈ u.primeFactors ∪ v.primeFactors, p) *
            ∏ p ∈ u.primeFactors ∩ v.primeFactors, p :=
          Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one hinter)
    _ = (∏ p ∈ u.primeFactors, p) * ∏ p ∈ v.primeFactors, p := hprod

private lemma rad_le_of_dvd {u v : ℕ} (hdvd : u ∣ v) (hv : v ≠ 0) :
    rad u ≤ rad v := by
  unfold rad
  refine Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono hdvd hv) ?_
  intro p hp _
  exact (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma rad_le_self {m : ℕ} (hm : 0 < m) : rad m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma abc_pair_bound {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (habc : ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      ((x + y : ℕ) : ℝ) ≤ K * (rad (x * y * (x + y)) : ℝ) ^ (1 + ε))
    {n a b : ℕ} (hn : 2 ≤ n) (hab : a < b) (hba : b ≤ a + 184) :
    (n : ℝ) ≤ (184 * K) * (184 * (rad (n + a) : ℝ) * (rad (n + b) : ℝ)) ^ (1 + ε) := by
  set d := Nat.gcd (n + a) (b - a)
  have hba_pos : 0 < b - a := by omega
  have hba_le : b - a ≤ 184 := by omega
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right (n + a) hba_pos
  have hd_le : d ≤ 184 := (Nat.le_of_dvd hba_pos (Nat.gcd_dvd_right (n + a) (b - a))).trans hba_le
  set x := (n + a) / d
  set y := (b - a) / d
  have hdx : d * x = n + a := Nat.mul_div_cancel' (Nat.gcd_dvd_left (n + a) (b - a))
  have hdy : d * y = b - a := Nat.mul_div_cancel' (Nat.gcd_dvd_right (n + a) (b - a))
  have hdxy : d * (x + y) = n + b := by
    calc
      d * (x + y) = d * x + d * y := Nat.mul_add d x y
      _ = (n + a) + (b - a) := by rw [hdx, hdy]
      _ = n + b := by omega
  have hx_pos : 0 < x := Nat.pos_of_ne_zero fun hx0 => by
    rw [hx0, mul_zero] at hdx
    omega
  have hy_pos : 0 < y := Nat.pos_of_ne_zero fun hy0 => by
    rw [hy0, mul_zero] at hdy
    omega
  have hcop : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hd_pos
  have hxy_bound := habc x y hx_pos hy_pos hcop
  have hrad_x : rad x ≤ rad (n + a) := rad_le_of_dvd ⟨d, by rw [mul_comm, hdx]⟩ (by omega)
  have hrad_xy : rad (x + y) ≤ rad (n + b) := rad_le_of_dvd ⟨d, by rw [mul_comm, hdxy]⟩ (by omega)
  have hy_le : y ≤ 184 := by
    have : y ≤ d * y := Nat.le_mul_of_pos_left y hd_pos
    omega
  have hrad_y : rad y ≤ 184 := (rad_le_self hy_pos).trans hy_le
  have hrad_prod : rad (x * y * (x + y)) ≤ 184 * rad (n + a) * rad (n + b) := by
    have h1 : rad (x * y * (x + y)) ≤ rad (x * y) * rad (x + y) :=
      rad_mul_le (Nat.mul_ne_zero hx_pos.ne' hy_pos.ne') (by omega)
    have h2 : rad (x * y) ≤ rad x * rad y := rad_mul_le hx_pos.ne' hy_pos.ne'
    calc
      rad (x * y * (x + y)) ≤ rad (x * y) * rad (x + y) := h1
      _ ≤ (rad x * rad y) * rad (x + y) := Nat.mul_le_mul_right _ h2
      _ ≤ (rad (n + a) * 184) * rad (n + b) :=
        Nat.mul_le_mul (Nat.mul_le_mul hrad_x hrad_y) hrad_xy
      _ = 184 * rad (n + a) * rad (n + b) := by ring
  have hrad_real : (rad (x * y * (x + y)) : ℝ) ≤
      184 * (rad (n + a) : ℝ) * (rad (n + b) : ℝ) := by
    exact_mod_cast hrad_prod
  have hrpow : (rad (x * y * (x + y)) : ℝ) ^ (1 + ε) ≤
      (184 * (rad (n + a) : ℝ) * (rad (n + b) : ℝ)) ^ (1 + ε) :=
    Real.rpow_le_rpow (by positivity) hrad_real (by linarith)
  have hd_real : (d : ℝ) ≤ 184 := by exact_mod_cast hd_le
  have hn_le_nb : (n : ℝ) ≤ ((n + b : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n b
  have hnb_eq : ((n + b : ℕ) : ℝ) = (d : ℝ) * ((x + y : ℕ) : ℝ) := by exact_mod_cast hdxy.symm
  calc
    (n : ℝ) ≤ ((n + b : ℕ) : ℝ) := hn_le_nb
    _ = (d : ℝ) * ((x + y : ℕ) : ℝ) := hnb_eq
    _ ≤ 184 * (K * (rad (x * y * (x + y)) : ℝ) ^ (1 + ε)) :=
      mul_le_mul hd_real hxy_bound (by positivity) (by norm_num)
    _ = (184 * K) * (rad (x * y * (x + y)) : ℝ) ^ (1 + ε) := by ring
    _ ≤ (184 * K) * (184 * (rad (n + a) : ℝ) * (rad (n + b) : ℝ)) ^ (1 + ε) :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)

private lemma exists_two_nonprime {n : ℕ} {H : Finset ℕ}
    (hH : 3 ≤ H.card)
    (hpr : (H.filter (fun h => (n + h).Prime)).card ≤ 1) :
    ∃ a ∈ H, ∃ b ∈ H, a < b ∧ ¬ (n + a).Prime ∧ ¬ (n + b).Prime := by
  set P := H.filter (fun h => (n + h).Prime)
  have hsub : P ⊆ H := Finset.filter_subset _ _
  have hdiff : (H \ P).card = H.card - P.card := Finset.card_sdiff_of_subset hsub
  have hcomp : 1 < (H \ P).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcomp
  have hx' := Finset.mem_sdiff.mp hx
  have hy' := Finset.mem_sdiff.mp hy
  have hx_np : ¬ (n + x).Prime := fun h => hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, h⟩)
  have hy_np : ¬ (n + y).Prime := fun h => hy'.2 (Finset.mem_filter.mpr ⟨hy'.1, h⟩)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨x, hx'.1, y, hy'.1, hlt, hx_np, hy_np⟩
  · exact ⟨y, hy'.1, x, hx'.1, hgt, hy_np, hx_np⟩

end Conjectures.TwinPrimes.GapsAbcCompositeObstructorRadical_aux

theorem Conjectures.TwinPrimes.GapsAbcCompositeObstructorRadical :
  (by
    classical
    exact
      let rad : ℕ → ℕ := fun m => m.primeFactors.prod (fun p => p)
      (∀ e : ℝ, 0 < e → ∃ K : ℝ, 0 < K ∧ ∀ x y : ℕ,
        0 < x → 0 < y → Nat.Coprime x y →
          ((x+y : ℕ) : ℝ) ≤ K * (rad (x*y*(x+y)) : ℝ)^(1+e)) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (H : Finset ℕ),
        2 ≤ n → 3 ≤ H.card → (∀ a ∈ H, ∀ b ∈ H, b ≤ a+184) →
        (H.filter (fun h => (n+h).Prime)).card ≤ 1 →
        ∃ a ∈ H, ∃ b ∈ H, a < b ∧ ¬ (n+a).Prime ∧ ¬ (n+b).Prime ∧
          (n : ℝ) ≤ C * (184 * (rad (n+a) : ℝ) * (rad (n+b) : ℝ))^(1+ε)) := by
  intro rad habc ε hε
  obtain ⟨K, hK, hKabc⟩ := habc ε hε
  refine ⟨184 * K, by positivity, ?_⟩
  intro n H hn hH hdiam hpr
  have hpr' : (H.filter (fun h => (n + h).Prime)).card ≤ 1 := by
    convert hpr using 2
  obtain ⟨a, haH, b, hbH, hab, ha_np, hb_np⟩ :=
    Conjectures.TwinPrimes.GapsAbcCompositeObstructorRadical_aux.exists_two_nonprime hH hpr'
  refine ⟨a, haH, b, hbH, hab, ha_np, hb_np, ?_⟩
  exact Conjectures.TwinPrimes.GapsAbcCompositeObstructorRadical_aux.abc_pair_bound
    hK hε hKabc hn hab (hdiam a haH b hbH)
