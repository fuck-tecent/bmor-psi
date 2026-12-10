import Mathlib

namespace ZaharescuReduction

private theorem contsAux_int (α : ℝ) (n : ℕ) :
    ∃ a b : ℤ, ((GenContFract.of α).contsAux n).a = a ∧
      ((GenContFract.of α).contsAux n).b = b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact ⟨1, 0, by simp [GenContFract.contsAux], by simp [GenContFract.contsAux]⟩
    · refine ⟨⌊α⌋, 1, ?_, by simp [GenContFract.contsAux]⟩
      simp [GenContFract.contsAux, GenContFract.of_h_eq_floor]
    · let g := GenContFract.of α
      obtain ⟨a, b, ha, hb⟩ := ih n (by omega)
      obtain ⟨c, d, hc, hd⟩ := ih (n + 1) (by omega)
      change (∃ e f : ℤ, (g.contsAux (n + 2)).a = e ∧ (g.contsAux (n + 2)).b = f)
      cases hget : g.s.get? n with
      | none =>
        have hs := GenContFract.contsAux_stable_step_of_terminated (g := g) (n := n) hget
        exact ⟨c, d, hs ▸ hc, hs ▸ hd⟩
      | some gp =>
        change (g.contsAux n).a = (a : ℝ) at ha
        change (g.contsAux n).b = (b : ℝ) at hb
        change (g.contsAux (n + 1)).a = (c : ℝ) at hc
        change (g.contsAux (n + 1)).b = (d : ℝ) at hd
        have hn : gp.a = 1 := GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hget)
        obtain ⟨j, hj⟩ := GenContFract.exists_int_eq_of_partDen (GenContFract.partDen_eq_s_b hget)
        have hr := GenContFract.contsAux_recurrence hget
          (rfl : g.contsAux n = g.contsAux n) (rfl : g.contsAux (n + 1) = g.contsAux (n + 1))
        refine ⟨a + j * c, b + j * d, ?_, ?_⟩
        · simpa [GenContFract.nextConts, GenContFract.nextNum, hn, hj, ha, hc, add_comm] using congrArg GenContFract.Pair.a hr
        · simpa [GenContFract.nextConts, GenContFract.nextDen, hn, hj, hb, hd, add_comm] using congrArg GenContFract.Pair.b hr

private theorem not_terminated {α : ℝ} (hα : Irrational α) (n : ℕ) :
    ¬ (GenContFract.of α).TerminatedAt n := by
  intro h
  exact hα.ne_rat (α.convergent n) (by
    rw [← Real.convs_eq_convergent α n]
    exact GenContFract.of_correctness_of_terminatedAt h)

private theorem cast_num_den (α : ℝ) (n : ℕ) :
    ∃ a b : ℤ, (GenContFract.of α).nums n = a ∧ (GenContFract.of α).dens n = b := by
  simpa [GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
    GenContFract.nth_cont_eq_succ_nth_contAux] using contsAux_int α (n + 1)

private theorem dens_one_le {α : ℝ} (hα : Irrational α) (n : ℕ) :
    1 ≤ (GenContFract.of α).dens n := by
  have hf : (1 : ℝ) ≤ Nat.fib (n + 1) := by
    exact_mod_cast Nat.fib_pos.mpr (Nat.zero_lt_succ n)
  exact hf.trans (GenContFract.succ_nth_fib_le_of_nth_den (Or.inr (not_terminated hα _)))

theorem successive_approximations {α X : ℝ} (hα : Irrational α) (hX : 1 < X) :
    ∃ (q₁ q₂ : ℕ) (a₁ a₂ : ℤ), 0 < q₁ ∧ q₁.Coprime q₂ ∧
      (q₁ : ℝ) < X ∧ X ≤ q₂ ∧
      |α * (q₁ : ℝ) - (a₁ : ℝ)| ≤ 1 / (q₂ : ℝ) ∧
      |α * (q₂ : ℝ) - (a₂ : ℝ)| ≤ 1 / (q₂ : ℝ) := by
  classical
  let g := GenContFract.of α
  have hex : ∃ n, X ≤ g.dens n := by
    obtain ⟨m, hm⟩ := exists_nat_ge X
    have hf : (m + 5 : ℝ) ≤ Nat.fib (m + 5) := by
      exact_mod_cast Nat.le_fib_self (n := m + 5) (by omega)
    exact ⟨m + 4, hm.trans ((by linarith : (m : ℝ) ≤ m + 5).trans (hf.trans (GenContFract.succ_nth_fib_le_of_nth_den
      (Or.inr (not_terminated hα _)))))⟩
  let j := Nat.find hex
  have hj : X ≤ g.dens j := Nat.find_spec hex
  have hj0 : 0 < j := by
    by_contra! hh
    have hjz : j = 0 := by omega
    have : X ≤ 1 := by simpa [hjz, GenContFract.zeroth_den_eq_one] using hj
    exact (not_le_of_gt hX) this
  let i := j - 1
  have hij : i + 1 = j := by dsimp [i]; omega
  have hi : g.dens i < X := by
    exact lt_of_not_ge (Nat.find_min hex (by dsimp [i, j]; omega))
  obtain ⟨a, b, ha, hb⟩ := cast_num_den α i
  obtain ⟨c, d, hc, hd⟩ := cast_num_den α (i + 1)
  have hb1 : 1 ≤ b := by exact_mod_cast hb ▸ dens_one_le hα i
  have hd1 : 1 ≤ d := by exact_mod_cast hd ▸ dens_one_le hα (i + 1)
  let q := b.toNat
  let r := d.toNat
  have hqb : (q : ℤ) = b := Int.toNat_of_nonneg (by omega)
  have hrd : (r : ℤ) = d := Int.toNat_of_nonneg (by omega)
  have hq : (q : ℝ) = g.dens i := by rw [← Int.cast_natCast, hqb, ← hb]
  have hr : (r : ℝ) = g.dens (i + 1) := by rw [← Int.cast_natCast, hrd, ← hd]
  have hqpos : 0 < q := by omega
  have hrpos : 0 < r := by omega
  have hdet := (SimpContFract.of α).determinant (not_terminated hα i)
  change g.nums i * g.dens (i + 1) - g.dens i * g.nums (i + 1) = (-1 : ℝ) ^ (i + 1) at hdet
  rw [ha, hb, hc, hd] at hdet
  have hint : a * d - b * c = (-1 : ℤ) ^ (i + 1) := by exact_mod_cast hdet
  have hcop : IsCoprime b d := by
    let s : ℤ := (-1) ^ (i + 1)
    have hs : s * s = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    refine ⟨-(s * c), s * a, ?_⟩
    calc
      -(s * c) * b + s * a * d = s * (a * d - b * c) := by ring
      _ = 1 := by rw [hint]; exact hs
  have hqr : q.Coprime r := by
    rw [← Int.natAbs_natCast q, ← Int.natAbs_natCast r, ← Int.isCoprime_iff_nat_coprime,
      hqb, hrd]
    exact hcop
  refine ⟨q, r, a, c, hqpos, hqr, hq ▸ hi, ?_, ?_, ?_⟩
  · rw [hr, hij]; exact hj
  · have he := GenContFract.abs_sub_convs_le (not_terminated hα i)
    change |α - g.convs i| ≤ 1 / (g.dens i * g.dens (i + 1)) at he
    rw [GenContFract.conv_eq_num_div_den, ha, ← hq, ← hr] at he
    have hqp : (0 : ℝ) < q := by positivity
    calc
      |α * (q : ℝ) - ↑a| = |α - (a : ℝ) / q| * q := by
        simpa [abs_mul, abs_of_pos hqp] using congrArg abs
          (show α * (q : ℝ) - ↑a = (α - (a : ℝ) / q) * q by field_simp)
      _ ≤ (1 / ((q : ℝ) * r)) * q := by gcongr
      _ = 1 / (r : ℝ) := by field_simp
  · have he := GenContFract.abs_sub_convs_le (not_terminated hα (i + 1))
    change |α - g.convs (i + 1)| ≤ 1 / (g.dens (i + 1) * g.dens (i + 1 + 1)) at he
    rw [GenContFract.conv_eq_num_div_den, hc, ← hr] at he
    have hrp : (0 : ℝ) < r := by positivity
    have hle : (r : ℝ) ≤ g.dens (i + 1 + 1) := hr.symm ▸ GenContFract.of_den_mono
    calc
      |α * (r : ℝ) - ↑c| = |α - (c : ℝ) / r| * r := by
        simpa [abs_mul, abs_of_pos hrp] using congrArg abs
          (show α * (r : ℝ) - ↑c = (α - (c : ℝ) / r) * r by field_simp)
      _ ≤ (1 / ((r : ℝ) * g.dens (i + 1 + 1))) * r := by gcongr
      _ = 1 / g.dens (i + 1 + 1) := by field_simp
      _ ≤ 1 / (r : ℝ) := one_div_le_one_div_of_le hrp hle

private theorem phase_bound {α E : ℝ} {q r n : ℕ} {a b x y : ℤ}
    (hr : 0 < r) (hrep : (n : ℤ) ^ 2 = x * (q : ℤ) + y * (r : ℤ))
    (ha : |α * (q : ℝ) - (a : ℝ)| ≤ 1 / (r : ℝ))
    (hb : |α * (r : ℝ) - (b : ℝ)| ≤ 1 / (r : ℝ))
    (hbound : |(x : ℝ)| + |(y : ℝ)| ≤ E) :
    ∃ m : ℤ, |α * (n : ℝ) ^ 2 - (m : ℝ)| ≤ E / (r : ℝ) := by
  have hrepr : (n : ℝ) ^ 2 = (x : ℝ) * q + (y : ℝ) * r := by exact_mod_cast hrep
  refine ⟨x * a + y * b, ?_⟩
  push_cast
  rw [hrepr]
  calc
    |α * ((x : ℝ) * q + (y : ℝ) * r) - ((x : ℝ) * a + (y : ℝ) * b)| =
        |(x : ℝ) * (α * (q : ℝ) - (a : ℝ)) + (y : ℝ) * (α * (r : ℝ) - (b : ℝ))| := by
      congr 1
      ring
    _ ≤ |(x : ℝ) * (α * (q : ℝ) - (a : ℝ))| + |(y : ℝ) * (α * (r : ℝ) - (b : ℝ))| := abs_add_le _ _
    _ ≤ |(x : ℝ)| * (1 / (r : ℝ)) + |(y : ℝ)| * (1 / (r : ℝ)) := by
      rw [abs_mul, abs_mul]
      gcongr
    _ = (|(x : ℝ)| + |(y : ℝ)|) / (r : ℝ) := by ring
    _ ≤ E / (r : ℝ) := by gcongr

private theorem rpow_div_rpow {x : ℝ} (hx : 0 < x) (s t : ℝ) :
    x ^ s / x ^ t = x ^ (s - t) := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg hx.le, div_eq_mul_inv]

def BasisEstimate (F : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q r N : ℕ), 0 < q → q < r → q.Coprime r → 1 ≤ N →
    ∃ (n : ℕ) (x y : ℤ), 1 ≤ n ∧ n ≤ N ∧
      (n : ℤ) ^ 2 = x * (q : ℤ) + y * (r : ℤ) ∧
      |(x : ℝ)| + |(y : ℝ)| ≤ C * F q r N

noncomputable def largeGapBound (δ : ℝ) (q r N : ℕ) : ℝ :=
  (q : ℝ) ^ (1 / 8 + δ / 2) * (r : ℝ) ^ (1 / 2 : ℝ) +
    (q : ℝ) ^ (5 / 4 + δ) * (r : ℝ) / (N : ℝ) ^ 2

noncomputable def moderateGapBound (δ : ℝ) (_q r N : ℕ) : ℝ :=
  (r : ℝ) ^ (1 / 2 + δ) + (r : ℝ) ^ (2 + δ) / (N : ℝ) ^ 2

private theorem large_gap_power {q r T δ ε : ℝ} (hT : 1 < T) (hq : 0 < q)
    (hqT : q ≤ T ^ (8 / 7 : ℝ)) (hrT : T ^ (10 / 7 : ℝ) ≤ r)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε / 2) :
    (q ^ (1 / 8 + δ / 2) * r ^ (1 / 2 : ℝ) + q ^ (5 / 4 + δ) * r / T ^ 2) / r
      ≤ 2 * T ^ (-(4 / 7) + ε) := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hr : 0 < r := (Real.rpow_pos_of_pos hT0 _).trans_le hrT
  have h12 : r ^ (1 / 2 : ℝ) / r = r ^ (-(1 / 2) : ℝ) := by
    nth_rw 2 [← Real.rpow_one r]
    rw [rpow_div_rpow hr]
    ring_nf
  have hfirst : q ^ (1 / 8 + δ / 2) * r ^ (-(1 / 2) : ℝ) ≤ T ^ (-(4 / 7) + ε) := by
    calc
      _ ≤ (T ^ (8 / 7 : ℝ)) ^ (1 / 8 + δ / 2) * (T ^ (10 / 7 : ℝ)) ^ (-(1 / 2) : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hq.le hqT (by linarith))
          (Real.rpow_le_rpow_of_nonpos (by positivity) hrT (by norm_num))
          (by positivity) (by positivity)
      _ = T ^ ((8 / 7) * (1 / 8 + δ / 2) + (10 / 7) * (-(1 / 2))) := by
        rw [Real.rpow_add hT0, Real.rpow_mul hT0.le, Real.rpow_mul hT0.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT.le (by linarith)
  have hsecond : q ^ (5 / 4 + δ) / T ^ 2 ≤ T ^ (-(4 / 7) + ε) := by
    calc
      _ ≤ (T ^ (8 / 7 : ℝ)) ^ (5 / 4 + δ) / T ^ 2 := by
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hq.le hqT (by linarith)) (by positivity)
      _ = T ^ ((8 / 7) * (5 / 4 + δ) - 2) := by
        rw [← Real.rpow_mul hT0.le, ← Real.rpow_natCast T 2, rpow_div_rpow hT0]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT.le (by linarith)
  calc
    _ = q ^ (1 / 8 + δ / 2) * (r ^ (1 / 2 : ℝ) / r) + q ^ (5 / 4 + δ) / T ^ 2 := by
      field_simp
    _ ≤ _ := by rw [h12]; linarith only [hfirst, hsecond]

private theorem moderate_gap_power {r T δ ε : ℝ} (hT : 1 < T)
    (hlo : T ^ (8 / 7 : ℝ) ≤ r) (hhi : r ≤ T ^ (10 / 7 : ℝ))
    (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4) (hδε : δ ≤ ε / 2) :
    (r ^ (1 / 2 + δ) + r ^ (2 + δ) / T ^ 2) / r ≤ 2 * T ^ (-(4 / 7) + ε) := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hr : 0 < r := (Real.rpow_pos_of_pos hT0 _).trans_le hlo
  have hfirst : r ^ (1 / 2 + δ - 1) ≤ T ^ (-(4 / 7) + ε) := by
    calc
      _ ≤ (T ^ (8 / 7 : ℝ)) ^ (1 / 2 + δ - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
      _ = T ^ ((8 / 7) * (1 / 2 + δ - 1)) := by rw [Real.rpow_mul hT0.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT.le (by linarith)
  have hsecond : r ^ (2 + δ - 1) / T ^ 2 ≤ T ^ (-(4 / 7) + ε) := by
    calc
      _ ≤ (T ^ (10 / 7 : ℝ)) ^ (2 + δ - 1) / T ^ 2 := by
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hr.le hhi (by linarith)) (by positivity)
      _ = T ^ ((10 / 7) * (2 + δ - 1) - 2) := by
        rw [← Real.rpow_mul hT0.le, ← Real.rpow_natCast T 2, rpow_div_rpow hT0]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT.le (by linarith)
  calc
    _ = r ^ (1 / 2 + δ) / r + (r ^ (2 + δ) / r) / T ^ 2 := by ring
    _ = r ^ (1 / 2 + δ - 1) + r ^ (2 + δ - 1) / T ^ 2 := by
      nth_rw 2 4 [← Real.rpow_one r]
      rw [rpow_div_rpow hr, rpow_div_rpow hr]
    _ ≤ _ := by linarith only [hfirst, hsecond]

private theorem assemble_gap {δ ε C : ℝ} {α : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4) (hδε : δ ≤ ε / 2)
    (hN : 2 ≤ N) (hα : Irrational α)
    (hlarge : ∀ q r : ℕ, 0 < q → q < r → q.Coprime r →
      ∃ (n : ℕ) (x y : ℤ), 1 ≤ n ∧ n ≤ N ∧
        (n : ℤ) ^ 2 = x * (q : ℤ) + y * (r : ℤ) ∧
        |(x : ℝ)| + |(y : ℝ)| ≤ C * largeGapBound δ q r N)
    (hmoderate : ∀ q r : ℕ, 0 < q → q < r → q.Coprime r →
      ∃ (n : ℕ) (x y : ℤ), 1 ≤ n ∧ n ≤ N ∧
        (n : ℤ) ^ 2 = x * (q : ℤ) + y * (r : ℤ) ∧
        |(x : ℝ)| + |(y : ℝ)| ≤ C * moderateGapBound δ q r N) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
      ∃ m : ℤ, |α * (n : ℝ) ^ 2 - (m : ℝ)| ≤ (2 * C) * (N : ℝ) ^ (-(4 / 7) + ε) := by
  have hT : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hX : 1 < (N : ℝ) ^ (8 / 7 : ℝ) := Real.one_lt_rpow hT (by norm_num)
  obtain ⟨q, r, a, b, hq, hcop, hqX, hXr, ha, hb⟩ := successive_approximations hα hX
  have hqr : q < r := by exact_mod_cast hqX.trans_le hXr
  have hr := hq.trans hqr
  have finish {E : ℝ} {n : ℕ} {x y : ℤ} (hn : 1 ≤ n) (hnN : n ≤ N)
      (hrep : (n : ℤ) ^ 2 = x * (q : ℤ) + y * (r : ℤ))
      (hcoeff : |(x : ℝ)| + |(y : ℝ)| ≤ C * E)
      (hE : E / (r : ℝ) ≤ 2 * (N : ℝ) ^ (-(4 / 7) + ε)) :
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
        ∃ m : ℤ, |α * (n : ℝ) ^ 2 - (m : ℝ)| ≤ (2 * C) * (N : ℝ) ^ (-(4 / 7) + ε) := by
    obtain ⟨m, hm⟩ := phase_bound hr hrep ha hb hcoeff
    refine ⟨n, hn, hnN, m, hm.trans ?_⟩
    rw [mul_div_assoc]
    calc
      _ ≤ C * (2 * (N : ℝ) ^ (-(4 / 7) + ε)) := mul_le_mul_of_nonneg_left hE hC
      _ = _ := by ring
  by_cases hy : (N : ℝ) ^ (10 / 7 : ℝ) ≤ (r : ℝ)
  · obtain ⟨n, x, y, hn, hnN, hrep, hcoeff⟩ := hlarge q r hq hqr hcop
    exact finish hn hnN hrep hcoeff (large_gap_power hT (by exact_mod_cast hq) hqX.le hy hδ hδε)
  · obtain ⟨n, x, y, hn, hnN, hrep, hcoeff⟩ := hmoderate q r hq hqr hcop
    exact finish hn hnN hrep hcoeff (moderate_gap_power hT hXr (le_of_not_ge hy) hδ hδ4 hδε)

theorem zaharescu_of_basis_estimates
    (hlarge : ∀ δ : ℝ, 0 < δ → BasisEstimate (largeGapBound δ))
    (hmoderate : ∀ δ : ℝ, 0 < δ → BasisEstimate (moderateGapBound δ)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, ∀ N : ℕ, 2 ≤ N →
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
          ∃ m : ℤ, |α * ((n : ℝ) ^ 2) - (m : ℝ)| ≤ C * (N : ℝ) ^ (-((4 : ℝ) / 7) + ε) := by
  intro ε hε
  let δ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  obtain ⟨C₁, hC₁, h₁⟩ := hlarge δ hδ
  obtain ⟨C₂, hC₂, h₂⟩ := hmoderate δ hδ
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro α N hN
  let W := (N : ℝ) ^ (-(4 / 7) + ε)
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 < W := Real.rpow_pos_of_pos hN0 _
  have hd := Metric.mem_closure_iff.mp (dense_irrational α) (W / (N : ℝ) ^ 2) (by positivity)
  obtain ⟨β, hβ, hdist⟩ := hd
  obtain ⟨n, hn, hnN, m, hm⟩ := assemble_gap hC.le hδ.le hδ4 hδε hN hβ (by
    intro q r hq hqr hcop
    obtain ⟨n, x, y, hn, hnN, he, hB⟩ := h₁ q r N hq hqr hcop (by omega)
    exact ⟨n, x, y, hn, hnN, he, hB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
      unfold largeGapBound
      positivity))⟩) (by
    intro q r hq hqr hcop
    obtain ⟨n, x, y, hn, hnN, he, hB⟩ := h₂ q r N hq hqr hcop (by omega)
    exact ⟨n, x, y, hn, hnN, he, hB.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
      unfold moderateGapBound
      positivity))⟩)
  have herr : |α - β| ≤ W / (N : ℝ) ^ 2 := by simpa [Real.dist_eq] using hdist.le
  have hnpow : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr
  refine ⟨n, hn, hnN, m, ?_⟩
  change |α * (n : ℝ) ^ 2 - (m : ℝ)| ≤ (2 * C + 1) * W
  calc
    _ = |(β * (n : ℝ) ^ 2 - (m : ℝ)) + (α - β) * (n : ℝ) ^ 2| := by congr 1; ring
    _ ≤ |β * (n : ℝ) ^ 2 - (m : ℝ)| + |(α - β) * (n : ℝ) ^ 2| := abs_add_le _ _
    _ ≤ (2 * C) * W + (W / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
      gcongr
    _ = _ := by rw [div_mul_cancel₀ _ (by positivity)]; ring

end ZaharescuReduction


namespace ZaharescuLattice

theorem quadratic_combination {k₁ k₂ N : ℕ} (hk₁ : 0 < k₁) (hN : 0 < N)
    {b c : ℤ} (hbc : Int.ModEq (k₁ : ℤ) (b * k₂) (c ^ 2))
    (hc : Nat.Coprime c.natAbs k₁) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ ∃ x₁ x₂ : ℤ,
      (n : ℤ) ^ 2 = x₁ * k₁ + x₂ * k₂ ∧
      |(x₂ : ℝ)| ≤ |(b : ℝ)| * ((k₁ : ℝ) / N) ^ 2 ∧
      |(x₁ : ℝ)| ≤ (N : ℝ) ^ 2 / k₁ +
        (k₂ : ℝ) / k₁ * (|(b : ℝ)| * ((k₁ : ℝ) / N) ^ 2) := by
  have hk₁₀ : 0 < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let d := Int.gcdA c (k₁ : ℤ)
  have hg : c.gcd (k₁ : ℤ) = 1 := by simpa [Int.gcd] using hc.gcd_eq_one
  have hd : Int.ModEq (k₁ : ℤ) (c * d) 1 := by
    apply Int.modEq_iff_add_fac.mpr
    refine ⟨Int.gcdB c (k₁ : ℤ), ?_⟩
    simpa [hg, d] using Int.gcd_eq_gcd_ab c (k₁ : ℤ)
  obtain ⟨n, hn₀, hnN, hn⟩ := Real.exists_nat_abs_mul_sub_round_le ((d : ℝ) / k₁) hN
  let u : ℤ := round ((n : ℝ) * ((d : ℝ) / k₁))
  let z : ℤ := (n : ℤ) * d - (k₁ : ℤ) * u
  have hz : |(z : ℝ)| ≤ (k₁ : ℝ) / N := by
    have he : (z : ℝ) = (k₁ : ℝ) * ((n : ℝ) * ((d : ℝ) / k₁) - u) := by
      dsimp only [z]
      push_cast
      field_simp
    rw [he, abs_mul, abs_of_pos hk₁₀]
    calc
      (k₁ : ℝ) * |(n : ℝ) * ((d : ℝ) / k₁) - u| ≤ (k₁ : ℝ) * (1 / ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hn hk₁₀.le
      _ ≤ (k₁ : ℝ) / N := by
        rw [mul_one_div]
        gcongr
        linarith
  have hzmod : Int.ModEq (k₁ : ℤ) z ((n : ℤ) * d) := by
    apply Int.modEq_iff_add_fac.mpr
    exact ⟨u, by dsimp [z]; ring⟩
  have hnmod : Int.ModEq (k₁ : ℤ) (c * z) n := by
    calc
      c * z ≡ c * ((n : ℤ) * d) [ZMOD (k₁ : ℤ)] := hzmod.mul_left c
      _ = (n : ℤ) * (c * d) := by ring
      _ ≡ (n : ℤ) * 1 [ZMOD (k₁ : ℤ)] := hd.mul_left (n : ℤ)
      _ = (n : ℤ) := mul_one _
  let x₂ : ℤ := b * z ^ 2
  have hs : Int.ModEq (k₁ : ℤ) (x₂ * k₂) ((n : ℤ) ^ 2) := by
    calc
      x₂ * (k₂ : ℤ) = (b * (k₂ : ℤ)) * z ^ 2 := by dsimp [x₂]; ring
      _ ≡ c ^ 2 * z ^ 2 [ZMOD (k₁ : ℤ)] := hbc.mul_right (z ^ 2)
      _ = (c * z) ^ 2 := (mul_pow c z 2).symm
      _ ≡ (n : ℤ) ^ 2 [ZMOD (k₁ : ℤ)] := hnmod.pow 2
  obtain ⟨x₁, hx₁⟩ := Int.modEq_iff_add_fac.mp hs
  have hx₁' : (n : ℤ) ^ 2 = x₁ * k₁ + x₂ * k₂ := by rw [hx₁]; ring
  have hx₂ : |(x₂ : ℝ)| ≤ |(b : ℝ)| * ((k₁ : ℝ) / N) ^ 2 := by
    dsimp only [x₂]
    push_cast
    rw [abs_mul, abs_of_nonneg (sq_nonneg (z : ℝ)), ← sq_abs]
    gcongr
  refine ⟨n, hn₀, hnN, x₁, x₂, hx₁', hx₂, ?_⟩
  have hnN' : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
  have hx₁'' : (x₁ : ℝ) = ((n : ℝ) ^ 2 - (x₂ : ℝ) * k₂) / k₁ := by
    apply (eq_div_iff hk₁₀.ne').2
    have hr : (n : ℝ) ^ 2 = (x₁ : ℝ) * k₁ + (x₂ : ℝ) * k₂ := by exact_mod_cast hx₁'
    linarith
  rw [hx₁'', abs_div, abs_of_pos hk₁₀]
  calc
    |(n : ℝ) ^ 2 - (x₂ : ℝ) * k₂| / k₁ ≤
        ((n : ℝ) ^ 2 + |(x₂ : ℝ)| * k₂) / k₁ := by
      apply div_le_div_of_nonneg_right _ hk₁₀.le
      have h := abs_sub_le ((n : ℝ) ^ 2) 0 ((x₂ : ℝ) * k₂)
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg (n : ℝ)), abs_mul,
        abs_of_nonneg (show 0 ≤ (k₂ : ℝ) from Nat.cast_nonneg k₂)] at h
      exact h
    _ ≤ ((N : ℝ) ^ 2 + |(b : ℝ)| * ((k₁ : ℝ) / N) ^ 2 * k₂) / k₁ := by gcongr
    _ = _ := by ring

theorem quadratic_combination_error (α : ℝ) (a₁ a₂ : ℤ) {k₁ k₂ N : ℕ}
    (hk₁ : 0 < k₁) (hN : 0 < N) {b c : ℤ}
    (hbc : Int.ModEq (k₁ : ℤ) (b * k₂) (c ^ 2)) (hc : Nat.Coprime c.natAbs k₁) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ ∃ m : ℤ,
      |α * ((n : ℝ) ^ 2) - (m : ℝ)| ≤
        ((N : ℝ) ^ 2 / k₁ + (k₂ : ℝ) / k₁ * (|(b : ℝ)| * ((k₁ : ℝ) / N) ^ 2)) *
          |α * (k₁ : ℝ) - (a₁ : ℝ)| +
        (|(b : ℝ)| * ((k₁ : ℝ) / N) ^ 2) * |α * (k₂ : ℝ) - (a₂ : ℝ)| := by
  obtain ⟨n, hn₀, hnN, x₁, x₂, hx, hx₂, hx₁⟩ := quadratic_combination hk₁ hN hbc hc
  refine ⟨n, hn₀, hnN, x₁ * a₁ + x₂ * a₂, ?_⟩
  have hr : (n : ℝ) ^ 2 = (x₁ : ℝ) * k₁ + (x₂ : ℝ) * k₂ := by exact_mod_cast hx
  have he : α * ((n : ℝ) ^ 2) - ((x₁ * a₁ + x₂ * a₂ : ℤ) : ℝ) =
      (x₁ : ℝ) * (α * (k₁ : ℝ) - (a₁ : ℝ)) +
        (x₂ : ℝ) * (α * (k₂ : ℝ) - (a₂ : ℝ)) := by
    push_cast
    rw [hr]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr

theorem quadratic_combination_determinant_error (α : ℝ) (a₁ a₂ : ℤ) {k₁ k₂ N : ℕ}
    (hk₁ : 0 < k₁) (hN : 0 < N) {b c : ℤ}
    (hbc : Int.ModEq (k₁ : ℤ) (b * k₂) (c ^ 2)) (hc : Nat.Coprime c.natAbs k₁) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ ∃ m : ℤ,
      |α * ((n : ℝ) ^ 2) - (m : ℝ)| ≤
        (N : ℝ) ^ 2 * |α - (a₁ : ℝ) / k₁| +
        (|(b : ℝ)| * ((k₁ : ℝ) / N) ^ 2) *
          |((a₁ : ℝ) * k₂ - (a₂ : ℝ) * k₁) / k₁| := by
  obtain ⟨n, hn₀, hnN, x₁, x₂, hx, hx₂, _⟩ := quadratic_combination hk₁ hN hbc hc
  refine ⟨n, hn₀, hnN, x₁ * a₁ + x₂ * a₂, ?_⟩
  have hk₁₀ : 0 < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
  have hnN' : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
  have hr : (n : ℝ) ^ 2 = (x₁ : ℝ) * k₁ + (x₂ : ℝ) * k₂ := by exact_mod_cast hx
  have he : α * ((n : ℝ) ^ 2) - ((x₁ * a₁ + x₂ * a₂ : ℤ) : ℝ) =
      (n : ℝ) ^ 2 * (α - (a₁ : ℝ) / k₁) + (x₂ : ℝ) *
        (((a₁ : ℝ) * k₂ - (a₂ : ℝ) * k₁) / k₁) := by
    push_cast
    rw [hr]
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
  gcongr

theorem quadratic_combination_balanced {k₁ k₂ N : ℕ} (hk₁ : 0 < k₁) (hN : 0 < N)
    {b c : ℤ} (hbc : Int.ModEq (k₁ : ℤ) (b * k₂) (c ^ 2)) (hc : Nat.Coprime c.natAbs k₁)
    {B : ℝ} (hB : 1 ≤ B) (hb : |(b : ℝ)| ≤ B) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ ∃ x₁ x₂ : ℤ,
      (n : ℤ) ^ 2 = x₁ * k₁ + x₂ * k₂ ∧
      |(x₁ : ℝ)| ≤ 5 * Real.sqrt (((k₁ : ℝ) + k₂) * B) +
        (k₁ : ℝ) * ((k₁ : ℝ) + k₂) * B / (N : ℝ) ^ 2 ∧
      |(x₂ : ℝ)| ≤ 5 * Real.sqrt (((k₁ : ℝ) + k₂) * B) +
        (k₁ : ℝ) * ((k₁ : ℝ) + k₂) * B / (N : ℝ) ^ 2 := by
  have hk₁₀ : 0 < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
  have hk₁₁ : 1 ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
  have hk₂₀ : 0 ≤ (k₂ : ℝ) := Nat.cast_nonneg _
  let A := ((k₁ : ℝ) + k₂) * B
  let S := Real.sqrt A
  have hA : 1 ≤ A := by
    dsimp [A]
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((k₁ : ℝ) + k₂) * B := by gcongr; linarith
  have hS : 1 ≤ S := by simpa [S] using Real.sqrt_le_sqrt hA
  have hS₂ : S ^ 2 = A := Real.sq_sqrt (zero_le_one.trans hA)
  let T := Real.sqrt ((k₁ : ℝ) * S)
  have hT : 1 ≤ T := by
    have h : (1 : ℝ) ≤ (k₁ : ℝ) * S := by
      simpa only [one_mul] using mul_le_mul hk₁₁ hS zero_le_one hk₁₀.le
    simpa [T] using Real.sqrt_le_sqrt h
  have hT₂ : T ^ 2 = (k₁ : ℝ) * S := Real.sq_sqrt (by positivity)
  obtain ⟨M, hM, hMN, hMT, hbound⟩ : ∃ M : ℕ, 0 < M ∧ M ≤ N ∧ (M : ℝ) ≤ T ∧
      (k₁ : ℝ) * A / (M : ℝ) ^ 2 ≤ 4 * S + (k₁ : ℝ) * A / (N : ℝ) ^ 2 := by
    by_cases h : (N : ℝ) ≤ T
    · exact ⟨N, hN, le_rfl, h, le_add_of_nonneg_left (by positivity)⟩
    let M := ⌊T⌋₊
    have hM : 0 < M := Nat.floor_pos.mpr hT
    have hM₁ : 1 ≤ (M : ℝ) := by exact_mod_cast hM
    have hMT : (M : ℝ) ≤ T := Nat.floor_le (zero_le_one.trans hT)
    have hMN : M ≤ N := Nat.cast_le.mp (hMT.trans (le_of_not_ge h))
    have hTm : T ≤ 2 * (M : ℝ) := by
      have hp := Nat.lt_floor_add_one T
      change T < (M : ℝ) + 1 at hp
      linarith
    have hTm₂ : (k₁ : ℝ) * S ≤ 4 * (M : ℝ) ^ 2 := by
      rw [← hT₂]
      calc
        T ^ 2 ≤ (2 * (M : ℝ)) ^ 2 := by gcongr
        _ = _ := by ring
    refine ⟨M, hM, hMN, hMT, ?_⟩
    have hM₂ : 0 < (M : ℝ) ^ 2 := by positivity
    apply (div_le_iff₀ hM₂).mpr
    calc
      (k₁ : ℝ) * A = ((k₁ : ℝ) * S) * S := by rw [← hS₂]; ring
      _ ≤ (4 * (M : ℝ) ^ 2) * S := mul_le_mul_of_nonneg_right hTm₂ (by positivity)
      _ ≤ (4 * S + (k₁ : ℝ) * A / (N : ℝ) ^ 2) * (M : ℝ) ^ 2 := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hM₂.le
  obtain ⟨n, hn, hnM, x₁, x₂, hx, hx₂, hx₁⟩ := quadratic_combination hk₁ hM hbc hc
  have hfirst : (M : ℝ) ^ 2 / k₁ ≤ S := by
    apply (div_le_iff₀ hk₁₀).mpr
    rw [mul_comm, ← hT₂]
    gcongr
  have hsecond : ∀ k : ℝ, 0 ≤ k → k ≤ (k₁ : ℝ) + k₂ →
      k / k₁ * (|(b : ℝ)| * ((k₁ : ℝ) / M) ^ 2) ≤
        4 * S + (k₁ : ℝ) * A / (N : ℝ) ^ 2 := by
    intro k hk₀ hk
    refine le_trans ?_ hbound
    calc
      k / (k₁ : ℝ) * (|(b : ℝ)| * ((k₁ : ℝ) / M) ^ 2) ≤
          (((k₁ : ℝ) + k₂) / k₁) * (B * ((k₁ : ℝ) / M) ^ 2) := by gcongr
      _ = (k₁ : ℝ) * A / (M : ℝ) ^ 2 := by dsimp [A]; field_simp
  have hx₂' := hsecond (k₁ : ℝ) hk₁₀.le (le_add_of_nonneg_right hk₂₀)
  rw [div_self hk₁₀.ne', one_mul] at hx₂'
  have hx₁' := hsecond (k₂ : ℝ) hk₂₀ (le_add_of_nonneg_left hk₁₀.le)
  have ha : (k₁ : ℝ) * ((k₁ : ℝ) + k₂) * B / (N : ℝ) ^ 2 =
      (k₁ : ℝ) * A / (N : ℝ) ^ 2 := by dsimp [A]; ring
  refine ⟨n, hn, hnM.trans hMN, x₁, x₂, hx, hx₁.trans ?_, hx₂.trans ?_⟩
  · rw [ha]
    change _ ≤ 5 * S + (k₁ : ℝ) * A / (N : ℝ) ^ 2
    linarith
  · rw [ha]
    change _ ≤ 5 * S + (k₁ : ℝ) * A / (N : ℝ) ^ 2
    linarith

theorem quadratic_combination_lift {q r N t : ℕ} (hq : 0 < q) (hqr : q ≤ r)
    (hN : 0 < N) {b c : ℤ} (hbc : Int.ModEq ((q + t * r : ℕ) : ℤ) (b * r) (c ^ 2))
    (hc : Nat.Coprime c.natAbs (q + t * r)) {L : ℝ} (hL : 1 ≤ L)
    (ht : (t : ℝ) ≤ L) (hb : |(b : ℝ)| ≤ L) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ ∃ x y : ℤ,
      (n : ℤ) ^ 2 = x * q + y * r ∧
      |(x : ℝ)| + |(y : ℝ)| ≤ 40 * L ^ 2 * Real.sqrt (r : ℝ) +
        24 * L ^ 4 * (r : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
  let k := q + t * r
  have hk₀ : 0 < k := hq.trans_le (Nat.le_add_right _ _)
  have hr₀ : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
  have hL₀ := zero_le_one.trans hL
  have hkr : (k : ℝ) ≤ 2 * L * (r : ℝ) := by
    dsimp only [k]
    push_cast
    have hqr' : (q : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hqr
    have h1 := mul_le_mul_of_nonneg_right ht hr₀
    have h2 := mul_le_mul_of_nonneg_right hL hr₀
    linarith
  have hkr' : (k : ℝ) + r ≤ 3 * L * (r : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hL hr₀
    linarith
  obtain ⟨n, hn₀, hnN, u, v, huv, hu, hv⟩ :=
    quadratic_combination_balanced hk₀ hN hbc hc hL hb
  let D := 10 * L * Real.sqrt (r : ℝ) + 6 * L ^ 3 * (r : ℝ) ^ 2 / (N : ℝ) ^ 2
  have hD₀ : 0 ≤ D := by positivity
  have hs : Real.sqrt (((k : ℝ) + r) * L) ≤ 2 * L * Real.sqrt (r : ℝ) := by
    calc
      Real.sqrt (((k : ℝ) + r) * L) ≤ Real.sqrt ((3 * L * (r : ℝ)) * L) := by gcongr
      _ ≤ Real.sqrt ((4 * L ^ 2) * (r : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have h := mul_nonneg (sq_nonneg L) hr₀
        nlinarith
      _ = _ := by
        rw [show 4 * L ^ 2 = (2 * L) ^ 2 by ring, Real.sqrt_mul (sq_nonneg (2 * L)),
          Real.sqrt_sq (by positivity : 0 ≤ 2 * L)]
  have hp : (k : ℝ) * ((k : ℝ) + r) * L / (N : ℝ) ^ 2 ≤
      6 * L ^ 3 * (r : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
    calc
      _ ≤ (2 * L * (r : ℝ)) * (3 * L * (r : ℝ)) * L / (N : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have hd : 5 * Real.sqrt (((k : ℝ) + r) * L) +
      (k : ℝ) * ((k : ℝ) + r) * L / (N : ℝ) ^ 2 ≤ D := by
    dsimp only [D]
    linarith
  have hu' := hu.trans hd
  have hv' := hv.trans hd
  refine ⟨n, hn₀, hnN, u, u * (t : ℤ) + v, ?_, ?_⟩
  · rw [huv]
    dsimp [k]
    ring
  · push_cast
    calc
      _ ≤ |(u : ℝ)| + (|(u : ℝ) * t| + |(v : ℝ)|) := by
        gcongr
        exact abs_add_le _ _
      _ = |(u : ℝ)| + (|(u : ℝ)| * (t : ℝ) + |(v : ℝ)|) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (t : ℝ) from Nat.cast_nonneg t)]
      _ ≤ D + (D * L + D) := by gcongr
      _ ≤ (4 * L) * D := by
        have h := mul_le_mul_of_nonneg_right hL hD₀
        linarith
      _ = _ := by dsimp [D]; ring

def ShiftedSquareCosetBound (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q r : ℕ, 0 < q → q < r → q.Coprime r →
    ∃ (t : ℕ) (b c : ℤ), Int.ModEq ((q + t * r : ℕ) : ℤ) (b * r) (c ^ 2) ∧
      Nat.Coprime c.natAbs (q + t * r) ∧ (t : ℝ) ≤ C * (r : ℝ) ^ η ∧
      |(b : ℝ)| ≤ C * (r : ℝ) ^ η

theorem moderate_gap_estimate {δ : ℝ} (hδ : 0 ≤ δ)
    (hcoset : ShiftedSquareCosetBound (δ / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r N : ℕ), 0 < q → q < r → q.Coprime r → 1 ≤ N →
      ∃ (n : ℕ) (x y : ℤ), 1 ≤ n ∧ n ≤ N ∧
        (n : ℤ) ^ 2 = x * (q : ℤ) + y * (r : ℤ) ∧
        |(x : ℝ)| + |(y : ℝ)| ≤ C * ((r : ℝ) ^ (1 / 2 + δ) +
          (r : ℝ) ^ (2 + δ) / (N : ℝ) ^ 2) := by
  obtain ⟨K, hK, hroot⟩ := hcoset
  let D := max 1 K
  have hD : 1 ≤ D := le_max_left ..
  have hD₀ := zero_le_one.trans hD
  refine ⟨40 * D ^ 4, by positivity, ?_⟩
  intro q r N hq hqr hcop hN
  have hr : 0 < r := hq.trans hqr
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hr₀ := zero_lt_one.trans_le hr₁
  let L := D * (r : ℝ) ^ (δ / 4)
  have hL : 1 ≤ L := by
    have hrpow := Real.one_le_rpow hr₁ (show 0 ≤ δ / 4 by positivity)
    simpa only [one_mul] using mul_le_mul hD hrpow zero_le_one hD₀
  obtain ⟨t, b, c, hbc, hc, ht, hb⟩ := hroot q r hq hqr hcop
  have hle : K * (r : ℝ) ^ (δ / 4) ≤ L :=
    mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  obtain ⟨n, hn, hnN, x, y, hxy, hcoeff⟩ :=
    quadratic_combination_lift hq hqr.le hN hbc hc hL (ht.trans hle) (hb.trans hle)
  refine ⟨n, x, y, hn, hnN, hxy, hcoeff.trans ?_⟩
  have hL₂ : L ^ 2 = D ^ 2 * (r : ℝ) ^ (δ / 2) := by
    dsimp only [L]
    rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (δ / 4)) 2, ← Real.rpow_mul hr₀.le]
    congr 2
    push_cast
    ring
  have hL₄ : L ^ 4 = D ^ 4 * (r : ℝ) ^ δ := by
    dsimp only [L]
    rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (δ / 4)) 4, ← Real.rpow_mul hr₀.le]
    congr 2
    push_cast
    ring
  have hfirst : (r : ℝ) ^ (δ / 2) * Real.sqrt (r : ℝ) ≤ (r : ℝ) ^ (1 / 2 + δ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr₀]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith)
  have hsecond : (r : ℝ) ^ δ * (r : ℝ) ^ 2 = (r : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_natCast (r : ℝ) 2]
    rw [← Real.rpow_add hr₀]
    congr 1
    push_cast
    ring
  have hD₂ : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  rw [hL₂, hL₄, ← mul_assoc 40, mul_assoc (40 * D ^ 2), ← mul_assoc 24,
    mul_assoc (24 * D ^ 4), hsecond]
  calc
    _ ≤ (40 * D ^ 4) * (r : ℝ) ^ (1 / 2 + δ) +
        (40 * D ^ 4) * (r : ℝ) ^ (2 + δ) / (N : ℝ) ^ 2 := by
      gcongr
      norm_num
    _ = _ := by ring

def SquareCosetBound (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q r : ℕ, 0 < q → q < r → q.Coprime r →
    ∃ b c : ℤ, Int.ModEq (q : ℤ) (b * r) (c ^ 2) ∧
      Nat.Coprime c.natAbs q ∧ |(b : ℝ)| ≤ C * (q : ℝ) ^ η

theorem squareCosetBound_of_eventual {η : ℝ} (hη : 0 ≤ η) {R : ℕ} {C : ℝ} (hC : 0 < C)
    (hroot : ∀ q r : ℕ, 0 < q → q < r → q.Coprime r → R ≤ q →
      ∃ b c : ℤ, Int.ModEq (q : ℤ) (b * r) (c ^ 2) ∧
        Nat.Coprime c.natAbs q ∧ |(b : ℝ)| ≤ C * (q : ℝ) ^ η) :
    SquareCosetBound η := by
  let K := max C (R : ℝ)
  refine ⟨K, hC.trans_le (le_max_left _ _), ?_⟩
  intro q r hq hqr hcop
  by_cases h : R ≤ q
  · obtain ⟨b, c, hbc, hc, hb⟩ := hroot q r hq hqr hcop h
    exact ⟨b, c, hbc, hc, hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  let b := Int.emod (r : ℤ) (q : ℤ)
  have hqi : 0 < (q : ℤ) := by exact_mod_cast hq
  have hb : b ≡ (r : ℤ) [ZMOD (q : ℤ)] := Int.mod_modEq _ _
  have hb0 : 0 ≤ b := Int.emod_nonneg _ hqi.ne'
  have hbq : b < (q : ℤ) := Int.emod_lt_of_pos _ hqi
  have hbR : (b : ℝ) ≤ (R : ℝ) := by exact_mod_cast hbq.le.trans (by exact_mod_cast (le_of_not_ge h))
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hK : 0 ≤ K := (hC.trans_le (le_max_left _ _)).le
  refine ⟨b, (r : ℤ), ?_, by simpa using hcop.symm, ?_⟩
  · simpa [pow_two] using hb.mul_right (r : ℤ)
  · rw [abs_of_nonneg (by exact_mod_cast hb0)]
    exact hbR.trans ((le_max_right _ _).trans (le_mul_of_one_le_right hK (Real.one_le_rpow hq₁ hη)))

theorem shiftedSquareCosetBound_of_eventual {η : ℝ} (hη : 0 ≤ η)
    {R : ℕ} {C : ℝ} (hC : 0 < C)
    (hroot : ∀ q r : ℕ, 0 < q → q < r → q.Coprime r → R ≤ r →
      ∃ (t : ℕ) (b c : ℤ), Int.ModEq ((q + t * r : ℕ) : ℤ) (b * r) (c ^ 2) ∧
        Nat.Coprime c.natAbs (q + t * r) ∧ (t : ℝ) ≤ C * (r : ℝ) ^ η ∧
        |(b : ℝ)| ≤ C * (r : ℝ) ^ η) : ShiftedSquareCosetBound η := by
  let K := max C (R : ℝ)
  have hK : 0 < K := hC.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro q r hq hqr hcop
  by_cases h : R ≤ r
  · obtain ⟨t, b, c, hbc, hc, ht, hb⟩ := hroot q r hq hqr hcop h
    have hle := mul_le_mul_of_nonneg_right (le_max_left C (R : ℝ))
      (Real.rpow_nonneg (Nat.cast_nonneg r) η)
    exact ⟨t, b, c, hbc, hc, ht.trans hle, hb.trans hle⟩
  have hr₁ : 1 ≤ (r : ℝ) := by exact_mod_cast hq.trans hqr
  have hrR : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_of_not_ge h
  refine ⟨0, (r : ℤ), (r : ℤ), ?_, by simpa using hcop.symm, by positivity, ?_⟩
  · rw [pow_two]
  · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg r)]
    exact hrR.trans ((le_max_right _ _).trans (le_mul_of_one_le_right hK.le (Real.one_le_rpow hr₁ hη)))

theorem large_gap_estimate {δ : ℝ} (hδ : 0 ≤ δ)
    (hcoset : SquareCosetBound (1 / 4 + δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r N : ℕ), 0 < q → q < r → q.Coprime r → 1 ≤ N →
      ∃ (n : ℕ) (x y : ℤ), 1 ≤ n ∧ n ≤ N ∧
        (n : ℤ) ^ 2 = x * (q : ℤ) + y * (r : ℤ) ∧
        |(x : ℝ)| + |(y : ℝ)| ≤ C * ((q : ℝ) ^ (1 / 8 + δ / 2) * (r : ℝ) ^ (1 / 2 : ℝ) +
          (q : ℝ) ^ (5 / 4 + δ) * (r : ℝ) / (N : ℝ) ^ 2) := by
  obtain ⟨K, hK, hroot⟩ := hcoset
  let D := max 1 K
  have hD : 1 ≤ D := le_max_left ..
  have hD₀ := zero_le_one.trans hD
  refine ⟨20 * D, by positivity, ?_⟩
  intro q r N hq hqr hcop hN
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq₀ := zero_lt_one.trans_le hq₁
  have hqr' : (q : ℝ) ≤ r := Nat.cast_le.mpr hqr.le
  have hqr'': (q : ℝ) + r ≤ 2 * r := by linarith
  let B := D * (q : ℝ) ^ (1 / 4 + δ)
  have hB : 1 ≤ B := by
    have hqpow := Real.one_le_rpow hq₁ (show 0 ≤ 1 / 4 + δ by linarith)
    simpa only [one_mul] using mul_le_mul hD hqpow zero_le_one hD₀
  obtain ⟨b, c, hbc, hc, hb⟩ := hroot q r hq hqr hcop
  have hb' : |(b : ℝ)| ≤ B := hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  obtain ⟨n, hn, hnN, x, y, hxy, hx, hy⟩ := quadratic_combination_balanced hq hN hbc hc hB hb'
  refine ⟨n, x, y, hn, hnN, hxy, ?_⟩
  have hs : Real.sqrt (((q : ℝ) + r) * B) ≤
      2 * D * ((q : ℝ) ^ (1 / 8 + δ / 2) * (r : ℝ) ^ (1 / 2 : ℝ)) := by
    have hsD : Real.sqrt (2 * D) ≤ 2 * D := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h := mul_le_mul_of_nonneg_right hD hD₀
      nlinarith
    have hsq : Real.sqrt ((q : ℝ) ^ (1 / 4 + δ)) = (q : ℝ) ^ (1 / 8 + δ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq₀.le]
      congr 1
      ring
    calc
      _ ≤ Real.sqrt ((2 * (r : ℝ)) * B) := by gcongr
      _ = Real.sqrt ((2 * D) * ((q : ℝ) ^ (1 / 4 + δ) * (r : ℝ))) := by dsimp [B]; congr 1; ring
      _ = Real.sqrt (2 * D) * ((q : ℝ) ^ (1 / 8 + δ / 2) * (r : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [Real.sqrt_mul (x := 2 * D) (by positivity),
          Real.sqrt_mul (x := (q : ℝ) ^ (1 / 4 + δ)) (by positivity), hsq,
          Real.sqrt_eq_rpow (r : ℝ)]
      _ ≤ _ := by gcongr
  have hp : (q : ℝ) * ((q : ℝ) + r) * B / (N : ℝ) ^ 2 ≤
      2 * D * ((q : ℝ) ^ (5 / 4 + δ) * (r : ℝ) / (N : ℝ) ^ 2) := by
    have hex : (q : ℝ) ^ (1 / 4 + δ) * (q : ℝ) = (q : ℝ) ^ (5 / 4 + δ) := by
      nth_rw 2 [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hq₀]
      congr 1
      ring
    calc
      _ ≤ (q : ℝ) * (2 * (r : ℝ)) * B / (N : ℝ) ^ 2 := by gcongr
      _ = 2 * D * ((q : ℝ) ^ (1 / 4 + δ) * (q : ℝ) * (r : ℝ) / (N : ℝ) ^ 2) := by dsimp [B]; ring
      _ = _ := by rw [hex]
  have hp₀ : 0 ≤ (q : ℝ) ^ (5 / 4 + δ) * (r : ℝ) / (N : ℝ) ^ 2 := by positivity
  have hm := mul_nonneg hD₀ hp₀
  linarith only [hx, hy, hs, hp, hm]

end ZaharescuLattice

namespace ZaharescuReduction

theorem from_coset_estimates
    (hlarge : ∀ δ : ℝ, 0 < δ → ZaharescuLattice.SquareCosetBound (1 / 4 + δ))
    (hmoderate : ∀ δ : ℝ, 0 < δ → ZaharescuLattice.ShiftedSquareCosetBound (δ / 4)) :
    (letI := Classical.propDecidable;
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ α : ℝ, ∀ N : ℕ, 2 ≤ N →
          ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
            ∃ m : ℤ, |α * ((n : ℝ) ^ 2) - (m : ℝ)| ≤ C * (N : ℝ) ^ (-((4 : ℝ) / 7) + ε)) := by
  apply zaharescu_of_basis_estimates
  · intro δ hδ
    simpa [BasisEstimate, largeGapBound] using ZaharescuLattice.large_gap_estimate hδ.le (hlarge δ hδ)
  · intro δ hδ
    simpa [BasisEstimate, moderateGapBound] using ZaharescuLattice.moderate_gap_estimate hδ.le (hmoderate δ hδ)

end ZaharescuReduction

namespace ZaharescuApprox

theorem dirichlet_real (α Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ r : ℚ, (r.den : ℝ) ≤ Q ∧ |α - (r : ℝ)| ≤ 1 / (Q * r.den) := by
  have hQ₀ : 0 ≤ Q := zero_le_one.trans hQ
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α (Nat.floor_pos.mpr hQ)
  refine ⟨r, (Nat.cast_le.mpr hden).trans (Nat.floor_le hQ₀), hr.trans ?_⟩
  apply one_div_le_one_div_of_le (mul_pos (zero_lt_one.trans_le hQ) (Nat.cast_pos.mpr r.pos))
  gcongr
  exact (Nat.lt_floor_add_one Q).le

theorem mul_den_sq (α : ℝ) (r : ℚ) :
    ∃ m : ℤ, |α * ((r.den : ℝ) ^ 2) - (m : ℝ)| =
      |α - (r : ℝ)| * (r.den : ℝ) ^ 2 := by
  refine ⟨r.num * (r.den : ℤ), ?_⟩
  have hden : (r.den : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr r.pos)
  have h : α * ((r.den : ℝ) ^ 2) - ((r.num * (r.den : ℤ) : ℤ) : ℝ) =
      (α - (r : ℝ)) * (r.den : ℝ) ^ 2 := by
    push_cast
    rw [Rat.cast_def]
    field_simp
  rw [h, abs_mul, abs_of_nonneg (sq_nonneg (r.den : ℝ))]

theorem small_den (α : ℝ) {N : ℕ} (hN : 1 ≤ N) {r : ℚ}
    (hden : (r.den : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 7))
    (happrox : |α - (r : ℝ)| ≤ 1 / ((N : ℝ) ^ ((8 : ℝ) / 7) * r.den)) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
      ∃ m : ℤ, |α * ((n : ℝ) ^ 2) - (m : ℝ)| ≤ (N : ℝ) ^ (-((4 : ℝ) / 7)) := by
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hden₀ : 0 < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hp₀ : 0 < (N : ℝ) ^ ((8 : ℝ) / 7) := Real.rpow_pos_of_pos hN₀ _
  obtain ⟨m, hm⟩ := mul_den_sq α r
  refine ⟨r.den, r.pos, Nat.cast_le.mp (hden.trans ?_), m, ?_⟩
  · simpa using Real.rpow_le_rpow_of_exponent_le hN₁ (show (4 : ℝ) / 7 ≤ 1 by norm_num)
  rw [hm]
  calc
    |α - (r : ℝ)| * (r.den : ℝ) ^ 2 ≤
        (1 / ((N : ℝ) ^ ((8 : ℝ) / 7) * r.den)) * (r.den : ℝ) ^ 2 := by gcongr
    _ = (r.den : ℝ) / (N : ℝ) ^ ((8 : ℝ) / 7) := by
      field_simp
    _ ≤ (N : ℝ) ^ ((4 : ℝ) / 7) / (N : ℝ) ^ ((8 : ℝ) / 7) := by gcongr
    _ = (N : ℝ) ^ (-((4 : ℝ) / 7)) := by
      rw [← Real.rpow_sub hN₀]
      congr 1
      ring

theorem small_den_or_approx (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
      ∃ m : ℤ, |α * ((n : ℝ) ^ 2) - (m : ℝ)| ≤ (N : ℝ) ^ (-((4 : ℝ) / 7))) ∨
      ∃ r : ℚ, (N : ℝ) ^ ((4 : ℝ) / 7) < (r.den : ℝ) ∧
        (r.den : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 7) ∧
        |α - (r : ℝ)| ≤ 1 / ((N : ℝ) ^ ((8 : ℝ) / 7) * r.den) := by
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨r, hr, ha⟩ := dirichlet_real α ((N : ℝ) ^ ((8 : ℝ) / 7))
    (Real.one_le_rpow hN₁ (by norm_num))
  by_cases h : (r.den : ℝ) ≤ (N : ℝ) ^ ((4 : ℝ) / 7)
  · exact Or.inl (small_den α hN h ha)
  · exact Or.inr ⟨r, lt_of_not_ge h, hr, ha⟩

end ZaharescuApprox
