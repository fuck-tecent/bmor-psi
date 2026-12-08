import Mathlib
import Main
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.DynShiftSieve
import Conjectures.Goldbach.KcDeviationMultiplesComparison.B

/-!
Karalis-Cleveland Prop. 3AC (multiples of V, one small prime in a short interval).
Route: (1) for n a multiple of V the deviation equals a sum of gW t * w (n -+ t), gW = (w - c0) on
t coprime to V; (2) a Fourier Cauchy-Schwarz over residue classes mod V bounds the square sum by
corr_g(0) corr_f(0) + 2 sum_k corr_g(V k) corr_f(V k); (3) the diagonal is Chebyshev;
(4) the off-diagonal is Cauchy-Schwarz between the Selberg pair sieve (corr_f(d) << L S(d)) and the
class energy sum_k corr_g(V k)^2 << c0 H^3 / (phi(V) Z^2), proved by the circle method under GRH.
-/

-- @@ arcs
namespace KcMC
open Finset

theorem arcs_V_pos (Z : ℕ) : 0 < Vn Z :=
  Finset.prod_pos (fun _ hp => (Finset.mem_filter.mp hp).2.pos)

theorem arcs_prime_dvd_V {Z p : ℕ} (hp : p.Prime) (hd : p ∣ Vn Z) : p ≤ Z := by
  unfold Vn at hd
  obtain ⟨a, ha, hpa⟩ := Prime.exists_mem_finset_dvd hp.prime hd
  have ha' := Finset.mem_filter.mp ha
  have h1 : p = a := (Nat.prime_dvd_prime_iff_eq hp ha'.2).mp hpa
  have h2 := Finset.mem_range.mp ha'.1
  omega

theorem arcs_dvd_V {Z p : ℕ} (hp : p.Prime) (hpZ : p ≤ Z) : p ∣ Vn Z :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

theorem arcs_pf_q2 {Z q : ℕ} (hq : Squarefree q) (hq0 : q ≠ 0) :
    (q / Nat.gcd q (Vn Z)).primeFactors = q.primeFactors.filter (fun p => ¬ p ≤ Z) := by
  have hg : Nat.gcd q (Vn Z) ∣ q := Nat.gcd_dvd_left _ _
  have hgpos : 0 < Nat.gcd q (Vn Z) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq0)
  have hq2 : q / Nat.gcd q (Vn Z) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hg) hgpos).ne'
  have hmul : Nat.gcd q (Vn Z) * (q / Nat.gcd q (Vn Z)) = q := Nat.mul_div_cancel' hg
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpd, -⟩
    have hpq : p ∣ q := hpd.trans (Nat.div_dvd_of_dvd hg)
    refine ⟨⟨hp, hpq, hq0⟩, fun hpZ => ?_⟩
    have h1 : p ∣ Nat.gcd q (Vn Z) := Nat.dvd_gcd hpq (arcs_dvd_V hp hpZ)
    have h2 : p * p ∣ q := hmul ▸ Nat.mul_dvd_mul h1 hpd
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hq p h2))
  · rintro ⟨⟨hp, hpq, -⟩, hpZ⟩
    refine ⟨hp, ?_, hq2⟩
    have hng : ¬ p ∣ Nat.gcd q (Vn Z) :=
      fun h => hpZ (arcs_prime_dvd_V hp (h.trans (Nat.gcd_dvd_right _ _)))
    rw [← hmul] at hpq
    exact ((Nat.Prime.dvd_mul hp).mp hpq).resolve_left hng

theorem arcs_totient_sqf {n : ℕ} (hn : Squarefree n) :
    (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree hn] at h
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  have h' : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    have h2 : n * Nat.totient n = n * ∏ p ∈ n.primeFactors, (p - 1) := by
      rw [Nat.mul_comm n (Nat.totient n)]; exact h
    exact Nat.eq_of_mul_eq_mul_left hn0 h2
  rw [h', Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  rw [Nat.cast_sub this, Nat.cast_one]

noncomputable def arcs_g (Z : ℕ) (p : ℕ) : ℝ :=
  if p ≤ Z then (p : ℝ) - 1 else 1 / ((p : ℝ) - 1) ^ 3

theorem arcs_term {Z q : ℕ} (hq : Squarefree q) (hq0 : q ≠ 0) :
    (Nat.totient q : ℝ) / ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 4 =
      ∏ p ∈ q.primeFactors, arcs_g Z p := by
  have hsq2 : Squarefree (q / Nat.gcd q (Vn Z)) :=
    hq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  rw [arcs_totient_sqf hq, arcs_totient_sqf hsq2, arcs_pf_q2 hq hq0]
  unfold arcs_g
  rw [Finset.prod_ite, ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ≤ Z)]
  have hB : 0 < ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ≤ Z), ((p : ℝ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have h2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    have h3 : (2:ℝ) ≤ p := by exact_mod_cast h2
    linarith
  rw [show ∏ x ∈ q.primeFactors.filter (fun p => ¬ p ≤ Z), (1 / ((x:ℝ) - 1) ^ 3) =
      1 / (∏ p ∈ q.primeFactors.filter (fun p => ¬ p ≤ Z), ((p : ℝ) - 1)) ^ 3 by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]]
  field_simp

theorem arcs_tele (Z : ℕ) (hZ : 1 ≤ Z) : ∀ M, Z ≤ M →
    ∑ m ∈ Finset.Ioc Z M, 1 / ((m : ℝ)) ^ 3 ≤ 1 / (Z : ℝ) ^ 2 - 1 / (M : ℝ) ^ 2 := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ M hZM ih =>
    rw [Finset.sum_Ioc_succ_top hZM]
    have hM1 : (1:ℝ) ≤ M := by exact_mod_cast (hZ.trans hZM)
    have key : 1 / ((M + 1 : ℕ) : ℝ) ^ 3 ≤ 1 / (M : ℝ) ^ 2 - 1 / ((M + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      have e : 1 / (M : ℝ) ^ 2 - 1 / ((M:ℝ) + 1) ^ 2 - 1 / ((M:ℝ) + 1) ^ 3 =
          ((M:ℝ)^2 + 3 * M + 1) / ((M:ℝ)^2 * ((M:ℝ) + 1)^3) := by
        field_simp; ring
      have : 0 ≤ ((M:ℝ)^2 + 3 * M + 1) / ((M:ℝ)^2 * ((M:ℝ) + 1)^3) := by positivity
      linarith
    linarith


theorem arcs_c0_nonneg (Z : ℕ) : 0 ≤ c0 (Vn Z) := by
  unfold c0; positivity

theorem arcs_Z_le (Z : ℕ) (hZ : 2 ≤ Z) : Z ≤ 2 * Vn Z := by
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (Z / 2) (by omega)
  have hpV : p ∣ Vn Z := arcs_dvd_V hp (by omega)
  have := Nat.le_of_dvd (arcs_V_pos Z) hpV
  omega

theorem arcs_phi_sq {Z q : ℕ} (hZ : 2 ≤ Z) (hq : Squarefree q) (hq0 : q ≠ 0) :
    (q : ℝ) ≤ (Vn Z : ℝ) * ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 2 := by
  have hg : Nat.gcd q (Vn Z) ∣ q := Nat.gcd_dvd_left _ _
  have hgV : Nat.gcd q (Vn Z) ≤ Vn Z := Nat.le_of_dvd (arcs_V_pos Z) (Nat.gcd_dvd_right _ _)
  have hsq2 : Squarefree (q / Nat.gcd q (Vn Z)) := hq.squarefree_of_dvd (Nat.div_dvd_of_dvd hg)
  have hq2 : ((q / Nat.gcd q (Vn Z) : ℕ) : ℝ) ≤ ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 2 := by
    rw [arcs_totient_sqf hsq2, ← Finset.prod_pow]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq2]
    rw [Nat.cast_prod]
    apply Finset.prod_le_prod₀
    · intro p _; positivity
    · intro p hp
      rw [arcs_pf_q2 hq hq0] at hp
      have hpZ := (Finset.mem_filter.mp hp).2
      have : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      nlinarith
  have hmul : (q:ℝ) = (Nat.gcd q (Vn Z) : ℝ) * ((q / Nat.gcd q (Vn Z) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg).symm
  rw [hmul]
  have h1 : (Nat.gcd q (Vn Z) : ℝ) ≤ Vn Z := by exact_mod_cast hgV
  calc (Nat.gcd q (Vn Z) : ℝ) * ((q / Nat.gcd q (Vn Z) : ℕ) : ℝ)
      ≤ (Vn Z : ℝ) * ((q / Nat.gcd q (Vn Z) : ℕ) : ℝ) := by gcongr
    _ ≤ _ := by gcongr

def arcs_Cs (q : ℕ) : Finset ℕ := (Finset.range (q + 1)).filter (fun c => Nat.Coprime c q)

theorem arcs_card (q : ℕ) (hq : 1 ≤ q) :
    (arcs_Cs q).card ≤ 2 * Nat.totient q ∧ (arcs_Cs q).card ≤ 2 * q := by
  unfold arcs_Cs
  have h1 : ((Finset.range (q+1)).filter (fun c => Nat.Coprime c q)).card ≤
      ((Finset.range q).filter (fun c => Nat.Coprime c q)).card + 1 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_le _ _
    · omega
  have h2 : ((Finset.range q).filter (fun c => Nat.Coprime c q)).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    apply Finset.filter_congr
    intro c _
    exact Nat.coprime_comm
  have h3 : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have h4 := Nat.totient_le q
  omega

noncomputable def arcs_lor (s x0 α : ℝ) : ℝ := 1 / (1 + (s * α - s * x0) ^ 2)

theorem arcs_lor_cont (s x0 : ℝ) : Continuous (arcs_lor s x0) := by
  have h : Continuous (fun α : ℝ => (1:ℝ) + (s * α - s * x0) ^ 2) := by fun_prop
  have h2 : ∀ α : ℝ, (1:ℝ) + (s * α - s * x0) ^ 2 ≠ 0 := fun α => by positivity
  exact continuous_const.div h h2

theorem arcs_lor_nonneg (s x0 α : ℝ) : 0 ≤ arcs_lor s x0 α := by
  unfold arcs_lor; positivity

theorem arcs_lor_int (s x0 : ℝ) (hs : 0 < s) :
    ∫ α in (0:ℝ)..1, arcs_lor s x0 α ≤ Real.pi / s := by
  unfold arcs_lor
  have h := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun x : ℝ => 1 / (1 + x ^ 2)) hs.ne' (s * x0)
  rw [h, integral_one_div_one_add_sq, smul_eq_mul]
  have h1 := Real.arctan_lt_pi_div_two (s * 1 - s * x0)
  have h2 := Real.neg_pi_div_two_lt_arctan (s * 0 - s * x0)
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hs.le)
  linarith

theorem arcs_Qs_nonneg (V a b : ℕ) (α : ℝ) (hV : 0 < V) : 0 ≤ Qs V a b α := by
  unfold Qs
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))

theorem arcs_Qs_cont (V a b : ℕ) : Continuous (Qs V a b) := by
  unfold Qs Gs ephase
  fun_prop

theorem arcs_dirichlet (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) (hn : 0 < n) :
    ∃ q c : ℕ, 1 ≤ q ∧ q ≤ n ∧ c ≤ q ∧ Nat.Coprime c q ∧
      |α - (c : ℝ) / q| ≤ 1 / (((n : ℝ) + 1) * q) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  have hd : 0 < r.den := r.den_pos
  have hdR : (0:ℝ) < r.den := by exact_mod_cast hd
  rw [Rat.cast_def] at hr
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : |α * r.den - r.num| ≤ 1 / ((n:ℝ) + 1) := by
    have e : α * r.den - r.num = (α - r.num / r.den) * r.den := by field_simp
    rw [e, abs_mul, abs_of_pos hdR]
    calc |α - r.num / r.den| * r.den ≤ 1 / (((n:ℝ) + 1) * r.den) * r.den :=
          mul_le_mul_of_nonneg_right hr hdR.le
      _ = 1 / ((n:ℝ) + 1) := by field_simp
  have hn2 : 1 / ((n:ℝ) + 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hab := abs_lt.mp (lt_of_le_of_lt h1 hn2)
  have hnum0 : 0 ≤ r.num := by
    have h3 : (-1:ℝ) < r.num := by nlinarith [mul_nonneg hα0 hdR.le]
    have h4 : (-1:ℤ) < r.num := by exact_mod_cast h3
    omega
  have hnumle : r.num ≤ r.den := by
    have h3 : (r.num:ℝ) < r.den + 1 := by nlinarith [mul_le_mul_of_nonneg_right hα1 hdR.le]
    have h4 : r.num < (r.den:ℤ) + 1 := by exact_mod_cast h3
    omega
  refine ⟨r.den, r.num.toNat, hd, hden, by omega, ?_, ?_⟩
  · have hc := r.reduced
    have e : r.num.natAbs = r.num.toNat := by omega
    rw [← e]; exact hc
  · have e : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      have : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg hnum0
      exact_mod_cast this
    rw [e]; exact hr

theorem arcs_sq_add (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

theorem arcs_quart (x : ℝ) (hx : 0 ≤ x) : 1 + x ^ 2 ≤ ((1 + x) ^ 2) ^ 2 := by
  nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]

noncomputable def arcs_CQ : ℝ := Classical.choose Q_pointwise

theorem arcs_CQ_pos : 0 < arcs_CQ := (Classical.choose_spec Q_pointwise).1

noncomputable def arcs_E (H : ℕ) : ℝ := arcs_CQ * (H : ℝ) ^ (3/2 : ℝ) * (1 + Real.log H) ^ 5

theorem arcs_E_nonneg (H : ℕ) : 0 ≤ arcs_E H := by
  unfold arcs_E
  have h1 : 0 ≤ Real.log (H : ℝ) := Real.log_natCast_nonneg H
  have h2 : 0 ≤ (H : ℝ) ^ (3/2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h3 := arcs_CQ_pos
  positivity

noncomputable def arcs_A (H Z q : ℕ) : ℝ := if Squarefree q ∧ ¬ q ∣ Vn Z then
  8 * c0 (Vn Z) / (Vn Z : ℝ) * ((H : ℝ) + 1) ^ 2 / ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 2
  else 0

theorem arcs_A_nonneg (H Z q : ℕ) : 0 ≤ arcs_A H Z q := by
  unfold arcs_A
  have hc0 := arcs_c0_nonneg Z
  split_ifs
  · exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hc0) (Nat.cast_nonneg _))
      (by positivity)) (by positivity)
  · exact le_refl _

noncomputable def arcs_T (H Z : ℕ) (u : ℝ) (q c : ℕ) (α : ℝ) : ℝ :=
  2 * arcs_A H Z q ^ 2 * arcs_lor H ((c:ℝ)/q) α +
    4 * arcs_E H ^ 2 * arcs_lor ((q:ℝ) * u ^ 60) ((c:ℝ)/q) α

theorem arcs_T_nonneg (H Z : ℕ) (u : ℝ) (q c : ℕ) (α : ℝ) : 0 ≤ arcs_T H Z u q c α := by
  unfold arcs_T
  exact add_nonneg (mul_nonneg (by positivity) (arcs_lor_nonneg _ _ _))
    (mul_nonneg (by positivity) (arcs_lor_nonneg _ _ _))

set_option maxRecDepth 20000 in
theorem arcs_T_cont (H Z : ℕ) (u : ℝ) (q c : ℕ) : Continuous (arcs_T H Z u q c) := by
  unfold arcs_T
  exact (continuous_const.mul (arcs_lor_cont _ _)).add (continuous_const.mul (arcs_lor_cont _ _))

theorem arcs_T_int (H Z : ℕ) (u : ℝ) (q c : ℕ) (hH : 0 < H) (hu : 0 < u) (hq : 1 ≤ q) :
    ∫ α in (0:ℝ)..1, arcs_T H Z u q c α ≤
      2 * arcs_A H Z q ^ 2 * (Real.pi / H) + 4 * arcs_E H ^ 2 * (Real.pi / ((q:ℝ) * u ^ 60)) := by
  unfold arcs_T
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hq' : (0:ℝ) < (q:ℝ) * u ^ 60 := by
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    positivity
  rw [intervalIntegral.integral_add
    (f := fun α => 2 * arcs_A H Z q ^ 2 * arcs_lor H ((c:ℝ)/q) α)
    (g := fun α => 4 * arcs_E H ^ 2 * arcs_lor ((q:ℝ) * u ^ 60) ((c:ℝ)/q) α)
    ((continuous_const.mul (arcs_lor_cont _ _)).intervalIntegrable _ _)
    ((continuous_const.mul (arcs_lor_cont _ _)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (arcs_lor_int _ _ hH') (by positivity))
    (mul_le_mul_of_nonneg_left (arcs_lor_int _ _ hq') (by positivity))

set_option maxRecDepth 20000 in
theorem arcs_pointwise (H Z a b : ℕ) (u : ℝ) (hu : u ^ 100 = (H:ℝ)) (hu2 : 2 ≤ u) (hZ : 2 ≤ Z)
    (hVL : (Vn Z : ℝ) ≤ Real.log ((H : ℝ) + 1)) (ha : 1 ≤ a) (hb : b ≤ H) (α : ℝ)
    (hα : α ∈ Set.Icc (0:ℝ) 1) :
    Qs (Vn Z) a b α ^ 2 ≤ (∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, ∑ c ∈ arcs_Cs q, arcs_T H Z u q c α) +
      (32 * c0 (Vn Z) * u ^ 170 + arcs_E H) * Qs (Vn Z) a b α := by
  have hu0 : 0 < u := by linarith
  have hVpos := arcs_V_pos Z
  have hc0 : 0 ≤ c0 (Vn Z) := arcs_c0_nonneg Z
  have hH16r : (16:ℝ) ≤ H := by
    rw [← hu]
    calc (16:ℝ) ≤ 2 ^ 100 := by norm_num
      _ ≤ u ^ 100 := pow_le_pow_left₀ (by norm_num) hu2 100
  have hH16 : 16 ≤ H := by exact_mod_cast hH16r
  have hsq : Real.sqrt (H:ℝ) = u ^ 50 := by
    rw [← hu, show u ^ 100 = (u ^ 50) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hu50 : (1:ℝ) ≤ u ^ 50 := one_le_pow₀ (by linarith)
  have hn : 0 < ⌊u ^ 50⌋₊ := Nat.floor_pos.mpr hu50
  obtain ⟨q, c, hq1, hqn, hcq, hcop, hdir⟩ := arcs_dirichlet α hα.1 hα.2 ⌊u ^ 50⌋₊ hn
  have hqR : (0:ℝ) < q := by exact_mod_cast hq1
  have hq50 : (q:ℝ) ≤ u ^ 50 := (Nat.cast_le.mpr hqn).trans (Nat.floor_le (by positivity))
  have hnlt : u ^ 50 < (⌊u ^ 50⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = α - (c:ℝ) / q := ⟨_, rfl⟩
  rw [← hβ] at hdir
  have hβb : |β| ≤ 1 / ((q:ℝ) * u ^ 50) := by
    refine hdir.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    calc (q:ℝ) * u ^ 50 ≤ (q:ℝ) * ((⌊u ^ 50⌋₊ : ℝ) + 1) := mul_le_mul_of_nonneg_left hnlt.le hqR.le
      _ = ((⌊u ^ 50⌋₊ : ℝ) + 1) * q := mul_comm _ _
  have hEn : 0 ≤ arcs_E H := arcs_E_nonneg H
  have hQ0 : 0 ≤ Qs (Vn Z) a b α := arcs_Qs_nonneg _ _ _ _ hVpos
  have hQ := (Classical.choose_spec Q_pointwise).2 H Z a b q c β hH16 hZ hVL ha hb hq1
    (by rw [hsq]; exact hq50) hcop (by rw [hsq]; exact hβb)
  rw [show (c:ℝ)/q + β = α by rw [hβ]; ring] at hQ
  have hite : (if Squarefree q ∧ ¬ q ∣ Vn Z then 8 * c0 (Vn Z) / (Vn Z : ℝ) * ((H : ℝ) + 1) ^ 2 /
            ((1 + (H : ℝ) * |β|) ^ 2 * ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 2) else 0) =
      arcs_A H Z q / (1 + (H:ℝ) * |β|) ^ 2 := by
    unfold arcs_A
    generalize (1 + (H : ℝ) * |β|) ^ 2 = D
    split_ifs <;> ring
  rw [hite] at hQ
  have hQs : Qs (Vn Z) a b α ≤ arcs_A H Z q / (1 + (H:ℝ) * |β|) ^ 2 + arcs_E H := hQ
  have hA0 : 0 ≤ arcs_A H Z q := arcs_A_nonneg H Z q
  have hx0 : 0 ≤ (H:ℝ) * |β| := by positivity
  have hM0 : 0 ≤ arcs_A H Z q / (1 + (H:ℝ) * |β|) ^ 2 := div_nonneg hA0 (by positivity)
  have hS0 : 0 ≤ 32 * c0 (Vn Z) * u ^ 170 + arcs_E H :=
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0) (by positivity)) hEn)
  have hsum0 : 0 ≤ ∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, ∑ c ∈ arcs_Cs q, arcs_T H Z u q c α :=
    Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun c _ => arcs_T_nonneg _ _ _ _ _ _))
  by_cases hm : q ≤ ⌊u ^ 40⌋₊ ∧ |β| ≤ 1 / ((q:ℝ) * u ^ 60)
  · have h1 : Qs (Vn Z) a b α ^ 2 ≤
        2 * (arcs_A H Z q / (1 + (H:ℝ) * |β|) ^ 2) ^ 2 + 2 * arcs_E H ^ 2 := by
      have := pow_le_pow_left₀ hQ0 hQs 2
      have := arcs_sq_add (arcs_A H Z q / (1 + (H:ℝ) * |β|) ^ 2) (arcs_E H)
      linarith
    have h2 : (arcs_A H Z q / (1 + (H:ℝ) * |β|) ^ 2) ^ 2 ≤
        arcs_A H Z q ^ 2 * arcs_lor H ((c:ℝ)/q) α := by
      have e : arcs_lor (H:ℝ) ((c:ℝ)/q) α = 1 / (1 + ((H:ℝ) * |β|) ^ 2) := by
        unfold arcs_lor
        rw [mul_pow, sq_abs, hβ]; ring
      have hk : 1 + ((H:ℝ) * |β|) ^ 2 ≤ ((1 + (H:ℝ) * |β|) ^ 2) ^ 2 := arcs_quart _ hx0
      rw [e, div_pow, mul_one_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hk
    have h3 : (1:ℝ) / 2 ≤ arcs_lor ((q:ℝ) * u ^ 60) ((c:ℝ)/q) α := by
      have hb' : |β| * ((q:ℝ) * u ^ 60) ≤ 1 := (le_div_iff₀ (by positivity)).mp hm.2
      have e : ((q:ℝ) * u ^ 60 * α - (q:ℝ) * u ^ 60 * ((c:ℝ)/q)) ^ 2 =
          (|β| * ((q:ℝ) * u ^ 60)) ^ 2 := by
        rw [mul_pow, sq_abs, hβ]; ring
      unfold arcs_lor
      rw [e]
      have h0 : 0 ≤ |β| * ((q:ℝ) * u ^ 60) := by positivity
      have h7 : (|β| * ((q:ℝ) * u ^ 60)) ^ 2 ≤ 1 := pow_le_one₀ h0 hb'
      have h8 : 0 ≤ (|β| * ((q:ℝ) * u ^ 60)) ^ 2 := sq_nonneg _
      have h9 := one_div_le_one_div_of_le (by linarith : (0:ℝ) < 1 + (|β| * ((q:ℝ) * u ^ 60)) ^ 2)
        (by linarith : 1 + (|β| * ((q:ℝ) * u ^ 60)) ^ 2 ≤ 2)
      exact h9
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (arcs_E H))
    have hterm : Qs (Vn Z) a b α ^ 2 ≤ arcs_T H Z u q c α := by
      unfold arcs_T; linarith
    have hc_mem : c ∈ arcs_Cs q := by
      unfold arcs_Cs; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩
    have hq_mem : q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊ := Finset.mem_Icc.mpr ⟨hq1, hm.1⟩
    have hin : arcs_T H Z u q c α ≤ ∑ c ∈ arcs_Cs q, arcs_T H Z u q c α :=
      Finset.single_le_sum (f := fun c => arcs_T H Z u q c α)
        (fun c _ => arcs_T_nonneg _ _ _ _ _ _) hc_mem
    have hout : ∑ c ∈ arcs_Cs q, arcs_T H Z u q c α ≤
        ∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, ∑ c ∈ arcs_Cs q, arcs_T H Z u q c α :=
      Finset.single_le_sum (f := fun q => ∑ c ∈ arcs_Cs q, arcs_T H Z u q c α)
        (fun q _ => Finset.sum_nonneg (fun c _ => arcs_T_nonneg _ _ _ _ _ _)) hq_mem
    have := mul_nonneg hS0 hQ0
    linarith
  · have hqD : u ^ 30 ≤ (q:ℝ) * (1 + (H:ℝ) * |β|) ^ 2 := by
      by_cases hqP : q ≤ ⌊u ^ 40⌋₊
      · have hβ' : 1 / ((q:ℝ) * u ^ 60) < |β| := lt_of_not_ge (fun h => hm ⟨hqP, h⟩)
        rw [div_lt_iff₀ (by positivity)] at hβ'
        have hxq : u ^ 40 < (H:ℝ) * |β| * q := by
          have e : (H:ℝ) * |β| * q = u ^ 40 * (|β| * ((q:ℝ) * u ^ 60)) := by rw [← hu]; ring
          rw [e]
          exact lt_mul_of_one_lt_right (by positivity) hβ'
        have h1 : ((H:ℝ) * |β|) ^ 2 * q ≤ (1 + (H:ℝ) * |β|) ^ 2 * q := by
          apply mul_le_mul_of_nonneg_right _ hqR.le
          exact pow_le_pow_left₀ hx0 (by linarith) 2
        have h2 : u ^ 80 ≤ ((H:ℝ) * |β|) ^ 2 * q * u ^ 50 := by
          calc u ^ 80 = (u ^ 40) ^ 2 := by ring
            _ ≤ ((H:ℝ) * |β| * q) ^ 2 := pow_le_pow_left₀ (by positivity) hxq.le 2
            _ = ((H:ℝ) * |β|) ^ 2 * q * q := by ring
            _ ≤ ((H:ℝ) * |β|) ^ 2 * q * u ^ 50 :=
                mul_le_mul_of_nonneg_left hq50 (by positivity)
        have h3 : u ^ 30 ≤ ((H:ℝ) * |β|) ^ 2 * q := by
          have hu50' : 0 < u ^ 50 := by positivity
          by_contra hc
          replace hc := lt_of_not_ge hc
          have h5 : ((H:ℝ) * |β|) ^ 2 * q * u ^ 50 < u ^ 30 * u ^ 50 :=
            mul_lt_mul_of_pos_right hc hu50'
          have h6 : u ^ 30 * u ^ 50 = u ^ 80 := by ring
          linarith
        linarith
      · replace hqP := lt_of_not_ge hqP
        have h1 : ((⌊u ^ 40⌋₊ : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast hqP
        have h2 := Nat.lt_floor_add_one (u ^ 40)
        have h3 : u ^ 30 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h4 : 1 ≤ (1 + (H:ℝ) * |β|) ^ 2 := one_le_pow₀ (by linarith)
        have h5 := mul_le_mul_of_nonneg_left h4 hqR.le
        rw [mul_one] at h5
        linarith
    have hMle : arcs_A H Z q / (1 + (H:ℝ) * |β|) ^ 2 ≤ 32 * c0 (Vn Z) * u ^ 170 := by
      unfold arcs_A
      split_ifs with hcond
      · have hΦ := arcs_phi_sq hZ hcond.1 (by omega : q ≠ 0)
        have hHb : ((H:ℝ) + 1) ^ 2 ≤ 4 * u ^ 200 := by
          have h1 : (H:ℝ) + 1 ≤ 2 * H := by linarith
          calc ((H:ℝ) + 1) ^ 2 ≤ (2 * (H:ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = 4 * u ^ 200 := by rw [← hu]; ring
        have hD : 0 < (1 + (H:ℝ) * |β|) ^ 2 := by positivity
        have e : 8 * c0 (Vn Z) / (Vn Z : ℝ) * ((H : ℝ) + 1) ^ 2 /
            ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 2 / (1 + (H:ℝ) * |β|) ^ 2 =
            8 * c0 (Vn Z) * ((H : ℝ) + 1) ^ 2 / ((Vn Z : ℝ) *
              ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 2 * (1 + (H:ℝ) * |β|) ^ 2) := by
          generalize (1 + (H : ℝ) * |β|) ^ 2 = D
          ring
        rw [e]
        have hden : (q:ℝ) * (1 + (H:ℝ) * |β|) ^ 2 ≤ (Vn Z : ℝ) *
            ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 2 * (1 + (H:ℝ) * |β|) ^ 2 :=
          mul_le_mul_of_nonneg_right hΦ hD.le
        have hnum0 : 0 ≤ 8 * c0 (Vn Z) * ((H : ℝ) + 1) ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) hc0) (sq_nonneg _)
        calc _ ≤ 8 * c0 (Vn Z) * ((H : ℝ) + 1) ^ 2 / ((q:ℝ) * (1 + (H:ℝ) * |β|) ^ 2) :=
              div_le_div_of_nonneg_left hnum0 (by positivity) hden
          _ ≤ 8 * c0 (Vn Z) * (4 * u ^ 200) / ((q:ℝ) * (1 + (H:ℝ) * |β|) ^ 2) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left hHb (mul_nonneg (by norm_num) hc0)
          _ ≤ 8 * c0 (Vn Z) * (4 * u ^ 200) / u ^ 30 :=
              div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hc0) (by positivity))
                (by positivity) hqD
          _ = 32 * c0 (Vn Z) * u ^ 170 := by field_simp; ring
      · rw [zero_div]; exact mul_nonneg (mul_nonneg (by norm_num) hc0) (by positivity)
    have hQS : Qs (Vn Z) a b α ≤ 32 * c0 (Vn Z) * u ^ 170 + arcs_E H := by linarith
    have : Qs (Vn Z) a b α ^ 2 ≤ (32 * c0 (Vn Z) * u ^ 170 + arcs_E H) * Qs (Vn Z) a b α := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hQS hQ0
    linarith

set_option maxRecDepth 20000 in
theorem arcs_integral_bound (H Z a b : ℕ) (u : ℝ) (hu : u ^ 100 = (H:ℝ)) (hu2 : 2 ≤ u) (hZ : 2 ≤ Z)
    (hVL : (Vn Z : ℝ) ≤ Real.log ((H : ℝ) + 1)) (ha : 1 ≤ a) (hb : b ≤ H) :
    ∫ α in (0:ℝ)..1, Qs (Vn Z) a b α ^ 2 ≤
      (∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, ((arcs_Cs q).card : ℝ) *
        (2 * arcs_A H Z q ^ 2 * (Real.pi / H) + 4 * arcs_E H ^ 2 * (Real.pi / ((q:ℝ) * u ^ 60)))) +
      (32 * c0 (Vn Z) * u ^ 170 + arcs_E H) * ∫ α in (0:ℝ)..1, Qs (Vn Z) a b α := by
  have hu0 : 0 < u := by linarith
  have hH0 : 0 < H := by
    have : (0:ℝ) < H := by rw [← hu]; positivity
    exact_mod_cast this
  have hQc := arcs_Qs_cont (Vn Z) a b
  have hc2 : ∀ q, Continuous (fun α => ∑ c ∈ arcs_Cs q, arcs_T H Z u q c α) :=
    fun q => continuous_finsetSum _ (fun c _ => arcs_T_cont H Z u q c)
  have hc3 : Continuous (fun α => ∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, ∑ c ∈ arcs_Cs q, arcs_T H Z u q c α) :=
    continuous_finsetSum _ (fun q _ => hc2 q)
  calc ∫ α in (0:ℝ)..1, Qs (Vn Z) a b α ^ 2
      ≤ ∫ α in (0:ℝ)..1, ((∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, ∑ c ∈ arcs_Cs q, arcs_T H Z u q c α) +
          (32 * c0 (Vn Z) * u ^ 170 + arcs_E H) * Qs (Vn Z) a b α) :=
        intervalIntegral.integral_mono_on zero_le_one ((hQc.pow 2).intervalIntegrable _ _)
          ((hc3.add (continuous_const.mul hQc)).intervalIntegrable _ _)
          (fun α hα => arcs_pointwise H Z a b u hu hu2 hZ hVL ha hb α hα)
    _ = (∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, ∑ c ∈ arcs_Cs q, ∫ α in (0:ℝ)..1, arcs_T H Z u q c α) +
          (32 * c0 (Vn Z) * u ^ 170 + arcs_E H) * ∫ α in (0:ℝ)..1, Qs (Vn Z) a b α := by
        rw [intervalIntegral.integral_add
          (f := fun α => ∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, ∑ c ∈ arcs_Cs q, arcs_T H Z u q c α)
          (g := fun α => (32 * c0 (Vn Z) * u ^ 170 + arcs_E H) * Qs (Vn Z) a b α)
          (hc3.intervalIntegrable _ _)
          ((continuous_const.mul hQc).intervalIntegrable _ _),
          intervalIntegral.integral_finsetSum (fun q _ => (hc2 q).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul]
        congr 1
        refine Finset.sum_congr rfl (fun q _ => ?_)
        exact intervalIntegral.integral_finsetSum
          (fun c _ => (arcs_T_cont H Z u q c).intervalIntegrable _ _)
    _ ≤ _ := by
        apply add_le_add_left
        apply Finset.sum_le_sum
        intro q hq
        have hq1 := (Finset.mem_Icc.mp hq).1
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum (fun c _ => arcs_T_int H Z u q c hH0 hu0 hq1)

theorem arcs_qsum (H Z : ℕ) (u : ℝ) (hH : 0 < H) (hu1 : 1 ≤ u) :
    (∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, ((arcs_Cs q).card : ℝ) *
        (2 * arcs_A H Z q ^ 2 * (Real.pi / H) + 4 * arcs_E H ^ 2 * (Real.pi / ((q:ℝ) * u ^ 60)))) ≤
      (4 * Real.pi / H) * (8 * c0 (Vn Z) / (Vn Z : ℝ)) ^ 2 * ((H:ℝ) + 1) ^ 4 *
        (∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, (if Squarefree q ∧ ¬ q ∣ Vn Z then
          (Nat.totient q : ℝ) / ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 4 else 0)) +
      8 * Real.pi * arcs_E H ^ 2 / u ^ 20 := by
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hu0 : 0 < u := by linarith
  calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, ((4 * Real.pi / H) * (8 * c0 (Vn Z) / (Vn Z : ℝ)) ^ 2 *
          ((H:ℝ) + 1) ^ 4 * (if Squarefree q ∧ ¬ q ∣ Vn Z then
            (Nat.totient q : ℝ) / ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 4 else 0)
          + 8 * Real.pi * arcs_E H ^ 2 / u ^ 60) := by
        apply Finset.sum_le_sum
        intro q hq
        have hq1 := (Finset.mem_Icc.mp hq).1
        have hqr : (0:ℝ) < q := by exact_mod_cast hq1
        obtain ⟨hc1, hc2⟩ := arcs_card q hq1
        have hc1' : ((arcs_Cs q).card : ℝ) ≤ 2 * (Nat.totient q : ℝ) := by exact_mod_cast hc1
        have hc2' : ((arcs_Cs q).card : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hc2
        have hx : 0 ≤ 2 * arcs_A H Z q ^ 2 * (Real.pi / H) := by positivity
        have hy : 0 ≤ 4 * arcs_E H ^ 2 * (Real.pi / ((q:ℝ) * u ^ 60)) := by positivity
        have e1 : 2 * (Nat.totient q : ℝ) * (2 * arcs_A H Z q ^ 2 * (Real.pi / H)) =
            (4 * Real.pi / H) * (8 * c0 (Vn Z) / (Vn Z : ℝ)) ^ 2 * ((H:ℝ) + 1) ^ 4 *
              (if Squarefree q ∧ ¬ q ∣ Vn Z then
                (Nat.totient q : ℝ) / ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 4 else 0) := by
          unfold arcs_A; split_ifs <;> ring
        have e2 : 2 * (q:ℝ) * (4 * arcs_E H ^ 2 * (Real.pi / ((q:ℝ) * u ^ 60))) =
            8 * Real.pi * arcs_E H ^ 2 / u ^ 60 := by
          field_simp; ring
        rw [mul_add]
        have h1 := mul_le_mul_of_nonneg_right hc1' hx
        have h2 := mul_le_mul_of_nonneg_right hc2' hy
        linarith
    _ = (4 * Real.pi / H) * (8 * c0 (Vn Z) / (Vn Z : ℝ)) ^ 2 * ((H:ℝ) + 1) ^ 4 *
        (∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, (if Squarefree q ∧ ¬ q ∣ Vn Z then
          (Nat.totient q : ℝ) / ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 4 else 0)) +
        (⌊u ^ 40⌋₊ : ℝ) * (8 * Real.pi * arcs_E H ^ 2 / u ^ 60) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
    _ ≤ _ := by
        apply add_le_add_right
        have hP : (⌊u ^ 40⌋₊ : ℝ) ≤ u ^ 40 := Nat.floor_le (by positivity)
        have hX : 0 ≤ 8 * Real.pi * arcs_E H ^ 2 / u ^ 60 := by positivity
        calc (⌊u ^ 40⌋₊ : ℝ) * (8 * Real.pi * arcs_E H ^ 2 / u ^ 60)
            ≤ u ^ 40 * (8 * Real.pi * arcs_E H ^ 2 / u ^ 60) := mul_le_mul_of_nonneg_right hP hX
          _ = 8 * Real.pi * arcs_E H ^ 2 / u ^ 20 := by field_simp

set_option maxRecDepth 20000 in
theorem arcs_u_ge (H : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ^ 100 = (H:ℝ)) (hH : 2 ^ 100 ≤ H) :
    2 ≤ u := by
  by_contra hcon
  replace hcon := lt_of_not_ge hcon
  have h1 := pow_lt_pow_left₀ hcon hu0 (by norm_num : (100:ℕ) ≠ 0)
  have h2 : ((2 ^ 100 : ℕ) : ℝ) ≤ H := by exact_mod_cast hH
  push_cast at h2
  linarith

theorem arcs_final (u H c Φ V Zr Ca Cd CQ E G A T : ℝ) (hu2 : 2 ≤ u) (hu : u ^ 100 = H)
    (hc : 1 ≤ c) (hΦ : 0 < Φ) (hcΦ : c * Φ = V) (hZr : 0 < Zr)
    (hVZ : V * Zr ^ 2 ≤ 4 * 10 ^ 6 * u ^ 3) (hCa : 0 < Ca) (hCd : 0 < Cd) (hCQ : 0 < CQ)
    (hE0 : 0 ≤ E) (hE : E ≤ CQ * 10 ^ 10 * u ^ 155) (hG : G ≤ Cd * c * u ^ 100 * (100 * u))
    (hA : A ≤ Ca * V / Zr ^ 2)
    (hT : T ≤ (1/2) * ((4 * Real.pi / H) * (8 * c / V) ^ 2 * (H + 1) ^ 4 * A +
      8 * Real.pi * E ^ 2 / u ^ 20 + (32 * c * u ^ 170 + E) * G)) :
    T ≤ (16384 * Ca + 128 * 10 ^ 26 * CQ ^ 2 + 4 * 10 ^ 8 * (32 + CQ * 10 ^ 10) * Cd) *
      c * H ^ 3 / (Φ * Zr ^ 2) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hH : 0 < H := by rw [← hu]; positivity
  have hc0 : 0 < c := by linarith
  have hV : 0 < V := by rw [← hcΦ]; exact mul_pos hc0 hΦ
  have hΦV : Φ ≤ V := by rw [← hcΦ]; nlinarith
  have hD : 0 < Φ * Zr ^ 2 := by positivity
  have hDle : Φ * Zr ^ 2 ≤ 4 * 10 ^ 6 * u ^ 3 :=
    le_trans (mul_le_mul_of_nonneg_right hΦV (sq_nonneg _)) hVZ
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hH3 : u ^ 300 = H ^ 3 := by rw [← hu]; ring
  rw [le_div_iff₀ hD]
  have hcoef : 0 ≤ (4 * Real.pi / H) * (8 * c / V) ^ 2 * (H + 1) ^ 4 := by positivity
  have P1 : (4 * Real.pi / H) * (8 * c / V) ^ 2 * (H + 1) ^ 4 * A * (Φ * Zr ^ 2) ≤
      16384 * Ca * c * H ^ 3 := by
    have h1 : (4 * Real.pi / H) * (8 * c / V) ^ 2 * (H + 1) ^ 4 * A * (Φ * Zr ^ 2) ≤
        (4 * Real.pi / H) * (8 * c / V) ^ 2 * (H + 1) ^ 4 * (Ca * V / Zr ^ 2) * (Φ * Zr ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hcoef) hD.le
    have e : (4 * Real.pi / H) * (8 * c / V) ^ 2 * (H + 1) ^ 4 * (Ca * V / Zr ^ 2) * (Φ * Zr ^ 2) =
        256 * Real.pi * Ca * c * (H + 1) ^ 4 / H := by
      rw [← hcΦ]; field_simp; ring
    have hH1' : 1 ≤ H := by rw [← hu]; exact one_le_pow₀ hu1
    have hH1 : (H + 1) ^ 4 ≤ 16 * H ^ 4 := by
      have h5 := pow_le_pow_left₀ (by linarith) (by linarith : H + 1 ≤ 2 * H) 4
      linarith [show (2 * H) ^ 4 = 16 * H ^ 4 by ring]
    have h2 : 256 * Real.pi * Ca * c * (H + 1) ^ 4 / H ≤ 16384 * Ca * c * H ^ 3 := by
      rw [div_le_iff₀ hH]
      have h3 : Real.pi * (H + 1) ^ 4 ≤ 4 * (16 * H ^ 4) :=
        mul_le_mul hpi hH1 (by positivity) (by norm_num)
      have h4 : 0 ≤ Ca * c := (mul_pos hCa hc0).le
      have h6 := mul_le_mul_of_nonneg_left h3 h4
      have e1 : 16384 * Ca * c * H ^ 3 * H = 256 * (Ca * c * (4 * (16 * H ^ 4))) := by ring
      have e2 : 256 * Real.pi * Ca * c * (H + 1) ^ 4 = 256 * (Ca * c * (Real.pi * (H + 1) ^ 4)) := by
        ring
      rw [e1, e2]
      linarith
    linarith
  have P2 : 8 * Real.pi * E ^ 2 / u ^ 20 * (Φ * Zr ^ 2) ≤ 128 * 10 ^ 26 * CQ ^ 2 * c * H ^ 3 := by
    have hE2 : E ^ 2 ≤ (CQ * 10 ^ 10 * u ^ 155) ^ 2 := pow_le_pow_left₀ hE0 hE 2
    have hf : 8 * Real.pi * E ^ 2 / u ^ 20 ≤ 8 * 4 * (CQ * 10 ^ 10 * u ^ 155) ^ 2 / u ^ 20 :=
      div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hpi (by norm_num)) hE2
        (sq_nonneg _) (by norm_num)) (by positivity)
    have hu293 : u ^ 293 ≤ c * H ^ 3 := by
      calc u ^ 293 ≤ u ^ 300 := pow_le_pow_right₀ hu1 (by norm_num)
        _ = H ^ 3 := hH3
        _ ≤ c * H ^ 3 := le_mul_of_one_le_left (by positivity) hc
    calc 8 * Real.pi * E ^ 2 / u ^ 20 * (Φ * Zr ^ 2)
        ≤ 8 * 4 * (CQ * 10 ^ 10 * u ^ 155) ^ 2 / u ^ 20 * (4 * 10 ^ 6 * u ^ 3) :=
          mul_le_mul hf hDle hD.le (by positivity)
      _ = 128 * 10 ^ 26 * CQ ^ 2 * u ^ 293 := by field_simp; ring
      _ ≤ 128 * 10 ^ 26 * CQ ^ 2 * (c * H ^ 3) := mul_le_mul_of_nonneg_left hu293 (by positivity)
      _ = 128 * 10 ^ 26 * CQ ^ 2 * c * H ^ 3 := by ring
  have P3 : (32 * c * u ^ 170 + E) * G * (Φ * Zr ^ 2) ≤
      4 * 10 ^ 8 * (32 + CQ * 10 ^ 10) * Cd * c * H ^ 3 := by
    have hS0 : 0 ≤ 32 * c * u ^ 170 + E :=
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc0.le) (by positivity)) hE0)
    have hb1 : (32 * c * u ^ 170 + E) * G ≤ (32 * c * u ^ 170 + E) * (Cd * c * u ^ 100 * (100 * u)) :=
      mul_le_mul_of_nonneg_left hG hS0
    have hb2 : 32 * c * u ^ 170 + E ≤ (32 + CQ * 10 ^ 10) * c * u ^ 170 := by
      have h1 : CQ * 10 ^ 10 * u ^ 155 ≤ CQ * 10 ^ 10 * (c * u ^ 170) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCQ.le (by norm_num))
        calc u ^ 155 ≤ u ^ 170 := pow_le_pow_right₀ hu1 (by norm_num)
          _ ≤ c * u ^ 170 := le_mul_of_one_le_left (by positivity) hc
      have e : (32 + CQ * 10 ^ 10) * c * u ^ 170 = 32 * c * u ^ 170 + CQ * 10 ^ 10 * (c * u ^ 170) := by
        ring
      linarith
    have hb3 : 0 ≤ Cd * c * u ^ 100 * (100 * u) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCd.le hc0.le) (by positivity)) (by positivity)
    have hGD : (32 * c * u ^ 170 + E) * G * (Φ * Zr ^ 2) ≤ (32 + CQ * 10 ^ 10) * c * u ^ 170 *
        (Cd * c * u ^ 100 * (100 * u)) * (Φ * Zr ^ 2) :=
      mul_le_mul_of_nonneg_right (hb1.trans (mul_le_mul_of_nonneg_right hb2 hb3)) hD.le
    have e : (32 + CQ * 10 ^ 10) * c * u ^ 170 * (Cd * c * u ^ 100 * (100 * u)) * (Φ * Zr ^ 2) =
        100 * (32 + CQ * 10 ^ 10) * Cd * c * u ^ 271 * ((c * Φ) * Zr ^ 2) := by ring
    rw [e, hcΦ] at hGD
    have hK : 0 ≤ 100 * (32 + CQ * 10 ^ 10) * Cd * c * u ^ 271 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (add_nonneg (by norm_num) (mul_nonneg hCQ.le (by norm_num)))) hCd.le) hc0.le) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hVZ hK
    have h5 : u ^ 274 ≤ H ^ 3 := by rw [← hH3]; exact pow_le_pow_right₀ hu1 (by norm_num)
    have h6 : 0 ≤ 4 * 10 ^ 8 * (32 + CQ * 10 ^ 10) * Cd * c :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (add_nonneg (by norm_num) (mul_nonneg hCQ.le (by norm_num)))) hCd.le) hc0.le
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    have e2 : 100 * (32 + CQ * 10 ^ 10) * Cd * c * u ^ 271 * (4 * 10 ^ 6 * u ^ 3) =
        4 * 10 ^ 8 * (32 + CQ * 10 ^ 10) * Cd * c * u ^ 274 := by ring
    linarith
  have hTD := mul_le_mul_of_nonneg_right hT hD.le
  have e : (1/2) * ((4 * Real.pi / H) * (8 * c / V) ^ 2 * (H + 1) ^ 4 * A +
      8 * Real.pi * E ^ 2 / u ^ 20 + (32 * c * u ^ 170 + E) * G) * (Φ * Zr ^ 2) =
      (1/2) * ((4 * Real.pi / H) * (8 * c / V) ^ 2 * (H + 1) ^ 4 * A * (Φ * Zr ^ 2) +
      8 * Real.pi * E ^ 2 / u ^ 20 * (Φ * Zr ^ 2) + (32 * c * u ^ 170 + E) * G * (Φ * Zr ^ 2)) := by
    ring
  rw [e] at hTD
  have hpos1 : 0 ≤ 16384 * Ca * c * H ^ 3 := by
    have := mul_pos hCa hc0; positivity
  have hpos2 : 0 ≤ 128 * 10 ^ 26 * CQ ^ 2 * c * H ^ 3 := by
    have := hc0; positivity
  have hpos3 : 0 ≤ 4 * 10 ^ 8 * (32 + CQ * 10 ^ 10) * Cd * c * H ^ 3 := by
    have := mul_pos hCd hc0; have := hCQ; positivity
  have e3 : (16384 * Ca + 128 * 10 ^ 26 * CQ ^ 2 + 4 * 10 ^ 8 * (32 + CQ * 10 ^ 10) * Cd) * c * H ^ 3 =
      16384 * Ca * c * H ^ 3 + 128 * 10 ^ 26 * CQ ^ 2 * c * H ^ 3 +
        4 * 10 ^ 8 * (32 + CQ * 10 ^ 10) * Cd * c * H ^ 3 := by ring
  rw [e3]
  linarith

theorem arc_sum : ∃ C : ℝ, 0 < C ∧ ∀ Z P : ℕ, 2 ≤ Z →
    ∑ q ∈ Finset.Icc 1 P, (if Squarefree q ∧ ¬ q ∣ Vn Z then
      (Nat.totient q : ℝ) / ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 4 else 0) ≤
        C * (Vn Z : ℝ) / (Z : ℝ) ^ 2 := by
  refine ⟨64, by norm_num, fun Z P hZ => ?_⟩
  classical
  have hAT : (Finset.range (Z + 1)).filter (fun p : ℕ => Nat.Prime p) ⊆
      (Finset.range (max P Z + 1)).filter (fun p : ℕ => Nat.Prime p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hg0 : ∀ p ∈ (Finset.range (max P Z + 1)).filter (fun p : ℕ => Nat.Prime p), 0 ≤ arcs_g Z p := by
    intro p hp
    have h2 := (Finset.mem_filter.mp hp).2.two_le
    have h3 : (2:ℝ) ≤ p := by exact_mod_cast h2
    unfold arcs_g
    split_ifs
    · linarith
    · exact div_nonneg zero_le_one (pow_nonneg (by linarith) 3)
  have step1 : ∑ q ∈ Finset.Icc 1 P, (if Squarefree q ∧ ¬ q ∣ Vn Z then
      (Nat.totient q : ℝ) / ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 4 else 0) =
      ∑ q ∈ (Finset.Icc 1 P).filter (fun q => Squarefree q ∧ ¬ q ∣ Vn Z),
        ∏ p ∈ q.primeFactors, arcs_g Z p := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq' := Finset.mem_filter.mp hq
    exact arcs_term hq'.2.1 (by have := (Finset.mem_Icc.mp hq'.1).1; omega)
  have hinj : Set.InjOn Nat.primeFactors
      ↑((Finset.Icc 1 P).filter (fun q => Squarefree q ∧ ¬ q ∣ Vn Z)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1
    have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.1
    rw [← Nat.prod_primeFactors_of_squarefree hx', ← Nat.prod_primeFactors_of_squarefree hy', hxy]
  rw [step1, ← Finset.sum_image (f := fun t => ∏ p ∈ t, arcs_g Z p) hinj]
  have hsub : ((Finset.Icc 1 P).filter (fun q => Squarefree q ∧ ¬ q ∣ Vn Z)).image Nat.primeFactors ⊆
      ((Finset.range (max P Z + 1)).filter (fun p : ℕ => Nat.Prime p)).powerset.filter
        (fun t => ¬ t ⊆ (Finset.range (Z + 1)).filter (fun p : ℕ => Nat.Prime p)) := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    have hq' := Finset.mem_filter.mp hq
    have hqP := Finset.mem_Icc.mp hq'.1
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have := Nat.le_of_dvd (by omega) hp'.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'.1⟩
    · intro hsub
      apply hq'.2.2
      rw [← Nat.prod_primeFactors_of_squarefree hq'.2.1]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ =>
    Finset.prod_nonneg (fun p hp => hg0 p
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1) hp)))) ?_
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.range (max P Z + 1)).filter (fun p : ℕ => Nat.Prime p)).powerset
    (fun t => t ⊆ (Finset.range (Z + 1)).filter (fun p : ℕ => Nat.Prime p))
    (fun t => ∏ p ∈ t, arcs_g Z p)
  have hfA : ((Finset.range (max P Z + 1)).filter (fun p : ℕ => Nat.Prime p)).powerset.filter
      (fun t => t ⊆ (Finset.range (Z + 1)).filter (fun p : ℕ => Nat.Prime p)) =
      ((Finset.range (Z + 1)).filter (fun p : ℕ => Nat.Prime p)).powerset := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hAT, h⟩⟩
  rw [hfA, ← Finset.prod_one_add, ← Finset.prod_one_add, ← Finset.prod_sdiff hAT] at hsplit
  have hAV : ∏ p ∈ (Finset.range (Z + 1)).filter (fun p : ℕ => Nat.Prime p), (1 + arcs_g Z p) =
      (Vn Z : ℝ) := by
    unfold Vn
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    unfold arcs_g
    have hpZ : p ≤ Z := by omega
    simp only [hpZ, ↓reduceIte]
    ring
  rw [hAV] at hsplit
  -- the tail product
  set B := (Finset.range (max P Z + 1)).filter (fun p : ℕ => Nat.Prime p) \
    (Finset.range (Z + 1)).filter (fun p : ℕ => Nat.Prime p) with hB
  have hBmem : ∀ p ∈ B, Nat.Prime p ∧ Z < p ∧ p ≤ max P Z := by
    intro p hp
    rw [hB, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_range,
      Finset.mem_range] at hp
    refine ⟨hp.1.2, ?_, by omega⟩
    by_contra hc
    exact hp.2 ⟨by omega, hp.1.2⟩
  have hgB : ∀ p ∈ B, arcs_g Z p ≤ 8 * (1 / (p : ℝ) ^ 3) := by
    intro p hp
    obtain ⟨hpp, hZp, -⟩ := hBmem p hp
    unfold arcs_g
    have hpZ : ¬ p ≤ Z := by omega
    simp only [hpZ, ↓reduceIte]
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have h3 : (p:ℝ) ^ 3 ≤ 8 * ((p:ℝ) - 1) ^ 3 := by
      have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ p) (by linarith : (p:ℝ) ≤ 2 * ((p:ℝ) - 1)) 3
      nlinarith
    rw [div_le_iff₀ (pow_pos (by linarith) 3)]
    field_simp
    linarith
  have hy : ∑ p ∈ B, arcs_g Z p ≤ 8 / (Z : ℝ) ^ 2 := by
    calc ∑ p ∈ B, arcs_g Z p ≤ ∑ p ∈ B, 8 * (1 / (p : ℝ) ^ 3) := Finset.sum_le_sum hgB
      _ ≤ ∑ p ∈ Finset.Ioc Z (max P Z), 8 * (1 / (p : ℝ) ^ 3) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨-, h1, h2⟩ := hBmem p hp
            exact Finset.mem_Ioc.mpr ⟨h1, h2⟩
          · intro i _ _; positivity
      _ = 8 * ∑ p ∈ Finset.Ioc Z (max P Z), (1 / (p : ℝ) ^ 3) := by rw [Finset.mul_sum]
      _ ≤ 8 * (1 / (Z : ℝ) ^ 2 - 1 / ((max P Z : ℕ) : ℝ) ^ 2) := by
          gcongr
          exact arcs_tele Z (by omega) _ (le_max_right _ _)
      _ ≤ 8 / (Z : ℝ) ^ 2 := by
          have : 0 ≤ 1 / ((max P Z : ℕ) : ℝ) ^ 2 := by positivity
          rw [mul_sub, mul_one_div]
          linarith
  have hy0 : 0 ≤ ∑ p ∈ B, arcs_g Z p :=
    Finset.sum_nonneg (fun p hp => hg0 p (Finset.mem_sdiff.mp hp).1)
  have hZr : (2:ℝ) ≤ Z := by exact_mod_cast hZ
  have hy2 : ∑ p ∈ B, arcs_g Z p ≤ 2 := by
    refine hy.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hprod : ∏ p ∈ B, (1 + arcs_g Z p) ≤ Real.exp (∑ p ∈ B, arcs_g Z p) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p hp; linarith [hg0 p (Finset.mem_sdiff.mp hp).1]
    · intro p _; linarith [Real.add_one_le_exp (arcs_g Z p)]
  have hexp : Real.exp (∑ p ∈ B, arcs_g Z p) - 1 ≤ 8 * ∑ p ∈ B, arcs_g Z p := by
    set y := ∑ p ∈ B, arcs_g Z p
    have h1 := Real.add_one_le_exp (-y)
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp y ≤ 8 := by
      have e1 := Real.exp_one_lt_d9
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have e3 : Real.exp y ≤ Real.exp 2 := Real.exp_le_exp.mpr hy2
      have e4 := Real.exp_pos 1
      nlinarith
    have hey := Real.exp_pos y
    nlinarith
  have hVr : (0:ℝ) ≤ (Vn Z : ℝ) := Nat.cast_nonneg _
  have hfinal : ∑ t ∈ ((Finset.range (max P Z + 1)).filter (fun p : ℕ => Nat.Prime p)).powerset.filter
        (fun t => ¬ t ⊆ (Finset.range (Z + 1)).filter (fun p : ℕ => Nat.Prime p)),
        ∏ p ∈ t, arcs_g Z p = (Vn Z : ℝ) * (∏ p ∈ B, (1 + arcs_g Z p) - 1) := by
    rw [hB]; linarith
  rw [hfinal]
  have hZ2 : (0:ℝ) < (Z:ℝ) ^ 2 := by positivity
  calc (Vn Z : ℝ) * (∏ p ∈ B, (1 + arcs_g Z p) - 1) ≤ (Vn Z : ℝ) * (8 * (8 / (Z:ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hVr
        linarith
    _ = 64 * (Vn Z : ℝ) / (Z : ℝ) ^ 2 := by ring

/-- the class energy of gW (circle method: major arcs q ≤ H^(2/5) by Q_pointwise and arc_sum,
minor arcs by sup Qs times parseval_mass and diagG). -/
theorem energy_bound : ∃ C : ℝ, 0 < C ∧ ∃ H0 : ℕ, ∀ (H Z a b K : ℕ), H0 ≤ H → 2 ≤ Z →
    (Vn Z : ℝ) ≤ Real.log ((H : ℝ) + 1) → 1 ≤ a → b ≤ H →
      ∑ k ∈ Finset.Icc 1 K, (corrG (Vn Z) a b (Vn Z * k)) ^ 2 ≤
        C * c0 (Vn Z) * (H : ℝ) ^ 3 / ((Nat.totient (Vn Z) : ℝ) * (Z : ℝ) ^ 2) := by
  obtain ⟨Ca, hCa, hArc⟩ := arc_sum
  obtain ⟨Cd, hCd, hDg⟩ := diagG
  have hCQ := arcs_CQ_pos
  refine ⟨16384 * Ca + 128 * 10 ^ 26 * arcs_CQ ^ 2 + 4 * 10 ^ 8 * (32 + arcs_CQ * 10 ^ 10) * Cd,
    by positivity, 2 ^ 100, ?_⟩
  intro H Z a b K hH hZ hVL ha hb
  have hH0 : (0:ℝ) ≤ H := Nat.cast_nonneg _
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ^ 100 = (H:ℝ) :=
    ⟨(H:ℝ) ^ ((100:ℕ):ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow hH0 (by norm_num)⟩
  have hu2 : 2 ≤ u := arcs_u_ge H u hu0 hu hH
  have hu1 : 1 ≤ u := by linarith
  have hHpos : 0 < H := lt_of_lt_of_le (by norm_num) hH
  have hHr : (0:ℝ) < H := by exact_mod_cast hHpos
  have hVpos := arcs_V_pos Z
  have hVr : (0:ℝ) < (Vn Z : ℝ) := by exact_mod_cast hVpos
  -- truncation to k ≤ b
  have hz : ∀ k, b < k → corrG (Vn Z) a b (Vn Z * k) = 0 := by
    intro k hk
    unfold corrG corrF
    apply Finset.sum_eq_zero
    intro m hm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hk2 : k ≤ Vn Z * k := Nat.le_mul_of_pos_left k hVpos
    have hn : ¬ (m + Vn Z * k ∈ Finset.Icc a b) := by
      intro hm'
      have := (Finset.mem_Icc.mp hm').2
      omega
    simp [hn]
  have htr : ∑ k ∈ Finset.Icc 1 K, (corrG (Vn Z) a b (Vn Z * k)) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 b, (corrG (Vn Z) a b (Vn Z * k)) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 1 K, (corrG (Vn Z) a b (Vn Z * k)) ^ 2
        = ∑ k ∈ Finset.Icc 1 (min K b), (corrG (Vn Z) a b (Vn Z * k)) ^ 2 := by
          symm
          apply Finset.sum_subset
          · intro k hk
            simp only [Finset.mem_Icc] at hk ⊢
            omega
          · intro k hk hk'
            simp only [Finset.mem_Icc] at hk hk'
            rw [hz k (by omega)]
            ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (by intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun _ _ _ => sq_nonneg _)
  have hpe := parseval_energy (Vn Z) a b hVpos
  have hpm := parseval_mass (Vn Z) a b hVpos
  have hIB := arcs_integral_bound H Z a b u hu hu2 hZ hVL ha hb
  rw [hpm] at hIB
  have hqs := arcs_qsum H Z u hHpos hu1
  have hA := hArc Z ⌊u ^ 40⌋₊ hZ
  have hT : ∑ k ∈ Finset.Icc 1 K, (corrG (Vn Z) a b (Vn Z * k)) ^ 2 ≤
      (1/2) * ((4 * Real.pi / H) * (8 * c0 (Vn Z) / (Vn Z : ℝ)) ^ 2 * ((H:ℝ) + 1) ^ 4 *
        (∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, (if Squarefree q ∧ ¬ q ∣ Vn Z then
          (Nat.totient q : ℝ) / ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 4 else 0)) +
        8 * Real.pi * arcs_E H ^ 2 / u ^ 20 +
        (32 * c0 (Vn Z) * u ^ 170 + arcs_E H) * corrG (Vn Z) a b 0) := by
    have := sq_nonneg (corrG (Vn Z) a b 0)
    linarith
  -- totient and c0
  have hΦpos : (0:ℝ) < (Nat.totient (Vn Z) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hVpos
  have hΦle : (Nat.totient (Vn Z) : ℝ) ≤ (Vn Z : ℝ) := by exact_mod_cast Nat.totient_le _
  have hcΦ : c0 (Vn Z) * (Nat.totient (Vn Z) : ℝ) = (Vn Z : ℝ) := by
    unfold c0; field_simp
  have hc1 : 1 ≤ c0 (Vn Z) := by
    unfold c0; rw [le_div_iff₀ hΦpos]; linarith
  -- logarithms
  have hlogu : Real.log (H:ℝ) = 100 * Real.log u := by
    rw [← hu, Real.log_pow]; norm_num
  have hlu := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < u)
  have hlog1 : 1 + Real.log (H:ℝ) ≤ 100 * u := by rw [hlogu]; linarith
  have hlogH0 : 0 ≤ Real.log (H:ℝ) := Real.log_natCast_nonneg H
  have hlog2 : Real.log ((H:ℝ) + 1) ≤ 100 * u := by
    have hH1 : (1:ℝ) ≤ H := by exact_mod_cast hHpos
    have h1 : Real.log ((H:ℝ) + 1) ≤ Real.log (2 * (H:ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * (H:ℝ)) = Real.log 2 + Real.log (H:ℝ) :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hV100 : (Vn Z : ℝ) ≤ 100 * u := hVL.trans hlog2
  have hZV : (Z : ℝ) ≤ 2 * (Vn Z : ℝ) := by exact_mod_cast arcs_Z_le Z hZ
  have hZ0 : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hVZ : (Vn Z : ℝ) * (Z : ℝ) ^ 2 ≤ 4 * 10 ^ 6 * u ^ 3 := by
    have h1 : (Z : ℝ) ^ 2 ≤ (2 * (Vn Z : ℝ)) ^ 2 := pow_le_pow_left₀ hZ0.le hZV 2
    have h2 : (Vn Z : ℝ) * (Z : ℝ) ^ 2 ≤ (Vn Z : ℝ) * (2 * (Vn Z : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 hVr.le
    have h3 : (Vn Z : ℝ) ^ 3 ≤ (100 * u) ^ 3 := pow_le_pow_left₀ hVr.le hV100 3
    have e1 : (Vn Z : ℝ) * (2 * (Vn Z : ℝ)) ^ 2 = 4 * (Vn Z : ℝ) ^ 3 := by ring
    have e2 : (100 * u) ^ 3 = 10 ^ 6 * u ^ 3 := by ring
    linarith
  -- E
  have hE0 := arcs_E_nonneg H
  have hE : arcs_E H ≤ arcs_CQ * 10 ^ 10 * u ^ 155 := by
    unfold arcs_E
    have hr : (H:ℝ) ^ (3/2 : ℝ) = u ^ 150 := by
      rw [← hu, ← Real.rpow_natCast u 100, ← Real.rpow_mul hu0]
      norm_num
    rw [hr]
    have h5 : (1 + Real.log (H:ℝ)) ^ 5 ≤ (100 * u) ^ 5 :=
      pow_le_pow_left₀ (by linarith) hlog1 5
    have h6 : 0 ≤ arcs_CQ * u ^ 150 := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    have e : arcs_CQ * u ^ 150 * (100 * u) ^ 5 = arcs_CQ * 10 ^ 10 * u ^ 155 := by ring
    linarith
  -- G
  have hG : corrG (Vn Z) a b 0 ≤ Cd * c0 (Vn Z) * u ^ 100 * (100 * u) := by
    have hVH : Vn Z ≤ H := by
      have : (Vn Z : ℝ) ≤ H := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < (H:ℝ) + 1)
        linarith
      exact_mod_cast this
    have h1 := hDg (Vn Z) a b H hVpos hVH (by omega) hb
    rw [← hu] at h1
    have h2 : Real.log ((u ^ 100 : ℝ)) ≤ 100 * u := by rw [hu]; linarith
    have h3 : 0 ≤ Cd * c0 (Vn Z) * u ^ 100 := by
      have := arcs_c0_nonneg Z; positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have hAr : (∑ q ∈ Finset.Icc 1 ⌊u ^ 40⌋₊, (if Squarefree q ∧ ¬ q ∣ Vn Z then
      (Nat.totient q : ℝ) / ((Nat.totient (q / Nat.gcd q (Vn Z)) : ℝ)) ^ 4 else 0)) ≤
      Ca * (Vn Z : ℝ) / (Z : ℝ) ^ 2 := hA
  exact arcs_final u (H:ℝ) (c0 (Vn Z)) (Nat.totient (Vn Z) : ℝ) (Vn Z : ℝ) (Z : ℝ) Ca Cd arcs_CQ
    (arcs_E H) (corrG (Vn Z) a b 0) _ _ hu2 hu hc1 hΦpos hcΦ hZ0 hVZ hCa hCd hCQ hE0 hE hG hAr hT

end KcMC

-- @@ assembly
namespace KcMC
open Finset

theorem assembly_w_nonneg (n : ℕ) : 0 ≤ w n := by
  unfold w
  split_ifs
  · exact Real.log_natCast_nonneg n
  · exact le_refl 0

theorem assembly_corrF_w_nonneg (M : Finset ℕ) (d : ℕ) : 0 ≤ corrF w M d := by
  unfold corrF
  refine Finset.sum_nonneg (fun m _ => ?_)
  split_ifs
  · exact mul_nonneg (assembly_w_nonneg _) (assembly_w_nonneg _)
  · exact le_refl 0

theorem assembly_V_pos (Z : ℕ) : 0 < Vn Z :=
  Finset.prod_pos (fun _ hp => (Finset.mem_filter.mp hp).2.pos)

theorem assembly_two_dvd (Z : ℕ) (hZ : 2 ≤ Z) : 2 ∣ Vn Z := by
  unfold Vn
  apply Finset.dvd_prod_of_mem
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, Nat.prime_two⟩

theorem assembly_c0_mul (V : ℕ) (hV : 0 < V) : c0 V * (Nat.totient V : ℝ) = V := by
  have hφ : (0 : ℝ) < (Nat.totient V : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hV
  unfold c0
  field_simp

theorem assembly_c0_pos (V : ℕ) (hV : 0 < V) : 0 < c0 V := by
  have hφ : (0 : ℝ) < (Nat.totient V : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hV
  have hVr : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  unfold c0
  positivity

theorem assembly_le_sq (x : ℝ) (hx : 0 ≤ x) : x ≤ (x + 1) ^ 2 := by nlinarith

theorem assembly_le_of_sq_le (S T : ℝ) (h : S ^ 2 ≤ T ^ 2) (hT : 0 ≤ T) : S ≤ T := by nlinarith

/-- the common estimate of the Fourier right hand side, for M = Ioc A (A + L). -/
theorem assembly_rhs : ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ) (Z a b A L : ℕ), 16 ≤ h → h ≤ N / 2 → 2 ≤ Z →
    (Vn Z : ℝ) ≤ Real.log h → 1 ≤ a → b ≤ Nat.floor h → 2 * Nat.floor h ≤ L → A ≤ L →
    (((A + L : ℕ) : ℝ)) ≤ 2 * N + h →
      corrF (gW (Vn Z) a b) (Finset.Icc a b) 0 * corrF w (Finset.Ioc A (A + L)) 0 +
        2 * ∑ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1),
          corrF (gW (Vn Z) a b) (Finset.Icc a b) (Vn Z * k) * corrF w (Finset.Ioc A (A + L)) (Vn Z * k) ≤
        C * (N * h * c0 (Vn Z) * Real.log N * Real.log h +
          (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ)) := by
  obtain ⟨Cg, hCg, HG⟩ := diagG
  obtain ⟨Cs, hCs, HS⟩ := pair_sieve
  obtain ⟨Cm, hCm, HM⟩ := sing_mean_sq
  obtain ⟨Ce, hCe, H0, HE⟩ := energy_bound
  have hE : 0 ≤ 18 * Ce * Cs ^ 2 * Cm := by positivity
  refine ⟨(1 + 2 * (H0 : ℝ)) * (12 * Cg) + 2 * (18 * Ce * Cs ^ 2 * Cm + 1), by positivity, ?_⟩
  intro N h Z a b A L h16 hN hZ hVl ha hb hL hAL hAL2
  have hV0 : 0 < Vn Z := assembly_V_pos Z
  have hVr : (0 : ℝ) < (Vn Z : ℝ) := by exact_mod_cast hV0
  have hφ : (0 : ℝ) < (Nat.totient (Vn Z) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hV0
  have hcφ := assembly_c0_mul (Vn Z) hV0
  have hc : 0 < c0 (Vn Z) := assembly_c0_pos (Vn Z) hV0
  have hceq : c0 (Vn Z) = (Vn Z : ℝ) / (Nat.totient (Vn Z) : ℝ) := rfl
  have hh0 : 0 < h := by linarith
  have hN32 : 32 ≤ N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hZr : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hH16 : 16 ≤ Nat.floor h := Nat.le_floor (by push_cast; linarith)
  have hHh : ((Nat.floor h : ℕ) : ℝ) ≤ h := Nat.floor_le hh0.le
  have hhH : h < ((Nat.floor h : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one h
  have hH16r : (16 : ℝ) ≤ ((Nat.floor h : ℕ) : ℝ) := by exact_mod_cast hH16
  have hVh : (Vn Z : ℝ) ≤ h := by
    have := Real.log_le_sub_one_of_pos hh0
    linarith
  have hVH : Vn Z ≤ Nat.floor h := Nat.le_floor hVh
  -- nonnegativity of diagonal correlations
  have hG0nn : 0 ≤ corrF (gW (Vn Z) a b) (Finset.Icc a b) 0 :=
    (abs_nonneg _).trans (corrF_abs_le _ _ 0)
  have hF0nn : 0 ≤ corrF w (Finset.Ioc A (A + L)) 0 := assembly_corrF_w_nonneg _ 0
  -- diagonal G
  have hG0 : corrF (gW (Vn Z) a b) (Finset.Icc a b) 0 ≤ Cg * c0 (Vn Z) * h * Real.log h := by
    have e := HG (Vn Z) a b (Nat.floor h) hV0 hVH (by omega) hb
    have hlH : Real.log ((Nat.floor h : ℕ) : ℝ) ≤ Real.log h := Real.log_le_log (by linarith) hHh
    have hlH0 : 0 ≤ Real.log ((Nat.floor h : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have : ((Nat.floor h : ℕ) : ℝ) * Real.log ((Nat.floor h : ℕ) : ℝ) ≤ h * Real.log h :=
      mul_le_mul hHh hlH hlH0 hh0.le
    have hCc : 0 ≤ Cg * c0 (Vn Z) := by positivity
    calc corrF (gW (Vn Z) a b) (Finset.Icc a b) 0 ≤
        Cg * c0 (Vn Z) * ((Nat.floor h : ℕ) : ℝ) * Real.log ((Nat.floor h : ℕ) : ℝ) := e
      _ = (Cg * c0 (Vn Z)) * (((Nat.floor h : ℕ) : ℝ) * Real.log ((Nat.floor h : ℕ) : ℝ)) := by ring
      _ ≤ (Cg * c0 (Vn Z)) * (h * Real.log h) := mul_le_mul_of_nonneg_left this hCc
      _ = Cg * c0 (Vn Z) * h * Real.log h := by ring
  -- diagonal W
  have hAL2' : (A : ℝ) + (L : ℝ) ≤ 2 * N + h := by push_cast at hAL2; exact hAL2
  have hF0 : corrF w (Finset.Ioc A (A + L)) 0 ≤ 12 * N * Real.log N := by
    have e := diagW A L
    have hx1 : (1 : ℝ) ≤ (A : ℝ) + L + 1 := by
      have := (Nat.cast_nonneg A : (0:ℝ) ≤ A)
      have := (Nat.cast_nonneg L : (0:ℝ) ≤ L)
      linarith
    have hx3 : (A : ℝ) + L + 1 ≤ 3 * N := by linarith
    have hlx : Real.log ((A : ℝ) + L + 1) ≤ Real.log (3 * N) := Real.log_le_log (by linarith) hx3
    have h3 : Real.log (3 * N) = Real.log 3 + Real.log N := Real.log_mul (by norm_num) (by linarith)
    have h3N : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
    have hlx0 : 0 ≤ Real.log ((A : ℝ) + L + 1) := Real.log_nonneg hx1
    have hm : ((A : ℝ) + L + 1) * Real.log ((A : ℝ) + L + 1) ≤ (3 * N) * (2 * Real.log N) :=
      mul_le_mul hx3 (by linarith) hlx0 (by linarith)
    linarith
  have hDiag : corrF (gW (Vn Z) a b) (Finset.Icc a b) 0 * corrF w (Finset.Ioc A (A + L)) 0 ≤
      (12 * Cg) * (N * h * c0 (Vn Z) * Real.log N * Real.log h) := by
    have hb0 : 0 ≤ Cg * c0 (Vn Z) * h * Real.log h := by positivity
    calc _ ≤ (Cg * c0 (Vn Z) * h * Real.log h) * (12 * N * Real.log N) :=
          mul_le_mul hG0 hF0 hF0nn hb0
      _ = _ := by ring
  have hP : 0 ≤ N * h * c0 (Vn Z) * Real.log N * Real.log h := by positivity
  have hQ : 0 ≤ (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ) := by positivity
  have hDP : 0 ≤ (12 * Cg) * (N * h * c0 (Vn Z) * Real.log N * Real.log h) := by positivity
  have hH0r : (0 : ℝ) ≤ (H0 : ℝ) := Nat.cast_nonneg _
  by_cases hcase : H0 ≤ Nat.floor h
  · -- large h: Cauchy-Schwarz, pair sieve, singular series, class energy
    have hVlog : (Vn Z : ℝ) ≤ Real.log (((Nat.floor h : ℕ) : ℝ) + 1) :=
      hVl.trans (Real.log_le_log hh0 hhH.le)
    have hA := HE (Nat.floor h) Z a b (Nat.floor h / Vn Z + 1) hcase hZ hVlog ha hb
    have hA' : ∑ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1), (corrG (Vn Z) a b (Vn Z * k)) ^ 2 ≤
        Ce * c0 (Vn Z) * h ^ 3 / ((Nat.totient (Vn Z) : ℝ) * (Z : ℝ) ^ 2) := by
      refine hA.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have : ((Nat.floor h : ℕ) : ℝ) ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ (by linarith) hHh 3
      have hCc : 0 ≤ Ce * c0 (Vn Z) := by positivity
      exact mul_le_mul_of_nonneg_left this hCc
    have hK : ((Nat.floor h / Vn Z + 1 : ℕ) : ℝ) ≤ 2 * h / (Vn Z : ℝ) := by
      rw [le_div_iff₀ hVr]
      have h1 : Vn Z * (Nat.floor h / Vn Z) ≤ Nat.floor h := Nat.mul_div_le _ _
      have h2 : (Nat.floor h / Vn Z + 1) * Vn Z ≤ 2 * Nat.floor h := by
        have : (Nat.floor h / Vn Z + 1) * Vn Z = Vn Z * (Nat.floor h / Vn Z) + Vn Z := by ring
        omega
      have h3 : ((Nat.floor h / Vn Z + 1 : ℕ) : ℝ) * (Vn Z : ℝ) ≤ 2 * ((Nat.floor h : ℕ) : ℝ) := by
        exact_mod_cast h2
      linarith
    have hLr : (L : ℝ) ≤ 3 * N := by
      have : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
      linarith
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have hB : ∑ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1), (corrF w (Finset.Ioc A (A + L)) (Vn Z * k)) ^ 2 ≤
        Cs ^ 2 * (3 * N) ^ 2 * (Cm * (c0 (Vn Z)) ^ 2 * (2 * h / (Vn Z : ℝ))) := by
      have step : ∀ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1),
          (corrF w (Finset.Ioc A (A + L)) (Vn Z * k)) ^ 2 ≤ (Cs ^ 2 * (L : ℝ) ^ 2) * (Ssing (Vn Z * k)) ^ 2 := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hdL : Vn Z * k ≤ L := by
          have h1 : Vn Z * (Nat.floor h / Vn Z) ≤ Nat.floor h := Nat.mul_div_le _ _
          have h2 : Vn Z * k ≤ Vn Z * (Nat.floor h / Vn Z + 1) := Nat.mul_le_mul_left _ hk.2
          have h3 : Vn Z * (Nat.floor h / Vn Z + 1) = Vn Z * (Nat.floor h / Vn Z) + Vn Z := by ring
          omega
        have hev : Even (Vn Z * k) := by
          rw [even_iff_two_dvd]
          exact Dvd.dvd.mul_right (assembly_two_dvd Z hZ) k
        have e := HS A L (Vn Z * k) (by omega) hAL (Nat.mul_pos hV0 (by omega)) hdL hev
        have e2 := pow_le_pow_left₀ (assembly_corrF_w_nonneg _ _) e 2
        calc _ ≤ (Cs * (L : ℝ) * Ssing (Vn Z * k)) ^ 2 := e2
          _ = _ := by ring
      have hSM := HM Z (Nat.floor h / Vn Z + 1) hZ
      calc _ ≤ ∑ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1), (Cs ^ 2 * (L : ℝ) ^ 2) * (Ssing (Vn Z * k)) ^ 2 :=
            Finset.sum_le_sum step
        _ = (Cs ^ 2 * (L : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1), (Ssing (Vn Z * k)) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (Cs ^ 2 * (L : ℝ) ^ 2) * (Cm * (c0 (Vn Z)) ^ 2 * ((Nat.floor h / Vn Z + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hSM (by positivity)
        _ ≤ (Cs ^ 2 * (3 * N) ^ 2) * (Cm * (c0 (Vn Z)) ^ 2 * (2 * h / (Vn Z : ℝ))) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLr 2) (by positivity)
            · exact mul_le_mul_of_nonneg_left hK (by positivity)
            · positivity
            · positivity
        _ = _ := by ring
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (Nat.floor h / Vn Z + 1))
      (fun k => corrF (gW (Vn Z) a b) (Finset.Icc a b) (Vn Z * k))
      (fun k => corrF w (Finset.Ioc A (A + L)) (Vn Z * k))
    have hprod := mul_le_mul hA' hB (Finset.sum_nonneg (fun k _ => sq_nonneg _)) (by positivity)
    set D := 18 * Ce * Cs ^ 2 * Cm + 1 with hD
    set Q := (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ) with hQdef
    have hW : 0 ≤ N ^ 2 * h ^ 4 * (Vn Z : ℝ) ^ 2 / ((Nat.totient (Vn Z) : ℝ) ^ 4 * (Z : ℝ) ^ 2) := by
      positivity
    have eq1 : Ce * c0 (Vn Z) * h ^ 3 / ((Nat.totient (Vn Z) : ℝ) * (Z : ℝ) ^ 2) *
        (Cs ^ 2 * (3 * N) ^ 2 * (Cm * (c0 (Vn Z)) ^ 2 * (2 * h / (Vn Z : ℝ)))) =
        (18 * Ce * Cs ^ 2 * Cm) *
          (N ^ 2 * h ^ 4 * (Vn Z : ℝ) ^ 2 / ((Nat.totient (Vn Z) : ℝ) ^ 4 * (Z : ℝ) ^ 2)) := by
      rw [hceq]
      field_simp
      ring
    have eq2 : (D * Q) ^ 2 = D ^ 2 *
        (N ^ 2 * h ^ 4 * (Vn Z : ℝ) ^ 2 / ((Nat.totient (Vn Z) : ℝ) ^ 4 * (Z : ℝ) ^ 2)) := by
      rw [hQdef, hceq]
      field_simp
    have hED : 18 * Ce * Cs ^ 2 * Cm ≤ D ^ 2 := assembly_le_sq _ hE
    have hsq : (∑ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1),
        corrF (gW (Vn Z) a b) (Finset.Icc a b) (Vn Z * k) * corrF w (Finset.Ioc A (A + L)) (Vn Z * k)) ^ 2 ≤
        (D * Q) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hED hW
      have hA'' : ∑ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1),
          (corrF (gW (Vn Z) a b) (Finset.Icc a b) (Vn Z * k)) ^ 2 =
          ∑ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1), (corrG (Vn Z) a b (Vn Z * k)) ^ 2 := rfl
      rw [eq2]
      calc _ ≤ _ := hCS
        _ ≤ _ := by rw [hA'']; exact hprod
        _ = _ := eq1
        _ ≤ _ := this
    have hDQ : 0 ≤ D * Q := by positivity
    have hOff : ∑ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1),
        corrF (gW (Vn Z) a b) (Finset.Icc a b) (Vn Z * k) * corrF w (Finset.Ioc A (A + L)) (Vn Z * k) ≤
        D * Q := assembly_le_of_sq_le _ _ hsq hDQ
    have hDg : 0 ≤ 12 * Cg := by positivity
    have hD0 : 0 ≤ D := by positivity
    have expand : ((1 + 2 * (H0 : ℝ)) * (12 * Cg) + 2 * D) *
        (N * h * c0 (Vn Z) * Real.log N * Real.log h + Q) =
        (12 * Cg) * (N * h * c0 (Vn Z) * Real.log N * Real.log h) + 2 * (D * Q) +
        (2 * (H0 : ℝ) * ((12 * Cg) * (N * h * c0 (Vn Z) * Real.log N * Real.log h)) +
          (1 + 2 * (H0 : ℝ)) * ((12 * Cg) * Q) + 2 * (D * (N * h * c0 (Vn Z) * Real.log N * Real.log h))) := by
      ring
    have extra : 0 ≤ 2 * (H0 : ℝ) * ((12 * Cg) * (N * h * c0 (Vn Z) * Real.log N * Real.log h)) +
          (1 + 2 * (H0 : ℝ)) * ((12 * Cg) * Q) + 2 * (D * (N * h * c0 (Vn Z) * Real.log N * Real.log h)) := by
      positivity
    rw [expand]
    linarith
  · -- small h: trivial bound by the diagonal
    rw [not_le] at hcase
    have hterm : ∀ k ∈ Finset.Icc 1 (Nat.floor h / Vn Z + 1),
        corrF (gW (Vn Z) a b) (Finset.Icc a b) (Vn Z * k) * corrF w (Finset.Ioc A (A + L)) (Vn Z * k) ≤
          corrF (gW (Vn Z) a b) (Finset.Icc a b) 0 * corrF w (Finset.Ioc A (A + L)) 0 := by
      intro k _
      calc _ ≤ |corrF (gW (Vn Z) a b) (Finset.Icc a b) (Vn Z * k) * corrF w (Finset.Ioc A (A + L)) (Vn Z * k)| :=
            le_abs_self _
        _ = |corrF (gW (Vn Z) a b) (Finset.Icc a b) (Vn Z * k)| * |corrF w (Finset.Ioc A (A + L)) (Vn Z * k)| :=
            abs_mul _ _
        _ ≤ _ := mul_le_mul (corrF_abs_le _ _ _) (corrF_abs_le _ _ _) (abs_nonneg _) hG0nn
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
    have hKle : (Nat.floor h / Vn Z + 1 + 1 - 1 : ℕ) ≤ H0 := by
      have : Nat.floor h / Vn Z ≤ Nat.floor h := Nat.div_le_self _ _
      omega
    have hKr : (((Nat.floor h / Vn Z + 1 + 1 - 1 : ℕ)) : ℝ) ≤ (H0 : ℝ) := by exact_mod_cast hKle
    have hGF := mul_nonneg hG0nn hF0nn
    have hOff := hsum.trans (mul_le_mul_of_nonneg_right hKr hGF)
    have hD0 : (0 : ℝ) ≤ 18 * Ce * Cs ^ 2 * Cm + 1 := by positivity
    have hDg : 0 ≤ 12 * Cg := by positivity
    have hd2 := mul_le_mul_of_nonneg_left hDiag hH0r
    have expand : ((1 + 2 * (H0 : ℝ)) * (12 * Cg) + 2 * (18 * Ce * Cs ^ 2 * Cm + 1)) *
        (N * h * c0 (Vn Z) * Real.log N * Real.log h +
          (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ)) =
        (12 * Cg) * (N * h * c0 (Vn Z) * Real.log N * Real.log h) +
        2 * ((H0 : ℝ) * ((12 * Cg) * (N * h * c0 (Vn Z) * Real.log N * Real.log h))) +
        ((1 + 2 * (H0 : ℝ)) * ((12 * Cg) * ((N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ))) +
          2 * (18 * Ce * Cs ^ 2 * Cm + 1) * (N * h * c0 (Vn Z) * Real.log N * Real.log h +
            (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ))) := by
      ring
    have extra : 0 ≤ (1 + 2 * (H0 : ℝ)) * ((12 * Cg) * ((N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ))) +
          2 * (18 * Ce * Cs ^ 2 * Cm + 1) * (N * h * c0 (Vn Z) * Real.log N * Real.log h +
            (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ)) := by
      positivity
    rw [expand]
    linarith

end KcMC

namespace KcMC
open Finset

theorem assembly_final (N h z : ℝ) (Z : ℕ) (C : ℝ) (hC : 0 < C) (h16 : 16 ≤ h) (hN : h ≤ N / 2)
    (hz : 2 ≤ z) (_hZ : 2 ≤ Z) (hZz : Z = Nat.floor z) :
    C * (N * h * c0 (Vn Z) * Real.log N * Real.log h +
        (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ)) ≤ 2 * C * Rhs N h z (Vn Z) := by
  have hV0 : 0 < Vn Z := assembly_V_pos Z
  have hVr : (0 : ℝ) < (Vn Z : ℝ) := by exact_mod_cast hV0
  have hφ : (0 : ℝ) < (Nat.totient (Vn Z) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hV0
  have hc : 0 < c0 (Vn Z) := assembly_c0_pos (Vn Z) hV0
  have hh0 : 0 < h := by linarith
  have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hN0 : 0 ≤ N := by linarith
  have hz0 : 0 < z := by linarith
  have hRhs : Rhs N h z (Vn Z) = N * h * c0 (Vn Z) * Real.log N * Real.log h +
      (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / z := by
    unfold Rhs c0
    field_simp
  have hZr : z / 2 ≤ (Z : ℝ) := by
    rw [hZz]
    have := Nat.lt_floor_add_one z
    linarith
  have hQ : 0 ≤ (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 := by positivity
  have hP : 0 ≤ N * h * c0 (Vn Z) * Real.log N * Real.log h := by positivity
  have h1 : (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ) ≤
      (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (z / 2) :=
    div_le_div_of_nonneg_left hQ (by positivity) hZr
  have h2 : (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (z / 2) =
      2 * ((N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / z) := by
    field_simp
  have hQz : 0 ≤ (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / z := by positivity
  rw [h2] at h1
  rw [hRhs]
  have e := mul_le_mul_of_nonneg_left h1 hC.le
  have e2 := mul_nonneg hC.le hP
  have expand : 2 * C * (N * h * c0 (Vn Z) * Real.log N * Real.log h +
      (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / z) =
      C * (N * h * c0 (Vn Z) * Real.log N * Real.log h) +
      C * (2 * ((N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / z)) +
      C * (N * h * c0 (Vn Z) * Real.log N * Real.log h) := by ring
  rw [expand, mul_add]
  linarith

end KcMC

namespace KcMC
open Finset

theorem core_minus : ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ) (Z a b : ℕ), 16 ≤ h → h ≤ N / 2 → 2 ≤ Z →
    (Vn Z : ℝ) ≤ Real.log h → 1 ≤ a → b ≤ Nat.floor h →
      ∑ n ∈ NSet N (Vn Z), (∑ t ∈ Finset.Icc a b, gW (Vn Z) a b t * w (n - t)) ^ 2 ≤
        C * (N * h * c0 (Vn Z) * Real.log N * Real.log h +
          (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ)) := by
  obtain ⟨C, hC, HR⟩ := assembly_rhs
  refine ⟨C, hC, ?_⟩
  intro N h Z a b h16 hN hZ hVl ha hb
  have hV0 : 0 < Vn Z := assembly_V_pos Z
  have hh0 : 0 < h := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hHN : Nat.floor h ≤ Nat.floor N := Nat.floor_le_floor (by linarith)
  have h2N : 2 * Nat.floor N ≤ Nat.floor (2 * N) := Nat.le_floor (by
    push_cast
    have := Nat.floor_le hN0
    linarith)
  have hH16 : 16 ≤ Nat.floor h := Nat.le_floor (by push_cast; linarith)
  have hF2 : ((Nat.floor (2 * N) : ℕ) : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have hsum : Nat.floor N - Nat.floor h + (Nat.floor (2 * N) - (Nat.floor N - Nat.floor h)) =
      Nat.floor (2 * N) := by omega
  have key := fourier_minus (Vn Z) (Nat.floor h / Vn Z + 1) hV0 (gW (Vn Z) a b) w (Finset.Icc a b)
    (Finset.Ioc (Nat.floor N - Nat.floor h)
      (Nat.floor N - Nat.floor h + (Nat.floor (2 * N) - (Nat.floor N - Nat.floor h))))
    (NSet N (Vn Z)) (fun n hn => (Finset.mem_filter.mp hn).2) (by
      intro n hn t ht
      rw [hsum]
      simp only [NSet, Finset.mem_filter, Finset.mem_Icc] at hn ht
      simp only [Finset.mem_Ioc]
      omega) (by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have := Nat.lt_mul_div_succ (Nat.floor h) hV0
      omega)
  refine key.trans (HR N h Z a b _ _ h16 hN hZ hVl ha hb (by omega) (by omega) ?_)
  rw [hsum]
  linarith

theorem core_plus : ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ) (Z a b : ℕ), 16 ≤ h → h ≤ N / 2 → 2 ≤ Z →
    (Vn Z : ℝ) ≤ Real.log h → 1 ≤ a → b ≤ Nat.floor h →
      ∑ n ∈ NSet N (Vn Z), (∑ t ∈ Finset.Icc a b, gW (Vn Z) a b t * w (n + t)) ^ 2 ≤
        C * (N * h * c0 (Vn Z) * Real.log N * Real.log h +
          (N / (Vn Z : ℝ)) * h ^ 2 * (c0 (Vn Z)) ^ 2 / (Z : ℝ)) := by
  obtain ⟨C, hC, HR⟩ := assembly_rhs
  refine ⟨C, hC, ?_⟩
  intro N h Z a b h16 hN hZ hVl ha hb
  have hV0 : 0 < Vn Z := assembly_V_pos Z
  have hh0 : 0 < h := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hHN : Nat.floor h ≤ Nat.floor N := Nat.floor_le_floor (by linarith)
  have h2N : 2 * Nat.floor N ≤ Nat.floor (2 * N) := Nat.le_floor (by
    push_cast
    have := Nat.floor_le hN0
    linarith)
  have hH16 : 16 ≤ Nat.floor h := Nat.le_floor (by push_cast; linarith)
  have hF2 : ((Nat.floor (2 * N) : ℕ) : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have hHr : ((Nat.floor h : ℕ) : ℝ) ≤ h := Nat.floor_le hh0.le
  have hsum : Nat.floor N + (Nat.floor (2 * N) + Nat.floor h - Nat.floor N) =
      Nat.floor (2 * N) + Nat.floor h := by omega
  have key := fourier_plus (Vn Z) (Nat.floor h / Vn Z + 1) hV0 (gW (Vn Z) a b) w (Finset.Icc a b)
    (Finset.Ioc (Nat.floor N) (Nat.floor N + (Nat.floor (2 * N) + Nat.floor h - Nat.floor N)))
    (NSet N (Vn Z)) (fun n hn => (Finset.mem_filter.mp hn).2) (by
      intro n hn t ht
      rw [hsum]
      simp only [NSet, Finset.mem_filter, Finset.mem_Icc] at hn ht
      simp only [Finset.mem_Ioc]
      omega) (by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have := Nat.lt_mul_div_succ (Nat.floor h) hV0
      omega)
  refine key.trans (HR N h Z a b _ _ h16 hN hZ hVl ha hb (by omega) (by omega) ?_)
  rw [hsum]
  push_cast
  linarith

theorem minus_bound : ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z →
    (Vz z : ℝ) ≤ Real.log h → ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
      ∑ n ∈ NSet N (Vz z), ((∑ t ∈ TSet h lo hi lc rc, w t * w (n - t)) -
        c0 (Vz z) * (∑ t ∈ TSet h lo hi lc rc, w (n - t))) ^ 2 ≤ C * Rhs N h z (Vz z) := by
  obtain ⟨C, hC, HC⟩ := core_minus
  refine ⟨2 * C, by positivity, ?_⟩
  intro N h z h16 hN hz hV lo hi lc rc hlo hlohi hhi
  obtain ⟨a, b, ha, hb, hT⟩ := interval_form h lo hi lc rc
  have hZ : 2 ≤ Nat.floor z := Nat.le_floor (by push_cast; linarith)
  have hVz : Vz z = Vn (Nat.floor z) := rfl
  rw [hT, hVz]
  rw [hVz] at hV
  rw [Finset.sum_congr rfl (fun n hn => by rw [reduce_minus N h (Nat.floor z) a b n h16 hN hZ hV ha hb hn])]
  refine (HC N h (Nat.floor z) a b h16 hN hZ hV ha hb).trans ?_
  exact assembly_final N h z (Nat.floor z) C hC h16 hN hz hZ rfl

theorem plus_bound : ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z →
    (Vz z : ℝ) ≤ Real.log h → ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
      ∑ n ∈ NSet N (Vz z), ((∑ t ∈ TSet h lo hi lc rc, w t * w (n + t)) -
        c0 (Vz z) * (∑ t ∈ TSet h lo hi lc rc, w (n + t))) ^ 2 ≤ C * Rhs N h z (Vz z) := by
  obtain ⟨C, hC, HC⟩ := core_plus
  refine ⟨2 * C, by positivity, ?_⟩
  intro N h z h16 hN hz hV lo hi lc rc hlo hlohi hhi
  obtain ⟨a, b, ha, hb, hT⟩ := interval_form h lo hi lc rc
  have hZ : 2 ≤ Nat.floor z := Nat.le_floor (by push_cast; linarith)
  have hVz : Vz z = Vn (Nat.floor z) := rfl
  rw [hT, hVz]
  rw [hVz] at hV
  rw [Finset.sum_congr rfl (fun n hn => by rw [reduce_plus N h (Nat.floor z) a b n h16 hN hZ hV ha hb hn])]
  refine (HC N h (Nat.floor z) a b h16 hN hZ hV ha hb).trans ?_
  exact assembly_final N h z (Nat.floor z) C hC h16 hN hz hZ rfl

end KcMC

theorem Conjectures.Goldbach.KcDeviationMultiplesComparison : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; ∃ C : ℝ, 0 < C ∧ ∀ (N h z : ℝ), 16 ≤ h → h ≤ N / 2 → 2 ≤ z → let V := (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p), p); (V : ℝ) ≤ Real.log h → ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h → let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => V ∣ n)); let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS, w (n - t)))) ^ 2) ≤ C * (N / (V : ℝ)) * h ^ 2 * ((V : ℝ) / (Nat.totient V : ℝ)) ^ 2 * ((Nat.totient V : ℝ) * Real.log N * Real.log h / h + 1 / z) ∧ (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS, w (n + t)))) ^ 2) ≤ C * (N / (V : ℝ)) * h ^ 2 * ((V : ℝ) / (Nat.totient V : ℝ)) ^ 2 * ((Nat.totient V : ℝ) * Real.log N * Real.log h / h + 1 / z)) := by
  obtain ⟨C1, hC1, H1⟩ := KcMC.minus_bound
  obtain ⟨C2, hC2, H2⟩ := KcMC.plus_bound
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  intro N h z h16 hN hz V hV lo hi lc rc hlo hlohi hhi NS TS
  have hR : 0 ≤ KcMC.Rhs N h z (KcMC.Vz z) := by
    have hV0 : 0 < KcMC.Vz z := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
    have hlogh : 0 ≤ Real.log h := Real.log_nonneg (by linarith)
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    have hVr : (0 : ℝ) < (KcMC.Vz z : ℝ) := by exact_mod_cast hV0
    have hN0 : 0 ≤ N := by linarith
    have hh0 : 0 < h := by linarith
    have hz0 : 0 < z := by linarith
    have ht : 0 ≤ (Nat.totient (KcMC.Vz z) : ℝ) := Nat.cast_nonneg _
    unfold KcMC.Rhs
    have i1 : 0 ≤ (Nat.totient (KcMC.Vz z) : ℝ) * Real.log N * Real.log h / h :=
      div_nonneg (mul_nonneg (mul_nonneg ht hlogN) hlogh) hh0.le
    have i2 : 0 ≤ 1 / z := (one_div_pos.mpr hz0).le
    have i3 : 0 ≤ N / (KcMC.Vz z : ℝ) := div_nonneg hN0 hVr.le
    have i4 : 0 ≤ ((KcMC.Vz z : ℝ) / (Nat.totient (KcMC.Vz z) : ℝ)) ^ 2 := sq_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg i3 (sq_nonneg h)) i4) (add_nonneg i1 i2)
  have e1 := (H1 N h z h16 hN hz hV lo hi lc rc hlo hlohi hhi).trans
    (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hR)
  have e2 := (H2 N h z h16 hN hz hV lo hi lc rc hlo hlohi hhi).trans
    (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hR)
  unfold KcMC.Rhs at e1 e2
  have hVV : V = KcMC.Vz z := rfl
  rw [hVV]
  exact ⟨le_of_le_of_eq e1 (by ring), le_of_le_of_eq e2 (by ring)⟩
