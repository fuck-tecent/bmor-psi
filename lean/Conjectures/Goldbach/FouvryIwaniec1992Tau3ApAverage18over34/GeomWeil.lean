import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSpectrum

/-!
Weil's bound at each modulus for the inverse-pair sum. We use the general
Kloosterman bound in the SieveParity library and the weighted interval
estimates imported in GeomSpectrum. The two grid shifts are both zero.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom
namespace Trapezoid

variable {M s t : ℝ} {q : ℕ} [NeZero q]

private def K (a b : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, phase ((u:ZMod q) * a + (↑u⁻¹:ZMod q) * b)

private lemma norm_K (a b : ZMod q) :
    ‖K a b‖ ≤ (q.divisors.card:ℝ) * Real.sqrt q * (a.val.gcd q:ℝ) * (b.val.gcd q:ℝ) := by
  have hw := Conjectures.SieveParity.KloostermanGeneralWeilBound q a.val b.val (NeZero.pos q)
  dsimp only at hw
  rw [dite_eq_right (NeZero.ne q)] at hw
  refine le_trans (le_of_eq ?_) (le_trans hw ?_)
  · congr 1
    unfold K
    refine sum_congr rfl fun u _ => ?_
    have he : (u:ZMod q) * a + (↑u⁻¹:ZMod q) * b =
        (((a.val * (u:ZMod q).val + b.val * (↑u⁻¹:ZMod q).val : ℕ):ℤ):ZMod q) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    rw [phase, he, ZMod.stdAddChar_coe]
    push_cast
    rw [mul_div_assoc]
  · have ha : 1 ≤ (a.val.gcd q:ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
    have hb : 1 ≤ (b.val.gcd q:ℝ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
    have hd : ((a.val.gcd b.val).gcd q:ℝ) ≤ (a.val.gcd q:ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a.val (NeZero.pos q))
        (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    have he : Real.sqrt ((a.val.gcd b.val).gcd q) ≤ (a.val.gcd q:ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by positivity, hd.trans (le_self_pow₀ ha (by decide))⟩
    rw [Real.sqrt_mul (by positivity), mul_comm (Real.sqrt _) (Real.sqrt q), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hb)

private lemma layer_pair (hM : 16 ≤ M)
    (hs : s ∈ Set.Icc (3:ℝ) 5) (ht : t ∈ Set.Icc (3:ℝ) 5) :
    ((∑ u : (ZMod q)ˣ, layer M s (u:ZMod q) * layer M t (↑u⁻¹:ZMod q) : ℝ):ℂ) =
      (q:ℂ)⁻¹ ^ 2 * ∑ a : ZMod q, ∑ b : ZMod q,
        spectrum M s a * spectrum M t b * K a b := by
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, spectrum_inversion hM hs, spectrum_inversion hM ht]
  have mult (x y : ℂ) : (q:ℂ)⁻¹*x*((q:ℂ)⁻¹*y) = (q:ℂ)⁻¹^2 * (x*y) := by ring
  simp_rw [mult]
  rw [← mul_sum]
  congr 1
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [K, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [phase_add]
  ring

private def cost (M s : ℝ) (q : ℕ) [NeZero q] :=
  ∑ t : ZMod q, ‖spectrum M s t‖ * (t.val.gcd q:ℝ)

private lemma pair_norm (hM : 16 ≤ M) (hs : s ∈ Set.Icc (3:ℝ) 5)
    (ht : t ∈ Set.Icc (3:ℝ) 5) (q : ℕ) [NeZero q] :
    |∑ u : (ZMod q)ˣ, layer M s (u:ZMod q) * layer M t (↑u⁻¹:ZMod q)| ≤
      (q:ℝ)⁻¹^2 * ((q.divisors.card:ℝ) * Real.sqrt q * cost M s q * cost M t q) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, layer_pair hM hs ht, norm_mul,
    norm_pow, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold cost
  rw [mul_sum _ _ ((q.divisors.card:ℝ) * Real.sqrt q), sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [norm_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_K a b) (by positivity)).trans_eq ?_
  ring

theorem layers_weil (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 16 ≤ M → ∀ (q : ℕ) [NeZero q],
      ∀ s ∈ Set.Icc (3:ℝ) 5, ∀ t ∈ Set.Icc (3:ℝ) 5,
        |∑ u : (ZMod q)ˣ, layer M s (u:ZMod q) * layer M t (↑u⁻¹:ZMod q)| ≤
          C * (q:ℝ)^ε * Real.sqrt q := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨D,hD,hd⟩ := InverseCompletion.farey_divisors_card_le_rpow (ε/3) he
  obtain ⟨A,hA,ha⟩ := spectrum_bound (ε/3) he
  have hA' : 0 < A := by linarith
  have hD' : 0 < D := by linarith
  refine ⟨D*A^2, by positivity, ?_⟩
  intro M hM q hq s hs t ht
  have hp : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  refine (pair_norm hM hs ht q).trans ?_
  calc
    _ ≤ (q:ℝ)⁻¹^2 * (D*(q:ℝ)^(ε/3) * Real.sqrt q *
          (A*(q:ℝ)^(ε/3)*q) * (A*(q:ℝ)^(ε/3)*q)) := by
      unfold cost
      gcongr
      · exact hd q (NeZero.pos q)
      · exact ha q hM hs
      · exact ha q hM ht
    _ = _ := by
      rw [show (q:ℝ)^ε = ((q:ℝ)^(ε/3))^3 by
        rw [← Real.rpow_mul_natCast (by positivity)]
        congr 1
        norm_num]
      field_simp

end Trapezoid

theorem lam_weil (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ {M : ℝ}, 16 ≤ M →
    ∀ {c : ℤ}, c ≠ 0 → |lam M c| ≤ C * |(c:ℝ)| ^ ε * Real.sqrt |(c:ℝ)| := by
  obtain ⟨C,hC,hh⟩ := Trapezoid.layers_weil ε hε
  refine ⟨C,hC,?_⟩
  intro M hM c hc
  have : NeZero c.natAbs := ⟨(Int.natAbs_pos.mpr hc).ne'⟩
  rw [Trapezoid.lam_units, ← Trapezoid.cast_abs]
  exact Trapezoid.transfer_pair (hh hM c.natAbs)

end Dwork.Tau.Mean.Geom
