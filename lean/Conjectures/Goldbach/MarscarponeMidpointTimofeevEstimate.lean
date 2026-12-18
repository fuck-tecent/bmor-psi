import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp.MidpointTimofeev
import Conjectures.Goldbach.GrhProgressionError
import Main

open Finset Filter

namespace TimofeevEndpoint

noncomputable def psiPrefix (m b : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ (range (⌊t⌋₊ + 1)).filter (fun k => k % m = b % m),
    ArithmeticFunction.vonMangoldt k

theorem split_window (m : ℕ) [NeZero m] (a : ZMod m) (u v : ℝ) (hv : 0 ≤ v) :
    MidpointSeed.intervalPsi u v m a = psiPrefix m a.val (u+v) - psiPrefix m a.val u := by
  have hi : (Ioc ⌊u⌋₊ ⌊u+v⌋₊).filter (fun t : ℕ => (t : ZMod m) = a) =
      (Ico (⌊u⌋₊ + 1) (⌊u+v⌋₊ + 1)).filter (fun t => t % m = a.val % m) := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_Ico, ← ZMod.natCast_eq_natCast_iff',
      ZMod.natCast_zmod_val, Nat.lt_succ_iff, Nat.succ_le_iff]
  have h := Nat.succ_le_succ (Nat.floor_mono (le_add_of_nonneg_right hv : u ≤ u+v))
  unfold MidpointSeed.intervalPsi psiPrefix
  rw [hi]
  simp only [sum_filter]
  exact eq_sub_of_add_eq' (sum_range_add_sum_Ico
    (fun k => if k % m = a.val % m then ArithmeticFunction.vonMangoldt k else 0) h)

theorem scale {x q n : ℝ} (hx : 4 ≤ x) (hq : 1 ≤ q) (hqx : q ≤ x)
    (hn : 1 ≤ n) (hnx : n ≤ 2*x) :
    Real.sqrt n * Real.log (2*q*n)^2 ≤ 18 * (Real.sqrt x * Real.log x^2) := by
  have hx0 : 0 < x := by linarith
  have hn0 : 0 < n := by linarith
  have hlow : 1 ≤ 2*q*n :=
    one_le_mul_of_one_le_of_one_le (by linarith) hn
  have hhigh : 2*q*n ≤ x^3 := by
    calc
      _ ≤ 2*x*(2*x) := mul_le_mul (by linarith) hnx hn0.le (by positivity)
      _ = 4*x^2 := by ring
      _ ≤ x*x^2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = _ := by ring
  have hlg := Real.log_le_log (by linarith : 0 < 2*q*n) hhigh
  rw [Real.log_pow] at hlg
  norm_num at hlg
  have hs : Real.sqrt n ≤ 2 * Real.sqrt x := by
    calc
      _ ≤ Real.sqrt (4*x) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num)]; norm_num
  calc
    _ ≤ 2 * Real.sqrt x * (3 * Real.log x)^2 :=
      mul_le_mul hs (pow_le_pow_left₀ (Real.log_nonneg hlow) hlg 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem floor_error {d t : ℝ} (hd : 1 ≤ d) (ht : 0 ≤ t) :
    |(⌊t⌋₊ : ℝ)/d - t/d| ≤ 1 := by
  have hd0 : 0 < d := by linarith
  rw [← sub_div, abs_div, abs_of_pos hd0, div_le_iff₀ hd0, one_mul]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one t], by linarith [Nat.floor_le ht]⟩

theorem budget {x L A y K Q : ℝ} (hx : 0 < x) (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hQ : 0 ≤ Q) (hb : Q ≤ y / (Real.sqrt x * L^(A+64))) :
    Q * (K * (Real.sqrt x * L^2)) ≤ K*y/L^A := by
  have hl : 0 < L := by linarith
  have hpow : L^2 * L^A ≤ L^(A+64) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hl]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num; linarith)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = K * (Q * (Real.sqrt x * (L^2 * L^A))) := by ring
    _ ≤ K * (Q * (Real.sqrt x * L^(A+64))) := by gcongr
    _ ≤ K*y := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hb) hK

end TimofeevEndpoint

open TimofeevEndpoint

theorem Conjectures.Goldbach.MarscarponeMidpointTimofeevEstimate : (MidpointSeed.TimofeevEstimate) := by
  intro A hA
  obtain ⟨C,hC,hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨2*(18*C+1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with x hx hl
  change 1 ≤ Real.log x at hl
  have hx4 : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hl0 : 0 < Real.log x := by linarith
  have hs := Real.one_le_sqrt.mpr hx1
  let B := Real.sqrt x * Real.log x^2
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hl)
  intro y _ hy Q hQ
  have hd : 1 ≤ Real.sqrt x * Real.log x^(A+64) :=
    one_le_mul_of_one_le_of_one_le hs (Real.one_le_rpow hl (by linarith))
  have hQx : (Q : ℝ) ≤ x :=
    (le_mul_of_one_le_right (Nat.cast_nonneg Q) hd).trans
      (((le_div_iff₀ (by positivity)).mp hQ).trans hy)
  refine ⟨fun _ => 2*(18*C+1)*B, fun _ => by unfold B; positivity, ?_, ?_⟩
  · intro m hm hmq a ha u v hu hux hv hvy
    let _ : NeZero m := ⟨hm.ne'⟩
    have hcop : Nat.Coprime a.val m := ZMod.val_coe_unit_coprime ha.unit
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmx : (m : ℝ) ≤ x := le_trans (by exact_mod_cast hmq : (m : ℝ) ≤ Q) hQx
    have hphi : (1 : ℝ) ≤ m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
    have hp (t : ℝ) (ht : 2 ≤ t) (htx : t ≤ 2*x) :
        |psiPrefix m a.val t - t / (m.totient : ℝ)| ≤ (18*C+1)*B := by
      have hn : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
      have hn1 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast (show 1 ≤ ⌊t⌋₊ by omega)
      have hn2 := (Nat.floor_le (by linarith : 0 ≤ t)).trans htx
      have hb := mul_le_mul_of_nonneg_left (scale hx4 hm1 hmx hn1 hn2) hC.le
      have he : |psiPrefix m a.val t - (⌊t⌋₊ : ℝ) / m.totient| ≤ C * (18*B) := by
        exact (hAP m a.val ⌊t⌋₊ hm hcop hn).trans (by rw [mul_assoc]; exact hb)
      refine (abs_sub_le _ ((⌊t⌋₊ : ℝ) / m.totient) _).trans ?_
      exact (add_le_add he ((floor_error hphi (by linarith : 0 ≤ t)).trans hB)).trans_eq
        (by ring)
    rw [split_window m a u v hv, show psiPrefix m a.val (u+v) - psiPrefix m a.val u -
        v / (m.totient : ℝ) = (psiPrefix m a.val (u+v) - (u+v) / m.totient) -
          (psiPrefix m a.val u - u / m.totient) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hp (u+v) (by linarith) (by linarith))
      (hp u (by linarith) (by linarith))).trans_eq (by ring))
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    exact budget hx0 hl (by positivity) (Nat.cast_nonneg Q) hQ
