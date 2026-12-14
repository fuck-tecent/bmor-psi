import Conjectures.Goldbach.Ogp07CancellationDifferent
import Conjectures.Goldbach.Ms02ZeroExtendedCyclicGowersCubeAndPolyTwist
import Conjectures.Goldbach.Ogp07LocalLaw.Part8Counting
import Conjectures.Goldbach.Ogp07LocalLaw.Part1Base
import Conjectures.Goldbach.Ogp07LocalLaw.Part6Phase
import Conjectures.Goldbach.Ogp07LocalLaw.Detection

-- Interval cube definitions and slicing adapted from workers 2270 and 4325.
namespace Conjectures.Goldbach.Ogp07.LawCount.FromShort
open Finset Real
open scoped Classical
noncomputable section
def subsets (s : ℕ) := (univ : Finset (Fin s)).powerset
def vertex {s : ℕ} (x : ℤ × (Fin s → ℤ)) (S : Finset (Fin s)) :=
  x.1 + ∑ i ∈ S, x.2 i
def domain (s H : ℕ) :=
  let I := Icc (1 : ℤ) (H : ℤ)
  let J := Icc (-(H : ℤ)) (H : ℤ)
  (I ×ˢ Fintype.piFinset (fun _ : Fin s => J)).filter
    (fun x => ∀ S ∈ subsets s, vertex x S ∈ I)
def piece {s : ℕ} (f : ℕ → ℂ) (x : ℤ × (Fin s → ℤ)) (S : Finset (Fin s)) :=
  if Even S.card then f (vertex x S).toNat else star (f (vertex x S).toNat)
def U (s H : ℕ) (f : ℕ → ℂ) :=
  (‖∑ x ∈ domain s H, ∏ S ∈ subsets s, piece f x S‖ / (domain s H).card) ^ (1/(2:ℝ)^s : ℝ)

end
end Conjectures.Goldbach.Ogp07.LawCount.FromShort

namespace OgpLaw
open Filter Conjectures.Goldbach.Ogp07.Common
noncomputable section

def cost (k : ℕ) (c : ℝ) (N : ℕ) := - Real.log (c * farErr k (L N))

private lemma log_power_budget (a b : ℝ) {d r : ℝ} (hd : 0 < d) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, a * Real.log (L N) + b < d * (L N) ^ r := by
  let A := |a| + |b| + 1
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [L_grows.eventually ((isLittleO_log_rpow_atTop hr).bound (div_pos hd hA)),
    (Real.tendsto_log_atTop.comp L_grows).eventually_ge_atTop 1,
    L_grows.eventually_gt_atTop 0] with N h h1 h0
  change 1 ≤ Real.log (L N) at h1
  change ‖Real.log (L N)‖ ≤ d / A * ‖L N ^ r‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < Real.log (L N)),
    abs_of_pos (Real.rpow_pos_of_pos h0 _), div_mul_eq_mul_div, le_div_iff₀ hA] at h
  refine lt_of_lt_of_le ?_ h
  unfold A
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith : 0 ≤ Real.log (L N)),
    (le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg b) h1), h1]

private lemma neg_cost {c : ℝ} (k N : ℕ) (hc : 0 < c) (hl : 0 < L N) :
    cost k c N = ((k : ℝ) + 2) * Real.log (L N) - Real.log c := by
  rw [cost, farErr, Real.log_mul hc.ne' (by positivity),
    Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
  push_cast
  ring

private lemma scale_ge {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) :
    2 * N ≤ polyScale P * N := Nat.mul_le_mul_right _ ((by decide : 2 ≤ 16).trans (polyScale_ge_16 P))

theorem cost_small {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) {c C : ℝ} (hc : 0 < c)
    (_hC : 1 ≤ C) : ∀ᶠ N : ℕ in atTop, 1 ≤ cost k c N ∧
      C * cost k c N < Real.log (Real.log (↑(polyScale P * N / 2 : ℕ) : ℝ)) := by
  filter_upwards [L_grows.eventually_gt_atTop 0, eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp L_grows).eventually_ge_atTop (1 + |Real.log c|),
    log_power_budget (C * ((k : ℝ) + 2)) (-C * Real.log c)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)] with N hl hn hg hb
  change 1 + |Real.log c| ≤ Real.log (L N) at hg
  rw [neg_cost k N hc hl]
  rw [Real.rpow_one, one_mul] at hb
  constructor
  · linarith only [hg, le_abs_self (Real.log c),
      le_mul_of_one_le_left (by linarith [abs_nonneg (Real.log c)] : 0 ≤ Real.log (L N))
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ (k : ℝ) + 2)]
  · have hn' : 1 < (N : ℝ) := by exact_mod_cast hn
    have hs : N ≤ polyScale P * N / 2 := by have := scale_ge P N; omega
    refine lt_of_lt_of_le (b := L N) (by linarith only [hb]) ?_
    exact Real.log_le_log (Real.log_pos hn') (Real.log_le_log (by linarith) (Nat.cast_le.mpr hs))

private lemma phase_cos_lb {x : ℝ} (hx : |x| ≤ Real.pi) :
    x ^ 2 / 8 ≤ 1 - (cis x).re ∧ x ^ 2 ≤ 16 := by
  have hp : Real.pi ≤ 4 := Real.pi_le_four
  have h1 := Real.mul_le_sin (by positivity : 0 ≤ |x| / 2) (by linarith)
  have h2 : |x| / 4 ≤ 2 / Real.pi * (|x| / 2) := by
    have h3 : 1 / 2 ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_right h3 (abs_nonneg x)]
  have h4 := pow_le_pow_left₀ (by positivity) (h2.trans h1) 2
  have h5 := Real.cos_two_mul' (|x| / 2)
  rw [show 2 * (|x| / 2) = |x| by ring, Real.cos_abs] at h5
  rw [cis, Complex.exp_ofReal_mul_I_re]
  constructor
  · nlinarith only [h4, h5, sq_abs x, Real.sin_sq_add_cos_sq (|x| / 2)]
  · nlinarith only [sq_abs x, pow_le_pow_left₀ (abs_nonneg x) (hx.trans hp) 2]

private lemma phase_threshold {x l X : ℝ} (hl : 1 ≤ l)
    (hx : 1 ≤ x^2 * l) (hxpi : |x| ≤ Real.pi)
    (hlog : (16 * l) ^ 4 ≤ Real.log X) (hX : l ≤ Real.log (Real.log X)) :
    0 < 1 - (cis x).re ∧ (2 / (1 - (cis x).re)) ^ 4 ≤ Real.log X ∧
      x^2 * l / 256 ≤ min ((1 - (cis x).re)/8) (1/16) * Real.log (Real.log X) := by
  obtain ⟨hlo,hhi⟩ := phase_cos_lb hxpi
  have h0 : 0 < l := by linarith
  have hx0 : 0 < x^2 := pos_of_mul_pos_left (by linarith : 0 < x^2 * l) h0.le
  have hδ : 0 < 1 - (cis x).re := by linarith
  refine ⟨hδ, (pow_le_pow_left₀ (by positivity) ?_ 4).trans hlog, ?_⟩
  · rw [div_le_iff₀ hδ]
    linarith only [mul_le_mul_of_nonneg_right hlo h0.le, hx]
  · rw [mul_div_right_comm]
    exact mul_le_mul (le_min (by linarith) (by linarith)) hX h0.le (by positivity)

/- Uniform in the upper prime cutoff. The phase keeps the original variance L N. -/
set_option maxHeartbeats 600000 in
theorem phase_distance (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℝ, (N : ℝ) ≤ X →
      ∀ u : ℝ, window k (L N) < |u| → |u| ≤ radius (L N) →
      ∀ f : ℕ → ℂ, (∀ n, 0 < n → ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → f p = cis (u / Real.sqrt (L N))) →
      window k (L N) / 256 ≤ pretDist X (X^2) f := by
  obtain ⟨X₀,hphase⟩ := eventually_atTop.mp phase_lower
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop X₀,
    L_grows.eventually_ge_atTop 1, eventually_gt_atTop 1,
    log_power_budget 4 (4 * Real.log 16) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)]
    with N hN hl hn hb X hscale u hu hu' f hf hpf
  have hl0 : 0 < L N := by linarith
  have hn' : (1 : ℝ) < N := by exact_mod_cast hn
  have hlog := Real.log_le_log (by linarith : 0 < (N : ℝ)) hscale
  have hX : L N ≤ Real.log (Real.log X) := Real.log_le_log (Real.log_pos hn') hlog
  have hlarge : (16 * L N)^4 ≤ Real.log X := by
    apply le_trans _ hlog
    rw [← Real.log_le_log_iff (by positivity) (Real.log_pos hn'), Real.log_pow,
      Real.log_mul (by norm_num) hl0.ne']
    rw [Real.rpow_one, one_mul] at hb
    change ((4 : ℕ) : ℝ) * (Real.log 16 + Real.log (L N)) ≤ L N
    push_cast
    linarith only [hb]
  let x := u / Real.sqrt (L N)
  have hxpi : |x| ≤ Real.pi := by
    rw [show x = u / Real.sqrt (L N) by rfl, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hl0)).mpr hu'
  have hw : 1 ≤ window k (L N) := Real.one_le_rpow hl (by positivity)
  have hxl : window k (L N) ≤ x ^ 2 * L N := by
    rw [show x = u / Real.sqrt (L N) by rfl, div_pow, Real.sq_sqrt hl0.le, div_mul_cancel₀ _ hl0.ne']
    exact hu.le.trans (by nlinarith only [sq_abs u, hw.trans hu.le])
  obtain ⟨hδ,hthr,hlow⟩ := phase_threshold hl (hw.trans hxl) hxpi hlarge hX
  exact
    (div_le_div_of_nonneg_right hxl (by norm_num : (0 : ℝ) ≤ 256)).trans
      (hlow.trans (hphase X (hN.trans hscale) (cis x) (Complex.norm_exp_ofReal_mul_I x) hδ hthr f hf hpf))

set_option maxHeartbeats 600000 in
theorem phase_saving {k : ℕ} (P : Fin (k+1) → Polynomial ℤ) {c C d : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, ∀ u : ℝ, window k (L N) < |u| → |u| ≤ radius (L N) →
      ∀ f : ℕ → ℂ, (∀ n, 0 < n → ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → f p = cis (u / Real.sqrt (L N))) →
      let X := ((polyScale P * N : ℕ) : ℝ)
      C * Real.exp (-d * pretDist X (X^2) f) ≤ c * farErr k (L N) := by
  have hscale (N : ℕ) : (N : ℝ) ≤ ((polyScale P * N : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by have := scale_ge P N; omega)
  filter_upwards [phase_distance k, L_grows.eventually_gt_atTop 0,
    log_power_budget ((k : ℝ) + 2) (Real.log C - Real.log c)
      (by positivity : 0 < d / 256) (by positivity : 0 < 1 / (48 * ((k : ℝ) + 4)))]
    with N hp hl0 hsave u hu hu' f hf hpf X
  have hm := hp X (hscale N) u hu hu' f hf hpf
  have hfar : 0 < c * farErr k (L N) := by unfold farErr; positivity
  rw [← Real.log_le_log_iff (by positivity) hfar,
    Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp,
    show Real.log (c * farErr k (L N)) = -cost k c N by simp [cost],
    neg_cost k N hc hl0]
  change ((k : ℝ) + 2) * Real.log (L N) + (Real.log C - Real.log c) <
    d / 256 * window k (L N) at hsave
  linarith only [hsave, mul_le_mul_of_nonneg_left hm hd.le]

end
end OgpLaw

namespace Conjectures.Goldbach.Ogp07.LawCount.FromShort
open Conjectures.Goldbach.Ogp07.Common
open scoped Classical
noncomputable section

/- Adapted from the local cancellation team, FromShort. Padded cube identities from the team's Part6Inverse. Only the proved
interval comparison is needed for the short estimate. -/
namespace Inverse
open Conjectures.Goldbach.Ogp07.PeluseExt
def extend (M H : ℕ) (f : ℕ → ℂ) (z : Cyc M) : ℂ :=
  if 1 ≤ z.val ∧ z.val ≤ H then f z.val else 0

lemma padded_eq {M H : ℕ} (hHM : H ≤ M) (f : ℕ → ℂ) :
    padded M H f = fun z => extend M H f (z + 1) := by
  funext z
  have hz := ZMod.val_lt z
  have hz' : (z + 1).val = (z.val + 1) % (5 * M + 1) := by
    rw [← ZMod.natCast_zmod_val z, ← Nat.cast_one (R := Cyc M), ← Nat.cast_add,
      ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hz]
  unfold padded periodizeIcc cut extend
  rw [hz']
  by_cases hw : z.val + 1 < 5 * M + 1
  · simp only [Nat.mod_eq_of_lt hw, Finset.mem_Icc]
    split_ifs <;> first | rfl | omega | (apply congrArg f; omega)
  · rw [show z.val + 1 = 5 * M + 1 by omega, Nat.mod_self]
    split_ifs <;> first | omega | rfl

lemma extend_bound {M H : ℕ} {f : ℕ → ℂ} (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1)
    (z : Cyc M) : ‖extend M H f z‖ ≤ 1 := by
  unfold extend
  split
  · exact hf _ (by omega)
  · simp

lemma sum_extend {M H : ℕ} (hHM : H ≤ M) (f : ℕ → ℂ) (v : Cyc M → ℂ) :
    ∑ z : Cyc M, extend M H f z * v z =
      ∑ n ∈ Finset.Icc 1 H, f n * v (n : Cyc M) := by
  unfold extend
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
  · exact fun z hz => Finset.mem_Icc.mpr (Finset.mem_filter.mp hz).2
  · exact fun z _ w _ h => ZMod.val_injective _ h
  · intro n hn
    have h := Finset.mem_Icc.mp hn
    have hv := ZMod.val_natCast_of_lt (show n < 5 * M + 1 by omega)
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]; exact h⟩, hv⟩
  · intro z _
    rw [ZMod.natCast_zmod_val]

lemma padded_sum {M H : ℕ} (hHM : H ≤ M) (f : ℕ → ℂ) (s : ℕ) :
    ∑ x : Cyc M, ∑ h : Fin s → Cyc M, zDelta h (padded M H f) x =
    ∑ x : Cyc M, ∑ h : Fin s → Cyc M, zDelta h (extend M H f) x := by
  rw [padded_eq hHM]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : Cyc M))
    (fun x => ∑ h : Fin s → Cyc M, zDelta h (extend M H f) x))
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
  unfold zDelta
  refine Finset.prod_congr rfl fun e _ => ?_
  dsimp
  rw [add_right_comm x]

/-- A nonzero cube must start in the support, independently of its order. -/
theorem base_vertex {M H : ℕ} (hHM : H ≤ M) {f : ℕ → ℂ}
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (s : ℕ) :
    ((5 * M + 1 : ℕ) : ℝ) * gU (5 * M + 1) s (padded M H f) ≤ H := by
  let R := 5 * M + 1
  let S := Finset.univ.filter (fun z : Cyc M => 1 ≤ z.val ∧ z.val ≤ H)
  have hcard : S.card = H := by
    have he := sum_extend hHM (fun _ => 1) (fun _ => 1)
    simp only [extend, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Nat.card_Icc, Nat.add_sub_cancel] at he
    exact_mod_cast he
  have vanish (z : Cyc M) (hz : z ∉ S) (h : Fin s → Cyc M) :
      zDelta h (extend M H f) z = 0 := by
    have hz' : ¬ (1 ≤ z.val ∧ z.val ≤ H) :=
      fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    apply Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin s => false))
    simp [Peluse.conjPow, extend, hz']
  have hsum : (∑ z : Cyc M, ∑ h : Fin s → Cyc M, zDelta h (extend M H f) z).re ≤
      H * (R : ℝ) ^ s := by
    rw [← Finset.sum_subset (Finset.subset_univ S)
      (fun z _ hz => Finset.sum_eq_zero fun h _ => vanish z hz h), Complex.re_sum]
    calc
      _ ≤ ∑ _z ∈ S, ∑ _h : Fin s → Cyc M, (1 : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Complex.re_sum]
        exact Finset.sum_le_sum fun h _ =>
          (Complex.re_le_norm _).trans (norm_zDelta_le_one h (extend_bound hf) z)
      _ = _ := by simp [hcard, ZMod.card, R, Cyc]
  have hR : (0 : ℝ) < R := by unfold R; positivity
  unfold gU gUC
  rw [padded_sum hHM, Complex.re_ofReal_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr (pow_nonneg hR.le (s+1)))) hR.le).trans_eq ?_
  rw [pow_succ]
  field_simp

open scoped Classical in
def cubes (s H : ℕ) : Finset (ℤ × (Fin s → ℤ)) :=
  (Finset.Icc 1 (H : ℤ) ×ˢ
    (Fintype.piFinset (fun _ : Fin s => Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1)))).filter
      (fun nh => ∀ e ∈ (Finset.univ : Finset (Fin s → Bool)),
        1 ≤ MS323.corner nh e ∧ MS323.corner nh e ≤ (H : ℤ))

def cubeSum (s H : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ nh ∈ cubes s H, ∏ e : Fin s → Bool,
    Peluse.conjPow (Peluse.boolWeight e) (f (MS323.corner nh e).toNat)

lemma parity (n : ℕ) (z : ℂ) :
    Peluse.conjPow n z = if Odd n then star z else z := by
  simp only [Peluse.conjPow, ← Nat.not_even_iff_odd, ite_not]

/-- No factor is lost when lifting cubes, including those with zero steps. -/
theorem lift_cubes {s M H : ℕ} (hs : 2 ≤ s) (hH : 1 ≤ H) (hHM : H ≤ M) (f : ℕ → ℂ) :
    gU (5 * M + 1) s (padded M H f) =
    (((5 * M + 1 : ℕ) : ℝ) ^ (s + 1))⁻¹ * (cubeSum s H f).re := by
  have heq : cubeSum s H f =
      ∑ x : Cyc M, ∑ h : Fin s → Cyc M, zDelta h (extend M H f) x := by
    unfold cubeSum zDelta
    simp only [parity]
    exact (MS323.core s H (5 * M + 1) hs hH (by omega)).1 f
  unfold gU gUC
  rw [padded_sum hHM, Complex.re_ofReal_mul, heq]

lemma sum_one (s H : ℕ) :
    cubeSum s H (fun _ => 1) = ((cubes s H).card : ℂ) := by
  simp [cubeSum, Peluse.conjPow]

/-- A lower bound on the padded moment is also a lower bound on the
average over integer cubes in the short interval. -/
theorem interval_lower {s M H : ℕ} (hs : 2 ≤ s) (hH : 1 ≤ H) (hHM : H ≤ M)
    {f : ℕ → ℂ} {t : ℝ} (ht : 1 ≤ t)
    (h : Real.exp (-t) ≤ gU (5 * M + 1) s (padded M H f)) :
    Real.exp (-t) ^ (2 ^ s) * ((cubes s H).card : ℝ) ≤ (cubeSum s H f).re := by
  let R := 5 * M + 1
  have hR : (0 : ℝ) < R := by unfold R; positivity
  have hsmall := base_vertex hHM (f := fun _ => 1) (by simp) s
  have hone : gU R s (padded M H (fun _ => 1)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hR
    rw [mul_one]
    exact hsmall.trans (by exact_mod_cast (show H ≤ R by unfold R; omega))
  rw [lift_cubes hs hH hHM, sum_one, Complex.natCast_re] at hone
  rw [lift_cubes hs hH hHM] at h
  have hpow := pow_pos hR (s+1)
  have hcount := (inv_mul_le_iff₀ hpow).mp hone
  rw [mul_one] at hcount
  have hexp : Real.exp (-t) ^ (2 ^ s) ≤ Real.exp (-t) :=
    pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) (by positivity)
  exact (mul_le_mul hexp hcount (Nat.cast_nonneg _) (Real.exp_pos _).le).trans
    (by rw [mul_comm]; exact (le_inv_mul_iff₀ hpow).mp h)

end Inverse

open Finset Real

/- The signed cube conversion uses the orientation in the OGP02 team proof,
Part3Inverse, and the bounds from MS323. -/
lemma on_box {s H : ℕ} (x : ℤ × (Fin s → ℤ)) : x ∈ domain s H ↔ MS323.onBox H x := by
  constructor
  · intro hx e
    have h := (mem_filter.mp hx).2 (univ.filter (fun i => e i))
      (mem_powerset.mpr (subset_univ _))
    simpa only [vertex,sum_filter,mem_Icc,MS323.corner] using h
  · intro hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr hx.bounds.1,
      Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr ?_)⟩, ?_⟩
    · have := hx.bounds.2 i
      omega
    · intro S _
      rw [mem_Icc, vertex, ← MS323.corner_set]
      exact hx _

lemma interval_U {s H M : ℕ} {t : ℝ} {f : ℕ → ℂ} (hs : 2 ≤ s)
    (hH : 1 ≤ H) (hHM : H ≤ M) (ht : 1 ≤ t)
    (hg : exp (-t) ≤ PeluseExt.gU (5*M+1) s (padded M H f)) :
    exp (-t) ≤ U s H f := by
  have hc : 0 < ((domain s H).card : ℝ) := by
    refine Nat.cast_pos.mpr (card_pos.mpr ⟨(1,0), (on_box _).mpr ?_⟩)
    intro e
    simp [MS323.corner,hH]
  have hd : domain s H = Inverse.cubes s H := by
    ext x
    rw [on_box, Inverse.cubes, mem_filter]
    exact ⟨fun h => ⟨mem_product.mpr ⟨mem_Icc.mpr h.bounds.1,
      Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (h.bounds.2 i)⟩, fun e _ => h e⟩,
      fun h e => h.2 e (mem_univ _)⟩
  have he : (∑ x ∈ domain s H, ∏ S ∈ subsets s, piece f x S) = Inverse.cubeSum s H f := by
    rw [hd,Inverse.cubeSum]
    refine sum_congr rfl fun x _ => Eq.symm ?_
    refine prod_bij' (fun e _ => univ.filter (fun i => e i))
      (fun S _ i => decide (i ∈ S)) (fun _ _ => mem_powerset.mpr (subset_univ _))
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro e _
      funext i
      simp
    · intro S _
      ext i
      simp
    · intro e _
      simp only [piece,vertex,sum_filter,MS323.corner,Peluse.conjPow,Peluse.boolWeight]
      rfl
  have hm := (Inverse.interval_lower hs hH hHM ht hg).trans (Complex.re_le_norm _)
  rw [← hd] at hm
  rw [U,he,one_div,show (2:ℝ)^s = ((2^s:ℕ):ℝ) by norm_cast]
  exact le_trans (Real.pow_rpow_inv_natCast (exp_pos (-t)).le
    (show (2:ℕ)^s ≠ 0 by positivity)).symm.le
    (rpow_le_rpow (by positivity) ((le_div_iff₀ hc).mpr hm) (by positivity))


end
end Conjectures.Goldbach.Ogp07.LawCount.FromShort

namespace OgpLaw
open Conjectures.Goldbach.Ogp07.Common Conjectures.Goldbach.Ogp07.L2
open Conjectures.Goldbach.Ogp07.LawCount Conjectures.Goldbach.Ogp07.LawCount.FromShort
open Filter
open scoped Classical
noncomputable section

variable {k : ℕ} {P : Fin (k+1) → Polynomial ℤ}

def twist (l u : ℝ) (b : Bool) (n : ℕ) : ℂ :=
  cis ((u / Real.sqrt l) * (arithCount b n : ℝ))

lemma twist_mult (l u : ℝ) (b : Bool) : IsBoundedMult (twist l u b) := by
  constructor
  · intro n _
    exact (Complex.norm_exp_ofReal_mul_I _).le
  · intro a d ha hd h
    unfold twist cis
    rw [arithCount_mul_coprime b ha hd h, ← Complex.exp_add]
    push_cast
    ring_nf

lemma twist_one (l u : ℝ) (b : Bool) : twist l u b 1 = 1 := by
  simp [twist, cis, arithCount_one]

lemma twist_prime (l u : ℝ) (b : Bool) (p : ℕ) (hp : p.Prime) :
    twist l u b p = cis (u / Real.sqrt l) := by
  simp [twist, arithCount_prime b hp]

def twists (N : ℕ) (b : Fin (k+1) → Bool) (t : Fin (k+1) → ℝ)
    (i : Fin (k+1)) := twist (L N) (t i) (b i)

lemma phi_norm (P : Fin (k+1) → Polynomial ℤ) (N : ℕ)
    (b : Fin (k+1) → Bool) (t : Fin (k+1) → ℝ) :
    ‖phi (polyValid P N) (counts P b) (L N) t‖ =
      ‖corr P N (twists N b t) (fun _ => 1)‖ / (polyValid P N).card := by
  let a := cis ((∑ i, -(t i * L N)) / Real.sqrt (L N))
  have hw (z : ℕ × ℕ) :
      wave (L N) (counts P b z) t =
        a * (1 * ∏ i, twists N b t i (polyVal P z i).toNat) := by
    unfold wave a twists twist cis counts
    rw [one_mul, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_div, Complex.ofReal_sum, Finset.sum_div, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  unfold phi
  simp_rw [hw]
  rw [← Finset.mul_sum, norm_div, Complex.norm_natCast, norm_mul,
    show ‖a‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  rfl

/-- Only the real count phases in the outer frequency range are required.
The interval norm uses signed steps and includes the degenerate cubes. -/
def ShortPhase : Prop :=
  ∀ (k s : ℕ), 2 ≤ s → ∀ (K : ℕ) (c C : ℝ), 0 < c → 1 ≤ C →
  ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, N ≤ H → H ≤ K * N →
  ∀ u : ℝ, window k (L N) < |u| → |u| ≤ radius (L N) → ∀ b : Bool,
    U s H (twist (L N) u b) < Real.exp (-(C * cost k c N))

def SlotSaving (P : Fin (k+1) → Polynomial ℤ) (j : Fin (k+1)) (c : ℝ) (N : ℕ) :=
  ∀ (b : Fin (k+1) → Bool) (t : Fin (k+1) → ℝ),
    window k (L N) < |t j| → |t j| ≤ radius (L N) →
    ‖corr P N (twists N b t) (fun _ => 1)‖ ≤
      ((polyBox P N).card : ℝ) * (c * farErr k (L N))

theorem full_slot (input : ShortPhase) (h : Family P) (hf : FullDegree P)
    (hg : ¬ DistinctDegCond P) (j : Fin (k+1)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, SlotSaving P j c N := by
  obtain ⟨s,C,hs,hC,hcount⟩ := count_inverse h.hk h.zero h.inj h.eval hg j
    (fun i hi => hf j i (Ne.symm hi))
  filter_upwards [cost_small P hc hC, input k s hs (polyScale P) c C hc hC,
    eventually_ge_atTop 1, L_grows.eventually_gt_atTop 0] with N ht hu hn hl b t h1 h2
  let M := spanSize P N
  let H := slotLen N M j
  have hM : 2 * M = polyScale P * N := two_mul_half_polyScale_mul P N
  have hs' := Nat.mul_le_mul_right N (polyScale_ge_16 P)
  have hsize : N ≤ H ∧ H ≤ M := by unfold H slotLen; split <;> omega
  by_contra! hlarge
  have hx : Real.exp (-cost k c N) = c * farErr k (L N) := by
    rw [cost, neg_neg, Real.exp_log (by unfold farErr; positivity)]
  rw [← hx] at hlarge
  rcases hcount N hn _ ht.1 (twists N b t) (fun _ => 1)
      (fun i => (twist_mult _ _ _).1) (by simp) hlarge with hsmall | hbig
  · exact (not_le.mpr ht.2) hsmall
  · exact (not_lt.mpr (interval_U hs (hn.trans hsize.1) hsize.2
      (one_le_mul_of_one_le_of_one_le hC ht.1) hbig))
        (hu H hsize.1 (by omega) (t j) h1 h2 (b j))

set_option maxHeartbeats 800000 in
theorem distinct_slot (input : L1Statement) (h : Family P) (hg : DistinctDegCond P)
    (j : Fin (k+1)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, SlotSaving P j c N := by
  obtain ⟨A,d,hA,hd,N₀,hcancel⟩ := input k P h.hk h.zero h.inj h.eval hg
  filter_upwards [eventually_ge_atTop N₀, phase_saving P hc hA hd] with N hn hs b t h1 h2
  have hcanc := hcancel N hn j (twists N b t) (fun _ => 1) (twist_mult _ _ _)
    (twist_one _ _ _) (fun i => (twist_mult _ _ _).1) (by simp)
  let X := ((polyScale P * N : ℕ) : ℝ)
  change ‖corr P N (twists N b t) (fun _ => 1)‖ ≤
    ((polyBox P N).card : ℝ) * A *
      Real.exp (-d * (pretDist X (X^2) (twists N b t j))^(1/(1:ℝ))) at hcanc
  rw [div_one, Real.rpow_one, mul_assoc] at hcanc
  exact hcanc.trans (mul_le_mul_of_nonneg_left
    (hs (t j) h1 h2 _ (twist_mult _ _ (b j)).1 (twist_prime _ _ _)) (Nat.cast_nonneg _))

theorem outer_of_slots (h : Family P)
    (hs : ∀ j : Fin (k+1), ∀ c : ℝ, 0 < c → ∀ᶠ N : ℕ in atTop, SlotSaving P j c N) :
    ∀ᶠ N : ℕ in atTop, ∀ (b : Fin (k+1) → Bool) (t : Fin (k+1) → ℝ),
    t ∈ cube k (radius (L N)) → t ∉ cube k (window k (L N)) →
    ‖phi (polyValid P N) (counts P b) (L N) t‖ ≤ farErr k (L N) := by
  obtain ⟨c,hc,hv⟩ := valid_density h
  have hall : ∀ᶠ N : ℕ in atTop, ∀ j, SlotSaving P j c N := by
    apply eventually_all.mpr
    intro j
    exact hs j c hc
  filter_upwards [hall, hv, L_grows.eventually_gt_atTop 0] with N hn hd hl b t ht ho
  have hj : ∃ j, window k (L N) < |t j| := by
    by_contra! ha
    exact ho (fun j _ => abs_le.mp (ha j))
  obtain ⟨j,hj⟩ := hj
  have hvp : (0 : ℝ) < (polyValid P N).card := by exact_mod_cast Finset.card_pos.mpr hd.2
  rw [phi_norm, div_le_iff₀ hvp]
  refine (hn j b t hj (abs_le.mpr (ht j (Set.mem_univ j)))).trans ?_
  rw [← mul_assoc, mul_comm _ c, mul_comm (farErr _ _)]
  exact mul_le_mul_of_nonneg_right hd.1 (by unfold farErr; positivity)

theorem outer (input : L1Statement) (short : ShortPhase) (h : Family P)
    (hclass : FullDegree P ∨ DistinctDegCond P) :
    ∀ᶠ N : ℕ in atTop, ∀ (b : Fin (k+1) → Bool) (t : Fin (k+1) → ℝ),
    t ∈ cube k (radius (L N)) → t ∉ cube k (window k (L N)) →
    ‖phi (polyValid P N) (counts P b) (L N) t‖ ≤ farErr k (L N) := by
  apply outer_of_slots h
  intro j c hc
  by_cases hg : DistinctDegCond P
  · exact distinct_slot input h hg j hc
  · exact full_slot short h (hclass.resolve_right hg) hg j hc

namespace PhaseTwo
open Finset
def shifts : Fin (1+1) → Polynomial ℤ := ![0, Polynomial.X]

lemma shifts_family : Family shifts := by
  refine ⟨le_rfl, rfl, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [shifts, Ne.symm (Polynomial.X_ne_zero (R := ℤ))] at h ⊢
  · intro i
    fin_cases i <;> simp [shifts]

lemma shifts_distinct : DistinctDegCond shifts := by
  refine ⟨0, fun i j hi hj hij => ?_⟩
  omega

lemma exp_norm (x : ℝ) : ‖eC x‖ = 1 := by
  rw [eC, show 2 * (Real.pi : ℂ) * Complex.I * x =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

def slots (f : ℕ → ℂ) (a : ℝ) : Fin (1+1) → ℕ → ℂ := ![f, fun n => eC (a * n)]

set_option maxHeartbeats 600000 in
lemma lift (H : ℕ) (f : ℕ → ℂ) (a : ℝ) :
    corr shifts H (slots f a) (fun y => eC (-(a * y))) =
      (height shifts H : ℂ) * ∑ n ∈ Icc 1 H, f n * eC (a*n) := by
  have hv : polyValid shifts H = polyBox shifts H := by
    apply filter_true_of_mem
    intro z hz i
    have hz₁ := (mem_Icc.mp (mem_product.mp hz).1).1
    fin_cases i <;> simp [polyVal, shifts] <;> omega
  rw [corr, hv, polyBox, sum_product, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have h (y : ℕ) : eC (-(a * y)) * (∏ i, slots f a i (polyVal shifts (n,y) i).toNat)
      = f n * eC (a*n) := by
    rw [Fin.prod_univ_two]
    simp only [slots, shifts, polyVal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Polynomial.eval_zero, Polynomial.eval_X, add_zero, Int.toNat_natCast,
      ← Nat.cast_add, eC]
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [h]
  simp [height]

set_option maxHeartbeats 800000 in
lemma cancelling (P : Fin (1+1) → Polynomial ℤ) (h : Family P) (hg : DistinctDegCond P) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ᶠ H : ℕ in atTop,
      ∀ f : ℕ → ℂ, IsBoundedMult f → f 1 = 1 → ∀ a : ℝ,
      let X := ((polyScale P * H : ℕ) : ℝ)
      ‖corr P H (slots f a) (fun y => eC (-(a*y)))‖ ≤
        (height P H : ℝ) * (H * A * Real.exp (-d * pretDist X (X^2) f)) := by
  have input : L1Statement := Conjectures.Goldbach.Ogp07CancellationDifferent
  obtain ⟨A,d,hA,hd,H₀,hcancel⟩ := input 1 P h.hk h.zero h.inj h.eval hg
  refine ⟨A,d,hA,hd,?_⟩
  filter_upwards [eventually_ge_atTop H₀] with H hH f hf hf1 a X
  have hall : ∀ i n, 0 < n → ‖slots f a i n‖ ≤ 1 := by
    intro i n hn
    fin_cases i
    · exact hf.1 n hn
    · exact (exp_norm _).le
  have hc := hcancel H hH 0 (slots f a) (fun y => eC (-(a*y))) hf hf1 hall
    (fun _ => (exp_norm _).le)
  change ‖corr P H (slots f a) (fun y => eC (-(a*y)))‖ ≤
    ((polyBox P H).card : ℝ) * A * Real.exp (-d * (pretDist X (X^2) f)^(1/(1:ℝ))) at hc
  have hcard : ((polyBox P H).card : ℝ) = (H : ℝ) * (height P H : ℝ) := by
    rw [polyBox, card_product, Nat.card_Icc, Nat.card_Icc]
    simp [height]
  rw [div_one, Real.rpow_one, hcard,
    mul_comm (H : ℝ), mul_assoc, mul_assoc, ← mul_assoc (H : ℝ)] at hc
  exact hc

theorem linear :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ᶠ H : ℕ in atTop,
      ∀ f : ℕ → ℂ, IsBoundedMult f → f 1 = 1 → ∀ a : ℝ,
      let X := ((polyScale shifts * H : ℕ) : ℝ)
      ‖∑ n ∈ Icc 1 H, f n * eC (a*n)‖ ≤ H * A * Real.exp (-d * pretDist X (X^2) f) := by
  obtain ⟨A,d,hA,hd,hcancel⟩ := cancelling shifts shifts_family shifts_distinct
  refine ⟨A,d,hA,hd,?_⟩
  filter_upwards [hcancel, eventually_ge_atTop 1] with H hH h1 f hf hf1 a X
  have hY : 0 < (height shifts H : ℝ) := by
    apply Nat.cast_pos.mpr
    exact Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast h1) (by positivity))
  have hc := hH f hf hf1 a
  rw [lift, norm_mul, Complex.norm_natCast] at hc
  exact le_of_mul_le_mul_left hc hY

end PhaseTwo

theorem phase_budget (k : ℕ) (C : ℝ) {c A d r : ℝ}
    (hc : 0 < c) (hA : 0 < A) (hd : 0 < d) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℝ, window k (L N) / 256 ≤ m →
      A * Real.exp (-d * m ^ r) < Real.exp (-(C * cost k c N)) := by
  filter_upwards [L_grows.eventually_gt_atTop 0,
    log_power_budget (C * ((k : ℝ) + 2)) (Real.log A - C * Real.log c)
      (by positivity : 0 < d / (256 : ℝ) ^ r)
      (by positivity : 0 < (1 / (48 * ((k : ℝ) + 4))) * r)] with N hl hb m hm
  have hpow := Real.rpow_le_rpow (by unfold window; positivity) hm hr.le
  rw [window, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hl.le] at hpow
  rw [← Real.log_lt_log_iff (by positivity) (Real.exp_pos _),
    Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, neg_cost k N hc hl]
  rw [div_mul_eq_mul_div, mul_div_assoc] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left hpow hd.le]

namespace PhaseAP
open Conjectures.Goldbach.Ogp07

def Witness (M : ℕ) (f : ℕ → ℂ) (t : ℝ) : Prop :=
  Real.log (Real.log M) ≤ t ∨
  (∃ α : ℝ, (M : ℝ) * Real.exp (-t) ≤
    ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α*n)‖) ∨
  ∃ a b q c : ℕ, 1 ≤ a ∧ b ≤ M ∧ 1 ≤ q ∧
    (M : ℝ) * Real.exp (-t) ≤
      ‖∑ n ∈ (Finset.Icc a b).filter (fun n => n % q = c % q), f n‖

private lemma ap_decay_gap {x t : ℝ} (hx : 1 < x) (ht : 1 ≤ t)
    (hlarge : 4 * t < Real.log (Real.log x)) :
    3 * x * Real.exp (-9 * t) ^ (2/3 : ℝ) + 2 < x * Real.exp (-t) := by
  have hx0 : 0 < x := by linarith
  have hsize : 4 < x * Real.exp (-t) := by
    have hlog := Real.log_le_sub_one_of_pos (Real.log_pos hx)
    calc
      4 < Real.log x + -t + 1 := by linarith
      _ ≤ Real.exp (Real.log x + -t) := Real.add_one_le_exp _
      _ = x * Real.exp (-t) := by rw [Real.exp_add, Real.exp_log hx0]
  have hexp : 6 * Real.exp (-6 * t) ≤ Real.exp (-t) := by
    have h5 : 6 ≤ Real.exp (5 * t) :=
      (show 6 ≤ 5 * t + 1 by linarith).trans (Real.add_one_le_exp _)
    calc
      _ ≤ Real.exp (5 * t) * Real.exp (-6 * t) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, show 5 * t + -6 * t = -t by ring]
  rw [← Real.exp_mul, show -9 * t * (2/3 : ℝ) = -6 * t by ring]
  linarith only [hsize, mul_le_mul_of_nonneg_left hexp hx0.le]

lemma power_budget (k : ℕ) (C : ℝ) {c d E : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hE : 0 < E) :
    ∀ᶠ N : ℕ in atTop, 0 < C * cost k c N →
      (C * cost k c N)^E < d * (window k (L N) / 256) := by
  filter_upwards [phase_budget k C hc one_pos (Real.rpow_pos_of_pos hd E⁻¹)
    (inv_pos.mpr hE), L_grows.eventually_gt_atTop 0] with N hb hl ht
  have h := hb _ le_rfl
  have hw : 0 ≤ window k (L N) / 256 := by unfold window; positivity
  rw [one_mul, Real.exp_lt_exp, neg_mul, neg_lt_neg_iff,
    ← Real.mul_rpow hd.le hw] at h
  have hp := Real.rpow_lt_rpow ht.le h hE
  rwa [Real.rpow_inv_rpow (mul_nonneg hd.le hw) hE.ne'] at hp

lemma no_witness {H : ℕ} {f : ℕ → ℂ} (hf : IsBoundedMult f) (hH : 1 < (H : ℝ))
    {t : ℝ} (ht : 1 ≤ t) (hl : 4*t < L H)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 H, f n * eC (α*n)‖ ≤ Real.exp (-9*t) * H) :
    ¬ Witness H f t := by
  rintro (h | ⟨α,ha⟩ | ⟨a,b,q,r,ha,hb,hq,hw⟩)
  · change L H ≤ t at h
    linarith
  · have hlt := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
      (show -9*t < -t by linarith)) (show 0 < (H:ℝ) by linarith)
    rw [mul_comm (H:ℝ)] at ha
    exact hlt.not_ge (ha.trans (hF α))
  have hn : 1 ≤ H := by exact_mod_cast hH.le
  have hap := PeluseExt.ap_nat_interval_fourier_le_of_global_fourier (c := r)
    hn ha hb hq (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) 0
    (fun n h => hf.1 n (Finset.mem_Icc.mp h).1) hF
  simp only [zero_mul, PeluseExt.eC_zero, mul_one] at hap
  exact (ap_decay_gap hH ht hl).not_ge (hw.trans hap)

set_option maxHeartbeats 800000 in
theorem exclude_progressions (k : ℕ) {c C A E : ℝ} (hc : 0 < c) (hC : 1 ≤ C)
    (hA : 1 ≤ A) (hE : 0 < E) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, N ≤ H →
    ∀ u : ℝ, window k (L N) < |u| → |u| ≤ radius (L N) → ∀ b : Bool,
    ¬ Witness H (twist (L N) u b) ((A * (C * cost k c N))^E) := by
  obtain ⟨B,d,hB,hd,hlin⟩ := PhaseTwo.linear
  obtain ⟨H₀,hlinear⟩ := eventually_atTop.mp hlin
  filter_upwards [phase_distance k, cost_small (fun _ : Fin (k+1) => 0) hc hC,
    power_budget k (A*C) hc (by norm_num : (0:ℝ) < 1/4) hE,
    power_budget k (A*C) hc (by positivity : 0 < d/(B + 9)) hE,
    L_grows.eventually_ge_atTop 1, eventually_ge_atTop H₀, eventually_gt_atTop 1]
    with N hp hcost ht₁ ht₂ hl hn hn' H hNH u hu hu' b
  have hcost' : 1 ≤ cost k c N := hcost.1
  let t := (A * (C * cost k c N))^E
  have ht₀ := one_le_mul_of_one_le_of_one_le hA (one_le_mul_of_one_le_of_one_le hC hcost')
  have ht : 1 ≤ t := Real.one_le_rpow ht₀ hE.le
  rw [← mul_assoc] at ht₀
  specialize ht₁ (zero_lt_one.trans_le ht₀)
  specialize ht₂ (zero_lt_one.trans_le ht₀)
  rw [mul_assoc] at ht₁ ht₂
  have hH : 1 < (H : ℝ) := by exact_mod_cast hn'.trans_le hNH
  have hlH : L N ≤ L H := by
    have hn1 : (1 : ℝ) < N := by exact_mod_cast hn'
    exact Real.log_le_log (Real.log_pos hn1)
      (Real.log_le_log (by linarith : 0 < (N : ℝ)) (Nat.cast_le.mpr hNH))
  have hw : window k (L N) ≤ L N := by
    apply Real.rpow_le_self_of_one_le hl
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlt : 4*t < L H := by unfold t; linarith only [ht₁, hw, hl, hlH]
  refine no_witness (twist_mult _ _ _) hH ht hlt ?_
  intro α
  let X := ((polyScale PhaseTwo.shifts * H : ℕ) : ℝ)
  let f := twist (L N) u b
  have hX : (N : ℝ) ≤ X := Nat.cast_le.mpr (by have := scale_ge PhaseTwo.shifts H; omega)
  have hm := hp X hX u hu hu' f (twist_mult _ _ _).1 (twist_prime _ _ _)
  have hbound : B * Real.exp (-d * pretDist X (X^2) f) ≤ Real.exp (-9*t) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_mul hB.ne'
      (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at ht₂
    change t * (B + 9) < _ at ht₂
    linarith only [ht₂, mul_le_mul_of_nonneg_left hm hd.le,
      le_mul_of_one_le_right hB.le ht, Real.log_le_sub_one_of_pos hB]
  refine (hlinear H (hn.trans hNH) f (twist_mult _ _ _) (twist_one _ _ _) α).trans ?_
  rw [mul_assoc, mul_comm (Real.exp (-9*t))]
  exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)

end PhaseAP

end
end OgpLaw

namespace OgpLaw
open Filter Finset
open Conjectures.Goldbach.Ogp07.Common
open scoped Classical

lemma progression_witness {H : ℕ} {f : ℕ → ℂ} {t : ℝ}
    (h : OGPWindow.LargeAP H f (Real.exp t)) : PhaseAP.Witness H f t := by
  obtain ⟨u,d,k,hu,hd,hk,hend,hlarge⟩ := h
  refine Or.inr (Or.inr ⟨u,u+(k-1)*d,d,u,hu,hend,hd,?_⟩)
  have he : (∑ i ∈ range k, f (u+i*d)) =
      ∑ n ∈ (Icc u (u+(k-1)*d)).filter (fun n => n % d = u % d), f n := by
    refine sum_bij (fun i _ => u+i*d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      have hi' : i ≤ k-1 := by have := mem_range.mp hi; omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_right _ _,
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _⟩, by simp [Nat.add_mul_mod_self_right]⟩
    · intro i _ j _ heq
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq)
    · intro n hn
      obtain ⟨hnu,hmod⟩ := mem_filter.mp hn
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hnu
      obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hlo).mp hmod.symm
      have hn' : u+i*d = n := by rw [Nat.mul_comm i]; omega
      rw [← hn'] at hhi
      have hi' := Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left hhi) hd
      exact ⟨i,mem_range.mpr (by omega),hn'⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, ← he]
  exact hlarge

/-- Detection is sufficient since a progression with large mean would
    contradict the uniform cancellation for the linear family. -/
theorem short_phase : ShortPhase := by
  intro k s hs K c C hc hC
  obtain ⟨D,hD,hdet⟩ := OGPWindow.High.detect s hs
  have hA : 1 ≤ 2*D + 1 := by linarith
  filter_upwards [PhaseAP.exclude_progressions k hc hC hA one_pos,
    cost_small (fun _ : Fin (k+1) => 0) hc hC, eventually_ge_atTop 16]
    with N hno hcost hN H hNH _ u hu hu' b
  let t := C * cost k c N
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hC hcost.1
  refine lt_of_not_ge fun hlarge => hno H hNH u hu hu' b ?_
  have hb : D * OGPWindow.height (Real.exp (-t)) ^ (1:ℝ) ≤
      ((2*D+1) * t) ^ (1:ℝ) := by
    rw [Real.rpow_one, Real.rpow_one, OGPWindow.height, Real.log_exp]
    nlinarith
  rcases hdet H (twist (L N) u b) (hN.trans hNH) (twist_mult _ _ _) (twist_one _ _ _)
      (Real.exp (-t)) (Real.exp_pos _) hlarge with hsmall | hap
  · exact Or.inl (hsmall.trans hb)
  · exact progression_witness (hap.mono (Real.exp_pos _) (Real.exp_le_exp.mpr hb))

end OgpLaw
