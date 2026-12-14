import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Transfer
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.WingSieve
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Quadratic
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.U3Phase

open Finset Filter

namespace BilateralAnchor

/- The predicate selects the frequencies that still need testing on each block. -/
set_option maxHeartbeats 1000000 in
theorem wing_on_frequencies (N L M k j : ℕ) [NeZero L]
    (hu : L ≤ 50 * H N) (hn : 36 * H N + 6 ≤ N) (hh : 1 ≤ H N) (he : Even N)
    (hM : 3 ≤ M) (hD : M^k ≤ N) (hj : 1 ≤ j) (hj' : j ≤ N)
    (C : ℝ) (hc : 0 < C) (hms : WindowMS C) (δ : ℝ) (hδ : 0 < δ)
    (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (W : ℕ → (ℕ → ℝ) → ZMod L → ℝ)
    (hsub : ∀ t f g, W t (fun n => f n - g n) = W t f - W t g)
    (hbound : ∀ (t : ℕ) (r : ZMod L) (f : ℕ → ℝ) (B : ℝ), 0 ≤ B →
      f 0 = 0 → f N = 0 →
      (∀ a b, Icc a b ⊆ outerWindow N L t →
        ‖∑ n ∈ Icc a b, (f n : ℂ) * ZMod.stdAddChar ((n : ZMod L) * (-r))‖ ≤ B) →
      ‖ZMod.dft (fun z => (W t f z : ℂ)) r‖ ≤ B)
    (P : ℕ → ZMod L → Prop)
    (hf : ∀ t r, P t r → Far M k r δ →
      ‖ZMod.dft (fun z => (W t w z : ℂ)) r‖ ≤ F t) :
    ∃ J : ℕ → ℝ, (∀ t, F t ≤ J t) ∧
      (∑ t ∈ range (N / H N + 1), J t) ≤ (∑ t ∈ range (N / H N + 1), F t) +
        overhead N (H N) M (M^k : ℕ) (N / H N + 1 : ℕ) (Real.log N) C j
          (scaleM M) ((M : ℝ)^3 / 2^k) δ ∧
      ∀ t r, P t r →
        ‖ZMod.dft (fun z => ((W t w z -
          W t (roughWeight M) z : ℝ) : ℂ)) r‖ ≤ J t := by
  let D := M^k
  let Q := N / H N + 1
  let g := (M : ℝ)^3 / 2^k
  let e := fun n => |roughWeight M n - truncWeight M k n|
  let A := (D : ℝ) + 65 * H N * δ
  let G := fun t => A * (apCost N L D j t + (D : ℝ) * M + g) +
      65 * H N * g + (∑ n ∈ windows N L t, e n) + D * Real.log D
  have hd : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hd)
  have hA : 0 ≤ A := by unfold A; positivity
  have hG (t) : 0 ≤ G t := by
    have := apCost_nonneg N L D j t
    have hg : 0 ≤ g := by unfold g; positivity
    have he' : 0 ≤ ∑ n ∈ windows N L t, e n := sum_nonneg fun _ _ => abs_nonneg _
    unfold G
    positivity
  let K := (M : ℝ)^k * scaleM M * (2 / δ)
  let J := fun t => F t + G t + K + ∑ n ∈ windows N L t, e n
  have hK : 0 ≤ K := by
    have hp : 0 ≤ scaleM M := zero_le_one.trans (scaleM_bound M hM).1
    unfold K
    positivity
  have hjp (t : ℕ) : 0 ≤ J t := by
    have hf' := hF t
    have hg := hG t
    have hs : 0 ≤ ∑ n ∈ windows N L t, e n := sum_nonneg fun _ _ => abs_nonneg _
    unfold J
    positivity
  refine ⟨J, ?_, ?_, ?_⟩
  · intro t
    have hg' := hG t
    have hs : 0 ≤ ∑ n ∈ windows N L t, e n := sum_nonneg fun _ _ => abs_nonneg _
    unfold J
    linarith only [hg', hK, hs]
  · have hs : (∑ t ∈ range (N / H N + 1), J t) ≤
        (∑ t ∈ range (N / H N + 1), F t) + (∑ t ∈ range (N / H N + 1), G t) +
        ((N / H N + 1 : ℕ) : ℝ) * K + 65 * ∑ n ∈ Icc 0 N, e n := by
      simp only [J, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      exact add_le_add le_rfl (sum_windows N L hu hh e (fun _ => abs_nonneg _))
    have hap := sum_apCost N L D j hu hh (by omega) hD hj hj' C hc hms
    have hw := sum_windows N L hu hh e (fun _ => abs_nonneg _)
    have ht : ∑ n ∈ Icc 0 N, e n ≤ (D : ℝ) * M + 2 * N * g := by
      refine (trunc_closed M k N hM).trans_eq ?_
      unfold D g
      push_cast
      ring
    have hid : ∑ t ∈ range Q, G t =
        A * (∑ t ∈ range Q, apCost N L D j t) +
        (Q : ℝ) * (A * ((D : ℝ) * M + g) + 65 * H N * g + D * Real.log D) +
        ∑ t ∈ range Q, ∑ n ∈ windows N L t, e n := by
      unfold G
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      ring
    refine hs.trans ?_
    unfold overhead
    rw [hid]
    change (∑ t ∈ range Q, F t) + _ + (Q : ℝ) * ((M : ℝ)^k * scaleM M * (2/δ)) +
        65 * ∑ n ∈ Icc 0 N, e n ≤ _
    have hD' : (M : ℝ)^k = D := by unfold D; push_cast; rfl
    rw [hD']
    dsimp only [Q,D,e,A,g] at *
    linarith only [mul_le_mul_of_nonneg_left hap hA, hw, ht]
  · intro t r htr
    let q := roughWeight M
    let d := fun n => q n - truncWeight M k n
    obtain ⟨hz, hN⟩ := zero_ends N M (by omega) he hM
    have hf' := hF t
    have hg' := hG t
    have hs : 0 ≤ ∑ n ∈ windows N L t, e n := sum_nonneg fun _ _ => abs_nonneg _
    by_cases hr : Far M k r δ
    · have hqz : q 0 = 0 := by simpa [w,q] using hz
      have hnp : ¬ N.Prime := fun hp => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp he)
        omega
      have hqN : q N = 0 := by simpa [w,hnp,q] using hN
      have hq : ‖ZMod.dft (fun z => (W t q z : ℂ)) r‖ ≤
          K + ∑ n ∈ windows N L t, e n := by
        apply hbound t r q _ (by positivity) hqz hqN
        intro l b hb
        change ‖arcSum (-r) q l b‖ ≤ _
        have ha : arcSum (-r) q l b = arcSum (-r) (truncWeight M k) l b + arcSum (-r) d l b := by
          unfold d
          rw [arcSum_sub]
          abel
        rw [ha]
        exact (norm_add_le ..).trans (add_le_add
          (far_trunc M k (-r) δ hM hδ ((far_neg ..).mpr hr) l b)
          (arcSum_le (-r) d l b _ (hb.trans subset_union_left)))
      simp only [Complex.ofReal_sub, ← Pi.sub_def, map_sub, Pi.sub_apply]
      refine (norm_sub_le ..).trans ((add_le_add (hf t r htr hr) hq).trans ?_)
      change F t + (K + ∑ n ∈ windows N L t, e n) ≤ J t
      unfold J
      linarith
    · have hsub' := hsub t w (roughWeight M)
      simp only [← Pi.sub_apply, ← hsub']
      apply hbound t r (fun n => w n - roughWeight M n) _ (hjp t) hz hN
      intro l b hb
      change ‖arcSum (-r) (fun n => w n - roughWeight M n) l b‖ ≤ J t
      have hs' := hb.trans (subset_union_left : outerWindow N L t ⊆ windows N L t)
      have heq : arcSum (-r) (fun n => w n - roughWeight M n) l b =
          arcSum (-r) (fun n => w n - truncWeight M k n) l b - arcSum (-r) d l b := by
        simp only [d, q, arcSum_sub]
        abel
      rw [heq]
      have hnear := near_block N L M k j t hM (by omega) hh hu hj (-r) δ hδ
        (fun h => hr ((far_neg ..).mp h)) l b hs'
      change _ ≤ G t at hnear
      exact (norm_sub_le ..).trans (add_le_add
        (hnear.trans (le_trans (le_add_of_nonneg_left hf') (le_add_of_nonneg_right hK)))
        (arcSum_le (-r) d l b _ hs'))

theorem wing_minor_bound (N L M k j : ℕ) [NeZero L]
    (hu : L ≤ 50 * H N) (hn : 36 * H N + 6 ≤ N) (hh : 1 ≤ H N) (he : Even N)
    (hM : 3 ≤ M) (hD : M^k ≤ N) (hj : 1 ≤ j) (hj' : j ≤ N)
    (C : ℝ) (hc : 0 < C) (hms : WindowMS C) (δ : ℝ) (hδ : 0 < δ)
    (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (a : ℕ → ℝ)
    (hf : ∀ u ∈ rows N, a u ≠ 0 → ∀ r : ZMod L, Far M k r δ →
      ‖ZMod.dft (fun z => (wing N L ((N-u)/H N) w z : ℂ)) r‖ ≤ F ((N-u)/H N)) :
    ∃ J : ℕ → ℝ, (∀ t, 0 ≤ J t) ∧
      (∑ t ∈ range (N / H N + 1), J t) ≤ (∑ t ∈ range (N / H N + 1), F t) +
        overhead N (H N) M (M^k : ℕ) (N / H N + 1 : ℕ) (Real.log N) C j
          (scaleM M) ((M : ℝ)^3 / 2^k) δ ∧
      ∀ u ∈ rows N, a u ≠ 0 → ∀ r : ZMod L,
        ‖ZMod.dft (fun z => ((wing N L ((N-u)/H N) w z -
          wing N L ((N-u)/H N) (roughWeight M) z : ℝ) : ℂ)) r‖ ≤ J ((N-u)/H N) := by
  let P (t : ℕ) (_ : ZMod L) := ∃ u ∈ rows N, a u ≠ 0 ∧ (N-u)/H N = t
  obtain ⟨J, hJ, hsum, hfreq⟩ := wing_on_frequencies N L M k j hu hn hh he hM hD hj hj'
    C hc hms δ hδ F hF (fun t f => wing N L t f) (fun _ _ _ => rfl)
    (fun t => wing_sum_bound N L t) P (by
      rintro t r ⟨u, hu', ha, rfl⟩ hfar
      exact hf u hu' ha r hfar)
  exact ⟨J, fun t => (hF t).trans (hJ t), hsum, fun u h ha r =>
    hfreq _ r ⟨u, h, ha, rfl⟩⟩

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

private theorem wing_row_card (N : ℕ) (h : 36 * H N + 6 ≤ N) :
    ((rows N).card : ℝ) ≤ N := by
  exact_mod_cast (show (rows N).card ≤ N by rw [rows, Nat.card_Icc]; omega)

private theorem wing_box_error (N : ℕ) (h : 36 * H N + 6 ≤ N) (f g a b : ℕ → ℝ)
    (B : ℝ) (ha : ∀ x ≤ N, |a x| ≤ B) (hb : ∀ x ≤ N, |b x| ≤ B) :
    |boxSum N f a b b - boxSum N g a b b| ≤
      (N : ℝ) * ((∑ v ∈ Ioc (H N) (2 * H N), |f v - g v|) * B^3) := by
  have hB := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  unfold boxSum
  simp only [← sum_sub_distrib, ← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (wing_row_card N h)
    (by positivity : 0 ≤ (∑ v ∈ Ioc (H N) (2 * H N), |f v - g v|) * B^3))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u hu => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  obtain ⟨_,hv'⟩ := mem_Ioc.mp hv
  simp only [abs_mul]
  calc
    _ ≤ |f v - g v| * B * B * B :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (ha u (by omega)) (abs_nonneg _))
        (hb (N-u-6*v) (by omega)) (abs_nonneg _) (by positivity))
        (hb (N-u+6*v) (by omega)) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem dominated_box (N : ℕ) (a : ℕ → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ w x) :
    boxSum N w a w w ≤ total N := by
  rw [total_eq]
  unfold boxSum
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha u).2 (w_nonneg v))
      (w_nonneg (N-u-6*v))) (w_nonneg (N-u+6*v))
  simpa only [mul_comm (w v) (w u)] using h

theorem wing_pass (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let k := 8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊
      let g := roughWeight (expCut N)
      let f := truncWeight (expCut N) k
      ∀ (a b : ℕ → ℝ), (∀ x ≤ N, |a x| ≤ Real.log N) → (∀ x ≤ N, |b x| ≤ Real.log N) →
        |boxSum N w a b b - boxSum N g a b b| ≤ ε * (N : ℝ) * H N ∧
        |boxSum N g a b b - boxSum N f a b b| ≤ ε * (N : ℝ) * H N := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [quadratic_estimate, wing_trunc, eventually_height,
    ht.eventually_ge_atTop (4096 / ε ^ 8), ht.eventually_ge_atTop (1 / ε)]
    with N hq htr hh h1 h2
  let X := Real.log N
  let k := 8 * ⌊X ^ (1/10 : ℝ)⌋₊
  let f := truncWeight (expCut N) k
  let g := roughWeight (expCut N)
  have hX : 0 < X := lt_of_lt_of_le (by positivity) h2
  dsimp only
  intro a b ha hb
  constructor
  · rw [show boxSum N w a b b - boxSum N g a b b =
        boxSum N (fun v => w v - g v) a b b by simp only [boxSum, sub_mul, sum_sub_distrib]]
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
    refine (boxSum_step N hh.1 _ a b b _ ha hb hb).trans ?_
    let C := cube8 (onBand (H N) (N+1) (fun v => w v - g v))
    have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h1' : 4096 ≤ X * ε ^ 8 := (div_le_iff₀ (by positivity)).mp h1
    calc
      _ ≤ X * ε ^ 8 * (N : ℝ)^8 * (H N : ℝ)^4 * X^24 * C := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1' (by positivity))
            (by positivity)) (by positivity)) hC
      _ = (ε^8 * (N : ℝ)^8 * (H N : ℝ)^4) * (X^25 * C) := by ring
      _ ≤ (ε^8 * (N : ℝ)^8 * (H N : ℝ)^4) * (H N : ℝ)^4 :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by ring
  · refine (wing_box_error N hh.1 g f a b _ ha hb).trans ?_
    let D := ∑ v ∈ Ioc (H N) (2*H N), |g v - f v|
    have hd : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
    have hx : 1 ≤ X * ε := (div_le_iff₀ he).mp h2
    calc
      _ = 1 * ((N : ℝ) * (D * X^3)) := by rw [one_mul]
      _ ≤ X * ε * ((N : ℝ) * (D * X^3)) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      _ = ε * (N : ℝ) * (X^4 * D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htr (by positivity)

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem two_wing_compare {L : ℕ} [Fact L.Prime] (hL : 3 < L)
    (f a b c : ZMod L → ℝ) (A B : ℝ)
    (hd : ∀ r, ‖ZMod.dft (fun z => ((b z - c z : ℝ) : ℂ)) r‖ ≤ A)
    (ha : ∀ x, |a x| ≤ B) (hb : ∀ x, |b x| ≤ B) (hc : ∀ x, |c x| ≤ B) :
    |tri f a b b - tri f a c c| ≤ 2 * kernelMass f * A * L * B ^ 2 := by
  have he : tri f a b b - tri f a c c = tri f a (b - c) b + tri f a c (b - c) := by
    simp only [tri, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
    simp only [Pi.sub_apply]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (kernel_bound_b hL f a (b - c) b A B hd ha hb)
    (kernel_bound_c hL f a c (b - c) A B hd ha hc)).trans_eq ?_
  ring

private theorem center_row_of_ne {N L t : ℕ} [NeZero L] (hh : 1 ≤ H N)
    (a : ℕ → ℝ) (z : ZMod L) (hz : center N L t a z ≠ 0) :
    ∃ u ∈ rows N, a u ≠ 0 ∧ (N - u) / H N = t := by
  unfold center at hz
  split at hz
  next h =>
    obtain ⟨hl, hr, hmax, hrow⟩ := h
    refine ⟨_, hrow, hz, ?_⟩
    have he : t * H N + z.val - 12 * H N = H N * t + (z.val - 12 * H N) := by
      rw [Nat.mul_comm (H N) t]
      omega
    rw [Nat.sub_sub_self hmax, he, Nat.mul_add_div hh,
      Nat.div_eq_of_lt (by omega : z.val - 12 * H N < H N), add_zero]
  next => exact (hz rfl).elim

/-- Compare only the two translated factors. The central weight may vanish on
whole blocks, in which case no Fourier estimate on these blocks is needed. -/
theorem wing_compare (N L M : ℕ) [Fact L.Prime] (hL : 25 * H N < L)
    (hn : 36 * H N + 6 ≤ N) (hh : 1 ≤ H N)
    (a f : ℕ → ℝ) (ha : ∀ u ≤ N, |a u| ≤ Real.log N) (hm : 3 ≤ M)
    (hcap : cap N M = Real.log N) (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hgood : ∀ u ∈ rows N, a u ≠ 0 → ∀ r : ZMod L,
      ‖ZMod.dft (fun z => ((wing N L ((N-u) / H N) w z -
        wing N L ((N-u) / H N) (roughWeight M) z : ℝ) : ℂ)) r‖ ≤ F ((N-u) / H N)) :
    |boxSum N f a w w - boxSum N f a (roughWeight M) (roughWeight M)| ≤
      2 * kernelMass (onBand (H N) L f) *
        (∑ t ∈ range (N / H N + 1), F t) * L * (Real.log N)^2 := by
  have hlog := Real.log_natCast_nonneg N
  have hscale : scaleM M ≤ Real.log N := (le_max_right _ _).trans hcap.le
  have hc (t : ℕ) (z : ZMod L) : |center N L t a z| ≤ Real.log N := by
    unfold center
    split
    next => exact ha _ (Nat.sub_le _ _)
    next => rwa [abs_zero]
  have hw (t : ℕ) (z : ZMod L) : |wing N L t w z| ≤ Real.log N := by
    unfold wing
    rw [abs_of_nonneg (w_nonneg _)]
    unfold w
    split
    next hp => exact Real.log_le_log (by exact_mod_cast hp.pos) (Nat.cast_le.mpr (min_le_left _ _))
    next => exact hlog
  have hr (t : ℕ) (z : ZMod L) : |wing N L t (roughWeight M) z| ≤ Real.log N := by
    unfold wing
    rw [abs_of_nonneg (roughWeight_nonneg hm _)]
    unfold roughWeight
    split
    next => exact hscale
    next => exact hlog
  rw [boxSum_eq N L hL hn hh, boxSum_eq N L hL hn hh, ← sum_sub_distrib,
    mul_sum, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  by_cases hex : ∃ z, center N L t a z ≠ 0
  · obtain ⟨z, hz⟩ := hex
    obtain ⟨u, hu, hne, hut⟩ := center_row_of_ne hh a z hz
    have hd := hgood u hu hne
    rw [hut] at hd
    exact two_wing_compare (show 3 < L by omega) (onBand (H N) L f) (center N L t a)
      (wing N L t w) (wing N L t (roughWeight M)) (F t) (Real.log N) hd (hc t) (hw t) (hr t)
  · push Not at hex
    simp only [tri, hex, mul_zero, zero_mul, sum_const_zero, sub_self, abs_zero]
    have hk := kernelMass_nonneg (onBand (H N) L f)
    have ht := hF t
    positivity

end BilateralAnchor

open Filter Finset

namespace BilateralAnchor

/-- The stronger bound for the exponential cutoff leaves enough room for
an arbitrarily small multiple of the main term. -/
theorem wing_kernel (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (L : ℕ) [Fact L.Prime], 25 * H N < L → L ≤ 50 * H N →
      ∀ J : ℕ → ℝ, (∀ t, 0 ≤ J t) →
        arcBudget N * (∑ t ∈ range (N / H N + 1), J t) ≤ N →
      let k := 8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊
      2 * kernelMass (onBand (H N) L (truncWeight (expCut N) k)) *
        (∑ t ∈ range (N / H N + 1), J t) * L * (Real.log N)^2 ≤
          ε * N * (H N : ℝ) := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp ht
  filter_upwards [eventually_height, expCut_bounds_strong, ht.eventually_ge_atTop 1,
    eventually_ge_atTop 50, hu.eventually_ge_atTop (-2 * Real.log ε)]
    with N hN he hX hn hlarge
  intro L _ hL hL' J hJ hsum
  let R := expCut N
  let k := 8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊
  let Y := (Real.log N)^(1/4 : ℝ)
  let A := ∑ t ∈ range (N / H N + 1), J t
  obtain ⟨hR, _, hc⟩ := he
  change -2 * Real.log ε ≤ Y at hlarge
  change 100000 * ((R : ℝ)^k * R) * (Real.log N)^3 ≤ Real.exp (Y / 10) at hc
  have hY : 0 ≤ Y := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  have hexp : Real.exp (Y / 10) ≤ ε * arcBudget N := by
    calc
      _ ≤ Real.exp (Real.log ε + Y) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log hε]; rfl
  have hA : 0 ≤ A := sum_nonneg fun t _ => hJ t
  have hH : H N ≤ N := by have := hN.1; omega
  have hlog : Real.log L ≤ 2 * Real.log N := by
    have hl : (L : ℝ) ≤ (N : ℝ)^2 := by
      exact_mod_cast (show L ≤ N^2 from hL'.trans (by rw [sq]; exact Nat.mul_le_mul hn hH))
    exact (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos L)) hl).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hK : kernelMass (onBand (H N) L (truncWeight R k)) ≤
      (R : ℝ)^k * R * (6 * Real.log N) :=
    (kernel_trunc R k (H N) L hR (2 + 2 * Real.log L)
      (by have := Real.log_natCast_nonneg L; positivity) (kernel_divisor_sharp _ _ hL)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hle : (L : ℝ) ≤ 50 * (H N : ℝ) := by exact_mod_cast hL'
  have herr : 600 * ((R : ℝ)^k * R) * (Real.log N)^3 ≤ ε * arcBudget N := by
    refine le_trans ?_ (hc.trans hexp)
    gcongr
    norm_num
  change 2 * kernelMass (onBand (H N) L (truncWeight R k)) * A * L * (Real.log N)^2 ≤ _
  calc
    _ ≤ 2 * ((R : ℝ)^k * R * (6 * Real.log N)) * A * (50 * (H N : ℝ)) *
        (Real.log N)^2 := by gcongr
    _ = 600 * ((R : ℝ)^k * R) * (Real.log N)^3 * A * (H N : ℝ) := by ring
    _ ≤ (ε * arcBudget N) * A * (H N : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right herr hA) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc ε (arcBudget N) A]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hε.le) (Nat.cast_nonneg _)

end BilateralAnchor

namespace BilateralAnchor
open Filter Finset

/-- Only a positive proportion of blocks in the middle third are needed.
The prime phase sums in this condition have no reflected factor. -/
def WingEstimate : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∃ (L : ℕ) (_ : Fact L.Prime), 25 * H N < L ∧ L ≤ 50 * H N ∧
      ∃ S ⊆ range (N / H N + 1), c * (N : ℝ) ≤ (S.card : ℝ) * H N ∧
        (∀ t ∈ S, N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) ∧
        ∀ t ∈ S, ∀ r : ZMod L, Far (longCut N) (longDepth N) r (arcRadius N) →
          ‖ZMod.dft (fun z => (wing N L t w z : ℂ)) r‖ ≤ H N / (4 * arcBudget N)

theorem wing_reduction {C : ℝ} (hc : 0 < C) (hms : WindowMS C) (hgood : WingEstimate) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N → c * (N : ℝ) * (H N : ℝ) ≤ total N := by
  obtain ⟨c, hpos, ht⟩ := hgood
  let ε := c / 64
  have hε : 0 < ε := by unfold ε; positivity
  suffices h : ∀ᶠ N : ℕ in atTop, Even N → c / 16 * (N : ℝ) * (H N : ℝ) ≤ total N by
    obtain ⟨n, hn⟩ := eventually_atTop.mp h
    exact ⟨c/16, by positivity, max 4 n, le_max_left .., fun N hN => hn N (by omega)⟩
  filter_upwards [ht, wing_mass hc hms hpos, wing_pass ε hε, wing_kernel ε hε, wing_sizes,
    overhead_small C, scale_bounds, eventually_height, scale_tendsto.eventually_gt_atTop 0,
    cap_longCut scaleM_log, expCut_three]
    with N hg hm hp hk hsize ho hb hh ht' hcap hR
  intro he
  obtain ⟨L, hprime, hL, hu, S, hs, hsc, hrow, hfreq⟩ := hg he
  obtain ⟨a, ha, ha', hmass⟩ := hm he L hL hu S hs hsc hrow
  obtain ⟨-, hj, hj', -, -, -, -, -, -, hd, -, -, -, hcard⟩ := hb
  let M := longCut N
  let R := expCut N
  let B := arcBudget N
  let F := fun _ : ℕ => (H N : ℝ) / (4 * B)
  let A := roughWeight M
  let g := roughWeight R
  let f := truncWeight R (8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊)
  have hB : 0 < B := Real.exp_pos _
  have hF : ∀ t, 0 ≤ F t := fun _ => by unfold F; positivity
  have hM : 3 ≤ M := hsize.1.1
  have hδ : 0 < arcRadius N := div_pos (pow_pos ht' _) (Nat.cast_pos.mpr hh.2.2)
  have hsumF : B * (∑ t ∈ range (N / H N + 1), F t) ≤ (N : ℝ) / 2 := by
    simp only [F, sum_const, card_range, nsmul_eq_mul]
    rw [show B * (((N / H N + 1 : ℕ) : ℝ) * ((H N : ℝ) / (4 * B))) =
        ((N / H N + 1 : ℕ) : ℝ) * (H N : ℝ) / 4 by field_simp]
    linarith only [hcard]
  obtain ⟨J, hJ, hsum, hdf⟩ :=
    wing_minor_bound N L M (longDepth N) (arcWidth N) hu hh.1 hh.2.2 he hM hd hj hj' C hc hms
      (arcRadius N) hδ F hF a (fun u h₁ h₂ => hfreq _ (ha' u h₁ h₂).1)
  have hsumJ : B * (∑ t ∈ range (N / H N + 1), J t) ≤ (N : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hsum hB.le).trans ?_
    rw [mul_add]
    exact (add_le_add hsumF ho).trans_eq (by ring)
  have hw : ∀ x ≤ N, |w x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (w_nonneg _)]
    unfold w
    split
    next h => exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hx)
    next => exact Real.log_natCast_nonneg _
  have hA : ∀ x ≤ N, |A x| ≤ Real.log N := by
    intro x _
    rw [abs_of_nonneg (roughWeight_nonneg hM x)]
    unfold roughWeight
    split
    · exact (le_max_right _ _).trans hcap.le
    · exact Real.log_natCast_nonneg _
  have haX : ∀ x ≤ N, |a x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (ha x).1]
    exact (ha x).2.trans ((le_abs_self _).trans (hw x hx))
  have h₁ := (abs_le.mp (hp a w haX hw).1).1
  have h₂ := (abs_le.mp (hp a w haX hw).2).1
  have h₃ := (abs_le.mp ((wing_compare N L M hL hh.1 hh.2.2 a f haX hM hcap
    J hJ hdf).trans (hk L hL hu J hJ hsumJ))).1
  have h₄ := (abs_le.mp (hp a A haX hA).2).2
  have hmodel : c / 8 * (N : ℝ) * H N ≤ boxSum N g a A A := by
    calc
      _ = c / 4 * (N : ℝ) * ((H N : ℝ) / 2) := by ring
      _ ≤ (∑ u ∈ rows N, a u) * ((H N : ℝ)/2) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ ≤ _ := by
        rw [sum_mul]
        refine sum_le_sum fun u hu' => ?_
        by_cases hzero : a u = 0
        · simp [hzero]
        have hx : 12 * H N ≤ N - u := by
          obtain ⟨-, hr⟩ := mem_Icc.mp hu'
          have := hh.1
          omega
        obtain ⟨-, h2, h3⟩ := ha' u hu' hzero
        have hm' := wing_sieve (N-u) (H N) M R hx h2 h3 hsize.1 hR hsize.2
        refine (mul_le_mul_of_nonneg_left hm' (ha u).1).trans_eq ?_
        rw [mul_sum]
        exact sum_congr rfl fun v _ => by unfold g A; ring
  have hle := dominated_box N a ha
  have hz : 0 ≤ c * (N : ℝ) * H N := by positivity
  dsimp only [g, A, R, M, f, ε] at hmodel h₁ h₂ h₃ h₄
  linarith only [hmodel, h₁, h₂, h₃, h₄, hle, hz]

end BilateralAnchor
