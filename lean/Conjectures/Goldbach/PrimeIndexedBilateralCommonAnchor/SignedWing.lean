import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.AtomCubes
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.MixedSieve

open Finset Filter

namespace BilateralAnchor

-- The row estimate and the support test below adapt those from WingReduction
-- to the case of different weights at the two endpoints.
private theorem mixed_row_card (N : ℕ) (h : 36 * H N + 6 ≤ N) :
    ((rows N).card : ℝ) ≤ N := by
  exact_mod_cast (show (rows N).card ≤ N by rw [rows, Nat.card_Icc]; omega)

private theorem mixed_box_error (N : ℕ) (h : 36 * H N + 6 ≤ N) (f g a b d : ℕ → ℝ)
    (B : ℝ) (ha : ∀ x ≤ N, |a x| ≤ B) (hb : ∀ x ≤ N, |b x| ≤ B)
    (hd : ∀ x ≤ N, |d x| ≤ B) :
    |boxSum N f a b d - boxSum N g a b d| ≤
      (N : ℝ) * ((∑ v ∈ Ioc (H N) (2 * H N), |f v - g v|) * B^3) := by
  have hB := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  unfold boxSum
  simp only [← sum_sub_distrib, ← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mixed_row_card N h)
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
        (hd (N-u+6*v) (by omega)) (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem mixed_cube (N : ℕ) (hn : 36 * H N + 6 ≤ N)
    (ε : ℝ) (he : 0 < ε) (h1 : 4096 / ε^8 ≤ Real.log N)
    (a b d : ℕ → ℝ) (ha : ∀ x ≤ N, |a x| ≤ Real.log N)
    (hb : ∀ x ≤ N, |b x| ≤ Real.log N) (hd : ∀ x ≤ N, |d x| ≤ Real.log N)
    (f g : ℕ → ℝ) (hq : (Real.log N)^25 *
      cube8 (onBand (H N) (N+1) (fun v => f v - g v)) ≤ (H N : ℝ)^4) :
    |boxSum N f a b d - boxSum N g a b d| ≤ ε * (N : ℝ) * H N := by
  let X := Real.log N
  have hX : 0 < X := lt_of_lt_of_le (by positivity) h1
  rw [show boxSum N f a b d - boxSum N g a b d =
      boxSum N (fun v => f v - g v) a b d by simp only [boxSum, sub_mul, sum_sub_distrib]]
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
  refine (boxSum_step N hn _ a b d _ ha hb hd).trans ?_
  let C := cube8 (onBand (H N) (N+1) (fun v => f v - g v))
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h1' : 4096 ≤ X * ε^8 := (div_le_iff₀ (by positivity)).mp h1
  calc
    _ ≤ X * ε^8 * (N : ℝ)^8 * (H N : ℝ)^4 * X^24 * C := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1' (by positivity))
          (by positivity)) (by positivity)) hC
    _ = (ε^8 * (N : ℝ)^8 * (H N : ℝ)^4) * (X^25 * C) := by ring
    _ ≤ (ε^8 * (N : ℝ)^8 * (H N : ℝ)^4) * (H N : ℝ)^4 :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by ring

/-- The step estimates hold with independent weights on the two endpoints. -/
theorem mixed_pass (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let k := 8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊
      let g := roughWeight (expCut N)
      let f := atomSmall (expCut N) k ((Real.log N)^100)
      ∀ (a b d : ℕ → ℝ), (∀ x ≤ N, |a x| ≤ Real.log N) → (∀ x ≤ N, |b x| ≤ Real.log N) →
        (∀ x ≤ N, |d x| ≤ Real.log N) →
        |boxSum N w a b d - boxSum N g a b d| ≤ ε * (N : ℝ) * H N ∧
        |boxSum N g a b d - boxSum N f a b d| ≤ ε * (N : ℝ) * H N := by
  have ht : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [quadratic_estimate, wing_trunc, atom_tail_cube, eventually_height,
    ht.eventually_ge_atTop (4096 / ε ^ 8), ht.eventually_ge_atTop (4096 / (ε/2) ^ 8),
    ht.eventually_ge_atTop (1 / (ε/2))] with N hq htr htail hh h1 h2 h3
  let X := Real.log N
  let k := 8 * ⌊X ^ (1/10 : ℝ)⌋₊
  let g := roughWeight (expCut N)
  let f := atomSmall (expCut N) k (X^100)
  let r := truncWeight (expCut N) k
  have hX : 0 < X := lt_of_lt_of_le (by positivity) h3
  have he' : 0 < ε/2 := by positivity
  dsimp only
  intro a b d ha hb hd
  refine ⟨mixed_cube N hh.1 ε he h1 a b d ha hb hd w g hq, ?_⟩
  have hgr : |boxSum N g a b d - boxSum N r a b d| ≤ ε/2 * (N : ℝ) * H N := by
    refine (mixed_box_error N hh.1 g r a b d _ ha hb hd).trans ?_
    let D := ∑ v ∈ Ioc (H N) (2*H N), |g v - r v|
    have hD : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
    have hx : 1 ≤ X * (ε/2) := (div_le_iff₀ he').mp h3
    calc
      _ = 1 * ((N : ℝ) * (D * X^3)) := by rw [one_mul]
      _ ≤ X * (ε/2) * ((N : ℝ) * (D * X^3)) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      _ = ε/2 * (N : ℝ) * (X^4 * D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htr (by positivity)
  have hrf := mixed_cube N hh.1 (ε/2) he' h2 a b d ha hb hd r f htail
  exact (abs_sub_le _ (boxSum N r a b d) _).trans ((add_le_add hgr hrf).trans_eq (by ring))

private theorem mixed_center_row {N L t : ℕ} [NeZero L] (hh : 1 ≤ H N)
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

/-- Keep the positive translate prime-weighted. Only the negative translate
is tested in Fourier space, and only on blocks with nonzero central weight. -/
theorem mixed_compare (N L : ℕ) [Fact L.Prime] (hL : 25 * H N < L)
    (hn : 36 * H N + 6 ≤ N) (hh : 1 ≤ H N)
    (a f b c : ℕ → ℝ) (ha : ∀ u ≤ N, |a u| ≤ Real.log N)
    (F : ℕ → ℝ) (hF : ∀ t, 0 ≤ F t)
    (hgood : ∀ u ∈ rows N, a u ≠ 0 → ∀ r : ZMod L,
      ‖ZMod.dft (fun z => ((wing N L ((N-u) / H N) b z -
        wing N L ((N-u) / H N) c z : ℝ) : ℂ)) r‖ ≤ F ((N-u) / H N)) :
    |boxSum N f a b w - boxSum N f a c w| ≤
      2 * kernelMass (onBand (H N) L f) *
        (∑ t ∈ range (N / H N + 1), F t) * L * (Real.log N)^2 := by
  have hlog := Real.log_natCast_nonneg N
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
  rw [boxSum_eq N L hL hn hh, boxSum_eq N L hL hn hh, ← sum_sub_distrib,
    mul_sum, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  have hk := kernelMass_nonneg (onBand (H N) L f)
  have ht := hF t
  by_cases hex : ∃ z, center N L t a z ≠ 0
  · obtain ⟨z, hz⟩ := hex
    obtain ⟨u, hu, hne, hut⟩ := mixed_center_row hh a z hz
    have hd := hgood u hu hne
    rw [hut] at hd
    simp only [tri, ← sum_sub_distrib, ← sub_mul, ← mul_sub]
    refine (kernel_bound_b (by omega : 3 < L) (onBand (H N) L f) (center N L t a)
      (wing N L t b - wing N L t c) (wing N L t w) (F t) (Real.log N)
      hd (hc t) (hw t)).trans ?_
    gcongr
    linarith
  · push Not at hex
    simp only [tri, hex, mul_zero, zero_mul, sum_const_zero, sub_self, abs_zero]
    positivity

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

/-- Only a lower bound for primes is needed on the left. Its values may be
negative, and the fixed density parameter may be arbitrarily small. -/
def SignedWing : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∃ (L : ℕ) (_ : Fact L.Prime), 25 * H N < L ∧ L ≤ 50 * H N ∧
      ∃ S ⊆ range (N / H N + 1), c * (N : ℝ) ≤ (S.card : ℝ) * H N ∧
        (∀ t ∈ S, N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) ∧
        ∃ b : ℕ → ℝ, (∀ x ≤ N, -Real.log N ≤ b x ∧ b x ≤ w x) ∧
          ∀ t ∈ S, ∀ r : ZMod L,
            ‖ZMod.dft (fun z => ((wing N L t b z -
              wing N L t (fun n => δ * roughWeight (expCut N) n) z : ℝ) : ℂ)) r‖ ≤
                (H N : ℝ) / (4 * (Real.log N)^206)

private theorem use_signed_weight (N : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ w x) (hb : ∀ x ≤ N, -Real.log N ≤ b x ∧ b x ≤ w x) :
    boxSum N w a b w ≤ total N := by
  refine le_trans ?_ (dominated_box N a ha)
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb _ ((Nat.sub_le _ _).trans (Nat.sub_le _ _))).2
      (mul_nonneg (w_nonneg _) (ha u).1)) (w_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem signed_reduction {C : ℝ} (hc : 0 < C) (hms : WindowMS C) (hgood : SignedWing) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N → c * (N : ℝ) * (H N : ℝ) ≤ total N := by
  obtain ⟨c, δ, hpos, hd, hd', ht⟩ := hgood
  let ε := δ * c / 512
  have hε : 0 < ε := by unfold ε; positivity
  suffices h : ∀ᶠ N : ℕ in atTop, Even N → ε * (N : ℝ) * (H N : ℝ) ≤ total N by
    obtain ⟨n,hn⟩ := eventually_atTop.mp h
    exact ⟨ε,hε,max 4 n,le_max_left ..,fun N hN => hn N (by omega)⟩
  filter_upwards [ht, wing_mass hc hms hpos, mixed_pass ε hε, atom_wing_kernel ε hε,
    mixed_lower hc hms hpos, cap_expCut, expCut_three, scale_bounds, eventually_height]
    with N hg hm hp hk hmixed hcap hR hs hh
  intro he
  obtain ⟨L, hprime, hl, hu, S, hs', hcard, hr, b, hb, hfreq⟩ := hg he
  obtain ⟨a,ha,ha',hmass⟩ := hm he L hl hu S hs' hcard hr
  obtain ⟨_,_,_,hX,_,_,_,_,_,_,_,_,_,hq⟩ := hs
  let R := expCut N
  let g := roughWeight R
  let m := fun x => δ * g x
  let f := atomSmall R (8 * ⌊(Real.log N)^(1/10 : ℝ)⌋₊) ((Real.log N)^100)
  let B := (Real.log N)^206
  let F := fun _ : ℕ => (H N : ℝ) / (4 * B)
  have hB : 0 < B := pow_pos (zero_lt_one.trans_le hX) 206
  have hF : ∀ t, 0 ≤ F t := fun _ => by unfold F; positivity
  have hsum : B * (∑ t ∈ range (N / H N + 1), F t) ≤ (N : ℝ) := by
    simp only [F, sum_const, card_range, nsmul_eq_mul]
    rw [show B * (((N / H N + 1 : ℕ) : ℝ) * ((H N : ℝ) / (4 * B))) =
        ((N / H N + 1 : ℕ) : ℝ) * (H N : ℝ) / 4 by field_simp]
    linarith only [hq,Nat.cast_nonneg (α := ℝ) N]
  have hw : ∀ x ≤ N, |w x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (w_nonneg _)]
    unfold w
    split
    next h => exact Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast hx)
    next => exact Real.log_natCast_nonneg _
  have hb' : ∀ x ≤ N, |b x| ≤ Real.log N := fun x hx =>
    abs_le.mpr ⟨(hb x hx).1, (hb x hx).2.trans ((le_abs_self _).trans (hw x hx))⟩
  have haX : ∀ x ≤ N, |a x| ≤ Real.log N := by
    intro x hx
    rw [abs_of_nonneg (ha x).1]
    exact (ha x).2.trans ((le_abs_self _).trans (hw x hx))
  have hm' : ∀ x ≤ N, |m x| ≤ Real.log N := by
    intro x _
    have hz : 0 ≤ g x := roughWeight_nonneg hR x
    rw [abs_of_nonneg (mul_nonneg hd.le hz)]
    refine (mul_le_of_le_one_left hz hd').trans ?_
    unfold g roughWeight
    split
    · exact (le_max_right _ _).trans hcap.le
    · exact Real.log_natCast_nonneg _
  have h₁ := (abs_le.mp (hp a b w haX hb' hw).1).1
  have h₂ := (abs_le.mp (hp a b w haX hb' hw).2).1
  have h₃ := (abs_le.mp ((mixed_compare N L hl hh.1 hh.2.2 a f b m haX F hF
    (fun u hu' hne => hfreq _ (ha' u hu' hne).1)).trans (hk L hl hu F hF hsum))).1
  have h₄ := (abs_le.mp (hp a m w haX hm' hw).2).2
  have hm0 : δ * (c/64 * (N:ℝ) * H N) ≤ boxSum N g a m w := by
    refine (mul_le_mul_of_nonneg_left (hmixed L hl hu a
      (fun u h => ⟨(ha u).1, (le_abs_self _).trans (haX u h)⟩)
      (fun u h hne => (ha' u h hne).2) hmass) hd.le).trans_eq ?_
    unfold boxSum
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by unfold m g R; ring
  have hle := use_signed_weight N a b ha hb
  have hz : 0 ≤ ε * (N:ℝ) * H N := by positivity
  dsimp only [g, R, f, ε] at hm0 h₁ h₂ h₃ h₄ hz ⊢
  linarith only [hm0,h₁,h₂,h₃,h₄,hle,hz]

end BilateralAnchor
