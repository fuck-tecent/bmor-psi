import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
Positive definiteness of limiting vertical Dirichlet series.
Each term contributes a nonnegative multiple of a rank-one quadratic form.
The finitely many terms preceding eventual nonnegativity disappear after multiplication
by the distance to the boundary.
-/

noncomputable section
open Filter Set
open scoped Topology

namespace CesOsc.DirPositive

theorem positive_limit {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ᶠ x in l, Positive (f x))
    (ht : ∀ u, Tendsto (fun x => f x u) l (𝓝 (g u))) : Positive g := by
  intro B z
  have h : Tendsto (fun x => ∑ i ∈ B, ∑ j ∈ B, z i * star (z j) * f x (i - j)) l
      (𝓝 (∑ i ∈ B, ∑ j ∈ B, z i * star (z j) * g (i - j))) :=
    tendsto_finsetSum B fun i _ => tendsto_finsetSum B fun j _ =>
      tendsto_const_nhds.mul (ht (i - j))
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h)
  filter_upwards [hf] with x hx using hx B z

theorem positive_sum {α : Type*} (B : Finset α) {f : α → ℝ → ℂ}
    (hf : ∀ n ∈ B, Positive (f n)) : Positive (fun u => ∑ n ∈ B, f n u) := by
  intro S z
  simp only [Finset.mul_sum]
  rw [show (∑ i ∈ S, ∑ j ∈ S, ∑ n ∈ B, z i * star (z j) * f n (i - j)) =
      ∑ n ∈ B, ∑ i ∈ S, ∑ j ∈ S, z i * star (z j) * f n (i - j) by
        rw [Finset.sum_comm (s := B)]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun n hn => hf n hn S z

theorem positive_tsum {f : ℕ → ℝ → ℂ} (hf : ∀ n, Positive (f n))
    (hs : ∀ u, Summable fun n => f n u) : Positive (fun u => ∑' n, f n u) := by
  apply positive_limit (l := atTop) (f := fun N u => ∑ n ∈ Finset.range N, f n u)
  · exact Eventually.of_forall fun N => positive_sum _ fun n _ => hf n
  · intro u
    exact (hs u).hasSum.tendsto_sum_nat

theorem positive_phase {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    Positive (fun u => (r : ℂ) * ph u t) := by
  intro B z
  let w (i : ℝ) := z i * ph i t
  have hp (i j : ℝ) : ph (i - j) t = ph i t * star (ph j t) := by
    unfold ph
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hid : (∑ i ∈ B, ∑ j ∈ B, z i * star (z j) * ((r : ℂ) * ph (i - j) t)) =
      (r : ℂ) * ((∑ i ∈ B, w i) * star (∑ j ∈ B, w j)) := by
    rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp]
    simp only [w, star_mul]
    ring
  rw [hid, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg hr (Complex.normSq_nonneg _)

def exponent (u h : ℝ) : ℂ := rho u + (h : ℂ) + 2

theorem positive_term {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) {n : ℕ} (hn : 0 < n) :
    Positive (fun u => (h : ℂ) * ((b : ℂ) / (n : ℂ) ^ exponent u h)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let r : ℝ := h * b * Real.exp (Real.log n * (-(5 / 2 + h)))
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg hh hb) (Real.exp_pos _).le
  have hid : (fun u => (h : ℂ) * ((b : ℂ) / (n : ℂ) ^ exponent u h)) =
      fun u => (r : ℂ) * ph u (-Real.log n) := by
    funext u
    unfold r ph exponent rho
    rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn']
    push_cast
    rw [← mul_assoc (h : ℂ), mul_assoc ((h : ℂ) * (b : ℂ)), ← Complex.exp_add]
    congr 2
    ring
  rw [hid]
  exact positive_phase hr _

theorem tends_cast : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).continuousWithinAt
      (s := Ioi 0) |>.tendsto

theorem finite_correction (b : ℕ → ℝ) (hb : b 0 = 0) (N : ℕ) (u : ℝ) :
    Tendsto (fun h : ℝ => (h : ℂ) *
      ∑ n ∈ Finset.range N, (b n : ℂ) / (n : ℂ) ^ exponent u h) (𝓝[>] 0) (𝓝 0) := by
  have hc (n : ℕ) : ContinuousAt (fun h => (b n : ℂ) / (n : ℂ) ^ exponent u h) 0 := by
    by_cases hn : n = 0
    · subst n
      simpa only [hb, Complex.ofReal_zero, zero_div] using
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) 0)
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp only [Complex.cpow_def_of_ne_zero hn']
      exact continuousAt_const.div
        (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul ((continuousAt_const.add
            Complex.continuous_ofReal.continuousAt).add continuousAt_const)))
        (Complex.exp_ne_zero _)
  have hsum : Tendsto (fun h : ℝ => ∑ n ∈ Finset.range N, (b n : ℂ) / (n : ℂ) ^ exponent u h)
      (𝓝[>] 0) (𝓝 (∑ n ∈ Finset.range N, (b n : ℂ) / (n : ℂ) ^ exponent u 0)) :=
    tendsto_finsetSum _ fun n _ => (hc n).continuousWithinAt.tendsto
  simpa only [zero_mul] using tends_cast.mul hsum

theorem positive_of_eventual {b : ℕ → ℝ} {g : ℝ → ℂ} (hb : b 0 = 0)
    (hpos : ∀ᶠ n in atTop, 0 ≤ b n)
    (hsum : ∀ h : ℝ, 0 < h → ∀ u : ℝ,
      Summable (fun n : ℕ => (b n : ℂ) / (n : ℂ) ^ exponent u h))
    (hl : ∀ u : ℝ, Tendsto (fun h : ℝ => (h : ℂ) * dir b (exponent u h)) (𝓝[>] 0)
      (𝓝 (g u))) : Positive g := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpos.and (eventually_gt_atTop 0))
  let f (h : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
    (h : ℂ) * ((b (n + N) : ℂ) / ((n + N : ℕ) : ℂ) ^ exponent u h)
  refine positive_limit (l := 𝓝[>] (0 : ℝ)) (f := fun h u => ∑' n, f h n u) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    refine positive_tsum (f := f h) ?_ ?_
    · intro n
      obtain ⟨hb', hn⟩ := hN (n + N) (Nat.le_add_left N n)
      exact positive_term (le_of_lt hh) hb' hn
    · intro u
      exact ((summable_nat_add_iff N).2 (hsum h hh u)).mul_left _
  · intro u
    have ht := (hl u).sub (finite_correction b hb N u)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    unfold f dir
    rw [tsum_mul_left, ← mul_sub, ← (hsum h hh u).sum_add_tsum_nat_add N, add_sub_cancel_left]

end CesOsc.DirPositive
