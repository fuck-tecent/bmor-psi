import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauComplete
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauBuckets

/-!
The first box estimate in the method of D. R. Heath-Brown, *The divisor
function d₃(n) in arithmetic progressions*, Acta Arith. 47 (1986), §4.
Normalizing each residue mask separately allows the weighted product
estimate to apply with no dependence on the divisibility pattern.
-/

noncomputable section

open Finset
namespace Dwork.Tau
namespace Dual

variable {q M : ℕ} [NeZero M] {U V W B : ℝ} {f g h : ℕ → ℂ}

private def tri (q : ℕ) (z : ZMod M) (f g h : ℕ → ℂ) : ℂ :=
  ∑ r ∈ Icc 1 q, ∑ s ∈ Icc 1 q, ∑ t ∈ Icc 1 q,
    f r * g s * h t * K3 (z * ((r * s * t : ℕ) : ZMod M))

private lemma tri_row (z : ZMod M) (h : ℕ → ℂ) (hf : Envelope q M U f)
    (hg : Envelope q M V g) :
    tri q z f g h = ∑ r ∈ Icc 1 q, ∑ s ∈ Icc 1 q, f r * g s * row q z h (r*s) := by
  unfold tri
  refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
  by_cases hr0 : f r = 0
  · simp [hr0]
  by_cases hs0 : g s = 0
  · simp [hs0]
  have hunit := (ZMod.isUnit_iff_coprime (r*s) M).mpr
    ((hf.cop r hr hr0).mul_left (hg.cop s hs hs0))
  rw [row, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [kernel_unit _ hunit, Nat.cast_mul (r*s) t,
    mul_right_comm z (t : ZMod M), mul_assoc z, mul_assoc (f r * g s)]

private def price (M : ℕ) (U V W : ℝ) : ℝ :=
  (M : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (U * V) + Real.sqrt ((M : ℝ) * W)

private lemma price_nonneg (M : ℕ) (U V W : ℝ) : 0 ≤ price M U V W := by
  unfold price
  positivity

omit [NeZero M] in
private lemma price_mono (hmq : M ≤ q) (hW : 0 ≤ W) :
    price M U V W ≤ price q U V W := by
  unfold price
  gcongr

private lemma arithmetic (hb : Budget q B) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) :
    B ^ 3 * (3 * B ^ 5 * M * W * B + U*V/(M : ℝ)^2 *
      (3 * B ^ 5 * (M : ℝ) ^ (5 / 2 : ℝ))) ≤
    (2 * B ^ 5 * price M U V W) ^ 2 := by
  let x := (M : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (U * V)
  let y := Real.sqrt ((M : ℝ) * W)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hB := hb.nonneg
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have he : U * V / (M : ℝ) ^ 2 * (M : ℝ) ^ (5 / 2 : ℝ) = x ^ 2 := by
    unfold x
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hU hV)]
    rw [show (5 / 2 : ℝ) = 2 + (1/4 + 1/4) by norm_num,
      Real.rpow_add hm, Real.rpow_two, Real.rpow_add hm]
    field_simp
  have hy2 : y ^ 2 = (M : ℝ)*W := Real.sq_sqrt (mul_nonneg hm.le hW)
  calc
    _ = 3*B^8*x^2 + 3*B^9*y^2 := by rw [← he, hy2]; ring
    _ ≤ 3*B^10*x^2 + 3*B^10*y^2 := by
      have hh := hb.one
      gcongr <;> norm_num
    _ ≤ (2 * B ^ 5 * (x+y))^2 := by
      linarith only [show 0 ≤ B ^ 10 * x ^ 2 by positivity,
        show 0 ≤ B ^ 10 * y ^ 2 by positivity,
        show 0 ≤ B ^ 10 * x * y by positivity]

private lemma tri_bound (hb : Budget q B) (hm : 2 ≤ M) (hmq : M ≤ q)
    {z : ZMod M} (hz : IsUnit z) (hf : Envelope q M U f)
    (hg : Envelope q M V g) (hh : Envelope q M W h)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 1 ≤ W) :
    ‖tri q z f g h‖ ≤ 2 * B ^ 5 * price q U V W := by
  have hB := hb.nonneg
  have hw := zero_le_one.trans hW
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_mono hmq hw)
    (by positivity : 0 ≤ 2 * B ^ 5))
  rw [tri_row z h hf hg]
  exact le_of_sq_le_sq
    ((merge_cs hb hf hg hU hV (row q z h)
      (by positivity : 0 ≤ 3 * B ^ 5 * M * W)
      (by positivity : 0 ≤ 3 * B ^ 5 * (M : ℝ) ^ (5 / 2 : ℝ))
      (initial_bound hb hm hmq hz hh hW)).trans (arithmetic hb hU hV hw))
    (mul_nonneg (by positivity) (price_nonneg _ _ _ _))

private def scaled (q d g : ℕ) (F : ℕ → ℂ) (r : ℕ) : ℂ :=
  ((d : ℂ) * g / q) * F r

private lemma scaled_norm (q d g : ℕ) (F : ℕ → ℂ) (r : ℕ) :
    ‖scaled q d g F r‖ = (d:ℝ) * g / q * ‖F r‖ := by
  simp only [scaled, norm_mul, norm_div, Complex.norm_natCast]

variable [NeZero q]

private lemma envelope_mask {u A d g₀ : ℕ} {F : ℕ → ℂ}
    (hd : 1 ≤ d) (hg : 1 ≤ g₀) (he : d*g₀*M ≤ q)
    (h : Mask (q := q) M d g₀ (coef (Ioc u A)) F) :
    Envelope q M A (scaled q d g₀ F) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hgp : (0 : ℝ) < g₀ := by exact_mod_cast hg
  have hw (r : ℕ) (hr : r ∈ Icc 1 q) :
      ‖scaled q d g₀ F r‖ ≤ min ((A:ℝ)/M) (1 / r) := by
    rw [scaled_norm]
    rcases h r hr with h0 | ⟨_,t,ht,hval,hF⟩
    · rw [h0,norm_zero,mul_zero]
      exact le_min (by positivity) (by positivity)
    have hc := norm_coef_le u A ht
    rw [hval, Nat.cast_mul, Nat.cast_mul] at hc
    rw [hF]
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans (le_min ?_ ?_)
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
      rw [le_div_iff₀ hm, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hq]
      have he' : (d:ℝ)*g₀*M ≤ q := by exact_mod_cast he
      exact (le_of_eq (by ring : (d:ℝ)*g₀*A*M = A*((d:ℝ)*g₀*M))).trans
        (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _))
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
      have hr0 : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.mp hr).1
      exact le_of_eq (by field_simp)
  refine ⟨?_,fun r hr => (le_min_iff.mp (hw r hr)).1,
    fun r hr => (le_min_iff.mp (hw r hr)).2⟩
  intro r hr hne
  rcases h r hr with h0 | h1
  · exact (hne (by simp [scaled,h0])).elim
  · exact h1.1

private lemma tri_scaled (q d g₁ g₂ g₃ : ℕ) (z : ZMod M) (F G H : ℕ → ℂ) :
    tri q z (scaled q d g₁ F) (scaled q d g₂ G) (scaled q d g₃ H) =
    ((d:ℂ)*g₁/q)*((d:ℂ)*g₂/q)*((d:ℂ)*g₃/q)*tri q z F G H := by
  simp only [tri, scaled, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

private lemma restore {d V₀ g₁ g₂ g₃ : ℕ} (F G H : ℕ → ℂ)
    (hd : 1 ≤ d) (hV : 1 ≤ V₀) (z : ZMod M) :
    (d : ℝ) ^ 2 * ((g₁ : ℝ)*g₂*g₃ / V₀) * ‖tri q z F G H‖ ≤
    (q : ℝ)^3 * ‖tri q z (scaled q d g₁ F) (scaled q d g₂ G) (scaled q d g₃ H)‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hv : (0 : ℝ) < V₀ := by exact_mod_cast hV
  have hdv : (1 : ℝ) ≤ (d:ℝ)*V₀ := by exact_mod_cast Nat.mul_pos hd hV
  refine (le_mul_of_one_le_left (by positivity) hdv).trans ?_
  rw [tri_scaled]
  simp only [norm_mul, norm_div, Complex.norm_natCast]
  exact le_of_eq (by field_simp)

theorem bucket_bound (hb : Budget q B) (u A v C w D : ℕ) (hw : w < D) :
    BucketBound q (coef (Ioc u A)) (coef (Ioc v C)) (coef (Ioc w D))
      ((q : ℝ) ^ 3 * (2 * B ^ 5 * price q A C D)) := by
  intro d V₀ M g₁ g₂ g₃ inst hm hq hd hv hg₁ hg₂ hg₃ h₁ h₂ h₃ F G H hf hg hh z hz
  have hmq : M ≤ q := hq ▸ Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hv)
  have hle (b : ℕ) (hb : b ≤ V₀) : d*b*M ≤ q :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)).trans_eq hq
  exact (restore F G H hd hv z).trans <|
    mul_le_mul_of_nonneg_left
      (tri_bound hb hm hmq hz (envelope_mask hd hg₁ (hle _ h₁) hf)
        (envelope_mask hd hg₂ (hle _ h₂) hg) (envelope_mask hd hg₃ (hle _ h₃) hh)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast Nat.zero_lt_of_lt hw))
      (by positivity)

end Dual

open Dwork.Tau.Dual

private lemma counted_bound {q a b : ℕ} [NeZero q] {B : ℝ} (hB : Budget q B)
    (u U v V w W : ℕ) (hw : w < W) (ha : a.Coprime q) (hb : b.Coprime q) :
    |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
      32 * B ^ 10 * price q U V W := by
  have hb0 := hB.nonneg
  have hp := price_nonneg q U V W
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hs := norm_K_bucket_bound (by positivity :
      (0 : ℝ) ≤ (q : ℝ) ^ 3 * (2 * B ^ 5 * price q U V W))
    (bucket_bound hB u U v V w W hw)
    ((ZMod.isUnit_iff_coprime _ _).mpr ha) ((ZMod.isUnit_iff_coprime _ _).mpr hb)
  rw [← box_fourier_diff _ _ _ ha hb, norm_mul, norm_pow, Complex.norm_natCast,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hs
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (q : ℝ)^3)
  refine hs.trans ?_
  calc
    _ ≤ 16 * B ^ 5 * ((q : ℝ) ^ 3 * (2 * B ^ 5 * price q U V W)) := by
      have hd := hB.divs q (NeZero.pos q) (by nlinarith)
      gcongr
    _ = _ := by ring

/-- An unrestricted rectangular version. There is no ordering condition on
the intervals and no comparison between their lengths and the modulus. -/
theorem cubic_box_bound (hc : CubicEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (u U v V w W a b : ℕ),
      a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
        C * (q:ℝ) ^ ε * ((q : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ((U : ℝ) * V) +
          Real.sqrt ((q : ℝ) * W)) := by
  obtain ⟨C,hC,hbud⟩ := budget_of_cubic hc (by positivity : 0 < ε / 10)
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨32*C^10, by positivity, ?_⟩
  intro q _ u U v V w W a b ha hb
  by_cases hw : w < W
  · refine (counted_bound (hbud q (NeZero.pos q)) u U v V w W hw ha hb).trans_eq ?_
    have hεq : ((q : ℝ) ^ (ε/10)) ^ 10 = (q : ℝ) ^ ε := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      norm_num
    rw [mul_pow,hεq]
    unfold price
    ring
  · simp only [N, Ioc_eq_empty_of_le (le_of_not_gt hw), sum_empty, sum_const_zero,
      sub_zero, abs_zero]
    positivity

theorem principal_of_cubic (hc : CubicEstimate) : Principal := by
  intro ε hε
  obtain ⟨C,hC,hbound⟩ := cubic_box_bound hc ε hε
  refine ⟨C,hC,?_⟩
  intro X q u U v V w W _ hq hqX _ _ _ _ _ _ a b ha hb
  let : NeZero q := ⟨by omega⟩
  refine (hbound q u U v V w W a b ha hb).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · gcongr
  · rw [add_assoc]
    exact le_add_of_nonneg_left (by positivity)

end Dwork.Tau
