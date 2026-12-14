import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCubic
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCoef

/-!
Auxiliary bounds for merging dual frequencies. We replace the dyadic
decomposition and Cauchy step on pp. 42–43 of D. R. Heath-Brown,
*The divisor function d₃(n) in arithmetic progressions*, Acta Arith.
47 (1986), by a weighted Cauchy inequality and summation by parts.
-/

noncomputable section

open Finset
namespace Dwork.Tau.Dual

/-- The same small loss bounds the divisor and harmonic sums, the three
cubic estimates and the cost of completing an arbitrary interval. -/
structure Budget (q : ℕ) (B : ℝ) : Prop where
  one : 1 ≤ B
  divs : ∀ n : ℕ, 0 < n → n ≤ q * q → (n.divisors.card : ℝ) ≤ B
  harm : ∀ n : ℕ, n ≤ q * q → (∑ i ∈ Icc 1 n, 1 / (i : ℝ)) ≤ B
  cubic : ∀ M : ℕ, ∀ [NeZero M], 2 ≤ M → M ≤ q → CubicBounds M B
  comp : ∀ M : ℕ, ∀ [NeZero M], 2 ≤ M → M ≤ q → ∀ H : ℕ,
    (∑ k ∈ (univ : Finset (ZMod M)).erase 0,
      ‖coef (Ioc 0 H) k‖ * (k.val.gcd M : ℝ)) ≤ B * M

theorem Budget.nonneg {q : ℕ} {B : ℝ} (hb : Budget q B) : 0 ≤ B :=
  zero_le_one.trans hb.one

theorem Budget.pow_mono {q i j : ℕ} {B : ℝ} (hb : Budget q B) (h : i ≤ j) :
    B ^ i ≤ B ^ j := pow_le_pow_right₀ hb.one h

private lemma cubic_mono {M : ℕ} [NeZero M] {B C : ℝ} (h : CubicBounds M B)
    (hBC : B ≤ C) : CubicBounds M C where
  point t ht := (h.point t ht).trans (by gcongr)
  zero t s ht hs := (h.zero t s ht hs).trans (by gcongr)
  nonzero k t s hk ht hs := (h.nonzero k t s hk ht hs).trans (by gcongr)

theorem budget_of_cubic (hc : CubicEstimate) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → Budget q (C * (q : ℝ) ^ ε) := by
  have he : 0 < ε / 2 := by positivity
  obtain ⟨D,hD,hd⟩ := InverseCompletion.farey_divisors_card_le_rpow _ he
  obtain ⟨E,hE,hec⟩ := hc ε hε
  obtain ⟨F,hF,hfc⟩ := sum_norm_coef_gcd ε hε
  let C := max (max D (1 + (ε / 2)⁻¹)) (max E F)
  have hdC : D ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hlC : 1 + (ε / 2)⁻¹ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have heC : E ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hfC : F ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := hD.trans hdC
  refine ⟨C,hC,fun q hq => ?_⟩
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hB := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hq' hε.le)
  have hn (n : ℕ) (hle : n ≤ q * q) : (n : ℝ) ^ (ε / 2) ≤ (q : ℝ) ^ ε := by
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) n)
      (Nat.cast_le.mpr hle) he.le
    rwa [Nat.cast_mul, Real.mul_rpow hq0.le hq0.le, ← Real.rpow_add hq0, add_halves] at hp
  have hc0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨hB, ?_, ?_, ?_, ?_⟩
  · intro n hn0 hle
    exact (hd n hn0).trans <| mul_le_mul hdC (hn n hle) (by positivity) hc0
  · intro n hle
    by_cases hn0 : n = 0
    · simpa [hn0] using (zero_le_one.trans hB)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hh := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at hh
    push_cast at hh
    simp only [one_div]
    refine hh.trans ?_
    have hs := add_le_add (Real.one_le_rpow hn1 he.le)
      (Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) n) he)
    refine hs.trans (le_trans (b := (1 + (ε/2)⁻¹) * (n : ℝ) ^ (ε/2)) ?_ ?_)
    · exact le_of_eq (by ring)
    · exact mul_le_mul hlC (hn n hle) (by positivity) hc0
  · intro M _ hM hMq
    exact cubic_mono (hec M hM) (mul_le_mul heC
      (Real.rpow_le_rpow (Nat.cast_nonneg M) (Nat.cast_le.mpr hMq) hε.le)
      (by positivity) hc0)
  · intro M _ _ hMq H
    exact (hfc M 0 H).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul hfC (Real.rpow_le_rpow (Nat.cast_nonneg M)
        (Nat.cast_le.mpr hMq) hε.le) (by positivity) hc0) (by positivity)

/-- An envelope shared by all three normalized Fourier coefficients. -/
structure Envelope (q M : ℕ) (U : ℝ) (f : ℕ → ℂ) : Prop where
  cop : ∀ r ∈ Icc 1 q, f r ≠ 0 → r.Coprime M
  small : ∀ r ∈ Icc 1 q, ‖f r‖ ≤ U / M
  harm : ∀ r ∈ Icc 1 q, ‖f r‖ ≤ 1 / (r : ℝ)

variable {q M : ℕ} {B U V : ℝ} {f g : ℕ → ℂ}

theorem Envelope.mass (hf : Envelope q M U f) (hb : Budget q B) :
    (∑ r ∈ Icc 1 q, ‖f r‖) ≤ B :=
  (sum_le_sum hf.harm).trans (hb.harm q (by nlinarith))

theorem Envelope.mass_sq (hf : Envelope q M U f) (hb : Budget q B) (hU : 0 ≤ U) :
    (∑ r ∈ Icc 1 q, ‖f r‖ ^ 2) ≤ U / M * B := by
  calc
    _ ≤ ∑ r ∈ Icc 1 q, U / M * ‖f r‖ := sum_le_sum fun r hr => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hf.small r hr) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.mass hb) (by positivity)

/-- A fixed smaller frequency and all strictly larger ones. Encode a
difference by its gcd with M and its quotient by that gcd. -/
theorem Envelope.higher (hf : Envelope q M U f) (hb : Budget q B)
    (hm : 0 < M) (hmq : M ≤ q) (i : ℕ) :
    (∑ j ∈ Icc 1 q with i < j, ‖f j‖ * ((j-i).gcd M : ℝ)) ≤ B ^ 2 := by
  let d (j : ℕ) := (j-i).gcd M
  let k (j : ℕ) := (j-i) / d j
  let e (j : ℕ) := (d j, k j)
  let T := (Icc 1 q).filter (fun j => i < j)
  have he (j : ℕ) : d j * k j = j-i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hinj : Set.InjOn e ↑T := by
    intro j hj l hl hjl
    have hj' := (mem_filter.mp hj).2
    have hl' := (mem_filter.mp hl).2
    have hdiff : j-i = l-i := by
      simpa only [e, he] using congrArg (fun p : ℕ × ℕ => p.1 * p.2) hjl
    omega
  have him : T.image e ⊆ M.divisors ×ˢ Icc 1 q := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    have hpos := Nat.sub_pos_of_lt hij
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm.ne'⟩,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_left _ hpos) (Nat.gcd_pos_of_pos_left _ hpos),
        (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (mem_Icc.mp hj).2)⟩⟩
  calc
    _ ≤ ∑ p ∈ M.divisors ×ˢ Icc 1 q, 1 / (p.2 : ℝ) := by
      refine sum_le_sum_of_injOn e hinj him (fun j hj => ?_) (fun _ _ _ => by positivity)
      obtain ⟨hj,hij⟩ := mem_filter.mp hj
      change ‖f j‖ * (d j : ℝ) ≤ 1 / (k j : ℝ)
      have hj0 : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
      have hk0 : (0 : ℝ) < k j := by
        exact_mod_cast Nat.div_pos (Nat.gcd_le_left _ (Nat.sub_pos_of_lt hij))
          (Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hij)) (b := d j)
      refine (mul_le_mul_of_nonneg_right (hf.harm j hj) (Nat.cast_nonneg _)).trans ?_
      rw [le_div_iff₀ hk0, mul_assoc, ← Nat.cast_mul, he, one_div, inv_mul_le_iff₀ hj0, mul_one]
      exact_mod_cast Nat.sub_le j i
    _ ≤ _ := by
      simp only [sum_product]
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul (hb.divs M hm (hmq.trans (by nlinarith)))
        (hb.harm q (by nlinarith)) (sum_nonneg fun _ _ => by positivity) hb.nonneg

/-- Summation by parts. A bound of slope D and additive error E on every
initial interval gives the harmonic slope loss B and the truncation loss V. -/
lemma weighted_initial (hb : Budget q B) {D E V : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hV : 0 ≤ V) (F : ℕ → ℝ)
    (hF : ∀ n : ℕ, (∑ i ∈ Icc 1 n, F i) ≤ D * n + E) :
    (∑ i ∈ Icc 1 (q*q), min V (1 / i) * F i) ≤ D * B + V * E := by
  let w (i : ℕ) := min V (1 / (i : ℝ))
  have hw (i : ℕ) : 0 ≤ w i := le_min hV (by positivity)
  have hw' (i : ℕ) : w (i+1+1) ≤ w (i+1) := by
    exact min_le_min le_rfl (one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr (Nat.le_succ _)))
  have aux (n : ℕ) :
      (∑ i ∈ Icc 1 n, w i * F i) +
        w (n+1) * (D * n + E - ∑ i ∈ Icc 1 n, F i) ≤
      D * (∑ i ∈ Icc 1 n, w i) + V * E := by
    induction n with
    | zero =>
      simpa [w] using mul_le_mul_of_nonneg_right (min_le_left V (1 / ((1 : ℕ) : ℝ))) hE
    | succ n ih =>
      have h := mul_le_mul_of_nonneg_right (hw' n) (sub_nonneg.mpr (hF (n+1)))
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)] at h
      simp only [sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.cast_add, Nat.cast_one] at h ⊢
      linarith
  exact (le_add_of_nonneg_right (mul_nonneg (hw (q*q+1))
    (sub_nonneg.mpr (hF (q*q))))).trans ((aux (q*q)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left
        ((sum_le_sum (fun i (_ : i ∈ Icc 1 (q*q)) => min_le_right V (1 / (i : ℝ)))).trans
          (hb.harm _ le_rfl)) hD) _))

/-- Group a nonnegative function of the product by its positive value,
using the first factor to inject a fiber into the divisors. -/
lemma products_sum_le (hb : Budget q B) (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) :
    (∑ r ∈ Icc 1 q, ∑ s ∈ Icc 1 q, F (r*s)) ≤ B * ∑ i ∈ Icc 1 (q*q), F i := by
  let T := Icc 1 q ×ˢ Icc 1 q
  let e (x : ℕ × ℕ) := x.1 * x.2
  have hm (x : ℕ × ℕ) (hx : x ∈ T) : e x ∈ Icc 1 (q*q) := by
    obtain ⟨hr,hs⟩ := mem_product.mp hx
    obtain ⟨hr0,hrq⟩ := mem_Icc.mp hr
    obtain ⟨hs0,hsq⟩ := mem_Icc.mp hs
    exact mem_Icc.mpr ⟨Nat.mul_pos hr0 hs0, Nat.mul_le_mul hrq hsq⟩
  rw [← sum_product' _ _ (fun r s => F (r*s)), ← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn0,hnq⟩ := mem_Icc.mp hn
  have hd : (T.filter fun x => e x = n).card ≤ n.divisors.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro x hx
      have he := (mem_filter.mp hx).2
      exact Nat.mem_divisors.mpr ⟨⟨x.2,he.symm⟩, by omega⟩
    · intro x hx y hy he
      obtain ⟨hx,hxn⟩ := mem_filter.mp hx
      have hyn := (mem_filter.mp hy).2
      have hx0 := (mem_Icc.mp (mem_product.mp hx).1).1
      refine Prod.ext he (Nat.mul_left_cancel hx0 ?_)
      change x.1 = y.1 at he
      change x.1*x.2 = n at hxn
      rw [hxn,he]
      exact hyn.symm
  calc
    _ = ∑ _ ∈ T.filter (fun x => e x = n), F n :=
      sum_congr rfl fun _ hx => congrArg F (mem_filter.mp hx).2
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hd).trans (hb.divs n hn0 hnq)) (hF n)

private lemma cs_weighted {ι : Type*} (T : Finset ι) (A L : ι → ℂ) :
    ‖∑ i ∈ T, A i * L i‖ ^ 2 ≤
      (∑ i ∈ T, ‖A i‖) * ∑ i ∈ T, ‖A i‖ * ‖L i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le T fun i => A i * L i) 2).trans ?_
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul T
    (fun _ _ => norm_nonneg _) (fun _ _ => by positivity)
    (fun i _ => by rw [norm_mul, mul_pow, sq (‖A i‖), mul_assoc])

theorem merge_cs (hb : Budget q B) (hf : Envelope q M U f) (hg : Envelope q M V g)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (L : ℕ → ℂ) {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hL : ∀ n : ℕ, (∑ i ∈ Icc 1 n, ‖L i‖ ^ 2) ≤ D * n + E) :
    ‖∑ r ∈ Icc 1 q, ∑ s ∈ Icc 1 q, f r*g s*L (r*s)‖ ^ 2 ≤
      B ^ 3 * (D * B + U*V/(M : ℝ)^2 * E) := by
  let T := Icc 1 q ×ˢ Icc 1 q
  let A (x : ℕ × ℕ) := f x.1 * g x.2
  let w (i : ℕ) := min (U*V/(M : ℝ)^2) (1 / (i : ℝ))
  have hw (i : ℕ) : 0 ≤ w i := le_min (by positivity) (by positivity)
  have hsum : (∑ x ∈ T, ‖A x‖) ≤ B ^ 2 := by
    simp only [T, A, norm_mul, sum_product]
    rw [← sum_mul_sum, sq]
    exact mul_le_mul (hf.mass hb) (hg.mass hb) (sum_nonneg fun _ _ => norm_nonneg _) hb.nonneg
  have hsmall (r : ℕ) (hr : r ∈ Icc 1 q) (s : ℕ) (hs : s ∈ Icc 1 q) :
      ‖f r * g s‖ ≤ w (r*s) := by
    rw [norm_mul]
    refine le_min ?_ ?_
    · rw [sq, ← div_mul_div_comm]
      exact mul_le_mul (hf.small r hr) (hg.small s hs) (norm_nonneg _) (by positivity)
    · rw [Nat.cast_mul, show (1:ℝ) = 1 * 1 by norm_num, ← div_mul_div_comm]
      exact mul_le_mul (hf.harm r hr) (hg.harm s hs) (norm_nonneg _) (by positivity)
  have hcs := cs_weighted T A (fun x => L (x.1*x.2))
  rw [← sum_product' _ _ (fun r s => f r*g s*L (r*s))]
  refine hcs.trans ?_
  rw [show B ^ 3 = B ^ 2 * B by ring, mul_assoc (B ^ 2)]
  refine mul_le_mul hsum ?_ (sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
  simp only [sum_product, T, A]
  calc
    _ ≤ ∑ r ∈ Icc 1 q, ∑ s ∈ Icc 1 q, w (r*s) * ‖L (r*s)‖ ^ 2 :=
      sum_le_sum fun r hr => sum_le_sum fun s hs =>
        mul_le_mul_of_nonneg_right (hsmall r hr s hs) (sq_nonneg _)
    _ ≤ _ := (products_sum_le hb (fun i => w i * ‖L i‖ ^ 2)
      (fun i => mul_nonneg (hw i) (sq_nonneg _))).trans <|
      mul_le_mul_of_nonneg_left
        (weighted_initial hb hD hE (by positivity : 0 ≤ U*V/(M : ℝ)^2)
          (fun i => ‖L i‖ ^ 2) hL) hb.nonneg

end Dwork.Tau.Dual
