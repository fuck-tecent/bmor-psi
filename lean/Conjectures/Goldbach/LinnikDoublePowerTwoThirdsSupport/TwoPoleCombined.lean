import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleCoeff
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftMoment
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleMain
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.DyadicCore
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleExpand

/- TwoPoleDoubleGram -/
section

/-! Expansion of the squared two-shift amplitude over reduced residues.
The extra exponent label is given coefficient zero. -/

namespace Lin2.Pole.Double
noncomputable section
open Finset LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate BigOperators

abbrev Pair (L : ℕ) := Fin (L+1) × Fin (L+1)

def tip {L : ℕ} (i : Pair L) : ℤ := GBLin.tupleShift 1 1 1 i

def harmonic (d : ℕ) (z : ℤ) : ℝ :=
  ‖∑ a ∈ (range d).filter (fun a => a.Coprime d), phase ((z:ℝ) * ((a:ℝ)/d))‖

theorem harmonic_zero (d : ℕ) : harmonic d 0 = (d.totient : ℝ) := by
  have h : (range d).filter (fun a => a.Coprime d) =
      (range d).filter (fun a => d.Coprime a) :=
    filter_congr fun a _ => Nat.coprime_comm
  simp [harmonic, phase, h, Nat.totient_eq_card_coprime]

private def tone (d a : ℕ) (n : ℤ) : ℂ :=
  phase ((n : ℝ) * ((a:ℝ)/d))

private theorem gram {ι : Type} [Fintype ι] (d : ℕ) (x : ι → ℤ) (w : ι → ℂ)
    {C : ℝ} (hc : ∀ i, ‖w i‖ ≤ C) :
    (∑ a ∈ (range d).filter (fun a => a.Coprime d), ‖∑ i, w i * tone d a (x i)‖ ^ 2) ≤
      C ^ 2 * ∑ i, ∑ j, harmonic d (x j - x i) := by
  let S := (range d).filter (fun a => a.Coprime d)
  have he (a : ℕ) :
      (((‖∑ i, w i * tone d a (x i)‖ ^ 2 : ℝ)) : ℂ) =
        ∑ i, ∑ j, conj (w i) * w j * tone d a (x j - x i) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul]
    unfold tone
    rw [← phase_neg, Int.cast_sub, sub_mul, sub_eq_add_neg, phase_add]
    ring
  have ht :
      (((∑ a ∈ S, ‖∑ i, w i * tone d a (x i)‖ ^ 2 : ℝ)) : ℂ) =
        ∑ i, ∑ j, conj (w i) * w j * ∑ a ∈ S, tone d a (x j - x i) := by
    rw [Complex.ofReal_sum]
    simp only [he]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
  rw [← Real.norm_of_nonneg (show 0 ≤ ∑ a ∈ S, ‖∑ i, w i * tone d a (x i)‖ ^ 2 from
    sum_nonneg (fun _ _ => sq_nonneg _)), ← Complex.norm_real, ht, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hc i) (hc j) (norm_nonneg _) ((norm_nonneg _).trans (hc i))) (norm_nonneg _)

private theorem sum_pad (L : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ Icc 1 L, f i) = ∑ i : Fin (L+1), if 1 ≤ i.val then f i.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if 1 ≤ i then f i else 0), ← sum_filter]
  exact sum_congr (by ext; simp [and_comm]) fun _ _ => rfl

private theorem tone_sum {L : ℕ} (d a : ℕ) (i : Pair L) :
    tone d a (tip i) = phase ((jump i.1.val:ℝ) * ((a:ℝ)/d)) *
      phase ((jump i.2.val:ℝ) * ((a:ℝ)/d)) := by
  unfold tone tip GBLin.tupleShift jump
  simp only [one_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow,
    Nat.cast_ofNat, add_comm 1 _, add_mul, phase_add]

variable {H : ℕ}

private def amp {L : ℕ} (W : ℕ → ℝ) (x : ZMod H) (i : Pair L) : ℂ :=
  if 1 ≤ i.1.val ∧ 1 ≤ i.2.val then
    (W (x - jump i.1.val).val : ℂ) * (model H (x - jump i.1.val - jump i.2.val).val : ℂ)
  else 0

private theorem shift_eq (L d a : ℕ) (W : ℕ → ℝ) (x : ZMod H) :
    shift L d a (gamma L W d a) x =
    (L:ℂ)⁻¹ ^ 2 * ∑ i : Pair L, amp W x i * tone d a (tip i) := by
  simp only [shift, gamma, sum_pad, Fintype.sum_prod_type, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : 1 ≤ i.val
  · simp only [hi, ite_true]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : 1 ≤ j.val
    · simp only [amp, hi, hj, and_self, ite_true, tone_sum]
      ring
    · simp only [amp, hj, and_false, ite_false, zero_mul, mul_zero]
  · simp only [amp, hi, false_and, ite_false, zero_mul, mul_zero, sum_const_zero]

private theorem amplitude_bound (H : ℕ) [NeZero H] (W : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ} (x : ZMod H) (i : Pair L), ‖amp W x i‖ ≤ C := by
  let F (y : ZMod H × ZMod H) := ‖(W y.1.val : ℂ) * (model H y.2.val : ℂ)‖
  have h (y) (_ : y ∈ univ) : 0 ≤ F y := norm_nonneg _
  have hp : 0 < 1 + ∑ y, F y := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg h)
  refine ⟨_,hp,?_⟩
  intro L x i
  unfold amp
  split
  · exact (single_le_sum h (mem_univ (x - jump i.1.val,
      x - jump i.1.val - jump i.2.val))).trans (le_add_of_nonneg_left zero_le_one)
  · rw [norm_zero]
    exact hp.le

private theorem factor_le {L : ℕ} (hL : 0 < L) (C : ℝ) :
    ((L:ℝ)⁻¹ ^ 2) ^ 2 * C ^ 2 ≤
      (16 * C ^ 2) / ((((L:ℝ) + 1) * (L + 1 : ℝ)) ^ 2) := by
  have h₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L from hL)
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ L + 1 by positivity)
    (show (L:ℝ) + 1 ≤ 2 * L by linarith) 4
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg C)]

theorem bounded_squares (H : ℕ) [NeZero H] (W : ℕ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∀ (x : ZMod H) (d : ℕ),
    (∑ a ∈ (range d).filter (fun a => a.Coprime d),
      ‖shift L d a (gamma L W d a) x‖ ^ 2) ≤
      C * (𝔼 i : Pair L, 𝔼 j : Pair L, harmonic d (tip j - tip i)) := by
  obtain ⟨C,hC,hamp⟩ := amplitude_bound H W
  refine ⟨16*C^2,by positivity,?_⟩
  intro L hL x d
  let Z := ∑ i : Pair L, ∑ j : Pair L, harmonic d (tip j - tip i)
  have hZ : 0 ≤ Z := sum_nonneg fun i _ => sum_nonneg fun j _ => norm_nonneg _
  simp only [shift_eq, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, mul_pow,
    ← mul_sum, Fintype.expect_eq_sum_div_card, Pair, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← sum_div]
  refine (mul_le_mul_of_nonneg_left (gram d (@tip L) (amp W x) (hamp x))
    (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (factor_le hL C) hZ).trans_eq (by
    unfold Z
    field_simp)

end
end Lin2.Pole.Double

end

/- TwoPoleDoubleTail -/
section

/-! The off-diagonal estimate uses the #2753 team's ShiftAverage and
ShiftMoment. The diagonal estimate adapts their LongPSDMass argument
in BlueLinnikSubpowerTripleVariance.DyadicCore. -/

namespace Lin2.Pole.Double
noncomputable section

open Finset Filter GBLin GoldbachLiLiuStableTotientProof
open scoped BigOperators Classical

private theorem diagonal : ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Icc 1 (cutoff N) →
      (∑ d ∈ S, tau d ^ 2 * harmonic d 0) ≤ 2 * Real.log N := by
  have h := squarefreeTotientMass_sum_div_log_tendsto.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 1,
    h.eventually_lt_const (show (1:ℝ) < 2 by norm_num)] with N hN h S hS
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hcut : cutoff N ≤ N := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn.le
      (show expo ≤ 1 by norm_num [expo])).trans_eq (Real.rpow_one _))
  simp only [Function.comp_apply, Nat.floor_natCast] at h
  refine le_trans ?_ ((div_lt_iff₀ (Real.log_pos hn)).mp h).le
  calc
    _ = ∑ d ∈ S, squarefreeTotientMass d := by
      refine sum_congr rfl fun d hd => ?_
      rw [harmonic_zero, squarefreeTotientMass_apply, tau]
      have hφ := Nat.totient_pos.mpr (show 0 < d from (mem_Icc.mp (hS hd)).1)
      field_simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (hS.trans (Icc_subset_Icc_right hcut))
      (fun d _ _ => by rw [squarefreeTotientMass_apply]; positivity)

private theorem off_diag {R Y : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 R)
    (hy : ∀ d ∈ S, Y < d) {z : ℤ} (hz : z ≠ 0) :
    (∑ d ∈ S, tau d ^ 2 * harmonic d z) ≤ ShiftRamTail.tail R Y z := by
  rw [ShiftRamTail.tail, ite_eq_right hz]
  calc
    _ = ∑ d ∈ S.filter Squarefree, tau d ^ 2 * harmonic d z := by
      symm
      refine sum_subset (filter_subset _ _) fun d hd hd' => ?_
      have hd₀ : ¬ Squarefree d := fun h => hd' (mem_filter.mpr ⟨hd,h⟩)
      simp [tau, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd₀]
    _ ≤ ∑ d ∈ S.filter Squarefree,
          (9:ℝ)^d.primeFactors.card / (d.totient:ℝ)^2 *
            |(ShiftDisp.ramSum d z.natAbs:ℝ)| := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hsf⟩ := mem_filter.mp hd
      have hμ : (ArithmeticFunction.moebius d:ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
      rw [tau, div_pow, hμ, harmonic, phase_ramSum d (mem_Icc.mp (hs hd)).1 hsf,
        Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (one_le_pow₀ (by norm_num)) (sq_nonneg _)) (abs_nonneg _)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro d hd
      obtain ⟨hd,hf⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨hs hd,hf,hy d hd⟩

private theorem decay {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    2 / (((len N+1:ℕ):ℝ)^2) * (2 * Real.log N) ≤ ε := by
  have ht : Tendsto (fun N => (len N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp len_grows
  filter_upwards [len_scale.eventually_lt_const
    (show factor < 1 by linarith only [Lin2.factor_le]), ht.eventually_gt_atTop 0,
    (ht.const_div_atTop (8:ℝ)).eventually_lt_const hε] with N hs hL he
  have h := (div_lt_iff₀ (by positivity : 0 < 2 * (len N:ℝ))).mp hs
  refine le_trans ?_ he.le
  push_cast
  field_simp
  nlinarith only [mul_lt_mul_of_pos_right h hL, hL]

theorem moments {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      S ⊆ Icc 1 (cutoff N) → (∀ d ∈ S, Y < d) →
      (∑ d ∈ S, tau d ^ 2 *
        (𝔼 i : Pair (len N), 𝔼 j : Pair (len N), harmonic d (tip j - tip i))) ≤ ε := by
  obtain ⟨Y,hY,hY'⟩ := ShiftRamTail.finite (d := 1) (by decide) (half_pos hε)
  have ht : Tendsto (fun N => len N + 1) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_succ (len N)) len_grows
  refine ⟨Y,hY,?_⟩
  filter_upwards [ht.eventually hY',diagonal,decay (half_pos hε)] with N hn hd hdec S hs hy
  simp_rw [mul_expect, ← expect_sum_comm]
  refine expect_le univ_nonempty fun i _ => ?_
  let L := len N
  have hne : 0 ≤ 2 * Real.log N := mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have hp (j : Pair L) :
      (∑ d ∈ S, tau d ^ 2 * harmonic d (tip j - tip i)) ≤
        (if tip j = tip i then (1:ℝ) else 0) * (2 * Real.log N) +
          ShiftRamTail.tail (cutoff N) Y (tip j - tip i) := by
    by_cases h : tip j = tip i
    · simpa only [h, sub_self, ite_true, one_mul, ShiftRamTail.tail, add_zero] using hd S hs
    · rw [ite_eq_right h, zero_mul, zero_add]
      exact off_diag hs hy (sub_ne_zero.mpr h)
  refine le_trans (expect_le_expect fun j _ => hp j) ?_
  rw [expect_add_distrib, ← expect_mul]
  have ha := tupleShift_atom (d := 1) (by decide) (Nat.succ_pos L) 1 1 i
  have hb := hn 1 1 le_rfl le_rfl i (cutoff N)
  exact (add_le_add ((mul_le_mul_of_nonneg_right ha hne).trans hdec) hb).trans_eq
    (add_halves ε)

end
end Lin2.Pole.Double

end

/- TwoPoleDouble -/
section

/-! Uniform tail estimate for the double shift on a fixed wheel. -/

namespace Lin2.Pole
open Finset Filter
open scoped BigOperators

private theorem shift_average {H : ℕ} [NeZero H] {L d : ℕ} {W : ℕ → ℝ} {B : ℝ}
    (h : ∀ x : ZMod H, (∑ a ∈ (range d).filter (fun a => a.Coprime d),
      ‖shift L d a (gamma L W d a) x‖ ^ 2) ≤ B) :
    (∑ a ∈ (range d).filter (fun a => a.Coprime d), (H:ℝ)⁻¹ *
      ∑ x : ZMod H, ‖shift L d a (gamma L W d a) x‖ ^ 2) ≤ B := by
  rw [← mul_sum, sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => h x))
    (by positivity : 0 ≤ (H:ℝ)⁻¹)).trans_eq ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast NeZero.ne H),one_mul]

theorem double_tail (H : ℕ) [NeZero H] (W : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y0 : ℕ, 1 ≤ Y0 ∧ ∀ᶠ N : ℕ in atTop,
      (∑ d ∈ (Icc 1 (cutoff N)).filter (fun d => d.Coprime H ∧ Y0 < d),
        tau d ^ 2 * ∑ a ∈ (range d).filter (fun a => a.Coprime d),
          (H:ℝ)⁻¹ * ∑ x : ZMod H,
            ‖shift (len N) d a (gamma (len N) W d a) x‖ ^ 2) ≤ ε := by
  obtain ⟨C,hC,h⟩ := Double.bounded_squares H W
  obtain ⟨Y,hY,hY'⟩ := Double.moments (div_pos hε hC)
  refine ⟨Y,hY,?_⟩
  filter_upwards [hY',len_grows.eventually_gt_atTop 0] with N hn hL
  let S := (Icc 1 (cutoff N)).filter (fun d => d.Coprime H ∧ Y < d)
  have htail := hn S (filter_subset _ _) (fun d hd => (mem_filter.mp hd).2.2)
  refine le_trans ?_ ((le_div_iff₀' hC).mp htail)
  rw [mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (shift_average (fun x => h _ hL x d)) (sq_nonneg _)

end Lin2.Pole

end

/- TwoPoleCombined -/
section

/-! Separate the small effective denominators from the tail in the signed
wheel. The split point can depend on the fixed wheel and its weights. -/

namespace Lin2.Pole
open Finset Filter
open scoped Topology
noncomputable section

private theorem norm_mix {δ : ℝ} (hδ : 0 < δ) (x y : ℂ) :
    ‖(1+(1/50:ℂ)) * x - (1/50:ℂ) * y‖^2 ≤
      ((1/50:ℝ)^2 + δ) * ‖y‖^2 + (2+δ⁻¹) * ‖x‖^2 := by
  have h₁ : ‖(1+(1/50:ℂ)) * x - (1/50:ℂ) * y‖ ≤
      (1+(1/50:ℝ)) * ‖x‖ + (1/50:ℝ) * ‖y‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_div, norm_one, Complex.norm_ofNat]
    apply add_le_add_left
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one,norm_div,norm_one,Complex.norm_ofNat]
  have h₂ : 2 * ‖x‖ * ‖y‖ ≤ δ * ‖y‖^2 + δ⁻¹ * ‖x‖^2 := by
    field_simp
    nlinarith only [sq_nonneg (δ * ‖y‖ - ‖x‖)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  nlinarith only [h₂, sq_nonneg ‖x‖, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

private def doubled (H : ℕ) [NeZero H] (L : ℕ) (W : ℕ → ℝ) (d : ℕ) : ℝ :=
  tau d ^ 2 * ∑ a ∈ (range d).filter (fun a => a.Coprime d),
    (H:ℝ)⁻¹ * ∑ x : ZMod H, ‖shift L d a (gamma L W d a) x‖ ^ 2

variable {H : ℕ} [NeZero H] {W : ℕ → ℝ}

private theorem row_mix {δ : ℝ} (hδ : 0 < δ) (L d : ℕ) :
    row H L W true d ≤ ((1/50:ℝ)^2 + δ) * row H L W false d +
      ((2+δ⁻¹)/2) * doubled H L W d := by
  simp only [row,doubled,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
  have ht := mul_le_mul_of_nonneg_left
    (norm_mix hδ (shift L d a (gamma L W d a) x) (gamma L W d a x))
    (show (0:ℝ) ≤ 1/2 * tau d ^ 2 * (H:ℝ)⁻¹ by positivity)
  simp only [out, Bool.false_eq_true, ↓reduceIte]
  linarith only [ht]


private theorem wheel_mix {δ : ℝ} (hδ : 0 < δ) {N T : ℕ} (hN : 0 < N)
    (hT : 1 ≤ T) (hL : 0 < len N)
    (hk : (1 + 4*(1/50)/(len N:ℝ))^2 ≤ 1 + δ) :
    wheel H N W true ≤ (1+δ) * (Wheel.joint H W (len N) +
      ∑ d ∈ (Icc 2 (min T (cutoff N))).filter (fun d => d.Coprime H),
        row H (len N) W false d) +
      (((1/50:ℝ)^2 + δ) * (wheel H N W false - Wheel.joint H W (len N)) +
      ((2+δ⁻¹)/2) * ∑ d ∈ (Icc 1 (cutoff N)).filter (fun d => d.Coprime H ∧ T < d),
        doubled H (len N) W d) := by
  let R := (Icc 2 (cutoff N)).filter (fun d => d.Coprime H)
  let S := (Icc 2 (min T (cutoff N))).filter (fun d => d.Coprime H)
  let F := (Icc 1 (cutoff N)).filter (fun d => d.Coprime H ∧ T < d)
  have hunion : R = S ∪ F := by
    ext d
    simp only [R,S,F,mem_filter,mem_Icc,mem_union]
    omega
  have hdisj : Disjoint S F := by
    refine disjoint_left.mpr fun d hs hf => ?_
    have h₁ := (mem_Icc.mp (mem_filter.mp hs).1).2
    have h₂ := (mem_filter.mp hf).2.2
    omega
  have hsub : F ⊆ R := by rw [hunion]; exact subset_union_right
  have hhead : row H (len N) W true 1 ≤ (1+δ) * Wheel.joint H W (len N) := by
    refine (row_one_le _ hL W).trans (mul_le_mul_of_nonneg_right hk ?_)
    rw [← row_one]
    exact row_nonneg _ _ _ _
  have hshort : (∑ d ∈ S, row H (len N) W true d) ≤
      (1+δ) * ∑ d ∈ S, row H (len N) W false d := by
    rw [mul_sum]
    exact sum_le_sum fun d _ => (row_tilt_le _ hL W d).trans
      (mul_le_mul_of_nonneg_right hk (row_nonneg _ _ _ _))
  have hfar : (∑ d ∈ F, row H (len N) W true d) ≤
      ((1/50:ℝ)^2 + δ) * (∑ d ∈ R, row H (len N) W false d) +
        ((2+δ⁻¹)/2) * (∑ d ∈ F, doubled H (len N) W d) := by
    have ht : (∑ d ∈ F, row H (len N) W false d) ≤ ∑ d ∈ R, row H (len N) W false d :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => row_nonneg _ _ _ _
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) le_rfl)
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun d _ => row_mix hδ _ d
  rw [wheel_eq_one_add hN W true, wheel_eq_one_add hN W false,
    row_one, add_sub_cancel_left, mul_add]
  have hs : (∑ d ∈ R, row H (len N) W true d) =
      (∑ d ∈ S, row H (len N) W true d) + ∑ d ∈ F, row H (len N) W true d := by
    rw [hunion,sum_union hdisj]
  rw [hs, ← add_assoc]
  exact add_le_add (add_le_add hhead hshort) hfar

private theorem price {J D M S E δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hj : J ≤ 2) (hd : D ≤ 2) (hm : |M - (J + D)| ≤ δ)
    (hs : S ≤ δ) (he : E ≤ δ / ((2+δ⁻¹)/2)) :
    (1+δ) * (J+S) + (((1/50:ℝ)^2 + δ) * (M-J) + ((2+δ⁻¹)/2) * E) ≤
      J + (1/50:ℝ)^2 * D + 9*δ := by
  have hmd : M-J ≤ D+δ := by linarith only [(abs_le.mp hm).2]
  have he' := (le_div_iff₀' (by positivity : 0 < (2+δ⁻¹)/2)).mp he
  calc
    _ ≤ (1+δ) * (J+δ) + (((1/50:ℝ)^2 + δ) * (D+δ) + δ) := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (by positivity))
        (add_le_add (mul_le_mul_of_nonneg_left hmd (by positivity)) he')
    _ ≤ _ := by
      nlinarith only [hδ,mul_le_mul_of_nonneg_left hj hδ.le,
        mul_le_mul_of_nonneg_left hd hδ.le,mul_le_mul_of_nonneg_left hδ₁ hδ.le]

private theorem tilt_factor {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1 + 4*(1/50)/(len N:ℝ))^2 ≤ 1 + δ := by
  have hl : Tendsto (fun N : ℕ => 4*(1/50)/(len N:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp len_grows).const_div_atTop _
  have ht := (hl.const_add 1).pow 2
  rw [add_zero,one_pow] at ht
  exact (ht.eventually_lt_const (by linarith : (1:ℝ) < 1 + δ)).mono fun _ h => h.le

private theorem diagonal_bound (hf : Wheel.Fits H W) (L : ℕ) :
    expo * Lin2.factor * Wheel.diag H W L ≤ 2 := by
  have hp : expo * Lin2.factor ≤ 1 := by
    unfold expo
    linarith only [Lin2.factor_le]
  refine (mul_le_of_le_one_left (diag_nonneg H W L) hp).trans ?_
  linarith only [diag_le hf L]

theorem combined {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C) {ε : ℝ} (he : 0 < ε) :
    Uniform W (fun H [NeZero H] N =>
      |wheel H N W false - (Wheel.joint H W (len N) +
        expo * Lin2.factor * Wheel.diag H W (len N))| ≤ ε ∧
      wheel H N W true ≤ Wheel.joint H W (len N) +
        (1/50:ℝ)^2 * expo * Lin2.factor * Wheel.diag H W (len N) + ε) := by
  let δ := min 1 (ε/9)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : 9 * δ ≤ ε := by linarith only [show δ ≤ ε/9 from min_le_right _ _]
  obtain ⟨Y,hY⟩ := wheel_limit hW hδ
  refine ⟨Y,?_⟩
  intro H _ hf hfull
  obtain ⟨T,hT,ht⟩ := double_tail H W (show 0 < δ / ((2+δ⁻¹)/2) by positivity)
  have hj := len_grows.eventually (hf.2.2.2.2.2 (1/2) (by norm_num))
  filter_upwards [hY H hf hfull T,ht,hj,tilt_factor hδ,eventually_gt_atTop 0,
    len_grows.eventually_gt_atTop 0] with N hm hd hj' hk hN hL
  have hj₂ : Wheel.joint H W (len N) ≤ 2 := by linarith only [hj']
  refine ⟨hm.1.trans (by linarith only [hδ,hδε]),?_⟩
  refine (wheel_mix hδ hN hT hL hk).trans ?_
  refine (price hδ hδ₁ hj₂ (diagonal_bound hf _) hm.1 hm.2 hd).trans ?_
  rw [mul_assoc ((1/50:ℝ)^2) expo, mul_assoc ((1/50:ℝ)^2)]
  exact add_le_add le_rfl hδε

end
end Lin2.Pole

end
