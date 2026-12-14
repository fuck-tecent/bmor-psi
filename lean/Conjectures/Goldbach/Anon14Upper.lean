import Mathlib

open Real Finset
namespace Six
noncomputable section

lemma gaussSumm (a s : ℝ) (ha : 0 < a) :
    Summable fun n : ℤ => exp (-a * ((n : ℝ) + s)^2) := by
  have aux (b : ℝ) : Summable (fun n : ℕ => exp (-a * ((n : ℝ) + b)^2)) := by
    refine Summable.of_nonneg_of_le (fun n => (exp_pos _).le) (f := fun n =>
      exp (a * (b - 1/2)^2) * exp (-a)^n) ?_ ?_
    · intro n
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      nlinarith [mul_nonneg ha.le (sq_nonneg b), mul_nonneg ha.le (sq_nonneg ((n : ℝ) + b - 1/2))]
    · exact (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))).mul_left _
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using aux s
  · convert aux (-s) using 1
    ext n
    push_cast
    ring_nf

lemma geomAbs {r : ℝ} (hr : 0 < r) (h : r < 1) :
    HasSum (fun n : ℤ => r^n.natAbs) ((1-r)⁻¹ + (1-r)⁻¹ * r) := by
  have H := hasSum_geometric_of_lt_one hr.le h
  apply HasSum.of_nat_of_neg_add_one
  · simpa using H
  · convert H.mul_right r using 1
    ext n
    rw [Int.natAbs_neg, ← Nat.cast_succ, Int.natAbs_natCast, pow_succ]

lemma heat1 (T : Finset ℤ) (a s : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2) :
    ∑ n ∈ T, exp (-a * ((n : ℝ) + s)^2) ≤ √(π/a) * 1.00000002 := by
  let b := π/a
  have hb : 0 < b := by unfold b; positivity
  have hpi : 19 ≤ π*b := by
    unfold b
    rw [← mul_div_assoc, le_div_iff₀ ha]
    nlinarith [pi_gt_d2]
  let f := fun n : ℤ => Complex.exp (-π * (b : ℂ) * n ^ 2 + 2 * π * (-Complex.I * s) * n)
  have H : ∑' n, f n = (1 / (√b : ℂ)) *
      (↑(∑' n : ℤ, exp (-a * ((n : ℝ) + s)^2)) : ℂ) := by
    unfold f
    rw [Complex.tsum_exp_neg_quadratic (by simpa using hb : 0 < (b : ℂ).re)]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hb.le, Complex.ofReal_tsum]
    push_cast
    have ee : -(π : ℂ) / b = -(a : ℂ) := by
      exact_mod_cast (show -π/b = -a by unfold b; field_simp)
    simp_rw [ee, ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have gf := geomAbs (r := (0.000000006 : ℝ)) (by norm_num) (by norm_num)
  have hf : ∀ n, ‖f n‖ ≤ (0.000000006 : ℝ)^Int.natAbs n := by
    intro n
    have hn : |(n : ℝ)| ≤ (n : ℝ)^2 := by
      rw [← sq_abs]
      exact_mod_cast (show |n| ≤ |n|^2 by nlinarith [abs_nonneg n])
    have he : exp (-19) ≤ 0.000000006 := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      have h19 : exp 19 = exp 1 ^ 19 := by rw [← exp_nat_mul]; norm_num
      rw [h19]
      have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 19
      linarith
    unfold f
    rw [Complex.norm_exp]
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he n.natAbs)
    rw [← exp_nat_mul, exp_le_exp]
    simp [Complex.mul_re, Complex.mul_im, sq]
    nlinarith [mul_le_mul_of_nonneg_right hpi (sq_nonneg (n : ℝ))]
  have bound := (norm_tsum_le_tsum_norm (gf.summable.of_nonneg_of_le
    (fun n => norm_nonneg _) hf)).trans (Summable.tsum_le_tsum hf
      (gf.summable.of_nonneg_of_le (fun n => norm_nonneg _) hf) gf.summable)
  rw [gf.tsum_eq, H, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hb),
    abs_of_nonneg (tsum_nonneg fun _ => (exp_pos _).le), one_div, inv_mul_le_iff₀ (Real.sqrt_pos.2 hb)] at bound
  refine ((gaussSumm a s ha).sum_le_tsum T (fun _ _ => (exp_pos _).le)).trans (bound.trans ?_)
  exact mul_le_mul_of_nonneg_left (by norm_num) (Real.sqrt_nonneg _)

end
end Six

open Real Finset
namespace Six
noncomputable section
abbrev Pair := ℤ × ℤ
abbrev Pt := Fin 3 × Pair × Pair × Pair
def shift (c : Fin 3) : ℤ := if c = 0 then 0 else 1
def Q (c : Fin 3) (p : Pair) : ℕ :=
  (p.1^2 + p.1*p.2 + p.2^2 + shift c*(p.1+p.2)).toNat
def J (p : Pt) : ℕ := (shift p.1).toNat + Q p.1 p.2.1 + Q p.1 p.2.2.1 + Q p.1 p.2.2.2
def box (T : Finset ℤ) : Finset Pt :=
  univ ×ˢ (T ×ˢ T) ×ˢ (T ×ˢ T) ×ˢ (T ×ˢ T)

lemma qint (c : Fin 3) (p : Pair) :
    (Q c p : ℤ) = p.1^2 + p.1*p.2 + p.2^2 + shift c*(p.1+p.2) := by
  apply Int.toNat_of_nonneg
  unfold shift
  split
  · nlinarith [sq_nonneg (p.1+p.2)]
  · nlinarith [sq_nonneg (3*p.1+3*p.2+2), sq_nonneg (p.1-p.2)]

lemma qreal (c : Fin 3) (p : Pair) :
    (Q c p : ℝ) = (p.1:ℝ)^2 + (p.1:ℝ)*p.2 + (p.2:ℝ)^2 + shift c*((p.1:ℝ)+p.2) := by
  exact_mod_cast qint c p

def R (c : Fin 3) (p : Pair) : ℝ := Q c p + (shift c : ℝ)/3
lemma qr (c : Fin 3) (p : Pair) :
    R c p = ((p.1:ℝ) + ((p.2:ℝ)/2 + (shift c : ℝ)/2))^2 +
      3/4*((p.2:ℝ)+(shift c : ℝ)/3)^2 := by
  rw [R,qreal]
  unfold shift
  split <;> push_cast <;> ring

lemma jr (c : Fin 3) (p q r : Pair) :
    (J (c,p,q,r) : ℝ) = R c p + R c q + R c r := by
  simp only [J, R, Nat.cast_add]
  unfold shift
  split <;> norm_num ; ring

def K (t : ℝ) := (√(π/t)*1.00000002)*(√(π/(3/4*t))*1.00000002)
lemma heat2 (T : Finset ℤ) (c : Fin 3) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∑ p ∈ T ×ˢ T, exp (-t * R c p) ≤ K t := by
  rw [sum_product, sum_comm]
  unfold K
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (heat1 T (3/4*t) ((shift c : ℝ)/3) (by positivity) (by linarith)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (heat1 T t ((y:ℝ)/2 + (shift c : ℝ)/2) ht ht') (exp_pos _).le)
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [qr, ← exp_add]
  apply le_of_eq
  congr 1
  ring

lemma kBound (t : ℝ) (ht : 0 < t) : t^3*(3*(K t)^3) ≤ 143.21188 := by
  have h : t*K t ≤ (2*3.14159265359/1.7320508075)*1.00000002^2 := by
    have e : (t*K t)^2 = 4*π^2/3*1.00000002^4 := by
      unfold K
      simp only [mul_pow, Real.sq_sqrt (show 0 ≤ π/t by positivity),
        Real.sq_sqrt (show 0 ≤ π/(3/4*t) by positivity)]
      field_simp
    apply le_of_sq_le_sq _ (by positivity)
    rw [e]
    have hp : π ≤ 3.14159265359 := by linarith [pi_lt_d20]
    have := pow_le_pow_left₀ pi_pos.le hp 2
    linarith
  have h3 := pow_le_pow_left₀ (by unfold K; positivity) h 3
  linarith

lemma cube {A M : Type} [CommSemiring M] (s : Finset A) (f : A → M) :
    (∑ p ∈ s, f p)^3 = ∑ u ∈ s ×ˢ s ×ˢ s, f u.1 * (f u.2.1 * f u.2.2) := by
  rw [pow_succ', sq, sum_mul, sum_product]
  simp only [sum_product, sum_mul, mul_sum]
  simp only [mul_comm]

lemma heat (T : Finset ℤ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    t^3 * (∑ p ∈ box T, exp (-t * J p)) ≤ 143.21188 := by
  apply le_trans _ (kBound t ht)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [box,sum_product]
  calc
    _ ≤ ∑ _c : Fin 3, K t ^ 3 := by
      apply sum_le_sum
      intro c _
      refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun p _ => (exp_pos _).le) (heat2 T c t ht ht') 3)
      rw [cube]
      apply sum_le_sum
      rintro ⟨p,q,r⟩ _
      simp only [jr, ← exp_add]
      apply le_of_eq
      congr 1
      ring
    _ = _ := by simp

end
end Six

open Finset
namespace Six
def D : ℕ := 2^33
lemma dpos : 0 < D := by decide
lemma digit {α : Type} (s : Finset α) (f : α → ℕ) (h : s.card < D) (j : ℕ) :
    (∑ p ∈ s, D^f p) / D^j % D = (s.filter fun p => f p = j).card := by
  have aux (k : ℕ) :
      (∑ p ∈ s, D^f p) / D^k = ∑ p ∈ s, if k ≤ f p then D^(f p-k) else 0 := by
    have e : (∑ p ∈ s, D^f p) = (∑ p ∈ s, if f p < k then D^f p else 0) +
        D^k * (∑ p ∈ s, if k ≤ f p then D^(f p-k) else 0) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      by_cases hp : k ≤ f p
      · simp [hp, not_lt.mpr hp, ← pow_add]
      · simp [hp, lt_of_not_ge hp]
    rw [e, Nat.add_mul_div_left _ _ (pow_pos dpos _), Nat.div_eq_of_lt, zero_add]
    cases k with
    | zero => simp
    | succ k =>
      calc
        _ ≤ ∑ _p ∈ s, D^k := by
          apply sum_le_sum
          intro p _
          split
          · exact Nat.pow_le_pow_right dpos (by omega)
          · omega
        _ < _ := by
          rw [sum_const, smul_eq_mul, pow_succ', mul_lt_mul_iff_left₀ (pow_pos dpos _)]
          exact h
  rw [aux]
  have e : (∑ p ∈ s, if j ≤ f p then D^(f p-j) else 0) =
      (s.filter fun p => f p = j).card + D * ∑ p ∈ s, if j+1 ≤ f p then D^(f p-(j+1)) else 0 := by
    rw [Finset.card_eq_sum_ones, sum_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rcases lt_trichotomy (f p) j with hp|hp|hp
    · simp [hp.ne, not_le.mpr hp, show ¬j+1 ≤ f p by omega]
    · simp [hp]
    · simp [hp.ne', hp.le, show j+1 ≤ f p by omega, show f p-j = f p-(j+1)+1 by omega, pow_succ']
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lt_of_le_of_lt (card_filter_le _ _) h)]

def ns : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => ns n f + f n
lemma ns_eq (n : ℕ) (f : ℕ → ℕ) : ns n f = ∑ i ∈ range n, f i := by
  induction n <;> simp [ns, sum_range_succ, *]
end Six

open Finset Real
namespace Six
noncomputable section

def W := Icc (-12:ℤ) 12
def block (c : Fin 3) := ns 25 fun x => ns 25 fun y =>
  D ^ Q c (-12+(y:ℤ),-12+(x:ℤ))
def packed := block 0 ^ 3 + D * block 1 ^ 3 + D * block 2 ^ 3

lemma block_eq (c : Fin 3) : block c = ∑ p ∈ W ×ˢ W, D ^ Q c p := by
  rw [sum_product, sum_comm, W, Int.Icc_eq_finset_map]
  simp only [sum_map, block, ns_eq]
  rfl

lemma packed_eq : packed = ∑ p ∈ box W, D ^ J p := by
  have e (c : Fin 3) : ∑ p ∈ (W ×ˢ W) ×ˢ (W ×ˢ W) ×ˢ (W ×ˢ W), D ^ J (c,p) =
      D ^ (shift c).toNat * block c ^ 3 := by
    rw [block_eq, cube, mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [J,pow_add,mul_assoc]
  rw [box, sum_product]
  simp_rw [e]
  rw [Fin.sum_univ_three]
  simp only [show (shift 0).toNat = 0 by rfl, show (shift 1).toNat = 1 by rfl,
    show (shift 2).toNat = 1 by rfl, pow_zero, one_mul, pow_one, packed, add_assoc]

lemma count (j : ℕ) : ((box W).filter fun p => J p = j).card =
    packed / D^j % D := by
  rw [packed_eq, digit]
  simp [box, W, Int.card_Icc, D]

def numerator (j : ℕ) := 60653065974^j * (j^3+6*j^2+24*j+48)
def denominator (j : ℕ) := 100000000000^j * (8*j^4)
def units (j : ℕ) := (packed / D^j % D) * numerator j * 1000000000000 / denominator j + 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma numeric : ns 70 units ≤ 634238335000000 := by decide +kernel

end
end Six

open Finset Real
namespace Six
noncomputable section

def cost (j : ℕ) := exp (-(j:ℝ)/2) * ((j:ℝ)^3+6*(j:ℝ)^2+24*(j:ℝ)+48) / (8*(j:ℝ)^4)

lemma cost_nn (j : ℕ) : 0 ≤ cost j := by unfold cost; positivity

lemma energy (j : ℕ) :
    6/((j:ℝ)^4) + (if j=0 then (1:ℝ)/64 else 0) =
      (∫ t : ℝ in 0..1/2, t^3 * exp (-t*j)) + cost j := by
  by_cases h : j = 0
  · subst j
    simp [cost, integral_pow]
    norm_num
  rw [ite_eq_right h, add_zero]
  have hj : (j:ℝ) ≠ 0 := by exact_mod_cast h
  let x : ℝ := j
  let f := fun t : ℝ => -(exp (-t*x) * (t^3*x^3+3*t^2*x^2+6*t*x+6))/x^4
  have hx : x ≠ 0 := hj
  have hd (t : ℝ) : HasDerivAt f (t^3 * exp (-t*j)) t := by
    unfold f
    convert (((((hasDerivAt_id' t).neg.mul_const x).exp.mul
      (((((hasDerivAt_id' t).pow 3).mul_const (x^3)).add
        ((((hasDerivAt_id' t).pow 2).const_mul 3).mul_const (x^2))).add
        (((hasDerivAt_id' t).const_mul 6).mul_const x) |>.add_const 6)).neg).div_const (x^4)) using 1
    change t^3 * exp (-t*x) = _
    simp only [Pi.neg_apply,Pi.pow_apply,Pi.add_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  unfold cost f
  change 6/x^4 = _ - _ + exp (-x/2) * (x^3+6*x^2+24*x+48) / (8*x^4)
  rw [show -(1/2:ℝ)*x = -x/2 by ring]
  simp only [neg_zero,zero_mul,exp_zero]
  field_simp
  ring

lemma expHalf : exp (-(1:ℝ)/2) ≤ 60653065974 / 100000000000 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq, ← exp_add, show -(1:ℝ)/2 + -1/2 = -1 by norm_num, exp_neg,
    inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [exp_one_gt_d9]

lemma distant (j : ℕ) (hj : 70 ≤ j) :
    cost j ≤ (1/10000000000 : ℝ) * exp (-(1/4:ℝ)*j) := by
  have h : (70:ℝ) ≤ j := by exact_mod_cast hj
  have h1 : exp (-(j:ℝ)/4) ≤ 1/25000000 := by
    apply le_trans (exp_le_exp.mpr (show -(j:ℝ)/4 ≤ -17.5 by linarith))
    rw [show (-17.5:ℝ) = (35:ℕ)*(-1/2:ℝ) by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le expHalf 35).trans (by norm_num)
  have h2 : ((j:ℝ)^3+6*(j:ℝ)^2+24*(j:ℝ)+48)/(8*(j:ℝ)^4) ≤ 1/400 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h (show 0 ≤ (j:ℝ)^3 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h (show 0 ≤ (j:ℝ)^2 by positivity)
    have h5 := mul_le_mul_of_nonneg_right h (show 0 ≤ (j:ℝ) by positivity)
    linarith
  rw [cost, show -(j:ℝ)/2 = -(j:ℝ)/4 + -(1/4:ℝ)*j by ring, exp_add, mul_div_assoc,
    mul_comm (exp (-(j:ℝ)/4)), mul_assoc, mul_comm (1/10000000000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)

end
end Six

open Finset Real
namespace Six
noncomputable section

lemma cost_le (j : ℕ) : cost j ≤ (numerator j : ℝ) / denominator j := by
  unfold cost numerator denominator
  push_cast
  rw [show -(j:ℝ)/2 = j*(-1/2:ℝ) by ring, exp_nat_mul]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le expHalf j) (by positivity))
    (by positivity))
  rw [div_pow]
  apply le_of_eq
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma rounding (a b d : ℕ) :
    (a:ℝ)*((b:ℝ)/d) ≤ (↑(a*b*1000000000000/d+1 : ℕ):ℝ)/1000000000000 := by
  by_cases h : d=0
  · simp [h]
  have hd : 0 < d := Nat.pos_of_ne_zero h
  have hh : a*b*1000000000000 < (a*b*1000000000000/d+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast hh.le

lemma shortPair (c : Fin 3) (p : Pair) (h : Q c p < 70) : p ∈ W ×ˢ W := by
  have hc : (Q c p : ℤ) < 70 := by exact_mod_cast h
  rw [qint] at hc
  simp only [W,mem_product,mem_Icc]
  have aux (x y : ℤ) (hy : x^2+x*y+y^2+shift c*(x+y) < 70) : -12 ≤ x ∧ x ≤ 12 := by
    unfold shift at hy
    split at hy <;> constructor <;> by_contra! hbad <;>
      nlinarith [sq_nonneg (x+2*y), sq_nonneg (x+2*y+1), sq_nonneg (x+13), sq_nonneg (x-13)]
  exact ⟨aux _ _ hc, aux p.2 p.1 (by linarith)⟩

lemma short (U : Finset Pt) (hu : U = box W) (p : Pt) (h : J p < 70) : p ∈ U := by
  subst U
  rcases p with ⟨c,p,q,r⟩
  simp only [J] at h
  simp only [box,mem_product,mem_univ,true_and]
  exact ⟨mem_product.mp <| shortPair c p (by omega), mem_product.mp <| shortPair c q (by omega), mem_product.mp <| shortPair c r (by omega)⟩

lemma smallSub (S U : Finset Pt) (j : ℕ) (hj : j ∈ range 70)
    (incl : ∀ p, J p < 70 → p ∈ U) :
    S.filter (fun p => J p = j) ⊆ U.filter (fun p => J p = j) := by
  intro p hp
  have e := (mem_filter.mp hp).2
  exact mem_filter.mpr ⟨incl p (e.trans_lt (mem_range.mp hj)), e⟩

lemma oneShell (j : ℕ) (S : Finset Pt) (hj : j ∈ range 70) :
    ∑ p ∈ S with J p = j, cost (J p) ≤ (units j : ℝ) / 1000000000000 := by
  generalize hu : box W = U
  have sub := smallSub S U j hj (short U hu.symm)
  calc
    _ ≤ ∑ _p ∈ S with J _p = j, (numerator j : ℝ)/denominator j := by
      apply sum_le_sum
      intro p hp
      rw [(mem_filter.mp hp).2]
      exact cost_le j
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ) |>.mpr (card_le_card sub)) (by positivity))
      rw [← hu, count]
      exact rounding _ _ _

lemma near (S : Finset Pt) : ∑ p ∈ S with J p < 70, cost (J p) ≤ 634.238335 := by
  rw [← sum_fiberwise_of_maps_to (g := J) (t := range 70)
    (fun p hp => mem_range.mpr (mem_filter.mp hp).2)]
  apply le_trans (sum_le_sum (fun j hj => oneShell j _ hj))
  rw [← sum_div, ← Nat.cast_sum, ← ns_eq]
  have hh := Nat.cast_le (α := ℝ) |>.mpr numeric
  refine (div_le_div_of_nonneg_right hh (by norm_num)).trans (by norm_num)

lemma allCost (T : Finset ℤ) : ∑ p ∈ box T, cost (J p) ≤ 634.238336 := by
  rw [← sum_filter_add_sum_filter_not (box T) (fun p => J p < 70)]
  apply le_trans (add_le_add (near _) (sum_le_sum (fun p hp =>
    distant _ (le_of_not_gt (mem_filter.mp hp).2))))
  rw [← mul_sum]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => (exp_pos _).le)) (by norm_num))) ?_
  linarith [heat T (1/4) (by norm_num) (by norm_num)]

lemma boxSum (T : Finset ℤ) (hT : 0 ∈ T) :
    ∑ p ∈ box T, 6/((J p:ℝ)^4) ≤ 705.828651 := by
  have hz : (1:ℝ)/64 ≤ ∑ p ∈ box T, if J p = 0 then (1:ℝ)/64 else 0 := by
    have h0 : (0:Pt) ∈ box T := by simp [box, hT]
    apply le_trans _ (single_le_sum (f := fun p => if J p = 0 then (1:ℝ)/64 else 0)
      (fun p _ => by split <;> norm_num) h0)
    rw [show J 0 = 0 by rfl]
    simp
  have h1 : (∑ p ∈ box T, ∫ t : ℝ in 0..1/2, t^3 * exp (-t*J p)) ≤ 143.21188/2 := by
    rw [← intervalIntegral.integral_finsetSum (f := fun p t => t^3 * exp (-t*J p))
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply le_trans (intervalIntegral.integral_mono_on (g := fun _ => 143.21188)
      (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (continuous_const.intervalIntegrable _ _) ?_)
    · rw [intervalIntegral.integral_const,smul_eq_mul]; norm_num
    intro t ht
    rw [← mul_sum]
    rcases ht.1.eq_or_lt with e|e
    · subst t; norm_num
    · exact heat T t e ht.2
  have h2 := sum_congr (s₁ := box T) rfl (fun p _ => energy (J p))
  rw [sum_add_distrib,sum_add_distrib] at h2
  linarith [allCost T]

lemma finBound (S : Finset Pt) :
    ∑ p ∈ S, 6/((J p:ℝ)^4) ≤ 705.828651 := by
  let T := insert (0:ℤ) (S.biUnion fun p =>
    {p.2.1.1,p.2.1.2,p.2.2.1.1,p.2.2.1.2,p.2.2.2.1,p.2.2.2.2})
  apply le_trans _ (boxSum T (mem_insert_self _ _))
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro p hp
  simp only [box,mem_product,mem_univ,true_and]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨p,hp, by simp⟩)

end
end Six

open Real Finset
namespace Six
noncomputable section

abbrev V := Fin 6 → ℤ
abbrev Mat := Matrix (Fin 6) (Fin 6) ℝ
def L : Mat := !![√3/6,0,0,0,0,0;
  1/2,1,0,0,0,0;
  √3/6,0,√3/2,0,0,0;
  1/2,0,1/2,1,0,0;
  √3/6,0,0,0,√3/2,0;
  1/2,0,0,0,1/2,1]
def scale := (8/√3 : ℝ)^((6:ℕ):ℝ)⁻¹
lemma scPos : 0 < scale := by unfold scale; positivity
lemma sc6 : scale^6 = 8/√3 := Real.rpow_inv_natCast_pow (by positivity) (by decide)
lemma det : |(scale • L).det| = 1 := by
  have hl : L.IsLowerTriangular := by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬_ ) h)
  rw [Matrix.det_smul,Matrix.det_of_isLowerTriangular L hl,Fintype.card_fin,sc6]
  norm_num [L,Fin.prod_univ_succ]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  simp only [abs_of_pos (show 0 < √3/6 by positivity), abs_of_pos (show 0 < 8/√3 by positivity)]
  field_simp
  nlinarith
lemma scBound : 705.828651 / (6*scale^8) < 15.293571 := by
  have hs := scPos
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 3 (by positivity)
  have h : (scale^8)^3 = (64:ℝ)^2/9 := by
    rw [← pow_mul, show 8*3 = 6*4 by rfl, pow_mul, sc6, div_pow,
       show (√3)^4 = ((√3)^2)^2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mul_pow,mul_pow,h]
  norm_num

def enc (z : V) : Pt :=
  let d := (z 0+1)/3
  let c : Fin 3 := if z 0 = 3*d then 0 else if z 0 = 3*d+1 then 1 else 2
  let a : ℤ → ℤ := fun n => if c = 2 then -(n+d) else n+d
  (c,(a 0,a (z 1)),(a (z 2),a (z 3)),(a (z 4),a (z 5)))

set_option maxHeartbeats 800000 in
lemma enc_inj : Function.Injective enc := by
  intro x y h
  unfold enc at h
  dsimp only at h
  split_ifs at h <;> norm_num at h <;>
    funext i <;> fin_cases i <;> norm_num <;> omega

def F (x y : ℝ) := 3/4*x^2 + (y+x/2)^2
lemma R_eq (c : Fin 3) (a b : ℤ) :
    R c (a,b) = F ((a:ℝ)+(shift c:ℝ)/3) ((b:ℝ)+(shift c:ℝ)/3) := by
  rw [qr,F]
  ring

lemma Renc (k x y : ℤ) :
    let d := (k+1)/3
    let c : Fin 3 := if k = 3*d then 0 else if k = 3*d+1 then 1 else 2
    let a : ℤ → ℤ := fun n => if c = 2 then -(n+d) else n+d
    R c (a x,a y) = F ((x:ℝ)+k/3) ((y:ℝ)+k/3) := by
  dsimp only
  rw [R_eq]
  generalize hd : (k+1)/3 = d
  by_cases e : k = 3*d
  · simp [e,shift,F]
  by_cases e' : k = 3*d+1
  · simp [e',shift,F]; ring
  have e'' : k = 3*d-1 := by omega
  simp only [ite_eq_right e,ite_eq_right e']
  simp [e'',shift,F]; ring

lemma jenc (z : V) : (J (enc z) : ℝ) =
    F (0+(z 0:ℝ)/3) ((z 1:ℝ)+z 0/3) +
    F ((z 2:ℝ)+z 0/3) ((z 3:ℝ)+z 0/3) +
    F ((z 4:ℝ)+z 0/3) ((z 5:ℝ)+z 0/3) := by
  unfold enc
  dsimp only
  rw [jr]
  have h := Renc (z 0) 0 (z 1)
  simp only [Int.cast_zero] at h
  rw [h, Renc (z 0) (z 2) (z 3), Renc (z 0) (z 4) (z 5)]

set_option maxHeartbeats 800000 in
lemma lengthSq (z : V) :
    ∑ i, ((scale • L).mulVec (fun j => (z j:ℝ)) i)^2 = scale^2 * (J (enc z) : ℝ) := by
  rw [jenc,Matrix.smul_mulVec]
  norm_num [Pi.smul_apply,smul_eq_mul,L,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,F]
  ring_nf
  simp only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  ring

end
end Six

open Six Finset

theorem Conjectures.Goldbach.Anon14Upper : (by
  classical
  exact
    let E := fun (B : Matrix (Fin 6) (Fin 6) ℝ) (z : Fin 6 → ℤ) =>
      ((∑ i, (B.mulVec (fun j => (z j : ℝ)) i)^2)^4)⁻¹
    ∃ B : Matrix (Fin 6) (Fin 6) ℝ, |B.det| = 1 ∧ Summable (E B) ∧ (∑' z, E B z) < 15.293571) := by
  classical
  let E := fun (B : Matrix (Fin 6) (Fin 6) ℝ) (z : Fin 6 → ℤ) =>
      ((∑ i, (B.mulVec (fun j => (z j : ℝ)) i)^2)^4)⁻¹
  let B := scale • L
  have hn : 0 ≤ E B := fun z => by unfold E; positivity
  have bound (S : Finset V) :
      ∑ z ∈ S, E B z ≤ 705.828651 / (6*scale^8) := by
    have hs := scPos
    rw [le_div_iff₀ (by positivity), sum_mul]
    have h := finBound (S.image enc)
    rw [sum_image enc_inj.injOn] at h
    refine le_trans (sum_le_sum ?_) h
    intro z _
    unfold E B
    rw [lengthSq, mul_pow, ← pow_mul, show 2*4 = 8 by rfl, mul_inv_rev]
    apply le_of_eq
    field_simp
  exact ⟨B, Six.det, summable_of_sum_le hn bound, lt_of_le_of_lt
    (Real.tsum_le_of_sum_le hn bound) scBound⟩
