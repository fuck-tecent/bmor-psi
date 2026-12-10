import Mathlib

/-!
# Heath-Brown's identity for the von Mangoldt function

Work in the Dirichlet convolution ring. Multiplication by the logarithm
is a derivation, so weighting the second block of j factors brings down
the factor j. The remainder in the binomial identity is supported above
the cutoff. Finally, expand powers of finite sums of point masses to
recover the two boxes in the statement.
-/

open ArithmeticFunction Finset

namespace HBExpansion
noncomputable section

private abbrev AF := ArithmeticFunction ℝ
private abbrev Z : AF := (zeta : AF)

private def atom (d : ℕ) (x : ℝ) : AF :=
  ⟨fun n => if d = n ∧ n ≠ 0 then x else 0, by simp⟩

private lemma atom_apply (d : ℕ) (x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    atom d x n = if d = n then x else 0 := by simp [atom, hn]

private lemma atom_mul (d e : ℕ) (x y : ℝ) :
    atom d x * atom e y = atom (d*e) (x*y) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [ArithmeticFunction.mul_apply, atom_apply _ _ hn]
  have h0 (p : ℕ × ℕ) (hp : p ≠ (d,e)) : atom d x p.1 * atom e y p.2 = 0 := by
    simp only [atom, ArithmeticFunction.coe_mk]
    split_ifs with h h' <;> first | exact (hp (Prod.ext h.1.symm h'.1.symm)).elim | simp
  split_ifs with h
  · have hd : d ≠ 0 := left_ne_zero_of_mul (h ▸ hn : d*e ≠ 0)
    have he : e ≠ 0 := right_ne_zero_of_mul (h ▸ hn : d*e ≠ 0)
    rw [sum_eq_single_of_mem (d,e) (Nat.mem_divisorsAntidiagonal.mpr ⟨h,hn⟩)
      (fun p _ hp => h0 p hp)]
    simp [atom,hd,he]
  · exact sum_eq_zero fun p hp => h0 p (by
      rintro rfl
      exact h (Nat.mem_divisorsAntidiagonal.mp hp).1)

private lemma prod_atom {ι : Type*} (s : Finset ι) (d : ι → ℕ) (x : ι → ℝ) :
    (∏ i ∈ s, atom (d i) (x i)) = atom (∏ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    ext n
    by_cases h : n = 0
    · simp [h]
    simp only [ArithmeticFunction.one_apply, atom_apply _ _ h, eq_comm (a:=n) (b:=1)]
  | @insert i s hi ih => rw [prod_insert hi, ih, prod_insert hi, prod_insert hi, atom_mul]

private def block (r : ℕ) (w : ℕ → ℝ) : AF := ∑ d ∈ Icc 1 r, atom d (w d)

private lemma block_apply (r : ℕ) (w : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (hr : n ≤ r) :
    block r w n = w n := by
  have h : n ∈ Icc 1 r := mem_Icc.mpr ⟨hn,hr⟩
  unfold block
  rw [show (∑ i ∈ Icc 1 r, atom i (w i)) n = ∑ i ∈ Icc 1 r, atom i (w i) n by simp]
  simp only [atom_apply _ _ hn.ne',sum_ite_eq', ite_eq_left h]

private lemma eval_sum {ι : Type*} (s : Finset ι) (f : ι → AF) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by simp

private def L : AF →+ AF where
  toFun f := ⟨fun n => f n * Real.log n, by simp⟩
  map_zero' := by ext; simp
  map_add' f g := by
    ext n
    exact add_mul (f n) (g n) (Real.log n)

private lemma L_apply (f : AF) (n : ℕ) : L f n = f n * Real.log n := rfl

private lemma L_atom (d : ℕ) (x : ℝ) : L (atom d x) = atom d (x*Real.log d) := by
  ext n
  by_cases hn : n = 0
  · simp [hn]
  rw [L_apply, atom_apply _ _ hn, atom_apply _ _ hn]
  split <;> simp_all

private lemma box (j X n : ℕ) (hn : 0 < n) (w : ℕ → ℝ) :
    (block X w ^ j * L (block n (fun _ => 1) ^ j)) n =
      ∑ p ∈ ((Fintype.piFinset (fun _ : Fin j => Icc 1 X)).product
        (Fintype.piFinset (fun _ : Fin j => Icc 1 n))).filter (fun p =>
          (∏ i, p.1 i)*(∏ i, p.2 i) = n),
        (∏ i, w (p.1 i)) * Real.log (∏ i, (p.2 i : ℝ)) := by
  rw [block, block, sum_pow', sum_pow', map_sum, sum_mul_sum, sum_filter]
  erw [sum_product]
  simp only [eval_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [prod_atom _ p (fun i => w (p i)), prod_atom _ q (fun _ => 1), prod_const_one,
    L_atom, atom_mul, atom_apply _ _ hn.ne', one_mul, Nat.cast_prod]

private lemma L_mul (f g : AF) : L (f*g) = L f * g + f * L g := by
  ext n
  change L (f*g) n = (L f * g) n + (f * L g) n
  rw [L_apply, ArithmeticFunction.mul_apply, Finset.sum_mul,
    ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨he,hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have hd : p.1 * p.2 ≠ 0 := he.trans_ne hne
  rw [L_apply, L_apply, ← he, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast left_ne_zero_of_mul hd)
      (by exact_mod_cast right_ne_zero_of_mul hd)]
  ring

private lemma L_zeta (j : ℕ) : L (Z ^ j) = (j:AF) * (Z ^ j * vonMangoldt) := by
  have hz : L Z = Z * vonMangoldt := by
    rw [mul_comm, vonMangoldt_mul_zeta]
    ext n
    by_cases hn : n = 0
    · simp [hn]
    simp [L_apply, zeta_apply, hn, ArithmeticFunction.log_apply]
  induction j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    ext n
    by_cases h : n = 1 <;> simp [L_apply, h]
  | succ j ih => rw [pow_succ, L_mul, ih, hz, Nat.cast_succ]; ring

private lemma mul_local {n : ℕ} {f g u v : AF}
    (hf : ∀ m, m ≤ n → f m = g m) (hu : ∀ m, m ≤ n → u m = v m) :
    (f*u) n = (g*v) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨he,hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  have ha := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (show p.1 ∣ n from ⟨_,he.symm⟩)
  have hb := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (show p.2 ∣ n from ⟨p.1, by rw [mul_comm,he]⟩)
  rw [hf _ ha, hu _ hb]

private lemma zeta_cut (n j : ℕ) (m : ℕ) (hm : m ≤ n) :
    (block n (fun _ => 1) ^ j) m = (Z ^ j) m := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ]
    refine mul_local (fun r hr => ih r (hr.trans hm)) ?_
    intro r hr
    by_cases h : r = 0
    · simp [h]
    rw [block_apply _ _ (Nat.pos_of_ne_zero h) (hr.trans hm)]
    simp [zeta_apply,h]

private lemma eval_cast (j : ℕ) (f : AF) (n : ℕ) : ((j:AF) * f) n = (j:ℝ) * f n := by
  rw [← nsmul_eq_mul]
  change j • (f n) = _
  rw [nsmul_eq_mul]

private lemma box_scale (j n : ℕ) (f : AF) :
    (f ^ j * L (block n (fun _ => 1) ^ j)) n =
      (j : ℝ) * (((f*Z)^j * vonMangoldt) n) := by
  calc
    _ = (f^j * L (Z^j)) n := by
      apply mul_local (fun _ _ => rfl)
      intro m hm
      rw [L_apply,L_apply,zeta_cut n j m hm]
    _ = _ := by
      rw [L_zeta, ← eval_cast, mul_pow]
      congr 1
      ring

private def M (X : ℕ) := block X (fun d => (moebius d : ℝ))

private lemma rem_zero (X n : ℕ) (hn : n ≤ X) : (1-M X*Z) n = 0 := by
  have h : (M X * Z) n = ((moebius:AF)*Z) n := by
    refine mul_local ?_ (fun _ _ => rfl)
    intro m hm
    by_cases h : m = 0
    · simp [h]
    exact block_apply X _ (Nat.pos_of_ne_zero h) (hm.trans hn)
  change (1:AF) n - (M X * Z) n = 0
  rw [h, coe_moebius_mul_coe_zeta, sub_self]

private lemma vanishes {x y n : ℕ} {f g : AF}
    (hf : ∀ i, i < x → f i = 0) (hg : ∀ i, i < y → g i = 0)
    (hn : n < x*y) : (f*g) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  intro p hp
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rcases lt_or_ge p.1 x with h|h
  · rw [hf _ h, zero_mul]
  · have hl : p.2 < y := by
      by_contra! h'
      exact hn.not_ge (he ▸ Nat.mul_le_mul h h')
    rw [hg _ hl, mul_zero]

private lemma remainder (X k n : ℕ) (hn : n < X^k) :
    ((1 - M X * Z)^k * vonMangoldt) n = 0 := by
  have h (j m : ℕ) (hm : m < X^j) : ((1 - M X * Z)^j) m = 0 := by
    induction j generalizing m with
    | zero => simp only [pow_zero] at hm ⊢; simp [show m = 0 by omega]
    | succ j ih =>
      rw [pow_succ] at hm ⊢
      exact vanishes ih (fun i hi => rem_zero X i hi.le) hm
  refine vanishes (h k) (y:=1) ?_ (by simpa using hn)
  intro i hi
  simp [show i = 0 by omega]

private lemma eval_sign (j : ℕ) (f : AF) (n : ℕ) :
    ((-1:AF)^j * f) n = (-1:ℝ)^j * f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : (-1:AF)^(j+1)*f = -((-1:AF)^j*f) := by ring
    rw [step, pow_succ]
    change -(((-1:AF)^j*f) n) = _
    rw [ih]
    ring

private lemma expansion (X k n : ℕ) (hn : n < X^k) :
    vonMangoldt n = ∑ j ∈ Icc 1 k,
      (-1:ℝ)^(j-1) * (k.choose j : ℝ) * (((M X*Z)^j * vonMangoldt) n) := by
  have h := remainder X k n hn
  rw [sub_eq_neg_add, add_pow, sum_range_succ', pow_zero, one_pow, one_mul,
    Nat.choose_zero_right, Nat.cast_one, add_mul, one_mul, sum_mul, one_mul] at h
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  change ((∑ j ∈ range k, _ : AF) n) + vonMangoldt n = 0 at h
  rw [eval_sum] at h
  rw [eq_neg_of_add_eq_zero_right h, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, add_comm 1 j, Nat.add_sub_cancel, neg_pow (M X * Z)]
  have hmul (a b c d : AF) : a*b*c*d = a*(c*(b*d)) := by ring
  rw [hmul, eval_sign, eval_cast, pow_succ]
  ring

end
end HBExpansion

open HBExpansion

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.HeathBrown1982GeneralizedVaughanIdentity : (letI := Classical.propDecidable;
∀ k X n : ℕ, 1 ≤ k → 1 ≤ X → 1 ≤ n → n < X ^ k →
  ArithmeticFunction.vonMangoldt n =
    Finset.sum (Finset.Icc 1 k) (fun j : ℕ =>
      (((-1 : ℝ) ^ (j - 1)) * ((Nat.choose k j : ℕ) : ℝ) / (j : ℝ)) *
        Finset.sum
          (((Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 X)).product
            (Fintype.piFinset (fun _ : Fin j => Finset.Icc 1 n))).filter (fun mn =>
              Finset.prod Finset.univ mn.1 * Finset.prod Finset.univ mn.2 = n))
          (fun mn =>
            (Finset.prod Finset.univ (fun i : Fin j => ((ArithmeticFunction.moebius (mn.1 i) : ℤ) : ℝ))) *
              Real.log (Finset.prod Finset.univ (fun i : Fin j => (mn.2 i : ℝ)))))) := by

  intro k X n _ _ hn hnX
  rw [expansion X k n hnX]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (show 0 < j from (Finset.mem_Icc.mp hj).1)
  have hbox := box j X n hn (fun d => (ArithmeticFunction.moebius d : ℝ))
  rw [box_scale] at hbox
  have hterm := congrArg (((-1:ℝ)^(j-1) * (k.choose j : ℝ) / j) * ·) hbox
  rw [← mul_assoc, div_mul_cancel₀ _ hj'] at hterm
  unfold M
  convert! hterm using 1
  congr!
