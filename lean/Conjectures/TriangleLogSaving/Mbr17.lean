import Mathlib
noncomputable section
namespace T17
open Finset Filter Topology
def d (r j : ℕ) : ℝ := ((2*r-j).choose r : ℝ) / 2^(2*r-j)
def c (r j : ℕ) : ℝ := ∑ k ∈ Ico j (r+1), d r k
lemma dz {r j : ℕ} (h : r < j) (hr : 0 < r) : d r j = 0 := by
  simp [d, Nat.choose_eq_zero_of_lt (show 2*r-j < r by omega)]
lemma cz {r j : ℕ} (h : r < j) : c r j = 0 := by
  simp [c, Ico_eq_empty_of_le (show r+1 ≤ j by omega)]
lemma cs {r j : ℕ} (h : j ≤ r) : c r j = d r j + c r (j+1) := by
  unfold c
  rw [sum_eq_sum_Ico_succ_bot (by omega : j < r+1)]
lemma cs' (r j : ℕ) (hr : 0 < r) : c r j = d r j + c r (j+1) := by
  by_cases h : j ≤ r
  · exact cs h
  · rw [cz (by omega : r < j), dz (by omega : r < j) hr, cz (by omega : r < j+1), add_zero]
lemma ds (r j : ℕ) (h : j ≤ r) :
    2*d (r+1) (j+1) - d (r+1) (j+2) = d r j := by
  unfold d
  rw [show 2*(r+1)-(j+1) = (2*r-j)+1 by omega,
    show 2*(r+1)-(j+2) = 2*r-j by omega, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring
lemma cr (r j : ℕ) : 2*c (r+1) (j+1) - c (r+1) (j+2) = c r j := by
  by_cases h : j ≤ r
  · rw [cs h, cs (show j+1 ≤ r+1 by omega)]
    linarith only [ds r j h, cr r (j+1), cs' (r+1) (j+2) (by omega)]
  · rw [cz (by omega : r+1 < j+1), cz (by omega : r+1 < j+2), cz (by omega : r < j)]
    ring
termination_by r+1-j

lemma dr {r j : ℕ} (h : j ≤ r) (hr : 0 < r) :
    (2*(r:ℝ)-j)*d r (j+1) = 2*(r-j:ℝ)*d r j := by
  let n := 2*r-(j+1)
  have e : 2*r-j = n+1 := by unfold n; omega
  have a := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n r)
  rw [← e, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : r ≤ 2*r-j),
    Nat.cast_sub (by omega : j ≤ 2*r)] at a
  push_cast at a
  unfold d
  rw [show 2*r-(j+1) = n from rfl, e, pow_succ]
  change _ * ((n.choose r : ℝ) / 2^n) = _
  rw [e] at a
  field_simp
  linarith
lemma c0 (r : ℕ) : c r 0 = 1 := by
  induction r with
  | zero => norm_num [c,d, ← range_eq_Ico]
  | succ r ih =>
    have t := dr (r := r+1) (j := 0) (by omega) (by omega)
    simp only [Nat.cast_zero,sub_zero] at t
    have e := mul_left_cancel₀ (by positivity : 2*((r+1:ℕ):ℝ) ≠ 0) t
    linarith only [e, cr r 0, ih, cs' (r+1) 0 (by omega), cs' (r+1) 1 (by omega)]

def T (n : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range (n+1), (n.choose j : ℝ)*f j
lemma step (n : ℕ) (f : ℕ → ℝ) :
    T (n+1) f = T n f + T n (fun j => f (j+1)) := by
  unfold T
  rw [sum_range_succ']
  simp_rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
  rw [sum_add_distrib]
  have e := sum_range_succ' (fun j => (n.choose j : ℝ)*f j) (n+1)
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n+1)] at e
  simp only [Nat.cast_zero,zero_mul,add_zero] at e
  rw [e, Nat.choose_zero_right,Nat.choose_zero_right]
  abel
lemma two (n : ℕ) (f : ℕ → ℝ) :
    T (n+2) f = T n f + T n (fun j => 2*f (j+1)+f (j+2)) := by
  rw [step, step, step n (fun j => f (j+1))]
  unfold T
  simp_rw [mul_add, ← mul_assoc, mul_comm _ (2:ℝ), mul_assoc, sum_add_distrib, ← mul_sum]
  ring
def u (r j : ℕ) := (-1:ℝ)^j*c r j
lemma invT (r i : ℕ) (h : i ≤ r) : T (2*i) (u r) = if i = 0 then 1 else 0 := by
  induction i generalizing r with
  | zero => simp [T,u,c0]
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [Nat.mul_succ, two, ih _ (by omega)]
      have e : (fun j => 2*u (r+1) (j+1)+u (r+1) (j+2)) = fun j => -u r j := by
        funext j
        unfold u
        rw [← cr r j,pow_add,pow_add]
        ring
      rw [e, show T (2*i) (fun j => -u r j) = -T (2*i) (u r) by simp [T], ih r (by omega)]
      simp
lemma uniqueT (r : ℕ) (f : ℕ → ℝ) (hz : ∀ j, r < j → f j = 0)
    (ht : ∀ i, i ≤ r → T (2*i) f = 0) : ∀ j, f j = 0 := by
  induction r generalizing f with
  | zero =>
    rintro (_|j)
    · simpa [T] using ht 0 le_rfl
    · exact hz _ (by omega)
  | succ r ih =>
    have e := ih (fun j => 2*f (j+1)+f (j+2))
      (fun j hj => by rw [hz _ (by omega), hz _ (by omega)]; ring)
      (fun i hi => by
        have a := ht (i+1) (by omega)
        rwa [Nat.mul_succ,two,ht i (by omega),zero_add] at a)
    rintro (_|j)
    · simpa [T] using ht 0 (by omega)
    · suffices ∀ k j : ℕ, r+1 ≤ j+k → f (j+1) = 0 from this (r+1) j (by omega)
      intro k
      induction k with
      | zero => exact fun j h => hz _ (by omega)
      | succ k hk =>
        intro j h
        linarith only [e j,hk (j+1) (by omega)]
lemma truncT (n r : ℕ) (f : ℕ → ℝ) (hz : ∀ j, r < j → f j = 0) :
    T n f = ∑ j : Fin (r+1), (n.choose j.val : ℝ)*f j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℝ)*f j)]
  rcases le_total n r with h|h
  · exact sum_subset (range_mono (Nat.succ_le_succ h)) fun j _ hj => by
      simp only [mem_range] at hj
      simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]
  · exact (sum_subset (range_mono (Nat.succ_le_succ h)) fun j _ hj => by
      simp only [mem_range] at hj
      simp [hz j (by omega)]).symm
def A (r : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ := Matrix.of fun j i => (2*i.val).choose j.val
lemma onto (r : ℕ) : Function.Surjective (A r).mulVec := by
  rw [Matrix.mulVec_surjective_iff_isUnit, ← Matrix.vecMul_injective_iff_isUnit]
  intro x y he
  let f := fun j : ℕ => if h : j < r+1 then x ⟨j,h⟩ - y ⟨j,h⟩ else 0
  have hz : ∀ j, r < j → f j = 0 := fun j hj => by simp only [f,dite_eq_right (show ¬j < r+1 by omega)]
  have ht : ∀ i, i ≤ r → T (2*i) f = 0 := by
    intro i hi
    rw [truncT _ r f hz]
    have t := congrFun he ⟨i,by omega⟩
    simp [Matrix.vecMul,dotProduct,A] at t
    simp only [f,dite_eq_left (Fin.isLt _),mul_sub,sum_sub_distrib,sub_eq_zero]
    simpa only [mul_comm] using t
  funext j
  simpa only [f,dite_eq_left j.isLt,sub_eq_zero] using uniqueT r f hz ht j.val

lemma dp (r j : ℕ) : 0 ≤ d r j := by unfold d; positivity
lemma cp (r j : ℕ) : 0 ≤ c r j := sum_nonneg fun k _ => dp r k
lemma upper (r j : ℕ) (hr : 0 < r) (hj : 0 < j) :
    (j:ℝ)*c r j ≤ (2*(r:ℝ)-j)*d r j := by
  by_cases h : j ≤ r
  · have t := upper r (j+1) hr (by omega)
    push_cast at t
    rw [cs h]
    linarith only [t,dr h hr,cp r (j+1),dp r (j+1)]
  · rw [cz (by omega : r < j),dz (by omega : r < j) hr]; simp
termination_by r+1-j
lemma lower (r j : ℕ) (hr : 36 ≤ r) :
    (10*(r:ℝ)-9*j-54)*d r j ≤ 2*r*c r j := by
  by_cases h : j ≤ r
  · have t := lower r (j+1) hr
    push_cast at t
    have hr' : (36:ℝ) ≤ r := by exact_mod_cast hr
    have hj : (j:ℝ) ≤ r := by exact_mod_cast h
    have a : 0 < 2*(r:ℝ)-j := by linarith
    have b : 0 ≤ (3*(j:ℝ)-2*r)^2 + 54*j-18*(r-j) := by
      by_cases q : (r:ℝ) ≤ 4*j
      · nlinarith [sq_nonneg (3*(j:ℝ)-2*r)]
      · nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)-36 by linarith) (show 0 ≤ (r:ℝ) by positivity),
          mul_nonneg (show 0 ≤ (r:ℝ)-3*j by linarith) (show 0 ≤ 3*(r:ℝ)-3*j by linarith)]
    rw [cs h]
    apply le_of_mul_le_mul_left _ a
    linarith only [mul_le_mul_of_nonneg_left t a.le, mul_nonneg b (dp r j),
      congrArg (fun x : ℝ => (10*(r:ℝ)-9*j-63)*x) (dr h (by omega))]
  · rw [cz (by omega : r < j),dz (by omega : r < j) (by omega)]; simp
termination_by r+1-j

def B (r j : ℕ) := (r.choose j : ℝ)*2^j
def D (r : ℕ) := d r 0
def N (r j : ℕ) : ℝ := (2*r).choose j
lemma bd (r j : ℕ) (h : j ≤ r) : N r j*d r j = D r * B r j := by
  have e := Nat.choose_mul (show r ≤ 2*r-j by omega) (n := 2*r)
  rw [Nat.choose_symm (by omega : j ≤ 2*r),
    show 2*r-r = r by omega, show 2*r-j-r = r-j by omega, Nat.choose_symm h] at e
  have t := congrArg (Nat.cast : ℕ → ℝ) e
  push_cast at t
  unfold N D d B
  rw [Nat.sub_zero,show (2:ℝ)^(2*r) = 2^(2*r-j)*2^j by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
  field_simp
  linarith
lemma bs (r : ℕ) : ∑ j ∈ range (r+1), B r j = 3^r := by
  simpa [B,mul_comm] using (add_pow (2:ℝ) 1 r).symm.trans (by norm_num : ((2:ℝ)+1)^r = 3^r)
lemma br (r j : ℕ) : ((j:ℝ)+1)*B (r+1) (j+1) = 2*(r+1:ℝ)*B r j := by
  have a : (r+1).choose (j+1)*(j+1) = r.choose j*(r+1) := by
    rw [Nat.choose_succ_succ,add_mul,Nat.choose_succ_right_eq]
    by_cases h : j ≤ r
    · rw [← Nat.left_distrib, show j+1+(r-j) = r+1 by omega]
    · simp [Nat.choose_eq_zero_of_lt (by omega : r < j)]
  have t := congrArg (Nat.cast : ℕ → ℝ) a
  push_cast at t
  unfold B
  rw [pow_succ]
  linarith only [congrArg (fun x : ℝ => x*2^j) t]
lemma bm (r : ℕ) : ∑ j ∈ range (r+1), (j:ℝ)*B r j = 2*r*3^r/3 := by
  cases r with
  | zero => simp
  | succ r =>
    rw [sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,br,← mul_sum,bs,Nat.cast_zero,zero_mul]
    ring

lemma np (r j : ℕ) : 0 ≤ N r j := by unfold N; positivity
lemma bp (r j : ℕ) : 0 ≤ B r j := by unfold B; positivity
def S (r : ℕ) := ∑ j ∈ range (r+1), N r j*c r j
lemma sl (r : ℕ) (hr : 36 ≤ r) :
    (2-27/(r:ℝ))*(D r*3^r) ≤ S r := by
  have a : ∀ j ∈ range (r+1), D r*((10*(r:ℝ)-54)*B r j - 9*((j:ℝ)*B r j)) ≤
      2*r*(N r j*c r j) := by
    intro j hj
    rw [mem_range] at hj
    have e := bd r j (by omega)
    linarith only [mul_le_mul_of_nonneg_left (lower r j hr) (np r j),
      congrArg (fun x : ℝ => (10*r-9*j-54)*x) e]
  have t := sum_le_sum a
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum,bs,bm,← mul_sum] at t
  have h : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  unfold S
  field_simp
  linarith
lemma su1 (r j : ℕ) (h : j ≤ r) (hj : 0 < j) :
    ((r:ℝ)+2)*(N r j*c r j + D r*B r j) ≤
    D r*(((r:ℝ)+2)*B (r+1) (j+1)+2*B (r+2) (j+2)) := by
  have a := mul_le_mul_of_nonneg_left (upper r j (by omega) hj) (np r j)
  have e : (j:ℝ)*(N r j*c r j + D r*B r j) ≤ 2*r*(D r*B r j) := by
    rw [← bd r j h]
    linarith
  have p : (1:ℝ) ≤ j := by exact_mod_cast hj
  have q : 0 ≤ D r := dp _ _
  have g := br (r+1) (j+1)
  push_cast at g
  have b := br r j
  have f : (j:ℝ)*(((j:ℝ)+1)*(j+2))*(((r:ℝ)+2)*B (r+1) (j+1)+2*B (r+2) (j+2)) =
      j*(r+2:ℝ)*(j+6)*(2*(r+1)*B r j) := by
    rw [show (j:ℝ)+1+1 = j+2 by ring, show (r:ℝ)+1+1 = r+2 by ring] at g
    linarith only [congrArg (fun x : ℝ => 2*j*(j+1)*x) g,
      congrArg (fun x : ℝ => j*(r+2)*(j+6)*x) b]
  apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ)*((j+1)*(j+2)) by positivity)
  rw [← mul_assoc _ (D r), mul_right_comm _ (D r), f]
  have z : ((j:ℝ)+1)*(j+2)*r ≤ j*(j+6)*(r+1:ℝ) := by
    nlinarith [mul_nonneg (show 0 ≤ 3*(j:ℝ)-2 by linarith) (Nat.cast_nonneg (α := ℝ) r)]
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ ((j:ℝ)+1)*(j+2)*(r+2) by positivity),
    mul_le_mul_of_nonneg_right z (show 0 ≤ 2*((r:ℝ)+2)*D r*B r j from by have := bp r j; positivity)]
lemma su (r : ℕ) :
    S r - 1 ≤ (2+20/((r:ℝ)+2))*(D r*3^r) := by
  have a := sum_le_sum (s := range r) (fun j hj => su1 r (j+1) (mem_range.mp hj) (by omega))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at a
  have t := bs r
  have v := bs (r+1)
  have w := bs (r+2)
  rw [sum_range_succ'] at t
  rw [sum_range_succ',sum_range_succ'] at v
  rw [sum_range_succ',sum_range_succ',sum_range_succ'] at w
  have y : B r 0 = 1 := by simp [B]
  rw [y] at t
  have q : 0 ≤ D r := dp _ _
  have l : D r ≤ D r*3^r := le_mul_of_one_le_right q (one_le_pow₀ (by norm_num))
  have ll : (r:ℝ)+1 ≤ 3^r := by
    clear a t v w y q l
    induction r with
    | zero => norm_num
    | succ r ih => push_cast; rw [pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) r]
  unfold S
  rw [sum_range_succ', c0, show N r 0 = 1 by simp [N]]
  have vv : ∑ j ∈ range r, B (r+1) (j+1+1) ≤ 3^(r+1) := by
    linarith [bp (r+1) 0,bp (r+1) 1]
  have ww : ∑ j ∈ range r, B (r+2) (j+1+2) ≤ 3^(r+2) := by
    linarith [bp (r+2) 0,bp (r+2) 1,bp (r+2) 2]
  field_simp
  rw [pow_succ] at vv
  rw [pow_add] at ww
  linarith only [a,congrArg (fun x : ℝ => ((r:ℝ)+2)*D r*x) t,
    mul_le_mul_of_nonneg_left vv (show 0 ≤ ((r:ℝ)+2)*D r by positivity),
    mul_le_mul_of_nonneg_left ww q, l,mul_le_mul_of_nonneg_left ll q,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) q]

def R (r : ℕ) := Real.sqrt (Real.pi*r)
lemma wall (r : ℕ) : D r ^ 2 * (2*r+1) * Real.Wallis.W r = 1 := by
  have t := congrArg (Nat.cast : ℕ → ℝ)
    (Nat.choose_mul_factorial_mul_factorial (show r ≤ 2*r by omega))
  rw [show 2*r-r = r by omega] at t
  push_cast at t
  rw [Real.Wallis.W_eq_factorial_ratio,D,d,Nat.sub_zero,show 4*r = 2*r*2 by omega,pow_mul (2:ℝ) (2*r) 2]
  have h : (0:ℝ) < (2*r).factorial := by positivity
  field_simp
  rw [← t]
  ring
lemma limD : Tendsto (fun r : ℕ => D r * R r) atTop (𝓝 1) := by
  have i : Tendsto (fun r : ℕ => 1/(r:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have a : Tendsto (fun r : ℕ => Real.pi / ((2+1/(r:ℝ))*Real.Wallis.W r))
      atTop (𝓝 (Real.pi / ((2+0)*(Real.pi/2)))) :=
    tendsto_const_nhds.div ((tendsto_const_nhds.add i).mul Real.Wallis.tendsto_W_nhds_pi_div_two)
      (by positivity)
  rw [show Real.pi / ((2+0)*(Real.pi/2)) = 1 by field_simp; ring] at a
  have b := a.sqrt
  rw [Real.sqrt_one] at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  have p := Real.Wallis.W_pos r
  have q : (0:ℝ) < r := by exact_mod_cast hr
  have g : 0 ≤ D r := dp _ _
  have z : Real.pi / ((2+1/(r:ℝ))*Real.Wallis.W r) = (D r * R r)^2 := by
    rw [mul_pow,R,Real.sq_sqrt (by positivity)]
    field_simp
    linarith only [wall r]
  rw [z,R,Real.sqrt_sq (mul_nonneg g (Real.sqrt_nonneg _))]
lemma small : Tendsto (fun r : ℕ => R r / 3^r) atTop (𝓝 0) := by
  have t := tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num)
  have a := (t.const_mul Real.pi).sqrt
  rw [mul_zero,Real.sqrt_zero] at a
  apply a.congr
  intro r
  rw [pow_one,one_div,inv_pow,show (9:ℝ) = 3^2 by norm_num,← pow_mul,mul_comm 2 r,pow_mul,
    ← mul_assoc,← div_eq_mul_inv, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rfl
lemma bounds (ε : ℝ) (he : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    (2-ε)*3^r ≤ (S r-1)*R r ∧ (S r-1)*R r ≤ (2+ε)*3^r := by
  have i : Tendsto (fun r : ℕ => 27/(r:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have j : Tendsto (fun r : ℕ => 20/((r:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have a := (((tendsto_const_nhds (x := (2:ℝ))).sub i).mul limD).sub small
  have b := ((tendsto_const_nhds (x := (2:ℝ))).add j).mul limD
  filter_upwards [eventually_ge_atTop 36,
    a.eventually (lt_mem_nhds (show 2-ε < (2-0)*1-0 by linarith)),
    b.eventually (gt_mem_nhds (show (2+0)*1 < 2+ε by linarith))] with r hr ha hb
  change 2-ε < (2-27/(r:ℝ))*(D r*R r)-R r/3^r at ha
  change (2+20/((r:ℝ)+2))*(D r*R r) < 2+ε at hb
  have p : 0 ≤ R r := Real.sqrt_nonneg _
  rw [lt_sub_iff_add_lt,add_comm,← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)] at ha
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_right (sl r hr) p]
  · linarith only [mul_le_mul_of_nonneg_right (su r) p,
      mul_lt_mul_of_pos_right hb (show (0:ℝ) < 3^r by positivity)]

variable {r : ℕ}
abbrev V (r : ℕ) := Fin (r+1) → ℝ
def ok (x : V r) := (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1
def M (x : V r) (j : Fin (r+1)) :=
  (∑ i, x i * ((2*i.val).choose j.val : ℝ))/N r j.val
def E (x y : V r) :=
  univ.sup' univ_nonempty (fun j => |M x j - M y j|)
def w (r : ℕ) (j : Fin (r+1)) := if j = 0 then 0 else N r j.val*c r j.val
lemma npos (j : Fin (r+1)) : 0 < N r j.val := by
  unfold N
  exact_mod_cast Nat.choose_pos (by omega : j.val ≤ 2*r)
lemma wp (j : Fin (r+1)) : 0 ≤ w r j := by
  unfold w
  split
  · exact le_rfl
  · exact mul_nonneg (np _ _) (cp _ _)
lemma ws (r : ℕ) : ∑ j, w r j = S r - 1 := by
  have t : S r = ∑ j : Fin (r+1), N r j.val*c r j.val :=
    (Fin.sum_univ_eq_sum_range (fun j => N r j*c r j) _).symm
  rw [t,eq_sub_iff_add_eq]
  have z : (1:ℝ) = ∑ j : Fin (r+1), if j = 0 then (1:ℝ) else 0 := by simp
  rw [z,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j = 0
  · simp [w,h,c0,N]
  · simp [w,h]
lemma inversion (x : V r) :
    ∑ j : Fin (r+1), u r j.val * (N r j.val * M x j) = x 0 := by
  unfold M
  simp_rw [mul_div_cancel₀ _ (npos _).ne',mul_sum]
  rw [sum_comm]
  have a (i : Fin (r+1)) :
      ∑ j : Fin (r+1), u r j.val * (x i * ((2*i.val).choose j.val : ℝ)) =
        x i * T (2*i.val) (u r) := by
    rw [truncT _ r _ (fun j h => by simp [u,cz h]),mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [a, invT r _ (Nat.le_of_lt_succ (Fin.isLt _)), Fin.val_eq_zero_iff]
  simp
lemma identity (x y : V r) (hx : ok x) (hy : ok y) :
    x 0-y 0 = ∑ j : Fin (r+1), w r j * ((-1:ℝ)^j.val*(M x j-M y j)) := by
  rw [← inversion x,← inversion y,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j = 0
  · simp [h,w,M,N,hx.2,hy.2]
  · rw [w,ite_eq_right h,u]
    ring
lemma major (x y : V r) (hx : ok x) (hy : ok y) :
    |x 0-y 0| ≤ (S r-1)*E x y := by
  rw [identity x y hx hy,← ws,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_of_nonneg (wp j),abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact mul_le_mul_of_nonneg_left (le_sup' (fun k => |M x k-M y k|) (mem_univ j)) (wp j)
lemma realize (r : ℕ) :
    ∃ x y : V r, ok x ∧ ok y ∧ ∃ t : ℝ, 0 < t ∧
      ∀ j : Fin (r+1), M x j-M y j = if j = 0 then 0 else (-1:ℝ)^j.val*t := by
  obtain ⟨z,hz⟩ := onto r (fun j => if j = 0 then 0 else N r j.val*(-1:ℝ)^j.val)
  have hz' (j : Fin (r+1)) :
      ∑ i, z i * ((2*i.val).choose j.val : ℝ) =
      if j = 0 then 0 else N r j.val*(-1:ℝ)^j.val := by
    simpa only [Matrix.mulVec,dotProduct,A,Matrix.of_apply,mul_comm] using congrFun hz j
  have z0 : ∑ i, z i = 0 := by simpa using hz' 0
  let y : V r := fun i => |z i|+1
  let s := ∑ i, y i
  have yp (i) : 0 < y i := by unfold y; positivity
  have sp : 0 < s := sum_pos (fun i _ => yp i) univ_nonempty
  refine ⟨fun i => (z i+y i)/s, fun i => y i/s, ⟨fun i => div_nonneg ?_ sp.le, ?_⟩,
    ⟨fun i => (div_pos (yp i) sp).le, ?_⟩, 1/s, by positivity, ?_⟩
  · unfold y
    linarith [neg_le_abs (z i)]
  · rw [← sum_div,sum_add_distrib,z0,zero_add]
    exact div_self sp.ne'
  · rw [← sum_div]
    exact div_self sp.ne'
  · intro j
    unfold M
    rw [← sub_div,← sum_sub_distrib]
    simp_rw [← sub_mul,← sub_div,add_sub_cancel_right,div_mul_eq_mul_div,← sum_div,hz']
    split
    · simp
    · have := npos j
      field_simp
lemma sharp (r : ℕ) (hr : 1 ≤ r) :
    ∃ x y : V r, ok x ∧ ok y ∧ 0 < E x y ∧ (S r-1)*E x y ≤ |x 0-y 0| := by
  obtain ⟨x,y,hx,hy,t,ht,h⟩ := realize r
  have f (j : Fin (r+1)) : |M x j-M y j| = if j = 0 then 0 else t := by
    rw [h]; split <;> simp [abs_mul,abs_pow,abs_of_pos ht]
  have e : E x y = t := by
    apply le_antisymm
    · apply sup'_le
      intro j _
      rw [f]; split <;> linarith
    · let j : Fin (r+1) := ⟨1,by omega⟩
      have g : j ≠ 0 := by simp [j]
      exact (show t ≤ |M x j-M y j| by rw [f,ite_eq_right g]).trans
        (le_sup' (fun k => |M x k-M y k|) (mem_univ j))
  refine ⟨x,y,hx,hy,e.symm ▸ ht,?_⟩
  apply le_trans _ (le_abs_self _)
  rw [identity x y hx hy,e,← ws,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  rw [h]
  split
  · rename_i g
    simp [w,g]
  · rw [← mul_assoc ((-1:ℝ)^j.val),← mul_pow]
    simp

end T17
end

theorem Conjectures.TriangleLogSaving.Mbr17 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
let ok := fun P : Fin (r+1) → ℝ => (∀ i, 0 ≤ P i) ∧ (∑ i, P i) = 1
let B := fun (P : Fin (r+1) → ℝ) (j : ℕ) =>
 (∑ i, P i * (Nat.choose (2*i.val) j : ℝ))/(Nat.choose (2*r) j : ℝ)
let err := fun P Q => Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (inferInstance : Nonempty (Fin (r+1))))
 (fun j : Fin (r+1) => |B P j.val - B Q j.val|)
let W := fun P Q : Fin (r+1) → ℝ => |P 0-Q 0| * Real.sqrt (Real.pi*r)
(∀ P Q, ok P → ok Q → W P Q ≤ (2+ε)*(3:ℝ)^r*err P Q) ∧
∃ P Q, ok P ∧ ok Q ∧ 0 < err P Q ∧ (2-ε)*(3:ℝ)^r*err P Q ≤ W P Q) := by
  intro ε he
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (T17.bounds ε he)
  refine ⟨max 1 n, le_max_left _ _, ?_⟩
  intro r hr
  obtain ⟨lo,hi⟩ := hn r ((le_max_right _ _).trans hr)
  have p : 0 ≤ T17.R r := Real.sqrt_nonneg _
  constructor
  · intro x y hx hy
    have q : 0 ≤ T17.E x y :=
      (abs_nonneg _).trans (Finset.le_sup' (fun j => |T17.M x j-T17.M y j|) (Finset.mem_univ 0))
    calc
      _ ≤ ((T17.S r-1)*T17.E x y)*T17.R r :=
        mul_le_mul_of_nonneg_right (T17.major x y hx hy) p
      _ = (T17.S r-1)*T17.R r*T17.E x y := mul_right_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hi q
  · obtain ⟨x,y,hx,hy,hp,h⟩ := T17.sharp r ((le_max_left _ _).trans hr)
    refine ⟨x,y,hx,hy,hp,?_⟩
    calc
      _ ≤ (T17.S r-1)*T17.R r*T17.E x y := mul_le_mul_of_nonneg_right lo hp.le
      _ = ((T17.S r-1)*T17.E x y)*T17.R r := mul_right_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h p
