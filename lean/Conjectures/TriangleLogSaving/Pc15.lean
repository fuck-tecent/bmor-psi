import Mathlib

namespace BlockPhase
open Finset Real
noncomputable section

def y (m i : ℕ) := Real.pi * (2*(i:ℝ) + ((i/m:ℕ):ℝ)) / ((m:ℝ)^2)
def D (m i j : ℕ) := y m i - y m j
def K (t : ℝ) := 4/(4+t^2)
def phase (m : ℕ) (t : ℝ) := Real.cos ((m:ℝ)^2*t)
def entry (m i j : ℕ) := K (D m i j) * phase m (D m i j)
def shift (m : ℕ) := Real.pi * (2*(m:ℝ)+1) / (m:ℝ)^2

lemma second (x d : ℝ) : |2*K x-K (x+d)-K (x-d)| ≤ 2*d^2 := by
  let A := 4+x^2
  let B := 4+(x+d)^2
  let C := 4+(x-d)^2
  have ha : 4 ≤ A := by unfold A; nlinarith
  have hb : 4 ≤ B := by unfold B; nlinarith
  have hc : 4 ≤ C := by unfold C; nlinarith
  have ha0 : 0 < A := by linarith
  have hb0 : 0 < B := by linarith
  have hc0 : 0 < C := by linarith
  have h : 2*K x-K (x+d)-K (x-d) =
      8*d^2*(4-3*x^2+d^2)/(A*B*C) := by
    change 2*(4/A)-4/B-4/C = _
    field_simp
    unfold A B C
    ring
  have h1 : |4-3*x^2+d^2| ≤ 2*(B+C) := by
    unfold B C
    rw [abs_le]
    constructor <;> nlinarith
  have h2 : 8*(B+C) ≤ A*B*C := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc),
      mul_le_mul_of_nonneg_right ha (show 0 ≤ B*C by positivity)]
  rw [h,abs_div,abs_of_pos (by positivity : 0 < A*B*C),div_le_iff₀ (by positivity),
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 8*d^2)]
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg d),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg d)]

lemma paired (m k : ℕ) (f : ℕ → ℝ) (a : ℝ) (h : ∀ i, |f i + f (i+m)| ≤ a) :
    |∑ i ∈ range (k*(m+m)), f i| ≤ (k:ℝ)*m*a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add]
    apply (abs_add_le _ _).trans
    rw [sum_range_add, ← sum_add_distrib]
    have u : |∑ i ∈ range m, (f (k*(m+m)+i) + f (k*(m+m)+(m+i)))| ≤ (m:ℝ)*a := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i ∈ range m, a := by
          refine sum_le_sum fun i _ => ?_
          rw [show k*(m+m)+(m+i) = k*(m+m)+i+m by omega]
          exact h _
        _ = _ := by simp
    push_cast
    linarith

lemma shift_y (m i : ℕ) (hm : 0 < m) : y m (i+m) = y m i + shift m := by
  unfold y shift
  rw [Nat.add_div_right _ hm]
  push_cast
  ring

lemma flip (m : ℕ) (hm : 0 < m) (x : ℝ) : phase m (x+shift m) = -phase m x := by
  unfold phase
  rw [show (m:ℝ)^2*(x+shift m) = ((m:ℝ)^2*x+Real.pi) + (m:ℝ)*(2*Real.pi) by
    unfold shift; field_simp; ring, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]

lemma four (m : ℕ) (hm : 0 < m) (i j : ℕ) :
    |(entry m i j + entry m (i+m) j) +
      (entry m i (j+m) + entry m (i+m) (j+m))| ≤ 2*(shift m)^2 := by
  have u : D m (i+m) j = D m i j + shift m := by unfold D; rw [shift_y m i hm]; ring
  have v : D m i (j+m) = D m i j - shift m := by unfold D; rw [shift_y m j hm]; ring
  have w : D m (i+m) (j+m) = D m i j := by
    unfold D; rw [shift_y m i hm,shift_y m j hm]; ring
  have l : phase m (D m i j - shift m) = -phase m (D m i j) := by
    have z := flip m hm (D m i j - shift m)
    rw [sub_add_cancel] at z
    rw [z, neg_neg]
  unfold entry
  rw [w,u,v,flip m hm,l]
  have e := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ((m:ℝ)^2*D m i j))
    (abs_nonneg (2*K (D m i j)-K (D m i j+shift m)-K (D m i j-shift m)))
  rw [mul_one, ← abs_mul] at e
  refine le_trans ?_ (e.trans (second _ _))
  apply le_of_eq
  unfold phase
  congr 1
  ring

lemma total (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    |∑ i ∈ range (m^2), ∑ j ∈ range (m^2), entry m i j| ≤
      (18*Real.pi^2)*(m:ℝ)^2 := by
  obtain ⟨k,hk⟩ := he
  have e : m^2 = k*(m+m) := by rw [hk]; ring
  rw [e]
  refine (paired m k _ ((k:ℝ)*m*(2*(shift m)^2)) ?_).trans ?_
  · intro i
    rw [← sum_add_distrib]
    exact paired m k _ _ (four m (by omega) i)
  · have h : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hm0 : (0:ℝ) < m := by linarith
    have hk' : (k:ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
    have hs : (m:ℝ)*shift m ≤ 3*Real.pi := by
      unfold shift
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hm0.le) (sub_nonneg.mpr h)]
    have h0 : 0 ≤ shift m := by unfold shift; positivity
    calc
      _ = 2*(k:ℝ)^2*((m:ℝ)*shift m)^2 := by ring
      _ ≤ 2*(m:ℝ)^2*(3*Real.pi)^2 := by gcongr
      _ = _ := by ring
lemma near (m r i : ℕ) (hm : 0 < m) :
    1 - 2*((((i+r)/m:ℕ):ℝ)-((i/m:ℕ):ℝ)) ≤ phase m (D m (i+r) i) := by
  have h : i/m ≤ (i+r)/m := Nat.div_le_div_right (show i ≤ i+r by omega)
  rcases h.eq_or_lt with e|e
  · have c : (m:ℝ)^2*D m (i+r) i = (r:ℝ)*(2*Real.pi) := by
      unfold D y
      rw [← e]
      push_cast
      field_simp
      ring
    rw [phase,c,Real.cos_nat_mul_two_pi,e]
    norm_num
  · have q : ((i/m:ℕ):ℝ)+1 ≤ (((i+r)/m:ℕ):ℝ) := by exact_mod_cast e
    unfold phase
    linarith [Real.neg_one_le_cos ((m:ℝ)^2 * D m (i+r) i)]

lemma average (m r : ℕ) (hm : 2 ≤ m) (hr : r ≤ m) :
    |(∑ i ∈ range (m^2-r), phase m (D m (i+r) i))/(m:ℝ)^2-1| ≤ 3*r/(m:ℝ) := by
  have hm0 : 0 < m := by omega
  have hp : (0:ℝ) < m := by positivity
  have hr2 : r ≤ m^2 := hr.trans (by nlinarith)
  let n := m^2-r
  let f := fun i : ℕ => ((i/m:ℕ):ℝ)
  have tel : (∑ i ∈ range n, (f (i+r)-f i)) ≤ (r:ℝ)*m := by
    have E := sum_range_add f r n
    rw [Nat.add_comm r n, sum_range_add f n r] at E
    have b : (∑ i ∈ range r, f (n+i)) ≤ (r:ℝ)*m := by
      calc
        _ ≤ ∑ _i ∈ range r, (m:ℝ) := by
          apply sum_le_sum
          intro i hi
          have h := mem_range.mp hi
          unfold f
          exact_mod_cast Nat.div_le_of_le_mul (by unfold n; rw [← sq]; omega)
        _ = _ := by simp
    have pos : 0 ≤ ∑ i ∈ range r, f i := sum_nonneg fun _ _ => Nat.cast_nonneg _
    simp only [add_comm r] at E
    rw [sum_sub_distrib]
    linarith
  let g := fun i => phase m (D m (i+r) i)
  have lb : (n:ℝ)-2*((r:ℝ)*m) ≤ ∑ i ∈ range n, g i := by
    have u : (∑ i ∈ range n, (1-2*(f (i+r)-f i))) ≤ ∑ i ∈ range n, g i :=
      sum_le_sum fun i _ => near m r i hm0
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one] at u
    linarith
  have ub : (∑ i ∈ range n, g i) ≤ (n:ℝ) := by
    simpa using (sum_le_sum (s:=range n) (f:=g) (g:=fun _ => (1:ℝ))
      (fun i _ => Real.cos_le_one _))
  have en : (n:ℝ) = (m:ℝ)^2-r := by unfold n; rw [Nat.cast_sub hr2,Nat.cast_pow]
  have hu : (r:ℝ) ≤ (r:ℝ)*m :=
    le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm0)
  change |(∑ i ∈ range n, g i)/(m:ℝ)^2-1| ≤ _
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

end
end BlockPhase
open BlockPhase



theorem Conjectures.TriangleLogSaving.Pc15 : (let y := fun m i : ℕ =>
 (Real.pi * (2*(i:ℝ) + ((i/m:ℕ):ℝ))) / ((m:ℝ)^2)
let D := fun m i j : ℕ => y m i - y m j
let F := fun m : ℕ => ∑ i ∈ Finset.range (m^2), ∑ j ∈ Finset.range (m^2),
  4/(4+(D m i j)^2)*Real.cos ((m:ℝ)^2*D m i j)
(∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → Even m → |F m| ≤ C*(m:ℝ)^2) ∧
(∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 2 ≤ M ∧ ∀ m : ℕ, M ≤ m → Even m →
 |(∑ i ∈ Finset.range (m^2-r), Real.cos ((m:ℝ)^2*D m (i+r) i)) /
    (m:ℝ)^2 - 1| ≤ ε)) := by

  constructor
  · exact ⟨18*Real.pi^2, by positivity, total⟩
  intro r hr ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (3*(r:ℝ)/ε)
  refine ⟨max 2 (max r k), le_max_left _ _, ?_⟩
  intro m hm _
  refine (average m r (by omega) (by omega)).trans ?_
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm ε]
  exact (div_le_iff₀ hε).mp (hk.le.trans (by exact_mod_cast (show k ≤ m by omega)))
