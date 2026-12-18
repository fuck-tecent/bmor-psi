import Mathlib

/-!
## A counterexample to the proposed lower threshold

The lower digits use the odd steps 2^(j+1) − 1. Each upper digit is a
Littlewood block of length 48 whose first six moments vanish. Move each
negative term up by one integer so that all the signs agree with parity.
In these high digits the phase error from that unit move is small enough
to retain sixth-order decay uniformly throughout the test interval.

The strict gain in the quadratic logarithmic exponent is possible because
48 < 2^6. Separating by parity after translation and reflection gives two
equally large symmetric sets, with maximal separation at pi.
-/

noncomputable section
namespace Layers
open Finset Filter Topology
open scoped Classical

def E (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
def F (X : Finset ℤ) (t : ℝ) := (∑ x ∈ X, E (t*x))/(X.card:ℂ)
def a := 1/(2*Real.log 2)
def sym (m : ℕ) (X : Finset ℤ) := X.Nonempty ∧ 4*X.card ≥ m ∧
  ∀ x ∈ X, x ≠ 0 ∧ |x| ≤ (m:ℤ) ∧ -x ∈ X
def ok (m : ℕ) (X Y : Finset ℤ) :=
  sym m X ∧ sym m Y ∧ X.card = Y.card ∧ ‖F X Real.pi-F Y Real.pi‖ ≥ 1/4

def D (n : ℕ) : ℕ := 2^(30*n+1)
def M (n : ℕ) := D n * 48^n
def lo (j : ℕ) : ℕ := 2^(j+1)-1
def move (b : ℕ) : ℕ :=
  if b ∈ ({2,3,4,5,7,8,14,17,18,19,22,23,24,25,28,29,30,33,39,40,42,43,44,45} : Finset ℕ)
  then 0 else 1
def hi (n j b : ℕ) : ℕ := D n * 48^j * b + move b

def term (t : ℝ) (i : ℕ) : ℂ := (-1:ℂ)^i * E (t*i)
def low (j : ℕ) (t : ℝ) : ℂ := 1 + term t (lo j)
def high (n j : ℕ) (t : ℝ) : ℂ := ∑ b ∈ range 48, term t (hi n j b)
def amplitude (n : ℕ) (t : ℝ) : ℂ :=
  (∏ j ∈ range (30*n), low j t) * ∏ j ∈ range n, high n j t

end Layers
end

noncomputable section
namespace Layers.Pack
open Finset Filter Topology
open scoped Classical

lemma term_add (t : ℝ) (i j : ℕ) :
    term t (i+j) = term t i * term t j := by
  unfold term E
  rw [Nat.cast_add, mul_add, Complex.ofReal_add, mul_add, Complex.exp_add, pow_add]
  ring

def join (S : Finset ℕ) (d : ℕ) (w : ℕ → ℕ) :=
  (S ×ˢ range d).image (fun p => p.1 + w p.2)

def Narrow (S : Finset ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ x ∈ S, ∀ i j : ℕ, i < j → x + w i < w j

lemma unique {S : Finset ℕ} {w : ℕ → ℕ} (h : Narrow S w) (d : ℕ) :
    Set.InjOn (fun p => p.1 + w p.2) (↑(S ×ˢ range d) : Set (ℕ × ℕ)) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy hxy
  change x+w i = y+w j at hxy
  rcases lt_trichotomy i j with hl|he|hg
  · have hh := h x (mem_product.mp hx).1 i j hl
    omega
  · subst j
    exact Prod.ext (Nat.add_right_cancel hxy) rfl
  · have hh := h y (mem_product.mp hy).1 j i hg
    omega

lemma join_size {S : Finset ℕ} {w : ℕ → ℕ} (h : Narrow S w) (d : ℕ) :
    (join S d w).card = S.card * d := by
  rw [join, card_image_of_injOn (unique h d), card_product, card_range]

lemma join_sum {S : Finset ℕ} {w : ℕ → ℕ} (h : Narrow S w) (d : ℕ) (t : ℝ) :
    (∑ x ∈ join S d w, term t x) =
    (∑ x ∈ S, term t x) * (∑ i ∈ range d, term t (w i)) := by
  rw [join, sum_image (unique h d), sum_product, sum_mul]
  exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => term_add _ _ _

def bits : ℕ → Finset ℕ
  | 0 => {0}
  | j+1 => join (bits j) 2 (fun i => lo j * i)

lemma span_bits {j x : ℕ} (hx : x ∈ bits j) : x + 2 + j ≤ 2^(j+1) := by
  induction j generalizing x with
  | zero => simp only [bits, mem_singleton] at hx; omega
  | succ j ih =>
    obtain ⟨⟨x,i⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hx,hi⟩ := mem_product.mp hp
    have hh := ih hx
    have h2 : i < 2 := mem_range.mp hi
    change x + lo j * i + 2 + (j+1) ≤ 2^(j+1+1)
    rw [pow_succ 2 (j+1)]
    unfold lo
    interval_cases i <;> simp only [mul_one,mul_zero] <;> omega

lemma bits_fit (j : ℕ) : Narrow (bits j) (fun i => lo j * i) := by
  intro x hx i k h
  have ht := span_bits hx
  have hl : lo j*(i+1) ≤ lo j*k := Nat.mul_le_mul_left (lo j) h
  rw [Nat.mul_succ] at hl
  change x + lo j * i < lo j * k
  have : x < lo j := by unfold lo; omega
  omega

lemma bits_size (j : ℕ) : (bits j).card = 2^j := by
  induction j with
  | zero => simp [bits]
  | succ j ih => rw [bits, join_size (bits_fit j), ih, pow_succ]

lemma term_zero (t : ℝ) : term t 0 = 1 := by simp [term, E]

lemma bits_sum (j : ℕ) (t : ℝ) :
    (∑ x ∈ bits j, term t x) = ∏ i ∈ range j, low i t := by
  induction j with
  | zero => simp [bits, term_zero]
  | succ j ih =>
    rw [bits, join_sum (bits_fit j), ih, prod_range_succ]
    simp only [sum_range_succ, sum_range_zero, mul_zero, term_zero, zero_add, mul_one, low]

def packed (n : ℕ) : ℕ → Finset ℕ
  | 0 => bits (30*n)
  | j+1 => join (packed n j) 48 (hi n j)

lemma move_one (i : ℕ) : move i ≤ 1 := by unfold move; split <;> decide

lemma span_pack {n j x : ℕ} (hx : x ∈ packed n j) :
    x + 2 + 30*n ≤ D n * 48^j + j := by
  induction j generalizing x with
  | zero => rw [pow_zero, mul_one, add_zero]; exact span_bits hx
  | succ j ih =>
    obtain ⟨⟨x,i⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hx,hi'⟩ := mem_product.mp hp
    have hh := ih hx
    have hi48 : i < 48 := mem_range.mp hi'
    have ht := Nat.mul_le_mul_left (D n * 48^j) (show i ≤ 47 by omega)
    have hm := move_one i
    change x + (D n * 48^j * i + move i) + 2 + 30*n ≤ D n * 48^(j+1) + (j+1)
    rw [pow_succ, ← mul_assoc]
    omega

lemma pack_fit {n j : ℕ} (hj : j ≤ n) : Narrow (packed n j) (hi n j) := by
  intro x hx i k h
  have hh := span_pack hx
  have ht := Nat.mul_le_mul_left (D n * 48^j) h
  rw [Nat.mul_succ] at ht
  have hm := move_one i
  unfold hi
  omega

lemma pack_size {n j : ℕ} (hj : j ≤ n) : (packed n j).card = 2^(30*n)*48^j := by
  induction j with
  | zero => rw [packed,bits_size,pow_zero,mul_one]
  | succ j ih =>
    have h : j ≤ n := by omega
    rw [packed,join_size (pack_fit h),ih h,pow_succ 48 j,mul_assoc]

lemma pack_sum {n j : ℕ} (hj : j ≤ n) (t : ℝ) :
    (∑ x ∈ packed n j, term t x) =
    (∏ i ∈ range (30*n), low i t) * (∏ i ∈ range j, high n i t) := by
  induction j with
  | zero => rw [packed, bits_sum, range_zero, prod_empty, mul_one]
  | succ j ih =>
    have h : j ≤ n := by omega
    rw [packed, join_sum (pack_fit h), ih h, prod_range_succ, mul_assoc]
    rfl


end Layers.Pack
end

noncomputable section
namespace Layers.Pack
open Finset Filter Topology
open scoped Classical

def pos (x : ℕ) : ℤ := ↑(x+1 : ℕ)
def neg (x : ℕ) : ℤ := -pos x

def mirror (S : Finset ℕ) := S.image pos ∪ S.image neg

lemma pos_inj : Function.Injective pos := by
  intro x y h
  unfold pos at h
  omega

lemma neg_inj : Function.Injective neg := fun _ _ h => pos_inj (neg_injective h)

lemma separated (S : Finset ℕ) : Disjoint (S.image pos) (S.image neg) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  obtain ⟨y,_,he⟩ := mem_image.mp hz'
  unfold neg pos at he
  omega

def cloud (n : ℕ) := mirror (packed n n)

lemma size (n : ℕ) : (cloud n).card = M n := by
  unfold cloud mirror M D
  rw [card_union_of_disjoint (separated _), card_image_of_injective _ pos_inj,
    card_image_of_injective _ neg_inj, pack_size le_rfl, pow_succ 2 (30*n)]
  ring

lemma reflected {n : ℕ} {z : ℤ} (hz : z ∈ cloud n) : -z ∈ cloud n := by
  rcases mem_union.mp hz with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨x,hx,rfl⟩))
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨x,hx,(neg_neg _).symm⟩))

lemma inside {n : ℕ} {z : ℤ} (hz : z ∈ cloud n) : z ≠ 0 ∧ |z| ≤ (M n:ℤ) := by
  unfold M
  rw [abs_le]
  rcases mem_union.mp hz with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have := span_pack hx
    unfold pos
    omega
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have := span_pack hx
    unfold neg pos
    omega

def twisted (t : ℝ) (z : ℤ) := (-1 : ℂ)^z.natAbs * E (t*z)
def signal (n : ℕ) (t : ℝ) := ∑ z ∈ cloud n, twisted t z

lemma signal_eq (n : ℕ) (t : ℝ) :
    signal n t = amplitude n t * term t 1 + amplitude n (-t) * term (-t) 1 := by
  have hp (x : ℕ) : twisted t (pos x) = term t x * term t 1 := by
    rw [← term_add]
    simp only [twisted, pos, term, Int.natAbs_natCast, Int.cast_natCast]
  have hm (x : ℕ) : twisted t (neg x) = term (-t) x * term (-t) 1 := by
    rw [← term_add]
    simp only [twisted, neg, pos, term, Int.natAbs_neg, Int.natAbs_natCast,
      Int.cast_neg, Int.cast_natCast, mul_neg, neg_mul]
  unfold signal cloud mirror
  rw [sum_union (separated _), sum_image pos_inj.injOn, sum_image neg_inj.injOn]
  simp_rw [hp, hm]
  rw [← sum_mul, ← sum_mul, pack_sum le_rfl, pack_sum le_rfl]
  rfl

lemma term_norm (t : ℝ) : ‖term t 1‖ = 1 := by
  simp [term, E, mul_comm Complex.I]

lemma signal_bound (n : ℕ) (t : ℝ) :
    ‖signal n t‖ ≤ ‖amplitude n t‖ + ‖amplitude n (-t)‖ := by
  rw [signal_eq]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, term_norm, term_norm]; ring)

lemma cancel {n : ℕ} (hn : 1 ≤ n) : signal n 0 = 0 := by
  have hl : low 0 0 = 0 := by norm_num [low, lo, term, E]
  have ha : amplitude n 0 = 0 := by
    unfold amplitude
    rw [prod_eq_zero (mem_range.mpr (show 0 < 30*n by omega)) hl, zero_mul]
  rw [signal_eq, neg_zero, ha, zero_mul, zero_add]


end Layers.Pack
end

noncomputable section
namespace Layers.Pack
open Finset Filter Topology
open scoped Classical

def X (n : ℕ) := (cloud n).filter fun z => Even z.natAbs
def Y (n : ℕ) := (cloud n).filter fun z => ¬ Even z.natAbs

lemma signed_sum (n : ℕ) (t : ℝ) :
    signal n t = (∑ z ∈ X n, E (t*z)) - ∑ z ∈ Y n, E (t*z) := by
  have hx : (∑ z ∈ X n, twisted t z) = ∑ z ∈ X n, E (t*z) := by
    refine sum_congr rfl fun z hz => ?_
    have h : Even z.natAbs := (mem_filter.mp hz).2
    rw [twisted, h.neg_one_pow, one_mul]
  have hy : (∑ z ∈ Y n, twisted t z) = - ∑ z ∈ Y n, E (t*z) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun z hz => ?_
    have h : Odd z.natAbs := Nat.not_even_iff_odd.mp (mem_filter.mp hz).2
    rw [twisted, h.neg_one_pow, neg_one_mul]
  unfold X at hx
  unfold Y at hy
  rw [signal, ← sum_filter_add_sum_filter_not (cloud n) (fun z => Even z.natAbs), hx, hy, sub_eq_add_neg]
  rfl

lemma count (n : ℕ) : (X n).card + (Y n).card = M n :=
  (card_filter_add_card_filter_not (s := cloud n) (fun z => Even z.natAbs)).trans (size n)

lemma equal_size {n : ℕ} (hn : 1 ≤ n) : (X n).card = (Y n).card := by
  have h := (signed_sum n 0).symm.trans (cancel hn)
  have he : ((X n).card:ℂ) - (Y n).card = 0 := by simpa [E] using h
  exact_mod_cast sub_eq_zero.mp he

lemma phase (z : ℤ) : E (Real.pi*z) = (-1:ℂ)^z.natAbs := by
  have he (x : ℕ) : E (Real.pi*(x:ℝ)) = (-1:ℂ)^x := by
    unfold E
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, show
      Complex.I * ((Real.pi : ℂ)*x) = (x:ℂ) * ((Real.pi:ℂ)*Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  cases z with
  | ofNat x => simpa using he x
  | negSucc x =>
    have h : E (-(Real.pi*((x+1:ℕ):ℝ))) = ((-1:ℂ)^(x+1))⁻¹ := by
      rw [← he]
      simp [E, Complex.exp_neg]
    rw [show Int.negSucc x = -((x+1:ℕ):ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast,
      Int.cast_neg, Int.cast_natCast, mul_neg, h, ← inv_pow, inv_neg, inv_one]

lemma phase_sum (n : ℕ) : signal n Real.pi = (M n : ℂ) := by
  have h : ∀ z : ℤ, twisted Real.pi z = 1 := by
    intro z
    rw [twisted, phase, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  simp [signal, h, size]

lemma diff {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    F (X n) t - F (Y n) t = signal n t / (X n).card := by
  rw [F, F, ← equal_size hn, ← sub_div, signed_sum]

lemma valid {n : ℕ} (hn : 1 ≤ n) : ok (M n) (X n) (Y n) := by
  have h := equal_size hn
  have c := count n
  have hm : 0 < M n := by unfold M D; positivity
  have hx : 0 < (X n).card := by omega
  refine ⟨⟨card_pos.mp hx, by omega, ?_⟩, ⟨card_pos.mp (by omega), by omega, ?_⟩, h, ?_⟩
  · intro z hz
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    exact ⟨(inside hz).1,(inside hz).2,mem_filter.mpr ⟨reflected hz,by simpa using hp⟩⟩
  · intro z hz
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    exact ⟨(inside hz).1,(inside hz).2,mem_filter.mpr ⟨reflected hz,by simpa using hp⟩⟩
  · rw [diff hn, phase_sum, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (X n).card)).mpr
    have hc : ((X n).card:ℝ) + (Y n).card = M n := by exact_mod_cast c
    rw [← h] at hc
    linarith [show (0:ℝ) < (X n).card by exact_mod_cast hx]

lemma norm_F (S : Finset ℤ) (t : ℝ) : ‖F S t‖ ≤ 1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h, F]
  rw [F, norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast card_pos.mpr h), one_mul]
  have hn (x : ℝ) : ‖E x‖ = 1 := by
    rw [E,mul_comm,Complex.norm_exp_ofReal_mul_I]
  exact (norm_sum_le _ _).trans_eq (by simp only [hn, sum_const, nsmul_eq_mul, mul_one])

lemma power_bound {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(F (X n) t)^2 - (F (Y n) t)^2‖ ≤
      2*(‖amplitude n t‖ + ‖amplitude n (-t)‖) := by
  have hx := (valid hn).1.1
  have h1 : (1:ℝ) ≤ (X n).card := by exact_mod_cast card_pos.mpr hx
  rw [sq_sub_sq, norm_mul, diff hn, norm_div, Complex.norm_natCast]
  have h2 := (norm_add_le (F (X n) t) (F (Y n) t)).trans
    (add_le_add (norm_F _ _) (norm_F _ _))
  rw [one_add_one_eq_two] at h2
  exact mul_le_mul h2 ((div_le_self (norm_nonneg _) h1).trans (signal_bound n t))
    (by positivity) (by norm_num)

end Layers.Pack
end

noncomputable section
namespace Layers.MA
open Finset

def coeff (i : ℕ) : ℤ :=
  -(([1,7,26,70,154,294,506,804,1197,1687,2268,2926,3640,4384,5128,5840,6489,7047,7490,7798,7956,7956,7798,7490,7047,6489,5840,5128,4384,3640,2926,2268,1687,1197,804,506,294,154,70,26,7,1]: List ℤ)[i]?.getD 0)

def diff (f : ℕ → ℤ) (i : ℕ) : ℤ := f i - (if i=0 then 0 else f (i-1))
def row : ℕ → ℕ → ℤ
  | 0 => coeff
  | n+1 => diff (row n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma row_end : ∀ i : Fin 48, row 6 i = (-1:ℤ)^move i := by decide +kernel

set_option maxRecDepth 4096 in
lemma row_zero : ∀ i : Fin 6, row i 47 = 0 := by decide +kernel

lemma row_bound : ∀ i : Fin 48, |coeff i| ≤ 8000 := by decide +kernel

def eval (f : ℕ → ℤ) (z : ℂ) : ℂ := ∑ i ∈ range 48, (f i:ℂ)*z^i

lemma eval_diff (f : ℕ → ℤ) (h : f 47 = 0) (z : ℂ) :
    eval (diff f) z = (1-z)*eval f z := by
  have hs : (∑ i ∈ range 48, ((if i=0 then 0 else f (i-1) : ℤ):ℂ)*z^i) =
      z*eval f z := by
    unfold eval
    rw [show 48 = 47+1 by rfl,sum_range_succ',sum_range_succ (fun i => (f i:ℂ)*z^i)]
    simp only [Nat.succ_ne_zero,ite_false,ite_true,Nat.add_sub_cancel,h,Int.cast_zero,
      zero_mul,add_zero,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  unfold eval at *
  simp only [diff,Int.cast_sub,sub_mul,sum_sub_distrib,hs,one_mul]

lemma eval_row (n : ℕ) (hn : n ≤ 6) (z : ℂ) :
    eval (row n) z = (1-z)^n * eval coeff z := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row,eval_diff _ (row_zero ⟨n,hn⟩),ih (by omega),pow_succ',mul_assoc]

lemma block (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ i ∈ range 48, (-1:ℂ)^move i * z^i‖ ≤ 384000 * ‖1-z‖^6 := by
  have h : (∑ i ∈ range 48, (-1:ℂ)^move i * z^i) = eval (row 6) z := by
    apply sum_congr rfl
    intro i hi
    rw [show row 6 i = (-1:ℤ)^move i from row_end ⟨i,mem_range.mp hi⟩]
    push_cast
    rfl
  have hb : ‖eval coeff z‖ ≤ 384000 := by
    unfold eval
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range 48, (8000:ℝ) := by
        apply sum_le_sum
        intro i hi
        rw [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_intCast]
        exact_mod_cast (show |coeff i| ≤ 8000 from row_bound ⟨i,mem_range.mp hi⟩)
      _ = _ := by norm_num
  rw [h,eval_row _ le_rfl,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end Layers.MA
end

noncomputable section
namespace Layers.MA
open Finset

lemma eunit (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

lemma eerr {x : ℝ} (hx : |x| ≤ 1) : ‖E x - 1‖ ≤ 2*|x| := by
  have e : ‖Complex.I * (x:ℂ)‖ = |x| := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  simpa only [E,e] using Complex.norm_exp_sub_one_le (e.le.trans hx)

lemma mp (n : ℕ) : (0:ℝ) < M n := by unfold M D; positivity

lemma low_bd {n j : ℕ} (hj : j < 30*n) {t : ℝ} (ht : |t| ≤ 1/(M n:ℝ)) :
    ‖low j t‖ ≤ 2 * 2^(j+1)/(M n:ℝ) := by
  have hm := mp n
  have hpow : (2:ℝ)^(j+1) ≤ M n := by
    have hs : 2^(j+1) ≤ M n := by
      unfold M D
      apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+1 ≤ 30*n+1))
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast hs
  have hw : |t*(lo j:ℝ)| ≤ 2^(j+1)/(M n:ℝ) := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ lo j by positivity)]
    have hL : (lo j:ℝ) ≤ 2^(j+1) := by exact_mod_cast (Nat.sub_le (2^(j+1)) 1)
    rw [← one_mul ((2:ℝ)^(j+1)),mul_div_right_comm]
    exact mul_le_mul ht hL (by positivity) (by positivity)
  have he : Even (lo j + 1) := by
    rw [lo,Nat.sub_add_cancel (show 1 ≤ 2^(j+1) from Nat.one_le_iff_ne_zero.mpr (by positivity))]
    exact Nat.even_pow.mpr ⟨by decide,by omega⟩
  have hs := he.neg_one_pow (α := ℂ)
  rw [pow_succ,mul_neg_one,neg_eq_iff_eq_neg] at hs
  rw [low,term,hs,neg_one_mul,←sub_eq_add_neg,norm_sub_rev]
  exact (eerr (hw.trans ((div_le_one hm).mpr hpow))).trans
    (by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left hw (by norm_num))

lemma term_hi (n j b : ℕ) (t : ℝ) :
    term t (hi n j b) = ((-1:ℂ)^move b * E (t*(D n * 48^j:ℕ))^b) *
      E (t*move b) := by
  have he : Even (D n * 48^j * b) := by
    have h : Even (D n) := Nat.even_pow.mpr ⟨by decide,by omega⟩
    exact (h.mul_right _).mul_right _
  rw [term,hi,pow_add,he.neg_one_pow,one_mul,E,E,E,←Complex.exp_nat_mul,mul_assoc ((-1:ℂ)^move b),
    ←Complex.exp_add]
  push_cast
  ring_nf

lemma hdiff (n j : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    ‖high n j t - ∑ b ∈ range 48, (-1:ℂ)^move b * E (t*(D n * 48^j:ℕ))^b‖ ≤ 96*|t| := by
  rw [high,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range 48, 2*|t| := by
      apply sum_le_sum
      intro b _
      rw [term_hi,←mul_sub_one,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,
        norm_pow,eunit,one_pow,one_mul,one_mul]
      have hm : move b = 0 ∨ move b = 1 := by unfold move;split <;> simp
      rcases hm with h|h
      · rw [h]
        simp [E]
      · rw [h,Nat.cast_one,mul_one]
        exact eerr ht
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range];norm_num;ring

lemma tiny (n : ℕ) :
    1/(M n:ℝ) ≤ (1/(48:ℝ)^n)^6 := by
  rw [div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  have hb : (48:ℝ)^5 ≤ 2^30 := by norm_num
  unfold M D
  push_cast
  rw [pow_succ,←pow_mul,mul_comm n 5,pow_mul, pow_succ _ (30*n),pow_mul]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by norm_num) hb n).trans (by linarith [show (0:ℝ) ≤ (2^30:ℝ)^n by positivity]))
    (by positivity)

lemma high_bd {n j : ℕ} (hj : j < n) {t : ℝ} (ht : |t| ≤ 1/(M n:ℝ)) :
    ‖high n j t‖ ≤ 25000000 * ((48:ℝ)^j/48^n)^6 := by
  let c := (48:ℝ)^j/48^n
  have h₀ : 0 ≤ c := by unfold c;positivity
  have h₁ : c ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℝ)<48^n)).mpr
    exact pow_le_pow_right₀ (by norm_num) hj.le
  have h₂ : |t| ≤ c^6 := by
    refine ht.trans ((tiny n).trans (pow_le_pow_left₀ (by positivity) ?_ 6))
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  have ht' : |t| ≤ 1 := h₂.trans (pow_le_one₀ h₀ h₁)
  have hs : |t*((D n*48^j:ℕ):ℝ)| ≤ c := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ ((D n*48^j:ℕ):ℝ) by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity)) ?_
    unfold c M D
    push_cast
    field_simp
    exact le_rfl
  let z := E (t*(D n * 48^j:ℕ))
  have hz : ‖1-z‖ ≤ 2*c := by
    rw [norm_sub_rev]
    exact (eerr (hs.trans h₁)).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  let P := ∑ b ∈ range 48, (-1:ℂ)^move b * z^b
  calc
    _ ≤ ‖high n j t - P‖ + ‖P‖ := norm_le_norm_sub_add _ _
    _ ≤ 96*|t| + 384000 * ‖1-z‖^6 := add_le_add (hdiff n j ht') (block z (eunit _))
    _ ≤ 96*c^6 + 384000*(2*c)^6 := by gcongr
    _ ≤ 25000000*c^6 := by linarith [pow_nonneg h₀ 6]

end Layers.MA
end

noncomputable section
namespace Layers.MA
open Finset

def A : ℝ := Real.log 2
def B : ℝ := Real.log 48
def C : ℝ := Real.log 25000000
def L (n : ℕ) : ℝ := Real.log (M n)

lemma LA (n : ℕ) : L n = (30*(n:ℝ)+1)*A+n*B := by
  unfold L M D A B
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  rfl

def loExp (n r : ℕ) : ℝ := ((r:ℝ)^2+3*r)/2*A-r*L n
def hiExp (n r : ℕ) : ℝ := r*C+6*(((r:ℝ)^2-r)/2-r*n)*B

lemma lo_step (n j : ℕ) :
    Real.exp (loExp n (j+1)) = Real.exp (loExp n j) * (2*2^(j+1)/(M n:ℝ)) := by
  have h : loExp n (j+1) = loExp n j + (A+((j+1:ℕ):ℝ)*A-L n) := by
    unfold loExp
    push_cast
    ring
  rw [h,Real.exp_add,Real.exp_sub,Real.exp_add,Real.exp_nat_mul,A,L,
    Real.exp_log (by norm_num),Real.exp_log (mp _)]

lemma hi_step (n j : ℕ) :
    Real.exp (hiExp n (j+1)) =
      Real.exp (hiExp n j) * (25000000*((48:ℝ)^j/48^n)^6) := by
  have h : hiExp n (j+1) = hiExp n j + (C+(↑(6:ℕ):ℝ)*((j:ℝ)*B-n*B)) := by
    unfold hiExp
    push_cast
    ring
  rw [h,Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_sub,Real.exp_nat_mul,
    Real.exp_nat_mul,B,C,Real.exp_log (by norm_num),Real.exp_log (by norm_num)]

lemma lo_prod {n : ℕ} {t : ℝ} (ht : |t| ≤ 1/(M n:ℝ)) (r : ℕ) (hr : r ≤ 30*n) :
    ‖∏ j ∈ range r, low j t‖ ≤ Real.exp (loExp n r) := by
  induction r with
  | zero => simp [loExp]
  | succ j ih =>
    rw [prod_range_succ,norm_mul,lo_step]
    exact mul_le_mul (ih (by omega)) (low_bd hr ht) (norm_nonneg _) (Real.exp_pos _).le

lemma hi_prod {n : ℕ} {t : ℝ} (ht : |t| ≤ 1/(M n:ℝ)) (r : ℕ) (hr : r ≤ n) :
    ‖∏ j ∈ range r, high n j t‖ ≤ Real.exp (hiExp n r) := by
  induction r with
  | zero => simp [hiExp]
  | succ j ih =>
    rw [prod_range_succ,norm_mul,hi_step]
    exact mul_le_mul (ih (by omega)) (high_bd hr ht) (norm_nonneg _) (Real.exp_pos _).le

def cost (n : ℕ) : ℝ := Real.log 8 + (loExp n (30*n)+hiExp n n)

lemma amplitude_bd {n : ℕ} {t : ℝ} (ht : |t| ≤ 1/(M n:ℝ)) :
    8*‖amplitude n t‖ ≤ Real.exp (cost n) := by
  rw [amplitude,norm_mul,cost,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (lo_prod ht _ le_rfl) (hi_prod ht _ le_rfl) (norm_nonneg _)
      (Real.exp_pos _).le) (by norm_num)

end Layers.MA
end

noncomputable section
namespace Layers
open Filter

namespace MA

def gap : ℝ := B*(6*A-B)/(2*A)
def slope : ℝ := 45*A+C-2*B
def base : ℝ := Real.log 8+A/2
def Z : ℝ := 31*A+B
def margin : ℝ := gap/(2*Z^2)

lemma A_pos : 0 < A := Real.log_pos (by norm_num)
lemma B_pos : 0 < B := Real.log_pos (by norm_num)
lemma Z_pos : 0 < Z := add_pos (mul_pos (by norm_num) A_pos) B_pos

lemma gap_pos : 0 < gap := by
  have h : B < 6*A := by
    have ht := Real.log_lt_log (show (0:ℝ) < 48 by norm_num) (show (48:ℝ)<2^6 by norm_num)
    rw [Real.log_pow] at ht
    norm_num at ht
    exact ht
  exact div_pos (mul_pos B_pos (sub_pos.mpr h)) (mul_pos (by norm_num) A_pos)

lemma margin_pos : 0 < margin :=
  div_pos gap_pos (mul_pos (by norm_num) (pow_pos Z_pos 2))

lemma base_pos : 0 < base := add_pos (Real.log_pos (by norm_num)) (half_pos A_pos)

set_option maxHeartbeats 800000 in
lemma cost_eq (n : ℕ) : cost n + a*L n^2 = -gap*(n:ℝ)^2 + slope*n + base := by
  rw [show a = 1/(2*A) by rfl]
  unfold cost slope base gap loExp hiExp
  rw [LA]
  push_cast
  have h := A_pos.ne'
  field_simp
  ring

lemma scaled {n : ℕ} (hn : 1 ≤ (n:ℝ)) : margin*L n^2 ≤ gap/2*(n:ℝ)^2 := by
  have h₀ : 0 ≤ L n := by
    rw [LA]
    have := A_pos
    have := B_pos
    positivity
  have h₁ : L n ≤ Z*n := by
    rw [LA,Z]
    linarith only [mul_le_mul_of_nonneg_left hn A_pos.le]
  calc
    _ ≤ margin*(Z*n)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h₀ h₁ 2) margin_pos.le
    _ = _ := by
      unfold margin
      have h := Z_pos.ne'
      field_simp

lemma cost_lt : ∀ᶠ n : ℕ in atTop, cost n < -(a+margin)*L n^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((slope+base)/(gap/2))
  refine eventually_atTop.mpr ⟨max 1 N,?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn₁
  have h2 := (div_lt_iff₀ (half_pos gap_pos)).mp
    (hN.trans_le (show (N:ℝ) ≤ (n:ℝ) by exact_mod_cast hn₂))
  have h3 := mul_lt_mul_of_pos_right h2 (by linarith : (0:ℝ) < n)
  linarith only [cost_eq n,scaled h1,h3,mul_le_mul_of_nonneg_left h1 base_pos.le]

end MA

theorem saving : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1/(M n:ℝ) →
    8*‖amplitude n t‖ < Real.exp (-(a+ε)*Real.log (M n)^2) := by
  refine ⟨MA.margin, MA.margin_pos, ?_⟩
  filter_upwards [MA.cost_lt] with n hn
  intro t ht
  exact (MA.amplitude_bd ht).trans_lt (Real.exp_lt_exp.mpr hn)

end Layers
end

theorem Conjectures.Cuts.Refute2984b43f13c6610b773dfe5e : ¬ (open scoped Classical in
let E := fun x : ℝ => Complex.exp (Complex.I * (x:ℂ))
let F := fun (X : Finset ℤ) (t : ℝ) => (∑ x ∈ X, E (t*x))/(X.card:ℂ)
let a := 1/(2*Real.log 2)
∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
let sym := fun X : Finset ℤ => X.Nonempty ∧ 4*X.card ≥ m ∧
 ∀ x ∈ X, x ≠ 0 ∧ |x| ≤ (m:ℤ) ∧ -x ∈ X
let ok := fun X Y => sym X ∧ sym Y ∧ X.card = Y.card ∧ ‖F X Real.pi-F Y Real.pi‖ ≥ 1/4
let d := fun X Y t => ‖(F X t)^2-(F Y t)^2‖
(∀ X Y, ok X Y → ∃ t : ℝ, |t| ≤ 1/(m:ℝ) ∧ Real.exp (-(a+ε)*Real.log m^2) ≤ d X Y t) ∧
∃ X Y, ok X Y ∧ ∀ t : ℝ, |t| ≤ 1/(m:ℝ) → d X Y t ≤ Real.exp (-(a-ε)*Real.log m^2)) := by
  intro h
  obtain ⟨ε,hε,hsmall⟩ := Layers.saving
  obtain ⟨m₀,hm₀⟩ := h ε hε
  obtain ⟨n,hn,hbig,hn₁⟩ := (hsmall.and
    ((Filter.eventually_ge_atTop m₀).and (Filter.eventually_ge_atTop 1))).exists
  have hm : m₀ ≤ Layers.M n := by
    have hD : n < Layers.D n := (Nat.lt_two_pow_self (n := n)).trans_le
      (Nat.pow_le_pow_right (by decide) (show n ≤ 30*n+1 by omega))
    exact hbig.trans (hD.le.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  obtain ⟨t,ht,hd⟩ := (hm₀ (Layers.M n) hm).1 (Layers.Pack.X n) (Layers.Pack.Y n)
    (Layers.Pack.valid hn₁)
  have hq : Real.exp (-(Layers.a+ε)*Real.log (Layers.M n)^2) ≤
      2*(‖Layers.amplitude n t‖ + ‖Layers.amplitude n (-t)‖) :=
    hd.trans (Layers.Pack.power_bound hn₁ t)
  linarith only [hq, hn t ht, hn (-t) (by rwa [abs_neg]),
    Real.exp_pos (-(Layers.a+ε)*Real.log (Layers.M n)^2)]
