import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Moments
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Weights

/-!
A binary word obtained from a functional annihilated by D is determined by
any consecutive block of length at least the degree of D. For different
annihilators one uses their product. The block bounds below keep all words,
including the two constant ones.
-/

noncomputable section
namespace PosSplit.Hamming
open Polynomial Finset

private theorem ann_of_interval {D : R} {l : Lin} {k n : ℕ}
    (ha : Ann D l) (hx : IsCoprime X D) (hd : D.natDegree ≤ n)
    (hl : ∀ i < n, l (X ^ (k + i)) = 0) : l = 0 := by
  have hD : D ≠ 0 := by
    rintro rfl
    exact not_isUnit_X (isCoprime_zero_right.mp hx)
  have hzero (p : R) (hp : p.natDegree < n) : l (X ^ k * p) = 0 := by
    rw [p.as_sum_range_C_mul_X_pow, Finset.mul_sum, map_sum]
    refine sum_eq_zero fun i hi => ?_
    have hi' : i < n := by rw [mem_range] at hi; omega
    rw [← mul_assoc, mul_comm (X ^ k), mul_assoc, ← pow_add,
      ← smul_eq_C_mul, map_smul, hl i hi', smul_zero]
  have hrem (y : R) : l (X ^ k * (y % D)) = 0 := by
    by_cases h : y % D = 0
    · rw [h, mul_zero, map_zero]
    exact hzero _ ((natDegree_lt_natDegree h (degree_mod_lt y hD)).trans_le hd)
  have hall (y : R) : l (X ^ k * y) = 0 := by
    conv_lhs => rhs; rhs; rw [← EuclideanDomain.mod_add_div y D]
    rw [mul_add, map_add, hrem, zero_add, mul_left_comm, ha]
  obtain ⟨u,v,huv⟩ := hx.pow_left (m := k)
  apply LinearMap.ext
  intro p
  calc
    l p = l (X ^ k * (u * p) + D * (v * p)) := by
      congr 1
      rw [← mul_assoc, ← mul_assoc, mul_comm (X ^ k) u, mul_comm D v,
        ← add_mul, huv, one_mul]
    _ = 0 := by rw [map_add, hall, ha, add_zero]

/-- Consecutive samples of a word. -/
def block (w : ℕ → F) (o n : ℕ) : Fin n → F := fun i => w (o + i)

variable {ι : Type*}

/-- All consecutive blocks of length n distinguish the indices in I. -/
def BlocksInj (I : Finset ι) (w : ι → ℕ → F) (n : ℕ) : Prop :=
  ∀ o, Set.InjOn (fun i => block (w i) o n) (I : Set ι)

theorem blocksInj_of_ann {I : Finset ι} {l : ι → Lin} {D : ι → R} {n : ℕ}
    (hl : ∀ i ∈ I, Ann (D i) (l i)) (hx : ∀ i ∈ I, IsCoprime X (D i))
    (hd : ∀ i ∈ I, (D i).natDegree ≤ n) (hi : Set.InjOn l (I : Set ι)) :
    BlocksInj I (fun i => word (l i)) (2 * n) := by
  intro o i hI j hJ hij
  apply hi hI hJ
  apply sub_eq_zero.mp
  refine ann_of_interval (D := D i * D j) (k := o + 1) (n := 2*n) ?_
    ((hx i hI).mul_right (hx j hJ)) ?_ ?_
  · intro y
    rw [LinearMap.sub_apply, mul_assoc, hl i hI, mul_left_comm, hl j hJ, sub_zero]
  · exact natDegree_mul_le.trans ((add_le_add (hd i hI) (hd j hJ)).trans_eq (two_mul n).symm)
  · intro r hr
    rw [LinearMap.sub_apply, sub_eq_zero, show o + 1 + r = o + r + 1 by omega]
    exact congrFun hij ⟨r,hr⟩

private def bit (u v : ℝ) (x : F) := if x = 0 then u else v

private def value {n : ℕ} (u v : ℝ) (b : Fin n → F) : ℝ := ∏ j, bit u v (b j)

private def part (w : ℕ → F) (u v : ℝ) (o n : ℕ) : ℝ := value u v (block w o n)

private theorem value_nonneg {n : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (b : Fin n → F) : 0 ≤ value u v b := by
  refine Finset.prod_nonneg fun i _ => ?_
  unfold bit
  split <;> assumption

private theorem value_pow {n : ℕ} (u v : ℝ) (b : Fin n → F) (k : ℕ) :
    value u v b ^ k = value (u^k) (v^k) b := by
  unfold value
  rw [← Finset.prod_pow]
  exact prod_congr rfl fun i _ => by unfold bit; split <;> rfl

private theorem value_sum (u v : ℝ) (n : ℕ) :
    (∑ b : Fin n → F, value u v b) = (u+v)^n := by
  have hb : (∑ x : F, bit u v x) = u+v := by
    have hf : (Finset.univ : Finset F) = {0,1} := by decide
    rw [hf]
    simp [bit]
  unfold value
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => F) (fun _ => bit u v)]
  simp [hb]

private theorem part_eq (w : ℕ → F) (u v : ℝ) (o n : ℕ) :
    part w u v o n = ∏ i ∈ range n, bit u v (w (o+i)) :=
  Fin.prod_univ_eq_prod_range (fun i => bit u v (w (o+i))) n

private theorem part_add (w : ℕ → F) (u v : ℝ) (o n k : ℕ) :
    part w u v o (n+k) = part w u v o n * part w u v (o+n) k := by
  simp only [part_eq, prod_range_add, Nat.add_assoc]

private theorem wordProd_eq (w : ℕ → F) (u v : ℝ) (m : ℕ) :
    wordProd m w u v = part w u v 0 m := by
  simp only [wordProd, part_eq, bit, zero_add]

theorem wordProd_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (w : ℕ → F) (m : ℕ) : 0 ≤ wordProd m w u v := by
  rw [wordProd_eq]
  exact value_nonneg hu hv _

private theorem part_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (w : ℕ → F) (o n : ℕ) : 0 ≤ part w u v o n :=
  value_nonneg hu hv _

private theorem part_le {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hut : u ≤ t) (hvt : v ≤ t)
    (w : ℕ → F) (o n : ℕ) : part w u v o n ≤ t^n := by
  rw [part_eq]
  calc
    _ ≤ ∏ _i ∈ range n, t := by
      apply Finset.prod_le_prod₀
      · intro i _
        unfold bit
        split <;> assumption
      · intro i _
        unfold bit
        split <;> assumption
    _ = _ := by rw [prod_const, card_range]

private theorem sum_of_inj {α : Type*} [Fintype α] {I : Finset ι} {f : ι → α}
    (hf : Set.InjOn f (I : Set ι)) (g : α → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ i ∈ I, g (f i) ≤ ∑ b, g b := by
  classical
  rw [← sum_image hf]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => hg b)

private theorem part_pow_sum {I : Finset ι} {w : ι → ℕ → F} {n : ℕ}
    (hi : BlocksInj I w n) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (o k : ℕ) :
    (∑ i ∈ I, part (w i) u v o n ^ k) ≤ (u^k + v^k)^n := by
  simp only [part, value_pow]
  rw [← value_sum]
  exact sum_of_inj (hi o) _ (value_nonneg (pow_nonneg hu _) (pow_nonneg hv _))

private theorem adjacent_pow_sum {I : Finset ι} {w : ι → ℕ → F} {a b : ℕ}
    (hi : BlocksInj I w (a + b)) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (o k l : ℕ) :
    (∑ i ∈ I, part (w i) u v o a ^ k * part (w i) u v (o+a) b ^ l) ≤
      (u^k + v^k)^a * (u^l + v^l)^b := by
  have inj : Set.InjOn
      (fun i => (block (w i) o a, block (w i) (o+a) b)) (I : Set ι) := by
    intro i hi' j hj' hij
    apply hi o hi' hj'
    funext t
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hij
    by_cases ht : (t : ℕ) < a
    · exact congrFun h₁ ⟨t,ht⟩
    · have hh := congrFun h₂ ⟨(t:ℕ) - a, by omega⟩
      simp only [block, show o+a+((t:ℕ) - a) = o+t by omega] at hh
      exact hh
  let g : (Fin a → F) × (Fin b → F) → ℝ :=
    fun t => value u v t.1 ^ k * value u v t.2 ^ l
  have hn (t) : 0 ≤ g t :=
    mul_nonneg (pow_nonneg (value_nonneg hu hv t.1) _)
      (pow_nonneg (value_nonneg hu hv t.2) _)
  refine (sum_of_inj inj g hn).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [g, value_pow]
  rw [← Finset.sum_mul_sum, value_sum, value_sum]

/-- Two disjoint blocks give the middle-degree bound by a sum of squares. -/
theorem wordProd_middle {I : Finset ι} {w : ι → ℕ → F} {m n : ℕ}
    (hi : BlocksInj I w n) (hm : n+n ≤ m)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u^2+v^2 = 1) :
    (∑ i ∈ I, wordProd m (w i) u v) ≤ 1 := by
  have hu1 : u ≤ 1 := by nlinarith [sq_nonneg v]
  have hv1 : v ≤ 1 := by nlinarith [sq_nonneg u]
  have h (i : ι) : 2 * wordProd m (w i) u v ≤
      part (w i) u v 0 n ^ 2 + part (w i) u v n n ^ 2 := by
    rw [wordProd_eq, show m = n + n + (m-(n+n)) by omega, part_add, part_add, zero_add, zero_add]
    have hrest := part_le hu hv hu1 hv1 (w i) (n+n) (m-(n+n))
    rw [one_pow] at hrest
    have hp := mul_le_mul_of_nonneg_left hrest
      (mul_nonneg (part_nonneg hu hv (w i) 0 n) (part_nonneg hu hv (w i) n n))
    linarith only [hp, sq_nonneg (part (w i) u v 0 n - part (w i) u v n n)]
  have hsum := sum_le_sum (s := I) fun i _ => h i
  rw [← Finset.mul_sum, sum_add_distrib] at hsum
  have h' := hsum.trans (add_le_add (part_pow_sum hi hu hv 0 2) (part_pow_sum hi hu hv n 2))
  rw [huv, one_pow] at h'
  linarith only [h']

/-- With overlap, the shared factor has exponent one on both sides
of the square inequality. Its total mass is (u+v) raised to its length. -/
theorem wordProd_overlap {I : Finset ι} {w : ι → ℕ → F} {m n : ℕ}
    (hi : BlocksInj I w n) (hm : n ≤ m) (hm' : m ≤ n+n)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u^2+v^2 = 1) :
    (∑ i ∈ I, wordProd m (w i) u v) ≤ (u+v)^(n+n-m) := by
  let a := m-n
  let b := n+n-m
  have hab : a+b = n := by unfold a b; omega
  have hba : b+a = n := by omega
  have hab' : a+b+a = m := by unfold a b; omega
  have h (i : ι) : 2 * wordProd m (w i) u v ≤
      part (w i) u v 0 a ^ 2 * part (w i) u v a b +
      part (w i) u v a b * part (w i) u v (a+b) a ^ 2 := by
    rw [wordProd_eq, ← hab', part_add, part_add, zero_add, zero_add]
    linarith only [mul_nonneg (part_nonneg hu hv (w i) a b)
      (sq_nonneg (part (w i) u v 0 a - part (w i) u v (a+b) a))]
  have hsum := sum_le_sum (s := I) fun i _ => h i
  rw [← Finset.mul_sum, sum_add_distrib] at hsum
  have hL := adjacent_pow_sum (show BlocksInj I w (a+b) by rwa [hab]) hu hv 0 2 1
  have hR := adjacent_pow_sum (show BlocksInj I w (b+a) by rwa [hba]) hu hv a 1 2
  simp only [zero_add, pow_one, huv, one_pow, one_mul, mul_one] at hL hR
  have h' := hsum.trans (add_le_add hL hR)
  change _ ≤ (u+v)^b
  linarith only [h']

private theorem wordProd_four {I : Finset ι} {w : ι → ℕ → F} {m n : ℕ}
    (hi : BlocksInj I w n) (hm : 4*n ≤ m)
    {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hut : u ≤ t) (hvt : v ≤ t) :
    (∑ i ∈ I, wordProd m (w i) u v) ≤ t^(m-4*n) * (u^4+v^4)^n := by
  have ht : 0 ≤ t := hu.trans hut
  let P (o : ℕ) (i : ι) := part (w i) u v o n
  have h (i : ι) : 4 * wordProd m (w i) u v ≤
      t^(m-4*n) * (P 0 i ^ 4 + P n i ^ 4 + P (n+n) i ^ 4 + P (n+n+n) i ^ 4) := by
    have hp : wordProd m (w i) u v ≤ t^(m-4*n) *
        (P 0 i * P n i * P (n+n) i * P (n+n+n) i) := by
      have hrest := part_le hu hv hut hvt (w i) (n+n+n+n) (m-4*n)
      have hn (o : ℕ) : 0 ≤ P o i := part_nonneg hu hv _ _ _
      rw [wordProd_eq]
      conv_lhs => arg 5; rw [show m = n+n+n+n+(m-4*n) by omega]
      rw [part_add, part_add, part_add, part_add, zero_add, zero_add, zero_add, zero_add,
        mul_comm _ (part _ _ _ _ (m-4*n))]
      exact mul_le_mul_of_nonneg_right hrest
        (mul_nonneg (mul_nonneg (mul_nonneg (hn 0) (hn n)) (hn _)) (hn _))
    have am (x y z r : ℝ) : 4 * (x*y*z*r) ≤ x^4 + y^4 + z^4 + r^4 := by
      linarith only [sq_nonneg (x*y-z*r), sq_nonneg (x^2-y^2), sq_nonneg (z^2-r^2)]
    refine (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (am _ _ _ _) (pow_nonneg ht _)
  have hsum := sum_le_sum (s := I) fun i _ => h i
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_add_distrib, sum_add_distrib,
    sum_add_distrib] at hsum
  have bound (o : ℕ) : (∑ i ∈ I, P o i ^ 4) ≤ (u^4+v^4)^n := part_pow_sum hi hu hv o 4
  have h' := hsum.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (bound 0) (bound n)) (bound (n+n))) (bound (n+n+n)))
    (pow_nonneg ht _))
  linarith only [h']

private theorem binom_first {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (x+y)^n ≤ x^n + n * y * (x+y)^(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    have hx' := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) n) hy
    by_cases hn : n = 0
    · simp [hn]
    rw [pow_succ, pow_succ, Nat.succ_sub_one, Nat.cast_succ]
    rw [add_mul, mul_assoc ((n:ℝ)*y), ← pow_succ _ (n-1), Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    linarith only [h, hx']

private theorem low_arithmetic {m r : ℕ} (hr : 0 < r) (hm : 8*r ≤ m)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u^2+v^2 = 1) (hord : v ≤ u) :
    u^(m-4*(2*r)) * (u^4+v^4)^(2*r) ≤ u^m + 2*(r:ℝ)*(v^4*u^(m-4*r-2)) := by
  have h₁ := binom_first (pow_nonneg hu 4) (pow_nonneg hv 4) (2*r)
  have h₂ : u^4 + v^4 ≤ u^2 := by
    calc
      _ ≤ u^2*u^2 + u^2*v^2 := by
        have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hord 2) (sq_nonneg v)
        linarith only [h]
      _ = _ := by rw [← mul_add, huv, mul_one]
  have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ u^4+v^4) h₂ (2*r-1)
  have h₄ := h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (by positivity)))
  refine (mul_le_mul_of_nonneg_left h₄ (pow_nonneg hu _)).trans_eq ?_
  rw [mul_add, ← pow_mul, ← pow_mul, ← pow_add, mul_left_comm _ _ (u ^ (2 * (2*r-1))),
    ← pow_add, show m-4*(2*r)+4*(2*r) = m by omega,
    show m-4*(2*r)+2*(2*r-1) = m-4*r-2 by omega, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]

/-- The low-degree estimate includes the two constant words. Thus the
large coordinate contributes exactly its m-th power before symmetrizing. -/
theorem wordProd_low {I : Finset ι} {w : ι → ℕ → F} {m r : ℕ}
    (hi : BlocksInj I w (2*r)) (hr : 0 < r) (hm : 8*r ≤ m)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u^2+v^2 = 1) :
    (∑ i ∈ I, wordProd m (w i) u v) ≤
      u^m + v^m + 2*(r:ℝ)*(v^4*u^(m-4*r-2)+u^4*v^(m-4*r-2)) := by
  have hm' : 4*(2*r) ≤ m := by omega
  rcases le_total v u with h|h
  · refine (wordProd_four hi hm' hu hv le_rfl h).trans
      ((low_arithmetic hr hm hu hv huv h).trans ?_)
    exact add_le_add (le_add_of_nonneg_right (pow_nonneg hv _))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  · refine (wordProd_four hi hm' hu hv h le_rfl).trans ?_
    rw [add_comm (u^4) (v^4)]
    refine (low_arithmetic hr hm hv hu ((add_comm _ _).trans huv) h).trans ?_
    exact add_le_add (le_add_of_nonneg_left (pow_nonneg hu _))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))

end PosSplit.Hamming

end

/-! Additive characters modulo an arbitrary nonzero binary polynomial. -/

noncomputable section
namespace PosSplit.Hamming
open Polynomial Finset
open scoped Classical

def phase (x : F) : ℝ := if x = 0 then 1 else -1

lemma zero_or_one (x : F) : x = 0 ∨ x = 1 := by
  revert x
  decide

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

@[simp] lemma phase_one : phase 1 = -1 := by simp [phase]

lemma phase_add (x y : F) : phase (x + y) = phase x * phase y := by
  rcases zero_or_one x with rfl | rfl <;> rcases zero_or_one y with rfl | rfl <;>
    simp [show (1 : F) + 1 = 0 by decide]

lemma abs_phase (x : F) : |phase x| = 1 := by
  rcases zero_or_one x with rfl | rfl <;> simp

lemma phase_sum {ι : Type*} (I : Finset ι) (w : ι → F) :
    phase (∑ i ∈ I, w i) = ∏ i ∈ I, phase (w i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => simp [hi, phase_add, ih]

lemma binary_monic {D : R} (hD : D ≠ 0) : D.Monic :=
  (zero_or_one D.leadingCoeff).resolve_left (leadingCoeff_ne_zero.mpr hD)

private def coeffLin (D : R) (i : ℕ) : Lin :=
  (lcoeff F i).comp (modByMonicHom D)

private lemma coeffLin_apply (D : R) (i : ℕ) (G : R) :
    coeffLin D i G = (G %ₘ D).coeff i := rfl

private def linFrom (D : R) (a : Fin D.natDegree → F) : Lin :=
  ∑ i, a i • coeffLin D i

private lemma linFrom_apply (D : R) (a : Fin D.natDegree → F) (G : R) :
    linFrom D a G = ∑ i, a i * (G %ₘ D).coeff i := by
  simp [linFrom, LinearMap.sum_apply, coeffLin_apply]

private lemma linFrom_X {D : R} (hD : D ≠ 0)
    (a : Fin D.natDegree → F) (j : Fin D.natDegree) :
    linFrom D a (X^j.val) = a j := by
  have hlt : (X ^ j.val : R).degree < D.degree := degree_lt_degree (by simp)
  rw [linFrom_apply, (modByMonic_eq_self_iff (binary_monic hD)).mpr hlt,
    Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [coeff_X_pow, (show i.val ≠ j.val from fun h => hij (Fin.ext h))]
  · simp

private lemma linFrom_inj {D : R} (hD : D ≠ 0) : Function.Injective (linFrom D) := by
  intro a b hab
  funext i
  rw [← linFrom_X hD a i, hab, linFrom_X hD]

def freq (D : R) : Finset Lin := univ.image (linFrom D)

def primFreq (D : R) : Finset Lin := (freq D).filter (Prim D)

lemma mem_freq {D : R} (hD : D ≠ 0) {l : Lin} : l ∈ freq D ↔ Ann D l := by
  constructor
  · intro hl
    obtain ⟨a, _, rfl⟩ := mem_image.mp hl
    intro G
    rw [linFrom_apply, (modByMonic_eq_zero_iff_dvd (binary_monic hD)).mpr
      (dvd_mul_right D G)]
    simp
  · intro hl
    refine mem_image.mpr ⟨fun i => l (X^i.val), mem_univ _, ?_⟩
    apply LinearMap.ext
    intro G
    have hmod : l G = l (G %ₘ D) := by
      rw [modByMonic_eq_sub_mul_div, map_sub, hl, sub_zero]
    rw [linFrom_apply, hmod]
    by_cases hz : G %ₘ D = 0
    · simp [hz]
    have hd := natDegree_lt_natDegree hz (degree_modByMonic_lt G (binary_monic hD))
    conv_rhs => rw [(G %ₘ D).as_sum_range_C_mul_X_pow' hd]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [Polynomial.C_mul', map_smul, smul_eq_mul, mul_comm]

lemma mem_primFreq {D : R} (hD : D ≠ 0) {l : Lin} :
    l ∈ primFreq D ↔ Prim D l := by
  rw [primFreq, mem_filter, mem_freq hD]
  exact and_iff_right_of_imp fun hl => (hl D).mpr dvd_rfl

lemma card_freq {D : R} (hD : D ≠ 0) : (freq D).card = 2^D.natDegree := by
  rw [freq, card_image_of_injective _ (linFrom_inj hD), card_univ, Fintype.card_fun,
      Fintype.card_fin]
  exact congrArg (· ^ D.natDegree) (ZMod.card 2)

lemma freq_sum {D : R} (hD : D ≠ 0) (G : R) :
    (∑ l ∈ freq D, phase (l G)) = (2 : ℝ)^D.natDegree * (if D ∣ G then 1 else 0) := by
  by_cases h : D ∣ G
  · obtain ⟨G, rfl⟩ := h
    have hm : ∀ l ∈ freq D, phase (l (D * G)) = 1 := by
      intro l hl
      rw [(mem_freq hD).mp hl G, phase_zero]
    rw [sum_congr rfl hm, sum_const, card_freq hD, nsmul_eq_mul,
        ite_eq_left (dvd_mul_right _ _)]
    norm_cast
  rw [ite_eq_right h, mul_zero]
  have hne : G %ₘ D ≠ 0 := mt (modByMonic_eq_zero_iff_dvd (binary_monic hD)).mp h
  let t := coeffLin D (G %ₘ D).natDegree
  have ht : t G = 1 := binary_monic hne
  have ha : Ann D t := by
    intro H
    simp [t, coeffLin_apply, (modByMonic_eq_zero_iff_dvd (binary_monic hD)).mpr
      (dvd_mul_right D H)]
  have hneg : (∑ l ∈ freq D, phase (l G)) = - ∑ l ∈ freq D, phase (l G) := by
    rw [← sum_neg_distrib]
    refine sum_bij' (fun l _ => l+t) (fun l _ => l-t) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      apply (mem_freq hD).mpr
      intro H
      simp [(mem_freq hD).mp hl H, ha H]
    · intro l hl
      apply (mem_freq hD).mpr
      intro H
      simp [(mem_freq hD).mp hl H, ha H]
    · intros; simp
    · intros; simp
    · intro l _
      simp [ht, phase_add]
  linarith

end PosSplit.Hamming

end

/-!
Geometric majorants for the contributions of medium and large degrees.
At a fixed transform argument, pointwise summation of all the blocks yields
the moment packet. Only the given upper bound on the coefficients is used.
-/

noncomputable section
namespace PosSplit.Hamming
open Polynomial Finset

private def cost (e : ℕ) := 8 * (2:ℝ)^(-2 * (((e - 4 : ℕ) : ℝ)) / 3)

private theorem pow_two_bound : (2:ℝ)^(8/3:ℝ) ≤ 32/5 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

private theorem ratio_middle : (2:ℝ)^(-2/3:ℝ) ≤ 16/25 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

private theorem ratio_high : (2:ℝ)^(-4/3:ℝ) ≤ 2/5 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

private theorem geostep {C d : ℝ} (h : 8*(2:ℝ)^(8/3:ℝ) + C*2^d ≤ C) (z : ℝ) :
    8*(2:ℝ)^(8/3+z) ≤ C*2^z - C*2^(d+z) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num) d]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^z)]

private theorem sum_middle {m : ℕ} (hm : 255 ≤ m) :
    ∑ e ∈ Ico (m/8+1) (m/4+1), cost e ≤ 144*(2:ℝ)^(-(m:ℝ)/12) := by
  let g (e : ℕ) := - (144*(2:ℝ)^(-2*(e:ℝ)/3))
  have hratio : 8*(2:ℝ)^(8/3:ℝ) + 144*2^(-2/3:ℝ) ≤ 144 := by
    linarith only [pow_two_bound, ratio_middle]
  have h (e) (he : e ∈ Ico (m/8+1) (m/4+1)) : cost e ≤ g (e+1) - g e := by
    have he' : 4 ≤ e := by rw [mem_Ico] at he; omega
    unfold cost g
    rw [Nat.cast_sub he', Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, neg_sub_neg,
      show -2*((e:ℝ)-4)/3 = 8/3 + (-2*e/3) by ring,
      show -2*((e:ℝ)+1)/3 = -2/3 + (-2*e/3) by ring]
    exact geostep hratio _
  refine (sum_le_sum h).trans ?_
  rw [sum_Ico_sub g (by omega)]
  have hnon : g (m/4+1) ≤ 0 := neg_nonpos.mpr (by positivity)
  calc
      g (m/4+1) - g (m/8+1) ≤ -g (m/8+1) := by linarith only [hnon]
      _ ≤ _ := by
        unfold g
        rw [neg_neg]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h₀ : (m : ℝ) ≤ 8 * ((m/8+1:ℕ) : ℝ) := by
          exact_mod_cast (show m ≤ 8*(m/8+1) by omega)
        linarith only [h₀]

private theorem overlap_cost {m e : ℕ} (he : 4 ≤ e) (hem : m ≤ 4*e)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u^2+v^2 = 1) :
    cost e * (u+v)^(4*e-m) ≤ 8 * (2:ℝ)^(8/3+(4*(e:ℝ)/3-(m:ℝ)/2)) := by
  have hs : u+v ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by linarith only [huv, sq_nonneg (u-v)])
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hu hv) hs _)
    (show 0 ≤ cost e by unfold cost; positivity)).trans_eq ?_
  unfold cost
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num), mul_assoc,
    ← Real.rpow_add (by norm_num), Nat.cast_sub he, Nat.cast_sub hem,
    Nat.cast_mul, Nat.cast_ofNat]
  congr 2
  ring

private theorem sum_high {m : ℕ} (hm : 255 ≤ m)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u^2+v^2 = 1) :
    ∑ e ∈ Ico (m/4+1) (m/3+1), cost e * (u+v)^(4*e-m) ≤
      88*(2:ℝ)^(-(m:ℝ)/18) := by
  let g (e : ℕ) := 88*(2:ℝ)^(4*((e:ℝ)-1)/3-(m:ℝ)/2)
  have hratio : 8*(2:ℝ)^(8/3:ℝ) + 88*2^(-4/3:ℝ) ≤ 88 := by
    linarith only [pow_two_bound, ratio_high]
  have h (e) (he : e ∈ Ico (m/4+1) (m/3+1)) :
      cost e * (u+v)^(4*e-m) ≤ g (e+1) - g e := by
    rw [mem_Ico] at he
    refine (overlap_cost (by omega) (by omega) hu hv huv).trans ?_
    unfold g
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      show 4*((e:ℝ)-1)/3-(m:ℝ)/2 = -4/3+(4*(e:ℝ)/3-(m:ℝ)/2) by ring]
    exact geostep hratio _
  refine (sum_le_sum h).trans ?_
  rw [sum_Ico_sub g (by omega)]
  have hnon : 0 ≤ g (m/4+1) := by unfold g; positivity
  refine (sub_le_self _ hnon).trans ?_
  unfold g
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h₀ : 3 * ((m/3:ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (show 3*(m/3) ≤ m by omega)
  linarith only [h₀]

private theorem weighted_le {ι : Type*} {I : Finset ι} {a f : ι → ℝ} {A : ℝ}
    (ha : ∀ i ∈ I, a i ≤ A) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ I, a i * f i) ≤ A * ∑ i ∈ I, f i := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ha i hi) (hf i)

/-- A simultaneous bound for every fixed Fourier argument. The degree used
for each frequency may be the degree of *any* given annihilator coprime to X. -/
theorem wordProd_packet {ι : Type*} (I : Finset ι) (l : ι → Lin) (D : ι → R)
    (a : ι → ℝ) (m : ℕ) (hm : 255 ≤ m)
    (hl : ∀ i ∈ I, Ann (D i) (l i)) (hx : ∀ i ∈ I, IsCoprime X (D i))
    (hd : ∀ i ∈ I, (D i).natDegree ≤ m / 3)
    (hi : Set.InjOn l (I : Set ι))
    (ha : ∀ i ∈ I, a i ≤ min 1 (8 * (2:ℝ)^(-2 * (((D i).natDegree - 4 : ℕ) : ℝ) / 3)))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u^2 + v^2 = 1) :
    (∑ i ∈ I, a i * wordProd m (word (l i)) u v) ≤ momentPacket m u v := by
  let d (i : ι) := (D i).natDegree
  let f (i : ι) := wordProd m (word (l i)) u v
  let S := I.filter (fun i => d i ≤ m/8)
  let T := I.filter (fun i => ¬ d i ≤ m/8)
  let U (e : ℕ) := T.filter (fun i => d i = e)
  let G (e : ℕ) := ∑ i ∈ U e, a i * f i
  have hf (i) : 0 ≤ f i := wordProd_nonneg hu hv _ _
  have hblocks (J : Finset ι) (n : ℕ) (hs : J ⊆ I) (he : ∀ i ∈ J, d i ≤ n) :
      BlocksInj J (fun i => word (l i)) (2*n) :=
    blocksInj_of_ann (D := D) (fun i h => hl i (hs h)) (fun i h => hx i (hs h))
      he (hi.mono (show (J : Set ι) ⊆ (I : Set ι) from hs))
  have hs : S ⊆ I := filter_subset _ _
  have low : (∑ i ∈ S, a i * f i) ≤
      u^m + v^m + 2*((m/8 : ℕ) : ℝ)*(v^4*u^(m-4*(m/8)-2)+u^4*v^(m-4*(m/8)-2)) := by
    have h' := hblocks S (m/8) hs (fun _ h => (mem_filter.mp h).2)
    have hlow : ∀ i ∈ S, a i ≤ 1 := fun i h => (ha i (hs h)).trans (min_le_left _ _)
    refine (weighted_le hlow hf).trans ?_
    rw [one_mul]
    exact wordProd_low h' (by omega) (by omega) hu hv huv
  have hs' (e) : U e ⊆ I := (filter_subset _ _).trans (filter_subset _ _)
  have hb (e) : BlocksInj (U e) (fun i => word (l i)) (2*e) :=
    hblocks _ _ (hs' e) fun _ h => (mem_filter.mp h).2.le
  have hG (e) : G e ≤ cost e * ∑ i ∈ U e, f i := by
    refine weighted_le (fun i h => ?_) hf
    rw [← (show d i = e from (mem_filter.mp h).2)]
    exact (ha i (hs' e h)).trans (min_le_right _ _)
  have mid : (∑ e ∈ Ico (m/8+1) (m/4+1), G e) ≤ 144*(2:ℝ)^(-(m:ℝ)/12) := by
    refine (sum_le_sum ?_).trans (sum_middle hm)
    intro e he
    rw [mem_Ico] at he
    refine (hG e).trans ?_
    exact mul_le_of_le_one_right (by unfold cost; positivity)
      (wordProd_middle (hb e) (by omega) hu hv huv)
  have high : (∑ e ∈ Ico (m/4+1) (m/3+1), G e) ≤ 88*(2:ℝ)^(-(m:ℝ)/18) := by
    refine (sum_le_sum ?_).trans (sum_high hm hu hv huv)
    intro e he
    rw [mem_Ico] at he
    refine (hG e).trans ?_
    rw [show 4*e = 2*e+2*e by omega]
    exact mul_le_mul_of_nonneg_left (wordProd_overlap (hb e) (by omega) (by omega) hu hv huv)
      (by unfold cost; positivity)
  have hmT (i) (h : i ∈ T) : d i ∈ Ico (m/8+1) (m/3+1) := by
    obtain ⟨hi',ht⟩ := mem_filter.mp h
    have hd' : d i ≤ m/3 := hd i hi'
    rw [mem_Ico]
    omega
  have ht : (∑ i ∈ T, a i * f i) = (∑ e ∈ Ico (m/8+1) (m/4+1), G e) +
      (∑ e ∈ Ico (m/4+1) (m/3+1), G e) := by
    rw [sum_Ico_consecutive G (by omega) (by omega)]
    exact (sum_fiberwise_of_maps_to hmT (fun i => a i * f i)).symm
  have hsplit : (∑ i ∈ I, a i * f i) = (∑ i ∈ S, a i * f i) + ∑ i ∈ T, a i * f i :=
    (sum_filter_add_sum_filter_not I (fun i => d i ≤ m/8) (fun i => a i * f i)).symm
  change (∑ i ∈ I, a i * f i) ≤ _
  rw [hsplit, ht, ← add_assoc]
  exact add_le_add (add_le_add low mid) high

end PosSplit.Hamming

end

/-! The signed sum of an additive character on a translated Hamming sphere. -/

noncomputable section
namespace PosSplit.Hamming
open Polynomial Finset
open scoped BigOperators

variable {m : ℕ}

/-- The interior coefficients of a monic polynomial with nonzero constant coefficient. -/
def cube (v : Fin m → F) : R :=
  X^(m+1) + 1 + ∑ i : Fin m, v i • (X^(i.val+1) : R)

def wt (b v : Fin m → F) : ℕ := ∑ i, (v i + b i).val

lemma wt_le (b v : Fin m → F) : wt b v ≤ m := by
  calc
    _ ≤ ∑ _i : Fin m, 1 := by
      apply sum_le_sum
      intro i _
      have := (v i+b i).val_lt
      omega
    _ = m := by simp

lemma cube_coeff (v : Fin m → F) (i : Fin m) :
    (cube v).coeff (i.val+1) = v i := by
  simp only [cube, coeff_add, coeff_one, coeff_X_pow, finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add, zero_add, sum_eq_single i]
  · simp
  · intro j _ hji
    rw [ite_eq_right (by intro h; apply hji; exact Fin.ext (by omega)), mul_zero]
  · simp

lemma cube_of_coeff {G : R} (hg : G.Monic) (hd : G.natDegree = m+1) (h0 : G.coeff 0 = 1) :
    cube (fun i : Fin m => G.coeff (i.val+1)) = G := by
  have he := G.as_sum_range_C_mul_X_pow
  have h1 : G.coeff (m+1) = 1 := hd ▸ (show G.coeff G.natDegree = 1 from hg)
  rw [hd, sum_range_succ, h1, map_one, one_mul, sum_range_succ', h0, map_one, pow_zero,
    mul_one, ← Fin.sum_univ_eq_sum_range] at he
  simp only [Polynomial.C_mul'] at he
  unfold cube
  rw [add_assoc, add_comm (1 : R), add_comm (X^(m+1) : R)]
  exact he.symm

private lemma scalar_norm (z : ℂ) (w b : F) :
    ‖∑ t : F, (phase (t*w) : ℂ) * z^(t+b).val‖ =
      if w = 0 then ‖1+z‖ else ‖1-z‖ := by
  have h : (univ : Finset F) = {0, 1} := by decide
  rcases zero_or_one w with rfl|rfl <;> rcases zero_or_one b with rfl|rfl <;>
    simp [h, show (1:F)+1 = 0 by decide, show (1:F).val = 1 by decide] <;>
    rw [add_comm]
  · rw [add_comm (-z), ← sub_eq_add_neg]
  · rw [add_comm (-1 : ℂ), ← sub_eq_add_neg, norm_sub_rev]

private lemma gen_eq (b : Fin m → F) (l : Lin) (z : ℂ) :
    (∑ v : Fin m → F, (phase (l (cube v)) : ℂ) * z^(wt b v)) =
      (phase (l (X^(m+1) + 1)) : ℂ) *
        ∏ i : Fin m, ∑ t : F, (phase (t * word l i.val) : ℂ) * z^(t+b i).val := by
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [cube, map_add, map_sum, map_smul, smul_eq_mul, phase_add, phase_sum,
    Complex.ofReal_mul, Complex.ofReal_prod, prod_mul_distrib, prod_pow_eq_pow_sum,
    word, wt, mul_assoc]

private lemma gen_norm (b : Fin m → F) (l : Lin) (ζ : ℂ) (j : ℕ) :
    ‖∑ v : Fin m → F, (phase (l (cube v)) : ℂ) * (ζ^j)^(wt b v)‖ =
      (2:ℝ)^m * wordProd m (word l) (c ζ j) (s ζ j) := by
  rw [gen_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_phase, one_mul,
    norm_prod, wordProd, ← Fin.prod_univ_eq_prod_range]
  rw [show (2:ℝ)^m = ∏ _i : Fin m, (2:ℝ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [scalar_norm]
  simp only [c, s]
  split_ifs <;> ring

private lemma norm_expect_le (l : ℕ) (f : ℕ → ℂ) :
    ‖𝔼 j ∈ range l, f j‖ ≤ 𝔼 j ∈ range l, ‖f j‖ := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

/-- Pointwise coefficient extraction on the circle of roots of unity. -/
theorem weight_abs_le (b : Fin m → F) {k : ℕ} (hk : k ≤ m) (l : Lin) {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ (2*(m+1))) :
    |∑ v : Fin m → F, if wt b v = k then phase (l (cube v)) else 0| ≤
      (2:ℝ)^m * 𝔼 j ∈ range (2*(m+1)), wordProd m (word l) (c ζ j) (s ζ j) := by
  let gen (j : ℕ) :=
    (∑ v : Fin m → F, (phase (l (cube v)) : ℂ) * (ζ^j)^(wt b v)) / (ζ^j)^k
  have heq : ((∑ v : Fin m → F, if wt b v = k then phase (l (cube v)) else 0 : ℝ) : ℂ) =
      𝔼 j ∈ range (2*(m+1)), gen j := by
    simp only [gen, sum_div, mul_div_assoc]
    rw [expect_sum_comm, Complex.ofReal_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_expect, expect_root_div hz (lt_of_le_of_lt (wt_le _ _) (by omega))
      (by omega)]
    split_ifs <;> simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, heq, Finset.mul_expect]
  apply (norm_expect_le _ _).trans_eq
  refine expect_congr rfl fun j _ => ?_
  unfold gen
  rw [norm_div, norm_pow, norm_pow, hz.norm'_eq_one (by omega),
    one_pow, one_pow, div_one]
  exact gen_norm b l ζ j

end PosSplit.Hamming

end

/-! Chord majorant with the extra degree restriction in the sieve weight. -/

noncomputable section
namespace PosSplit.Hamming

def refinedPacket (m : ℕ) (u v : ℝ) : ℝ :=
  u^m + v^m + 2*((m/8 : ℕ) : ℝ) *
    (v^4 * u^(m-4*(m/8)-2) + u^4 * v^(m-4*(m/8)-2)) +
  (11/2 * (2:ℝ)^(-2 * (((m/8:ℕ):ℝ) - 1) / 3)) * (max u v)^40 +
  11/2 * (2:ℝ)^(-2 * (((m/6:ℕ):ℝ) - 1) / 3) +
  (3/2) * (5/2) * (2:ℝ)^(4 + 5 * ((m/6-1 : ℕ) : ℝ) / 2 - (m:ℝ)/2) *
    (((u+v) / Real.sqrt 2)^20 + 3/40)

end PosSplit.Hamming

end

/-!
All annihilators in the congruence class problem have the same degree-four
factor. Count this factor once when distinguishing two different words.
-/

noncomputable section
namespace PosSplit.Hamming
open Polynomial Finset

variable {ι : Type*}

theorem blocksInj_shift {I : Finset ι} {l : ι → Lin} {D : ι → R} {n : ℕ}
    (hl : ∀ i ∈ I, Ann (D i) (l i)) (hx : ∀ i ∈ I, IsCoprime X (D i))
    (hσ : ∀ i ∈ I, smallMod ∣ D i) (hd : ∀ i ∈ I, (D i).natDegree ≤ n+2)
    (hi : Set.InjOn l (I : Set ι)) :
    BlocksInj I (fun i => word (l i)) (2 * n) := by
  intro o i hI j hJ hij
  obtain ⟨P,hP⟩ := hσ i hI
  obtain ⟨Q,hQ⟩ := hσ j hJ
  have hc := hx j hJ
  rw [hQ] at hc
  have hQ₀ : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact not_isUnit_X (isCoprime_zero_right.mp hc)
  have hn := hd j hJ
  rw [hQ, natDegree_mul smallMod_ne_zero hQ₀, natDegree_smallMod] at hn
  apply hi hI hJ
  apply sub_eq_zero.mp
  refine PosSplit.Hamming.ann_of_interval (D := D i * Q) (k := o+1) (n := 2*n) ?_
    ((hx i hI).mul_right (hc.of_mul_right_right)) ?_ ?_
  · intro y
    have hy : D i * Q * y = D j * (P*y) := by rw [hP, hQ]; ring
    rw [LinearMap.sub_apply, hy, hl j hJ, sub_zero, ← hy, mul_assoc, hl i hI]
  · refine natDegree_mul_le.trans ?_
    have hn' := hd i hI
    omega
  · intro r hr
    rw [LinearMap.sub_apply, sub_eq_zero, show o + 1 + r = o + r + 1 by omega]
    exact congrFun hij ⟨r,hr⟩

theorem wordProd_middle_pow {I : Finset ι} {w : ι → ℕ → F} {m n : ℕ}
    (hi : BlocksInj I w n) (hm : n+n ≤ m)
    {u v t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u^2+v^2 = 1)
    (hut : u ≤ t) (hvt : v ≤ t) :
    (∑ i ∈ I, wordProd m (w i) u v) ≤ t^(m-(n+n)) := by
  have ht := hu.trans hut
  have h (i : ι) : 2 * wordProd m (w i) u v ≤ t^(m-(n+n)) *
      (PosSplit.Hamming.part (w i) u v 0 n ^ 2 + PosSplit.Hamming.part (w i) u v n n ^ 2) := by
    have hrest := PosSplit.Hamming.part_le hu hv hut hvt (w i) (n+n) (m-(n+n))
    have hp := mul_le_mul_of_nonneg_left hrest
      (mul_nonneg (PosSplit.Hamming.part_nonneg hu hv (w i) 0 n) (PosSplit.Hamming.part_nonneg hu hv (w i) n n))
    rw [PosSplit.Hamming.wordProd_eq]
    conv_lhs => rhs; arg 5; rw [show m = n+n+(m-(n+n)) by omega]
    rw [PosSplit.Hamming.part_add, PosSplit.Hamming.part_add, zero_add, zero_add]
    linarith only [hp, mul_nonneg (pow_nonneg ht (m-(n+n)))
      (sq_nonneg (PosSplit.Hamming.part (w i) u v 0 n - PosSplit.Hamming.part (w i) u v n n))]
  have hsum := sum_le_sum (s := I) fun i _ => h i
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_add_distrib] at hsum
  have h' := hsum.trans (mul_le_mul_of_nonneg_left
    (add_le_add (PosSplit.Hamming.part_pow_sum hi hu hv 0 2) (PosSplit.Hamming.part_pow_sum hi hu hv n 2)) (pow_nonneg ht _))
  rw [huv, one_pow] at h'
  linarith only [h']

private def ratio : ℝ := 2^(-3/4:ℝ)

private theorem ratio_le : ratio ≤ 119/200 := by
  unfold ratio
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

private theorem partial_geom (n : ℕ) : ∑ k ∈ range n, ratio^k ≤ (5/2 : ℝ) := by
  have hr : 0 ≤ ratio := by unfold ratio; positivity
  have h := geom_sum_mul_neg ratio n
  apply le_of_mul_le_mul_right _ (show 0 < 1-ratio by linarith only [ratio_le])
  rw [h]
  linarith only [ratio_le, pow_nonneg hr n]

private def overlap (m k : ℕ) := 4*(2*(m/6)-k)-m

/-- On the top five degree levels retain the angular decay on the
overlap, and sum the remaining geometric tail starting from level five. -/
private theorem geom_overlap {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) {m : ℕ}
    (hm : 127 ≤ m) :
    ∑ k ∈ range (2*(m/6)-m/4), ratio^k*z^(overlap m k) ≤
      5/2*(z^20+3/40) := by
  have hr : 0 ≤ ratio := by unfold ratio; positivity
  have h5 : ratio^5 ≤ 3/40 := (pow_le_pow_left₀ hr ratio_le _).trans (by norm_num)
  let n := 2*(m/6)-m/4-5
  have he : 2*(m/6)-m/4 = 5+n := by unfold n; omega
  have h₁ : ∑ k ∈ range 5, ratio^k * z^(overlap m k) ≤ 5/2 * z^20 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (partial_geom 5) (pow_nonneg hz 20))
    rw [Finset.sum_mul]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz hz' ?_) (pow_nonneg hr _)
    rw [mem_range] at hk
    unfold overlap
    omega
  have h₂ : ∑ k ∈ range n, ratio^(5+k) * z^(overlap m (5+k)) ≤ 5/2*(3/40) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (partial_geom n) (by norm_num : (0:ℝ) ≤ 3/40))
    rw [Finset.sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [pow_add, mul_comm (ratio^5)]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz hz')).trans
      (mul_le_mul_of_nonneg_left h5 (pow_nonneg hr _))
  rw [he, sum_range_add, mul_add]
  exact add_le_add h₁ h₂

private def highWeight (L d : ℕ) := 3/2 * (2:ℝ)^(-3*(d:ℝ)/4 + (2*(L:ℝ)-d)/2)
private def highCap (m : ℕ) := 3/2 * (2:ℝ)^(4 + 5*((m/6-1 : ℕ):ℝ)/2 - (m:ℝ)/2)

private theorem high_simplify {m k : ℕ} (hm : 127 ≤ m) (hk : k < 2*(m/6)-m/4)
    (u v : ℝ) :
    highWeight (m/6-1) (2*(m/6)-k-2) * (u+v)^(overlap m k) =
      highCap m * (ratio^k * ((u+v) / Real.sqrt 2)^(overlap m k)) := by
  have h : highWeight (m/6-1) (2*(m/6)-k-2) * (Real.sqrt 2)^(overlap m k) =
      highCap m * ratio^k := by
    unfold highWeight highCap ratio overlap
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num), mul_assoc, mul_assoc,
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 2
    rw [Nat.cast_sub (by omega : 2 ≤ 2*(m/6)-k),
      Nat.cast_sub (by omega : m ≤ 4*(2*(m/6)-k)), Nat.cast_mul,
      Nat.cast_sub (by omega : k ≤ 2*(m/6)), Nat.cast_sub (by omega : 1 ≤ m/6)]
    push_cast
    ring
  rw [← mul_assoc, ← h, mul_assoc, ← mul_pow,
      mul_div_cancel₀ _ (show Real.sqrt 2 ≠ 0 by positivity)]

private theorem weighted {I : Finset ι} {a f : ι → ℝ} {A : ℝ}
    (ha : ∀ i ∈ I, a i ≤ A) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ I, a i * f i) ≤ A * ∑ i ∈ I, f i := by
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ha i hi) (hf i)

private theorem sharp_overlap {I : Finset ι} {w : ι → ℕ → F} {d : ι → ℕ}
    {a : ι → ℝ} {m : ℕ} (hm : 127 ≤ m) (hd : ∀ i ∈ I, d i ≤ 2*(m/6))
    (hi : ∀ J ⊆ I, ∀ n, (∀ i ∈ J, d i ≤ n) → BlocksInj J w (2*n))
    (ha : ∀ i ∈ I, a i ≤ highWeight (m/6-1) (d i-2))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u^2 + v^2 = 1) :
    (∑ i ∈ I with ¬d i ≤ m/4, a i * wordProd m (w i) u v) ≤
      (3/2) * (5/2) * (2:ℝ)^(4 + 5 * ((m/6-1 : ℕ) : ℝ) / 2 - (m:ℝ)/2) *
        (((u+v) / Real.sqrt 2)^20 + 3/40) := by
  let T := I.filter (fun i => ¬d i ≤ m/4)
  let f (i) := wordProd m (w i) u v
  let g (i) := 2*(m/6)-d i
  let z := (u+v) / Real.sqrt 2
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := by
    rw [show z = (u+v) / Real.sqrt 2 from rfl, div_le_one (by positivity)]
    exact Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (u-v), huv])
  have hT (i) (h : i ∈ T) : g i ∈ range (2*(m/6)-m/4) := by
    have h' := (mem_filter.mp h).2
    rw [mem_range]
    unfold g
    omega
  have h (k) (hk : k ∈ range (2*(m/6)-m/4)) :
      (∑ i ∈ T with g i = k, a i * f i) ≤ highCap m * (ratio^k*z^(overlap m k)) := by
    rw [mem_range] at hk
    let U := T.filter fun i => g i = k
    have hi' : U ⊆ I := (filter_subset _ _).trans (filter_subset _ _)
    have he (i) (h : i ∈ U) : d i = 2*(m/6)-k := by
      have hg : 2*(m/6)-d i = k := (mem_filter.mp h).2
      have hd' := hd i (hi' h)
      omega
    have hcost (i) (h : i ∈ U) : a i ≤ highWeight (m/6-1) (2*(m/6)-k-2) :=
      (ha i (hi' h)).trans_eq (by rw [he i h])
    have hb := hi U hi' (2*(m/6)-k) (fun i h => (he i h).le)
    have hword := wordProd_overlap (m := m) hb (by omega) (by omega) hu hv huv
    rw [show 2*(2*(m/6)-k) + 2*(2*(m/6)-k) - m = overlap m k by unfold overlap; omega] at hword
    exact (weighted (f := f) hcost (fun _ => wordProd_nonneg hu hv _ _)).trans
      ((mul_le_mul_of_nonneg_left hword (by unfold highWeight; positivity)).trans_eq
        (high_simplify hm hk u v))
  have hsum := sum_le_sum h
  rw [sum_fiberwise_of_maps_to hT (fun i => a i * f i), ← Finset.mul_sum] at hsum
  refine (hsum.trans (mul_le_mul_of_nonneg_left (geom_overlap hz hz' hm)
    (by unfold highCap; positivity))).trans_eq ?_
  unfold highCap z
  ring

private def midCap (n : ℕ) := 11/2 * (2:ℝ)^(-2 * ((n:ℝ) - 1) / 3)

private theorem mid_cost {n d L : ℕ} (h : n < d) :
    Selberg.sharpCost L (d-2) ≤ midCap n := by
  unfold Selberg.sharpCost midCap
  refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
  have hh : (n:ℝ) ≤ ((d-2:ℕ):ℝ) + 1 := by exact_mod_cast (show n ≤ d-2+1 by omega)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [hh]

/-- A uniform finite estimate using the common modulus, two grouped
middle ranges, and the extra saving on the top degree levels. -/
theorem wordProd_refined {ι : Type*} (I : Finset ι) (l : ι → Lin) (D : ι → R)
    (a : ι → ℝ) (m : ℕ) (hm : 127 ≤ m)
    (hl : ∀ i ∈ I, Ann (D i) (l i)) (hx : ∀ i ∈ I, IsCoprime X (D i))
    (hσ : ∀ i ∈ I, smallMod ∣ D i)
    (hd : ∀ i ∈ I, (D i).natDegree ≤ 2*(m/6) + 2)
    (hi : Set.InjOn l (I : Set ι))
    (ha : ∀ i ∈ I, a i ≤ Selberg.sharpCost (m/6-1) ((D i).natDegree-4))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u^2 + v^2 = 1) :
    (∑ i ∈ I, a i * wordProd m (word (l i)) u v) ≤ refinedPacket m u v := by
  let d (i : ι) := (D i).natDegree - 2
  let w (i : ι) := word (l i)
  let f (i : ι) := wordProd m (w i) u v
  have hf (i) : 0 ≤ f i := wordProd_nonneg hu hv _ _
  have had (i : ι) (h : i ∈ I) : a i ≤ Selberg.sharpCost (m/6-1) (d i-2) := by
    rw [show d i-2 = (D i).natDegree-4 by unfold d; omega]
    exact ha i h
  have hd' (i : ι) (h : i ∈ I) : d i ≤ 2*(m/6) := by
    have := hd i h
    unfold d
    omega
  have hb (J : Finset ι) (hs : J ⊆ I) (n : ℕ) (he : ∀ i ∈ J, d i ≤ n) :
      BlocksInj J w (2*n) := by
    refine blocksInj_shift (D := D) (fun i h => hl i (hs h)) (fun i h => hx i (hs h))
      (fun i h => hσ i (hs h)) ?_ (hi.mono (show (J : Set ι) ⊆ (I : Set ι) from hs))
    intro i h
    have h' := he i h
    unfold d at h'
    omega
  let I₄ := I.filter fun i => d i ≤ m/4
  let I₆ := I₄.filter fun i => d i ≤ m/6
  let I₈ := I₆.filter fun i => d i ≤ m/8
  have h₄ : I₄ ⊆ I := filter_subset _ _
  have h₆ : I₆ ⊆ I := (filter_subset _ _).trans h₄
  have h₈ : I₈ ⊆ I := (filter_subset _ _).trans h₆
  have low : (∑ i ∈ I₈, a i * f i) ≤
      u^m + v^m + 2*((m/8 : ℕ) : ℝ)*(v^4*u^(m-4*(m/8)-2)+u^4*v^(m-4*(m/8)-2)) := by
    have h' := hb I₈ h₈ (m/8) (fun i h => (mem_filter.mp h).2)
    have hlow : ∀ i ∈ I₈, a i ≤ 1 := fun i h =>
      (had i (h₈ h)).trans ((min_le_left _ _).trans (min_le_left _ _))
    refine (weighted hlow hf).trans ?_
    rw [one_mul]
    exact wordProd_low h' (by omega) (by omega) hu hv huv
  have mid₁ : (∑ i ∈ I₆ with ¬ d i ≤ m/8, a i * f i) ≤ midCap (m/8) * (max u v)^40 := by
    let J := I₆.filter fun i => ¬ d i ≤ m/8
    have hs : J ⊆ I := (filter_subset _ _).trans h₆
    have h' := hb J hs (m/6) (fun i h => (mem_filter.mp (mem_filter.mp h).1).2)
    have ha' (i) (h : i ∈ J) : a i ≤ midCap (m/8) :=
      (had i (hs h)).trans (mid_cost (lt_of_not_ge (mem_filter.mp h).2))
    have h₁ : max u v ≤ 1 := max_le (by nlinarith [sq_nonneg v]) (by nlinarith [sq_nonneg u])
    refine (weighted ha' hf).trans (mul_le_mul_of_nonneg_left ?_ (by unfold midCap; positivity))
    refine (wordProd_middle_pow (m := m) h' (by omega) hu hv huv
      (le_max_left u v) (le_max_right u v)).trans ?_
    exact pow_le_pow_of_le_one (hu.trans (le_max_left _ _)) h₁ (by omega)
  have mid₂ : (∑ i ∈ I₄ with ¬ d i ≤ m/6, a i * f i) ≤ midCap (m/6) := by
    let J := I₄.filter fun i => ¬ d i ≤ m/6
    have hs : J ⊆ I := (filter_subset _ _).trans h₄
    have h' := hb J hs (m/4) (fun i h => (mem_filter.mp (mem_filter.mp h).1).2)
    have ha' (i) (h : i ∈ J) : a i ≤ midCap (m/6) :=
      (had i (hs h)).trans (mid_cost (lt_of_not_ge (mem_filter.mp h).2))
    refine (weighted ha' hf).trans ?_
    exact mul_le_of_le_one_right (by unfold midCap; positivity)
      (wordProd_middle h' (by omega) hu hv huv)
  have high := sharp_overlap (a := a) hm hd' hb
    (fun i h => (had i h).trans (min_le_right _ _)) hu hv huv
  change (∑ i ∈ I, a i * f i) ≤ _
  have split (J : Finset ι) (n : ℕ) :=
    (sum_filter_add_sum_filter_not J (fun i => d i ≤ n) (fun i => a i * f i)).symm
  rw [split I (m/4)]
  refine add_le_add ?_ high
  change (∑ i ∈ I₄, a i * f i) ≤ _
  rw [split I₄ (m/6)]
  refine add_le_add ?_ mid₂
  change (∑ i ∈ I₆, a i * f i) ≤ _
  rw [split I₆ (m/8)]
  exact add_le_add low mid₁

end PosSplit.Hamming

end

namespace PosSplit.Hamming

private theorem single_weight_bound {m : ℕ} (hm : 255 ≤ m) {C b : ℝ}
    (hb : (3 * (((m / 6 - 2 : ℕ) : ℝ)) + 11) / 16 ≤ b)
    (hC : C * b^2 ≤ (2 : ℝ)^m * b / 16 * ((1722/1000 : ℝ) / Real.sqrt m)) :
    C ≤ (115/1000 : ℝ) * 2^(m+1) / (m+1 : ℕ) := by
  have hr : 15 ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (show (15 : ℕ)^2 ≤ m by omega)
  have hm' : ((m+1 : ℕ) : ℝ) ≤ 6 * (((m / 6 - 2 : ℕ) : ℝ)) + 22 := by
    exact_mod_cast (show m+1 ≤ 6 * (m/6-2) + 22 by omega)
  have hm'' : ((m+1 : ℕ) : ℝ) ≤ 32*b := by linarith only [hb, hm']
  have hb' : 0 < b := by linarith [show (0 : ℝ) < ((m+1 : ℕ) : ℝ) by positivity]
  have hx : (1722/1000 : ℝ) / Real.sqrt m ≤ 115/1000 := by
    apply (div_le_iff₀ (show 0 < Real.sqrt (m : ℝ) by linarith only [hr])).mpr
    linarith only [hr]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < ((m+1 : ℕ) : ℝ))).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < b^2 by positivity)
  rw [mul_right_comm C]
  calc
    _ ≤ ((2:ℝ)^m * b / 16 * (115/1000)) * (32*b) :=
      mul_le_mul (hC.trans <| mul_le_mul_of_nonneg_left hx (by positivity)) hm''
        (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring

open Polynomial Selberg

theorem hamming_const {m : ℕ} (hm : 255 ≤ m) {C : ℝ}
    (hC : C * (B (X * smallMod) (m/6-2))^2 ≤
      (2:ℝ)^m * B (X * smallMod) (m/6-2) / 16 * ((1722/1000 : ℝ) / Real.sqrt m)) :
    C ≤ (115/1000:ℝ) * 2^(m+1) / (m+1:ℕ) :=
  single_weight_bound hm (B_small (by omega : 3 ≤ m / 6 - 2)) hC

end PosSplit.Hamming

/-! Final Hamming sieve budget for degree at least 128. -/

namespace PosSplit.Hamming

private theorem packet_budget {m : ℕ} (hm : 127 ≤ m) {b : ℝ}
    (hb : (3 * (((m/6-1 : ℕ) : ℝ)) + 11) / 16 ≤ b) :
    ((m+1 : ℕ) : ℝ) * ((166/100:ℝ) / Real.sqrt m +
      (if m=127 then 5/1000 else 42/10000 : ℝ)) ≤ 278/1000 * (16*b) := by
  have hr : 11 ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (show (11 : ℕ)^2 ≤ m by omega)
  have h₁ : ((m+1 : ℕ) : ℝ) * ((166/100:ℝ) / Real.sqrt m) ≤
      (166/100:ℝ) * (Real.sqrt m + 1/11) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    push_cast
    linarith only [hr, Real.sq_sqrt (Nat.cast_nonneg m)]
  rw [mul_add]
  apply (add_le_add_left h₁ _).trans
  by_cases hs : m ≤ 130
  · have hs' : (m:ℝ) ≤ 130 := by exact_mod_cast hs
    have hsr : Real.sqrt m ≤ 11402/1000 := by
      rw [Real.sqrt_le_iff]
      constructor <;> linarith only [hs']
    have hmin : (20:ℝ) ≤ ((m/6-1 : ℕ) : ℝ) := by
      exact_mod_cast (show 20 ≤ m/6-1 by omega)
    have hcap : (if m=127 then 5/1000 else 42/10000 : ℝ) ≤ 5/1000 := by
      split <;> norm_num
    apply (add_le_add_right (mul_le_mul_of_nonneg_left hcap
      (Nat.cast_nonneg (m+1))) _).trans
    push_cast
    linarith only [hs', hsr, hmin, hb]
  · rw [ite_eq_right (by omega : m ≠ 127)]
    have hsr : 1144/100 ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hs' : (131:ℝ) ≤ m := by exact_mod_cast (show 131 ≤ m by omega)
      linarith only [hs']
    have hmin : (m:ℝ) ≤ 6 * ((m/6-1 : ℕ) : ℝ) + 11 := by
      exact_mod_cast (show m ≤ 6 * (m/6-1) + 11 by omega)
    push_cast
    linarith only [hsr, hmin, hb, Real.sq_sqrt (Nat.cast_nonneg m),
      sq_nonneg (Real.sqrt m - 1144/100)]

open Polynomial Selberg

theorem hamming_const128 {m : ℕ} (hm : 127 ≤ m) {C : ℝ}
    (hC : C * (B (X * smallMod) (m/6-1))^2 ≤
      (2:ℝ)^m * B (X * smallMod) (m/6-1) / 16 * ((166/100:ℝ) / Real.sqrt m +
      (if m=127 then 5/1000 else 42/10000 : ℝ))) :
    C ≤ (139/1000:ℝ) * 2^(m+1) / (m+1:ℕ) := by
  let b := B (X * smallMod) (m/6-1)
  have hb := B_small (by omega : 3 ≤ m/6-1)
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < ((m+1 : ℕ) : ℝ))).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < b^2 by positivity)
  rw [mul_right_comm C]
  apply (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg (m+1))).trans
  rw [mul_assoc, mul_comm _ ((m+1:ℕ):ℝ)]
  apply (mul_le_mul_of_nonneg_left (packet_budget hm hb)
    (show (0:ℝ) ≤ 2^m * b / 16 by positivity)).trans
  unfold b
  rw [pow_succ]
  exact le_of_eq (by ring)

end PosSplit.Hamming

/-! Character expansion of the nonnegative sieve weight in one residue class. -/

noncomputable section
namespace PosSplit.Hamming
open Polynomial Finset
open scoped Classical

private lemma prim_to_ann {D : R} {l : Lin} (h : Prim D l) : Ann D l :=
  (h D).mpr dvd_rfl

private lemma primFreq_one : primFreq 1 = {0} := by
  ext l
  rw [mem_primFreq one_ne_zero, mem_singleton]
  constructor
  · intro hl
    apply LinearMap.ext
    intro G
    simpa using prim_to_ann hl G
  · rintro rfl
    intro D
    simp [Ann]

private lemma primFreq_prime {p : R} (hp : Irreducible p) :
    primFreq p = (freq p).erase 0 := by
  ext l
  rw [mem_primFreq hp.ne_zero, mem_erase, mem_freq hp.ne_zero]
  constructor
  · intro hl
    refine ⟨?_, prim_to_ann hl⟩
    rintro rfl
    exact hp.not_isUnit (isUnit_of_dvd_one ((hl 1).mp (by simp [Ann])))
  · exact fun h => prim_of_ne_zero hp h.2 h.1

private lemma primFreq_prime_sum {p : R} (hp : Irreducible p) (G : R) :
    ∑ l ∈ primFreq p, phase (l G) = Selberg.a p G := by
  have h0 : (0 : Lin) ∈ freq p := (mem_freq hp.ne_zero).mpr (by simp [Ann])
  have h := sum_erase_add (freq p) (fun l => phase (l G)) h0
  rw [freq_sum hp.ne_zero, LinearMap.zero_apply, phase_zero] at h
  rw [primFreq_prime hp, Selberg.a, Selberg.size]
  exact eq_sub_of_add_eq h

private lemma primFreq_mul_sum {D E : R} (hD : D ≠ 0) (hE : E ≠ 0)
    (h : IsCoprime D E) (G : R) :
    (∑ l ∈ primFreq D, phase (l G)) * (∑ t ∈ primFreq E, phase (t G)) =
      ∑ u ∈ primFreq (D * E), phase (u G) := by
  rw [sum_mul_sum, ← sum_product (primFreq D) (primFreq E) (fun u : Lin × Lin => phase (u.1 G) * phase (u.2 G))]
  refine sum_bij (fun u _ => u.1 + u.2) ?_ ?_ ?_ ?_
  · rintro ⟨l,t⟩ ht
    rw [mem_product, mem_primFreq hD, mem_primFreq hE] at ht
    exact (mem_primFreq (mul_ne_zero hD hE)).mpr (prim_add h ht.1 ht.2)
  · rintro ⟨l,t⟩ hlt ⟨l',t'⟩ hlt' heq
    rw [mem_product, mem_primFreq hD, mem_primFreq hE] at hlt hlt'
    obtain ⟨hl,ht⟩ := ann_add_inj h (prim_to_ann hlt.1) (prim_to_ann hlt'.1)
      (prim_to_ann hlt.2) (prim_to_ann hlt'.2) heq
    exact Prod.ext hl ht
  · intro u hu
    obtain ⟨l,t,hl,ht,he⟩ := prim_add_surj h ((mem_primFreq (mul_ne_zero hD hE)).mp hu)
    exact ⟨(l,t), mem_product.mpr ⟨(mem_primFreq hD).mpr hl, (mem_primFreq hE).mpr ht⟩, he⟩
  · intro u _
    rw [LinearMap.add_apply, phase_add]

private lemma coprime_prod_erase {S : Finset R} {M : R} {L : ℕ}
    {p : R} (hp : p ∉ S) (h : insert p S ∈ Selberg.sets M L) :
    IsCoprime p (∏ q ∈ S, q) := by
  have hir := (Selberg.mem_sets.mp h).1
  have hp' := (hir p (mem_insert_self _ _)).1
  apply IsCoprime.prod_right
  intro q hq
  rw [hp'.coprime_iff_not_dvd]
  intro hd
  have he := hp'.associated_of_dvd (hir q (mem_insert_of_mem hq)).1 hd
  have hs : {p} ∈ Selberg.sets M L :=
    Selberg.mem_sets_of_subset (singleton_subset_iff.mpr (mem_insert_self _ _)) h
  have ht : {q} ∈ Selberg.sets M L :=
    Selberg.mem_sets_of_subset (singleton_subset_iff.mpr (mem_insert_of_mem hq)) h
  have : p = q := singleton_inj.mp (selberg_prod_inj hs ht (by simpa using he))
  exact hp (this.symm ▸ hq)

private lemma primFreq_prod_sum {S : Finset R} {M : R} {L : ℕ}
    (hS : S ∈ Selberg.sets M L) (G : R) :
    (∏ p ∈ S, Selberg.a p G) = ∑ u ∈ primFreq (∏ p ∈ S, p), phase (u G) := by
  induction S using Finset.induction_on with
  | empty => simp [primFreq_one]
  | @insert p S hp ih =>
    have hp' := ((Selberg.mem_sets.mp hS).1 p (mem_insert_self _ _)).1
    have hT := Selberg.mem_sets_of_subset (subset_insert p S) hS
    rw [prod_insert hp, prod_insert hp, ← primFreq_prime_sum hp', ih hT,
      primFreq_mul_sum hp'.ne_zero (Selberg.prod_ne_zero hT) (coprime_prod_erase hp hS)]

abbrev Idx := (_ : Finset R) × (Lin × Lin)

def indices (L : ℕ) : Finset Idx :=
  (Selberg.sets (X * smallMod) (2*L)).sigma fun S =>
    (freq smallMod) ×ˢ primFreq (∏ p ∈ S, p)

def character (i : Idx) : Lin := i.2.1 + i.2.2

def modulus (i : Idx) : R := smallMod * ∏ p ∈ i.1, p

lemma mem_indices {i : Idx} {L : ℕ} :
    i ∈ indices L ↔ i.1 ∈ Selberg.sets (X * smallMod) (2*L) ∧
      Ann smallMod i.2.1 ∧ Prim (∏ p ∈ i.1, p) i.2.2 := by
  rw [indices, mem_sigma, mem_product, mem_freq smallMod_ne_zero]
  exact and_congr_right fun h => and_congr_right fun _ =>
    mem_primFreq (Selberg.prod_ne_zero h)

lemma character_inj (L : ℕ) : Set.InjOn character (indices L : Set Idx) := by
  rintro ⟨S,l,t⟩ hi ⟨T,l',t'⟩ hj heq
  obtain ⟨hS, hl, ht⟩ := mem_indices.mp hi
  obtain ⟨hT, hl', ht'⟩ := mem_indices.mp hj
  obtain ⟨ha,h1,h2⟩ := prim_add_unique (Selberg.prod_coprime_of_mem_sets hS).of_mul_left_right
    (Selberg.prod_coprime_of_mem_sets hT).of_mul_left_right hl hl' ht ht' heq
  have hst : S = T := selberg_prod_inj hS hT ha
  change l = l' at h1
  change t = t' at h2
  rw [hst,h1,h2]

lemma character_ann {i : Idx} {L : ℕ} (hi : i ∈ indices L) :
    Ann (modulus i) (character i) :=
  ann_add (mem_indices.mp hi).2.1 (prim_to_ann (mem_indices.mp hi).2.2)

lemma modulus_coprime {i : Idx} {L : ℕ} (hi : i ∈ indices L) :
    IsCoprime X (modulus i) := by
  have hx : IsCoprime X smallMod := by
    rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [smallMod, phi3]
  exact hx.mul_right (Selberg.prod_coprime_of_mem_sets (mem_indices.mp hi).1).of_mul_left_left

lemma modulus_degree {i : Idx} {L : ℕ} (hi : i ∈ indices L) :
    (modulus i).natDegree = 4 + Selberg.deg i.1 := by
  have hs := (mem_indices.mp hi).1
  rw [modulus, natDegree_mul smallMod_ne_zero (Selberg.prod_ne_zero hs),
    Selberg.natDegree_prod_eq_deg hs, natDegree_smallMod]

lemma modulus_le {m : ℕ} (hm : 255 ≤ m) (i : Idx) (hi : i ∈ indices (m/6-2)) :
    (modulus i).natDegree ≤ m/3 := by
  rw [modulus_degree hi]
  have := (Selberg.mem_sets.mp (mem_indices.mp hi).1).2
  omega

/-- Expand any degree-truncated square coefficient formula in one residue class. -/
theorem weight_expansion_of {L : ℕ} (a : R) (cost : ℕ → ℝ)
    (d : Finset R → ℝ)
    (hd : ∀ S ∈ Selberg.sets (X * smallMod) (2*L),
      |d S| ≤ Selberg.B (X * smallMod) L * cost (Selberg.deg S))
    (he : ∀ G : R, Selberg.V (X * smallMod) L G ^ 2 =
      ∑ S ∈ Selberg.sets (X * smallMod) (2*L), d S * ∏ p ∈ S, Selberg.a p G) :
    ∃ u : Idx → ℝ, (∀ i ∈ indices L,
        |u i| ≤ Selberg.B (X * smallMod) L * cost ((modulus i).natDegree - 4)) ∧
      ∀ G : R, 16 * (if smallMod ∣ G - a then Selberg.V (X * smallMod) L G ^ 2 else 0) =
        ∑ i ∈ indices L, u i * phase (character i G) := by
  refine ⟨fun i => d i.1 * phase (i.2.1 (-a)), ?_, ?_⟩
  · intro i hi
    have hS := (mem_indices.mp hi).1
    rw [abs_mul, abs_phase, mul_one, modulus_degree hi, Nat.add_sub_cancel_left]
    exact hd _ hS
  intro G
  have hs : (∑ l ∈ freq smallMod, phase (l (G - a))) =
      (16:ℝ) * (if smallMod ∣ G - a then 1 else 0) := by
    rw [freq_sum smallMod_ne_zero, natDegree_smallMod]
    norm_num
  rw [show (if smallMod ∣ G - a then Selberg.V (X * smallMod) L G ^ 2 else 0) =
      (if smallMod ∣ G - a then (1:ℝ) else 0) * Selberg.V (X * smallMod) L G ^ 2 by
      split <;> simp, ← mul_assoc, ← hs, he G, indices, sum_sigma, Finset.mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [primFreq_prod_sum hS, sum_product, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [character, LinearMap.add_apply, sub_eq_add_neg, map_add, phase_add]
  ring

/-- The coefficient majorant and the exact expansion share the same index set. -/
theorem weight_expansion (L : ℕ) (a : R) :
    ∃ u : Idx → ℝ, (∀ i ∈ indices L,
        |u i| ≤ Selberg.B (X * smallMod) L *
          min 1 (8 * (2:ℝ)^(-2 * (((modulus i).natDegree - 4 : ℕ) : ℝ) / 3))) ∧
      ∀ G : R, 16 * (if smallMod ∣ G - a then Selberg.V (X * smallMod) L G ^ 2 else 0) =
        ∑ i ∈ indices L, u i * phase (character i G) := by
  obtain ⟨d,_,hd,he⟩ := Selberg.V_sq (X * smallMod) L
  refine weight_expansion_of a (fun e => min 1 (8 * (2:ℝ)^(-2 * (e:ℝ) / 3))) d ?_ he
  intro S hS
  exact (hd _ hS).trans (mul_le_mul_of_nonneg_left (Selberg.prod_b_decay hS)
    (Selberg.B_pos _ _).le)

end PosSplit.Hamming

end

/-! The alternating-sum obstruction for a pair of specified small-modulus classes. -/

noncomputable section
namespace PosSplit
open Polynomial Finset
open scoped Classical BigOperators

namespace Hamming

variable {m : ℕ}

/-- The common analytic input to the two ranges of sieve parameters. -/
def AveragedBound (m L : ℕ) (u : Idx → ℝ) (ζ : ℂ) (K : ℝ) : Prop :=
  (∑ i ∈ indices L, |u i| *
      ((2:ℝ)^m * 𝔼 j ∈ range (2*(m+1)), wordProd m (word (character i)) (c ζ j) (s ζ j))) ≤
      (2:ℝ)^m * Selberg.B (X * smallMod) L * K

lemma averaged_of_pointwise {L : ℕ} {u : Idx → ℝ} {ζ : ℂ} {K : ℝ}
    {P : ℝ → ℝ → ℝ}
    (hf : ∀ j : ℕ, (∑ i ∈ indices L, (|u i| / Selberg.B (X * smallMod) L) *
      wordProd m (word (character i)) (c ζ j) (s ζ j)) ≤ P (c ζ j) (s ζ j))
    (he : (𝔼 j ∈ range (2*(m+1)), P (c ζ j) (s ζ j)) ≤ K) :
    AveragedBound m L u ζ K := by
  let B := Selberg.B (X * smallMod) L
  have hB : 0 < B := Selberg.B_pos _ _
  unfold AveragedBound
  let I := indices L
  let J := range (2*(m+1))
  let a (i : Idx) := |u i| / B
  let f (i : Idx) (j : ℕ) := wordProd m (word (character i)) (c ζ j) (s ζ j)
  calc
    _ = (2:ℝ)^m * B * ∑ i ∈ I, 𝔼 j ∈ J, a i * f i j := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_expect]
      dsimp [a,f,J]
      field_simp
    _ ≤ _ := by
      rw [← expect_sum_comm]
      exact mul_le_mul_of_nonneg_left
        ((expect_le_expect fun j _ => hf j).trans he) (by positivity)

private lemma packet_average (hm : 255 ≤ m) {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*(m+1)))
    (u : Idx → ℝ)
    (hu : ∀ i ∈ indices (m/6-2), |u i| ≤ Selberg.B (X * smallMod) (m/6-2) *
      min 1 (8 * (2:ℝ)^(-2 * (((modulus i).natDegree - 4 : ℕ) : ℝ) / 3))) :
    AveragedBound m (m/6-2) u ζ ((1722/1000:ℝ) / Real.sqrt m) := by
  let B := Selberg.B (X * smallMod) (m/6-2)
  have hB : 0 < B := Selberg.B_pos _ _
  let I := indices (m/6-2)
  let a (i : Idx) := |u i| / B
  have ha (i : Idx) (hi : i ∈ I) :
      a i ≤ min 1 (8 * (2:ℝ)^(-2 * (((modulus i).natDegree - 4 : ℕ) : ℝ) / 3)) := by
    rw [show a i = |u i| / B from rfl, div_le_iff₀ hB, mul_comm]
    exact hu i hi
  apply averaged_of_pointwise (P := momentPacket m) _ (momentPacket_le hm hz)
  intro j
  exact wordProd_packet I character modulus a m hm (fun _ hi => character_ann hi)
    (fun _ hi => modulus_coprime hi) (modulus_le hm) (character_inj _) ha
    (c_nonneg ζ j) (s_nonneg ζ j) (c_sq_add_s_sq hz (by omega) j)

/-- Sum the Selberg weights over a translated Hamming sphere in one congruence class. -/
private theorem layer_sum {L : ℕ} (a : R) (b : Fin m → F) {k : ℕ} (hk : k ≤ m)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*(m+1))) {u : Idx → ℝ} {K : ℝ}
    (he : ∀ G : R, 16 * (if smallMod ∣ G - a then Selberg.V (X * smallMod) L G ^ 2 else 0) =
      ∑ i ∈ indices L, u i * phase (character i G))
    (hp : AveragedBound m L u ζ K) :
    (∑ v : Fin m → F with wt b v = k,
        if smallMod ∣ cube v - a then Selberg.V (X * smallMod) L (cube v) ^ 2 else 0) ≤
      (2:ℝ)^m * Selberg.B (X * smallMod) L / 16 * K := by
  let T := univ.filter fun v : Fin m → F => wt b v = k
  have hs (i : Idx) : |∑ v ∈ T, phase (character i (cube v))| ≤
      (2:ℝ)^m * 𝔼 j ∈ range (2*(m+1)), wordProd m (word (character i)) (c ζ j) (s ζ j) := by
    unfold T
    rw [sum_filter]
    exact weight_abs_le b hk (character i) hz
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 16)
  rw [Finset.mul_sum, sum_congr rfl (fun v _ => he (cube v)), sum_comm]
  calc
    _ ≤ ∑ i ∈ indices L, |u i| *
        ((2:ℝ)^m * 𝔼 j ∈ range (2*(m+1)), wordProd m (word (character i)) (c ζ j) (s ζ j)) := by
      refine sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hs i) (abs_nonneg _)
    _ ≤ _ := by
      apply hp.trans_eq
      ring

def badClass (f : Polynomial ℤ) (n : ℕ) (a : R) : Finset R :=
  (primes n).filter fun G => smallMod ∣ G - a ∧ (liftH f n G).eval (-1) = 0

/-- Apply an averaged Fourier bound to the alternating-sum obstruction. -/
theorem class_bound (f : Polynomial ℤ) {L : ℕ} (hm : 2 ≤ m+1) (hL : L < m+1) (a : R)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ (2*(m+1))) {u : Idx → ℝ} {K : ℝ}
    (hex : ∀ G : R, 16 * (if smallMod ∣ G - a then Selberg.V (X * smallMod) L G ^ 2 else 0) =
      ∑ i ∈ indices L, u i * phase (character i G))
    (hp : AveragedBound m L u ζ K) :
    ((badClass f (m+1) a).card : ℝ) * (Selberg.B (X * smallMod) L)^2 ≤
      (2:ℝ)^m * Selberg.B (X * smallMod) L / 16 * K := by
  let S := badClass f (m+1) a
  let e (G : R) : Fin m → F := fun i => G.coeff (i.val+1)
  have hs (G : R) (hG : G ∈ S) : G ∈ primes (m+1) ∧ smallMod ∣ G-a ∧
      (liftH f (m+1) G).eval (-1) = 0 := mem_filter.mp hG
  have he (G : R) (hG : G ∈ S) : cube (e G) = G := by
    have hp := (hs G hG).1
    obtain ⟨h1,h2⟩ := mem_monics.mp (mem_primes.mp hp).1
    exact cube_of_coeff h1 h2 (prime_zero (by omega) hp)
  have hi : Set.InjOn e (S : Set R) := fun G hG H hH h =>
    (he G hG).symm.trans ((congrArg cube h).trans (he H hH))
  obtain ⟨b,k,hk,hv⟩ := eval_mask f (m+1) (by omega)
  apply le_trans _ (layer_sum a b hk hz hex hp)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum_of_injOn e hi
  · intro v h
    obtain ⟨G,hG,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _, hv G (hs G hG).2.2⟩
  · intro G hG
    rw [he G hG, ite_eq_left (hs G hG).2.1, Selberg.V_prime _ (hs G hG).1 hL]
  · intro v _ _
    split <;> positivity

private theorem single_class (f : Polynomial ℤ) (hm : 255 ≤ m) (a : R) :
    ((badClass f (m+1) a).card : ℝ) ≤ (115/1000:ℝ) * 2^(m+1) / (m+1 : ℕ) := by
  let L := m/6-2
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(2*(m+1) : ℕ))
  have hz : IsPrimitiveRoot ζ (2*(m+1)) := Complex.isPrimitiveRoot_exp _ (by omega)
  obtain ⟨u,hu,he⟩ := weight_expansion L a
  apply hamming_const hm
  exact class_bound f (by omega) (by omega) a hz he
    (packet_average hm hz u hu)

theorem pair_le (f : Polynomial ℤ) (n : ℕ) (a b : R) :
    (((pairBase n a b).filter fun G => (liftH f n G).eval (-1) = 0).card : ℝ) ≤
      ((badClass f n a).card : ℝ) + ((badClass f n b).card : ℝ) := by
  have hu : ((pairBase n a b).filter fun G => (liftH f n G).eval (-1) = 0) ⊆
      Hamming.badClass f n a ∪ Hamming.badClass f n b := by
    intro G hG
    simp only [mem_filter, mem_pairBase] at hG
    simp only [mem_union, Hamming.badClass, mem_filter]
    tauto
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card hu).trans (card_union_le _ _))

end Hamming

/-- At most 23 percent of the prime-polynomial scale is lost to a zero at −1. -/
theorem badEval_bound (f : Polynomial ℤ) {n : ℕ} (hn : 256 ≤ n) (a b : R) :
    (((pairBase n a b).filter fun G => (liftH f n G).eval (-1) = 0).card : ℝ) ≤
      (230/1000:ℝ) * 2^n / n := by
  cases n with
  | zero => omega
  | succ m =>
    have h : 255 ≤ m := by omega
    apply (Hamming.pair_le _ _ _ _).trans
    exact (add_le_add (Hamming.single_class f h a) (Hamming.single_class f h b)).trans_eq
      (by ring)

end PosSplit

end

/-! Improved sieve and overlap bounds in degrees 128 through 255. -/

noncomputable section
namespace PosSplit
open Polynomial Finset
open scoped BigOperators Classical

namespace Hamming

private theorem high_le {m : ℕ} (hm : 127 ≤ m) :
    (2:ℝ)^(4 + 5 * ((m/6-1 : ℕ) : ℝ) / 2 - (m:ℝ)/2) ≤ 1/720 := by
  have hm' : 5 * ((m/6-1 : ℕ) : ℝ) + 27 ≤ (m:ℝ) := by
    exact_mod_cast (show 5*(m/6-1)+27 ≤ m by omega)
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show 4 + 5 * ((m/6-1 : ℕ) : ℝ) / 2 - (m:ℝ)/2 ≤ -19/2 by linarith only [hm'])).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

private theorem middle_le {m : ℕ} (hm : 127 ≤ m) :
    (2:ℝ)^(-2 * (((m/6:ℕ):ℝ) - 1) / 3) ≤ 1/10240 := by
  have hm' : (21:ℝ) ≤ ((m/6:ℕ):ℝ) := by exact_mod_cast (show 21 ≤ m/6 by omega)
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show -2 * (((m/6:ℕ):ℝ) - 1) / 3 ≤ -40/3 by linarith only [hm'])).trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

private theorem near_le {m : ℕ} (hm : 127 ≤ m) :
    (2:ℝ)^(-2 * (((m/8:ℕ):ℝ) - 1) / 3) ≤ if m = 127 then 1/640 else 1/1024 := by
  split
  · subst m
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  · have hm' : (16:ℝ) ≤ ((m/8:ℕ):ℝ) := by exact_mod_cast (show 16 ≤ m/8 by omega)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -2 * (((m/8:ℕ):ℝ) - 1) / 3 ≤ -10 by linarith only [hm'])).trans ?_
    norm_num

private theorem refined_moment {ζ : ℂ} {m : ℕ} (hm : 127 ≤ m)
    (hlow : (𝔼 i ∈ range (2*(m+1)), ((c ζ i)^m + (s ζ i)^m + 2*((m/8 : ℕ):ℝ) *
       ((s ζ i)^4 * (c ζ i)^(m-4*(m/8)-2) + (c ζ i)^4 * (s ζ i)^(m-4*(m/8)-2)))) ≤
       (166/100:ℝ) / Real.sqrt m)
    (hmax : (𝔼 i ∈ range (2*(m+1)), (max (c ζ i) (s ζ i))^40) ≤ (251/1000:ℝ))
    (hoverlap : (𝔼 i ∈ range (2*(m+1)), ((c ζ i + s ζ i) / Real.sqrt 2)^20) ≤
      (353/1000:ℝ)) :
    (𝔼 i ∈ range (2*(m+1)), refinedPacket m (c ζ i) (s ζ i)) ≤
      (166/100:ℝ) / Real.sqrt m + (if m = 127 then 5/1000 else 42/10000 : ℝ) := by
  have he : (range (2*(m+1))).Nonempty := nonempty_range_iff.mpr (by omega)
  simp only [refinedPacket, expect_add_distrib, ← Finset.mul_expect, expect_const he]
  simp only [expect_add_distrib, ← Finset.mul_expect] at hlow
  have ha := mul_le_mul
    (mul_le_mul_of_nonneg_left (near_le hm) (by norm_num : (0:ℝ) ≤ 11/2))
    hmax (expect_nonneg fun _ _ => by positivity)
    (by split <;> norm_num)
  have hb := mul_le_mul_of_nonneg_left (middle_le hm) (by norm_num : (0:ℝ) ≤ 11/2)
  have hc := mul_le_mul
    (mul_le_mul_of_nonneg_left (high_le hm) (by norm_num : (0:ℝ) ≤ (3/2)*(5/2)))
    (add_le_add_left hoverlap (3/40))
    (add_nonneg (expect_nonneg fun _ _ => by positivity) (by positivity))
    (by positivity)
  split_ifs at ha ⊢ <;> linarith only [hlow, ha, hb, hc]

private theorem refined_single (f : Polynomial ℤ) {m : ℕ} (hm : 127 ≤ m) (a : R) :
    ((badClass f (m+1) a).card : ℝ) ≤ (139/1000:ℝ) * 2^(m+1) / (m+1 : ℕ) := by
  let L := m/6-1
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(2*(m+1) : ℕ))
  have hz : IsPrimitiveRoot ζ (2*(m+1)) := Complex.isPrimitiveRoot_exp _ (by omega)
  obtain ⟨d,_,hd,he⟩ := Selberg.V_sq_tail (show 19 ≤ L by unfold L; omega)
  obtain ⟨u,hu,hex⟩ := weight_expansion_of a (Selberg.sharpCost L) d hd he
  apply hamming_const128 hm
  apply class_bound f (by omega) (by omega) a hz hex
  apply averaged_of_pointwise (P := refinedPacket m) _
    (refined_moment hm (packet_low hm hz) (packet_max hm hz) (packet_overlap hm hz))
  intro j
  have hw (i : Idx) (hi : i ∈ indices L) :
      |u i| / Selberg.B (X * smallMod) L ≤ Selberg.sharpCost L ((modulus i).natDegree-4) := by
    rw [div_le_iff₀ (Selberg.B_pos _ _), mul_comm]
    exact hu i hi
  have hd' (i : Idx) (hi : i ∈ indices L) : (modulus i).natDegree ≤ 2*(m/6)+2 := by
    rw [modulus_degree hi]
    have h := (Selberg.mem_sets.mp (mem_indices.mp hi).1).2
    unfold L at h
    omega
  exact wordProd_refined (indices L) character modulus
    (fun i => |u i| / Selberg.B (X * smallMod) L) m hm
    (fun _ hi => character_ann hi) (fun _ hi => modulus_coprime hi)
    (fun i _ => dvd_mul_right smallMod (∏ p ∈ i.1, p)) hd' (character_inj L) hw
    (c_nonneg ζ j) (s_nonneg ζ j) (c_sq_add_s_sq hz (by omega) j)

end Hamming

theorem badEval_bound128 (f : Polynomial ℤ) {n : ℕ} (hn : 128 ≤ n) (a b : R) :
    (((pairBase n a b).filter fun G => (liftH f n G).eval (-1) = 0).card : ℝ) ≤
      (278/1000:ℝ) * 2^n / n := by
  by_cases hold : 256 ≤ n
  · exact (badEval_bound f hold a b).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num) (by positivity)) (by positivity))
  cases n with
  | zero => omega
  | succ m =>
    have h : 127 ≤ m := by omega
    apply (Hamming.pair_le _ _ _ _).trans
    exact (add_le_add (Hamming.refined_single f h a) (Hamming.refined_single f h b)).trans_eq
      (by ring)

end PosSplit

end
