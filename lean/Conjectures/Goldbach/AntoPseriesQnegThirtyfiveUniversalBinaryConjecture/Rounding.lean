import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SplineProduct

/-! Signed Kronecker substitution. The product of the inputs is paired
with a reversed vector of test values. Lower places contribute less than
half a unit and higher places are multiples of the radix. -/
namespace Disc35.Pack
open Model Spline

set_option maxHeartbeats 3000000 in
def dual (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i x => Nat.add (Nat.mul x b) (f i))

set_option maxHeartbeats 3000000 in
def budget (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i x => Nat.add x (f i))

set_option maxHeartbeats 3000000 in
def Near (b t : ℕ) (x y : ℤ) (a : ℕ) : Prop :=
  |y| ≤ (a:ℤ) ∧ ∃ q : ℤ, |x-(y+q*b)*t| * b ≤ (a:ℤ)*t

set_option maxHeartbeats 3000000 in
theorem Near.zero (b t : ℕ) : Near b t 0 0 0 := ⟨by simp,0,by simp⟩

set_option maxHeartbeats 3000000 in
theorem Near.add {b t a d : ℕ} {x y u v : ℤ}
    (l : Near b t x y a) (r : Near b t u v d) :
    Near b t (x+u) (y+v) (a+d) := by
  obtain ⟨h,q,hq⟩ := l
  obtain ⟨k,p,hp⟩ := r
  refine ⟨(abs_add_le _ _).trans (by push_cast; linarith),q+p,?_⟩
  rw [show x+u-(y+v+(q+p)*b)*t = (x-(y+q*b)*t)+(u-(v+p*b)*t) by ring]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg b)).trans
    (by push_cast; linarith)

set_option maxHeartbeats 3000000 in
theorem Near.scale {b t a : ℕ} {x y : ℤ} (c : ℤ) (l : Near b t x y a) :
    Near b t (c*x) (c*y) (c.natAbs*a) := by
  obtain ⟨h,q,hq⟩ := l
  refine ⟨?_,c*q,?_⟩
  · rw [abs_mul,Nat.cast_mul,Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [show c*x-(c*y+c*q*b)*t = c*(x-(y+q*b)*t) by ring,abs_mul,
    Nat.cast_mul,Int.natCast_natAbs,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)

set_option maxHeartbeats 3000000 in
theorem Near.shift {b t a : ℕ} {x y : ℤ} (l : Near b t x y a) :
    Near b (t*b) (x*b) y a := by
  obtain ⟨h,q,hq⟩ := l
  refine ⟨h,q,?_⟩
  rw [Nat.cast_mul,← mul_assoc,← sub_mul,abs_mul,show |(b:ℤ)| = (b:ℤ) from abs_of_nonneg (Nat.cast_nonneg b)]
  exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg b)).trans_eq (by ring)

set_option maxHeartbeats 3000000 in
theorem dual_near (b : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (i n : ℕ) :
    Near b (b^n) ((b:ℤ)^(i+1) * dual b f n) (if i < n then (f i:ℤ) else 0)
      (budget f n) := by
  induction n with
  | zero => simpa [budget,dual] using Near.zero b 1
  | succ n ih =>
    have g : Near b (b^n*b) ((b:ℤ)^(i+1)*f n)
        (if i = n then (f n:ℤ) else 0) (f n) := by
      by_cases e : i = n
      · subst i
        refine ⟨by simp,0,?_⟩
        simp only [ite_true, Nat.cast_mul,Nat.cast_pow,pow_succ,zero_mul,add_zero]
        rw [mul_comm _ (f n:ℤ),sub_self,abs_zero,zero_mul]
        positivity
      rw [ite_eq_right e]
      refine ⟨by simp,?_⟩
      rcases lt_or_gt_of_ne e with hi|hi
      · refine ⟨0,?_⟩
        simp only [zero_mul,add_zero,sub_zero,Nat.cast_mul,Nat.cast_pow,
          abs_of_nonneg (by positivity : 0 ≤ (b:ℤ)^(i+1)*f n)]
        have hle : (b:ℤ)^(i+1) ≤ (b:ℤ)^n :=
          pow_le_pow_right₀ (by exact_mod_cast hb : (1:ℤ) ≤ b) hi
        rw [mul_comm _ (f n:ℤ),mul_assoc]
        gcongr
      refine ⟨(b:ℤ)^(i-n-1)*f n,?_⟩
      rw [Nat.cast_mul,Nat.cast_pow,zero_add,
        show (b:ℤ)^(i+1)*f n = (b:ℤ)^(i-n-1)*f n * b * ((b:ℤ)^n*b) by
          rw [show i+1 = i-n-1+1+(n+1) by omega,pow_add,pow_succ,pow_succ]; ring,
        sub_self,abs_zero,zero_mul]
      positivity
    have h := ih.shift.add g
    change Near b (b^(n+1)) ((b:ℤ)^(i+1) * ((dual b f n*b+f n : ℕ):ℤ)) _
      (budget f n + f n)
    rw [pow_succ b, Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc]
    convert h using 1
    split_ifs with h1 h2 h3 <;> first | omega | simp_all

set_option maxHeartbeats 3000000 in
def index (s : ℕ) (j : Jet) := Nat.add (Nat.mul s j.z) (Nat.add j.k 1)
set_option maxHeartbeats 3000000 in
def encode (s b : ℕ) (p : List Jet) : ℤ :=
  listSum (fun j => j.c * (↑(Nat.pow b (index s j)):ℤ)) p
set_option maxHeartbeats 3000000 in
def size (p : List Jet) := listSum (fun j => j.c.natAbs) p
set_option maxHeartbeats 3000000 in
def test (s : ℕ) (f : ℕ → ℕ) (p : List Jet) : ℤ :=
  listSum (fun j => j.c * (f (index s j):ℤ)) p

set_option maxHeartbeats 3000000 in
theorem encode_near (s b : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (n : ℕ) (p : List Jet)
    (cut : ∀ j ∈ p, n ≤ index s j → f (index s j) = 0) :
    Near b (b^n) (encode s b p * (b:ℤ) * dual b f n) (test s f p) (size p * budget f n) := by
  induction p with
  | nil => simpa [test,size,encode] using Near.zero b (b^n)
  | cons j p ih =>
    have g := dual_near b hb f (index s j) n
    rw [show (if index s j < n then (f (index s j):ℤ) else 0) = (f (index s j):ℤ) by
      split
      · rfl
      · rw [cut j (by simp) (by omega)];simp] at g
    have h := (g.scale j.c).add (ih (fun x hx => cut x (List.mem_cons_of_mem _ hx)))
    simp only [encode,listSum_cons,test,size,add_mul,mul_assoc,pow_succ] at h ⊢
    exact h

set_option maxHeartbeats 3000000 in
def read (b t : ℕ) (p : ℤ) : ℕ :=
  (((2*p+t) / (2*(t:ℤ))) % b).toNat

set_option maxHeartbeats 3000000 in
theorem outward_arithmetic {b t a : ℕ} {x y : ℤ} (ht : 0 < t)
    (h : Near b t x y a) (ha : 2*a < b) (hy : 0 ≤ y) :
    (read b t x : ℤ) = y := by
  obtain ⟨h,q,hq⟩ := h
  have hb : (0:ℤ) < b := by omega
  have ht' : (0:ℤ) < t := by omega
  have hd : 2 * |x-(y+q*b)*t| < (t:ℤ) := by
    apply lt_of_mul_lt_mul_right _ hb.le
    have hh := mul_lt_mul_of_pos_right (show 2*(a:ℤ)<b by omega) ht'
    linarith only [hh,hq]
  have he : (2*x+t) / (2*(t:ℤ)) = y+q*b := by
    rw [Int.ediv_eq_iff_of_pos (by positivity)]
    constructor <;> linarith only [hd,le_abs_self (x-(y+q*b)*t), neg_le_abs (x-(y+q*b)*t)]
  have hyb : y < (b:ℤ) := lt_of_le_of_lt ((le_abs_self y).trans h) (by omega)
  rw [read,he,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hy hyb, Int.toNat_of_nonneg hy]

set_option maxHeartbeats 3000000 in
theorem index_merge (s : ℕ) (a b : Jet) : index s (merge a b) = index s a + index s b := by
  simp [index,merge,Nat.mul_add]
  omega

set_option maxHeartbeats 3000000 in
theorem sum_append {α β : Type} [AddMonoid β] (f : α → β) (p q : List α) :
    listSum f (p++q) = listSum f p + listSum f q := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih,add_assoc]

set_option maxHeartbeats 3000000 in
theorem sum_tensor {R : Type} [Semiring R] (f : Jet → R)
    (h : ∀ a b, f (merge a b) = f a * f b) (p q : List Jet) :
    listSum f (tensor p q) = listSum f p * listSum f q := by
  induction p with
  | nil => simp [tensor]
  | cons a p ih =>
    have aux : listSum f (q.map (merge a)) = f a * listSum f q := by
      clear ih
      induction q with
      | nil => simp
      | cons b q ih => simp [h,ih,mul_add]
    rw [show tensor (a::p) q = q.map (merge a) ++ tensor p q from rfl,
      sum_append,aux,ih,listSum_cons,add_mul]

set_option maxHeartbeats 3000000 in
def packed (s b : ℕ) (p : List ℕ) :=
  p.foldr (fun i x => encode s b (table i) * x) 1

set_option maxHeartbeats 3000000 in
theorem product_hom {R : Type} [Semiring R] (f : Jet → R)
    (h : ∀ a b, f (merge a b) = f a * f b) (p : List ℕ) (hp : p ≠ []) :
    listSum f (product p) = p.foldr (fun i x => listSum f (table i) * x) 1 := by
  induction p with
  | nil => contradiction
  | cons i p ih =>
    cases p with
    | nil => simp [product]
    | cons j p => rw [product,sum_tensor f h,ih (by simp)]; rfl

set_option maxHeartbeats 3000000 in
theorem packed_correct (s b : ℕ) (p : List ℕ) (hp : p ≠ []) :
    packed s b p = encode s b (product p) := by
  symm
  apply product_hom _ _ _ hp
  intro x y
  rw [index_merge,show b.pow (index s x + index s y) = b.pow (index s x)*b.pow (index s y) from Nat.pow_add b _ _,Nat.cast_mul]
  change x.c*y.c * _ = _
  ring

set_option maxHeartbeats 3000000 in
theorem size_correct (p : List ℕ) (hp : p ≠ []) :
    across (fun i => size (table i)) p = size (product p) := by
  symm
  exact product_hom (fun j => j.c.natAbs) (fun x y => Int.natAbs_mul _ _) p hp

end Disc35.Pack
