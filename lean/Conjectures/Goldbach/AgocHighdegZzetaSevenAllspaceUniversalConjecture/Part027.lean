import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part026
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part025
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part024

-- ScreenMatrix
section
/-!
# Exchangeable trace moments for one sieve band

Use the difference of a single coordinate both on an initial segment expansion and
on the full matrix. In the square function, at most the first hit along
each position is charged for the original sample.
-/

open scoped Matrix.Norms.L2Operator ComplexOrder Classical BigOperators
open Matrix Finset
namespace Seven
noncomputable section
namespace Screen

private lemma convex_left (f : ℕ → ℕ → ℝ)
    (h : ∀ i j, 2*f (i+1) (j+1) ≤ f i (j+2) + f (i+2) j)
    (i j : ℕ) (hl : f (i+1) j ≤ f i (j+1)) :
    f i (j+1) ≤ f 0 (i+j+1) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have h₁ : f (i+1) (j+1) ≤ f i (j+2) := by linarith only [hl,h i j]
    exact h₁.trans (by simpa [Nat.add_assoc,add_comm 1 j] using ih (j+1) h₁)

private lemma convex_le (f : ℕ → ℕ → ℝ)
    (h : ∀ i j, 2*f (i+1) (j+1) ≤ f i (j+2) + f (i+2) j)
    (i j : ℕ) : f i j ≤ max (f 0 (i+j)) (f (i+j) 0) := by
  cases j with
  | zero => simp
  | succ j =>
    by_cases hl : f (i+1) j ≤ f i (j+1)
    · exact le_max_of_le_left (convex_left f h i j hl)
    have h' (i j) : 2*f (j+1) (i+1) ≤ f (j+2) i + f j (i+2) := by
      rw [add_comm (f _ _)]; exact h j i
    have h₁ := convex_left (fun i j => f j i) h' j i (le_of_not_ge hl)
    exact le_max_of_le_right ((le_of_not_ge hl).trans (by simpa [add_comm j i,add_assoc i j] using h₁))

variable {V : Type*} [Fintype V] [DecidableEq V]
  {X Y M N : Matrix V V ℂ}

def tr (A : Matrix V V ℂ) := (trace A).re

omit [DecidableEq V] in
lemma tr_nonneg (A : Matrix V V ℂ) : 0 ≤ tr (Aᴴ*A) :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).1

omit [DecidableEq V] in
lemma tr_square (A B : Matrix V V ℂ) :
    2 * tr (Aᴴ * B) ≤ tr (Aᴴ * A) + tr (Bᴴ * B) := by
  have ht := tr_nonneg (A-B)
  have he : tr (Bᴴ * A) = tr (Aᴴ * B) := by
    unfold tr
    rw [show Bᴴ * A = (Aᴴ * B)ᴴ by simp,trace_conjTranspose]
    simp
  simp only [tr,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re] at ht
  unfold tr at he ⊢
  linarith

lemma tr_cross (hX : X.IsHermitian) (hY : Y.IsHermitian) (hM : M.IsHermitian)
    (N : Matrix V V ℂ) (a b c d : ℕ) :
    tr ((X^a * M * Y^c)ᴴ * (X^b * N * Y^d)) =
      tr (M * X^(a+b) * N * Y^(c+d)) := by
  rw [tr,tr,conjTranspose_mul,conjTranspose_mul,conjTranspose_pow,conjTranspose_pow,
    hM.eq,hX.eq,hY.eq,add_comm c d,pow_add,pow_add]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (Y^c)]
  simp only [Matrix.mul_assoc]

lemma tr_split (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hM : M.IsHermitian) (hN : N.IsHermitian) (a b c d : ℕ) :
    2 * tr (M * X^(a+b) * N * Y^(c+d)) ≤
      tr (M * X^(a+a) * M * Y^(c+c)) + tr (N * X^(b+b) * N * Y^(d+d)) := by
  simpa only [tr_cross hX hY hM,tr_cross hX hY hN] using
    tr_square (X^a * M * Y^c) (X^b * N * Y^d)

lemma tr_edge (hX : X.IsHermitian) (hY : Y.IsHermitian) (hM : M.IsHermitian)
    (a b : ℕ) :
    tr (M * X^(a+a) * M * Y^(b+b)) ≤
      tr (M^2 * X^(2*(a+b))) + tr (M^2 * Y^(2*(a+b))) := by
  let f (i j : ℕ) := tr (M * X^(i+i) * M * Y^(j+j))
  have hc (i j) : 2*f (i+1) (j+1) ≤ f i (j+2) + f (i+2) j := by
    unfold f
    simpa only [show i+1+(i+1)=i+(i+2) by omega,
      show j+1+(j+1)=j+2+j by omega] using tr_split hX hY hM hM i (i+2) (j+2) j
  have hp (i j) : 0 ≤ f i j := by
    rw [show f i j = _ from (tr_cross hX hY hM M i i j j).symm]
    exact tr_nonneg _
  have h₁ : f 0 (a+b) = tr (M^2 * Y^(2*(a+b))) := by
    simp [f,sq,two_mul]
  have h₂ : f (a+b) 0 = tr (M^2 * X^(2*(a+b))) := by
    simp only [f,tr,sq,two_mul,zero_add,pow_zero,Matrix.mul_one]
    rw [trace_mul_cycle]
  refine (convex_le f hc a b).trans ?_
  rw [← h₁,← h₂]
  exact max_le (le_add_of_nonneg_left (hp _ _)) (le_add_of_nonneg_right (hp _ _))

lemma tr_cross_bound (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hM : M.IsHermitian) (hN : N.IsHermitian) {i j k : ℕ} (h : i+j = 2*k) :
    2 * tr (M * X^i * N * Y^j) ≤
      (tr (M^2 * X^(2*k)) + tr (M^2 * Y^(2*k))) +
      (tr (N^2 * X^(2*k)) + tr (N^2 * Y^(2*k))) := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄⟩ : ∃ a b c d : ℕ, a+b=i ∧ c+d=j ∧ a+c=k ∧ b+d=k :=
    ⟨i/2,i-i/2,j-j/2,j/2,by omega,by omega,by omega,by omega⟩
  rw [← h₁,← h₂]
  exact (tr_split hX hY hM hN a b c d).trans
    (add_le_add (by simpa [h₃] using tr_edge hX hY hM a c)
      (by simpa [h₄] using tr_edge hX hY hN b d))

lemma tr_diff (hX : X.IsHermitian) (hY : Y.IsHermitian) (hM : M.IsHermitian) (k : ℕ) :
    2 * tr (M * (X^(2*k+1)-Y^(2*k+1))) ≤
      (2*k+1:ℝ) * ((tr (M^2 * X^(2*k)) + tr (M^2 * Y^(2*k))) +
      (tr ((X-Y)^2 * X^(2*k)) + tr ((X-Y)^2 * Y^(2*k)))) := by
  let E := (tr (M^2 * X^(2*k)) + tr (M^2 * Y^(2*k))) +
    (tr ((X-Y)^2 * X^(2*k)) + tr ((X-Y)^2 * Y^(2*k)))
  have ht (i j : ℕ) (h : i+j = 2*k+1) :
      2 * tr (M * (X^i-Y^i) * Y^j) ≤ i*E := by
    induction i generalizing j with
    | zero => simp [tr]
    | succ i ih =>
      have he : M * (X^(i+1)-Y^(i+1)) * Y^j =
          M * X^i * (X-Y) * Y^j + M * (X^i-Y^i) * Y^(j+1) := by
        rw [pow_succ,pow_succ,pow_succ']
        simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
        abel
      rw [he,tr,trace_add,Complex.add_re,mul_add,Nat.cast_succ,add_mul,one_mul,add_comm (i*E)]
      exact add_le_add (tr_cross_bound hX hY hM (hX.sub hY) (by omega : i+j=2*k))
        (ih (j+1) (by omega))
  simpa using ht (2*k+1) 0 rfl

def sqcol (A : Matrix V V ℂ) (i : V) := ∑ j, ‖A j i‖ ^ 2

def sqrow (A : Matrix V V ℂ) (j : V) := ∑ i, ‖A j i‖ ^ 2

omit [DecidableEq V] in
lemma tr_col (A : Matrix V V ℂ) :
    tr (Aᴴ*A) = ∑ i,sqcol A i := by
  simp only [tr,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,sqcol,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp

omit [DecidableEq V] in
lemma tr_row (A : Matrix V V ℂ) :
    tr (Aᴴ*A) = ∑ j,sqrow A j := by
  rw [tr_col]
  exact sum_comm

lemma tr_energy (hX : X.IsHermitian) (hM : M.IsHermitian) (k : ℕ) :
    tr (M^2 * X^(2*k)) = tr ((M * X^k)ᴴ*(M * X^k)) := by
  simp only [tr,conjTranspose_mul,conjTranspose_pow,hM.eq,hX.eq,two_mul,pow_add,sq,
    Matrix.mul_assoc]
  rw [trace_mul_comm (X^k)]
  simp only [Matrix.mul_assoc]

lemma tr_contract (C A : Matrix V V ℂ) :
    tr ((C*A)ᴴ*(C*A)) ≤ ‖C‖^2 * tr (Aᴴ*A) := by
  rw [tr_col,tr_col,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  let x : EuclideanSpace ℂ V := (EuclideanSpace.equiv _ _).symm (fun j => A j i)
  let y : EuclideanSpace ℂ V := (EuclideanSpace.equiv _ _).symm (fun j => (C*A) j i)
  have hy : ‖y‖ ≤ ‖C‖ * ‖x‖ := C.l2_opNorm_mulVec x
  have h := pow_le_pow_left₀ (norm_nonneg _) hy 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

def weight (f : V → ℝ) := diagonal (fun i => (f i:ℂ))
def block (C : Matrix V V ℂ) (f : V → ℝ) := Cᴴ * weight f * C

omit [Fintype V] in
lemma weight_h (f : V → ℝ) : (weight f).IsHermitian := by
  simp [weight,IsHermitian]

lemma block_h (C : Matrix V V ℂ) (f : V → ℝ) : (block C f).IsHermitian := by
  simp only [block,IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose,(weight_h f).eq,
    Matrix.mul_assoc]

lemma block_sub (C : Matrix V V ℂ) (f g : V → ℝ) :
    block C f - block C g = block C (fun v => f v - g v) := by
  simp only [block,← Matrix.sub_mul,← Matrix.mul_sub,weight,Complex.ofReal_sub,diagonal_sub]

lemma tr_weight (f : V → ℝ) (A : Matrix V V ℂ) :
    tr ((weight f * A)ᴴ * (weight f * A)) = ∑ v, f v ^ 2 * sqrow A v := by
  rw [tr_row]
  refine sum_congr rfl fun i _ => ?_
  simp only [sqrow,weight,diagonal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,Finset.mul_sum]

def charge (C X : Matrix V V ℂ) (k : ℕ) (v : V) := sqrow (C * X^k) v
lemma charge_nonneg (C X : Matrix V V ℂ) (k : ℕ) (v : V) : 0 ≤ charge C X k v :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma charge_le (hX : X.IsHermitian) {C : Matrix V V ℂ} (hC : ‖C‖ ≤ 1) (k : ℕ) :
    (∑ i,charge C X k i) ≤ tr (X^(2*k)) := by
  have ht := tr_contract C (X^k)
  have hl := mul_le_of_le_one_left (tr_nonneg (X^k))
    (show ‖C‖^2 ≤ 1 by simpa using pow_le_pow_left₀ (norm_nonneg _) hC 2)
  have h := ht.trans hl
  rw [tr_row,conjTranspose_pow,hX.eq,← pow_add,← two_mul] at h
  exact h

lemma block_square {C : Matrix V V ℂ} {a b f g : V → ℝ} {τ : ℝ}
    (hX : X.IsHermitian) (k : ℕ)
    (ha : ‖weight a * C‖^2 ≤ τ) (hb : ‖weight b * C‖^2 ≤ τ)
    (hd : ∀ v, (a v + b v) * f v = f v) (hf : ∀ v, f v ^ 2 ≤ g v) :
    tr ((block C f)^2 * X^(2*k)) ≤ 4*τ * ∑ v, g v * charge C X k v := by
  let B := weight a * C + weight b * C
  have h₁ : ‖Bᴴ‖^2 ≤ 4*τ := by
    rw [l2_opNorm_conjTranspose]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [ha,hb,sq_nonneg (‖weight a * C‖-‖weight b * C‖)]
  have h₂ : Bᴴ * weight f = Cᴴ * weight f := by
    rw [show B = (weight a + weight b) * C by rw [Matrix.add_mul],
      conjTranspose_mul,conjTranspose_add,(weight_h _).eq,(weight_h _).eq,Matrix.mul_assoc]
    congr 1
    simp only [weight,Matrix.add_mul,diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.add_apply,diagonal_apply_eq]
      have := hd i
      rw [add_mul] at this
      exact_mod_cast this
    · simp [diagonal_apply_ne _ h]
  have he : block C f * X^k = Bᴴ * (weight f * (C*X^k)) := by
    rw [← Matrix.mul_assoc,h₂,block,Matrix.mul_assoc _ C]
  rw [tr_energy hX (block_h _ _) k,he]
  refine (tr_contract _ _).trans (mul_le_mul h₁ ?_ (tr_nonneg _) ((sq_nonneg _).trans h₁))
  rw [tr_weight]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hf i) (charge_nonneg C X k i)

lemma exchange_bound {C : Matrix V V ℂ} {a b f f' g : V → ℝ} {τ : ℝ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : X-Y = block C f') (k : ℕ)
    (ha : ‖weight a * C‖^2 ≤ τ) (hb : ‖weight b * C‖^2 ≤ τ)
    (hd : ∀ v, (a v + b v) * f v = f v) (hf : ∀ v, f v ^ 2 ≤ g v)
    (hd' : ∀ v, (a v + b v) * f' v = f' v) (hf' : ∀ v, f' v ^ 2 ≤ g v) :
    tr (block C f * (X^(2*k+1)-Y^(2*k+1))) ≤
      ((2*k+1:ℝ)*4*τ) * ((∑ v, g v * charge C X k v) + ∑ v, g v * charge C Y k v) := by
  have h := tr_diff hX hY (block_h C f) k
  rw [hXY] at h
  have h₁ := add_le_add (add_le_add (block_square hX k ha hb hd hf)
    (block_square hY k ha hb hd hf)) (add_le_add (block_square hX k ha hb hd' hf')
    (block_square hY k ha hb hd' hf'))
  linarith only [h.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))]

def pair (C : Matrix V V ℂ) (f : V → ℝ) (Z : Matrix V V ℂ) :=
  tr (block C f * Z)

lemma pair_formula (C : Matrix V V ℂ) (f : V → ℝ) (Z : Matrix V V ℂ) :
    pair C f Z = ∑ v,f v * (((C*Z)*Cᴴ) v v).re := by
  unfold pair block tr weight
  rw [Matrix.mul_assoc _ C,trace_mul_cycle]
  simp [trace,mul_comm (f _)]

lemma pair_sub (C : Matrix V V ℂ) (f g : V → ℝ) (X Y : Matrix V V ℂ) :
    pair C f X - pair C g X - (pair C f Y - pair C g Y) =
    tr (block C (fun v => f v - g v) * (X-Y)) := by
  rw [← block_sub]
  simp only [pair,tr,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re]

variable {P : Type*} [DecidableEq P] {F : P → Type*}

def flip (p : P) : ((∀ i,F i) × F p) ≃ ((∀ i,F i) × F p) where
  toFun s := (Function.update s.1 p s.2,s.1 p)
  invFun s := (Function.update s.1 p s.2,s.1 p)
  left_inv s := by simp
  right_inv s := by simp

variable [Fintype P] [∀ i,Fintype (F i)]

lemma swap (p : P) (f : (∀ i,F i) → (∀ i,F i) → ℝ) :
    (𝔼 x, 𝔼 y : F p, f x (Function.update x p y)) =
      (𝔼 x, 𝔼 y : F p, f (Function.update x p y) x) := by
  let g (s : (∀ i,F i) × F p) := f s.1 (Function.update s.1 p s.2)
  let g' (s : (∀ i,F i) × F p) := f (Function.update s.1 p s.2) s.1
  have he : (𝔼 s,g s) = 𝔼 s,g' s := by
    refine Fintype.expect_equiv (flip p) _ _ fun s => ?_
    simp [g,g',flip]
  rw [← univ_product_univ,expect_product,expect_product] at he
  exact he

def pay (C X : Matrix V V ℂ) (k : ℕ) (f : V → ℝ) :=
  ∑ v,f v * charge C X k v

lemma exchange (C : Matrix V V ℂ) (Z : (∀ i,F i) → Matrix V V ℂ)
    (k : ℕ) (p : P) (A : F p → V → ℝ) (f : (∀ i,F i) → V → ℝ)
    (g : (∀ i,F i) → (∀ i,F i) → V → ℝ) {τ : ℝ}
    (hZ : ∀ x, (Z x).IsHermitian) (hA : ∀ t, ‖weight (A t) * C‖^2 ≤ τ)
    (hg : ∀ x y, g x (Function.update x p y) = g (Function.update x p y) x)
    (hd : ∀ (x : ∀ i,F i) y,
      let u := Function.update x p y
      ∃ d : V → ℝ, Z x-Z u = block C d ∧
        (∀ v, (A (x p) v + A y v) * (f x v - f u v) = f x v - f u v) ∧
        (∀ v, (f x v - f u v)^2 ≤ g x u v) ∧
        (∀ v, (A (x p) v + A y v) * d v = d v) ∧ (∀ v, d v ^ 2 ≤ g x u v)) :
    (𝔼 x, 𝔼 y : F p, (pair C (f x) (Z x^(2*k+1)) -
      pair C (f (Function.update x p y)) (Z x^(2*k+1)))) ≤
      ((2*k+1:ℝ)*4*τ) * (𝔼 x, 𝔼 y : F p, pay C (Z x) k (g x (Function.update x p y))) := by
  let J x u := pair C (f x) (Z x^(2*k+1)) - pair C (f u) (Z x^(2*k+1))
  let Q x u := pay C (Z x) k (g x u)
  have he (x) (y : F p) : J x (Function.update x p y) + J (Function.update x p y) x ≤
      ((2*k+1:ℝ)*4*τ) * (Q x (Function.update x p y) + Q (Function.update x p y) x) := by
    obtain ⟨d,h₀,h₁,h₂,h₃,h₄⟩ := hd x y
    unfold J Q
    rw [← hg x y,show ∀ a b c : ℝ, a+(b-c)=a-(c-b) from fun a b c => by ring,pair_sub]
    exact exchange_bound (hZ x) (hZ _) h₀ k (hA _) (hA _) h₁ h₂ h₃ h₄
  have h := expect_le_expect (s:=univ) (fun x _ => expect_le_expect (s:=univ) (fun y _ => he x y))
  simp only [expect_add_distrib,← mul_expect] at h
  rw [← swap p J,← swap p Q] at h
  unfold J Q at h
  linarith only [h]

open Window

def hit (y : V → ∀ p,F p) (p : P) (a : F p) (v : V) : ℝ := if a=y v p then 1 else 0
def live (B : Finset P) (y : V → ∀ p,F p) (x : ∀ p,F p) (v : V) :=
  selAvoid B id y x v
def gap (F : P → Type*) [∀ p,Fintype (F p)] (p : P) := 1/(Fintype.card (F p) : ℝ)
def toll (F : P → Type*) [∀ p,Fintype (F p)] (B : Finset P) := ∑ p ∈ B,gap F p

variable {A B W : Finset P} (y : V → ∀ p,F p) {p : P}

omit [Fintype V] [DecidableEq V] [Fintype P] [∀ i,Fintype (F i)] in
lemma live_stable (hp : p ∉ B) (x : ∀ i,F i) (t : F p) (v : V) :
    live B y (Function.update x p t) v = live B y x v := by
  refine prod_congr rfl fun i hi => ?_
  simp [Function.update_of_ne (show i ≠ p from fun h => hp (h ▸ hi))]

omit [Fintype V] [DecidableEq V] [Fintype P] [∀ i,Fintype (F i)] in
lemma live_insert (hp : p ∉ B) (x : ∀ i,F i) (v : V) :
    live (insert p B) y x v = (1-hit y p (x p) v)*live B y x v := by
  rw [live,selAvoid,prod_insert hp]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype P] [∀ i,Fintype (F i)] [DecidableEq P] in
lemma live_binary (A : Finset P) (x : ∀ i,F i) (v : V) :
    live A y x v = 0 ∨ live A y x v = 1 := by
  by_cases h : ∀ p∈A,x p ≠ y v p
  · exact Or.inr (prod_eq_one fun p hp => by simp [h p hp])
  push Not at h
  obtain ⟨p,hp,he⟩ := h
  exact Or.inl (prod_eq_zero hp (by simp [he]))

omit [Fintype V] [DecidableEq V] [Fintype P] [∀ i,Fintype (F i)] [DecidableEq P] in
lemma live_mono (h : B ⊆ A) (x : ∀ i,F i) (v : V) : live A y x v ≤ live B y x v := by
  rcases live_binary y A x v with hA|hA
  · rcases live_binary y B x v with hB|hB <;> simp [hA,hB]
  have he (i) (hi : i ∈ B) : x i ≠ y v i := by
    intro he
    have : live A y x v = 0 := prod_eq_zero (h hi) (by simp [he])
    exact zero_ne_one (this.symm.trans hA)
  rw [hA]
  exact (prod_eq_one (s := B) fun i hi => by simp [he i hi]).symm.le

omit [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] in
lemma hit_mean (p : P) (v : V) :
    (𝔼 t : F p, hit y p t v) = gap F p := by
  simp [hit,gap]

def place (C : Matrix V V ℂ) (W A : Finset P) (y : V → ∀ p,F p) (x : ∀ p,F p) :=
  block C (localWeight W A id y x)

def stepCost (B : Finset P) (p : P) (y : V → ∀ p,F p) (x u : ∀ p,F p) (v : V) :=
  live B y x v * (hit y p (x p) v + hit y p (u p) v)

omit [Fintype V] [DecidableEq V] [Fintype P] in
lemma cost_increment (hp : p ∉ B) (hw : p ∉ W)
    (h : B ⊆ A) (ha : p ∈ A) (x : ∀ i,F i) (t : F p) (v : V) :
    let u := Function.update x p t
    let d := localWeight W A id y x v - localWeight W A id y u v
    (hit y p (x p) v + hit y p t v)*d = d ∧ d^2 ≤ stepCost B p y x u v := by
  let u := Function.update x p t
  have h₁ (x : ∀ i,F i) : live A y x v =
      (1-hit y p (x p) v)*live (A.erase p) y x v := by
    simpa only [insert_erase ha] using live_insert y (notMem_erase p A) x v
  have h₂ : localWeight W A id y x v - localWeight W A id y u v =
      live W y x v * live (A.erase p) y x v * (hit y p t v-hit y p (x p) v) := by
    change live W y x v * (live A y x v - survive F A) -
        live W y u v * (live A y u v - survive F A) = _
    rw [h₁,h₁ u,live_stable y hw,live_stable y (notMem_erase _ _)]
    simp only [u,Function.update_self]
    ring
  have h₃ := live_mono y (subset_erase.mpr ⟨h,hp⟩) x v
  change (hit y p (x p) v + hit y p t v) * _ = _ ∧ _ ≤ stepCost B p y x u v
  rw [h₂]
  unfold stepCost u
  rw [Function.update_self]
  rcases live_binary y W x v with hw|hw <;>
    rcases live_binary y (A.erase p) x v with ha|ha <;>
    rcases live_binary y B x v with hb|hb <;>
    simp [hw,ha,hb,hit] at h₃ ⊢ <;> split_ifs <;> norm_num <;> linarith only [h₃]

omit [Fintype V] [DecidableEq V] [Fintype P] in
lemma local_update (hp : p ∉ B) (hw : p ∉ W)
    (x : ∀ i,F i) (t : F p) (v : V) :
    localWeight W (insert p B) id y (Function.update x p t) v =
    live W y x v * ((1-hit y p t v)*live B y x v-survive F (insert p B)) := by
  change live W y _ v * (live (insert p B) y _ v - _) = _
  rw [live_insert y hp,live_stable y hw,live_stable y hp,Function.update_self]

variable [∀ i, Nonempty (F i)]

omit [Fintype P] in
lemma pair_increment (C : Matrix V V ℂ) (Z : Matrix V V ℂ)
    (hp : p ∉ B) (hw : p ∉ W) (x : ∀ i,F i) :
    (𝔼 t : F p, (pair C (localWeight W (insert p B) id y x) Z -
      pair C (localWeight W (insert p B) id y (Function.update x p t)) Z)) =
    pair C (localWeight W (insert p B) id y x) Z -
      (1-gap F p) * pair C (localWeight W B id y x) Z := by
  rw [expect_sub_distrib,Fintype.expect_const]
  congr 1
  simp only [pair_formula,expect_sum_comm,local_update y hp hw,← expect_mul,← mul_expect,
    expect_sub_distrib,Fintype.expect_const,hit_mean,Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have hs : survive F (insert p B) = (1-gap F p)*survive F B := prod_insert hp
  rw [hs]
  unfold localWeight live
  ring

omit [Fintype P] in
lemma pay_increment (C : Matrix V V ℂ) (Z : Matrix V V ℂ) (k : ℕ)
    (x : ∀ i,F i) (B : Finset P) (p : P) :
    (𝔼 t : F p, pay C Z k (stepCost B p y x (Function.update x p t))) =
    pay C Z k (fun v => live B y x v * (hit y p (x p) v + gap F p)) := by
  simp only [pay,stepCost,Function.update_self,expect_sum_comm,← expect_mul,← mul_expect,
    expect_add_distrib,Fintype.expect_const,hit_mean]

omit [Fintype P] [∀ i,Nonempty (F i)] in
lemma pay_step_bound (C : Matrix V V ℂ) (Z : Matrix V V ℂ) (k : ℕ)
    (x : ∀ i,F i) (hp : p ∉ B) :
    pay C Z k (fun v => 1-live B y x v+toll F B) +
      pay C Z k (fun v => live B y x v * (hit y p (x p) v + gap F p)) ≤
    pay C Z k (fun v => 1-live (insert p B) y x v+toll F (insert p B)) := by
  rw [pay,pay,pay,← Finset.sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [← add_mul,live_insert y hp,toll,toll,sum_insert hp]
  refine mul_le_mul_of_nonneg_right ?_ (charge_nonneg _ _ _ _)
  have hn : 0 ≤ gap F p := by unfold gap; positivity
  rcases live_binary y B x v with h|h <;> rw [h] <;> linarith

omit [Fintype P] [DecidableEq P] [∀ i,Nonempty (F i)] in
lemma pay_bound_nn (C : Matrix V V ℂ) (Z : Matrix V V ℂ) (k : ℕ)
    (x : ∀ i,F i) (B : Finset P) :
    0 ≤ pay C Z k (fun v => 1-live B y x v+toll F B) := by
  refine sum_nonneg fun v _ => mul_nonneg ?_ (charge_nonneg _ _ _ _)
  exact add_nonneg (sub_nonneg.mpr ((live_binary y B x v).elim
    (fun h => h.trans_le zero_le_one) Eq.le)) (sum_nonneg fun _ _ => by unfold gap; positivity)

set_option maxHeartbeats 600000 in
lemma pair_bound (C : Matrix V V ℂ) (k : ℕ) {τ : ℝ} (ht : 0 ≤ τ)
    (hd : Disjoint W A) (hc : ∀ p ∈ A, ∀ t, ‖weight (hit y p t)*C‖^2 ≤ τ)
    (B : Finset P) (hB : B ⊆ A) :
    (𝔼 x, pair C (localWeight W B id y x) (place C W A y x^(2*k+1))) ≤
      ((2*k+1:ℝ)*4*τ) * (𝔼 x, pay C (place C W A y x) k
        (fun v => 1-live B y x v+toll F B)) := by
  let Z := place C W A y
  let R : ℝ := (2*k+1)*4*τ
  have hR : 0 ≤ R := by unfold R; positivity
  induction B using Finset.induction_on with
  | empty =>
    simp [pair_formula,localWeight,selAvoid,survive,pay,live,toll]
  | @insert p B hp ih =>
    obtain ⟨ha,hb⟩ := insert_subset_iff.mp hB
    have hw : p ∉ W := fun h => disjoint_left.mp hd h ha
    have hh := exchange C Z k p (hit y p) (localWeight W (insert p B) id y)
      (stepCost B p y) (fun x => block_h C _) (hc p ha)
      (fun x t => by
        funext v
        rw [stepCost,stepCost,live_stable y hp,add_comm]) (by
        intro x t
        let u := Function.update x p t
        have h₁ := cost_increment (W := W) y hp hw (subset_insert p B) (mem_insert_self p B) x t
        have h₂ := cost_increment (W := W) y hp hw hb ha x t
        exact ⟨fun v => localWeight W A id y x v - localWeight W A id y u v,
          block_sub _ _ _,fun v => (h₁ v).1,fun v => (h₁ v).2,fun v => (h₂ v).1,fun v => (h₂ v).2⟩)
    simp only [pair_increment y C _ hp hw,pay_increment y,expect_sub_distrib,← mul_expect] at hh
    have hp' : 1-gap F p ∈ Set.Icc (0:ℝ) 1 := by
      simpa [gap,survive] using survive_bounds F {p}
    have ih' := (mul_le_mul_of_nonneg_left (ih hb) hp'.1).trans
      (mul_le_of_le_one_left (mul_nonneg hR (expect_nonneg
        (fun x _ => pay_bound_nn y C (Z x) k x B))) hp'.2)
    have hi := expect_le_expect (s := univ) (fun x _ => pay_step_bound y C (Z x) k x hp)
    rw [expect_add_distrib] at hi
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi hR)
    rw [mul_add,add_comm (R*_)]
    exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl ih')

omit [Fintype P] [DecidableEq P] [∀ i,Nonempty (F i)] in
lemma pay_trace {C : Matrix V V ℂ} (hC : ‖C‖ ≤ 1) (hX : X.IsHermitian)
    (k : ℕ) (x : ∀ i,F i) (A : Finset P) :
    pay C X k (fun v => 1-live A y x v+toll F A) ≤ (1+toll F A)*tr (X^(2*k)) := by
  have hn : 0 ≤ toll F A := sum_nonneg fun _ _ => by unfold gap; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (charge_le hX hC k) (by positivity))
  rw [pay,Finset.mul_sum]
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (charge_nonneg _ _ _ _)
  rcases live_binary y A x v with h|h <;> rw [h] <;> linarith

lemma trace_step (C : Matrix V V ℂ) (hC : ‖C‖ ≤ 1) (k : ℕ) {τ : ℝ} (ht : 0 ≤ τ)
    (hd : Disjoint W A) (hc : ∀ p ∈ A, ∀ t, ‖weight (hit y p t)*C‖^2 ≤ τ) :
    (𝔼 x,tr ((place C W A y x)^(2*(k+1)))) ≤
      ((2*k+1:ℝ)*4*τ)*(1+toll F A) * (𝔼 x,tr ((place C W A y x)^(2*k))) := by
  have h₁ (x : ∀ i,F i) : tr ((place C W A y x)^(2*(k+1))) =
      pair C (localWeight W A id y x) (place C W A y x^(2*k+1)) := by
    rw [show 2*(k+1)=2*k+1+1 from by omega,pow_succ']
    rfl
  simp_rw [h₁]
  refine (pair_bound y C k ht hd hc A Subset.rfl).trans ?_
  rw [mul_assoc ((2*k+1:ℝ)*4*τ) (1+toll F A)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_expect]
  exact expect_le_expect fun x _ => pay_trace y hC (block_h _ _) k x A

/-- A moment bound uniform in the history W. The dimension only appears once. -/
theorem ideal_trace (C : Matrix V V ℂ) (hC : ‖C‖ ≤ 1) (k : ℕ) {τ : ℝ} (ht : 0 ≤ τ)
    (hd : Disjoint W A) (hc : ∀ p ∈ A, ∀ t, ‖weight (hit y p t)*C‖^2 ≤ τ) :
    (𝔼 x,tr ((place C W A y x)^(2*k))) ≤
      (Fintype.card V:ℝ) * (8*k*τ*(1+toll F A))^k := by
  have hn : 0 ≤ toll F A := sum_nonneg fun _ _ => by unfold gap; positivity
  induction k with
  | zero => simp [tr]
  | succ k ih =>
    refine (trace_step y C hC k ht hd hc).trans
      ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
    rw [pow_succ,Nat.cast_succ]
    have h₁ : (2*k+1:ℝ)*4*τ*(1+toll F A) ≤ 8*(k+1:ℝ)*τ*(1+toll F A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht) (by positivity)
    have h₂ : (8*k*τ*(1+toll F A))^k ≤ (8*(k+1:ℝ)*τ*(1+toll F A))^k :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) ht) (by positivity)) k
    exact (mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)

variable {Ω : Type*} {S : Finset Ω} {w : Ω → ℝ} {a : Ω → ∀ p,F p}
    {ε τ η : ℝ} {k n : ℕ}

omit [Fintype P] in
theorem actual_trace (C : Matrix V V ℂ) (hC : ‖C‖ ≤ 1) (hn : 0 < n)
    (ht : 0 ≤ τ) (hd : Disjoint W A)
    (hc : ∀ p ∈ A, ∀ t, ‖weight (hit y p t)*C‖^2 ≤ τ)
    (hε : 0 ≤ ε) (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ d ⊆ W ∪ A, d.card ≤ k → CRTApprox S w F a d ε) :
    (∑ x ∈ S, w x * tr ((block C (localWeight W A a y x))^(2*n))) ≤
      (Fintype.card V:ℝ) * (8*n*τ*(1+toll F (W ∪ A)))^n +
        (Fintype.card V:ℝ)^(2*n) * (2^(2*n) * transferCost (2*n) k ε F (W ∪ A)) := by
  refine (pull_trace (2*n) (by positivity) C hC hd hε hw h y).trans (add_le_add_left ?_ _)
  let F' (p : ↑(W ∪ A)) := F p.val
  have h₁ (p) (hp : p ∈ part (W ∪ A) A) (t : F' p) :
      ‖weight (hit (pull F (W ∪ A) y) p t)*C‖^2 ≤ τ :=
    hc p.val ((part_mem _ _ _).mp hp) t
  have h₂ : toll F' (part (W ∪ A) A) ≤ toll F (W ∪ A) := by
    have he : (∑ p : ↑(W ∪ A),gap F' p) = toll F (W ∪ A) :=
      Finset.sum_finset_coe (gap F) _
    rw [← he]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by unfold gap; positivity
  refine (ideal_trace _ C hC n ht (parts_disjoint hd) h₁).trans ?_
  have h₃ : 0 ≤ toll F' (part (W ∪ A) A) := sum_nonneg fun _ _ => by unfold gap; positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add_right h₂ _) (by positivity)) n) (by positivity)

omit [Fintype P] in
theorem bad_bound [Nonempty V] (C : Matrix V V ℂ) (hC : ‖C‖ ≤ 1) (hn : 0 < n)
    (ht : 0 ≤ τ) (hd : Disjoint W A)
    (hc : ∀ p ∈ A, ∀ t, ‖weight (hit y p t)*C‖^2 ≤ τ)
    (hε : 0 ≤ ε) (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ d ⊆ W ∪ A, d.card ≤ k → CRTApprox S w F a d ε)
    {r : ℝ} (hr : 0 < r) :
    (∑ x ∈ S, w x * (if 1/r ≤ ‖block C (localWeight W A a y x)‖ then (1:ℝ) else 0)) ≤
      (Fintype.card V:ℝ) * (8*n*τ*(1+toll F (W ∪ A))*r^2)^n +
        (2*Fintype.card V*r)^(2*n) * transferCost (2*n) k ε F (W ∪ A) := by
  have h₁ := mul_le_mul_of_nonneg_right (actual_trace y C hC hn ht hd hc hε hw h)
    (show 0 ≤ r^(2*n) by positivity)
  refine (le_trans ?_ h₁).trans_eq ?_
  · rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hw x hx)
    have h₂ := mul_le_mul_of_nonneg_right (WedgeWalk.trace_even
      (block_h C (localWeight W A a y x)) n) (show 0 ≤ r^(2*n) by positivity)
    refine le_trans ?_ h₂
    rw [← mul_pow]
    split
    · rename_i hi
      exact one_le_pow₀ ((div_le_iff₀ hr).mp hi)
    · positivity
  · rw [add_mul,mul_pow _ (r^2),← pow_mul,mul_pow (2*_:ℝ),mul_pow (2:ℝ)]
    ring

open Real

private lemma small_base {x T : ℝ} (hx : 100 ≤ x) (ht : T ≤ x^2) :
    8*x^300*(1/x^2000)*(1+T)*(x^5)^2 ≤ exp (-4) := by
  have h : 1 ≤ x := by linarith
  have h₁ : x ≤ x^1684 := le_self_pow₀ h (by decide)
  have h₂ : 1+T ≤ 2*x^2 := by linarith [one_le_pow₀ (n:=2) h]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*x^300*(1/x^2000) by positivity)
  refine (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)).trans ?_
  have hp : 0 < x := by linarith
  refine le_trans ?_ (show 1/x^4 ≤ exp (-4) from ?_)
  · field_simp
    linarith only [hx,h₁]
  · rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (exp_pos _)
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_three]) 4

private lemma small_error {K : ℕ} {ε : ℝ} (hε : ε ≤ exp (-(K:ℝ))) :
    ε + 1/(2:ℝ)^K ≤ 2 * exp (-(K:ℝ)/2) := by
  have h₁ : exp ((1:ℝ)/2) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(1/2) = 1 by norm_num]
    linarith [exp_one_lt_three]
  rw [two_mul]
  refine add_le_add (hε.trans (Real.exp_le_exp.mpr (by linarith))) ?_
  rw [neg_div, Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (exp_pos _)
  rw [show (K:ℝ)/2 = K*(1/2:ℝ) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le h₁ _

private lemma large_product {x M T : ℝ} (hx : 100 ≤ x) (hM : 0 ≤ M)
    (hm : M ≤ exp (x^10)) (ht : T ≤ x^2) :
    2*M*x^5 ≤ exp (7*x^10) ∧
      2*x^300*(7*x^10) + (-x^600/2 + 2*(2*x^300)*T) ≤ -2*x^300 := by
  have h : 1 ≤ x := by linarith
  have h₀ : 0 < x := by linarith
  have h₁ : x ≤ x^10 := le_self_pow₀ h (by decide)
  have h₂ : x^2 ≤ x^10 := pow_le_pow_right₀ h (by decide)
  have h₃ : x^311 ≤ x^600 := pow_le_pow_right₀ h (by decide)
  constructor
  · have he : 2 ≤ exp (x^10) := by linarith [Real.add_one_le_exp (x^10)]
    have hp : x^5 ≤ exp (5*x^10) := by
      rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
      exact pow_le_pow_left₀ h₀.le (by linarith [Real.add_one_le_exp (x^10)]) _
    refine (mul_le_mul (mul_le_mul he hm hM (exp_pos _).le) hp (by positivity)
      (by positivity)).trans_eq ?_
    rw [← Real.exp_add,← Real.exp_add]
    ring_nf
  · have h₄ := mul_le_mul_of_nonneg_left (ht.trans h₂) (pow_nonneg h₀.le 300)
    have h₅ := mul_le_mul_of_nonneg_right hx (pow_nonneg h₀.le 310)
    have h₆ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 10) h) (pow_nonneg h₀.le 300)
    linarith only [h₃,h₄,h₅,h₆,pow_nonneg h₀.le 310]

private lemma numeric {x M T ε : ℝ} {n k : ℕ}
    (hx : 100 ≤ x) (hM : 0 ≤ M) (hm : M ≤ exp (x^10))
    (hT : 0 ≤ T) (ht : T ≤ x^2) (he : 0 ≤ ε) (hε : ε ≤ exp (-(k:ℝ)))
    (hn : (n:ℝ) = x^300) (hk : (k:ℝ) = x^600) :
    M * (8*n*(1/x^2000)*(1+T)*(x^5)^2)^n +
      (2*M*x^5)^(2*n) * ((ε+1/2^k)*exp (2*((2*n:ℕ):ℝ)*T)) ≤ exp (-(x^300)) := by
  have hp : 0 < x := by linarith
  have hh : 1 ≤ x := by linarith
  obtain ⟨h₁,h₂⟩ := large_product hx hM hm ht
  have h₃ : x^10 ≤ x^300 := pow_le_pow_right₀ hh (by decide)
  have h₄ : x ≤ x^300 := le_self_pow₀ hh (by decide)
  have hu : M * (8*n*(1/x^2000)*(1+T)*(x^5)^2)^n ≤ exp (-2*x^300) := by
    rw [hn]
    refine (mul_le_mul hm (pow_le_pow_left₀ (by positivity) (small_base hx ht) n)
      (by positivity) (exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,hn]
    linarith
  have hv : (2*M*x^5)^(2*n) * ((ε+1/2^k)*exp (2*((2*n:ℕ):ℝ)*T)) ≤
      2*exp (-2*x^300) := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ (2*n))
      (mul_le_mul_of_nonneg_right (small_error hε) (exp_pos _).le)
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,mul_assoc 2,mul_left_comm _ 2,← Real.exp_add,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat,hn,hk]
    exact h₂
  refine (add_le_add hu hv).trans ?_
  have ht : 3 ≤ exp (x^300) := by linarith [Real.add_one_le_exp (x^300)]
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right ht
    (exp_pos (-2*x^300)).le).trans_eq ?_)
  rw [← Real.exp_add]
  ring_nf

omit [Fintype P] in
/-- Real (weighted CRT) version. A uniform, pointwise operator assertion
    on the good centres, valid for every input vector simultaneously. -/
theorem bad_mass [Nonempty V] (R : ℕ) (hR : 100 ≤ R) (C : Matrix V V ℂ) (hC : ‖C‖ ≤ 1)
    (hd : Disjoint W A)
    (hc : ∀ p ∈ A, ∀ t, ‖weight (hit y p t)*C‖^2 ≤ 1/(R:ℝ)^2000)
    (hV : log (Fintype.card V : ℝ) ≤ (R:ℝ)^10)
    (hA : (∑ p ∈ W ∪ A, 1/(Fintype.card (F p):ℝ)) ≤ (R:ℝ)^2)
    (hε : 0 ≤ ε) (he : ε ≤ exp (-((R:ℝ)^600))) (hw : ∀ x ∈ S, 0 ≤ w x)
    (h : ∀ d ⊆ W ∪ A, d.card ≤ R^600 → CRTApprox S w F a d ε) :
    (∑ x ∈ S, w x * (if 1/(R:ℝ)^5 ≤ ‖Cᴴ * diagonal (fun v =>
      (localWeight W A a y x v:ℂ)) * C‖ then (1:ℝ) else 0)) ≤ exp (-((R:ℝ)^300)) := by
  have hr : 0 < R := by omega
  refine (bad_bound y C hC (n:=R^300) (by positivity) (by positivity) hd hc hε hw h
    (r:=(R:ℝ)^5) (by positivity)).trans ?_
  have hm := (Real.log_le_iff_le_exp (by positivity : 0 < (Fintype.card V:ℝ))).mp hV
  exact numeric (n:=R^300) (k:=R^600) (T:=toll F (W ∪ A)) (by exact_mod_cast hR)
    (by positivity) hm (sum_nonneg fun _ _ => by unfold gap; positivity) hA hε
    (by simpa only [Nat.cast_pow] using he) (Nat.cast_pow _ _) (Nat.cast_pow _ _)

end Screen
end
end Seven

namespace Seven
noncomputable section
namespace Screen
open Window
open scoped InnerProductSpace

variable {V Γ : Type*} [Fintype V] [DecidableEq V]
  {C : Matrix V V ℂ} {δ η L : ℝ}

lemma block_form (u : V → ℂ) (d : V → ℝ) (h : ‖block C d‖ ≤ δ) :
    |∑ i, d i * ‖(C *ᵥ u) i‖^2| ≤ δ * ∑ i, ‖u i‖^2 := by
  let P := block C d
  let H : EuclideanSpace ℂ V := (EuclideanSpace.equiv _ _).symm u
  let Z : EuclideanSpace ℂ V := (EuclideanSpace.equiv _ _).symm (P *ᵥ u)
  have hZ : ‖Z‖ ≤ δ * ‖H‖ := (P.l2_opNorm_mulVec H).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hpair : (inner ℂ H Z).re = ∑ i,d i * ‖(C *ᵥ u) i‖^2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    change (star u ⬝ᵥ (P *ᵥ u)).re = _
    rw [show P = Cᴴ * weight d * C from rfl,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec,← Matrix.star_mulVec]
    simp only [weight,dotProduct,Pi.star_apply,Matrix.mulVec_diagonal,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,Complex.re_ofReal_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp
  rw [← hpair]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hZ (norm_nonneg H)).trans_eq ?_))
  rw [← show ‖H‖^2 = ∑ i, ‖u i‖^2 from H.norm_sq_eq]
  ring

private lemma energy_cost (x y : ℂ) (he : 0 < η) :
    |‖x‖^2 - ‖y‖^2| ≤ η*‖x‖^2 + (1+1/η)*‖x-y‖^2 := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
  have hy := norm_sub_norm_le y x
  rw [norm_sub_rev] at hy
  refine (mul_le_mul (abs_norm_sub_norm_le x y) (show ‖x‖+‖y‖ ≤ 2*‖x‖+‖x-y‖ by linarith)
    (by positivity) (by positivity)).trans ?_
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  field_simp
  linarith [sq_nonneg (η*‖x‖-‖x-y‖)]

variable [AddCommGroup V]

lemma window_good (f : V → ℂ) (d : V → ℝ) (hd : ∀ v, |d v| ≤ 1)
    (h : ‖block C d‖ ≤ δ) (he : 0 < η) :
    |𝔼 v,d v * ‖f v‖^2| ≤ (η+δ)*(𝔼 v,‖f v‖^2) +
      (1+1/η)*(𝔼 v,‖f v - (C *ᵥ analyse f) v‖^2) := by
  let u := C *ᵥ analyse f
  have h₁ : |∑ v,d v*‖u v‖^2| ≤ δ*∑ v,‖f v‖^2 := by
    simpa only [analyse_sum] using block_form (analyse f) d h
  have h₂ : |(∑ v,d v*‖f v‖^2) - (∑ v,d v*‖u v‖^2)| ≤
      η*(∑ v,‖f v‖^2) + (1+1/η)*∑ v,‖f v-u v‖^2 := by
    rw [← sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd v)).trans (energy_cost _ _ he)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)),
    ← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h₃ := abs_sub_abs_le_abs_sub (∑ v,d v*‖f v‖^2) (∑ v,d v*‖u v‖^2)
  unfold u at *
  linarith only [h₁,h₂,h₃]

omit [DecidableEq V] [AddCommGroup V] in
lemma window_bad [Nonempty V] (f g : V → ℂ) (d : V → ℝ) (hd : ∀ v, |d v| ≤ 1)
    (hL : 0 < L) (b : ℝ) (hb : 0 ≤ b) (h : b = L ∨ ∀ v, g v = 0) :
    |𝔼 v,d v * ‖f v‖^2| ≤ 2*(𝔼 v,‖f v-g v‖^2) + (𝔼 v,‖g v‖^4)/L + b := by
  have h₁ (v : V) : |d v * ‖f v‖^2| ≤ 2*‖f v-g v‖^2 + ‖g v‖^4/L + b := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖f v‖)]
    refine (mul_le_of_le_one_left (sq_nonneg _) (hd v)).trans ?_
    have h₂ : 2*‖g v‖^2 ≤ ‖g v‖^4/L + b := by
      rcases h with h|h
      · rw [h]
        field_simp
        linarith [sq_nonneg (‖g v‖^2-L)]
      · simpa [h v] using hb
    have h₃ := pow_le_pow_left₀ (norm_nonneg _)
      (show ‖f v‖ ≤ ‖f v-g v‖ + ‖g v‖ by linarith [norm_sub_norm_le (f v) (g v)]) 2
    linarith [sq_nonneg (‖f v-g v‖-‖g v‖)]
  have h₂ := expect_le_expect (s:=univ) fun v _ => h₁ v
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← expect_div]
    at h₂
  rw [Fintype.expect_const] at h₂
  simp_rw [← Real.norm_eq_abs] at h₂ ⊢
  exact (RCLike.norm_expect_le (K := ℝ)).trans h₂

variable [AddCommGroup Γ] [Fintype Γ] (a : V → Γ) (C : Matrix V V ℂ)
    (d : Γ → ℝ) (g g' : Γ → ℂ)

def leakage := ∑ x,𝔼 v, ‖g (x+a v) - (C *ᵥ analyse (fun i => g (x+a i))) v‖^2

def bad (δ : ℝ) (x : Γ) :=
  if δ ≤ ‖block C (fun v => d (x+a v))‖ then (1:ℝ) else 0

omit [DecidableEq V] in
lemma translates (f : Γ → ℝ) :
    (∑ x, 𝔼 v,f (x+a v)) = ∑ x,f x := by
  rw [← expect_sum_comm]
  have h (v : V) : ∑ x,f (x+a v) = ∑ x,f x := Equiv.sum_comp (Equiv.addRight (a v)) _
  simp_rw [h]
  exact Fintype.expect_const _

omit [Fintype Γ] in
lemma window_row (S : Finset Γ) (hd : ∀ x, |d x| ≤ 1)
    (hS : ∀ x ∉ S, ∀ v, g' (x+a v) = 0) (he : 0 < η) (hδ : 0 < δ) (hL : 0 < L)
    (x : Γ) :
    |𝔼 v,d (x+a v)*‖g (x+a v)‖^2| ≤
      ((η+δ)*(𝔼 v,‖g (x+a v)‖^2) +
        (1+1/η)*(𝔼 v,‖g (x+a v) - (C *ᵥ analyse (fun i => g (x+a i))) v‖^2)) +
      (2*(𝔼 v,‖g (x+a v)-g' (x+a v)‖^2) + (𝔼 v,‖g' (x+a v)‖^4)/L +
        L*(if x ∈ S then bad a C d δ x else 0)) := by
  have hnn (f : V → ℂ) : 0 ≤ 𝔼 v,‖f v‖^2 := expect_nonneg (fun _ _ => sq_nonneg _)
  have hnn' (f : V → ℂ) : 0 ≤ 𝔼 v,‖f v‖^4 := expect_nonneg (fun _ _ => by positivity)
  have hb : 0 ≤ L*(if x ∈ S then bad a C d δ x else 0) := by
    unfold bad
    split_ifs <;> positivity
  by_cases h : δ ≤ ‖block C (fun v => d (x+a v))‖
  · refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (by positivity)
      (hnn (fun v => g (x+a v)))) (mul_nonneg (by positivity)
      (expect_nonneg (fun _ _ => sq_nonneg _)))) ?_
    apply window_bad (fun v => g (x+a v)) (fun v => g' (x+a v)) (fun v => d (x+a v))
      (fun v => hd _) hL _ hb
    by_cases hx : x ∈ S
    · exact Or.inl (by simp [bad,h,hx])
    · exact Or.inr (hS x hx)
  · refine le_add_of_le_of_nonneg (window_good (fun v => g (x+a v)) (fun v => d (x+a v))
      (fun v => hd _) (le_of_not_ge h) he) ?_
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (expect_nonneg (fun _ _ => sq_nonneg _))) (div_nonneg (hnn' (fun v => g' (x+a v))) hL.le)) hb

theorem windows (S : Finset Γ) (hd : ∀ x, |d x| ≤ 1)
    (hS : ∀ x ∉ S, ∀ v, g' (x+a v) = 0) (he : 0 < η) (hδ : 0 < δ) (hL : 0 < L) :
    |∑ x,d x*‖g x‖^2| ≤
      ((η+δ)*(∑ x,‖g x‖^2) + (1+1/η)*leakage a C g) +
      (2*(∑ x,‖g x-g' x‖^2) + (∑ x,‖g' x‖^4)/L + L*(∑ x ∈ S,bad a C d δ x)) := by
  have h := sum_le_sum (s:=univ) (fun x _ => window_row a C d g g' S hd hS he hδ hL x)
  rw [← translates a (fun x => d x*‖g x‖^2)]
  refine (abs_sum_le_sum_abs _ _).trans (h.trans_eq ?_)
  simp only [sum_add_distrib,← Finset.mul_sum,← sum_div,← sum_filter,
    filter_mem_eq_inter,univ_inter,leakage]
  rw [translates a (fun x => ‖g x‖^2),translates a (fun x => ‖g x-g' x‖^2),
    translates a (fun x => ‖g' x‖^4)]

private lemma window_numeric {x E Z K M p : ℝ}
    (hx : 1 ≤ x) (hE : x ≤ E) (hZ : E^3 ≤ Z) (hK : 0 < K)
    (hM : 0 ≤ M) (hp : 0 < p) :
    ((1/x+1/x^2)*(K*M*p) + (1+1/(1/x))*(2/x^2 * (K*M*p))) +
      (2*(K*M*p/x^2) + E*K^2*M*p^3/(E^2*K*p^2) +
        E^2*K*p^2 * (M/p*(1/Z))) ≤ 20*K*M*p/x := by
  have hx' := zero_lt_one.trans_le hx
  have he := hx'.trans_le hE
  have hz := (show 0 < E^3 by positivity).trans_le hZ
  have ha : K*M*p/E ≤ K*M*p/x := div_le_div_of_nonneg_left (by positivity) hx' hE
  have hb : E^2*K*p^2 * (M/p*(1/Z)) ≤ K*M*p/x := by
    refine le_trans ?_ ha
    have h₁ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
      (show 0 < E^3 by positivity) hZ) (show 0 ≤ E^2*K*p^2*(M/p) by positivity)
    rw [← mul_assoc]
    refine h₁.trans_eq ?_
    field_simp
  have hc : E*K^2*M*p^3/(E^2*K*p^2) ≤ K*M*p/x := by
    refine le_trans ?_ ha
    field_simp
    exact le_rfl
  refine le_trans (add_le_add_right (add_le_add (add_le_add_right hc _) hb) _) ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hx hM]

theorem global {r K M p : ℝ} (hr : 2 ≤ r) (hK : 0 < K) (hM : 0 ≤ M) (hp : 0 < p)
    (S : Finset Γ) (hd : ∀ x, |d x| ≤ 1) (hS : ∀ x ∉ S, ∀ v,g' (x+a v)=0)
    (hb : (∑ x ∈ S,bad a C d (1/r^20) x) ≤ M/p * Real.exp (-(r^1200)))
    (hg : (∑ x,‖g x‖^2) ≤ K*M*p)
    (he : (∑ x,‖g x-g' x‖^2) ≤ K*M*p/r^20)
    (hf : (∑ x,‖g' x‖^4) ≤ Real.exp (r^400)*K^2*M*p^3)
    (hl : leakage a C g ≤ 2/r^20 * ∑ x,‖g x‖^2) :
    |∑ x,d x*‖g x‖^2| ≤ 20*K*M*p/r^10 := by
  have h : 1 ≤ r := by linarith
  let L := (Real.exp (r^400))^2 * K * p^2
  have hL : 0 < L := by unfold L; positivity
  refine (windows a C d g g' S hd hS (η:=1/r^10) (by positivity) (δ:=1/r^20)
    (by positivity) hL).trans ?_
  have h₁ : r^10 ≤ Real.exp (r^400) :=
    (pow_le_pow_right₀ h (by decide : 10 ≤ 400)).trans (by linarith [Real.add_one_le_exp (r^400)])
  have h₂ : Real.exp (r^400)^3 ≤ Real.exp (r^1200) := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have h₃ : (3:ℝ) ≤ r^800 := by
      have := pow_le_pow_right₀ h (by decide : 2 ≤ 800)
      nlinarith
    push_cast
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ r^400)).trans_eq (by rw [← pow_add])
  have h₄ := window_numeric (one_le_pow₀ h) h₁ h₂ hK hM hp
  rw [← pow_mul] at h₄
  rw [Real.exp_neg,← one_div] at hb
  refine le_trans ?_ h₄
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
    (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hg (by positivity)))
      (by positivity))) (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (div_le_div_of_nonneg_right hf hL.le)) (mul_le_mul_of_nonneg_left hb hL.le))

end Screen
end
end Seven

open NumberField CMGold Filter
namespace Seven
noncomputable section
namespace ConeSelection
open WedgeGrid Screen Window

noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _

variable {m T h n d l r u : ℕ} {z : O} {ε δ c C t : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    {W A J : Finset (Ideal O)} {V : Type*} (a : V → O) (j : Fin 6)

def stencil (v : V) (P : Ideal O) : SelField P :=
  -selRes P (a v + shiftedPosition z q.b₀ j)

def selDiff (n d : ℕ) (W A : Finset (Ideal O)) (x : Γ n) :=
  q.selMask n d (W ∪ A) j x - primeDensity A * q.selMask n d W j x

lemma selMask_binary (hn : h+4*d<n) (J : Finset (Ideal O)) (x : Γ n) :
    q.selMask n d J j x = 0 ∨ q.selMask n d J j x = 1 := by
  by_cases hx : x ∈ (slideCell h (d+d) q.n).image (gridMap n)
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    rw [q.selMask_val hn J j ht]
    split <;> simp
  · exact Or.inl (sum_eq_zero (fun t ht =>
      ite_eq_right (fun he => hx (mem_image.mpr ⟨t,ht,he⟩))))

lemma selDiff_le (hn : h+4*d<n) (hp : ∀ P ∈ A, Prime P) (W : Finset (Ideal O)) (x : Γ n) :
    |q.selDiff j n d W A x| ≤ 1 := by
  have h₁ : survive SelField A = primeDensity A :=
    prod_congr rfl fun P hP => by rw [selField_card (hp P hP)]
  have h₂ := survive_bounds SelField A
  rw [h₁] at h₂
  rw [selDiff,abs_le]
  have := h₂.1
  have := h₂.2
  rcases q.selMask_binary j hn W x with h₃|h₃ <;>
    rcases q.selMask_binary j hn (W ∪ A) x with h₄|h₄ <;>
    rw [h₃,h₄] <;> constructor <;> linarith

lemma mask_stencil (hn : h+4*d<n) (hp : ∀ P ∈ J, Prime P)
    (ha : ∀ v, ht (a v) ≤ d) {x : O × CubeDraw l u} (hx : selPoint x ∈ slideCell h d q.n)
    (v : V) :
    q.selMask n d J j (selCenter n x + gridMap n (a v)) =
      selAvoid J selBase (q.stencil a j) x v := by
  let t := selPoint x + a v
  have h₁ : ht (-a v) ≤ d := by rw [ht_neg]; exact ha v
  have h₂ : t ∈ slideCell h (d+d) q.n := by simpa only [sub_neg_eq_add] using slideCell_sub hx h₁
  have h₃ : selCenter n x + gridMap n (a v) = gridMap n t :=
    (map_add (gridMap n) (selPoint x) (a v)).symm
  have he (P) (hP : P ∈ J) : selBase x P = q.stencil a j v P ↔ t+shiftedPosition z q.b₀ j ∈ P := by
    unfold selBase stencil
    rw [← add_eq_zero_iff_eq_neg,← map_add,← add_assoc,selRes_zero (hp P hP)]
  rw [h₃,q.selMask_val hn J j h₂]
  symm
  split
  · rename_i h
    refine prod_eq_one fun P hP => ?_
    simp [he P hP,h P hP]
  · rename_i h
    push Not at h
    obtain ⟨P,hP,h⟩ := h
    exact prod_eq_zero hP (by simp [he P hP,h])

lemma diff_stencil (hn : h+4*d<n) (hp : ∀ P ∈ W ∪ A,Prime P) (hd : Disjoint W A)
    (ha : ∀ v, ht (a v) ≤ d) {x : O × CubeDraw l u} (hx : selPoint x ∈ slideCell h d q.n)
    (v : V) :
    q.selDiff j n d W A (selCenter n x + gridMap n (a v)) =
      localWeight W A selBase (q.stencil a j) x v := by
  have h₁ : survive SelField A = primeDensity A :=
    prod_congr rfl fun P hP => by rw [selField_card (hp P (mem_union_right _ hP))]
  rw [selDiff,q.mask_stencil a j hn hp ha hx,
    q.mask_stencil a j hn (J:=W) (fun P hP => hp P (mem_union_left _ hP)) ha hx,localWeight,h₁,
    selAvoid,prod_union hd,selAvoid,selAvoid]
  ring

variable [Fintype V] [DecidableEq V] [Nonempty V]

theorem screen_bad (hn : h+4*d<n) (hp : ∀ P ∈ W ∪ A,Prime P) (hd : Disjoint W A)
    (ha : ∀ v, ht (a v) ≤ d) (hl : 0<l) (hd' : 0<d)
    (B : Matrix V V ℂ) (hB : ‖B‖ ≤ 1)
    (hr : 100 ≤ r)
    (hc : ∀ P ∈ A, ∀ c, ‖weight (hit (q.stencil a j) P c)*B‖^2 ≤ 1/(r:ℝ)^2000)
    (hV : Real.log (Fintype.card V : ℝ) ≤ (r:ℝ)^10)
    (hA : (∑ P ∈ W ∪ A, 1/(Ideal.absNorm P:ℝ)) ≤ (r:ℝ)^2)
    (hcrt : ∀ e ⊆ W ∪ A, e.card ≤ r^600 → CRTApprox (q.selSamples d l u) (q.selPay d)
      SelField selBase e (Real.exp (-((r:ℝ)^600)))) :
    (∑ x ∈ q.selCenters d n, bad (gridMap n ∘ a) B (q.selDiff j n d W A) (1/(r:ℝ)^5) x) ≤
      q.selPrice d l u * Real.exp (-((r:ℝ)^300)) := by
  have hA' : (∑ P ∈ W ∪ A,1/(Fintype.card (SelField P):ℝ)) ≤ (r:ℝ)^2 :=
    le_trans (le_of_eq (sum_congr rfl (fun P hP => by rw [selField_card (hp P hP)]))) hA
  have h₁ := bad_mass (q.stencil a j) r hr B hB hd hc hV hA' (Real.exp_pos _).le le_rfl
    (fun x _ => q.selPay_nonneg d x) hcrt
  let f (x : Γ n) := fun v => q.selDiff j n d W A (x + gridMap n (a v))
  have he (x) (_ : x ∈ q.selSamples d l u) (hx : x.1 + cubeSum x.2 ∈ slideCell h d q.n)
      (_ : x.1 + cubeSum x.2 ∈ q.lattice) :
      f (selCenter n x) = localWeight W A selBase (q.stencil a j) x :=
    funext (q.diff_stencil a j hn hp hd ha hx)
  exact (q.sel_dom f _ he (by omega) hl hd' (fun w => if 1/(r:ℝ)^5 ≤ ‖block B w‖
    then 1 else 0) (by intro; split <;> norm_num)).trans
      (mul_le_mul_of_nonneg_left h₁ (q.selPrice_pos hd').le)

omit [Fintype V] [DecidableEq V] [Nonempty V] in
lemma screen_price (g : UnitGridChoice q) (he : 0 < ε) (he' : ε ≤ 1/1000) (hT : 0 < T)
    (n : ℕ) [Fintype (Γ n)] (hsize : (h:ℝ) + 2*(d+(u:ℝ)*l) ≤ 11/10 * g.n) :
    q.selPrice d l u ≤ totalMass (q.F n) / q.density := by
  let _ : Finite (Γ g.n) := g.finite
  let _ : Fintype (Γ g.n) := Fintype.ofFinite _
  have hρ := q.density_pos hT
  have h₁ := mul_le_mul_of_nonneg_right (q.selPrice_card g.level hsize) hρ.le
  have h₂ := q.F_mass_lower hT he he' g.level g.size
  rw [le_div_iff₀ hρ,q.F_mass,← q.F_mass (n := g.n)]
  linarith only [h₁,h₂,mul_nonneg hρ.le (Nat.cast_nonneg (α := ℝ) (Fintype.card (q.Δ g.n)))]

set_option maxRecDepth 4096 in
omit [Fintype V] [DecidableEq V] [Nonempty V] in
lemma screen_crt (q : ConeSelection m z ε δ c C (scaleT t) h S)
    (ht : 100000 ≤ t^100) (ht' : 1 ≤ t)
    (hK : geoConst K ≤ Real.exp (0.0001*t^100))
    (hs : shellBudget (scaleT t) ≤ Real.exp (0.001 * slideBudget t))
    (hr : (r:ℝ)^600 ≤ t)
    (hp : ∀ P ∈ J, Prime P ∧ (P.absNorm:ℝ) ≤ Real.exp t ∧ P ∉ q.selFixed)
    (e : Finset (Ideal O)) (he : e ⊆ J) (hc : e.card ≤ r^600) :
    CRTApprox (q.selSamples (inner t) (smooth t) draws) (q.selPay (inner t)) SelField selBase e
      (Real.exp (-((r:ℝ)^600))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := smooth_crt t ht hK
  refine q.selCRT (fun _ hP => (hp _ (he hP)).1)
    (disjoint_left.mpr fun _ hP => (hp _ (he hP)).2.2) h₁ h₂ h₃ ?_
      (h₄.trans (Real.exp_le_exp.mpr (neg_le_neg (hr.trans (le_self_pow₀ ht' (by decide))))))
  have hu : (e.card:ℝ) ≤ t := le_trans (by exact_mod_cast hc : (e.card:ℝ) ≤ (r:ℝ)^600) hr
  have h₅ : (∏ P ∈ e, (Ideal.absNorm P:ℝ)) ≤ Real.exp (t^100) := by
    refine (prod_le_prod₀ (fun _ _ => by positivity)
      (fun P hP => (hp _ (he hP)).2.1)).trans ?_
    rw [prod_const,← Real.exp_nat_mul,Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ ht' (by decide))
  have hf : Real.exp (0.9979*t^100) ≤ (baseBox t:ℝ) := slide_floor (by linarith) (by linarith)
  have h₆ : (∏ P ∈ e, (Ideal.absNorm P:ℝ)) * splitB q.D * q.lattice.index <
      (baseBox t:ℝ)^6 := by
    rw [mul_assoc]
    refine lt_of_le_of_lt (mul_le_mul h₅ ((fixed_level q).trans hs) (by positivity)
      (Real.exp_pos _).le) (lt_of_lt_of_le ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hf 6))
    rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_lt_exp,slideBudget]
    push_cast
    linarith only [ht]
  exact_mod_cast h₆

/-- A test vector with a sampled local synthesis and a spatial approximation. -/
def ScreenTest (n : ℕ) [Fintype (Γ n)] (t : ℝ) (r : ℕ) (j : Fin 6) (A : Finset (Ideal O))
    (H : ℝ) (g : Γ n → ℂ) : Prop :=
  let M := totalMass (q.F n)
  let p := q.density
  ∃ (V : Type) (_g : AddCommGroup V) (_f : Fintype V) (_d : DecidableEq V)
    (a : V → O) (B : Matrix V V ℂ) (g' : Γ n → ℂ),
    ‖B‖ ≤ 1 ∧
    (∀ P ∈ A, ∀ c, ‖weight (hit (q.stencil a j) P c)*B‖^2 ≤ 1/(r:ℝ)^8000) ∧
    Real.log (Fintype.card V : ℝ) ≤ (r:ℝ)^40 ∧
    (∀ v,ht (a v) ≤ inner t) ∧
    (∀ x ∉ q.selCenters (inner t) n, ∀ v,g' (x + gridMap n (a v)) = 0) ∧
    (∑ x,‖g x‖^2) ≤ H*M*p ∧
    (∑ x,‖g x-g' x‖^2) ≤ H*M*p/(r:ℝ)^20 ∧
    (∑ x,‖g' x‖^4) ≤ Real.exp ((r:ℝ)^400)*H^2*M*p^3 ∧
    leakage (gridMap n ∘ a) B g ≤ 2/(r:ℝ)^20 * ∑ x,‖g x‖^2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem screen_single (m : ℕ) (z : O) (he : 0 < ε) (he' : ε ≤ 1/1000) (hδ : 0 < δ)
    (c C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (b : UnitGridChoice q)
      {n : ℕ} [Fintype (Γ n)], b.n ≤ n → ∀ {r : ℕ}, 100 ≤ r → (r:ℝ)^2400 ≤ t →
        ∀ {W A : Finset (Ideal O)}, Disjoint W A →
        (∀ P ∈ W ∪ A, Prime P ∧ (P.absNorm:ℝ) ≤ Real.exp t ∧ P ∉ q.selFixed) →
        (∑ P ∈ W ∪ A, 1/(Ideal.absNorm P:ℝ)) ≤ (r:ℝ)^8 →
        ∀ (j : Fin 6) {H : ℝ}, 0 < H → ∀ (g : Γ n → ℂ), q.ScreenTest n t r j A H g →
        |(∑ x, q.selMask n (inner t) (W ∪ A) j x * ‖g x‖^2) -
          primeDensity A * (∑ x, q.selMask n (inner t) W j x * ‖g x‖^2)| ≤
          20*H*totalMass (q.F n)*q.density/(r:ℝ)^10 := by
  filter_upwards [grid_volume hδ,scaleT_log,slide_price_budget,eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.0001))).eventually (eventually_ge_atTop (geoConst K))]
    with t hvol hT hs ht' ht hK q b n inst hn r hr hrt W A hd hp hA j H hH g hg
  obtain ⟨V,hVg,hVf,hVd,a,B,g',hB,hc,hV,ha,hS,hg,he₂,hf,hl⟩ := hg
  have hrr : 100 ≤ r^4 := hr.trans (le_self_pow₀ (by omega) (by decide))
  have ht₁ : ((r^4:ℕ):ℝ)^600 ≤ t := by rw [Nat.cast_pow,← pow_mul]; exact hrt
  have hn' := (inner_size ht hT.2.1 b.lo).trans_le hn
  obtain ⟨hi,hsm,_⟩ := smooth_crt t ht hK
  have hu := q.screen_bad a j hn' (fun _ hP => (hp _ hP).1) hd ha hsm hi B hB hrr
    (by rw [Nat.cast_pow,← pow_mul]; exact hc)
    (by rw [Nat.cast_pow,← pow_mul]; exact hV) (by rw [Nat.cast_pow,← pow_mul]; exact hA)
    (screen_crt q ht ht' hK hs ht₁ hp)
  have hp' := q.density_pos hT.1
  have h₁ := q.screen_price b he he' hT.1 n
    (hvol (n:=b.n) (by linarith only [b.lo,sq_nonneg (unitRoom (scaleT t))]))
  have hm := (q.selPrice_pos (l:=smooth t) (r:=draws) hi).le.trans h₁
  rw [le_div_iff₀ hp',zero_mul] at hm
  have hh := hu.trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  simp only [Nat.cast_pow,← pow_mul] at hh
  have h₂ := Screen.global (gridMap n ∘ a) B (q.selDiff j n (inner t) W A) g g'
    (show 2 ≤ (r:ℝ) by exact_mod_cast (show 2 ≤ r by omega))
    hH hm hp' (q.selCenters (inner t) n)
    (q.selDiff_le j hn' (fun _ hP => (hp _ (mem_union_right _ hP)).1) W) hS hh
    hg he₂ hf hl
  simp only [selDiff,sub_mul,sum_sub_distrib,mul_assoc (primeDensity A),← Finset.mul_sum] at h₂
  exact h₂

open Real

def screenRadius (L : ℕ) := ⌈exp L⌉₊
def prior (J : Finset (Ideal O)) (a : ℝ) :=
  J.filter fun P => Real.log (Ideal.absNorm P) < a
def strip (J : Finset (Ideal O)) (a b : ℝ) :=
  J.filter fun P => a ≤ Real.log (Ideal.absNorm P) ∧ Real.log (Ideal.absNorm P) < b
def screenPrefix (J : Finset (Ideal O)) (L : ℕ) := prior J ((L:ℝ)^1000)
def screenLayer (J : Finset (Ideal O)) (L : ℕ) :=
  strip J ((L:ℝ)^1000) (((L+1:ℕ):ℝ)^1000)

lemma prior_mem {P : Ideal O} {a : ℝ} :
    P ∈ prior J a ↔ P ∈ J ∧ Real.log (Ideal.absNorm P) < a := mem_filter
lemma strip_mem {P : Ideal O} {a b : ℝ} :
    P ∈ strip J a b ↔ P ∈ J ∧ a ≤ Real.log (Ideal.absNorm P) ∧
      Real.log (Ideal.absNorm P) < b := mem_filter

lemma prefix_disjoint (J : Finset (Ideal O)) (L : ℕ) :
    Disjoint (screenPrefix J L) (screenLayer J L) := by
  have he (a b : ℝ) : Disjoint (prior J a) (strip J a b) :=
    disjoint_left.mpr fun _ h h' => ((prior_mem.mp h).2).not_ge (strip_mem.mp h').2.1
  exact he _ _

lemma prefix_succ (J : Finset (Ideal O)) (L : ℕ) :
    screenPrefix J (L+1) = screenPrefix J L ∪ screenLayer J L := by
  have he (a b : ℝ) (h : a ≤ b) : prior J b = prior J a ∪ strip J a b := by
    ext P
    simp only [prior_mem,strip_mem,mem_union]
    constructor
    · rintro ⟨hP,h₁⟩
      exact (lt_or_ge (Real.log (Ideal.absNorm P)) a).imp
        (fun h₂ => ⟨hP,h₂⟩) (fun h₂ => ⟨hP,h₂,h₁⟩)
    · rintro (⟨hP,h₁⟩|⟨hP,_,h₁⟩)
      · exact ⟨hP,h₁.trans_le h⟩
      · exact ⟨hP,h₁⟩
  exact he _ _ (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ L) _)

private lemma density_point {x : ℝ} (hx : 2 ≤ x) :
    exp (-(2*(1/x))) ≤ 1-1/x := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < 1-1/x := sub_pos.mpr ((div_lt_iff₀ h₁).mpr (by linarith))
  rw [← Real.le_log_iff_exp_le h₂]
  have h₃ := Real.log_le_sub_one_of_pos (inv_pos.mpr h₂)
  rw [Real.log_inv] at h₃
  have h₄ : (1-1/x)⁻¹-1 ≤ 2*(1/x) := by
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ h₂]
    field_simp
    nlinarith
  linarith

lemma density_lower (hp : ∀ P ∈ J,Prime P) :
    exp (-(2*∑ P ∈ J,1/(Ideal.absNorm P:ℝ))) ≤ primeDensity J := by
  rw [Finset.mul_sum,← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun P hP => density_point (by exact_mod_cast two_le_absNorm_of_prime (hp P hP)))

lemma prefix_weight (J : Finset (Ideal O)) (hp : ∀ P ∈ J,Prime P) (a : ℝ) :
    (∑ P ∈ prior J a,1/(Ideal.absNorm P:ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp a⌋₊, mertensCoeff K n / (n : ℝ) := by
  have hp' (P) (hP : P ∈ prior J a) := hp P (mem_filter.mp hP).1
  refine (prime_weight_transfer hp' (fun n => 1/(n:ℝ)) (by intros; positivity)).trans ?_
  simp only [← mul_div_assoc,mul_one]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ =>
    div_nonneg (mertensCoeff_nonneg K _) (by positivity))
  intro n hn
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hn
  have h₁ := absNorm_pos (hp' P hP).ne_zero
  exact mem_Icc.mpr ⟨h₁,Nat.le_floor ((Real.log_le_iff_le_exp
    (Nat.cast_pos.mpr h₁)).mp (mem_filter.mp hP).2.le)⟩

lemma prefix_bound :
    ∀ᶠ L : ℕ in atTop, ∀ J : Finset (Ideal O), (∀ P ∈ J,Prime P) →
      (∑ P ∈ screenPrefix J (L+1),1/(Ideal.absNorm P:ℝ)) ≤ (L:ℝ)/2 := by
  obtain ⟨B,_,hB⟩ := mertens_all_powers K
  have hl : Tendsto (fun L : ℕ => ((L+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hp := (tendsto_pow_atTop (by decide : 1000 ≠ 0)).comp hl
  filter_upwards [hp.eventually hB,
    hl.eventually (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/4000)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*B+1))]
    with L h h' hL J hJ
  have h₁ := (abs_le.mp (show |(∑ n ∈ Finset.Icc 1
    ⌊Real.exp (((L+1:ℕ):ℝ)^1000)⌋₊, mertensCoeff K n / (n:ℝ)) -
        Real.log (((L+1:ℕ):ℝ)^1000)| ≤ B from h)).2
  change ‖Real.log ((L+1:ℕ):ℝ)‖ ≤ 1/4000*‖((L+1:ℕ):ℝ)‖ at h'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _)] at h'
  rw [Real.log_pow] at h₁
  push_cast at h'
  refine (prefix_weight J hJ (((L+1:ℕ):ℝ)^1000)).trans ?_
  push_cast at h₁ ⊢
  linarith only [hL,h₁,h']

lemma square_log :
    ∀ᶠ t : ℝ in atTop,(Real.log (t^100))^2 ≤ t := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
      (by norm_num : (0:ℝ)<1/10000)] with t ht h
  rw [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ t)] at h
  rw [Real.log_pow]
  push_cast
  linarith only [h]

set_option maxRecDepth 4096 in
lemma layer_budget {L : ℕ} (hl : 100 ≤ L) (ht : 1 ≤ t)
    (h : (L:ℝ)^1000 ≤ (Real.log (t^100))^2) :
    100 ≤ screenRadius L ∧ (screenRadius L : ℝ)^2400 ≤ t := by
  have hL : 100 ≤ (L:ℝ) := by exact_mod_cast hl
  have h₁ : exp (L:ℝ) ≤ (screenRadius L:ℝ) := Nat.le_ceil _
  have h₂ : (screenRadius L:ℝ) ≤ exp ((L:ℝ)+1) := by
    have he := Real.add_one_le_exp 1
    have he' := Real.add_one_le_exp L
    rw [Real.exp_add]
    refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
    nlinarith only [he,he',hL,exp_pos (L:ℝ)]
  refine ⟨by exact_mod_cast (show (100:ℝ) ≤ screenRadius L by
    linarith [Real.add_one_le_exp (L:ℝ)]),?_⟩
  have h₃ : (240000*((L:ℝ)+1))^2 ≤ (L:ℝ)^1000 := by
    have h₄ : (480000:ℝ)^2 ≤ (L:ℝ)^8 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 8)
    refine (pow_le_pow_left₀ (by positivity)
      (show 240000*((L:ℝ)+1) ≤ 480000*L by linarith) 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by decide)
  have h₄ := le_of_sq_le_sq (h₃.trans h) (Real.log_nonneg (one_le_pow₀ ht))
  rw [Real.log_pow] at h₄
  refine (pow_le_pow_left₀ (by positivity) h₂ 2400).trans ?_
  rw [← Real.exp_nat_mul,← Real.le_log_iff_exp_le (by linarith : 0<t)]
  push_cast at h₄ ⊢
  linarith only [h₄]

private lemma layer_step {L : ℕ} {X Y a b D : ℝ}
    (ha : 0 < a) (hb : exp (-(L:ℝ)) ≤ a*b)
    (h : |Y-b*X| ≤ 20*D/(screenRadius L:ℝ)^10) (hD : 0 ≤ D) :
    |Y/(a*b)-X/a| ≤ 20*D*exp (-9*L) := by
  have hp := (exp_pos _).trans_le hb
  have h₁ : Y/(a*b)-X/a = (Y-b*X)/(a*b) := by
    have hh : b ≠ 0 := right_ne_zero_of_mul hp.ne'
    field_simp
  have h₂ : exp (L:ℝ) ≤ screenRadius L := Nat.le_ceil _
  have h₃ : 0 < (screenRadius L:ℝ) := (exp_pos _).trans_le h₂
  rw [h₁,abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right h hp.le).trans
    ((div_le_div_of_nonneg_left (by positivity) (exp_pos _) hb).trans ?_)
  rw [div_div]
  refine (div_le_div_of_nonneg_left (by positivity)
    (mul_pos (pow_pos (exp_pos _) 10) (exp_pos _))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le h₂ 10) (exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,div_eq_mul_inv,← Real.exp_neg]
  push_cast
  ring_nf

private lemma exp_steps {L₀ : ℕ} {D : ℝ} (hD : 0 ≤ D) (f : ℕ → ℝ)
    (h : ∀ L ≥ L₀, |f (L+1)-f L| ≤ 20*D*exp (-9*L)) (N : ℕ) (hN : L₀ ≤ N) :
    |f N-f L₀| ≤ 100*D*exp (-9*L₀) := by
  refine le_trans (b:=100*D*(exp (-9*L₀)-exp (-9*N))) ?_
    (mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) (by positivity))
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ L hL ih =>
    have hs : 2*exp (-9*((L+1:ℕ):ℝ)) ≤ exp (-9*L) := by
      have h₁ : (2:ℝ) ≤ exp 9 := by linarith [Real.add_one_le_exp 9]
      refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      push_cast
      ring_nf
    refine (abs_sub_le (f (L+1)) (f L) (f L₀)).trans ?_
    linarith only [h L hL,ih,mul_le_mul_of_nonneg_left hs hD,
      mul_nonneg hD (exp_pos (-9*(L:ℝ))).le]

lemma layer_accumulate {L₀ : ℕ} {D : ℝ} (hD : 0 ≤ D) (f : Finset (Ideal O) → ℝ)
    (hp : ∀ P ∈ J, Prime P)
    (hi : screenPrefix J L₀ = ∅) {N : ℕ} (hN : L₀ ≤ N) (he : screenPrefix J N = J)
    (hρ : ∀ L ≥ L₀, exp (-(L:ℝ)) ≤ primeDensity (screenPrefix J (L+1)))
    (h : ∀ L ≥ L₀, (screenLayer J L).Nonempty →
      |f (screenPrefix J (L+1))-primeDensity (screenLayer J L)*f (screenPrefix J L)| ≤
        20*D/(screenRadius L:ℝ)^10) :
    |f J - primeDensity J * f ∅| ≤ primeDensity J * (100*D*exp (-9*L₀)) := by
  let g L := f (screenPrefix J L)/primeDensity (screenPrefix J L)
  have hs (L) (hL : L₀ ≤ L) : |g (L+1)-g L| ≤ 20*D*exp (-9*L) := by
    by_cases hne : (screenLayer J L).Nonempty
    · have heq : primeDensity (screenPrefix J (L+1)) = primeDensity (screenPrefix J L) *
          primeDensity (screenLayer J L) := by
        rw [prefix_succ,primeDensity,prod_union (prefix_disjoint _ _)]
        rfl
      have hh := hρ L hL
      rw [heq] at hh
      unfold g
      rw [heq]
      exact layer_step (primeDensity_pos (fun P hP => hp P (mem_filter.mp hP).1))
        hh (h L hL hne) hD
    · have hh : screenPrefix J (L+1) = screenPrefix J L := by
        rw [prefix_succ,not_nonempty_iff_eq_empty.mp hne,union_empty]
      rw [show g (L+1) = g L by unfold g; rw [hh],sub_self,abs_zero]
      positivity
  have hu := exp_steps hD g hs N hN
  have h₀ : g L₀ = f ∅ := by simp [g,hi,primeDensity]
  have hh := primeDensity_pos hp
  have h₁ : g N = f J/primeDensity J := by unfold g; rw [he]
  rw [h₀,h₁] at hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu hh.le)
  rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh]
  congr 1
  rw [mul_sub,mul_div_cancel₀ _ hh.ne']

lemma prefix_eq_empty {a : ℝ} (hl : ∀ P ∈ J,a ≤ log (Ideal.absNorm P)) : prior J a = ∅ := by
  apply eq_empty_of_forall_notMem
  intro P hp
  exact (prior_mem.mp hp).2.not_ge (hl P (prior_mem.mp hp).1)

lemma prefix_eq_full {a : ℝ} (hl : ∀ P ∈ J,log (Ideal.absNorm P) < a) : prior J a = J :=
  filter_true_of_mem hl

lemma strip_lower {a b t : ℝ} (h : (strip J a b).Nonempty)
    (hu : ∀ P ∈ J, log (Ideal.absNorm P) ≤ t) : a ≤ t := by
  obtain ⟨P,hP⟩ := h
  exact (strip_mem.mp hP).2.1.trans (hu P (strip_mem.mp hP).1)

private lemma prior_large {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {c : ℝ} (hc : ∀ P ∈ J, log (Ideal.absNorm P) ≤ c) :
    ∀ᶠ N : ℕ in atTop, prior J (f N) = J := by
  filter_upwards [hf.eventually (eventually_gt_atTop c)] with N h
  exact prefix_eq_full (fun P hP => (hc P hP).trans_lt h)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem screen_telescope :
    ∃ Lstar : ℕ, ∀ (m : ℕ) (z : O) {ε δ : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ →
      ∀ (c C : ℝ), ∀ᶠ t : ℝ in atTop, ∀ L₀ ≥ Lstar,
      ∀ (q : FiberShell m z ε δ c C t) (b : UnitGridChoice q) {n : ℕ} [Fintype (Γ n)], b.n ≤ n →
      ∀ (j : Fin 6) (J : Finset (Ideal O)) {H : ℝ}, 0 < H → ∀ (g : Γ n → ℂ),
      (∀ P ∈ J, Prime P ∧ (L₀:ℝ)^1000 ≤ log (Ideal.absNorm P) ∧
        log (Ideal.absNorm P) ≤ (log (t^100))^2 ∧ P ∉ q.selFixed) →
      (∀ L ≥ L₀, (screenLayer J L).Nonempty →
        q.ScreenTest n t (screenRadius L) j (screenLayer J L) H g) →
      |(∑ x,q.selMask n (inner t) J j x*‖g x‖^2) -
        primeDensity J*(∑ x,q.selMask n (inner t) ∅ j x*‖g x‖^2)| ≤
        primeDensity J*(100*H*totalMass (q.F n)*q.density*exp (-9*L₀)) := by
  obtain ⟨Lstar,hstar⟩ := eventually_atTop.mp prefix_bound
  refine ⟨max 100 Lstar,?_⟩
  intro m z ε δ he he' hδ c C
  filter_upwards [screen_single m z he he' hδ c C,square_log,eventually_ge_atTop (1:ℝ),
    scaleT_log] with t hu hlog ht hT L₀ hl₀ q b n inst hn j J H hH g hJ hg
  let D := H*totalMass (q.F n)*q.density
  have hM : 0 ≤ totalMass (q.F n) := by
    let _ : Finite (Γ b.n) := b.finite
    let _ : Fintype (Γ b.n) := Fintype.ofFinite _
    rw [q.F_mass,← q.F_mass (n := b.n)]
    exact le_trans (mul_nonneg (mul_nonneg (by norm_num) (q.density_pos hT.1).le)
      (Nat.cast_nonneg _)) (q.F_mass_lower hT.1 he he' b.level b.size)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hH.le hM) (q.density_pos hT.1).le
  let f (I : Finset (Ideal O)) := ∑ x,q.selMask n (inner t) I j x*‖g x‖^2
  have hp (P) (hP : P ∈ J) := (hJ P hP).1
  have h₁ (P) (hP : P ∈ J) := (hJ P hP).2.2.1
  have hseq : Tendsto (fun N : ℕ => (N:ℝ)^1000) atTop atTop :=
    (tendsto_pow_atTop (by decide : 1000 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hseq'' : ∀ᶠ N : ℕ in atTop,screenPrefix J N = J := prior_large hseq h₁
  obtain ⟨N,hN,hfull⟩ := ((eventually_ge_atTop L₀).and hseq'').exists
  have h₀ : screenPrefix J L₀ = ∅ := prefix_eq_empty (fun P hP => (hJ P hP).2.1)
  have hw (L) (hL : L₀ ≤ L) := hstar L (by omega) J hp
  rw [show 100*H*totalMass (q.F n)*q.density=100*D by unfold D; ring]
  refine layer_accumulate hD f hp h₀ hN hfull ?_ ?_
  · intro L hL
    exact (Real.exp_le_exp.mpr (by linarith only [hw L hL])).trans
      (density_lower (fun P hP => hp P (mem_filter.mp hP).1))
  · intro L hL hne
    have h₃ : (L:ℝ)^1000 ≤ (log (t^100))^2 := strip_lower hne h₁
    obtain ⟨hr,hrt⟩ := layer_budget (by omega) ht h₃
    let r := screenRadius L
    have hp' (P) (hP : P ∈ screenPrefix J L ∪ screenLayer J L) :
        Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed := by
      rw [← prefix_succ] at hP
      have h₄ := hJ P (mem_filter.mp hP).1
      exact ⟨h₄.1,(Real.log_le_iff_le_exp (Nat.cast_pos.mpr (absNorm_pos h₄.1.ne_zero))).mp
        (h₄.2.2.1.trans hlog),h₄.2.2.2⟩
    have h₄ : (∑ P ∈ screenPrefix J L ∪ screenLayer J L,1/(Ideal.absNorm P:ℝ)) ≤
        (r:ℝ)^8 := by
      rw [← prefix_succ]
      have h₅ : exp L ≤ (r:ℝ) := Nat.le_ceil _
      refine (hw L hL).trans ((show (L:ℝ)/2 ≤ r by linarith [Real.add_one_le_exp L]).trans ?_)
      exact le_self_pow₀ (by linarith [Real.add_one_le_exp L]) (by decide)
    rw [prefix_succ,show 20*D=20*H*totalMass (q.F n)*q.density by unfold D; ring]
    exact hu q b hn hr hrt (prefix_disjoint J L) hp' h₄ j hH g (hg L hL hne)

end ConeSelection
end
end Seven

namespace Seven
noncomputable section
namespace ConeSelection
open WedgeGrid Real

variable {m T h n d l r u : ℕ} {z : O} {ε δ c C t : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S) {J : Finset (Ideal O)}

private lemma flags {Ω : Type*} {U : Finset Ω} (G : Ω → Finset (Ideal O))
    (hG : ∀ x,G x ⊆ J) {price : ℝ} (hp : 0 ≤ price)
    (h : ∀ T ⊆ J,T.card ≤ r^5 →
      (∑ x ∈ U, if T ⊆ G x then (1:ℝ) else 0) ≤
      2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))
    (hr : 100 ≤ r) (hj : (∑ P ∈ J,1/(Ideal.absNorm P:ℝ)) ≤ r) :
    (((U.filter fun x => r^6 ≤ (G x).card).card):ℝ) ≤ exp (-((r:ℝ)^5))*price := by
  let F (T : Finset (Ideal O)) (x : Ω) : ℝ :=
    if T ⊆ G x ∧ r^6 ≤ (G x).card then 1 else 0
  have aux (k : ℕ) : ∀ T ⊆ J,T.card+k ≤ r^5 →
      (∑ x ∈ U,F T x) ≤ (2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))*(1/4:ℝ)^k := by
    induction k with
    | zero =>
      intro T hT hc
      rw [pow_zero,mul_one]
      refine le_trans (sum_le_sum ?_) (h T hT hc)
      intro x _
      unfold F
      split_ifs <;> norm_num
      tauto
    | succ k ih =>
      intro T hT hc
      have he (x) (_ : x ∈ U) : (4*(r:ℝ))*F T x ≤ ∑ P ∈ J \ T,F (insert P T) x := by
        by_cases hf : T ⊆ G x ∧ r^6 ≤ (G x).card
        · have hs : G x \ T ⊆ J \ T :=
            fun _ ha => mem_sdiff.mpr ⟨hG _ (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
          refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
            (fun P _ _ => by unfold F; split <;> norm_num))
          rw [sum_congr rfl (fun P hP => show F (insert P T) x = 1 from ite_eq_left
            ⟨insert_subset (mem_sdiff.mp hP).1 hf.1,hf.2⟩),sum_const,nsmul_eq_mul,
            card_sdiff_of_subset hf.1,mul_one,show F T x = 1 from ite_eq_left hf,mul_one]
          have h₁ : r^5 ≤ r^6 := pow_le_pow_right₀ (by omega) (by decide)
          have h₂ : r ≤ r^5 := le_self_pow₀ (by omega) (by decide)
          have h₃ : 5*r^5 ≤ r^6 := by
            rw [show 6=5+1 by decide,pow_succ' r 5]
            exact Nat.mul_le_mul_right _ (by omega)
          exact_mod_cast (show 4*r ≤ (G x).card - T.card by omega)
        · rw [show F T x = 0 from ite_eq_right hf,mul_zero]
          exact sum_nonneg fun _ _ => by unfold F; split <;> norm_num
      have hh := sum_le_sum he
      rw [← Finset.mul_sum,sum_comm] at hh
      apply le_of_mul_le_mul_left _ (show 0 < 4*(r:ℝ) by positivity)
      refine hh.trans ?_
      let b := (2*price*∏ P ∈ T,1/(Ideal.absNorm P:ℝ))*(1/4:ℝ)^k
      refine le_trans (b:=∑ P ∈ J \ T,(1/(Ideal.absNorm P:ℝ))*b) ?_ ?_
      · refine sum_le_sum fun P hP => ?_
        obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hP
        refine (ih _ (insert_subset hp₁ hT) (by rw [card_insert_of_notMem hp₂]; omega)).trans_eq ?_
        rw [prod_insert hp₂]
        unfold b
        ring
      rw [← sum_mul]
      have h' := (sum_le_sum_of_subset_of_nonneg (show J \ T ⊆ J from sdiff_subset)
        (fun _ _ _ => by positivity)).trans hj
      refine (mul_le_mul_of_nonneg_right h' (show 0 ≤ b by unfold b; positivity)).trans_eq ?_
      unfold b
      ring
  have hh := aux (r^5) ∅ (empty_subset _) (by simp)
  simp only [F,empty_subset,true_and,sum_boole,prod_empty,mul_one] at hh
  refine hh.trans ?_
  have h₁ : (2:ℝ)*exp ((r:ℝ)^5) ≤ (4:ℝ)^(r^5) := by
    rw [← Nat.cast_pow,show exp ((r^5:ℕ):ℝ) = exp 1 ^ (r^5) by rw [← Real.exp_nat_mul,mul_one]]
    have hr' : 3 ≤ r^5 := le_trans (by omega : 3 ≤ r) (le_self_pow₀ (by omega) (by decide))
    have h₂ : (2:ℝ) ≤ (4/3:ℝ)^(r^5) :=
      le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hr')
    refine (mul_le_mul h₂ (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le (r^5))
      (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    norm_num
  rw [Real.exp_neg,div_pow,one_pow]
  calc
    _ = (2/(4:ℝ)^(r^5))*price := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by rw [← one_div,div_le_div_iff₀ (by positivity) (exp_pos _),one_mul]; exact h₁) hp

noncomputable local instance (P : Ideal O) : Fintype (SelField P) := by
  let _ : Finite (O ⧸ selIdeal P) := (Ideal.absNorm_ne_zero_iff _).mp
    (absNorm_pos (selIdeal_ne P)).ne'
  exact Fintype.ofFinite _

lemma screen_hit_count {η : ℝ} (hn : h+4*d<n) (hl : 0 < l) (hd : 0 < d)
    (hp : ∀ P ∈ J, Prime P) (j : Fin 6) {I : Finset (Ideal O)} (hi : I ⊆ J)
    (hcrt : CRTApprox (q.selSamples d l u) (q.selPay d) SelField selBase I η)
    (he : η ≤ 1) :
    (∑ x ∈ q.selCenters d n,if I ⊆ q.selLarge n d J j x then (1:ℝ) else 0) ≤
      2*q.selPrice d l u*∏ P ∈ I,1/(Ideal.absNorm P:ℝ) := by
  let y : ∀ P,SelField P := fun P => -selRes P (shiftedPosition z q.b₀ j)
  let f := fun x => q.selLarge n d J j x
  let g := fun x : O × CubeDraw l u => J.filter fun P => selBase x P = y P
  have h₁ (x) (_ : x ∈ q.selSamples d l u) (hx : x.1 + cubeSum x.2 ∈ slideCell h d q.n)
      (_ : x.1 + cubeSum x.2 ∈ q.lattice) : f (selCenter n x) = g x := by
    have ht : selPoint x ∈ slideCell h (d+d) q.n := by
      refine slideCell_mem.mpr fun i => ?_
      have h₁ := slideCell_mem.mp hx i
      unfold selPoint
      omega
    rw [show f (selCenter n x) = q.selLarge n d J j (gridMap n (selPoint x)) from rfl,
      q.selLarge_val hn J j ht]
    refine filter_congr fun P hP => ?_
    unfold selBase y
    rw [← add_eq_zero_iff_eq_neg,← map_add,selRes_zero (hp P hP)]
  refine (q.sel_dom f g h₁ (by omega) hl hd (fun A => if I ⊆ A then 1 else 0)
    (by intro; split <;> norm_num)).trans ?_
  have h₂ (x) : I ⊆ g x ↔ ∀ P ∈ I,selBase x P = y P :=
    ⟨fun h P hP => (mem_filter.mp (h hP)).2,fun h P hP => mem_filter.mpr ⟨hi hP,h P hP⟩⟩
  have h₃ : (∏ P ∈ I,1/(Fintype.card (SelField P):ℝ)) =
      ∏ P ∈ I,1/(Ideal.absNorm P:ℝ) :=
    prod_congr rfl fun P hP => by rw [selField_card (hp _ (hi hP))]
  have h₄ := (abs_le.mp (hcrt y)).2
  rw [h₃] at h₄
  simp only [h₂,mul_comm 2 (q.selPrice _ _ _),mul_assoc (q.selPrice _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (q.selPrice_pos hd).le
  linarith only [h₄,mul_le_of_le_one_left
    (show 0 ≤ ∏ P ∈ I,1/(Ideal.absNorm P:ℝ) by positivity) he]

set_option maxRecDepth 4096 in
theorem screen_hit_tail (m : ℕ) (z : O) (he : 0 < ε) (he' : ε ≤ 1/1000) (hδ : 0 < δ)
    (c C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (b : UnitGridChoice q)
      {n : ℕ} [Fintype (Γ n)], b.n ≤ n → ∀ {r : ℕ}, 100 ≤ r → (r:ℝ)^2400 ≤ t →
      ∀ (j : Fin 6) (J : Finset (Ideal O)),
      (∀ P ∈ J, Prime P ∧ (P.absNorm:ℝ) ≤ exp t ∧ P ∉ q.selFixed) →
      (∑ P ∈ J,1/(Ideal.absNorm P:ℝ)) ≤ r →
      (((q.selCenters (inner t) n).filter fun x =>
        r^6 ≤ (q.selLarge n (inner t) J j x).card).card:ℝ) ≤
      exp (-((r:ℝ)^5))*totalMass (q.F n)/q.density := by
  filter_upwards [grid_volume hδ,scaleT_log,slide_price_budget,eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.0001))).eventually (eventually_ge_atTop (geoConst K))]
    with t hvol hT hs ht' ht hK q b n inst hn r hr hrt j J hp hJ
  have hn' := (inner_size ht hT.2.1 b.lo).trans_le hn
  obtain ⟨hi,hsm,_⟩ := smooth_crt t ht hK
  have h₁ := q.screen_price b he he' hT.1 n
    (hvol (n:=b.n) (by linarith only [b.lo,sq_nonneg (unitRoom (scaleT t))]))
  rw [mul_div_assoc]
  refine (flags (q.selLarge n (inner t) J j) (fun _ => filter_subset _ _)
    (q.selPrice_pos hi).le ?_ hr hJ).trans (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
  intro I hi' hI
  have h₂ : ((r^4:ℕ):ℝ)^600 ≤ t := by rw [Nat.cast_pow,← pow_mul]; exact hrt
  have h₃ : r^5 ≤ (r^4)^600 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by omega) (by decide)
  exact q.screen_hit_count hn' hsm hi (fun _ hP => (hp _ hP).1) j hi'
    (screen_crt q ht ht' hK hs h₂ hp I hi' (hI.trans h₃)) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

end ConeSelection
end
end Seven
end

