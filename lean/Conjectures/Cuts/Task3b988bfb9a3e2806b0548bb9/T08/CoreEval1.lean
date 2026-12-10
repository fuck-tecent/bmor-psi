import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.CoreMath2

section
-- Word digits and masks follow lzauony, Taskc76ab08e32ccf356d2990596.
namespace O08DWords
open Finset

def word (b n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i*b^i

theorem split (b l h : ℕ) (f : ℕ → ℕ) : word b (l+h) f =
    word b l f+b^l*word b h (fun j=> f (l+j)) := by
  simp only [word,Finset.sum_range_add,Finset.mul_sum,pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (_hb : 0< b) (val : ∀ i< n,f i< b) :
    word b n f < b^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo:=ih (fun i h=> val i (by omega))
    have up:=Nat.mul_le_mul_right (b^n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word,Finset.sum_range_succ,pow_succ] at *
    rw [Nat.succ_mul] at up
    rw [Nat.mul_comm (b^n) b]
    omega

private theorem digit_word (b n : ℕ) (f : ℕ → ℕ) (hb : 0< b) (val : ∀ i< n,f i< b) {i : ℕ} (hi : i< n) :
    (word b n f/b^i) % b=f i := by
  let k:=n-(i+1)
  have eq : n=i+(1+k) := by dsimp [k]; omega
  have low:=word_bound b i f hb (fun j hj=> val j (by omega))
  have v:=val i hi
  have bp : 0 < b^i := Nat.pow_pos hb
  rw [eq,split,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt low,zero_add,split]
  simp only [word,Finset.range_one,Finset.sum_singleton,Nat.add_zero,pow_zero,Nat.mul_one,pow_one,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v]

def lane (w i x : ℕ) := (x >>> (w*i)) % (2^w)

theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (val : ∀ i< n,f i < 2^w) {i : ℕ} (hi : i< n) :
    lane w i (word (2^w) n f) = f i := by
  rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]
  exact digit_word _ _ _ (Nat.two_pow_pos _) val hi

theorem lane_shift_mask {w k s i x mask : ℕ} (hs : k+s≤ w)
    (hm : lane w i mask=2^k-1) :
    lane w i ((x>>> s) &&& mask) = ((lane w i x)>>> s) % (2^k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have bit := congrArg (fun z : ℕ => z.testBit j) hm
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at bit
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases hj : j< k
  · have jw : j< w := by omega
    have jsw : s+j< w := by omega
    simp [hj,jw,jsw] at bit ⊢
    rw [bit]
    simp [Nat.add_comm,Nat.add_assoc]
  · by_cases jw : j< w
    · simp [hj,jw] at bit ⊢
      simp [bit]
    · simp [hj,jw]


theorem affine (w n x s : ℕ) (f : ℕ → ℕ) :
    word (2^w) n f * x + word (2^w) n (fun _ => s) =
      word (2^w) n (fun i => x*f i+s) := by
  simp only [word,Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

theorem rounded_digit {w n k shift x i : ℕ} (f : ℕ → ℕ) (hi : i < n) (layout : k+shift ≤ w)
    (cap : ∀ r < n, x*f r + (2^shift-1) < 2^w)
    (small : (x*f i+(2^shift-1))/2^shift < 2^k) (_hk : 0 < k) :
    lane w i (((word (2^w) n f*x + word (2^w) n (fun _ => 2^shift-1)) >>> shift) &&&
      word (2^w) n (fun _ => 2^k-1)) = (x*f i+(2^shift-1))/2^shift := by
  have lm : ∀ r < n,2^k-1 < 2^w := by
    intro r hr
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ w)
    have pos := Nat.two_pow_pos k
    omega
  rw [lane_shift_mask layout (lane_word _ _ _ lm hi),affine,lane_word _ _ _ cap hi,
    Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt small]

end O08DWords
end


section
namespace O08DPackedProducts
open Finset O08DWords Polynomial
open scoped Polynomial

def packedWord (w n : ℕ) (p : ℕ[X]) := word (2^w) n p.coeff

theorem eval_prefix (w n : ℕ) (p : ℕ[X]) :
    p.eval (2^w) ≡ packedWord w n p [MOD (2^w)^n] := by
  have th := Polynomial.eval_eq_sum_range' (p:=p) (n:=n+(p.natDegree+1)) (by omega) (2^w)
  change p.eval (2^w) = word (2^w) (n+(p.natDegree+1)) p.coeff at th
  rw [th,split]
  exact Nat.add_mul_mod_self_left _ _ _

theorem eval_enough {p : ℕ[X]} {n take w : ℕ} (h : n ≤ take ∨ p.natDegree < take) :
    p.eval (2^w) ≡ packedWord w take p [MOD (2^w)^n] := by
  rcases h with hn|hd
  · exact (eval_prefix w take p).of_dvd (pow_dvd_pow _ hn)
  · have v := Polynomial.eval_eq_sum_range' (p:=p) hd (2^w)
    change p.eval (2^w) = packedWord w take p at v
    rw [v]

theorem multiply {p r : ℕ[X]} {w n left right : ℕ}
    (hp : n ≤ left ∨ p.natDegree < left) (hr : n ≤ right ∨ r.natDegree < right)
    (cap : ∀ i < n, (p*r).coeff i < 2^w) :
    (packedWord w left p * packedWord w right r) % ((2^w)^n) = packedWord w n (p*r) := by
  have eq := (eval_enough (w:=w) hp).mul (eval_enough (w:=w) hr)
  rw [← Polynomial.eval_mul] at eq
  have modEq := eq.symm.trans (eval_prefix w n (p*r))
  change _ % _ = packedWord w n (p*r) % _ at modEq
  exact modEq.trans (Nat.mod_eq_of_lt (word_bound (2^w) n _ (Nat.two_pow_pos w) cap))

theorem coeff_bound {p r : ℕ[X]} {i A B : ℕ}
    (h : ∀ j ≤ i, p.coeff j ≤ A) (g : ∀ j ≤ i, r.coeff j ≤ B) :
    (p*r).coeff i ≤ (i+1)*(A*B) := by
  rw [Polynomial.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ _ ∈ range (i+1), A*B := sum_le_sum fun j hj =>
      Nat.mul_le_mul (h j (Nat.le_of_lt_succ (mem_range.mp hj))) (g _ (Nat.sub_le _ _))
    _ = _ := by simp

end O08DPackedProducts
end
section
namespace O08DLanes
open Finset O08DWords

abbrev packed (w n : ℕ) (f : ℕ → ℕ) := word (2^w) n f
abbrev Fits (w n : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < 2^w
def ones (w n : ℕ) := ((1 <<< (w*n))-1)/((1 <<< w)-1)
def mask (w n k : ℕ) := ones w n*((1 <<< k)-1)
def slice (w n s k x : ℕ) := (x >>> s) &&& mask w n k

def bindN {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn n (f 0) fun m => f (Nat.add m 1)

theorem bindN_eq {α : Type} (n : ℕ) (f : ℕ → α) : bindN n f = f n := by
  cases n <;> rfl

theorem pack_scale (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    packed w n f * a = packed w n (fun i => f i*a) := by
  simp only [packed,word,Finset.sum_mul,mul_right_comm (f _) _ a]

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    packed w n f + packed w n g = packed w n (fun i => f i+g i) := by
  simp [packed,word,add_mul,Finset.sum_add_distrib]

theorem pack_sub (w n : ℕ) (f g : ℕ → ℕ) (le : ∀ i < n, g i ≤ f i) :
    packed w n f - packed w n g = packed w n (fun i => f i-g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (le i (mem_range.mp hi))]

theorem ones_eq (w n : ℕ) (wp : 0 < w) : ones w n = packed w n (fun _ => 1) := by
  have pos : 0 < 2^w-1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  have step (j : ℕ) : packed w j (fun _ => 1)*(2^w-1)=(2^w)^j-1 := by
    induction j with
    | zero => simp [packed,word]
    | succ j ih =>
      change (∑ i ∈ range (j+1), 1*(2^w)^i)*(2^w-1) = _
      rw [sum_range_succ,Nat.add_mul,one_mul]
      change packed w j (fun _ => 1)*(2^w-1) + _ = _
      rw [ih,pow_succ,Nat.mul_sub,Nat.mul_one]
      have h : 0 < (2^w)^j := Nat.pow_pos (Nat.two_pow_pos w)
      have b := Nat.le_mul_of_pos_right ((2^w)^j) (Nat.two_pow_pos w)
      omega
  rw [ones,Nat.one_shiftLeft,Nat.one_shiftLeft,pow_mul,← step,Nat.mul_div_cancel _ pos]

theorem constant_eq (w n v : ℕ) (wp : 0 < w) : ones w n*v=packed w n (fun _=>v) := by
  rw [ones_eq w n wp,pack_scale]; simp only [one_mul]

theorem mask_eq (w n k : ℕ) (wp : 0 < w) : mask w n k=packed w n (fun _=>2^k-1) := by
  rw [mask,Nat.one_shiftLeft,constant_eq _ _ _ wp]

theorem extWord {w n x : ℕ} {f : ℕ → ℕ} (wp : 0 < w) (whole : x < (2^w)^n)
    (fit : Fits w n f) (he : ∀ i < n, lane w i x = f i) : x = packed w n f := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases live : j/w < n
  · have bit := congrArg (fun z : ℕ => z.testBit (j % w)) ((he _ live).trans (lane_word w n f fit live).symm)
    have hb : j % w < w := Nat.mod_lt _ wp
    simpa only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hb,decide_true,Bool.true_and,
      Nat.div_add_mod] using bit
  · have jb : w*n ≤ j := Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le wp).mp (Nat.le_of_not_lt live)
    have cap : (2^w)^n ≤ 2^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) jb
    rw [Nat.testBit_lt_two_pow (whole.trans_le cap),Nat.testBit_lt_two_pow ((word_bound _ n f (Nat.two_pow_pos w) fit).trans_le cap)]

theorem slice_eq {w n : ℕ} (wp : 0 < w) (s k : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) (hks : k+s ≤ w) :
    slice w n s k (packed w n f) = packed w n (fun i => ((f i) >>> s) % (2^k)) := by
  have subrad : 2^k ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have mf (i : ℕ) (_ : i < n) : 2^k-1 < 2^w := by have := Nat.two_pow_pos k; omega
  apply extWord wp
  · unfold slice
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [mask_eq _ _ _ wp]; exact word_bound _ _ _ (Nat.two_pow_pos w) mf)
  · intro i _; exact (Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le subrad
  · intro i hi
    rw [slice,lane_shift_mask hks (by rw [mask_eq _ _ _ wp]; exact lane_word w n _ mf hi),lane_word w n _ fit hi]

theorem bitwise_eq {w n : ℕ} (wp : 0 < w) (op : Bool → Bool → Bool) (zero : op false false=false)
    (f g : ℕ → ℕ) (hf : Fits w n f) (hg : Fits w n g) :
    Nat.bitwise op (packed w n f) (packed w n g) = packed w n (fun i => Nat.bitwise op (f i) (g i)) := by
  have bounded (r : ℕ → ℕ) (hr : Fits w n r) : packed w n r < 2^(w*n) := by
    rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) hr
  apply extWord wp
  · rw [← pow_mul]; exact Nat.bitwise_lt_two_pow (bounded f hf) (bounded g hg)
  · intro i hi; exact Nat.bitwise_lt_two_pow (hf _ hi) (hg _ hi)
  · intro i hi
    have dist (x y : ℕ) : lane w i (Nat.bitwise op x y) = Nat.bitwise op (lane w i x) (lane w i y) := by
      simp only [lane,Nat.shiftRight_eq_div_pow,Nat.bitwise_mod_two_pow zero,Nat.bitwise_div_two_pow zero]
    rw [dist,lane_word w n f hf hi,lane_word w n g hg hi]

def select (w _n x y selector : ℕ) :=
  bindN x fun x =>
  x ^^^ ((x ^^^ y) &&& (selector*((1 <<< w)-1)))

theorem select_eq {w n : ℕ} (wp : 0 < w) (f g s : ℕ → ℕ) (hf : Fits w n f) (hg : Fits w n g)
    (hs : ∀ i < n, s i=0 ∨ s i=1) :
    select w n (packed w n f) (packed w n g) (packed w n s) =
      packed w n (fun i => if s i=0 then f i else g i) := by
  have hX (i : ℕ) (hi : i < n) : f i ^^^ g i < 2^w := Nat.bitwise_lt_two_pow (hf i hi) (hg i hi)
  have hS (i : ℕ) (hi : i < n) : s i*(2^w-1) < 2^w := by
    rcases hs i hi with h|h <;> rw [h] <;> simp
  have band := bitwise_eq wp Bool.and rfl (fun i=>f i ^^^ g i) (fun i=>s i*(2^w-1)) hX hS
  have out := bitwise_eq wp Bool.xor rfl f (fun i=>(f i ^^^ g i) &&& (s i*(2^w-1))) hf
    (fun i hi => Nat.and_le_left.trans_lt (hX i hi))
  rw [select, bindN_eq]
  change _ ^^^ ((_ ^^^ _) &&& (_*((1 <<< w)-1))) = _
  have hx : packed w n f ^^^ packed w n g = packed w n (fun i=>f i ^^^ g i) :=
    bitwise_eq wp Bool.xor rfl f g hf hg
  have hand : (packed w n (fun i=>f i ^^^ g i) &&& packed w n (fun i=>s i*(2^w-1))) =
      packed w n (fun i=>(f i ^^^ g i) &&& (s i*(2^w-1))) := band
  have hout : (packed w n f ^^^ packed w n (fun i=>(f i ^^^ g i) &&& (s i*(2^w-1)))) =
      packed w n (fun i=>f i ^^^ ((f i ^^^ g i) &&& (s i*(2^w-1)))) := out
  rw [Nat.one_shiftLeft,pack_scale,hx,hand,hout]
  apply sum_congr rfl
  intro i hi
  have inR := mem_range.mp hi
  rcases hs i inR with z|z
  · simp [z]
  · simp [z,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hX i inR)]

end O08DLanes
end
namespace O08DFourier
open Finset

/-! ## Part A: the transform over a commutative ring -/

section Abstract

/-- Cyclic convolution of length `n`. -/
def cconv {S : Type} [CommRing S] (n : ℕ) (u v : ℕ → S) (j : ℕ) : S :=
  ∑ i ∈ range n, u i * v ((j + n - i) % n)

/-- Convolution over a finite abelian group with classes `0, ..., size - 1`, where
`cdiv c d` is the class of `c / d`. -/
def gconv {S : Type} [CommSemiring S] (size : ℕ) (cdiv : ℕ → ℕ → ℕ) (u v : ℕ → S) (c : ℕ) : S :=
  ∑ d ∈ range size, u d * v (cdiv c d)

/-- A transform of a group ring: forward map, scaled inverse, convolution theorem. -/
structure Tf (S O : Type) [CommRing S] [CommRing O] where
  size : ℕ
  cdiv : ℕ → ℕ → ℕ
  fwd : (ℕ → S) → O
  inv : O → ℕ → S
  congr : ∀ u v : ℕ → S, (∀ c < size, u c = v c) → fwd u = fwd v
  conv : ∀ u v : ℕ → S, fwd (gconv size cdiv u v) = fwd u * fwd v
  inv_fwd : ∀ (u : ℕ → S), ∀ c < size, inv (fwd u) c = (size : S) * u c

/-- One cyclic factor `C_n`: an additive map that turns cyclic convolution into products. -/
structure Stage (S O : Type) [CommRing S] [CommRing O] where
  n : ℕ
  npos : 0 < n
  fwd : (ℕ → S) → O
  inv : O → ℕ → S
  congr : ∀ u v : ℕ → S, (∀ j < n, u j = v j) → fwd u = fwd v
  add : ∀ u v : ℕ → S, fwd (fun j => u j + v j) = fwd u + fwd v
  zero : fwd (fun _ => 0) = 0
  conv : ∀ u v : ℕ → S, fwd (cconv n u v) = fwd u * fwd v
  inv_fwd : ∀ (u : ℕ → S), ∀ j < n, inv (fwd u) j = (n : S) * u j
  inv_nat : ∀ (k : ℕ) (x : O) (j : ℕ), inv ((k : O) * x) j = (k : S) * inv x j

/-- Class of a quotient in `C_n x H`, with classes `j + n * m`. -/
def cdivP (n : ℕ) (cd : ℕ → ℕ → ℕ) (c d : ℕ) : ℕ :=
  (c % n + n - d % n) % n + n * cd (c / n) (d / n)

theorem sum_range_mul {M : Type} [AddCommMonoid M] (n h : ℕ) (f : ℕ → M) :
    ∑ d ∈ range (n * h), f d = ∑ m ∈ range h, ∑ j ∈ range n, f (j + n * m) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    exact sum_congr rfl (fun j _ => by rw [add_comm])

variable {S T O : Type} [CommRing S] [CommRing T] [CommRing O]

theorem Stage.sum (st : Stage S T) {ι : Type} (s : Finset ι) (G : ι → ℕ → S) :
    st.fwd (fun j => ∑ m ∈ s, G m j) = ∑ m ∈ s, st.fwd (G m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using st.zero
  | insert a s ha ih =>
    rw [sum_insert ha, ← ih, ← st.add]
    exact congrArg st.fwd (funext (fun j => sum_insert ha))

theorem slice_conv (st : Stage S T) (h : ℕ) (cd : ℕ → ℕ → ℕ) (u v : ℕ → S) (m : ℕ) :
    st.fwd (fun j => gconv (st.n * h) (cdivP st.n cd) u v (j + st.n * m)) =
      gconv h cd (fun m => st.fwd (fun j => u (j + st.n * m)))
        (fun m => st.fwd (fun j => v (j + st.n * m))) m := by
  have hn := st.npos
  have e : ∀ j < st.n, gconv (st.n * h) (cdivP st.n cd) u v (j + st.n * m) =
      ∑ m' ∈ range h, cconv st.n (fun i => u (i + st.n * m'))
        (fun i => v (i + st.n * cd m m')) j := by
    intro j hj
    unfold gconv cconv
    rw [sum_range_mul]
    refine sum_congr rfl (fun m' _ => sum_congr rfl (fun i hi => ?_))
    have hi' : i < st.n := mem_range.mp hi
    congr 2
    unfold cdivP
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hn,
      Nat.add_mul_div_left _ _ hn, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi',
      Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hi', zero_add, zero_add]
  rw [st.congr _ _ e, st.sum]
  unfold gconv
  exact sum_congr rfl (fun m' _ => st.conv _ _)

/-- The composite transform of `C_n x H`. -/
def comp (st : Stage S T) (H : Tf T O) : Tf S O where
  size := st.n * H.size
  cdiv := cdivP st.n H.cdiv
  fwd u := H.fwd (fun m => st.fwd (fun j => u (j + st.n * m)))
  inv x c := st.inv (H.inv x (c / st.n)) (c % st.n)
  congr u v huv := by
    apply H.congr
    intro m hm
    apply st.congr
    intro j hj
    apply huv
    have : st.n * (m + 1) ≤ st.n * H.size := Nat.mul_le_mul_left _ hm
    rw [Nat.mul_succ] at this
    omega
  conv u v := by
    rw [← H.conv]
    exact congrArg H.fwd (funext (fun m => slice_conv st H.size H.cdiv u v m))
  inv_fwd u c hc := by
    have hn := st.npos
    have hm : c / st.n < H.size := by
      rw [Nat.div_lt_iff_lt_mul hn, mul_comm]; exact hc
    rw [H.inv_fwd _ _ hm, st.inv_nat, st.inv_fwd _ _ (Nat.mod_lt _ hn), Nat.mod_add_div]
    push_cast
    ring

/-- The trivial group. -/
def unitTf (S : Type) [CommRing S] : Tf S S where
  size := 1
  cdiv _ _ := 0
  fwd u := u 0
  inv x _ := x
  congr u v h := h 0 (by norm_num)
  conv u v := by simp [gconv]
  inv_fwd u c hc := by
    rw [Nat.lt_one_iff.mp hc]; simp

end Abstract

section Stages
variable (S : Type) [CommRing S]

abbrev T2 := S × S
abbrev T4 := S × S × QuadraticAlgebra S (-1) 0
abbrev T3 := S × QuadraticAlgebra S (-1) (-1)

/-- `C2`: sum and difference. -/
def stage2 : Stage S (T2 S) where
  n := 2
  npos := by norm_num
  fwd u := (u 0 + u 1, u 0 - u 1)
  inv x j := if j = 0 then x.1 + x.2 else x.1 - x.2
  congr u v h := by rw [h 0 (by norm_num), h 1 (by norm_num)]
  add u v := by ext <;> simp <;> ring
  zero := by ext <;> simp
  conv u v := by
    simp only [cconv, sum_range_succ, sum_range_zero]
    ext <;> simp <;> ring
  inv_fwd u j hj := by
    interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    split_ifs <;> simp <;> ring

/-- `C4`: sum, the order two character, and the Gaussian component `(u0 - u2) + (u1 - u3) i`. -/
def stage4 : Stage S (T4 S) where
  n := 4
  npos := by norm_num
  fwd u := (u 0 + u 1 + u 2 + u 3, u 0 - u 1 + u 2 - u 3, ⟨u 0 - u 2, u 1 - u 3⟩)
  inv x j :=
    if j = 0 then x.1 + x.2.1 + 2 * x.2.2.re
    else if j = 1 then x.1 - x.2.1 + 2 * x.2.2.im
    else if j = 2 then x.1 + x.2.1 - 2 * x.2.2.re
    else x.1 - x.2.1 - 2 * x.2.2.im
  congr u v h := by rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]
  add u v := by ext <;> simp <;> ring
  zero := by ext <;> simp
  conv u v := by
    simp only [cconv, sum_range_succ, sum_range_zero]
    ext <;> simp <;> ring
  inv_fwd u j hj := by
    interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    split_ifs <;> simp <;> ring

/-- `C3`: sum and the Eisenstein component `(u0 - u2) + (u1 - u2) w`, `w^2 = -1 - w`. -/
def stage3 : Stage S (T3 S) where
  n := 3
  npos := by norm_num
  fwd u := (u 0 + u 1 + u 2, ⟨u 0 - u 2, u 1 - u 2⟩)
  inv x j :=
    if j = 0 then x.1 + 2 * x.2.re - x.2.im
    else if j = 1 then x.1 - x.2.re + 2 * x.2.im
    else x.1 - x.2.re - x.2.im
  congr u v h := by rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num)]
  add u v := by ext <;> simp <;> ring
  zero := by ext <;> simp
  conv u v := by
    simp only [cconv, sum_range_succ, sum_range_zero]
    ext <;> simp <;> ring
  inv_fwd u j hj := by
    interval_cases j <;> simp <;> ring
  inv_nat k x j := by
    split_ifs <;> simp <;> ring

@[simp] theorem stage2_n : (stage2 S).n = 2 := rfl
@[simp] theorem stage4_n : (stage4 S).n = 4 := rfl
@[simp] theorem stage3_n : (stage3 S).n = 3 := rfl

end Stages
end O08DFourier
section
-- The rank recurrence follows laoshucike, Task9c0912d479414b73ff762172.
namespace O08DEndpointRank
open Finset O08DDensity
private theorem member {q w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points q w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ n % q = a := by
  simp only [points,mem_filter,mem_Icc,Nat.le_floor_iff ht]
  tauto

private theorem splitCount {q w p a b : ℕ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hb : b < q) (hab : (p*b) % q = a) {t : ℝ} (ht : 0 ≤ t) :
    count q w a t = count q (w*p) a t + count q w b (t/p) := by
  classical
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t/p := div_nonneg ht pp.le
  have kept : (points q w a t).filter (fun n => ¬p ∣ n) = points q (w*p) a t := by
    ext n
    simp only [mem_filter,member ht,Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p*m ∈ points q w a t ↔ m ∈ points q w b (t/p) := by
    have e : (p*m) % q = a ↔ m % q = b := by
      have h : (p*m ≡ p*b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm, fun z => z.mul_left p⟩
      change (p*m) % q = (p*b) % q ↔ m % q = b % q at h
      simpa only [hab,Nat.mod_eq_of_lt hb] using h
    rw [member ht,member ht',Nat.cast_mul,Nat.coprime_mul_iff_left,
      le_div_iff₀ pp,mul_comm (m:ℝ) (p:ℝ),e]
    simp [hp.pos]
    exact fun _ _ _ _ => hw
  have removed : (points q w b (t/p)).card = ((points q w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p*m)
    · intro m hm; exact mem_filter.mpr ⟨(product m).mpr hm,dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn
      obtain ⟨hh,m,rfl⟩ := mem_filter.mp hn
      exact ⟨m,(product m).mp hh,rfl⟩
  unfold count
  rw [← kept,removed,add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm


def rank0 (q a n : ℕ) := (n+q-a)/q

def RankCorrect (q w : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ a < q, a.Coprime q → ∀ n : ℕ, count q w a n = f a n

theorem initial {q : ℕ} (hq : 1 < q) : RankCorrect q q (rank0 q) := by
  intro a ha hc n
  change ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card = _
  rw [Nat.floor_natCast]
  have ap : 0 < a := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    subst a
    have : q = 1 := by simpa using hc
    omega
  unfold rank0
  symm
  calc
    _ = (range ((n+q-a)/q)).card := (card_range _).symm
    _ = _ := by
      apply card_bij (fun j _ => q*j+a)
      · intro j hj
        have jm := mem_range.mp hj
        have le := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp (show j+1 ≤ (n+q-a)/q by omega)
        have sum : q*j+a ≤ n := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j q] at le; omega
        have rem : (q*j+a) % q = a := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
        have cop : (q*j+a).Coprime q := by simpa [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec (q*j+a) q,rem] using hc
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,sum⟩,cop,rem⟩
      · intro i hi j hj eq
        have h : q*i=q*j := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h
      · intro m hm
        obtain ⟨⟨_,h⟩,_,r⟩ := (by simpa only [mem_filter,mem_Icc] using hm : (1 ≤ m ∧ m ≤ n) ∧ m.Coprime q ∧ m % q = a)
        have e := Nat.div_add_mod m q
        rw [r] at e
        refine ⟨m/q,mem_range.mpr ?_,e⟩
        apply Nat.lt_of_succ_le
        apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).2
        rw [Nat.succ_mul,Nat.mul_comm (m/q) q]
        omega

def step (q p z : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) := f a n - f ((a*z) % q) (n/p)

def UnitInv (q p z : ℕ) := ∀ a : Fin q, a.val.Coprime q →
    ((a.val*z) % q).Coprime q ∧ (p*((a.val*z) % q)) % q = a.val

instance (q p z : ℕ) : Decidable (UnitInv q p z) := by unfold UnitInv; infer_instance

theorem extend {q w p z : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q) (hp : p.Prime) (cw : p.Coprime w)
    (cq : p.Coprime q) (hz : UnitInv q p z) (hf : RankCorrect q w f) :
    RankCorrect q (w*p) (step q p z f) := by
  intro a ha hc n
  obtain ⟨c,r⟩ := hz ⟨a,ha⟩ hc
  change ((a*z) % q).Coprime q at c
  change (p*((a*z) % q)) % q = a at r
  have b := Nat.mod_lt (a*z) hq
  have eq := splitCount hp cw cq b r (t:=(n:ℝ)) (by positivity)
  have floors : count q w ((a*z) % q) ((n:ℝ)/p) = count q w ((a*z) % q) ((n/p : ℕ):ℝ) := by
    unfold count points
    rw [Nat.floor_div_natCast,Nat.floor_natCast,Nat.floor_natCast]
  rw [floors,hf a ha hc n,hf _ b c] at eq
  unfold step
  omega

theorem rank_of_mul_wheel {q : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q (q * O08DLogShort.wheel) f) :
    RankCorrect q O08DLogShort.wheel f := by
  intro a ha hc n
  have h := hf a ha hc n
  have heq : points q O08DLogShort.wheel a n = points q (q * O08DLogShort.wheel) a n := by
    ext m
    simp only [points, mem_filter, Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨hi, hmw, hmod⟩
      have hmq : m.Coprime q := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
        exact hc
      exact ⟨hi, ⟨hmq, hmw⟩, hmod⟩
    · rintro ⟨hi, ⟨_, hmw⟩, hmod⟩
      exact ⟨hi, hmw, hmod⟩
  simpa only [O08DDensity.count, heq] using h

theorem endpointBound_of_rank {q w B num den E0 : ℕ} {f : ℕ → ℕ → ℕ}
    (hden : 0 < den) (hf : RankCorrect q w f)
    (hok : ((List.range q).all fun a => !decide (a.Coprime q) ||
      decide (Int.natAbs ((den : ℤ) * (f a B : ℤ) - (num : ℤ) * (B : ℤ)) ≤ E0 * den)) = true) :
    O08DLong.EndpointBound q w B ((num : ℝ) / (den : ℝ)) (E0 : ℝ) := by
  intro a ha hc
  have hz := List.all_eq_true.mp hok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide _) = true at hz
  have hchk := of_decide_eq_true ((Bool.or_eq_true_iff.mp hz).resolve_left (by simp [hc]))
  have hbd : |(den : ℤ) * (f a B : ℤ) - (num : ℤ) * (B : ℤ)| ≤ (E0 : ℤ) * (den : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hchk
  have hbdR : |(den : ℝ) * (f a B : ℝ) - (num : ℝ) * (B : ℝ)| ≤ (E0 : ℝ) * (den : ℝ) := by
    exact_mod_cast hbd
  have hdpos : (0 : ℝ) < den := by exact_mod_cast hden
  rw [hf a ha hc B]
  have heq : (f a B : ℝ) - ((num : ℝ) / (den : ℝ)) * (B : ℝ) =
      ((den : ℝ) * (f a B : ℝ) - (num : ℝ) * (B : ℝ)) / (den : ℝ) := by field_simp
  rw [heq, abs_div, abs_of_pos hdpos]
  exact (div_le_iff₀ hdpos).mpr hbdR

end O08DEndpointRank
end

section
namespace O08DSparsePeriod
open Finset O08DEndpointRank O08DDensity

private def hit (q P a n : ℕ) : ℕ := if n % q = a ∧ n.Coprime P then 1 else 0
private def before (q P a n : ℕ) := ∑ i ∈ range n, hit q P a i

private theorem periodic (q P a n : ℕ) (hd : q ∣ P) :
    before q P a (P+n) = before q P a P + before q P a n := by
  have eq (j : ℕ) : hit q P a (P+j) = hit q P a j := by
    have e : (P+j) % q = j % q := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
    have c : (P+j).Coprime P ↔ j.Coprime P := by
      simp [Nat.coprime_iff_gcd_eq_one, Nat.add_comm P j,Nat.gcd_add_self_left]
    simp only [hit,e,c]
  simp only [before,sum_range_add,eq]

private theorem cycles (q P a k r : ℕ) (hd : q ∣ P) :
    before q P a (k*P+r) = k*before q P a P + before q P a r := by
  induction k with
  | zero => simp
  | succ k ih => rw [show (k+1)*P+r = P+(k*P+r) by ring,periodic q P a _ hd,ih]; ring

private theorem count_eq (q P a : ℕ) (hP : 1 < P) (t : ℝ) :
    count q P a t = before q P a (⌊t⌋₊+1) := by
  have eq : (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime P ∧ n % q = a) =
      (range (⌊t⌋₊+1)).filter (fun n => n % q = a ∧ n.Coprime P) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    by_cases h0 : n = 0
    · subst n; simp [Nat.ne_of_gt hP]
    · constructor
      · rintro ⟨⟨_,h⟩,c,r⟩; exact ⟨by omega,r,c⟩
      · rintro ⟨h,r,c⟩; exact ⟨⟨by omega,by omega⟩,c,r⟩
  simp only [count,points,eq,card_filter,before,hit]


def pairOK (P T E lo hi v w : ℕ) :=
  decide (P*w ≤ T*lo+E ∧ T*(hi+1) ≤ P*v+E)

def rowOK (q P a T E j : ℕ) (f : ℕ → ℕ → ℕ) :=
  let l := q*j
  let m := l+a
  let h := l+q-1
  pairOK P T E l (m-1) (f a l) (f a (m-1)) &&
    pairOK P T E m h (f a m) (f a h)

def test (q P T E : ℕ) (f : ℕ → ℕ → ℕ) :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    (decide (f a (P-1) = T) && (List.range (P/q)).all (fun j => rowOK q P a T E j f))

private theorem mono {q P : ℕ} {f : ℕ → ℕ → ℕ} (hf : RankCorrect q P f)
    {a : ℕ} (ha : a < q) (hc : a.Coprime q) : Monotone (f a) := by
  intro i j hij
  rw [← hf a ha hc i,← hf a ha hc j]
  apply card_le_card
  apply filter_subset_filter
  simp only [Nat.floor_natCast]
  exact Icc_subset_Icc_right hij

private theorem pair_sound {P T E l h n : ℕ} {f : ℕ → ℕ} (mon : Monotone f)
    (le : l ≤ n) (ge : n ≤ h) (ok : pairOK P T E l h (f l) (f h) = true) :
    P*f n ≤ T*n+E ∧ T*(n+1) ≤ P*f n+E := by
  have p := of_decide_eq_true ok
  exact ⟨(Nat.mul_le_mul_left _ (mon ge)).trans <| p.1.trans (by gcongr),
    (Nat.mul_le_mul_left T (Nat.succ_le_succ ge)).trans <| p.2.trans (by gcongr; exact mon le)⟩

theorem sound {q P T E : ℕ} {f : ℕ → ℕ → ℕ} (hq : 1 < q) (hP : 1 < P) (hd : q ∣ P)
    (hf : RankCorrect q P f) (ok : test q P T E f = true) :
    ErrorBound q P ((T:ℝ)/P) ((E:ℝ)/P) := by
  intro a ha hc t ht
  have z := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || (_ && _)) = true at z
  have z' := Bool.and_eq_true_iff.mp <| (Bool.or_eq_true_iff.mp z).resolve_left (by simp [hc])
  have last := of_decide_eq_true z'.1
  have pos : 0 < a := by
    by_contra! g
    have eq := Nat.eq_zero_of_le_zero g
    subst a
    have : q = 1 := by simpa using hc
    omega
  have nr (n : ℕ) : before q P a (n+1) = f a n := by
    simpa only [count_eq q P a hP,Nat.floor_natCast] using hf a ha hc n
  have period : before q P a P = T := by
    have en := nr (P-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ P)] at en
    exact en.trans last
  let m := ⌊t⌋₊
  let k := m/P
  let r := m % P
  have hm : k*P+r=m := Nat.div_add_mod' m P
  have hr : r < P := Nat.mod_lt _ (by omega)
  have he : before q P a (m+1) = k*T + f a r := by
    rw [← hm,Nat.add_assoc,cycles _ _ _ _ _ hd,period,nr]
  have hmid := Nat.div_add_mod r q
  have hrem := Nat.mod_lt r (by omega : 0 < q)
  have jlim : r/q < P/q := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).2 (by
    simpa only [Nat.div_mul_cancel hd] using hr)
  have two := Bool.and_eq_true_iff.mp (List.all_eq_true.mp z'.2 (r/q) (List.mem_range.mpr jlim))
  have edges : P*f a r ≤ T*r+E ∧ T*(r+1) ≤ P*f a r+E := by
    by_cases h : r % q < a
    · exact pair_sound (mono hf ha hc) (by omega) (by omega) two.1
    · exact pair_sound (mono hf ha hc) (by omega) (by omega) two.2
  have bb : P*before q P a (m+1) ≤ T*m+E ∧ T*(m+1) ≤ P*before q P a (m+1)+E := by
    rw [he,← hm]
    obtain ⟨low,high⟩ := edges
    constructor <;> nlinarith only [low,high]
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have b1 : (P:ℝ)*(before q P a (m+1):ℝ) ≤ (T:ℝ)*m+E := by exact_mod_cast bb.1
  have b2 : (T:ℝ)*((m:ℝ)+1) ≤ (P:ℝ)*(before q P a (m+1):ℝ)+E := by exact_mod_cast bb.2
  have tm : (m:ℝ) ≤ t := Nat.floor_le ht
  have mt : t ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one _).le
  rw [count_eq _ _ _ hP]
  change |(before q P a (m+1):ℝ) - _*t| ≤ _
  rw [abs_le]
  constructor <;> (field_simp [hp.ne']; first | nlinarith only [b2,mul_le_mul_of_nonneg_left mt (Nat.cast_nonneg T)] | nlinarith only [b1,mul_le_mul_of_nonneg_left tm (Nat.cast_nonneg T)])


end O08DSparsePeriod
end


section
namespace O08DSparseScan
open Finset O08DEndpointRank O08DDensity O08DSparsePeriod

def apCount (q P a j : ℕ) := ((range j).filter fun i => (q*i+a).Coprime P).card

theorem ap_correct {q P : ℕ} (hq : 1 < q) :
    RankCorrect q P (fun a n => apCount q P a (rank0 q a n)) := by
  intro a ha hc n
  have hq0 : 0 < q := by omega
  have ap : 0 < a := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    subst a
    have : q = 1 := by simpa using hc
    omega
  change ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card = _
  rw [Nat.floor_natCast]
  unfold apCount rank0
  symm
  apply card_bij (fun j _ => q*j+a)
  · intro j hj
    obtain ⟨hh,cp⟩ := mem_filter.mp hj
    have jm := mem_range.mp hh
    have le := (Nat.le_div_iff_mul_le hq0).mp (show j+1 ≤ (n+q-a)/q by omega)
    have sum : q*j+a ≤ n := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j q] at le; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,sum⟩,cp,by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ha]⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hq0 (show q*i=q*j by omega)
  · intro m hm
    obtain ⟨⟨_,h⟩,cp,r⟩ := (by simpa only [mem_filter,mem_Icc] using hm : (1 ≤ m ∧ m ≤ n) ∧ m.Coprime P ∧ m % q = a)
    have e := Nat.div_add_mod m q
    rw [r] at e
    refine ⟨m/q,mem_filter.mpr ⟨mem_range.mpr ?_, e.symm ▸ cp⟩,e⟩
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hq0).2
    rw [Nat.succ_mul,Nat.mul_comm (m/q) q]
    omega

private theorem indices {q a : ℕ} (ap : 0 < a) (ha : a < q) (j : ℕ) :
    rank0 q a (q*j) = j ∧ rank0 q a (q*j+a-1) = j ∧
    rank0 q a (q*j+a) = j+1 ∧ rank0 q a (q*j+q-1) = j+1 := by
  have qp : 0 < q := by omega
  have md (u : ℕ) (hu : u < q) : (q*j+u)/q = j := by
    rw [Nat.mul_add_div qp,Nat.div_eq_of_lt hu,Nat.add_zero]
  have nx (u : ℕ) (hu : u < q) : (q*j+q+u)/q = j+1 := by
    rw [show q*j+q+u = q*(j+1)+u by ring,Nat.mul_add_div qp,Nat.div_eq_of_lt hu,Nat.add_zero]
  unfold rank0
  exact ⟨by rw [show q*j+q-a = q*j+(q-a) by omega]; exact md _ (by omega),
    by rw [show q*j+a-1+q-a = q*j+(q-1) by omega]; exact md _ (by omega),
    by rw [show q*j+a+q-a = q*j+q+0 by omega]; exact nx _ qp,
    by rw [show q*j+q-1+q-a = q*j+q+(q-1-a) by omega]; exact nx _ (by omega)⟩

def delta (q P a j : ℕ) := if (q*j+a).Coprime P then 1 else 0

theorem step_ap (q P a j : ℕ) : apCount q P a (j+1) = apCount q P a j + delta q P a j := by
  simp only [apCount,delta,Finset.range_add_one,Finset.filter_insert]
  split_ifs
  · apply Finset.card_insert_of_notMem
    exact fun h => Finset.notMem_range_self (Finset.mem_filter.mp h).1
  · rfl

def row (q P a T E j v w : ℕ) :=
  let l := q*j
  let m := l+a
  pairOK P T E l (m-1) v v && pairOK P T E m (l+q-1) w w

private theorem fast_eq {q P a : ℕ} {f : ℕ → ℕ → ℕ} (hq : 1 < q) (ha : a < q)
    (ap : 0 < a) (hc : a.Coprime q) (hf : RankCorrect q P f) (T E j : ℕ) :
    row q P a T E j (apCount q P a j) (apCount q P a (j+1)) = rowOK q P a T E j f := by
  have repr (n : ℕ) : f a n = apCount q P a (rank0 q a n) :=
    (hf a ha hc n).symm.trans (ap_correct hq _ ha hc n)
  rcases indices ap ha j with ⟨h1,h2,h3,h4⟩
  simp only [row,rowOK,repr,h1,h2,h3,h4]

def scan (q P a T E : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | k+1,j,v =>
    let w := v + delta q P a j
    row q P a T E j v w && scan q P a T E k (j+1) w

theorem scan_ok {q P a T E : ℕ} {f : ℕ → ℕ → ℕ} (hq : 1 < q)
    (ha : a < q) (ap : 0 < a) (hc : a.Coprime q) (hf : RankCorrect q P f) (k j : ℕ)
    (ok : scan q P a T E k j (apCount q P a j) = true) :
    ∀ i < k, rowOK q P a T E (j+i) f = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [scan,← step_ap] at ok
    obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp ok
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero,← fast_eq hq ha ap hc hf] using now
    | succ n =>
      simpa only [Nat.add_assoc,Nat.add_comm 1 n] using ih (j+1) later n (by omega)

def run (q P T E : ℕ) (f : ℕ → ℕ → ℕ) :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    (decide (f a (P-1) = T) &&
      (List.range (P/q/32+1)).all (fun b =>
        scan q P a T E (min 32 (P/q-32*b)) (32*b) (f a (q*(32*b)))))

theorem run_ok {q P T E : ℕ} {f : ℕ → ℕ → ℕ} (hq : 1 < q) (hf : RankCorrect q P f)
    (ok : run q P T E f = true) : test q P T E f = true := by
  apply List.all_eq_true.mpr
  intro a ia
  have ha := List.mem_range.mp ia
  have h := List.all_eq_true.mp ok a ia
  change (!decide (a.Coprime q) || (_ && _)) = true at h ⊢
  by_cases hc : a.Coprime q
  · have p := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp h).resolve_left (by simp [hc]))
    apply Bool.or_eq_true_iff.mpr ∘ Or.inr ∘ Bool.and_eq_true_iff.mpr
    refine ⟨p.1,List.all_eq_true.mpr ?_⟩
    intro j hj
    have hlim := List.mem_range.mp hj
    let b := j/32
    have jp := Nat.div_add_mod j 32
    have jr := Nat.mod_lt j (by decide : 0 < 32)
    have ib : b < P/q/32+1 := by dsimp [b]; omega
    have sa := List.all_eq_true.mp p.2 b (List.mem_range.mpr ib)
    have ap : 0 < a := by
      by_contra! hh
      have e := Nat.eq_zero_of_le_zero hh
      subst a
      have : q = 1 := by simpa using hc
      omega
    have init := (hf a ha hc (q*(32*b))).symm.trans (ap_correct hq _ ha hc _)
    change f a (q*(32*b)) = apCount q P a (rank0 q a (q*(32*b))) at init
    rw [(indices ap ha (32*b)).1] at init
    rw [init] at sa
    have ans := scan_ok hq ha ap hc hf _ _ sa (j % 32) (by dsimp [b]; omega)
    simpa only [b,Nat.div_add_mod] using ans
  · exact Bool.or_eq_true_iff.mpr (Or.inl (by simp [hc]))
end O08DSparseScan
end

namespace O08DCompact
open Finset O08DWords O08DLanes

theorem pairs (w m : ℕ) (f : ℕ → ℕ) : packed w (2*m) f =
    packed (2*w) m (fun i => f (2*i)+f (2*i+1)*2^w) := by
  induction m with
  | zero => simp [packed,word]
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [packed,word,Finset.sum_range_succ] at ih ⊢
    rw [ih]
    have sq : (2^w)^(2*m) = (2^(2*w))^m := by simp only [← pow_mul]; congr 1; ring
    rw [pow_succ,sq]; ring

private theorem pair_bound {h w : ℕ} (hw : h ≤ w) {x y : ℕ} (hx : x < 2^h) (hy : y < 2^h) :
    x+y*2^w < 2^(2*w) := by
  have he : 2^h ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have low := hx.trans_le he
  have high := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt (hy.trans_le he))
  rw [Nat.succ_mul] at high
  rw [two_mul,pow_add]; omega

private theorem read_pair {h w x y : ℕ} (hw : h ≤ w) (hx : x < 2^h) (hy : y < 2^h) :
    ((x+y*2^w) >>> 0) % (2^h) = x ∧ ((x+y*2^w) >>> w) % (2^h) = y := by
  have hi : x < 2^w := hx.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have dvd := pow_dvd_pow (2:ℕ) hw
  have m : (x+y*2^w) % (2^h) = x := by
    calc
      _ = ((x+y*2^w) % (2^w)) % (2^h) := (Nat.mod_mod_of_dvd _ dvd).symm
      _ = x := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hx]
  simp only [Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one,Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt hi,Nat.zero_add,Nat.mod_eq_of_lt hy,m,true_and]

def one (w h m x : ℕ) :=
  bindN (mask (2*w) m h) fun mk =>
  Nat.add (Nat.land x mk) (Nat.shiftLeft (Nat.land (Nat.shiftRight x w) mk) h)

theorem one_eq {w h m : ℕ} (wp : 0 < w) (hw : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2*m) f) :
    one w h m (packed w (2*m) f) = packed (2*w) m (fun i => f (2*i)+f (2*i+1)*2^h) := by
  let paired := fun i => f (2*i)+f (2*i+1)*2^w
  have lo (i : ℕ) (hi : i < m) := fit (2*i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2*i+1) (by omega)
  have cap : Fits (2*w) m paired := fun i hi => pair_bound hw (lo i hi) (up i hi)
  rw [one, bindN_eq]
  change slice (2*w) m 0 h (packed w (2*m) f) + (slice (2*w) m w h (packed w (2*m) f) <<< h) = _
  rw [Nat.shiftLeft_eq, pairs w m f]
  rw [slice_eq (by omega) 0 h paired cap (by omega),slice_eq (by omega) w h paired cap (by omega),pack_scale,pack_add]
  apply sum_congr rfl
  intro i hi
  obtain ⟨a,b⟩ := read_pair hw (lo i (mem_range.mp hi)) (up i (mem_range.mp hi))
  simp only [paired,a,b]

def compact : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d+1, w, h, x => bindN (one w h (2^d) x) fun x' => compact d (2*w) (2*h) x'

theorem compact_eq (d w h : ℕ) (wp : 0 < w) (hw : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2^d) f) :
    compact d w h (packed w (2^d) f) = packed h (2^d) f := by
  induction d generalizing w h f with
  | zero => simp [compact,packed,word]
  | succ d ih =>
    rw [pow_succ'] at fit ⊢
    rw [compact,bindN_eq,one_eq wp hw f fit,pairs h (2^d) f]
    apply ih (2*w) (2*h) (by omega) (by omega)
    intro i hi
    exact pair_bound (le_rfl (a:=h)) (fit (2*i) (by omega)) (fit (2*i+1) (by omega))

end O08DCompact


section
namespace O08DLanes
open Finset O08DWords O08DCompact

theorem same_pack {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    packed w n f = packed w n g :=
  sum_congr rfl fun i hi => congrArg (fun v => v * (2 ^ w) ^ i) (h i (mem_range.mp hi))

theorem extracted (w s n x : ℕ) (hw : 0 < w) :
    (x >>> (w * s)) % (1 <<< (w * n)) = packed w n (fun i => lane w (s + i) x) := by
  apply extWord hw
  · rw [Nat.one_shiftLeft, pow_mul]; exact Nat.mod_lt _ (Nat.pow_pos (Nat.two_pow_pos w))
  · exact fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos w)
  · intro i hi
    rw [Nat.one_shiftLeft]
    have h1 : lane w i ((x >>> (w * s)) % 2 ^ (w * n)) = lane w i (x >>> (w * s)) := by
      apply Nat.eq_of_testBit_eq; intro b
      simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hb : b < w
      · have hbn : w * i + b < w * n := by
          have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hi); rw [Nat.mul_succ] at this; omega
        simp [hb, hbn]
      · simp [hb]
    rw [h1]
    simp [lane, ← Nat.shiftRight_add, Nat.mul_add]

def spread : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,h,x =>
    let m := 1 <<< d
    let r := spread d (2*w) (2*h) x
    slice (2*h) m 0 w r + ((slice (2*h) m w w r) <<< h)

theorem widen (d w h : ℕ) (hp : 0 < h) (hw : w ≤ h) (f : ℕ → ℕ) (fit : Fits w (2^d) f) :
    spread d w h (packed w (2^d) f) = packed h (2^d) f := by
  induction d generalizing w h f with
  | zero => simp [spread,packed,word]
  | succ d ih =>
    let n := 2^d
    let pair := fun i => f (2*i)+f (2*i+1)*2^w
    have sz : 2^(d+1)=2*n := pow_succ' ..
    have lo (i : ℕ) (hi : i < n) : f (2*i) < 2^w := fit _ (sz ▸ (by omega : 2*i < 2*n))
    have up (i : ℕ) (hi : i < n) : f (2*i+1) < 2^w := fit _ (sz ▸ (by omega : 2*i+1 < 2*n))
    have pairsFit : Fits (2*w) n pair := by
      intro i hi
      have a := lo i hi
      have b := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt (up i hi))
      rw [Nat.succ_mul] at b
      unfold pair
      rw [show 2*w = w+w by omega,pow_add]
      omega
    have inH : Fits (2*h) n pair := fun i hi =>
      (pairsFit i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have lowest (i : ℕ) (hi : i < n) : (pair i >>> 0) % 2^w = f (2*i) := by
      simp only [pair,Nat.shiftRight_zero,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (lo i hi)]
    have highest (i : ℕ) (hi : i < n) : (pair i >>> w) % 2^w = f (2*i+1) := by
      rw [Nat.shiftRight_eq_div_pow]
      dsimp only [pair]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (lo i hi),Nat.zero_add,
        Nat.mod_eq_of_lt (up i hi)]
    rw [sz,pairs w n f,spread,Nat.one_shiftLeft]
    rw [ih (2*w) (2*h) (by omega) (by omega) pair pairsFit]
    rw [slice_eq (by omega) _ _ pair inH (by omega),slice_eq (by omega) _ _ pair inH (by omega)]
    rw [Nat.shiftLeft_eq,pack_scale,pack_add,pairs h n f]
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [lowest i (mem_range.mp hi),highest i (mem_range.mp hi)]

def repeatSlots : ℕ → ℕ → ℕ → ℕ
  | 0,_,v => v
  | d+1,w,v => bindN (Nat.add v (Nat.shiftLeft v w)) fun v' => repeatSlots d (2*w) v'

theorem repeat_ok (d w v : ℕ) : repeatSlots d w v = packed w (2^d) (fun _ => v) := by
  induction d generalizing w v with
  | zero => simp [repeatSlots,packed,word]
  | succ d ih =>
    rw [repeatSlots,bindN_eq,ih,pow_succ',pairs]
    change packed (2*w) (2^d) (fun _ => v + (v <<< w)) = _
    simp only [Nat.shiftLeft_eq]

def blockMask (d w k : ℕ) := repeatSlots d w ((1 <<< k)-1)

theorem mask_ok {w : ℕ} (wp : 0 < w) (d k : ℕ) : blockMask d w k = mask w (2^d) k := by
  rw [blockMask,repeat_ok,mask_eq _ _ _ wp,Nat.one_shiftLeft]

-- the widening used in the class words (explicit Nat primitives for the evaluator)
def expandLeaf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,h,x =>
    bindN (expandLeaf d (2*w) (2*h) x) fun r =>
    bindN (blockMask d (2*h) w) fun m =>
    Nat.add (Nat.land r m) (Nat.shiftLeft (Nat.land (Nat.shiftRight r w) m) h)

theorem expandLeaf_agrees (d w h x : ℕ) (hp : 0 < h) :
    expandLeaf d w h x = spread d w h x := by
  induction d generalizing w h x with
  | zero => rfl
  | succ d ih =>
    rw [expandLeaf,bindN_eq,bindN_eq,spread,ih _ _ _ (by omega),mask_ok (by omega : 0 < 2*h)]
    simp only [slice,Nat.shiftRight_zero,Nat.one_shiftLeft]
    rfl

theorem expandLeaf_eq (d w h : ℕ) (hp : 0 < h) (hw : w ≤ h) (f : ℕ → ℕ) (fit : Fits w (2^d) f) :
    expandLeaf d w h (packed w (2^d) f) = packed h (2^d) f := by
  rw [expandLeaf_agrees _ _ _ _ hp]; exact widen d w h hp hw f fit

def expand : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,x => x
  | d+1,w,h,x =>
    if d < 12 then expandLeaf (d+1) w h x
    else
      bindN (Nat.shiftLeft w d) fun sw =>
      bindN (Nat.shiftLeft h d) fun sh =>
      bindN (Nat.land x (Nat.sub (Nat.shiftLeft 1 sw) 1)) fun lo =>
      bindN (Nat.shiftRight x sw) fun hi =>
      Nat.add (expand d w h lo) (Nat.shiftLeft (expand d w h hi) sh)

theorem expand_eq (d w h : ℕ) (hp : 0 < h) (hw : w ≤ h) (f : ℕ → ℕ) (fit : Fits w (2^d) f) :
    expand d w h (packed w (2^d) f) = packed h (2^d) f := by
  induction d generalizing f with
  | zero => simp [expand,packed,word]
  | succ d ih =>
    unfold expand
    by_cases hd : d < 12
    · rw [ite_eq_left hd]; exact expandLeaf_eq (d+1) w h hp hw f fit
    · rw [ite_eq_right hd]
      simp only [bindN_eq]
      have hdim : 2^(d+1) = 2^d + 2^d := by rw [pow_succ]; omega
      have hloF : Fits w (2^d) f := fun i hi => fit i (by rw [hdim]; omega)
      have hhiF : Fits w (2^d) (fun i => f (2^d + i)) := fun i hi => fit (2^d + i) (by rw [hdim]; omega)
      have hsp := hdim ▸ O08DWords.split (2^w) (2^d) (2^d) f
      have hlow : word (2^w) (2^d) f < 2^(w * 2^d) := by
        rw [pow_mul]; exact word_bound (2^w) (2^d) f (Nat.two_pow_pos w) hloF
      have hsw : Nat.shiftLeft w d = w * 2^d := Nat.shiftLeft_eq w d
      have hsh : Nat.shiftLeft h d = h * 2^d := Nat.shiftLeft_eq h d
      have hloEq : Nat.land (packed w (2^(d+1)) f) (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft w d)) 1) =
          packed w (2^d) f := by
        change packed w (2^(d+1)) f &&& ((1 <<< (Nat.shiftLeft w d)) - 1) = _
        rw [hsw, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, packed, hsp, ← pow_mul,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
      have hhiEq : Nat.shiftRight (packed w (2^(d+1)) f) (Nat.shiftLeft w d) =
          packed w (2^d) (fun i => f (2^d + i)) := by
        change packed w (2^(d+1)) f >>> (Nat.shiftLeft w d) = _
        rw [hsw, Nat.shiftRight_eq_div_pow, packed, hsp, ← pow_mul,
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hlow, Nat.zero_add]
      rw [hloEq, hhiEq, ih f hloF, ih (fun i => f (2^d + i)) hhiF]
      change packed h (2^d) f + (packed h (2^d) (fun i => f (2^d + i)) <<< (Nat.shiftLeft h d)) = _
      rw [hsh, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2^h)^(2^d))]
      exact (hdim ▸ O08DWords.split (2^h) (2^d) (2^d) f).symm

-- bits of packed words

theorem bit_packed {w n : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w n f) (j : ℕ) :
    (packed w n f).testBit j = (decide (j/w < n) && (f (j/w)).testBit (j % w)) := by
  by_cases live : j/w < n
  · have atLane := congrArg (fun x : ℕ => x.testBit (j % w)) (lane_word w n f fit live)
    simpa only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.mod_lt _ wp,
      decide_true,Bool.true_and,live,Nat.div_add_mod] using atLane
  · have le : w*n ≤ j := Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le wp).mp (by omega)
    have upper : (2^w)^n ≤ 2^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) le
    simp [live,Nat.testBit_lt_two_pow ((word_bound _ n f (Nat.two_pow_pos w) fit).trans_le upper)]

theorem bit_ones {w n : ℕ} (hw : 0 < w) (j : ℕ) :
    (ones w n).testBit j = decide (j/w < n ∧ j % w=0) := by
  have fit : Fits w n (fun _=>1) := fun _ _ => Nat.one_lt_two_pow_iff.mpr hw.ne'
  rw [ones_eq w n hw,bit_packed hw _ fit]
  have single (k : ℕ) : (1:ℕ).testBit k = decide (k=0) := by
    change (2^0:ℕ).testBit k = _
    rw [Nat.testBit_two_pow]; simp [eq_comm]
  simp only [single,Bool.decide_and]

theorem packed_bound {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) : packed w n f < 2^(w*n) := by
  rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fit

-- joins, splits, padding, nesting

def join (w n x y : ℕ) := x + (y <<< (w*n))

theorem join_eq (w l h : ℕ) (f : ℕ → ℕ) :
    join w l (packed w l f) (packed w h (fun j=>f (l+j))) = packed w (l+h) f := by
  rw [join,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm _ ((2^w)^l)]
  exact (O08DWords.split _ _ _ _).symm

theorem splitWord (w l h : ℕ) (f : ℕ → ℕ) (fit : Fits w l f) :
    let v := packed w (l+h) f
    v % (1 <<< (w*l))=packed w l f ∧
    v >>> (w*l)=packed w h (fun j=>f (l+j)) := by
  intro v
  have low := word_bound (2^w) l f (Nat.two_pow_pos w) fit
  have divpos : 0 < (2^w)^l := Nat.pow_pos (Nat.two_pow_pos w)
  simp only [v,packed,O08DWords.split (2^w) l h,Nat.one_shiftLeft,
    Nat.shiftRight_eq_div_pow,pow_mul,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low,
    Nat.add_mul_div_left _ _ divpos,Nat.div_eq_of_lt low,Nat.zero_add,and_self]

theorem firstLane {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) (pos : 0 < n) :
    packed w n f % (1 <<< w)=f 0 := by
  simpa only [lane,Nat.mul_zero,Nat.shiftRight_zero,Nat.one_shiftLeft] using lane_word w n f fit pos

theorem padded (w n l : ℕ) (f : ℕ → ℕ) (hn : n ≤ l) :
    packed w l (fun i => if i < n then f i else 0) = packed w n f := by
  let z := fun i => if i < n then f i else 0
  have low : packed w n z = packed w n f := by
    apply sum_congr rfl
    intro i hi
    simp only [z,mem_range.mp hi,ite_true]
  have high : packed w (l-n) (fun j=>z (n+j))=0 := by
    apply sum_eq_zero
    intro j _
    simp only [z,show ¬n+j < n by omega,ite_false,zero_mul]
  change word (2^w) n z = _ at low
  change word (2^w) (l-n) (fun j => z (n+j))=0 at high
  calc
    packed w l z = packed w (n+(l-n)) z := congrArg (fun k=>packed w k z) (by omega)
    _ = _ := (O08DWords.split _ _ _ _).trans (by rw [low,high,Nat.mul_zero,Nat.add_zero])

theorem nest (w m n : ℕ) (f : ℕ → ℕ) :
    packed (w*m) n (fun i => packed w m (fun j => f (m*i+j))) = packed w (m*n) f := by
  induction n with
  | zero => simp [packed,word]
  | succ n ih =>
    have e1 : m*(n+1) = m*n+m := by ring
    have e2 : (2^(w*m))^n = (2^w)^(m*n) := by rw [← pow_mul, ← pow_mul]; ring_nf
    change word (2^(w*m)) (n+1) _ = word (2^w) (m*(n+1)) f
    rw [e1, O08DWords.split (2^w) (m*n) m f]
    change word (2^(w*m)) n _ = word (2^w) (m*n) f at ih
    rw [word, Finset.sum_range_succ, ← ih]
    change word (2^(w*m)) n _ + _ = _
    rw [e2, Nat.mul_comm ((packed w m fun j => f (m * n + j)))]

theorem lane_of_packed {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) {i : ℕ} (hi : i < n) :
    Nat.land (Nat.shiftRight (packed w n f) (w*i)) (Nat.sub (Nat.shiftLeft 1 w) 1) = f i := by
  have h := lane_word w n f fit hi
  change (packed w n f >>> (w*i)) &&& ((1 <<< w) - 1) = f i
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact h



theorem mask_mod (x k : ℕ) : Nat.land x (Nat.sub (Nat.shiftLeft 1 k) 1) = x % (1 <<< k) := by
  change x &&& ((1 <<< k) - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun x _ ih n => Nat.casesOn (motive := fun _ => ℕ) n x (fun k => ih k)) l

theorem nth_eq (l : List ℕ) (c : ℕ) : nth l c = (l[c]?).getD 0 := by
  induction l generalizing c with
  | nil => rfl
  | cons x xs ih => cases c with
    | zero => rfl
    | succ c =>
      rw [show nth (x :: xs) (c + 1) = nth xs c from rfl, ih]
      simp

def layers (w b : ℕ) (leaf : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, t => leaf t
  | d + 1, t =>
      let n := 1 <<< d
      join w (b * n) (layers w b leaf d t) (layers w b leaf d (t + n))

theorem layers_eq (w b : ℕ) (data : ℕ → ℕ) (leaf : ℕ → ℕ) (d : ℕ) : ∀ t,
    (∀ s, t ≤ s → s < t + 2 ^ d → leaf s = packed w b (fun i => data (b * s + i))) →
    layers w b leaf d t = packed w (b * 2 ^ d) (fun i => data (b * t + i)) := by
  induction d with
  | zero =>
    intro t ok
    simpa only [layers, pow_zero, Nat.mul_one] using ok t le_rfl (by simp)
  | succ d ih =>
    intro t ok
    let n := 2 ^ d
    have matchUp : (fun i => data (b * (t + n) + i)) = (fun j => data (b * t + (b * n + j))) := by
      funext i; rw [Nat.mul_add, Nat.add_assoc]
    have length : b * 2 ^ (d + 1) = b * n + b * n := by rw [pow_succ]; dsimp only [n]; ring
    have o1 : ∀ s, t ≤ s → s < t + 2 ^ d → leaf s = packed w b (fun i => data (b * s + i)) :=
      fun s h1 h2 => ok s h1 (by rw [pow_succ]; omega)
    have o2 : ∀ s, t + n ≤ s → s < t + n + 2 ^ d → leaf s = packed w b (fun i => data (b * s + i)) :=
      fun s h1 h2 => ok s (by omega) (by rw [pow_succ]; dsimp only [n] at h2; omega)
    rw [layers, Nat.one_shiftLeft, ih t o1, ih (t + n) o2, matchUp, length]
    exact join_eq w (b * n) (b * n) _

end O08DLanes
end

section
namespace O08DW96
open Finset O08DWords O08DLanes
abbrev width : ℕ := 96
abbrev radix : ℕ := 2 ^ 96
def mask96 (n k : ℕ) : ℕ := O08DLanes.mask 96 n k
theorem mask96_eq (n k : ℕ) (_hk : k ≤ 96) : mask96 n k = word radix n (fun _ => 2 ^ k - 1) := by
  unfold mask96 radix; exact O08DLanes.mask_eq 96 n k (by omega)
end O08DW96
end

namespace O08DPrefix
open Finset O08DWords O08DW96

def total (f : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, f j
def cumulative (f : ℕ → ℕ) (i : ℕ) := total f (i+1)

theorem word_mod (n : ℕ) (f : ℕ → ℕ) :
    word radix n f ≡ total f n [MOD radix-1] := by
  have b : radix ≡ 1 [MOD radix-1] := by decide
  induction n with
  | zero => simp only [word,total,Finset.range_zero,Finset.sum_empty]; rfl
  | succ n ih =>
    simp only [word,total,sum_range_succ] at ih ⊢
    have e := (b.pow n).mul_left (f n)
    simpa only [one_pow,mul_one] using ih.add e

theorem telescope (n : ℕ) (f : ℕ → ℕ) :
    word radix n (cumulative f)*(radix-1) + word radix n f = radix^n * total f n := by
  induction n with
  | zero => simp [word,total]
  | succ n ih =>
    have hb : radix = (radix-1)+1 := by decide
    have hz : cumulative f n = total f n + f n := by simp [cumulative,total,sum_range_succ]
    simp only [word,sum_range_succ,Nat.add_mul] at ih ⊢
    change _ = radix^(n+1) * cumulative f n
    rw [pow_succ]
    calc
      _ = (∑ j ∈ range n, cumulative f j*radix^j)*(radix-1) +
          (∑ j ∈ range n, f j*radix^j) + cumulative f n*radix^n*(radix-1) + f n*radix^n := by ring
      _ = radix^n * cumulative f n + cumulative f n*radix^n*(radix-1) := by rw [ih,hz]; ring
      _ = radix^n * radix * cumulative f n := by nth_rw 3 [hb]; ring

def prefixWord (n x : ℕ) :=
  (((x % (radix-1)) <<< (width*n)) - x) / (radix-1)

theorem prefix_eq (f : ℕ → ℕ) (n : ℕ) (small : total f n < radix-1) :
    prefixWord n (word radix n f) = word radix n (cumulative f) := by
  have mod := word_mod n f
  change _ % _ = _ % _ at mod
  rw [Nat.mod_eq_of_lt small] at mod
  rw [prefixWord,mod,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm (total f n),← telescope,
    Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < radix-1)]

theorem moment (n : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range n, j*f j) + total (cumulative f) n = n*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,sum_range_succ] at ih ⊢
    change _ + ((∑ j ∈ range n, cumulative f j) + cumulative f n) = _
    have hz : cumulative f n = (∑ j ∈ range n, f j)+f n := by simp [total,cumulative,sum_range_succ]
    rw [hz]
    calc
      _ = ((∑ j ∈ range n, j*f j) + ∑ j ∈ range n, cumulative f j) +
        n*f n + (∑ j ∈ range n, f j) + f n := by ring
      _ = _ := by rw [ih]; ring

theorem total_cap {f : ℕ → ℕ} {n L : ℕ} (h : ∀ i < n, f i ≤ L) : total f n ≤ n*L := by
  exact (sum_le_sum (g:=fun _ => L) fun i hi => h i (mem_range.mp hi)).trans_eq (by simp)

theorem twice {f : ℕ → ℕ} {n : ℕ} (length : n ≤ 7000000) (digit : ∀ i < n, f i < 16777216) :
    prefixWord n (prefixWord n (word radix n f)) = word radix n (cumulative (cumulative f)) := by
  have hist_bound (k : ℕ) (hk : k ≤ n) : total f k ≤ 7000000*16777216 :=
    (total_cap (fun i hi => (digit i (hi.trans_le hk)).le)).trans (Nat.mul_le_mul_right _ (hk.trans length))
  have l1 : total f n < radix-1 := (hist_bound n le_rfl).trans_lt (by decide)
  have l2 : total (cumulative f) n < radix-1 :=
    (total_cap (f:=cumulative f) (fun i hi => hist_bound (i+1) hi)).trans_lt
      ((Nat.mul_le_mul_right _ length).trans_lt (by decide))
  rw [prefix_eq _ _ l1,prefix_eq _ _ l2]

end O08DPrefix


namespace O08DRangeMoment
open Finset O08DWords O08DPrefix O08DW96

def clipped (offset size : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if offset ≤ i ∧ i-offset < size then f (i-offset) else 0

theorem reindex (offset size extra : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, (extra+i)*clipped offset size f i =
    ∑ j ∈ range (min (n-offset) size), (extra+offset+j)*f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases before : n < offset
    · have off : n-offset=0 := by omega
      have nextOff : n+1-offset=0 := by omega
      simp [clipped,before.not_ge,off,nextOff]
    by_cases inside : n-offset < size
    · have nextOff : min (n+1-offset) size = (n-offset)+1 := by omega
      have pos : offset ≤ n := by omega
      rw [nextOff,min_eq_left inside.le,sum_range_succ]
      simp only [clipped,pos,inside,true_and,ite_true]
      rw [Nat.add_assoc,Nat.add_sub_of_le pos]
    · have beyond : size ≤ n-offset := by omega
      have nextOff : size ≤ n+1-offset := by omega
      simp [clipped,inside,min_eq_right beyond,min_eq_right nextOff]

theorem weighted (f : ℕ → ℕ) (extra n : ℕ) :
    ∑ i ∈ range n, (extra+i)*f i =
    (extra+n)*total f n - total (cumulative f) n := by
  apply Nat.eq_sub_of_add_eq
  simp only [Nat.add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  change extra*total f n+(∑ i ∈ range n, i*f i)+total (cumulative f) n =
    extra*total f n+n*total f n
  rw [Nat.add_assoc,moment]

def readSum (pos w : ℕ) := if pos=0 then 0 else lane width (pos-1) w

theorem read_correct {n t : ℕ} (f : ℕ → ℕ) (ht : t ≤ n) (fit : ∀ i < n, cumulative f i < radix) :
    readSum t (word radix n (cumulative f)) = total f t := by
  cases t with
  | zero => simp [readSum,total]
  | succ t =>
    unfold readSum
    rw [ite_eq_right (Nat.succ_ne_zero t),Nat.add_one_sub_one]
    exact lane_word width n (cumulative f) fit (by omega)

def mass (extra n first second : ℕ) := (extra+n)*readSum n first-readSum n second

theorem mass_correct {size n : ℕ} (f : ℕ → ℕ) (hs : size ≤ 7000000)
    (hn : n ≤ size) (small : ∀ i < size, f i < 16777216) (extra : ℕ) :
    let w := word radix size f
    let u := prefixWord size w
    let v := prefixWord size u
    mass extra n u v = ∑ i ∈ range n, (extra+i)*f i := by
  have up {r : ℕ} (hr : r ≤ size) : total f r ≤ 7000000*16777216 :=
    (total_cap (n:=r) (L:=16777216) fun i hi => (small i (hi.trans_le hr)).le).trans
      (Nat.mul_le_mul_right _ (hr.trans hs))
  have up2 {r : ℕ} (hr : r ≤ size) : total (cumulative f) r ≤ 7000000*(7000000*16777216) :=
    (total_cap (f:=cumulative f) (n:=r) fun i hi => up (Nat.succ_le_of_lt (hi.trans_le hr))).trans
      (Nat.mul_le_mul_right _ (hr.trans hs))
  have cap1 : total f size < radix-1 := (up le_rfl).trans_lt (by decide)
  have cap2 : total (cumulative f) size < radix-1 := (up2 le_rfl).trans_lt (by decide)
  dsimp only
  rw [mass,prefix_eq _ _ cap1,prefix_eq _ _ cap2]
  rw [read_correct f hn (fun i hi => (up (Nat.succ_le_of_lt hi)).trans_lt (by decide))]
  rw [read_correct (cumulative f) hn (fun i hi => (up2 (Nat.succ_le_of_lt hi)).trans_lt (by decide))]
  exact (weighted f extra n).symm

end O08DRangeMoment


namespace O08DBlockLaw
open Finset O08DPrefix O08DRangeMoment

def blockCount (f : ℕ → ℕ) (b : ℕ) := f (4*b)+f (4*b+1)+f (4*b+2)+f (4*b+3)
def blockDelta (f : ℕ → ℕ) (b : ℕ) := f (4*b+1)+2*f (4*b+2)+3*f (4*b+3)
def momentAt (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, i*f i

theorem group_four (f : ℕ → ℕ) (b : ℕ) : total f (4*b) = total (blockCount f) b := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    rw [Nat.mul_succ]
    simp only [total, sum_range_succ, blockCount] at ih ⊢
    omega

theorem groups_moment (f : ℕ → ℕ) (b : ℕ) :
    momentAt f (4*b) + 4*total (cumulative (blockCount f)) b =
      4*b*total (blockCount f) b + total (blockDelta f) b := by
  have group := group_four (fun i => i*f i) b
  change momentAt f (4*b) = ∑ i ∈ range b, blockCount (fun j => j*f j) i at group
  have expand (i : ℕ) : blockCount (fun j => j*f j) i = 4*(i*blockCount f i)+blockDelta f i := by
    unfold blockCount blockDelta
    ring
  simp only [expand,sum_add_distrib,← Finset.mul_sum] at group
  change _ = 4* _ + total (blockDelta f) b at group
  rw [group]
  have h := O08DPrefix.moment b (blockCount f)
  nlinarith only [h]

def rest (f : ℕ → ℕ) (b r : ℕ) := if r=1 then f (4*b+1) else 0
def nodeCount (f : ℕ → ℕ) (b r : ℕ) := total (blockCount f) b + f (4*b) + rest f b r

theorem count_at (f : ℕ → ℕ) {b r : ℕ} (hr : r ≤ 1) :
    total f (4*b+r+1) = nodeCount f b r := by
  have ht := group_four f b
  unfold total at *
  interval_cases r <;> simp only [nodeCount,rest,total,Nat.add_zero,show (0:ℕ)≠1 by decide,ite_false,
    ite_true,sum_range_succ] <;> omega

theorem moment_at (f : ℕ → ℕ) {b r : ℕ} (hr : r ≤ 1) :
    momentAt f (4*b+r+1) + 4*total (cumulative (blockCount f)) b =
    4*b*nodeCount f b r + total (blockDelta f) b + rest f b r := by
  have g := groups_moment f b
  unfold momentAt at g ⊢
  interval_cases r <;> simp only [nodeCount,rest,Nat.add_zero,show (0:ℕ)≠1 by decide,ite_false,
    ite_true,sum_range_succ] <;> nlinarith only [g]

theorem sum_clipped (o n : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    total (clipped o n f) m = total f (min (m-o) n) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [show total (clipped o n f) (m+1) = total (clipped o n f) m + clipped o n f m from
      sum_range_succ _ _]
    by_cases h1 : m < o
    · simp only [show m-o=0 by omega] at ih
      simp only [show m+1-o=0 by omega,clipped,h1.not_ge,false_and,ite_false,Nat.add_zero,ih]
    by_cases h2 : m-o < n
    · have h3 : o ≤ m := by omega
      rw [min_eq_left h2.le] at ih
      rw [clipped,ite_eq_left ⟨h3,h2⟩,ih,show min (m+1-o) n = (m-o)+1 by omega]
      exact (sum_range_succ _ _).symm
    · have hn : n ≤ m-o := by omega
      simp only [min_eq_right hn] at ih
      simp only [clipped,h2,and_false,ite_false,Nat.add_zero,ih,min_eq_right (show n ≤ m+1-o by omega)]

theorem mass_after_shift (o shift extra n : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    let g := clipped (o+shift) n f
    let len := min (m-(o+shift)) n
    (∑ t ∈ range len, (o+extra+t)*f t) + shift*(total g m) =
      momentAt g m + extra*(total g m) := by
  dsimp only
  have w := reindex (o+shift) n 0 f m
  simp only [Nat.zero_add] at w
  rw [momentAt,w,sum_clipped]
  unfold total
  simp only [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

end O08DBlockLaw


namespace O08DIndexed
open Finset O08DLanes O08DWords O08DCompact

def weighted : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, w, x =>
    2 * weighted d (2*w) x + ((slice (2*w) (1 <<< d) w w x) <<< w)

theorem weighted_ok (d w : ℕ) (hw : 0 < w) (f : ℕ → ℕ) (hf : Fits w (2^d) f) :
    weighted d w (packed w (2^d) f) = packed w (2^d) (fun i => i * f i) := by
  induction d generalizing w f with
  | zero => simp [weighted, packed, word]
  | succ d ih =>
    let n := 2^d
    let g := fun i => f (2*i) + f (2*i+1)*2^w
    have sz : 2^(d+1) = 2*n := pow_succ' ..
    have lo (i : ℕ) (hi : i < n) : f (2*i) < 2^w := hf _ (sz ▸ (by omega : 2*i < 2*n))
    have up (i : ℕ) (hi : i < n) : f (2*i+1) < 2^w := hf _ (sz ▸ (by omega : 2*i+1 < 2*n))
    have hfit : Fits (2*w) n g := by
      intro i hi
      have h := lo i hi
      have hu := Nat.mul_le_mul_right (2^w) (Nat.succ_le_of_lt (up i hi))
      dsimp only [g]
      rw [Nat.succ_mul] at hu
      rw [show 2*w = w+w by omega, pow_add]; omega
    have high (i : ℕ) (hi : i < n) : (g i >>> w) % (2^w) = f (2*i+1) := by
      dsimp only [g]
      rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (lo i hi), Nat.zero_add, Nat.mod_eq_of_lt (up i hi)]
    rw [sz, pairs w n f, weighted, Nat.one_shiftLeft]
    change 2 * weighted d (2*w) (packed (2*w) n g) +
      (slice (2*w) n w w (packed (2*w) n g) <<< w) = _
    rw [ih (2*w) (by omega) g hfit, slice_eq (by omega) _ _ g hfit (by omega)]
    rw [Nat.mul_comm 2, Nat.shiftLeft_eq, pack_scale, pack_scale, pack_add, pairs]
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [high i (mem_range.mp hi)]
    dsimp only [g]
    ring

theorem weighted_length (d w n : ℕ) (hw : 0 < w) (hn : n ≤ 2^d) (f : ℕ → ℕ)
    (fit : Fits w n f) :
    weighted d w (packed w n f) = packed w n (fun i => i*f i) := by
  let g := fun i => if i < n then f i else 0
  have fitG : Fits w (2^d) g := by
    intro i hi
    dsimp only [g]
    split
    · exact fit i (by assumption)
    · exact Nat.two_pow_pos _
  have gEq : (fun i => i*g i) = (fun i => if i < n then i*f i else 0) := by
    funext i
    dsimp only [g]
    split <;> simp
  have pad := O08DLanes.padded w n (2^d) f hn
  have pad2 := O08DLanes.padded w n (2^d) (fun i => i*f i) hn
  change packed w (2^d) g = packed w n f at pad
  rw [← pad, weighted_ok d w hw g fitG, gEq, pad2]

end O08DIndexed

namespace O08DIndexed
open O08DLanes O08DWords

def repetitions (w : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 =>
    let h := repetitions w d
    h + (h <<< (w * (1 <<< d)))

theorem repetitions_ok (w d : ℕ) (hw : 0 < w) :
    repetitions w d = ones w (2^d) := by
  rw [ones_eq w _ hw]
  induction d with
  | zero => simp [repetitions, packed, word]
  | succ d ih =>
    rw [repetitions, Nat.one_shiftLeft, Nat.shiftLeft_eq, ih,
      show 2^(d+1) = 2^d + 2^d by rw [pow_succ]; omega]
    unfold packed
    rw [O08DWords.split (2^w) (2^d) (2^d) (fun _ => 1)]
    simp only [← pow_mul, Nat.mul_comm]

def upperDigits (d w x : ℕ) :=
  let stripe := repetitions (2*w) d
  ((x >>> w) &&& ((stripe <<< w) - stripe)) <<< w

theorem upperDigits_ok (d w x : ℕ) (_hw : 0 < w) :
    upperDigits d w x = (slice (2*w) (1 <<< d) w w x) <<< w := by
  rw [upperDigits,repetitions_ok _ d (by omega),slice,mask,Nat.one_shiftLeft,
    Nat.one_shiftLeft,Nat.mul_sub,Nat.mul_one]
  simp only [Nat.shiftLeft_eq]

def fast : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, w, x => 2 * fast d (2*w) x + upperDigits d w x

theorem fast_eq (d w x : ℕ) (hw : 0 < w) : fast d w x = weighted d w x := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih => rw [fast, weighted, ih _ (by omega), upperDigits_ok _ _ _ hw]

end O08DIndexed


namespace O08DFourData
open Finset O08DBlockLaw O08DLanes O08DWords O08DW96
open O08DRangeMoment O08DPrefix

def column (n r z : ℕ) := (z >>> (24*r)) &&& O08DW96.mask96 n 24

theorem column_lane {r i n : ℕ} (hr : r < 4) (hi : i < n) (z : ℕ) :
    lane 96 i (column n r z) = lane 24 (4*i+r) z := by
  have maskLane : lane 96 i (O08DW96.mask96 n 24) = 2^24-1 := by
    rw [(O08DW96.mask96_eq _ _ (by decide))]
    exact lane_word 96 n (fun _ => 2^24-1) (fun _ _ => by decide) hi
  rw [column,lane_shift_mask (by omega) maskLane]
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases small : b < 24
  · have up : 24*r+b < 96 := by omega
    have eq : 96*i+(24*r+b)=24*(4*i+r)+b := by omega
    simp [small,up,eq]
  · simp [small]

theorem moved_lane (w o j value : ℕ) (_hw : 0 < w) :
    lane w j (value <<< (w*o)) = if o ≤ j then lane w (j-o) value else 0 := by
  split <;> rename_i h
  · have addr : w*j = w*o+w*(j-o) := by rw [← Nat.mul_add,Nat.add_sub_of_le h]
    simp only [lane,addr,Nat.shiftRight_add,Nat.shiftLeft_shiftRight]
  · apply Nat.eq_of_testBit_eq
    intro b
    simp only [lane,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.zero_testBit]
    by_cases live : b < w
    · have hstep := Nat.mul_le_mul_left w (Nat.lt_of_not_ge h)
      have below : ¬w*o ≤ w*j+b := by rw [Nat.mul_succ] at hstep; omega
      simp [live,below]
    · simp [live]

theorem stream {n : ℕ} (f : ℕ → ℕ) (fit : Fits 24 n f) (o j : ℕ) :
    lane 24 j (packed 24 n f <<< (24*o)) = clipped o n f j := by
  rw [moved_lane _ _ _ _ (by decide)]
  by_cases h : o ≤ j
  · simp only [clipped,h,ite_true,true_and]
    by_cases inside : j-o < n
    · rw [ite_eq_left inside]; exact lane_word 24 n f fit inside
    · rw [ite_eq_right inside]
      have big : packed 24 n f < 2^(24*(j-o)) := by
        rw [pow_mul]
        exact (word_bound _ _ _ (by decide) fit).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt inside))
      simp only [lane,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt big,Nat.zero_mod]
  · simp [clipped,h]

theorem columns {n len : ℕ} (f : ℕ → ℕ) (fit : Fits 24 len f) (o r : ℕ) (hr : r < 4) :
    column n r (packed 24 len f <<< (24*o)) =
    packed 96 n (fun i => clipped o len f (4*i+r)) := by
  have small (i : ℕ) : clipped o len f i < 2^24 := by
    unfold clipped; split
    · rename_i h; exact fit _ h.2
    · decide
  apply extWord (by decide)
  · unfold column
    apply lt_of_le_of_lt Nat.and_le_right
    rw [(O08DW96.mask96_eq _ _ (by decide))]
    exact word_bound _ _ _ (by decide) (fun _ _ => by decide)
  · exact fun i _ => (small _).trans (by decide)
  · intro i hi
    rw [column_lane hr hi,stream _ fit]

structure State where
  count : ℕ
  second : ℕ
  offset : ℕ
  one : ℕ

def states (n z : ℕ) : State :=
  let f0 := column n 0 z
  let f1 := column n 1 z
  let f2 := column n 2 z
  let f3 := column n 3 z
  let s := f0+f1+f2+f3
  let delta := f1+2*f2+3*f3
  let p := prefixWord n s
  ⟨(p <<< 96)+f0,(prefixWord n p) <<< 96,(prefixWord n delta) <<< 96,f1⟩

theorem left_prefix {n i : ℕ} (hi : i < n) (f : ℕ → ℕ) (fit : Fits 96 n (cumulative f)) :
    lane 96 i (packed 96 n (cumulative f) <<< 96) = total f i := by
  have moved := moved_lane 96 1 i (packed 96 n (cumulative f)) (by decide)
  rw [Nat.mul_one] at moved
  rw [moved]
  cases i with
  | zero => simp [total]
  | succ j =>
    rw [ite_eq_left (by omega),Nat.add_one_sub_one,lane_word 96 n _ fit (by omega)]
    rfl

theorem prior_word (f : ℕ → ℕ) (n : ℕ) :
    packed 96 n (cumulative f) <<< 96 = packed 96 (n+1) (total f) := by
  change word _ n _ <<< 96 = word _ (n+1) _
  rw [Nat.add_comm n 1,O08DWords.split _ 1 n]
  simp only [word,Finset.sum_range_one,total,Finset.range_zero,Finset.sum_empty,
    Nat.zero_mul,Nat.zero_add,pow_one,Nat.shiftLeft_eq]
  simp only [cumulative,total,Nat.add_comm 1,Nat.mul_comm]

theorem state_sums {n len i : ℕ} (hn : n ≤ 7000000) (hi : i < n)
    (f : ℕ → ℕ) (fit : Fits 24 len f) (o : ℕ) :
    let g := clipped o len f
    let st := states n (packed 24 len f <<< (24*o))
    lane 96 i st.count = total (blockCount g) i + g (4*i) ∧
    lane 96 i st.second = total (cumulative (blockCount g)) i ∧
    lane 96 i st.offset = total (blockDelta g) i ∧
    lane 96 i st.one = g (4*i+1) := by
  let g := clipped o len f
  let v := fun r => packed 96 n (fun b => g (4*b+r))
  let s := blockCount g
  let t := blockDelta g
  have cg (a : ℕ) : g a < 16777216 := by
    unfold g clipped
    split
    · rename_i h; exact fit _ h.2
    · decide
  have bs (a : ℕ) : s a ≤ 67108864 := by
    dsimp only [s,blockCount]; have := cg (4*a); have := cg (4*a+1); have := cg (4*a+2); have := cg (4*a+3); omega
  have bt (a : ℕ) : t a ≤ 100663296 := by
    dsimp only [t,blockDelta]; have := cg (4*a+1); have := cg (4*a+2); have := cg (4*a+3); omega
  have boundS {b : ℕ} (hb : b ≤ n) : total s b ≤ 7000000*67108864 :=
    (total_cap (fun j _ => bs j)).trans (Nat.mul_le_mul_right _ (hb.trans hn))
  have boundT {b : ℕ} (hb : b ≤ n) : total t b ≤ 7000000*100663296 :=
    (total_cap (fun j _ => bt j)).trans (Nat.mul_le_mul_right _ (hb.trans hn))
  have boundSS {b : ℕ} (hb : b ≤ n) : total (cumulative s) b ≤ 7000000*(7000000*67108864) :=
    (total_cap (fun j hj => boundS (Nat.succ_le_of_lt (hj.trans_le hb)))).trans (Nat.mul_le_mul_right _ (hb.trans hn))
  have vs : v 0+v 1+v 2+v 3 = packed 96 n s := by
    simp only [v,pack_add,Nat.add_zero]; rfl
  have vt : v 1+2*v 2+3*v 3 = packed 96 n t := by
    rw [Nat.mul_comm 2 (v 2),Nat.mul_comm 3 (v 3)]
    simp only [v,pack_scale,pack_add]
    apply congrArg (packed 96 n)
    funext j
    simp only [t,blockDelta]; ring
  have p := prefix_eq s n ((boundS le_rfl).trans_lt (by decide))
  have pp := prefix_eq (cumulative s) n ((boundSS le_rfl).trans_lt (by decide))
  have pd := prefix_eq t n ((boundT le_rfl).trans_lt (by decide))
  have small1 : Fits 96 n (cumulative (cumulative s)) :=
    fun j hj => (boundSS (Nat.succ_le_of_lt hj)).trans_lt (by decide)
  have small2 : Fits 96 n (cumulative t) := fun j hj => (boundT (Nat.succ_le_of_lt hj)).trans_lt (by decide)
  have same (r : ℕ) (hr : r < 4) : column n r (packed 24 len f <<< (24*o)) = v r := columns f fit o r hr
  dsimp only [states]
  rw [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide),vs,vt,p,pp,pd]
  refine ⟨?_,left_prefix hi (cumulative s) small1,left_prefix hi t small2,?_⟩
  · have pad := O08DLanes.padded 96 n (n+1) (fun j => g (4*j)) (by omega)
    have v0 : v 0 = packed 96 n (fun j => g (4*j)) := by simp only [v,Nat.add_zero]
    rw [prior_word,v0,← pad,pack_add]
    have fits : Fits 96 (n+1) (fun j => total s j + if j < n then g (4*j) else 0) := by
      intro j hj
      have c := boundS (show j ≤ n by omega)
      have b := cg (4*j)
      dsimp only
      split <;> omega
    rw [lane_word 96 _ _ fits (by omega : i < n+1),ite_eq_left hi]
  · exact lane_word 96 n _ (fun j _ => (cg _).trans (by decide)) hi

end O08DFourData


namespace O08DFourLaw
open Finset O08DBlockLaw O08DFourData O08DRangeMoment
open O08DLanes O08DWords O08DPrefix

def requested (o shift extra n : ℕ) (f : ℕ → ℕ) (j : ℕ) :=
  ∑ t ∈ range (min (j+1-(o+shift)) n), (o+extra+t)*f t

theorem block_identity (o shift extra n : ℕ) (f : ℕ → ℕ) {b r : ℕ} (hr : r ≤ 1)
    (hb : shift ≤ 4*b) :
    let g := clipped (o+shift) n f
    requested o shift extra n f (4*b+r) + 4*total (cumulative (blockCount g)) b =
      (4*b-shift+extra)*nodeCount g b r + total (blockDelta g) b + rest g b r := by
  let g := clipped (o+shift) n f
  let C := nodeCount g b r
  let D := total (blockDelta g) b
  let E := rest g b r
  let W := momentAt g (4*b+r+1)
  let S := total (cumulative (blockCount g)) b
  let M := requested o shift extra n f (4*b+r)
  have moment : W+4*S = 4*b*C+D+E := moment_at g hr
  have moved := mass_after_shift o shift extra n f (4*b+r+1)
  change M + shift*total g (4*b+r+1) = W + extra*total g (4*b+r+1) at moved
  rw [count_at g hr] at moved
  change M + shift*C = W + extra*C at moved
  have coeff := congrArg (fun j : ℕ => j*C) (Nat.sub_add_cancel hb)
  change (4*b-shift+shift)*C = 4*b*C at coeff
  change M+4*S = (4*b-shift+extra)*C+D+E
  nlinarith only [moment,moved,coeff]

def extraAt (r b : ℕ) (s : State) := if r=1 then lane 96 b s.one else 0

theorem word_identity {blocks n b r : ℕ} (bn : blocks ≤ 7000000) (hb : b < blocks) (hr : r ≤ 1)
    (o shift extra : ℕ) (hs : shift ≤ 4*b) (f : ℕ → ℕ) (fit : Fits 24 n f) :
    let st := states blocks (packed 24 n f <<< (24*(o+shift)))
    let e := extraAt r b st
    requested o shift extra n f (4*b+r) + 4*lane 96 b st.second =
      (4*b-shift+extra)*(lane 96 b st.count+e) + lane 96 b st.offset + e := by
  let st := states blocks (packed 24 n f <<< (24*(o+shift)))
  obtain ⟨hc,hss,hd,h1⟩ := state_sums bn hb f fit (o+shift)
  dsimp only [extraAt]
  rw [hc,hss,hd,h1]
  exact block_identity o shift extra n f hr hs

def endpoint (shift extra j : ℕ) (st : State) :=
  let b := j/4
  let e := extraAt (j % 4) b st
  (4*b-shift+extra)*(lane 96 b st.count+e)+lane 96 b st.offset+e-4*lane 96 b st.second

theorem endpoint_ok {blocks n j : ℕ} (bn : blocks ≤ 7000000) (hb : j/4 < blocks) (hr : j % 4 ≤ 1)
    (o shift extra : ℕ) (hs : shift ≤ 4*(j/4)) (f : ℕ → ℕ) (fit : Fits 24 n f) :
    endpoint shift extra j (states blocks (packed 24 n f <<< (24*(o+shift)))) =
      requested o shift extra n f j := by
  have h := word_identity bn hb hr o shift extra hs f fit
  rw [Nat.div_add_mod] at h
  unfold endpoint
  exact Nat.sub_eq_of_eq_add h.symm

end O08DFourLaw


namespace O08DCompare
open O08DWords O08DLanes

abbrev half : ℕ := 2^95

def allLe (n a b : ℕ) : Bool :=
  bindN (ones 96 n) fun ones96 =>
  ((ones96 * half + b - a) >>> 95 &&& ones96) == ones96

theorem of_allLe {n : ℕ} {f g : ℕ → ℕ}
    (fsmall : ∀ i < n, f i < half) (gsmall : ∀ i < n, g i < half)
    (h : allLe n (packed 96 n f) (packed 96 n g) = true)
    {i : ℕ} (hi : i < n) : f i ≤ g i := by
  let values := fun j => half + g j - f j
  have large (j : ℕ) (hj : j < n) : f j ≤ half + g j :=
    (fsmall j hj).le.trans (Nat.le_add_right ..)
  have fit : Fits 96 n values := by
    intro j hj
    have v := gsmall j hj
    have two : 2^96 = half+half := by decide
    dsimp only [values]; omega
  rw [allLe, bindN_eq] at h
  have hm1 : mask 96 n 1 = ones 96 n := by simp [mask]
  have h' : (slice 96 n 95 1 (ones 96 n*half + packed 96 n g - packed 96 n f) == ones 96 n) = true := by
    simpa only [slice, hm1] using h
  have z := beq_iff_eq.mp h'
  rw [constant_eq 96 n half (by decide), pack_add,pack_sub 96 n _ _ large] at z
  change slice 96 n 95 1 (packed 96 n values) = ones 96 n at z
  rw [slice_eq (by decide) 95 1 values fit (by decide),ones_eq 96 n (by decide)] at z
  have e := congrArg (lane 96 i) z
  have onefit : Fits 96 n (fun _ => 1) := fun _ _ => (by decide : 1 < 2^96)
  rw [lane_word 96 n _ (fun j _ => (Nat.mod_lt _ (by decide : 0 < 2^1)).trans_le (by decide : 2^1 ≤ 2^96)) hi,
    lane_word 96 n _ onefit hi] at e
  by_contra! bad
  have short : values i < half := by dsimp only [values]; have := fsmall i hi; omega
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt short, Nat.zero_mod, Nat.zero_ne_one] at e

end O08DCompare


section
namespace O08DStride4
open Finset O08DWords O08DLanes O08DFourData O08DFourLaw O08DIndexed O08DRangeMoment

def cut (start nodes x : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight x (Nat.mul 96 start)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 96 nodes)) 1)

theorem cut_ok (start nodes x : ℕ) :
    cut start nodes x = packed 96 nodes (fun i => lane 96 (start + i) x) := by
  unfold cut
  change (x >>> (96 * start)) &&& ((1 <<< (96 * nodes)) - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
  exact extracted 96 start nodes x (by decide)

def regulars (start nodes deg s e : ℕ) (st : State) : ℕ :=
  bindN (cut start nodes st.count) fun c =>
  Nat.sub
    (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.sub (Nat.mul 4 start) s) e) c)
      (Nat.mul 4 (O08DIndexed.fast deg 96 c)))
      (cut start nodes st.offset))
    (Nat.mul 4 (cut start nodes st.second))

def stride4 (start nodes blocks deg o s e raw : ℕ) : ℕ :=
  bindN (Nat.shiftLeft raw (Nat.mul 24 (Nat.add o s))) fun z =>
  regulars start nodes deg s e (states blocks z)

private theorem combine_four (n a : ℕ) (c d p val : ℕ → ℕ)
    (h : ∀ i < n, val i + 4 * p i = a * c i + 4 * (i * c i) + d i) :
    a * packed 96 n c + 4 * packed 96 n (fun i => i * c i) + packed 96 n d -
    4 * packed 96 n p = packed 96 n val := by
  rw [Nat.mul_comm a (packed 96 n c), Nat.mul_comm 4 (packed 96 n (fun i => i * c i)),
    Nat.mul_comm 4 (packed 96 n p)]
  simp only [pack_scale, pack_add]
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  apply sum_congr rfl
  intro i hi
  apply congrArg (fun z : ℕ => z * (2 ^ 96) ^ i)
  dsimp only
  simpa only [Nat.mul_comm a (c i), Nat.mul_comm 4 (i * c i), Nat.mul_comm 4 (p i)] using (h i (mem_range.mp hi)).symm

private theorem distribute4 (a i c d : ℕ) : (a + 4 * i) * c + d = a * c + 4 * (i * c) + d := by ring

theorem stride4_ok {start nodes blocks deg o s e n : ℕ}
    (hb : blocks ≤ 7000000) (hrange : start + nodes ≤ blocks) (hdeg : nodes ≤ 2 ^ deg)
    (hs : s ≤ 4 * start) (f : ℕ → ℕ) (fit : Fits 24 n f) :
    stride4 start nodes blocks deg o s e (packed 24 n f) =
      packed 96 nodes (fun i => requested o s e n f (4 * (start + i))) := by
  unfold stride4 regulars
  simp only [bindN_eq, cut_ok]
  let st := states blocks (packed 24 n f <<< (24 * (o + s)))
  let c := fun i => lane 96 (start + i) st.count
  let d := fun i => lane 96 (start + i) st.offset
  let p := fun i => lane 96 (start + i) st.second
  have hidx : O08DIndexed.fast deg 96 (packed 96 nodes c) = packed 96 nodes (fun i => i * c i) := by
    rw [O08DIndexed.fast_eq deg 96 _ (by decide)]
    exact O08DIndexed.weighted_length deg 96 nodes (by decide) hdeg c (fun _ _ => Nat.mod_lt _ (by decide))
  change (4 * start - s + e) * packed 96 nodes c + 4 * O08DIndexed.fast deg 96 (packed 96 nodes c)
    + packed 96 nodes d - 4 * packed 96 nodes p = _
  rw [hidx]
  apply combine_four nodes (4 * start - s + e) c d p (fun i => requested o s e n f (4 * (start + i)))
  intro i hi
  have w := word_identity (blocks := blocks) (b := start + i) (r := 0) hb (by omega) (by decide)
    o s e (by omega) f fit
  have hfac : 4 * (start + i) - s + e = (4 * start - s + e) + 4 * i := by omega
  simpa only [extraAt, show (0 : ℕ) ≠ 1 by decide, ite_false, Nat.add_zero, hfac, distribute4, st, c, d, p] using w

end O08DStride4
end
