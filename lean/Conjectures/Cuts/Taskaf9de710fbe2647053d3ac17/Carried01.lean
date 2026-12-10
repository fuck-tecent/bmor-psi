import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt

-- Carried library definitions and engine lemmas from Conjectures.Cuts.Task6f45adaf7a957b962a2f766b
-- Original author: zhangyanzt, commit b0ae3c5adcaa83d70acb314ef4897116f647f620.

noncomputable section

namespace B6f45
open Real Finset

namespace Parity
noncomputable def odd_to_twice {m a n:ℕ} (hm:Odd m) (ha:a.Coprime (2*m)) (hn:1 ≤ n)
    (hodd:|∑ k ∈ Finset.range (n+1) with k % m = (a % m) % m,ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/(m.totient:ℝ)| ≤ (n:ℝ)/(840*Real.log (n:ℝ)) - Real.log (n:ℝ)) :
    |∑ k ∈ Finset.range (n+1) with k % (2*m) = a % (2*m),ArithmeticFunction.vonMangoldt k -
      (n:ℝ)/((2*m).totient:ℝ)| ≤ (n:ℝ)/(840*Real.log (n:ℝ)):=by
  have hcop2m:Nat.Coprime 2 m:=Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h2; exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2)) hm)
  have hφ:(2*m).totient = m.totient:=by
    rw [Nat.totient_mul hcop2m,Nat.totient_two,one_mul]
  have Qm:(Finset.range (n+1)).filter (fun k =>k % (2*m) = a % (2*m)) ⊆
      (Finset.range (n+1)).filter (fun k =>k % m = (a % m) % m):=by
    intro k hk
    simp only [Finset.mem_filter,Nat.mod_mod] at hk ⊢
    refine ⟨hk.1,?_⟩
    have h1:=congrArg (· % m) hk.2
    simpa [Nat.mod_mod_of_dvd _ (dvd_mul_left m 2)] using h1
  have hdiff_sub:((Finset.range (n+1)).filter (fun k =>k % m = (a % m) % m)) \
      ((Finset.range (n+1)).filter (fun k =>k % (2*m) = a % (2*m))) ⊆
      (Finset.range (n+1)).filter (fun k =>¬ k.Coprime 2):=by
    intro k hk
    rw [Finset.mem_sdiff] at hk
    simp only [Finset.mem_filter,Nat.mod_mod] at hk ⊢
    refine ⟨hk.1.1,?_⟩
    intro hkc
    apply hk.2
    refine ⟨hk.1.1,?_⟩
    have ha2:a % 2 = 1:=by
      have ha_odd:a.Coprime 2:=Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 m) ha
      have:¬ 2 ∣ a:=fun hd =>by
        have:=Nat.dvd_gcd hd (dvd_refl 2); rw [ha_odd.gcd_eq_one] at this; omega
      omega
    have hk2:k % 2 = 1:=by
      have:¬ 2 ∣ k:=fun hd =>by
        have:=Nat.dvd_gcd hd (dvd_refl 2); rw [hkc.gcd_eq_one] at this; omega
      omega
    have hmod2:k ≡ a [MOD 2]:=by change k % 2 = a % 2; omega
    have hmodm:k ≡ a [MOD m]:=hk.1.2
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop2m).mp ⟨hmod2,hmodm⟩
  have hnonneg:∀ k,(0:ℝ) ≤ ArithmeticFunction.vonMangoldt k:=fun _ =>ArithmeticFunction.vonMangoldt_nonneg
  have hle1:∑ k ∈ Finset.range (n+1) with k % (2*m) = a % (2*m),ArithmeticFunction.vonMangoldt k ≤
      ∑ k ∈ Finset.range (n+1) with k % m = (a % m) % m,ArithmeticFunction.vonMangoldt k :=
    Finset.sum_le_sum_of_subset_of_nonneg Qm (fun k _ _ =>hnonneg k)
  have hdiff_eq:(∑ k ∈ Finset.range (n+1) with k % m = (a % m) % m,ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ Finset.range (n+1) with k % (2*m) = a % (2*m),ArithmeticFunction.vonMangoldt k) =
      ∑ k ∈ ((Finset.range (n+1)).filter (fun k =>k % m = (a % m) % m)) \
        ((Finset.range (n+1)).filter (fun k =>k % (2*m) = a % (2*m))),
        ArithmeticFunction.vonMangoldt k:=(Finset.sum_sdiff_eq_sub Qm).symm
  have hle2:(∑ k ∈ Finset.range (n+1) with k % m = (a % m) % m,ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ Finset.range (n+1) with k % (2*m) = a % (2*m),ArithmeticFunction.vonMangoldt k) ≤
      Real.log (n:ℝ):=by
    rw [hdiff_eq]
    calc _ ≤ ∑ k ∈ (Finset.range (n+1)).filter (fun k =>¬ k.Coprime 2),ArithmeticFunction.vonMangoldt k :=
            Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub (fun k _ _ =>hnonneg k)
      _ ≤ ((2:ℕ).primeFactors.card:ℝ)*Real.log (n:ℝ) :=
            Conjectures.Goldbach.FiniteFixedNonunitMangoldt 2 n (by omega) hn
      _ = Real.log (n:ℝ):=by
            rw [Nat.Prime.primeFactors Nat.prime_two]; simp
  rw [hφ,abs_le]
  obtain ⟨hl,hr⟩:=abs_le.mp hodd
  constructor <;> linarith
end Parity
section
namespace Edges
open Finset
abbrev scale:ℕ:=5192296858534827628530496329220096
abbrev zli:ℕ:=5192402497159454663833288600819482
noncomputable def one:ℕ × ℕ:=(scale,scale)
noncomputable def unit:ℕ × ℕ:=(zli,zli+1)
noncomputable def mul (p r:ℕ × ℕ):ℕ × ℕ :=
  (p.1*r.1/scale,(p.2*r.2+scale - 1)/scale)
noncomputable def Uw (j:ℕ) (p:ℕ × ℕ):Prop :=
  (p.1:ℝ) ≤ scale*Real.exp ((j:ℝ)/49152) ∧ scale*Real.exp ((j:ℝ)/49152) ≤ p.2
noncomputable def zrn:Uw 0 one:=by norm_num [Uw,one]
noncomputable def zwr:Uw 1 unit:=by
  have lo:=Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1/49152 by norm_num) 8
  have hi:=Real.exp_bound' (n:=8) (show (0:ℝ) ≤ 1/49152 by norm_num)
    (show (1:ℝ)/49152 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at lo hi
  norm_num only [Uw,unit,Nat.cast_one,Nat.cast_ofNat,Nat.cast_add,Prod.fst,Prod.snd]
  constructor <;> linarith only [lo,hi]
noncomputable def zdT {a b:ℕ} {p r:ℕ × ℕ} (hp:Uw a p) (hr:Uw b r) :
    Uw (a+b) (mul p r):=by
  have hs:(0:ℝ) < scale:=by norm_num
  have low:=mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high:=mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l:((mul p r).1:ℝ)*scale ≤ (p.1:ℝ)*r.1:=by
    exact_mod_cast Nat.div_mul_le_self (p.1*r.1) scale
  have u:(p.2:ℝ)*r.2 ≤ ((mul p r).2:ℝ)*scale:=by
    have h:p.2*r.2 ≤ ((p.2*r.2+scale - 1)/scale)*scale:=by dsimp only [scale]; omega
    exact_mod_cast h
  unfold Uw
  rw [Nat.cast_add,add_div,Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)
noncomputable def VM (j:ℕ):ℕ × ℕ :=
  if j = 0 then one else
    let t:=VM (j/2)
    let s:=mul t t
    if j % 2 = 0 then s else mul s unit
termination_by j
decreasing_by omega
noncomputable def atIndex_covers (j:ℕ):Uw j (VM j):=by
  induction j using Nat.strong_induction_on with
  | ind j prev =>
    rw [VM]
    split_ifs with hz hpar
    · subst j; exact zrn
    · have h:=prev (j/2) (by omega)
      have h2:=zdT h h
      rwa [show j/2+j/2 = j by omega] at h2
    · have h:=prev (j/2) (by omega)
      have h2:=zdT (zdT h h) zwr
      rwa [show j/2+j/2+1 = j by omega] at h2
noncomputable def up (v:ℕ):=(v+scale - 1)/scale
noncomputable def YP (n:ℕ):ℕ:=⌊49152*Real.log (n:ℝ)⌋₊
noncomputable def IT {n:ℕ} (hn:0 < n) :
    (YP n:ℝ)/49152 ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) < ((YP n:ℝ)+1)/49152:=by
  have nonneg:0 ≤ 49152*Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  have h:=Nat.floor_le nonneg
  have hi:=Nat.lt_floor_add_one (49152*Real.log (n:ℝ))
  unfold YP
  constructor <;> linarith only [h,hi]
noncomputable def zi7 {n m:ℕ} (hn:0 < n) (h:n ≤ m):YP n ≤ YP m:=by
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)) (by norm_num)
end Edges
end
section
namespace Boxes
open Edges
structure Box where
  lo:ℤ
  hi:ℤ
noncomputable def Contains (b:Box) (x:ℝ):Prop:=(b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)
noncomputable def IK (z:ℤ):Box:=⟨z,z⟩
noncomputable def add (b c:Box):Box:=⟨b.lo+c.lo,b.hi+c.hi⟩
noncomputable def neg (b:Box):Box:=⟨-b.hi,-b.lo⟩
noncomputable def sub (b c:Box):=add b (neg c)
noncomputable def times (z:ℤ) (b:Box):Box:=if 0 ≤ z then ⟨z*b.lo,z*b.hi⟩ else ⟨z*b.hi,z*b.lo⟩
noncomputable def za1 (z:ℤ) (d:ℕ):Box:=⟨z/(d:ℤ),-((-z)/(d:ℤ))⟩
noncomputable def zaR (n:ℕ):Box:=⟨YP n,(YP n:ℤ)+1⟩
noncomputable def zl6 {b c:Box} {x y:ℝ} (h:Contains b x) (k:Contains c y) :
    Contains (add b c) (x+y):=by
  simpa only [Contains,add,Int.cast_add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)
noncomputable def times_ok (z:ℤ) {b:Box} {x:ℝ} (h:Contains b x):Contains (times z b) ((z:ℝ)*x):=by
  by_cases pos:0 ≤ z
  · have hz:0 ≤ (z:ℝ):=by exact_mod_cast pos
    simpa only [times,ite_eq_left pos,Contains,Int.cast_mul] using
      And.intro (mul_le_mul_of_nonneg_left h.1 hz) (mul_le_mul_of_nonneg_left h.2 hz)
  · have hz:(z:ℝ) ≤ 0:=by exact_mod_cast (le_of_not_ge pos)
    simpa only [times,ite_eq_right pos,Contains,Int.cast_mul] using
      And.intro (mul_le_mul_of_nonpos_left h.2 hz) (mul_le_mul_of_nonpos_left h.1 hz)
noncomputable def zgM (z:ℤ) {d:ℕ} (hd:0 < d):((z/(d:ℤ):ℤ):ℝ) ≤ (z:ℝ)/d:=by
  have dr:(0:ℝ) < d:=by exact_mod_cast hd
  have dn:(d:ℤ) ≠ 0:=by exact_mod_cast hd.ne'
  apply (le_div_iff₀ dr).mpr
  exact_mod_cast (Int.ediv_mul_le z dn)
noncomputable def zsi (z:ℤ) {d:ℕ} (hd:0 < d):Contains (za1 z d) ((z:ℝ)/d):=by
  refine ⟨zgM z hd,?_⟩
  have h:=neg_le_neg (zgM (-z) hd)
  simpa only [za1,Int.cast_neg,neg_div,neg_neg] using h
noncomputable def zi8 {n:ℕ} (hn:0 < n):Contains (zaR n) (49152*Real.log (n:ℝ)):=by
  have h:=IT hn
  simp only [Contains,zaR,Int.cast_natCast,Int.cast_add,Int.cast_one]
  constructor <;> linarith only [h.1,h.2]
noncomputable def sum {ι:Type} (s:Finset ι) (b:ι → Box):Box :=
  ⟨∑ i ∈ s,(b i).lo,∑ i ∈ s,(b i).hi⟩
noncomputable def sum_ok {ι:Type} (s:Finset ι) {b:ι → Box} {f:ι → ℝ} (h:∀ i ∈ s,Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s,f i):=by
  simp only [sum,Contains,Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi =>(h i hi).1),Finset.sum_le_sum (fun i hi =>(h i hi).2)⟩
end Boxes
end
section
namespace Words
open Finset
noncomputable def word (b n:ℕ) (f:ℕ → ℕ):=∑ i ∈ range n,f i*b^i
noncomputable def split (b l h:ℕ) (f:ℕ → ℕ):word b (l+h) f =
    word b l f+b^l*word b h (fun j =>f (l+j)):=by
  simp only [word,Finset.sum_range_add,Finset.mul_sum,pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
noncomputable def QD (b n:ℕ) (f:ℕ → ℕ) (hb:0 < b) (val:∀ i < n,f i < b) :
    word b n f < b^n:=by
  induction n with
  | zero =>simp [word]
  | succ n ih =>
    have lo:=ih (fun i h =>val i (by omega))
    have up:=Nat.mul_le_mul_right (b^n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word,Finset.sum_range_succ,pow_succ] at *
    rw [Nat.succ_mul] at up
    rw [Nat.mul_comm (b^n) b]
    omega
noncomputable def zmK (b n:ℕ) (f:ℕ → ℕ) (hb:0 < b) (val:∀ i < n,f i < b) {i:ℕ} (hi:i < n) :
    (word b n f/b^i) % b = f i:=by
  let k:=n - (i+1)
  have eq:n = i+(1+k):=by dsimp [k]; omega
  have low:=QD b i f hb (fun j hj =>val j (by omega))
  have v:=val i hi
  have bp:0 < b^i:=Nat.pow_pos hb
  rw [eq,split,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt low,zero_add,split]
  simp only [word,Finset.range_one,Finset.sum_singleton,Nat.add_zero,pow_zero,Nat.mul_one,pow_one,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v]
noncomputable def ZT (w i x:ℕ):=(x >>> (w*i)) % (2^w)
noncomputable def Kp (w n:ℕ) (f:ℕ → ℕ) (val:∀ i < n,f i < 2^w) {i:ℕ} (hi:i < n) :
    ZT w i (word (2^w) n f) = f i:=by
  rw [ZT,Nat.shiftRight_eq_div_pow,pow_mul]
  exact zmK _ _ _ (Nat.two_pow_pos _) val hi
noncomputable def zfu {w k s i x mask:ℕ} (hs:k+s ≤ w)
    (hm:ZT w i mask = 2^k - 1) :
    ZT w i ((x >>> s) &&& mask) = ((ZT w i x) >>> s) % (2^k):=by
  apply Nat.eq_of_testBit_eq
  intro j
  have bit:=congrArg (fun z:ℕ =>z.testBit j) hm
  simp only [ZT,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at bit
  simp only [ZT,Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases hj:j < k
  · have jw:j < w:=by omega
    have jsw:s+j < w:=by omega
    simp [hj,jw,jsw] at bit ⊢
    rw [bit]
    simp [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  · by_cases jw:j < w
    · simp [hj,jw] at bit ⊢
      simp [bit]
    · simp [hj,jw]
noncomputable def zl7 (w n x s:ℕ) (f:ℕ → ℕ) :
    word (2^w) n f*x+word (2^w) n (fun _ =>s) =
      word (2^w) n (fun i =>x*f i+s):=by
  simp only [word,Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring
noncomputable def zs0 {w n k shift x i:ℕ} (f:ℕ → ℕ) (hi:i < n) (layout:k+shift ≤ w)
    (cap:∀ r < n,x*f r+(2^shift - 1) < 2^w)
    (small:(x*f i+(2^shift - 1))/2^shift < 2^k) (_hk:0 < k) :
    ZT w i (((word (2^w) n f*x+word (2^w) n (fun _ =>2^shift - 1)) >>> shift) &&&
      word (2^w) n (fun _ =>2^k - 1)) = (x*f i+(2^shift - 1))/2^shift:=by
  have lm:∀ r < n,2^k - 1 < 2^w:=by
    intro _ _
    have h:=Nat.pow_le_pow_right (by decide:0 < 2) (by omega:k ≤ w)
    have pos:=Nat.two_pow_pos k
    omega
  rw [zfu layout (Kp _ _ _ lm hi),zl7,Kp _ _ _ cap hi,
    Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt small]
noncomputable def Z2 (b n:ℕ) (f g:ℕ → ℕ) :
    word b n f+word b n g = word b n (fun i =>f i+g i):=by
  simp [word,Finset.sum_add_distrib,add_mul]
noncomputable def J4 (b n:ℕ) (f g:ℕ → ℕ) (hle:∀ i < n,g i ≤ f i) :
    word b n f - word b n g = word b n (fun i =>f i - g i):=by
  apply Nat.sub_eq_of_eq_add
  rw [Z2]
  exact Finset.sum_congr rfl fun i hi =>by simp only [Nat.sub_add_cancel (hle i (mem_range.mp hi))]
noncomputable def ZQ (b n a:ℕ) (f:ℕ → ℕ) :
    word b n f*a = word b n (fun i =>f i*a):=by
  simp only [word,Finset.sum_mul,mul_right_comm (f _) _ a]
noncomputable def zgd (b n a:ℕ) (f:ℕ → ℕ) :
    a*word b n f = word b n (fun i =>a*f i):=by
  rw [Nat.mul_comm,ZQ]
  apply Finset.sum_congr rfl; intro i _; ring
noncomputable def zlW {w n x:ℕ} {f:ℕ → ℕ} (hw:0 < w)
    (whole:x < (2^w)^n) (fit:∀ i < n,f i < 2^w)
    (he:∀ i < n,ZT w i x = f i):x = word (2^w) n f:=by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases live:j/w < n
  · have bit:=congrArg (fun z:ℕ =>z.testBit (j % w))
      ((he _ live).trans (Kp w n f fit live).symm)
    have hb:j % w < w:=Nat.mod_lt _ hw
    simpa only [ZT,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hb,decide_true,Bool.true_and,
      Nat.div_add_mod] using bit
  · have order:n ≤ j/w:=Nat.le_of_not_lt live
    have jb:w*n ≤ j:=Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le hw).mp order
    have cap:(2^w)^n ≤ 2^j:=by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) jb
    rw [Nat.testBit_lt_two_pow (whole.trans_le cap),
        Nat.testBit_lt_two_pow ((QD (2^w) n f (Nat.two_pow_pos w) fit).trans_le cap)]
noncomputable def QI {w n:ℕ} (hw:0 < w) (f:ℕ → ℕ) (fit:∀ i < n,f i < 2^w) (j:ℕ) :
    (word (2^w) n f).testBit j = (decide (j/w < n) && (f (j/w)).testBit (j % w)):=by
  by_cases live:j/w < n
  · have atLane:=congrArg (fun x:ℕ =>x.testBit (j % w)) (Kp w n f fit live)
    simpa only [ZT,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.mod_lt _ hw,
      decide_true,Bool.true_and,live,Nat.div_add_mod] using atLane
  · have le:w*n ≤ j:=Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le hw).mp (by omega)
    have upper:(2^w)^n ≤ 2^j:=by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) le
    simp [live,Nat.testBit_lt_two_pow ((QD _ n f (Nat.two_pow_pos w) fit).trans_le upper)]
noncomputable def zb {α:Type} (n:ℕ) (f:ℕ → α):α :=
  if Nat.beq n 0 then f 0 else f n
noncomputable def bindN_eq {α:Type} (n:ℕ) (f:ℕ → α):zb n f = f n:=by
  unfold zb; split_ifs with h
  · rw [Nat.eq_of_beq_eq_true h]
  · rfl
noncomputable def zm (w n:ℕ):ℕ :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w n)) 1) (Nat.sub (Nat.shiftLeft 1 w) 1)
noncomputable def zcs (w n:ℕ) (hw:0 < w) :
    word (2^w) n (fun _ =>1)*(2^w - 1) = (2^w)^n - 1:=by
  induction n with
  | zero =>simp [word]
  | succ n ih =>
    change (∑ i ∈ range (n+1),1*(2^w)^i)*(2^w - 1) = _
    rw [sum_range_succ,Nat.add_mul,one_mul]
    change word (2^w) n (fun _ =>1)*(2^w - 1)+_ = _
    rw [ih,pow_succ,Nat.mul_sub,Nat.mul_one]
    have h1:1 ≤ (2^w)^n:=Nat.one_le_pow _ _ (Nat.two_pow_pos w)
    have hm:(2^w)^n ≤ (2^w)^n*2^w:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos w)
    omega
noncomputable def QG (w n:ℕ) (hw:0 < w):zm w n = word (2^w) n (fun _ =>1):=by
  unfold zm
  change ((1 <<< (w*n)) - 1)/((1 <<< w) - 1) = _
  rw [Nat.one_shiftLeft,Nat.one_shiftLeft,pow_mul,← zcs w n hw,
    Nat.mul_div_cancel _ (by have:=Nat.one_lt_two_pow hw.ne'; omega)]
noncomputable def zw9 (b n:ℕ) (hb:1 ≤ b) (f:ℕ → ℕ) :
    word b n f ≡ ∑ j ∈ range n,f j [MOD b - 1]:=by
  have hm:b ≡ 1 [MOD b - 1]:=Nat.modEq_sub hb
  induction n with
  | zero =>simp [word]; rfl
  | succ n ih =>
    simp only [word,sum_range_succ] at ih ⊢
    have e:=(hm.pow n).mul_left (f n)
    simpa only [one_pow,mul_one] using ih.add e
noncomputable def zxb (b n:ℕ) (hb:1 ≤ b) (f:ℕ → ℕ) :
    word b n (fun i =>∑ j ∈ range (i+1),f j)*(b - 1)+word b n f =
      b^n*(∑ j ∈ range n,f j):=by
  induction n with
  | zero =>simp [word]
  | succ n ih =>
    have hb':b = (b - 1)+1:=by omega
    unfold word at ih ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    dsimp only
    rw [sum_range_succ,Nat.add_mul,pow_succ]
    calc
      _ = ((∑ i ∈ range n,(∑ j ∈ range (i+1),f j)*b^i)*(b - 1) +
            ∑ i ∈ range n,f i*b^i) +
          (∑ j ∈ range n,f j+f n)*b^n*(b - 1)+f n*b^n:=by ring
      _ = b^n*(∑ j ∈ range n,f j)+(∑ j ∈ range n,f j+f n)*b^n*(b - 1)+f n*b^n:=by rw [ih]
      _ = b^n*(∑ j ∈ range n,f j+f n)*((b - 1)+1):=by ring
      _ = b^n*b*(∑ j ∈ range n,f j+f n):=by rw [← hb']; ring
noncomputable def prefixW (w n x:ℕ):ℕ :=
  let m1:=Nat.sub (Nat.shiftLeft 1 w) 1
  Nat.div (Nat.sub (Nat.shiftLeft (Nat.mod x m1) (Nat.mul w n)) x) m1
noncomputable def zaZ {w n:ℕ} (hw:0 < w) (f:ℕ → ℕ) (small:∑ j ∈ range n,f j < 2^w - 1) :
    prefixW w n (word (2^w) n f) = word (2^w) n (fun i =>∑ j ∈ range (i+1),f j):=by
  have hb:1 ≤ 2^w:=Nat.one_le_two_pow
  have hb1:0 < 2^w - 1:=by have:=Nat.one_lt_two_pow hw.ne'; omega
  have Ye:=zw9 (2^w) n hb f
  change _ % _ = _ % _ at Ye
  rw [Nat.mod_eq_of_lt small] at Ye
  unfold prefixW
  change (((word (2^w) n f % ((1 <<< w) - 1)) <<< (w*n)) - word (2^w) n f)/((1 <<< w) - 1) = _
  rw [Nat.one_shiftLeft,Ye,Nat.shiftLeft_eq,pow_mul,Nat.mul_comm (∑ j ∈ range n,f j),
    ← zxb (2^w) n hb f,Nat.add_sub_cancel,Nat.mul_div_cancel _ hb1]
noncomputable def Zq (topMask A B:ℕ):Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add B topMask) A) topMask) topMask
noncomputable def KZ {w n:ℕ} (hw:0 < w) {f g:ℕ → ℕ}
    (hf:∀ i < n,f i < 2^(w - 1)) (hg:∀ i < n,g i < 2^(w - 1))
    (hok:Zq (zm w n*2^(w - 1)) (word (2^w) n f) (word (2^w) n g) = true) :
    ∀ i < n,f i ≤ g i:=by
  have hw2:2^(w - 1)+2^(w - 1) = 2^w:=by
    have:w = (w - 1)+1:=by omega
    conv_rhs =>rw [this,pow_succ]
    omega
  have htop:zm w n*2^(w - 1) = word (2^w) n (fun _ =>2^(w - 1)):=by
    rw [QG w n hw,ZQ]; simp only [one_mul]
  have htop_fit:∀ i < n,2^(w - 1) < 2^w:=fun _ _ =>by
    have:=Nat.two_pow_pos (w - 1); omega
  have hdiff_le:∀ i < n,f i ≤ g i+2^(w - 1):=fun i hi =>by
    have:=hf i hi; omega
  have hdiff_fit:∀ i < n,g i+2^(w - 1) - f i < 2^w:=fun i hi =>by
    have:=hg i hi; omega
  have heq:((word (2^w) n g+zm w n*2^(w - 1)) - word (2^w) n f) &&&
      (zm w n*2^(w - 1)) = zm w n*2^(w - 1):=Nat.eq_of_beq_eq_true hok
  rw [htop,Z2,J4 _ _ _ _ hdiff_le] at heq
  intro i hi
  have hbit:=congrArg (fun z:ℕ =>z.testBit (w*i+(w - 1))) heq
  have YW:(w*i+(w - 1))/w = i:=by
    rw [Nat.mul_add_div hw,Nat.div_eq_of_lt (by omega:w - 1 < w),Nat.add_zero]
  have Ye:(w*i+(w - 1)) % w = w - 1:=by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega:w - 1 < w)]
  rw [Nat.testBit_and,QI hw _ hdiff_fit,QI hw _ htop_fit,YW,Ye] at hbit
  simp only [hi,decide_true,Bool.true_and,Nat.testBit_two_pow_self,Bool.and_true] at hbit
  by_contra! hlt
  have hfi:=hf i hi
  have Fd:g i+2^(w - 1) - f i < 2^(w - 1):=by omega
  have zp8:=Nat.testBit_lt_two_pow Fd
  rw [zp8] at hbit
  exact Bool.false_ne_true hbit
end Words
end
section
namespace Seeds
open Edges
noncomputable def zq9:Array (ℕ × ℕ):=#[
  (5192296858534827628530496329220096,5192296858534827628530496329220096),
  (5219410618798091512995232568411620,5219410618798091512995232568412132),
  (5246665964955930230257629356902564,5246665964955930230257629356903594),
  (5274063636358597965331035941569175,5274063636358597965331035941570728),
  (5301604376217176989281733082084507,5301604376217176989281733082086590),
  (5329288931623738595707525374438428,5329288931623738595707525374441051),
  (5357118053571609316019386775741583,5357118053571609316019386775744739),
  (5385092496975742963283676005383449,5385092496975742963283676005387155),
  (5413213020693199057253228422802382,5413213020693199057253228422806637),
  (5441480387543728186101411943433342,5441480387543728186101411943438175),
  (5469895364330464863274084833847211,5469895364330464863274084833852597),
  (5498458721860728440790391515426392,5498458721860728440790391515432347),
  (5527171234966932643254557904871061,5527171234966932643254557904877575),
  (5556033682527604289787379844111023,5556033682527604289787379844118131),
  (5585046847488511774048016751836080,5585046847488511774048016751843768),
  (5614211516883903875494088111168982,5614211516883903875494088111177264),
  (5643528481857859478021003559964532,5643528481857859478021003559973405),
  (5672998537685748775130019360494580,5672998537685748775130019360504072),
  (5702622483795806543798786506519280,5702622483795806543798786506529410),
  (5732401123790818072268220716804274,5732401123790818072268220716815013),
  (5762335265469918330015464532209669,5762335265469918330015464532221018),
  (5792425720850504971254609576459649,5792425720850504971254609576471627),
  (5822673306190265766394786089303844,5822673306190265766394786089316457),
  (5853078842009321058989290860935758,5853078842009321058989290860948967),
  (5883643153112481848829697891553556,5883643153112481848829697891567425),
  (5914367068611624104975463112812187,5914367068611624104975463112826735),
  (5945251421948179915662480423721274,5945251421948179915662480423736487),
  (5976297050915746085203456641501094,5976297050915746085203456641516978),
  (6007504797682810791178933724114936,6007504797682810791178933724131476),
  (6038875508815598918420384210410150,6038875508815598918420384210427441),
  (6070410035301036689506127122368602,6070410035301036689506127122386513),
  (6102109232569836214726943911676083,6102109232569836214726943911694795),
  (6133973960519700587731305195640073,6133973960519700587731305195659362),
  (6166005083538650156330137259665201,6166005083538650156330137259685236),
  (6198203470528470601228151310244283,6198203470528470601228151310265026),
  (6230569994928283458753017411986700,6230569994928283458753017412008171),
  (6263105534738239726975178568607663,6263105534738239726975178568629915),
  (6295810972543337197949958613045568,6295810972543337197949958613068472),
  (6328687195537362162169911028473464,6328687195537362162169911028497177),
  (6361735095546956134689175575469571,6361735095546956134689175575493955),
  (6394955569055808255773047171859891,6394955569055808255773047171885082),
  (6428349517228974022335108859650122,6428349517228974022335108859676222),
  (6461917845937321009851230377254035,6461917845937321009851230377280761),
  (6495661465782102247884578797038950,6495661465782102247884578797066444),
  (6529581292119657915818621335709973,6529581292119657915818621335738262),
  (6563678245086246028876016733796151,6563678245086246028876016733825250),
  (6597953249623002788000384956603022,6597953249623002788000384956632803),
  (6632407235501033270695310311642569,6632407235501033270695310311673260),
  (6667041137346633143450665821636601,6667041137346633143450665821668033),
  (6701855894666642079940542750761001,6701855894666642079940542750793236),
  (6736852451873929572749824968899728,6736852451873929572749824968932871),
  (6772031758313013829977860271589687,6772031758313013829977860271623650),
  (6807394768285814451677847275758782,6807394768285814451677847275793621),
  (6842942441077539584719575015403295,6842942441077539584719575015439067),
  (6878675740982708258311121310714944,6878675740982708258311121310751510),
  (6914595637331308606082134336580090,6914595637331308606082134336617678),
  (6950703104515092684317489046286700,6950703104515092684317489046324974),
  (6986999122014008599635526207600522,6986999122014008599635526207639681),
  (7023484674422770663129847297158417,7023484674422770663129847297198638),
  (7060160751477568291737854416404466,7060160751477568291737854416445539),
  (7097028348082914381362992306537430,7097028348082914381362992306579311),
  (7134088464338633880061071550242658,7134088464338633880061071550285450),
  (7171342105566993293404230786373861,7171342105566993293404230786417844),
  (7208790282339971857959134398311598,7208790282339971857959134398356233),
  (7246434010506675122659004374302343,7246434010506675122659004374347919),
  (7284274311220891681712155126949498,7284274311220891681712155126996241),
  (7322312210968793806572942791933140,7322312210968793806572942791980725),
  (7360548741596782728404561242929849,7360548741596782728404561242978382),
  (7398984940339479326387021650593247,7398984940339479326387021650642771),
  (7437621849847860981168047321284589,7437621849847860981168047321335259),
  (7476460518217545356719607774855013,7476460518217545356719607774906543),
  (7515501999017221877848513117682697,7515501999017221877848513117735300),
  (7554747351317231674615999856557838,7554747351317231674615999856611521),
  (7594197639718296768948671064721040,7594197639718296768948671064775559),
  (7633853934380399282771616504616974,7633853934380399282771616504672518),
  (7673717311051811451064141754720755,7673717311051811451064141754777527),
  (7713788851098277227329389975230297,7713788851098277227329389975288104),
  (7754069641532346273081356651457723,7754069641532346273081356651516626),
  (7794560775042861127086488025577571,7794560775042861127086488025637324),
  (7835263350024598354252330100772369,7835263350024598354252330100833407),
  (7876178470608064478232669796145635,7876178470608064478232669796207688),
  (7917307246689447506017396353946801,7917307246689447506017396354009843),
  (7958650793960724856996023352346680,7958650793960724856996023352411307),
  (8000210233939928513226564151545025,8000210233939928513226564151610641),
  (8041986694001568211906361390791193,8041986694001568211906361390857716),
  (8083981307407213505328649952134061,8083981307407213505328649952201748),
  (8126195213336235517918198910847348,8126195213336235517918198910916140),
  (8168629556916709234271448307307940,8168629556916709234271448307377927),
  (8211285489256477156481248615681516,8211285489256477156481248615752667),
  (8254164167474375173403742680081767,8254164167474375173403742680154064),
  (8297266754731621488925220384574479,8297266754731621488925220384648049),
  (8340594420263369460710044785199609,8340594420263369460710044785274408),
  (8384148339410425205357114849393105,8384148339410425205357114849468793),
  (8427929693651130830361914936243671,8427929693651130830361914936320667),
  (8471939670633414157774125955641018,8471939670633414157774125955719426),
  (8516179464207005808957159644115572,8516179464207005808957159644195247),
  (8560650274455824524395948105172456,8560650274455824524395948105253176),
  (8605353307730531597062998837014243,8605353307730531597062998837096402),
  (8650289776681255302440234708851957,8650289776681255302440234708935172),
  (8695460900290486212905603192580348,8695460900290486212905603192665084),
  (8740867903906144288828984704285726,8740867903906144288828984704371731),
  (8786512019274818643381681906789356,8786512019274818643381681906876652),
  (8832394484575180882747856674734679,8832394484575180882747856674823272),
  (8878516544451572928134826191705962,8878516544451572928134826191795919),
  (8924879450047770230712262062199606,8924879450047770230712262062290959),
  (8971484459040921295368184774774139,8971484459040921295368184774866813),
  (9018332835675664433952339411566376,9018332835675664433952339411660665),
  (9065425850798422673485206902617457,9065425850798422673485206902713385),
  (9112764781891877749643678787949018,9112764781891877749643678788045903),
  (9160350913109624120692433473558611,9160350913109624120692433473656817),
  (9208185535311003941913430131806413,9208185535311003941913430131906526),
  (9256269946096123945494815172463322,9256269946096123945494815172564841),
  (9304605449841055175775048760087756,9304605449841055175775048760190229),
  (9353193357733216534698339033961217,9353193357733216534698339034065162),
  (9402034987806943097323654055025207,9402034987806943097323654055130597),
  (9451131664979240162241801319354997,9451131664979240162241801319461895),
  (9500484721085724006793457905011138,9500484721085724006793457905119951),
  (9550095494916750322045737634268875,9550095494916750322045737634379290),
  (9599965332253731307576032425262007,9599965332253731307576032425373705),
  (9650095585905642411229601382770126,9650095585905642411229601382883277),
  (9700487615745719704161841964836490,9700487615745719704161841964950980),
  (9751142788748348886647502313030594,9751142788748348886647502313146610),
  (9802062479026146925337422830936217,9802062479026146925337422831053809),
  (9853248067867237327868869351648283,9853248067867237327868869351767674),
  (9904700943772720065988281501487076,9904700943772720065988281501608572),
  (9956422502494337163625450633947584,9956422502494337163625450634070407),
  (10008414147072334971665905210058280,10008414147072334971665905210182220),
  (10060677287873524156503761721336227,10060677287873524156503761721461818)]
noncomputable def mid (i:ℕ):ℕ × ℕ:=zq9.getD i (0,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zq8:(List.range 128).all (fun i =>mid i == VM (256*i)) = true:=by decide +kernel
noncomputable def zra {i:ℕ} (hi:i < 128):Uw (256*i) (mid i):=by
  have eq:=beq_iff_eq.mp (List.all_eq_true.mp zq8 i (List.mem_range.mpr hi))
  rw [show mid i = VM (256*i) from eq]
  exact atIndex_covers _
noncomputable def zqN:Array (ℕ × ℕ):=#[
  (5192296858534827628530496329220096,5192296858534827628530496329220096),
  (10113213342629538434820640923873276,10113213342629538434820640924000490),
  (19697849891887897064499471167840507,19697849891887897064499471168336066),
  (38366172770015223685215414679542107,38366172770015223685215414680989163),
  (74727100729143618622084803143992163,74727100729143618622084803147752137),
  (145548517879474715014672439139645832,145548517879474715014672439148819607),
  (283489802898908027530451498757919351,283489802898908027530451498779304108),
  (552162739398083694771150622381289146,552162739398083694771150622429937742),
  (1075466163727649433253562623420134590,1075466163727649433253562623528361052),
  (2094722057094824287850412376805294147,2094722057094824287850412377043451814),
  (4079961457151665553252143112492689648,4079961457151665553252143113007001289),
  (7946679816285337285640253930978015464,7946679816285337285640253932079749769),
  (15478018791541069126799483552848155093,15478018791541069126799483555183291436),
  (30147064088368497124303875275141571262,30147064088368497124303875280078848565),
  (58718462962772270555200286834111591408,58718462962772270555200286844458435115),
  (114367949150999749354241781395330077927,114367949150999749354241781416927376039),
  (222758347767012426591603414933237242932,222758347767012426591603414978070541596),
  (433874016874905943630133977487601706779,433874016874905943630133977580532358377),
  (845071192196385178627687687073378900061,845071192196385178627687687265538220580),
  (1645973928155557960915309266997020124483,1645973928155557960915309267391740415248),
  (3205919450557063618350695257828077682613,3205919450557063618350695258636341050220),
  (6244278446729295614739189079636993929996,6244278446729295614739189081289875588956),
  (12162193692518665453947040900835731265562,12162193692518665453947040904208084581634),
  (23688718668819070091291527907781984937203,23688718668819070091291527914625220824785),
  (46139323740226309072671943345715813372963,46139323740226309072671943359637700037959),
  (89867131480080930274872288350897185753448,89867131480080930274872288379192881427094),
  (175037271155689903728681217672390713313190,175037271155689903728681217729723496600004),
  (340926051483254949076559218898857814380868,340926051483254949076559219014847166360928),
  (664033275956294629713541917036112483272012,664033275956294629713541917270132523167233),
  (1293360215973128466718281644053670316033488,1293360215973128466718281644527700160439839),
  (2519121719996689833644492994573636223325915,2519121719996689833644492995525060519574339),
  (4906579127597758334326789635929911354318416,4906579127597758334326789637855882786623843),
  (9556711191950507880028295773625181637554486,9556711191950507880028295777472030848004213),
  (18613931709090210756241471179094674808068649,18613931709090210756241471186836488606428413),
  (36254988427662045291410614010565182511114257,36254988427662045291410614026095956732295551),
  (70615075118600704207484440720150672946952288,70615075118600704207484440751299862074226706),
  (137539385620131643595227697791201922456798257,137539385620131643595227697853751622717372989),
  (267890143358076380862089984916500703879924484,267890143358076380862089985041248258905466278),
  (521778751481542542356426613664222166147026241,521778751481542542356426613914477236384479679),
  (1016286236159608293150588765292303932647827760,1016286236159608293150588765790921751491011378),
  (1979455297623400502347782071644488351283834813,1979455297623400502347782072642592782514383867),
  (3855452465927111970675483665202768497557667758,3855452465927111970675483667206468518053418901),
  (7509396011554428776408824871256658197075390284,7509396011554428776408824875232183325640749282)]
noncomputable def zdI (i:ℕ):ℕ × ℕ:=zqN.getD i (0,0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zqM:(List.range 43).all (fun i =>zdI i == VM (32768*i)) = true:=by decide +kernel
noncomputable def zqO {i:ℕ} (hi:i < 43):Uw (32768*i) (zdI i):=by
  have eq:=beq_iff_eq.mp (List.all_eq_true.mp zqM i (List.mem_range.mpr hi))
  rw [show zdI i = VM (32768*i) from eq]
  exact atIndex_covers _
noncomputable def seed (b:ℕ):ℕ × ℕ:=if b < 5504 then mul (zdI (b/128)) (mid (b % 128)) else VM (256*b)
noncomputable def seed_covers (b:ℕ):Uw (256*b) (seed b):=by
  rw [seed]
  split_ifs with h
  · have l:=zqO (i:=b/128) (by omega)
    have r:=zra (i:=b % 128) (Nat.mod_lt _ (by decide))
    have e:=zdT l r
    rwa [show 32768*(b/128)+256*(b % 128) = 256*b by omega] at e
  · exact atIndex_covers _
end Seeds
end
section
namespace Tiles
open Words Edges Finset
abbrev tileSize:ℕ:=256
noncomputable def rep:ℕ:=(2^(288*tileSize) - 1)/(2^288 - 1)
noncomputable def roundInput:=(2^224 - 1)*rep
noncomputable def outputMask:=(2^48 - 1)*rep
noncomputable def packed (w x:ℕ):=(((w*x+roundInput) >>> 224) &&& outputMask)
noncomputable def lower:ℕ:=0x10154e22c15c3af768c739f09c9b70000000000000000000000000000000000000000000101538b112245bcef84b401e0a15000000000000000000000000000000000000000000001015233f7f83fde156f6f32c6bb9e000000000000000000000000000000000000000000010150dce097afb0f473b6d96999c900000000000000000000000000000000000000000001014f85cb0092d39be5dfa08762e200000000000000000000000000000000000000000001014e2eb732e6e41e477cf9985d5b00000000000000000000000000000000000000000001014cd7a52ea98091475ce07e0e4400000000000000000000000000000000000000000001014b8094f3d8470dc1839f37fe4900000000000000000000000000000000000000000001014a29868270d5afbf27919e2463000000000000000000000000000000000000000000010148d279da70ca9676ace920f6320000000000000000000000000000000000000000000101477b6efbd5c3e44ba1708f1e100000000000000000000000000000000000000000000101462465e69d5fbeceb84fe0d6ad000000000000000000000000000000000000000000010144cd5e9ac53c4ebdc5d008ec500000000000000000000000000000000000000000000101437659184af7c003bb1ecb63a90000000000000000000000000000000000000000000101421f555f2c3041b8a21299c621000000000000000000000000000000000000000000010140c8536f6684062198ee7513b600000000000000000000000000000000000000000001013f715348f79142b0ce25d55a3f00000000000000000000000000000000000000000001013e1a54ebdcf630057c2096f26100000000000000000000000000000000000000000001013cc35858145109ebe4feed617700000000000000000000000000000000000000000001013b6c5d8d9b400f5d4e5d5be14d00000000000000000000000000000000000000000001013a15648c6f61827ffd18b38d08000000000000000000000000000000000000000000010138be6d548e53a8a731121733640000000000000000000000000000000000000000000101376777e5f5b4ca5320f304ce40000000000000000000000000000000000000000000010136108440a3233330f5f1649f73000000000000000000000000000000000000000000010134b99264943d321ac7939df2e100000000000000000000000000000000000000000001013362a251c6a119179774b185a50000000000000000000000000000000000000000000101320bb40837ed3d5b4d085992b0000000000000000000000000000000000000000000010130b4c787e5bff746b15f2f844500000000000000000000000000000000000000000001012f5ddcd0cdb7a2676aead74abd00000000000000000000000000000000000000000001012e06f3e2ed729d77f94230585a00000000000000000000000000000000000000000001012cb00cbe428f4a5fb0e58c422400000000000000000000000000000000000000000001012b592762caac0e32b702eb05da00000000000000000000000000000000000000000001012a0243d083675131fd3a3cf4e0000000000000000000000000000000000000000000010128ab62076a5f7ecb3d61aa440d0000000000000000000000000000000000000000000101275482077d330598f549e040aa000000000000000000000000000000000000000000010125fda3d0b98057626282642a1b000000000000000000000000000000000000000000010124a6c7631ce5e91b7e1debb0870000000000000000000000000000000000000000000101234fecbea50232e4f876bb1862000000000000000000000000000000000000000000010121f913e34f73b00c34f30902ba000000000000000000000000000000000000000000010120a23cd119d8df0b45c967da5b00000000000000000000000000000000000000000001011f4b678801d04188e7c534e5bb00000000000000000000000000000000000000000001011df4940804f85c587e0b0cfd9000000000000000000000000000000000000000000001011c9dc25120efb77a0ddd46e83f00000000000000000000000000000000000000000001011b46f2635354de1a3a607359d7000000000000000000000000000000000000000000010119f0243e99c65e92405fe298c30000000000000000000000000000000000000000000101189957e2f1e2ca67f2122fc719000000000000000000000000000000000000000000010117428d505948b64db2ddd1d083000000000000000000000000000000000000000000010115ebc486cd96ba22731db1fcb500000000000000000000000000000000000000000001011494fd864c6b70f1abe5c826640000000000000000000000000000000000000000000101133e384ed36578f35ac7bc96e7000000000000000000000000000000000000000000010111e774e06023738bfd978f860500000000000000000000000000000000000000000001011090b33af044054c8e30463e7f00000000000000000000000000000000000000000001010f39f35e8165d5f27e389de6e100000000000000000000000000000000000000000001010de3354b11279067b2e7c3eec300000000000000000000000000000000000000000001010c8c79009d27e2c280ca14205300000000000000000000000000000000000000000001010b35be7f23057e45a785dc564d000000000000000000000000000000000000000000010109df05c6a05f17604da025d630000000000000000000000000000000000000000000010108884ed712d365adfc41844ea60000000000000000000000000000000000000000000101073199b0780123f69afaea7a65000000000000000000000000000000000000000000010105dae652cd87102e6b8a8467010000000000000000000000000000000000000000000101048434be1103eb7605a09760150000000000000000000000000000000000000000000101032d84f240167a1a52a4677e8d000000000000000000000000000000000000000000010101d6d6ef585d8394897922dc02000000000000000000000000000000000000000000010100802ab55777d28a2a42d26a3e0000000000000000000000000000000000000000000100ff2980443b0434ccfa2b506eb30000000000000000000000000000000000000000000100fdd2d79c00a17b5aff2744a2650000000000000000000000000000000000000000000100fc7c30bca5ee7a5e7bbb25f5070000000000000000000000000000000000000000000100fb258ba6288a092deac041f4de0000000000000000000000000000000000000000000100f9cee8588613024bfb29c9da320000000000000000000000000000000000000000000100f87846d3bc2843678bc9e536ba0000000000000000000000000000000000000000000100f721a717c868ad5ba716ca48f60000000000000000000000000000000000000000000100f5cb0924a873242f7eefdbf3570000000000000000000000000000000000000000000100f4746cfa59e68f166862cd57440000000000000000000000000000000000000000000100f31dd298da61d86fd770cb13e60000000000000000000000000000000000000000000100f1c73a002783edc75ad3aa28c30000000000000000000000000000000000000000000100f070a3303eebbfd497c31c7c0e0000000000000000000000000000000000000000000100ef1a0e291e38427b45b9eb04aa0000000000000000000000000000000000000000000100edc37aeac3086ccb2a3b3597ee0000000000000000000000000000000000000000000100ec6ce9752afb39001497b85af70000000000000000000000000000000000000000000100eb1659c853afa481d9b316d7a80000000000000000000000000000000000000000000100e9bfcbe43ac4afe44fc92cb5410000000000000000000000000000000000000000000100e8693fc8ddd95ee74a3364149b0000000000000000000000000000000000000000000100e712b5763a8cb876952e118fb10000000000000000000000000000000000000000000100e5bc2cec4e7dc6a9f19dd5dceb0000000000000000000000000000000000000000000100e465a62b174b96c510d50515c60000000000000000000000000000000000000000000100e30f213292953937905913a0f00000000000000000000000000000000000000000000100e1b89e02bdf9c19cf5a808bfd00000000000000000000000000000000000000000000100e0621c9b971846bca9fdf6bf770000000000000000000000000000000000000000000100df0b9cfd1b8fe289f61a78cce90000000000000000000000000000000000000000000100ddb51f2748ffb223fe06366ca80000000000000000000000000000000000000000000100dc5ea31a1d06d5d5bcd86c95bd0000000000000000000000000000000000000000000100db0828d595447116007c7c6fd40000000000000000000000000000000000000000000100d9b1b059af57aa8765777fb4ab0000000000000000000000000000000000000000000100d85b39a668dfabf852ade2b4b90000000000000000000000000000000000000000000100d704c4bbbf7ba262f52903feff0000000000000000000000000000000000000000000100d5ae5199b0cabded3bdcd9ac050000000000000000000000000000000000000000000100d457e0403a6c31e8d36d9c4be90000000000000000000000000000000000000000000100d30170af59ff34d321f57777b00000000000000000000000000000000000000000000100d1ab02e70d23005542ca40055e0000000000000000000000000000000000000000000100d05496e75176d14402432fdf5d0000000000000000000000000000000000000000000100cefe2cb02499e79fd97ea77eca0000000000000000000000000000000000000000000100cda7c441842b8694ea27f508b50000000000000000000000000000000000000000000100cc515d9b6dcaf47afa3d210e620000000000000000000000000000000000000000000100cafaf8bddf177ad56fd4c0f0700000000000000000000000000000000000000000000100c9a495a8d5b066534ce3cee4dd0000000000000000000000000000000000000000000100c84e345c4f3506cf2b03879ff80000000000000000000000000000000000000000000100c6f7d4d84944af4f37374da00e0000000000000000000000000000000000000000000100c5a1771cc17eb6052db2921bfc0000000000000000000000000000000000000000000100c44b1b29b582744e559ec394770000000000000000000000000000000000000000000100c2f4c0ff22ef46b37ce14208200000000000000000000000000000000000000000000100c19e689d07648ce8f3e158ca3e0000000000000000000000000000000000000000000100c04812036081a9ce894e3dfc350000000000000000000000000000000000000000000100bef1bd322be6036f85e517a9a60000000000000000000000000000000000000000000100bd9b6a2967310302a83706870a0000000000000000000000000000000000000000000100bc4518e9100214ea206f3653320000000000000000000000000000000000000000000100baeec97123f8a8b38c18f3db0a0000000000000000000000000000000000000000000100b9987bc1a0b43117f1e5c8a0110000000000000000000000000000000000000000000100b8422fda83d423fbbd739c21440000000000000000000000000000000000000000000100b6ebe5bbcaf7fa6ebb12dac6890000000000000000000000000000000000000000000100b5959d6573bf30ac138ca26e8f0000000000000000000000000000000000000000000100b43f56d77bc9461a47e8f49f0f0000000000000000000000000000000000000000000100b2e91211e0b5bd4b2d34ee577b0000000000000000000000000000000000000000000100b192cf14a0241bfbe8490586090000000000000000000000000000000000000000000100b03c8ddfb7b3eb14e98f4c1f0d0000000000000000000000000000000000000000000100aee64e732504b6a9e8c9b8d6a20000000000000000000000000000000000000000000100ad9010cee5b60df9e0d8757ca40000000000000000000000000000000000000000000100ac39d4f2f767836f0b8032fad30000000000000000000000000000000000000000000100aae39adf57b8ac9edd3082f53f0000000000000000000000000000000000000000000100a98d62940449224a00ca370cdf0000000000000000000000000000000000000000000100a8372c10fab8805c5365c5c44d0000000000000000000000000000000000000000000100a6e0f75638a665ece019b506a10000000000000000000000000000000000000000000100a58ac463bbb2753ddbc10a506c0000000000000000000000000000000000000000000100a4349339817c53bca0c1c07abe0000000000000000000000000000000000000000000100a2de63d787a3aa01aad34328350000000000000000000000000000000000000000000100a188363dcbc823d092c4efd4160000000000000000000000000000000000000000000100a0320a6c4b8970180a449c835c00000000000000000000000000000000000000000001009edbe063048740f1d7a52417af00000000000000000000000000000000000000000001009d85b821f4614ba2d1a4f8447000000000000000000000000000000000000000000001009c2f91a918b7489adb34b9256300000000000000000000000000000000000000000001009ad96cf86f28f374df3dd2777a000000000000000000000000000000000000000000010099834a0ff5560af6cc691e73550000000000000000000000000000000000000000000100982d28efa8de511190e58e4987000000000000000000000000000000000000000000010096d7099787618ae1162ed840c200000000000000000000000000000000000000000001009580ec078e7f80ac3cd42b75a30000000000000000000000000000000000000000000100942ad03fbbd7fde4d83ee93c45000000000000000000000000000000000000000000010092d4b6400d0ad127aa796423740000000000000000000000000000000000000000000100917e9e087fb7cc3c5ff5a499a6000000000000000000000000000000000000000000010090288799117ec4158b5433337700000000000000000000000000000000000000000001008ed272f1bfff90d0a12ae893ca00000000000000000000000000000000000000000001008d7c601288da0db5f3cbc2f57a00000000000000000000000000000000000000000001008c264efb69ae1938af0bc1569e00000000000000000000000000000000000000000001008ad03fac601b94f6d409c445400000000000000000000000000000000000000000000100897a322569c265b934f5744d980000000000000000000000000000000000000000000100882426668442737370d62e09c6000000000000000000000000000000000000000000010086ce1c6fad3ba943ef51f3d2d7000000000000000000000000000000000000000000010085781440e24df573dc74651355000000000000000000000000000000000000000000010084220dda211949772475bb3b1f000000000000000000000000000000000000000000010082cc093b673d99ec6f81cc548e000000000000000000000000000000000000000000010081760664b25ade9d1d7f133b090000000000000000000000000000000000000000000100802005560011127d41d5bd72bf00000000000000000000000000000000000000000001007eca060f4e0033ab9f36bea1a500000000000000000000000000000000000000000001007d74089099c84371a362e9a9db00000000000000000000000000000000000000000001007c1e0cd9e109464362f20f64dc00000000000000000000000000000000000000000001007ac812eb216343bf951a23003e000000000000000000000000000000000000000000010079721ac4587646af8f7663fb5e0000000000000000000000000000000000000000000100781c246583e25d0741ce8dc62e000000000000000000000000000000000000000000010076c62fcea14797e531de0d011b000000000000000000000000000000000000000000010075703cffae460b92771b3a5dfc0000000000000000000000000000000000000000000100741a4bf8a87dcf82b67e9b21f7000000000000000000000000000000000000000000010072c45cb98d8efe541e4a2748810000000000000000000000000000000000000000000100716e6f425b19b5cf61d09547280000000000000000000000000000000000000000000100701883930ebe16e7b53cab726b00000000000000000000000000000000000000000001006ec299aba61c45bac95897036d00000000000000000000000000000000000000000001006d6cb18c1ed46990c75548be7900000000000000000000000000000000000000000001006c16cb347686acdc4c91d73a7600000000000000000000000000000000000000000001006ac0e6a4aad33d3a6662e6c9100000000000000000000000000000000000000000000100696b03dcb95a4b728dda16ffb40000000000000000000000000000000000000000000100681522dc9fbc0b76a38d75e154000000000000000000000000000000000000000000010066bf43a45b98b462eb5ef8a8c9000000000000000000000000000000000000000000010065696633ea90807e0843fa33fe000000000000000000000000000000000000000000010064138a8b4a43ad38f80cbf0fbe000000000000000000000000000000000000000000010062bdb0aa78527b2f0f2bff242100000000000000000000000000000000000000000001006167d891725d2e25f47e75018d00000000000000000000000000000000000000000001006012024036040d0d9d1272ce5700000000000000000000000000000000000000000001005ebc2db6c0e7620047ef7cd4e600000000000000000000000000000000000000000001005d665af510a77a4279dde9b25100000000000000000000000000000000000000000001005c1089fb22e4a642f92e88259700000000000000000000000000000000000000000001005ababac8f53f399ac9824a7f2700000000000000000000000000000000000000000001005964ed5e85578b0d2791f7b0f00000000000000000000000000000000000000000000100580f21bbd0cdf48784f5e1fec6000000000000000000000000000000000000000000010056b957e0d542d32183eda34f2e000000000000000000000000000000000000000000010055638fcd9056871cf327df1c7e0000000000000000000000000000000000000000000100540dc981ffa973e5c98a0a064b000000000000000000000000000000000000000000010052b804fe20dc001221f8370320000000000000000000000000000000000000000000010051624241f18e9562371cea32730000000000000000000000000000000000000000000100500c814d6f61a0c05f30f14ed500000000000000000000000000000000000000000001004eb6c22097f5924107c341c04f00000000000000000000000000000000000000000001004d6104bb68eadd22b180dc4ef600000000000000000000000000000000000000000001004c0b491ddfe1f7cdebfcb6758700000000000000000000000000000000000000000001004ab58f47fa7b5bd55177a954320000000000000000000000000000000000000000000100495fd739b65785f582a866437b0000000000000000000000000000000000000000000100480a20f31116f6152283710710000000000000000000000000000000000000000000010046b46c74085a2f44d2031fa0c00000000000000000000000000000000000000000000100455eb9bc99c1b7bf2bef9fc3530000000000000000000000000000000000000000000100440908ccc2ee18e8c0a701e56b000000000000000000000000000000000000000000010042b359a4817fdf5011e549f44c0000000000000000000000000000000000000000000100415dac43d3179aad8e8c85a6850000000000000000000000000000000000000000000100400800aab555dde38e6ce86e7800000000000000000000000000000000000000000001003eb256d925db3efe4e0ced0cc200000000000000000000000000000000000000000001003d5caecf22485733ea717cc27b00000000000000000000000000000000000000000001003c07088ca83dc2e45ce61c231100000000000000000000000000000000000000000001003ab16411b55c219976c51d86190000000000000000000000000000000000000000000100395bc15e47441606dd3fd918bc0000000000000000000000000000000000000000000100380620725b96460a0526ea8ee1000000000000000000000000000000000000000000010036b0814deff35aaa2eb27473f50000000000000000000000000000000000000000000100355ae3f101fc0018614a691b5c00000000000000000000000000000000000000000001003405485b8f50e5af674ed93085000000000000000000000000000000000000000000010032afae8d9592bdf3c9e047e6890000000000000000000000000000000000000000000100315a168712623e93cca804c74d0000000000000000000000000000000000000000000100300480480360206769a08b224000000000000000000000000000000000000000000001002eaeebd0662d1f704cdde71a8000000000000000000000000000000000000000000001002d5959203869fad9d05620547c00000000000000000000000000000000000000000001002c03c83777b774f8f7a9aa430d00000000000000000000000000000000000000000001002aae391621b6534c6bebda13e700000000000000000000000000000000000000000001002958abbc34075e7c776b623b72000000000000000000000000000000000000000000010028032029ac4b625b017ad39ff8000000000000000000000000000000000000000000010026ad965e88232de38a39246421000000000000000000000000000000000000000000010025580e5ac52f933b265a3c50c000000000000000000000000000000000000000000001002402881e611167b07aef86ddd3000000000000000000000000000000000000000000010022ad03a9596983bbb9308adac70000000000000000000000000000000000000000000100215780fbabd8c2fe9a4387b5ed000000000000000000000000000000000000000000010020020015560004445b0618631900000000000000000000000000000000000000000001001eac80f655802981b7d5dbe15b00000000000000000000000000000000000000000001001d57039ea7fa17d4e859235fea00000000000000000000000000000000000000000001001c01880e4b0eb7859b47a6020400000000000000000000000000000000000000000001001aac0e453c5ef404f2333a41f7000000000000000000000000000000000000000000010019569643798bbbed7d5094f31c0000000000000000000000000000000000000000000100180120090036010337400de2dc000000000000000000000000000000000000000000010016abab95cdfeb83380d66a18a40000000000000000000000000000000000000000000100155638e9e086d9951ce5abb4c600000000000000000000000000000000000000000001001400c805356f60682c05e76e4a000000000000000000000000000000000000000000010012ab58e7ca594b16285e1faf9600000000000000000000000000000000000000000001001155eb919ce59b31e16d2551f2000000000000000000000000000000000000000000010010008002aab5557777d27df7db00000000000000000000000000000000000000000001000eab163af16981cc591750061f00000000000000000000000000000000000000000001000d55ae3a6ea32b3f3b77543bc200000000000000000000000000000000000000000001000c0048012003600819a9cce88d00000000000000000000000000000000000000000001000aaae38f032b31882eaa82c2600000000000000000000000000000000000000000000100095580e415bbb449f182c759260000000000000000000000000000000000000000000100080020005556000111127d2970000000000000000000000000000000000000000000010006aac0e3bf9b2f8a6fd9254da900000000000000000000000000000000000000000001000555638e522c60ec1fbef2cde70000000000000000000000000000000000000000000100040008000aaab5555ddde38e3b000000000000000000000000000000000000000000010002aaae38e6b7511e8e4adedb94000000000000000000000000000000000000000000010001555638e3f35bc937ded9971a000000000000000000000000000000000000000000010000000000000000000000000000
noncomputable def upper:ℕ:=0x10154e22c15c3af768c739f09cbb50000000000000000000000000000000000000000000101538b112245bcef84b401e0a34c00000000000000000000000000000000000000000001015233f7f83fde156f6f32c6bd98000000000000000000000000000000000000000000010150dce097afb0f473b6d9699bc100000000000000000000000000000000000000000001014f85cb0092d39be5dfa08764da00000000000000000000000000000000000000000001014e2eb732e6e41e477cf9985f5100000000000000000000000000000000000000000001014cd7a52ea98091475ce07e103900000000000000000000000000000000000000000001014b8094f3d8470dc1839f38003c00000000000000000000000000000000000000000001014a29868270d5afbf27919e2652000000000000000000000000000000000000000000010148d279da70ca9676ace920f81f0000000000000000000000000000000000000000000101477b6efbd5c3e44ba1708f1ffa0000000000000000000000000000000000000000000101462465e69d5fbeceb84fe0d895000000000000000000000000000000000000000000010144cd5e9ac53c4ebdc5d008ee360000000000000000000000000000000000000000000101437659184af7c003bb1ecb658d0000000000000000000000000000000000000000000101421f555f2c3041b8a21299c803000000000000000000000000000000000000000000010140c8536f6684062198ee75159600000000000000000000000000000000000000000001013f715348f79142b0ce25d55c1e00000000000000000000000000000000000000000001013e1a54ebdcf630057c2096f43e00000000000000000000000000000000000000000001013cc35858145109ebe4feed635200000000000000000000000000000000000000000001013b6c5d8d9b400f5d4e5d5be32600000000000000000000000000000000000000000001013a15648c6f61827ffd18b38ee0000000000000000000000000000000000000000000010138be6d548e53a8a7311217353a0000000000000000000000000000000000000000000101376777e5f5b4ca5320f304d014000000000000000000000000000000000000000000010136108440a3233330f5f164a145000000000000000000000000000000000000000000010134b99264943d321ac7939df4af00000000000000000000000000000000000000000001013362a251c6a119179774b187710000000000000000000000000000000000000000000101320bb40837ed3d5b4d0859947a000000000000000000000000000000000000000000010130b4c787e5bff746b15f2f860d00000000000000000000000000000000000000000001012f5ddcd0cdb7a2676aead74c8300000000000000000000000000000000000000000001012e06f3e2ed729d77f942305a1e00000000000000000000000000000000000000000001012cb00cbe428f4a5fb0e58c43e600000000000000000000000000000000000000000001012b592762caac0e32b702eb079a00000000000000000000000000000000000000000001012a0243d083675131fd3a3cf6a0000000000000000000000000000000000000000000010128ab62076a5f7ecb3d61aa45cb0000000000000000000000000000000000000000000101275482077d330598f549e04266000000000000000000000000000000000000000000010125fda3d0b98057626282642bd5000000000000000000000000000000000000000000010124a6c7631ce5e91b7e1debb23d0000000000000000000000000000000000000000000101234fecbea50232e4f876bb1a16000000000000000000000000000000000000000000010121f913e34f73b00c34f309046c000000000000000000000000000000000000000000010120a23cd119d8df0b45c967dc0b00000000000000000000000000000000000000000001011f4b678801d04188e7c534e76b00000000000000000000000000000000000000000001011df4940804f85c587e0b0cff3e00000000000000000000000000000000000000000001011c9dc25120efb77a0ddd46e9ea00000000000000000000000000000000000000000001011b46f2635354de1a3a60735b80000000000000000000000000000000000000000000010119f0243e99c65e92405fe29a690000000000000000000000000000000000000000000101189957e2f1e2ca67f2122fc8bd000000000000000000000000000000000000000000010117428d505948b64db2ddd1d225000000000000000000000000000000000000000000010115ebc486cd96ba22731db1fe5500000000000000000000000000000000000000000001011494fd864c6b70f1abe5c828020000000000000000000000000000000000000000000101133e384ed36578f35ac7bc9883000000000000000000000000000000000000000000010111e774e06023738bfd978f879f00000000000000000000000000000000000000000001011090b33af044054c8e3046401700000000000000000000000000000000000000000001010f39f35e8165d5f27e389de87700000000000000000000000000000000000000000001010de3354b11279067b2e7c3f05700000000000000000000000000000000000000000001010c8c79009d27e2c280ca1421e500000000000000000000000000000000000000000001010b35be7f23057e45a785dc57dd000000000000000000000000000000000000000000010109df05c6a05f17604da025d7be000000000000000000000000000000000000000000010108884ed712d365adfc418450320000000000000000000000000000000000000000000101073199b0780123f69afaea7bee000000000000000000000000000000000000000000010105dae652cd87102e6b8a8468880000000000000000000000000000000000000000000101048434be1103eb7605a097619b0000000000000000000000000000000000000000000101032d84f240167a1a52a4678011000000000000000000000000000000000000000000010101d6d6ef585d8394897922dd83000000000000000000000000000000000000000000010100802ab55777d28a2a42d26bbd0000000000000000000000000000000000000000000100ff2980443b0434ccfa2b5070310000000000000000000000000000000000000000000100fdd2d79c00a17b5aff2744a3e10000000000000000000000000000000000000000000100fc7c30bca5ee7a5e7bbb25f6810000000000000000000000000000000000000000000100fb258ba6288a092deac041f6560000000000000000000000000000000000000000000100f9cee8588613024bfb29c9dba70000000000000000000000000000000000000000000100f87846d3bc2843678bc9e5382d0000000000000000000000000000000000000000000100f721a717c868ad5ba716ca4a670000000000000000000000000000000000000000000100f5cb0924a873242f7eefdbf4c60000000000000000000000000000000000000000000100f4746cfa59e68f166862cd58b20000000000000000000000000000000000000000000100f31dd298da61d86fd770cb15520000000000000000000000000000000000000000000100f1c73a002783edc75ad3aa2a2d0000000000000000000000000000000000000000000100f070a3303eebbfd497c31c7d760000000000000000000000000000000000000000000100ef1a0e291e38427b45b9eb06100000000000000000000000000000000000000000000100edc37aeac3086ccb2a3b3599520000000000000000000000000000000000000000000100ec6ce9752afb39001497b85c590000000000000000000000000000000000000000000100eb1659c853afa481d9b316d9080000000000000000000000000000000000000000000100e9bfcbe43ac4afe44fc92cb69f0000000000000000000000000000000000000000000100e8693fc8ddd95ee74a336415f70000000000000000000000000000000000000000000100e712b5763a8cb876952e11910b0000000000000000000000000000000000000000000100e5bc2cec4e7dc6a9f19dd5de430000000000000000000000000000000000000000000100e465a62b174b96c510d505171c0000000000000000000000000000000000000000000100e30f213292953937905913a2440000000000000000000000000000000000000000000100e1b89e02bdf9c19cf5a808c1220000000000000000000000000000000000000000000100e0621c9b971846bca9fdf6c0c70000000000000000000000000000000000000000000100df0b9cfd1b8fe289f61a78ce380000000000000000000000000000000000000000000100ddb51f2748ffb223fe06366df50000000000000000000000000000000000000000000100dc5ea31a1d06d5d5bcd86c97090000000000000000000000000000000000000000000100db0828d595447116007c7c711e0000000000000000000000000000000000000000000100d9b1b059af57aa8765777fb5f00000000000000000000000000000000000000000000100d85b39a668dfabf852ade2b5fc0000000000000000000000000000000000000000000100d704c4bbbf7ba262f5290400400000000000000000000000000000000000000000000100d5ae5199b0cabded3bdcd9ad440000000000000000000000000000000000000000000100d457e0403a6c31e8d36d9c4d270000000000000000000000000000000000000000000100d30170af59ff34d321f57778ec0000000000000000000000000000000000000000000100d1ab02e70d23005542ca4006970000000000000000000000000000000000000000000100d05496e75176d14402432fe0940000000000000000000000000000000000000000000100cefe2cb02499e79fd97ea780000000000000000000000000000000000000000000000100cda7c441842b8694ea27f509e90000000000000000000000000000000000000000000100cc515d9b6dcaf47afa3d210f940000000000000000000000000000000000000000000100cafaf8bddf177ad56fd4c0f1a00000000000000000000000000000000000000000000100c9a495a8d5b066534ce3cee60b0000000000000000000000000000000000000000000100c84e345c4f3506cf2b0387a1240000000000000000000000000000000000000000000100c6f7d4d84944af4f37374da1370000000000000000000000000000000000000000000100c5a1771cc17eb6052db2921d230000000000000000000000000000000000000000000100c44b1b29b582744e559ec3959c0000000000000000000000000000000000000000000100c2f4c0ff22ef46b37ce14209430000000000000000000000000000000000000000000100c19e689d07648ce8f3e158cb600000000000000000000000000000000000000000000100c04812036081a9ce894e3dfd550000000000000000000000000000000000000000000100bef1bd322be6036f85e517aac40000000000000000000000000000000000000000000100bd9b6a2967310302a8370688260000000000000000000000000000000000000000000100bc4518e9100214ea206f36544b0000000000000000000000000000000000000000000100baeec97123f8a8b38c18f3dc210000000000000000000000000000000000000000000100b9987bc1a0b43117f1e5c8a1270000000000000000000000000000000000000000000100b8422fda83d423fbbd739c22580000000000000000000000000000000000000000000100b6ebe5bbcaf7fa6ebb12dac79a0000000000000000000000000000000000000000000100b5959d6573bf30ac138ca26f9e0000000000000000000000000000000000000000000100b43f56d77bc9461a47e8f4a01c0000000000000000000000000000000000000000000100b2e91211e0b5bd4b2d34ee58860000000000000000000000000000000000000000000100b192cf14a0241bfbe8490587120000000000000000000000000000000000000000000100b03c8ddfb7b3eb14e98f4c20140000000000000000000000000000000000000000000100aee64e732504b6a9e8c9b8d7a80000000000000000000000000000000000000000000100ad9010cee5b60df9e0d8757da80000000000000000000000000000000000000000000100ac39d4f2f767836f0b8032fbd40000000000000000000000000000000000000000000100aae39adf57b8ac9edd3082f63e0000000000000000000000000000000000000000000100a98d62940449224a00ca370ddc0000000000000000000000000000000000000000000100a8372c10fab8805c5365c5c5480000000000000000000000000000000000000000000100a6e0f75638a665ece019b5079b0000000000000000000000000000000000000000000100a58ac463bbb2753ddbc10a51640000000000000000000000000000000000000000000100a4349339817c53bca0c1c07bb30000000000000000000000000000000000000000000100a2de63d787a3aa01aad34329280000000000000000000000000000000000000000000100a188363dcbc823d092c4efd5070000000000000000000000000000000000000000000100a0320a6c4b8970180a449c844b00000000000000000000000000000000000000000001009edbe063048740f1d7a524189c00000000000000000000000000000000000000000001009d85b821f4614ba2d1a4f8455b00000000000000000000000000000000000000000001009c2f91a918b7489adb34b9264d00000000000000000000000000000000000000000001009ad96cf86f28f374df3dd27862000000000000000000000000000000000000000000010099834a0ff5560af6cc691e743a0000000000000000000000000000000000000000000100982d28efa8de511190e58e4a6a000000000000000000000000000000000000000000010096d7099787618ae1162ed841a300000000000000000000000000000000000000000001009580ec078e7f80ac3cd42b76820000000000000000000000000000000000000000000100942ad03fbbd7fde4d83ee93d23000000000000000000000000000000000000000000010092d4b6400d0ad127aa796424500000000000000000000000000000000000000000000100917e9e087fb7cc3c5ff5a49a7f000000000000000000000000000000000000000000010090288799117ec4158b5433344e00000000000000000000000000000000000000000001008ed272f1bfff90d0a12ae894a000000000000000000000000000000000000000000001008d7c601288da0db5f3cbc2f64e00000000000000000000000000000000000000000001008c264efb69ae1938af0bc1576f00000000000000000000000000000000000000000001008ad03fac601b94f6d409c4460f0000000000000000000000000000000000000000000100897a322569c265b934f5744e650000000000000000000000000000000000000000000100882426668442737370d62e0a91000000000000000000000000000000000000000000010086ce1c6fad3ba943ef51f3d3a0000000000000000000000000000000000000000000010085781440e24df573dc7465141c000000000000000000000000000000000000000000010084220dda211949772475bb3be4000000000000000000000000000000000000000000010082cc093b673d99ec6f81cc5551000000000000000000000000000000000000000000010081760664b25ade9d1d7f133bca0000000000000000000000000000000000000000000100802005560011127d41d5bd737e00000000000000000000000000000000000000000001007eca060f4e0033ab9f36bea26200000000000000000000000000000000000000000001007d74089099c84371a362e9aa9600000000000000000000000000000000000000000001007c1e0cd9e109464362f20f659500000000000000000000000000000000000000000001007ac812eb216343bf951a2300f5000000000000000000000000000000000000000000010079721ac4587646af8f7663fc130000000000000000000000000000000000000000000100781c246583e25d0741ce8dc6e1000000000000000000000000000000000000000000010076c62fcea14797e531de0d01cc000000000000000000000000000000000000000000010075703cffae460b92771b3a5eab0000000000000000000000000000000000000000000100741a4bf8a87dcf82b67e9b22a4000000000000000000000000000000000000000000010072c45cb98d8efe541e4a27492c0000000000000000000000000000000000000000000100716e6f425b19b5cf61d09547d10000000000000000000000000000000000000000000100701883930ebe16e7b53cab731200000000000000000000000000000000000000000001006ec299aba61c45bac95897041300000000000000000000000000000000000000000001006d6cb18c1ed46990c75548bf1d00000000000000000000000000000000000000000001006c16cb347686acdc4c91d73b1700000000000000000000000000000000000000000001006ac0e6a4aad33d3a6662e6c9af0000000000000000000000000000000000000000000100696b03dcb95a4b728dda1700510000000000000000000000000000000000000000000100681522dc9fbc0b76a38d75e1ef000000000000000000000000000000000000000000010066bf43a45b98b462eb5ef8a962000000000000000000000000000000000000000000010065696633ea90807e0843fa3495000000000000000000000000000000000000000000010064138a8b4a43ad38f80cbf1053000000000000000000000000000000000000000000010062bdb0aa78527b2f0f2bff24b400000000000000000000000000000000000000000001006167d891725d2e25f47e75021e00000000000000000000000000000000000000000001006012024036040d0d9d1272cee600000000000000000000000000000000000000000001005ebc2db6c0e7620047ef7cd57300000000000000000000000000000000000000000001005d665af510a77a4279dde9b2dc00000000000000000000000000000000000000000001005c1089fb22e4a642f92e88262000000000000000000000000000000000000000000001005ababac8f53f399ac9824a7fae00000000000000000000000000000000000000000001005964ed5e85578b0d2791f7b1750000000000000000000000000000000000000000000100580f21bbd0cdf48784f5e1ff49000000000000000000000000000000000000000000010056b957e0d542d32183eda34faf000000000000000000000000000000000000000000010055638fcd9056871cf327df1cfd0000000000000000000000000000000000000000000100540dc981ffa973e5c98a0a06c8000000000000000000000000000000000000000000010052b804fe20dc001221f837039b000000000000000000000000000000000000000000010051624241f18e9562371cea32ec0000000000000000000000000000000000000000000100500c814d6f61a0c05f30f14f4c00000000000000000000000000000000000000000001004eb6c22097f5924107c341c0c400000000000000000000000000000000000000000001004d6104bb68eadd22b180dc4f6900000000000000000000000000000000000000000001004c0b491ddfe1f7cdebfcb675f800000000000000000000000000000000000000000001004ab58f47fa7b5bd55177a954a10000000000000000000000000000000000000000000100495fd739b65785f582a86643e80000000000000000000000000000000000000000000100480a20f31116f615228371077b000000000000000000000000000000000000000000010046b46c74085a2f44d2031fa1290000000000000000000000000000000000000000000100455eb9bc99c1b7bf2bef9fc3ba0000000000000000000000000000000000000000000100440908ccc2ee18e8c0a701e5d0000000000000000000000000000000000000000000010042b359a4817fdf5011e549f4af0000000000000000000000000000000000000000000100415dac43d3179aad8e8c85a6e60000000000000000000000000000000000000000000100400800aab555dde38e6ce86ed700000000000000000000000000000000000000000001003eb256d925db3efe4e0ced0d1f00000000000000000000000000000000000000000001003d5caecf22485733ea717cc2d600000000000000000000000000000000000000000001003c07088ca83dc2e45ce61c236a00000000000000000000000000000000000000000001003ab16411b55c219976c51d86700000000000000000000000000000000000000000000100395bc15e47441606dd3fd919110000000000000000000000000000000000000000000100380620725b96460a0526ea8f34000000000000000000000000000000000000000000010036b0814deff35aaa2eb27474460000000000000000000000000000000000000000000100355ae3f101fc0018614a691bab00000000000000000000000000000000000000000001003405485b8f50e5af674ed930d2000000000000000000000000000000000000000000010032afae8d9592bdf3c9e047e6d40000000000000000000000000000000000000000000100315a168712623e93cca804c7960000000000000000000000000000000000000000000100300480480360206769a08b228700000000000000000000000000000000000000000001002eaeebd0662d1f704cdde71ac500000000000000000000000000000000000000000001002d5959203869fad9d0562054bf00000000000000000000000000000000000000000001002c03c83777b774f8f7a9aa434e00000000000000000000000000000000000000000001002aae391621b6534c6bebda142600000000000000000000000000000000000000000001002958abbc34075e7c776b623baf000000000000000000000000000000000000000000010028032029ac4b625b017ad3a033000000000000000000000000000000000000000000010026ad965e88232de38a3924645a000000000000000000000000000000000000000000010025580e5ac52f933b265a3c50f700000000000000000000000000000000000000000001002402881e611167b07aef86de08000000000000000000000000000000000000000000010022ad03a9596983bbb9308adafa0000000000000000000000000000000000000000000100215780fbabd8c2fe9a4387b61e000000000000000000000000000000000000000000010020020015560004445b0618634800000000000000000000000000000000000000000001001eac80f655802981b7d5dbe18800000000000000000000000000000000000000000001001d57039ea7fa17d4e85923601500000000000000000000000000000000000000000001001c01880e4b0eb7859b47a6022d00000000000000000000000000000000000000000001001aac0e453c5ef404f2333a421e000000000000000000000000000000000000000000010019569643798bbbed7d5094f3410000000000000000000000000000000000000000000100180120090036010337400de2ff000000000000000000000000000000000000000000010016abab95cdfeb83380d66a18c50000000000000000000000000000000000000000000100155638e9e086d9951ce5abb4e500000000000000000000000000000000000000000001001400c805356f60682c05e76e67000000000000000000000000000000000000000000010012ab58e7ca594b16285e1fafb100000000000000000000000000000000000000000001001155eb919ce59b31e16d25520b000000000000000000000000000000000000000000010010008002aab5557777d27df7f200000000000000000000000000000000000000000001000eab163af16981cc591750063400000000000000000000000000000000000000000001000d55ae3a6ea32b3f3b77543bd500000000000000000000000000000000000000000001000c0048012003600819a9cce89e00000000000000000000000000000000000000000001000aaae38f032b31882eaa82c26f0000000000000000000000000000000000000000000100095580e415bbb449f182c759330000000000000000000000000000000000000000000100080020005556000111127d297b000000000000000000000000000000000000000000010006aac0e3bf9b2f8a6fd9254db200000000000000000000000000000000000000000001000555638e522c60ec1fbef2cdee0000000000000000000000000000000000000000000100040008000aaab5555ddde38e40000000000000000000000000000000000000000000010002aaae38e6b7511e8e4adedb97000000000000000000000000000000000000000000010001555638e3f35bc937ded9971b000000000000000000000000000000000000000000010000000000000000000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def lower_spec:lower = word (2^288) tileSize (fun i =>(VM i).1):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zwv:upper = word (2^288) tileSize (fun i =>(VM i).2):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zmj:roundInput = word (2^288) tileSize (fun _ =>2^224 - 1):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zq5:outputMask = word (2^288) tileSize (fun _ =>2^48 - 1):=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zt2:(List.range tileSize).all (fun i =>decide ((VM i).2 ≤ 2^113)) =
    true:=by decide +kernel
noncomputable def micro_upper {i:ℕ} (hi:i < tileSize):(VM i).2 ≤ 2^113 :=
  of_decide_eq_true (List.all_eq_true.mp zt2 i (List.mem_range.mpr hi))
noncomputable def ordered {j:ℕ} {p:ℕ × ℕ} (h:Uw j p):p.1 ≤ p.2:=by
  exact_mod_cast h.1.trans h.2
noncomputable def ceilProd (x y:ℕ):=(x*y+(2^224 - 1))/2^224
noncomputable def packed_at {i x w:ℕ} (f:ℕ → ℕ) (hw:w = word (2^288) tileSize f)
    (hx:x ≤ 2^153) (hf:∀ i < tileSize,f i ≤ 2^113) (hi:i < tileSize) :
    ZT 288 i (packed w x) = ceilProd x (f i):=by
  have limit (k:ℕ) (hk:k < tileSize):x*f k+(2^224 - 1) ≤ (2^153)*(2^113)+(2^224 - 1) :=
    Nat.add_le_add_right (Nat.mul_le_mul hx (hf k hk)) _
  rw [packed,hw,zmj,zq5]
  apply zs0 _ hi (by decide)
  · intro k hk
    exact (limit k hk).trans_lt (by decide)
  · exact (Nat.div_le_div_right (limit i hi)).trans_lt (by decide)
  · decide
noncomputable def Kd (b:ℕ):=Seeds.seed b
noncomputable def passes (b:ℕ):Bool :=
  let p:=Kd b
  decide (p.2 ≤ 2^153) && (packed lower p.1 == packed upper p.2)
noncomputable def edge (j:ℕ):=ceilProd (Kd (j/tileSize)).1 (VM (j % tileSize)).1
noncomputable def zq7 {b i:ℕ} (h:passes b = true) (hi:i < tileSize) :
    ceilProd (Kd b).1 (VM i).1 = ceilProd (Kd b).2 (VM i).2:=by
  change (decide ((Kd b).2 ≤ 2^153) && (packed lower (Kd b).1 == packed upper (Kd b).2)) = true at h
  obtain ⟨Vs,hval⟩:=Bool.and_eq_true_iff.mp h
  have cap:=of_decide_eq_true Vs
  have low:=packed_at (fun k =>(VM k).1) lower_spec ((ordered (Seeds.seed_covers b)).trans cap)
    (fun k hk =>(ordered (atIndex_covers k)).trans (micro_upper hk)) hi
  have high:=packed_at (fun k =>(VM k).2) zwv cap (fun k hk =>micro_upper hk) hi
  exact low.symm.trans ((congrArg (ZT 288 i) (beq_iff_eq.mp hval)).trans high)
noncomputable def zgz (x y n:ℕ):ceilProd x y ≤ n ↔ x*y ≤ n*2^224:=by
  dsimp only [ceilProd]
  norm_num1
  omega
noncomputable def le_index {n j:ℕ} (h:passes (j/tileSize) = true) (hn:0 < n) :
    edge j ≤ n ↔ j ≤ YP n:=by
  let b:=j/tileSize
  let i:=j % tileSize
  let p:=Kd b
  let r:=VM i
  have close:ceilProd p.1 r.1 = ceilProd p.2 r.2:=zq7 h (Nat.mod_lt _ (by decide))
  have left:=Seeds.seed_covers b
  have right:=atIndex_covers i
  have hl:(p.1:ℝ)*r.1 ≤ (scale*Real.exp (((tileSize*b:ℕ):ℝ)/49152)) *
      (scale*Real.exp ((i:ℝ)/49152)) :=
    mul_le_mul left.1 right.1 (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  have hu:(scale*Real.exp (((tileSize*b:ℕ):ℝ)/49152))*(scale*Real.exp ((i:ℝ)/49152)) ≤ (p.2:ℝ)*r.2 :=
    mul_le_mul left.2 right.2 (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have step:(scale*Real.exp (((tileSize*b:ℕ):ℝ)/49152))*(scale*Real.exp ((i:ℝ)/49152)) =
      (2:ℝ)^224*Real.exp ((j:ℝ)/49152):=by
    have eq:tileSize*b+i = j:=Nat.div_add_mod j tileSize
    have es:(((tileSize*b:ℕ):ℝ)/49152)+(i:ℝ)/49152 = (j:ℝ)/49152:=by
      rw [← add_div,← Nat.cast_add,eq]
    rw [show (scale*Real.exp (((tileSize*b:ℕ):ℝ)/49152))*(scale*Real.exp ((i:ℝ)/49152)) =
      ((scale:ℝ)*scale)*(Real.exp (((tileSize*b:ℕ):ℝ)/49152)*Real.exp ((i:ℝ)/49152)) by ring,
      ← Real.exp_add,es]
    norm_num
  rw [step] at hl hu
  have Qo:(0:ℝ) < n:=by exact_mod_cast hn
  have nn:0 ≤ 49152*Real.log (n:ℝ):=mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  rw [YP,Nat.le_floor_iff nn,mul_comm (49152:ℝ),← div_le_iff₀ (by norm_num:(0:ℝ) < 49152),
    Real.le_log_iff_exp_le Qo]
  change ceilProd p.1 r.1 ≤ n ↔ Real.exp ((j:ℝ)/49152) ≤ n
  constructor
  · intro a
    have v:=(zgz _ _ _).mp (close ▸ a)
    have z:(p.2:ℝ)*r.2 ≤ (n:ℝ)*2^224:=by exact_mod_cast v
    apply (le_of_mul_le_mul_left · (by norm_num:(0:ℝ) < 2^224))
    simpa only [mul_comm ((2:ℝ)^224) (n:ℝ)] using hu.trans z
  · intro a
    apply (zgz _ _ _).mpr
    have z:=hl.trans (mul_le_mul_of_nonneg_left a (by norm_num:(0:ℝ) ≤ 2^224))
    exact_mod_cast (by simpa only [mul_comm ((2:ℝ)^224) (n:ℝ)] using z:(p.1:ℝ)*r.1 ≤ (n:ℝ)*2^224)
noncomputable def edge_log_tight {j:ℕ} (h:passes (j/tileSize) = true) (hbig:7000000000 ≤ edge j) :
    (j:ℝ)/49152 ≤ Real.log (edge j:ℝ) ∧ Real.log (edge j:ℝ) ≤ (j:ℝ)/49152+1/(4294967296:ℝ):=by
  have Qo:0 < edge j:=by omega
  have hpos1:0 < edge j - 1:=by omega
  have hjle:j ≤ YP (edge j):=(le_index h Qo).mp le_rfl
  have hlo:(j:ℝ)/49152 ≤ Real.log (edge j:ℝ):=by
    have h1:=(IT Qo).1
    have h2:(j:ℝ) ≤ (YP (edge j):ℝ):=by exact_mod_cast hjle
    linarith only [h1,h2]
  have hnot:¬ j ≤ YP (edge j - 1):=by
    intro hle
    have:=(le_index h hpos1).mpr hle
    omega
  have hlt:YP (edge j - 1)+1 ≤ j:=by omega
  have hltR:((YP (edge j - 1):ℝ)+1) ≤ (j:ℝ):=by exact_mod_cast hlt
  have hprev:Real.log ((edge j - 1:ℕ):ℝ) < (j:ℝ)/49152:=by
    have h1:=(IT hpos1).2
    linarith only [h1,hltR]
  have hxR:(0:ℝ) < (edge j:ℝ):=by exact_mod_cast Qo
  have hx1R:(0:ℝ) < ((edge j - 1:ℕ):ℝ):=by exact_mod_cast hpos1
  have hdiff:Real.log (edge j:ℝ) - Real.log ((edge j - 1:ℕ):ℝ) ≤ 1/((edge j - 1:ℕ):ℝ):=by
    rw [← Real.log_div hxR.ne' hx1R.ne']
    have h1:=Real.log_le_sub_one_of_pos (div_pos hxR hx1R)
    have Iz:((edge j - 1:ℕ):ℝ) = (edge j:ℝ) - 1:=by
      rw [Nat.cast_sub (by omega:1 ≤ edge j),Nat.cast_one]
    have h2:(edge j:ℝ)/((edge j - 1:ℕ):ℝ) - 1 = 1/((edge j - 1:ℕ):ℝ):=by
      rw [Iz]; field_simp [show (edge j:ℝ) - 1 ≠ 0 by linarith only [hx1R,Iz]]; ring
    linarith only [h1,h2]
  have hinv:1/((edge j - 1:ℕ):ℝ) ≤ 1/(4294967296:ℝ):=by
    apply one_div_le_one_div_of_le (by norm_num)
    have:4294967296 ≤ edge j - 1:=by omega
    exact_mod_cast this
  exact ⟨hlo,by linarith only [hprev,hdiff,hinv]⟩
end Tiles
end
section
namespace TilesChecked
open Tiles Edges
noncomputable def Ze (first size:ℕ):Prop:=∀ b,first ≤ b → b < first+size → passes b = true
noncomputable def QA {f i j:ℕ} (l:Ze f i) (r:Ze (f+i) j):Ze f (i+j):=by
  intro b lo hi
  by_cases h:b < f+i
  · exact l b lo h
  · exact r b (by omega) (by omega)
noncomputable def zmi (f k:ℕ):Bool:=(List.range k).all (fun i =>passes (f+i))
noncomputable def Qz {f k:ℕ} (h:zmi f k = true):Ze f k:=by
  intro b lo hi
  change (List.range k).all (fun i =>passes (f+i)) = true at h
  have pt:=List.all_eq_true.mp h (b - f) (List.mem_range.mpr (by omega))
  exact (show f+(b - f) = b by omega) ▸ pt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zu1:PLift (Ze 0 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zu0:Ze 0 128:=zu1.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvn:PLift (Ze 128 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zu2:Ze 128 128:=zvn.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvJ:PLift (Ze 256 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvo:Ze 256 128:=zvJ.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zv5:PLift (Ze 384 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvK:Ze 384 128:=zv5.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zwd:PLift (Ze 512 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zv6:Ze 512 128:=zwd.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zwf:PLift (Ze 640 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zwe:Ze 640 128:=zwf.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zwh:PLift (Ze 768 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zwg:Ze 768 128:=zwh.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zwj:PLift (Ze 896 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zwi:Ze 896 128:=zwj.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zwl:PLift (Ze 1024 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zwk:Ze 1024 128:=zwl.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zwn:PLift (Ze 1152 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zwm:Ze 1152 128:=zwn.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zu4:PLift (Ze 1280 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zu3:Ze 1280 128:=zu4.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zu6:PLift (Ze 1408 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zu5:Ze 1408 128:=zu6.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zu8:PLift (Ze 1536 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zu7:Ze 1536 128:=zu8.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zva:PLift (Ze 1664 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zu9:Ze 1664 128:=zva.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvc:PLift (Ze 1792 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvb:Ze 1792 128:=zvc.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zve:PLift (Ze 1920 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvd:Ze 1920 128:=zve.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvg:PLift (Ze 2048 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvf:Ze 2048 128:=zvg.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvi:PLift (Ze 2176 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvh:Ze 2176 128:=zvi.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvk:PLift (Ze 2304 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvj:Ze 2304 128:=zvk.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvm:PLift (Ze 2432 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvl:Ze 2432 128:=zvm.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvq:PLift (Ze 2560 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvp:Ze 2560 128:=zvq.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvs:PLift (Ze 2688 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvr:Ze 2688 128:=zvs.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvu:PLift (Ze 2816 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvt:Ze 2816 128:=zvu.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvw:PLift (Ze 2944 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvv:Ze 2944 128:=zvw.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvy:PLift (Ze 3072 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvx:Ze 3072 128:=zvy.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvA:PLift (Ze 3200 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvz:Ze 3200 128:=zvA.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvC:PLift (Ze 3328 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvB:Ze 3328 128:=zvC.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvE:PLift (Ze 3456 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvD:Ze 3456 128:=zvE.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvG:PLift (Ze 3584 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvF:Ze 3584 128:=zvG.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvI:PLift (Ze 3712 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvH:Ze 3712 128:=zvI.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvM:PLift (Ze 3840 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvL:Ze 3840 128:=zvM.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvO:PLift (Ze 3968 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvN:Ze 3968 128:=zvO.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvQ:PLift (Ze 4096 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvP:Ze 4096 128:=zvQ.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvS:PLift (Ze 4224 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvR:Ze 4224 128:=zvS.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvU:PLift (Ze 4352 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvT:Ze 4352 128:=zvU.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvW:PLift (Ze 4480 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvV:Ze 4480 128:=zvW.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zvY:PLift (Ze 4608 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvX:Ze 4608 128:=zvY.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zv0:PLift (Ze 4736 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zvZ:Ze 4736 128:=zv0.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zv2:PLift (Ze 4864 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zv1:Ze 4864 128:=zv2.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zv4:PLift (Ze 4992 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zv3:Ze 4992 128:=zv4.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zv8:PLift (Ze 5120 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zv7:Ze 5120 128:=zv8.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zwa:PLift (Ze 5248 128):=⟨Qz (by decide +kernel)⟩
noncomputable def zv9:Ze 5248 128:=zwa.down
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def zwc:PLift (Ze 5376 9):=⟨Qz (by decide +kernel)⟩
noncomputable def zwb:Ze 5376 9:=zwc.down
noncomputable def allValid:Ze 0 5385:=by
  have h0:=zu0
  have h1:Ze 0 256:=QA h0 zu2
  have h2:Ze 0 384:=QA h1 zvo
  have h3:Ze 0 512:=QA h2 zvK
  have h4:Ze 0 640:=QA h3 zv6
  have h5:Ze 0 768:=QA h4 zwe
  have h6:Ze 0 896:=QA h5 zwg
  have h7:Ze 0 1024:=QA h6 zwi
  have h8:Ze 0 1152:=QA h7 zwk
  have h9:Ze 0 1280:=QA h8 zwm
  have h10:Ze 0 1408:=QA h9 zu3
  have h11:Ze 0 1536:=QA h10 zu5
  have h12:Ze 0 1664:=QA h11 zu7
  have h13:Ze 0 1792:=QA h12 zu9
  have h14:Ze 0 1920:=QA h13 zvb
  have h15:Ze 0 2048:=QA h14 zvd
  have h16:Ze 0 2176:=QA h15 zvf
  have h17:Ze 0 2304:=QA h16 zvh
  have h18:Ze 0 2432:=QA h17 zvj
  have h19:Ze 0 2560:=QA h18 zvl
  have h20:Ze 0 2688:=QA h19 zvp
  have h21:Ze 0 2816:=QA h20 zvr
  have h22:Ze 0 2944:=QA h21 zvt
  have h23:Ze 0 3072:=QA h22 zvv
  have h24:Ze 0 3200:=QA h23 zvx
  have h25:Ze 0 3328:=QA h24 zvz
  have h26:Ze 0 3456:=QA h25 zvB
  have h27:Ze 0 3584:=QA h26 zvD
  have h28:Ze 0 3712:=QA h27 zvF
  have h29:Ze 0 3840:=QA h28 zvH
  have h30:Ze 0 3968:=QA h29 zvL
  have h31:Ze 0 4096:=QA h30 zvN
  have h32:Ze 0 4224:=QA h31 zvP
  have h33:Ze 0 4352:=QA h32 zvR
  have h34:Ze 0 4480:=QA h33 zvT
  have h35:Ze 0 4608:=QA h34 zvV
  have h36:Ze 0 4736:=QA h35 zvX
  have h37:Ze 0 4864:=QA h36 zvZ
  have h38:Ze 0 4992:=QA h37 zv1
  have h39:Ze 0 5120:=QA h38 zv3
  have h40:Ze 0 5248:=QA h39 zv7
  have h41:Ze 0 5376:=QA h40 zv9
  have h42:Ze 0 5385:=QA h41 zwb
  exact h42
noncomputable def cutoff {j n:ℕ} (hj:j ≤ 1378559) (hn:0 < n) :
    edge j ≤ n ↔ j ≤ YP n :=
  le_index (allValid (j/tileSize) (Nat.zero_le _) (by dsimp only [tileSize]; omega)) hn
noncomputable def edge_log_ok {j:ℕ} (hj:j ≤ 1378559) (hbig:7000000000 ≤ edge j) :
    (j:ℝ)/49152 ≤ Real.log (edge j:ℝ) ∧ Real.log (edge j:ℝ) ≤ (j:ℝ)/49152+1/(4294967296:ℝ) :=
  edge_log_tight (allValid (j/tileSize) (Nat.zero_le _) (by dsimp only [tileSize]; omega)) hbig
end TilesChecked
end
section
namespace IntegerBin
open Edges Tiles
noncomputable def zcw (test:ℕ → Bool):ℕ → ℕ → ℕ
  | 0,l =>l
  | k+1,l =>
    let m:=l+2^k
    zcw test k (if test m then m else l)
noncomputable def ztS {f:ℕ → Bool} {g:ℕ} (eq:∀ j,f j = true ↔ j ≤ g) (k l:ℕ)
    (hl:l ≤ g) (hu:g < l+2^k):zcw f k l = g:=by
  induction k generalizing l with
  | zero =>simpa only [zcw] using (show l = g by simpa using (by omega:l = g))
  | succ k ih =>
    rw [zcw]
    rw [pow_succ] at hu
    split_ifs with h
    · exact ih _ ((eq _).mp h) (by omega)
    · exact ih _ hl (by have hn:=mt (eq _).mpr h; omega)
noncomputable def zf9 (n j:ℕ):Bool:=decide (j ≤ 1378559) && decide (edge j ≤ n)
noncomputable def bin (n:ℕ):=zcw (zf9 n) 21 0
set_option maxHeartbeats 1000000 in
noncomputable def zqP:1515000000000 < edge 1378559:=by decide +kernel
noncomputable def zgr {n:ℕ} (hn:0 < n) (hu:n ≤ 1515000000000):bin n = YP n:=by
  have hlast:¬ edge 1378559 ≤ n:=Nat.not_le.mpr (hu.trans_lt zqP)
  have cap:YP n < 1378559 :=
    Nat.lt_of_not_ge (mt (TilesChecked.cutoff (j:=1378559) le_rfl hn).mpr hlast)
  have fit (j:ℕ):zf9 n j = true ↔ j ≤ YP n:=by
    simp only [zf9,Bool.and_eq_true_iff,decide_eq_true_eq]
    by_cases hj:j ≤ 1378559
    · simp only [hj,true_and,TilesChecked.cutoff hj hn]
    · constructor
      · rintro ⟨h,_⟩; exact False.elim (hj h)
      · intro h; exact False.elim (hj (h.trans cap.le))
  exact ztS fit 21 0 (Nat.zero_le _) (cap.trans (by decide))
noncomputable def zgm:YP 37 = 177483:=by
  rw [← zgr (by decide) (by decide)]
  decide +kernel
noncomputable def at_top:YP 128000000 = 917546:=by
  rw [← zgr (by decide) (by decide)]
  decide +kernel
end IntegerBin
end
section
namespace LogSplit
open Finset
abbrev AF:=ArithmeticFunction ℝ
noncomputable def D (f:AF):AF:=f.pmul ArithmeticFunction.log
noncomputable def zgJ (f g:AF):D (f - g) = D f - D g:=by
  ext n; simp [D,ArithmeticFunction.pmul_apply,sub_mul]
noncomputable def zgI:D 1 = 0:=by
  ext n; by_cases hn:n = 1 <;> simp [D,ArithmeticFunction.pmul_apply,ArithmeticFunction.one_apply,hn]
noncomputable def zew (f g:AF):D (f*g) = D f*g+f*D g:=by
  ext n
  simp only [D,ArithmeticFunction.pmul_apply,ArithmeticFunction.add_apply,
    ArithmeticFunction.log_apply,ArithmeticFunction.mul_apply,Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have ha:=Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
  have hb:=Nat.right_ne_zero_of_mem_divisorsAntidiagonal hab
  have eq:=(Nat.mem_divisorsAntidiagonal.mp hab).1
  dsimp at ha hb eq ⊢
  rw [← eq,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring
noncomputable def KP (f:AF) (cut:ℕ):Prop:=∀ n < cut,f n = 0
noncomputable def E0 {f g:AF} {a b:ℕ} (hf:KP f a) (hg:KP g b) :
    KP (f*g) (a*b):=by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i,j⟩ h
  have eq:=(Nat.mem_divisorsAntidiagonal.mp h).1
  dsimp at eq ⊢
  by_cases hi:i < a
  · rw [hf i hi,zero_mul]
  · have hj:j < b:=by
      by_contra! hj
      exact (not_le.mpr hn) (eq ▸ Nat.mul_le_mul (Nat.le_of_not_gt hi) hj)
    rw [hg j hj,mul_zero]
noncomputable def zc4 (f:AF):KP f 1:=by
  intro n hn
  have:n = 0:=by omega
  simp [this]
noncomputable def zgk {f:AF} {a:ℕ} (h:KP f a):KP (D f) a:=by
  intro n hn; simp [D,ArithmeticFunction.pmul_apply,h _ hn]
noncomputable def K1 (f:AF) (B:ℕ):AF:=⟨fun n =>if n ≤ B then f n else 0,by simp⟩
noncomputable def Ew (f:AF) (B:ℕ):AF:=f - K1 f B
noncomputable def zl2 (f:AF) (B:ℕ):KP (Ew f B) (B+1):=by
  intro n hn; have h:n ≤ B:=by omega
  change f n - (if n ≤ B then f n else 0) = 0; simp [h]
noncomputable def zq2 {F U V:AF} {B:ℕ}
    (hF:F*U = 1) (hS:K1 F B*V = 1) {n:ℕ} (hn:n < (B+1)*(B+1)) :
    (D F*U) n = (D (K1 F B)*V) n+D (U*Ew F B) n:=by
  let S:=K1 F B
  let T:=Ew F B
  let Q:=U*T
  have hs:S = F - T:=by dsimp [S,T,Ew]; abel
  have diff:=zew F U
  rw [hF,zgI] at diff
  have cancel:D U*F = -(D F*U):=by linear_combination -diff
  have dQ:D Q*F = D T - (D F*U)*T:=by
    calc
      _ = (D U*F)*T+(F*U)*D T:=by dsimp [Q]; rw [zew]; ring
      _ = _:=by rw [cancel,hF]; ring
  have fact:(D F*U - D Q)*S - D S = D Q*T:=by
    rw [hs,zgJ]
    calc
      _ = (D F)*(F*U) - (D F*U)*T - D Q*F+D Q*T - D F+D T:=by ring
      _ = _:=by rw [hF,dQ]; ring
  have identity:D F*U - D Q - D S*V = D Q*T*V:=by
    calc
      _ = (D F*U - D Q)*(S*V) - D S*V:=by change _ = _*(K1 F B*V) - _; rw [hS]; ring
      _ = ((D F*U - D Q)*S - D S)*V:=by ring
      _ = _:=by rw [fact]
  have hT:KP T (B+1):=zl2 F B
  have hQ:KP Q (B+1):=by simpa using E0 (zc4 U) hT
  have JD:KP (D Q*T*V) ((B+1)*(B+1)):=by
    simpa using E0 (E0 (zgk hQ) hT) (zc4 V)
  have e:=congrArg (fun g:AF =>g n) identity
  change (D F*U) n - D Q n - (D S*V) n = (D Q*T*V) n at e
  rw [JD n hn] at e
  change (D F*U) n = (D S*V) n+D Q n
  linarith only [e]
noncomputable def VR (W:ℕ) (f:AF):AF:=⟨fun n =>if n.Coprime W then f n else 0,by simp⟩
noncomputable def zkY (W:ℕ) (f g:AF):VR W (f*g) = VR W f*VR W g:=by
  ext n
  change (if n.Coprime W then (f*g) n else 0) = _
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  by_cases hn:n.Coprime W
  · rw [if_pos hn]
    apply sum_congr rfl
    rintro ⟨a,b⟩ hab
    have e:=(Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    obtain ⟨ha,hb⟩:=Nat.coprime_mul_iff_left.mp (e.symm ▸ hn:(a*b).Coprime W)
    change f a*g b = (if a.Coprime W then f a else 0)*(if b.Coprime W then g b else 0)
    rw [if_pos ha,if_pos hb]
  · rw [if_neg hn]; symm
    apply sum_eq_zero
    rintro ⟨a,b⟩ hab
    have e:=(Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    by_cases ha:a.Coprime W
    · have hb:¬ b.Coprime W:=fun hb =>hn (e ▸ Nat.coprime_mul_iff_left.mpr ⟨ha,hb⟩)
      simp [VR,hb]
    · simp [VR,ha]
noncomputable def zsW (W:ℕ):VR W 1 = 1:=by
  ext n; by_cases hn:n = 1 <;> simp [VR,ArithmeticFunction.one_apply,hn]
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable def zsY (W:ℕ):D (VR W ζ) = VR W ArithmeticFunction.log:=by
  ext n
  change (if n.Coprime W then ((ζ n:ℕ):ℝ) else 0)*Real.log n = (if n.Coprime W then Real.log n else 0)
  rw [ArithmeticFunction.zeta_apply]
  by_cases h:n.Coprime W <;> by_cases hn:n = 0 <;> simp [h,hn]
noncomputable def zsX (W B:ℕ) (hB:1 ≤ B) :
    ∃ V:AF,K1 (VR W ζ) B*V = 1 ∧
      ∀ n < (B+1)*(B+1),VR W ArithmeticFunction.vonMangoldt n =
        (D (K1 (VR W ζ) B)*V) n+D (VR W μ*Ew (VR W ζ) B) n:=by
  have hF:VR W ζ*VR W μ = 1:=by
    rw [← zkY,ArithmeticFunction.coe_zeta_mul_coe_moebius,zsW]
  have at_one:K1 (VR W ζ) B 1 = 1:=by
    simp [K1,VR,hB,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply]
  have unit:IsUnit (K1 (VR W ζ) B):=by
    apply ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr
    rw [at_one]; exact isUnit_one
  obtain ⟨u,hu⟩:=unit
  have inv:K1 (VR W ζ) B*(↑u⁻¹:AF) = 1:=by rw [← hu,Units.mul_inv]
  refine ⟨_,inv,?_⟩
  intro n hn
  have eq:=zq2 hF inv hn
  rwa [zsY,← zkY,ArithmeticFunction.log_mul_moebius_eq_vonMangoldt] at eq
end LogSplit
end
section
namespace LogShort
open LogSplit Finset
open scoped ArithmeticFunction.zeta
noncomputable def zh:ℕ:=200560490130
abbrev zO:ℕ:=30656102400
abbrev Q6:ℕ:=128000000
noncomputable def K9 (B:ℕ):AF:=K1 (VR zh ζ) B - 1
noncomputable def zme (B:ℕ) (hB:1 ≤ B):KP (K9 B) 37:=by
  have small:∀ k:Fin 37,k.val.Coprime zh → k.val = 1:=by decide +kernel
  intro n hn
  change (if n ≤ B then (if n.Coprime zh then (ζ:AF) n else 0) else 0) - (1:AF) n = 0
  by_cases hc:n.Coprime zh
  · have eq:n = 1:=small ⟨n,hn⟩ hc
    simp [eq,hB,ArithmeticFunction.one_apply,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply]
  · have hn1:n ≠ 1:=by intro e; simp [e] at hc
    by_cases h:n ≤ B <;> simp [hc,hn1,h,ArithmeticFunction.one_apply]
noncomputable def zl3 {A:AF} (ha:KP A 37) (k:ℕ):KP (A^k) (37^k):=by
  induction k with
  | zero =>simpa only [pow_zero] using zc4 (1:AF)
  | succ k ih =>simpa only [pow_succ] using E0 ih ha
noncomputable def zrE (A:AF) (k:ℕ):D (A^(k+1)) = (k+1:ℕ) • (D A*A^k):=by
  induction k with
  | zero =>simp
  | succ k ih =>
    rw [pow_succ A (k+1),zew,ih,pow_succ A k]
    simp only [nsmul_eq_mul,Nat.cast_succ]; ring
noncomputable def zmA (A:AF) (n k:ℕ) :
    (D A*A^k) n = 1/((k:ℝ)+1)*Real.log n*(A^(k+1)) n:=by
  have h:=congrArg (fun f:AF =>f n) (zrE A k)
  have eval_smul (j:ℕ) (f:AF):(j • f) n = (j:ℝ)*f n:=by
    induction j with
    | zero =>simp
    | succ j ih =>rw [succ_nsmul,ArithmeticFunction.add_apply,ih,Nat.cast_succ]; ring
  rw [eval_smul] at h
  change (A^(k+1)) n*Real.log n = ((k+1:ℕ):ℝ)*(D A*A^k) n at h
  push_cast at h
  field_simp
  linarith only [h]
noncomputable def ztU (B:ℕ) (hB:1 ≤ B) (V:AF)
    (hV:K1 (VR zh ζ) B*V = 1) (n:ℕ) (hn:n < 37^8) :
    (D (K1 (VR zh ζ) B)*V) n =
      ∑ k ∈ range 7,(-1:ℝ)^k/((k:ℝ)+1)*Real.log n*(K9 B^(k+1)) n:=by
  let A:=K9 B
  let G:AF:=1 - A+A^2 - A^3+A^4 - A^5+A^6
  have ha:KP A 37:=zme B hB
  have hD:D A = D (K1 (VR zh ζ) B):=by
    dsimp [A,K9]; rw [zgJ,zgI,sub_zero]
  have hAV:(1+A)*V = 1:=by simpa [A,K9] using hV
  have hpoly:G*(1+A) = 1+A^7:=by dsimp [G]; ring
  have diff:D A*V - D A*G = -(D A*A^7*V):=by
    calc
      _ = D A*V - D A*G*((1+A)*V):=by rw [hAV,mul_one]
      _ = D A*(1 - G*(1+A))*V:=by ring
      _ = _:=by rw [hpoly]; ring
  have hz:KP (D A*A^7*V) (37^8):=by
    simpa only [Nat.mul_one,show 37*37^7 = (37:ℕ)^8 by decide] using
      E0 (E0 (zgk ha) (zl3 ha 7)) (zc4 V)
  have hz':=hz n (by omega)
  have IK:=congrArg (fun f:AF =>f n) diff
  change (D A*V) n - (D A*G) n = -((D A*A^7*V) n) at IK
  rw [hz',neg_zero,sub_eq_zero] at IK
  rw [← hD,IK]
  calc
    _ = ∑ k ∈ range 7,(-1:ℝ)^k*(D A*A^k) n:=by
      simp only [G,mul_add,mul_sub,mul_one,add_apply,
        sub_apply,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
        pow_zero,one_mul]
      ring
    _ = _:=by
      refine Finset.sum_congr rfl fun k _ =>?_
      rw [zmA]; dsimp [A]; ring
end LogShort
end
section
namespace WheelCert
open LogSplit LogShort Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable def short (B n:ℕ):ℝ :=
  ∑ k ∈ range 7,(-1:ℝ)^k/((k:ℝ)+1)*Real.log n*(K9 B^(k+1)) n
noncomputable def long (B:ℕ):AF:=D (VR zh μ*Ew (VR zh ζ) B)
noncomputable def mass (B q a x:ℕ) :=
  ∑ n ∈ (range (x+1)).filter (fun n =>n % q = a % q),(short B n+long B n)
noncomputable def zfC (B q a x:ℕ) (hB:1 ≤ B) (ht:x < (B+1)*(B+1)) (hx:x < 37^8) :
    mass B q a x = ∑ n ∈ (range (x+1)).filter (fun n =>n % q = a % q),
      if n.Coprime zh then ArithmeticFunction.vonMangoldt n else 0:=by
  obtain ⟨V,hV,hs⟩:=zsX zh B hB
  refine Finset.sum_congr rfl fun n hn =>?_
  have hn':n ≤ x:=by have:=mem_range.mp (mem_filter.mp hn).1; omega
  have h:=hs n (lt_of_le_of_lt hn' ht)
  rw [ztU B hB V hV n (hn'.trans_lt hx)] at h
  exact h.symm
noncomputable def zw6:zh.primeFactors.card = 11:=by decide +kernel
noncomputable def full_mass_bounds (B q a x:ℕ) (hB:1 ≤ B) (h1:1 ≤ x)
    (ht:x < (B+1)*(B+1)) (hx:x < 37^8) :
    let ψ:=∑ n ∈ (range (x+1)).filter (fun n =>n % q = a % q),ArithmeticFunction.vonMangoldt n
    mass B q a x ≤ ψ ∧ ψ ≤ mass B q a x+11*Real.log x:=by
  intro ψ
  let F:=(range (x+1)).filter (fun n =>n % q = a % q)
  let bad:=F.filter (fun n =>¬ n.Coprime zh)
  have split:ψ = mass B q a x + ∑ n ∈ bad,ArithmeticFunction.vonMangoldt n:=by
    have hbad:(∑ n ∈ bad,ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F,if ¬ n.Coprime zh then ArithmeticFunction.vonMangoldt n else 0 :=
      Finset.sum_filter _ _
    rw [zfC B q a x hB ht hx,hbad]
    change _ = (∑ n ∈ F,if n.Coprime zh then _ else _) + ∑ n ∈ F,_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ =>by by_cases h:n.Coprime zh <;> simp [h])
  have nonneg:0 ≤ ∑ n ∈ bad,ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ =>ArithmeticFunction.vonMangoldt_nonneg)
  have sub:bad ⊆ (range (x+1)).filter (fun n =>¬ n.Coprime zh):=by
    intro n hn
    obtain ⟨hf,hc⟩:=Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,hc⟩
  have sup:=Finset.sum_le_sum_of_subset_of_nonneg (f:=ArithmeticFunction.vonMangoldt) sub
    (fun _ _ _ =>ArithmeticFunction.vonMangoldt_nonneg)
  have h:=Conjectures.Goldbach.FiniteFixedNonunitMangoldt zh x (by decide) h1
  rw [zw6] at h
  push_cast at h
  exact ⟨by linarith only [split,nonneg],by linarith only [split,sup,h]⟩
end WheelCert
end
section
namespace AtomTuples
open Finset LogSplit LogShort
open scoped ArithmeticFunction.zeta
abbrev KM (B:ℕ):={a:Fin (B+1) // 1 < a.val ∧ a.val.Coprime zh}
noncomputable def value {B:ℕ} (a:KM B):ℕ:=a.val.val
noncomputable def zcH {B:ℕ} (a:KM B):0 < value a:=Nat.zero_lt_one.trans a.prop.1
abbrev zf (B k:ℕ):=Fin k → KM B
noncomputable def YQ {B k:ℕ} (t:zf B k):ℕ:=∏ i,value (t i)
noncomputable def index {B k:ℕ} (bin:ℕ → ℕ) (t:zf B k):ℕ:=∑ i,bin (value (t i))
noncomputable def zd3 {B k:ℕ} (t:zf B k):0 < YQ t :=
  Finset.prod_pos fun i _ =>zcH (t i)
noncomputable def IK (m:ℕ+):AF:=⟨fun n =>if (m:ℕ) = n then 1 else 0,by simp [m.property.ne']⟩
noncomputable def zrB (m n:ℕ+):IK (m*n) = IK m*IK n:=by
  ext x
  rw [ArithmeticFunction.mul_apply]
  change (if (m:ℕ)*n = x then (1:ℝ) else 0) =
    ∑ p ∈ x.divisorsAntidiagonal,(if (m:ℕ) = p.1 then 1 else 0)*(if (n:ℕ) = p.2 then 1 else 0)
  by_cases h:(m:ℕ)*n = x
  · subst x
    have hm:((m:ℕ),(n:ℕ)) ∈ ((m:ℕ)*n).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,Nat.mul_ne_zero m.property.ne' n.property.ne'⟩
    rw [Finset.sum_eq_single_of_mem _ hm]
    · simp
    · rintro ⟨u,v⟩ _ hne
      by_cases hu:(m:ℕ) = u
      · have hv:(n:ℕ) ≠ v:=by rintro rfl; exact hne (by simp [hu])
        simp [hv]
      · simp [hu]
  · rw [if_neg h]; symm
    apply Finset.sum_eq_zero
    rintro ⟨u,v⟩ huv
    have Pw:u*v = x:=(Nat.mem_divisorsAntidiagonal.mp huv).1
    by_cases hu:(m:ℕ) = u
    · have hv:(n:ℕ) ≠ v:=fun hv =>h (by simpa [hu,hv] using Pw)
      simp [hv]
    · simp [hu]
noncomputable def zrA:ℕ+ →* AF where
  toFun:=IK
  map_one':=by ext n; simp [IK,ArithmeticFunction.one_apply,eq_comm]
  map_mul':=zrB
noncomputable def zeo {B:ℕ} (a:KM B):ℕ+:=⟨value a,zcH a⟩
noncomputable def zlb {ι:Type*} (S:Finset ι) (f:ι → AF) (n:ℕ) :
    (∑ i ∈ S,f i) n = ∑ i ∈ S,(f i) n:=by
  classical
  induction S using Finset.induction_on with
  | empty =>simp
  | insert i S hi ih =>simp [hi,ArithmeticFunction.add_apply,ih]
noncomputable def zmf (B:ℕ) (hB:1 ≤ B) :
    K9 B = ∑ a:KM B,zrA (zeo a):=by
  classical
  ext n
  rw [zlb]
  change (if n ≤ B then if n.Coprime zh then (ζ:AF) n else 0 else 0) - (1:AF) n =
    ∑ a:KM B,if value a = n then (1:ℝ) else 0
  by_cases hn:1 < n ∧ n ≤ B ∧ n.Coprime zh
  · let a:KM B:=⟨⟨n,by omega⟩,hn.1,hn.2.2⟩
    rw [Finset.sum_eq_single a]
    · simp [a,value,hn.2.1,hn.2.2,ArithmeticFunction.one_apply,ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply,show n ≠ 1 by omega,show n ≠ 0 by omega]
    · intro b _ hb
      apply if_neg; intro he; exact hb (Subtype.ext (Fin.ext he))
    · simp
  · rw [Finset.sum_eq_zero]
    · by_cases h0:n = 0
      · simp [h0]
      by_cases h1:n = 1
      · simp [h1,hB,ArithmeticFunction.one_apply,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply]
      split_ifs <;> simp_all [ArithmeticFunction.one_apply] <;> omega
    · intro a _
      apply if_neg; rintro rfl
      exact hn ⟨a.prop.1,by have h:=a.val.isLt; unfold value; omega,a.prop.2⟩
noncomputable def zrD (B k n:ℕ) (hB:1 ≤ B) :
    (K9 B^k) n = ∑ t:zf B k,if YQ t = n then (1:ℝ) else 0:=by
  rw [zmf B hB,Fintype.sum_pow,zlb]
  refine Finset.sum_congr rfl fun t _ =>?_
  rw [← map_prod]
  change (if ((∏ i,zeo (t i):ℕ+):ℕ) = n then (1:ℝ) else 0) = _
  change (if PNat.coeMonoidHom (∏ i,zeo (t i)) = n then (1:ℝ) else 0) = _
  rw [map_prod]; rfl
noncomputable def zlV (q B k x c:ℕ) (hB:1 ≤ B) :
    (∑ n ∈ (Finset.range (x+1)).filter (fun n =>n % q = c % q),
      Real.log n*(K9 B^k) n) =
    ∑ t:zf B k,if YQ t ≤ x ∧ YQ t % q = c % q then Real.log (YQ t) else 0:=by
  classical
  simp_rw [zrD _ _ _ hB,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ =>?_
  simp only [mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
end AtomTuples
end
section
namespace BinTransfer
open Finset AtomTuples
open scoped Polynomial
abbrev zgg (q:ℕ):=MonoidAlgebra ℕ (ZMod q)
noncomputable def zgq (q B:ℕ) (bin:ℕ → ℕ):(zgg q)[X] :=
  ∑ a:KM B,Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a)) *
    Polynomial.X^bin (value a)
noncomputable def count (q B:ℕ) (bin:ℕ → ℕ) (k c i:ℕ):ℕ :=
  (((zgq q B bin^k).coeff i).coeff) c
noncomputable def Pg (q B:ℕ) (bin:ℕ → ℕ) (k c i:ℕ) :
    count q B bin k c i = ∑ t:zf B k,
      if index bin t = i ∧ YQ t % q = c % q then 1 else 0:=by
  classical
  unfold count zgq
  have expand:=Fintype.sum_pow (fun a:KM B =>
    (Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a))*Polynomial.X^bin (value a)
     :(zgg q)[X])) k
  rw [expand,Polynomial.finsetSum_coeff,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun t _ =>?_
  rw [Finset.prod_mul_distrib,← map_prod,Finset.prod_pow_eq_pow_sum,
    Polynomial.coeff_C_mul_X_pow,← map_prod]
  have heq:(∏ j,(value (t j):ZMod q)) = (YQ t:ZMod q):=by simp [YQ]
  rw [heq]
  by_cases hi:i = index bin t
  · simp only [show i = ∑ j,bin (value (t j)) from hi,if_pos rfl,index,true_and]
    simp [MonoidAlgebra.of_apply,Finsupp.single_apply,ZMod.natCast_eq_natCast_iff,Nat.ModEq,eq_comm]
  · have hn:i ≠ ∑ j,bin (value (t j)):=hi
    simp [hn,Ne.symm hn,index]
noncomputable def zlU (q B:ℕ) (bin:ℕ → ℕ) (k c:ℕ) (S:Finset ℕ) (w:ℕ → ℕ) :
    ∑ i ∈ S,w i*count q B bin k c i =
      ∑ t:zf B k,
        if index bin t ∈ S ∧ YQ t % q = c % q then w (index bin t) else 0:=by
  classical
  simp_rw [Pg,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ =>?_
  by_cases hc:YQ t % q = c % q
  · simp [hc,Finset.sum_ite_eq]
  · simp [hc]
end BinTransfer
end
section
namespace CoarseShort
open Finset Edges IntegerBin LogShort AtomTuples BinTransfer Boxes
abbrev origin:ℕ:=177483
abbrev F0:ℕ:=917546
abbrev zw:ℕ:=740064
noncomputable def zc (s n:ℕ):ℕ:=(YP n - origin)/s
noncomputable def zmd {B:ℕ} (a:KM B):origin ≤ YP (value a):=by
  have table:∀ k:Fin 37,k.val.Coprime zh → k.val = 1:=by decide +kernel
  have h:37 ≤ value a:=by
    by_contra! z
    have eq:=table ⟨value a,z⟩ a.prop.2
    exact (Nat.ne_of_gt a.prop.1) eq
  unfold origin
  rw [← zgm]
  exact zi7 (by decide) h
noncomputable def zgy {B s:ℕ} (hs:0 < s) (a:KM B) :
    ((origin+s*zc s (value a):ℕ):ℝ)/49152 ≤ Real.log (value a:ℝ) ∧
    Real.log (value a:ℝ) ≤ ((origin+s+s*zc s (value a):ℕ):ℝ)/49152:=by
  have hlow:=zmd a
  have hbl:=IT (zcH a)
  have h1:origin+s*zc s (value a) ≤ YP (value a):=by
    unfold zc
    have:=Nat.mul_div_le (YP (value a) - origin) s
    omega
  have h2:YP (value a)+1 ≤ origin+s+s*zc s (value a):=by
    unfold zc
    have hdm:=Nat.div_add_mod (YP (value a) - origin) s
    have hml:=Nat.mod_lt (YP (value a) - origin) hs
    omega
  have h1R:((origin+s*zc s (value a):ℕ):ℝ) ≤ (YP (value a):ℝ):=by exact_mod_cast h1
  have h2R:(YP (value a):ℝ)+1 ≤ ((origin+s+s*zc s (value a):ℕ):ℝ):=by exact_mod_cast h2
  constructor <;> linarith only [hbl.1,hbl.2,h1R,h2R]
noncomputable def zee {B s k:ℕ} (hs:0 < s) (t:zf B k) :
    ((k*origin+s*index (zc s) t:ℕ):ℝ)/49152 ≤ Real.log (YQ t:ℝ) ∧
    Real.log (YQ t:ℝ) ≤ ((k*(origin+s)+s*index (zc s) t:ℕ):ℝ)/49152:=by
  have hlog:Real.log (YQ t:ℝ) = ∑ i:Fin k,Real.log (value (t i):ℝ):=by
    simp only [YQ,Nat.cast_prod]
    rw [Real.log_prod (fun j _ =>Nat.cast_ne_zero.mpr (zcH (t j)).ne')]
  have lo:=Finset.sum_le_sum (s:=univ) (fun i _ =>(zgy hs (t i)).1)
  have hi:=Finset.sum_le_sum (s:=univ) (fun i _ =>(zgy hs (t i)).2)
  rw [← hlog,← Finset.sum_div] at lo hi
  have hsum1:(∑ i:Fin k,((origin+s*zc s (value (t i)):ℕ):ℝ)) =
      ((k*origin+s*index (zc s) t:ℕ):ℝ):=by
    unfold index; push_cast
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  have hsum2:(∑ i:Fin k,((origin+s+s*zc s (value (t i)):ℕ):ℝ)) =
      ((k*(origin+s)+s*index (zc s) t:ℕ):ℝ):=by
    unfold index; push_cast
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  rw [hsum1] at lo; rw [hsum2] at hi
  exact ⟨lo,hi⟩
noncomputable def zd1 (s q B k c r:ℕ):ℕ:=∑ i ∈ range r,count q B (zc s) k c i
noncomputable def zd2 (s q B k c r:ℕ):ℕ:=∑ i ∈ range r,i*count q B (zc s) k c i
noncomputable def Un (s q B k c j:ℕ):ℕ :=
  if k*(origin+s) ≤ j then
    let r:=(j - k*(origin+s))/s+1
    k*origin*zd1 s q B k c r+s*zd2 s q B k c r
  else 0
noncomputable def Uf (s q B k c j:ℕ):ℕ :=
  if k*origin ≤ j then
    let r:=(j - k*origin)/s+1
    k*(origin+s)*zd1 s q B k c r+s*zd2 s q B k c r
  else 0
noncomputable def zdL (s q B k c j:ℕ) :
    Un s q B k c j =
      ∑ i ∈ (if k*(origin+s) ≤ j then range ((j - k*(origin+s))/s+1) else ∅),
        (k*origin+s*i)*count q B (zc s) k c i:=by
  unfold Un zd1 zd2
  split_ifs with h
  · simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  · simp
noncomputable def zdD (s q B k c j:ℕ) :
    Uf s q B k c j =
      ∑ i ∈ (if k*origin ≤ j then range ((j - k*origin)/s+1) else ∅),
        (k*(origin+s)+s*i)*count q B (zc s) k c i:=by
  unfold Uf zd1 zd2
  split_ifs with h
  · simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  · simp
noncomputable def zs3 {s q B k c x j:ℕ} (hs:0 < s) (hB:1 ≤ B) (hx:0 < x)
    (jl:(j:ℝ)/49152 ≤ Real.log (x:ℝ)) (jh:Real.log (x:ℝ) < ((j:ℝ)+1)/49152) :
    let mass:=∑ n ∈ (range (x+1)).filter (fun n =>n % q = c % q),
      Real.log (n:ℝ)*(K9 B^k) n
    (Un s q B k c j:ℝ)/49152 ≤ mass ∧ mass ≤ (Uf s q B k c j:ℝ)/49152:=by
  classical
  dsimp only
  rw [zlV q B k x c hB,zdL,zdD,
    zlU,zlU]
  have transfer (t:zf B k) :
      (k*(origin+s)+s*index (zc s) t ≤ j → YQ t ≤ x) ∧
      (YQ t ≤ x → k*origin+s*index (zc s) t ≤ j):=by
    have hh:=zee hs t
    have hp:(0:ℝ) < YQ t:=by exact_mod_cast zd3 t
    have hx':(0:ℝ) < x:=by exact_mod_cast hx
    constructor
    · intro H
      have hr:((k*(origin+s)+s*index (zc s) t:ℕ):ℝ) ≤ j:=by exact_mod_cast H
      have HL:Real.log (YQ t:ℝ) ≤ Real.log (x:ℝ):=by linarith only [hh.2,hr,jl]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL:=Real.log_le_log hp (show (YQ t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr:(j:ℝ)+1 ≤ ((k*origin+s*index (zc s) t:ℕ):ℝ):=by
        exact_mod_cast (show j+1 ≤ k*origin+s*index (zc s) t by omega)
      linarith only [hh.1,HL,jh,hr]
  have hmem_lo (i:ℕ) :
      i ∈ (if k*(origin+s) ≤ j then range ((j - k*(origin+s))/s+1) else ∅) ↔
      k*(origin+s)+s*i ≤ j:=by
    split_ifs with h
    · simp only [mem_range,Nat.lt_succ_iff]
      rw [Nat.le_div_iff_mul_le hs,Nat.mul_comm i s]; omega
    · simp only [notMem_empty,false_iff]
      intro hle; exact h (Nat.le_trans (Nat.le_add_right _ _) hle)
  have hmem_hi (i:ℕ) :
      i ∈ (if k*origin ≤ j then range ((j - k*origin)/s+1) else ∅) ↔
      k*origin+s*i ≤ j:=by
    split_ifs with h
    · simp only [mem_range,Nat.lt_succ_iff]
      rw [Nat.le_div_iff_mul_le hs,Nat.mul_comm i s]; omega
    · simp only [notMem_empty,false_iff]
      intro hle; exact h (Nat.le_trans (Nat.le_add_right _ _) hle)
  constructor
  · rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum; intro t _
    simp only [hmem_lo]
    by_cases H:k*(origin+s)+s*index (zc s) t ≤ j ∧ YQ t % q = c % q
    · rw [if_pos H,if_pos ⟨(transfer t).1 H.1,H.2⟩]
      exact (zee hs t).1
    · rw [if_neg H,Nat.cast_zero,zero_div]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast zd3 t)
      · exact le_rfl
  · rw [Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum; intro t _
    simp only [hmem_hi]
    by_cases H:YQ t ≤ x ∧ YQ t % q = c % q
    · rw [if_pos H,if_pos ⟨(transfer t).2 H.1,H.2⟩]
      exact (zee hs t).2
    · rw [if_neg H]
      split_ifs
      · positivity
      · simp
noncomputable def coeff (m:ℕ):ℤ :=
  match m with
  | 0 =>420 | 1 =>-210 | 2 =>140 | 3 =>-105 | 4 =>84 | 5 =>-70 | 6 =>60 | _ =>0
noncomputable def EL (s q B k c j:ℕ):Box:=⟨(Un s q B k c j:ℤ),(Uf s q B k c j:ℤ)⟩
end CoarseShort
end

end B6f45

end
