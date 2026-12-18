import Mathlib.Data.Nat.Choose.Bounds
import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.CapFiber

section
/-! Packed binomial vectors by one exact division per degree. -/

open Finset

namespace Physical186.PackedNat

def chooseRow (w n : ℕ) : ℕ → ℕ
  | 0 => ((1 <<< (w*n))-1) / ((1 <<< w)-1)
  | k+1 => (((n.descFactorial (k+1) / (k+1).factorial) <<< (w*n)) - (chooseRow w n k <<< w)) / ((1 <<< w)-1)

theorem pack_choose_zero (B n : ℕ) (hB : 0 < B) :
    pack B n (fun i => i.choose 0)*(B-1)+1 = B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, sum_range_succ,← pack,Nat.choose_zero_right,one_mul,add_mul]
    rw [add_right_comm,ih,pow_succ,mul_tsub,Nat.mul_one]
    have h := Nat.mul_le_mul_left (B^n) (show 1 ≤ B from hB)
    rw [mul_one] at h
    omega

theorem pack_choose_succ (B n k : ℕ) (hB : 0 < B) :
    pack B n (fun i => i.choose (k+1))*(B-1) +
      pack B n (fun i => i.choose k)*B = n.choose (k+1)*B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,sum_range_succ,add_mul] at ih ⊢
    rw [add_add_add_comm,ih,Nat.choose_succ_succ',pow_succ,mul_tsub,mul_one]
    have h := Nat.mul_le_mul_left (n.choose (k+1)*B^n) (show 1 ≤ B from hB)
    rw [mul_one] at h
    rw [← add_assoc,Nat.add_sub_of_le h]
    ring

theorem chooseRow_eq {w : ℕ} (hw : 0 < w) (n k : ℕ) :
    chooseRow w n k = pack (2^w) n (fun i => i.choose k) := by
  have hb : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) hw.ne'
  have hp := Nat.sub_pos_of_lt hb
  induction k with
  | zero =>
    rw [chooseRow,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul,
      ← pack_choose_zero _ _ (Nat.two_pow_pos _),Nat.add_sub_cancel,Nat.mul_div_cancel _ hp]
  | succ k ih =>
    rw [chooseRow,← Nat.choose_eq_descFactorial_div_factorial,ih,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,pow_mul,
      ← pack_choose_succ _ _ _ (Nat.two_pow_pos _), Nat.add_sub_cancel,Nat.mul_div_cancel _ hp]

end Physical186.PackedNat
end

section
/-! Positive part of a signed vector using one additional bit per lane. -/

open Finset

namespace Physical186.PackedNat

def clipDiff (b n x y : ℕ) :=
  let mask := highMask (b+1) b n
  let z := mask + x - y
  let u := lowField (b+1) n (floorPacked b z mask)
  lowField (b+1) n (z &&& (u * ((1 <<< b)-1)))

private theorem clipDigit {b x y : ℕ} (hx : x < 2^b) (hy : y < 2^b) :
    let z := 2^b + x - y
    z / 2^b * (2^b-1) < 2^(b+1) ∧ (z &&& (z / 2^b * (2^b-1))) = x-y := by
  dsimp only
  have ht := Nat.two_pow_pos b
  rw [pow_succ]
  by_cases h : y ≤ x
  · have he : 2^b + x - y = x-y + 2^b := by omega
    rw [he,Nat.add_div_right _ ht,Nat.div_eq_of_lt (by omega : x-y < 2^b),
      zero_add,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mod_right,Nat.mod_eq_of_lt
        (by omega : x-y < 2^b)]
    omega
  · rw [Nat.div_eq_of_lt (by omega : 2^b+x-y < 2^b),zero_mul,Nat.and_zero]
    omega

theorem clipDiff_eq {b n : ℕ} (x y : ℕ → ℕ)
    (hx : ∀ i < n, x i < 2^b) (hy : ∀ i < n, y i < 2^b) :
    clipDiff b n (pack (2^(b+1)) n x) (pack (2^(b+1)) n y) =
      pack (2^(b+1)) n (fun i => x i - y i) := by
  let z (i : ℕ) := 2^b + x i - y i
  let v := pack (2^(b+1)) n z
  have he : highMask (b+1) b n + pack (2^(b+1)) n x - pack (2^(b+1)) n y = v := by
    have hh : v + pack (2^(b+1)) n y =
        highMask (b+1) b n + pack (2^(b+1)) n x := by
      rw [highMask_eq_pack (by omega)]
      simp only [v,pack,← sum_add_distrib,← add_mul]
      apply sum_congr rfl
      intro i hi
      have := hy _ (mem_range.mp hi)
      dsimp only [z]
      rw [show 2^(b+1)-2^b=2^b by rw [pow_succ]; omega]
      rw [Nat.sub_add_cancel (by omega)]
    omega
  have hv (i : ℕ) (hi : i < n) : get (b+1) v i = z i := by
    apply get_pack hi
    intro j hj
    have := hx j hj
    rw [pow_succ]
    dsimp only [z]
    omega
  let w i := z i / 2^b * (2^b-1)
  have hw (i : ℕ) (hi : i < n) : w i < 2^(b+1) := (clipDigit (hx _ hi) (hy _ hi)).1
  have hmul : lowField (b+1) n (floorPacked b v (highMask (b+1) b n)) *
      ((1 <<< b)-1) = pack (2^(b+1)) n w := by
    rw [lowField_pack,pack,sum_mul,pack,Nat.shiftLeft_eq,one_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [get_rounded (by omega) (by omega) (mem_range.mp hi),hv i (mem_range.mp hi)]
    dsimp only [w]
    ring
  dsimp only [clipDiff]
  rw [he,hmul,lowField_pack]
  unfold pack
  refine sum_congr rfl fun i hi => ?_
  have hu := mem_range.mp hi
  rw [get_land,hv _ hu,← pack,get_pack hu _ hw]
  exact congrArg (· * (2^(b+1))^i) (clipDigit (hx _ hu) (hy _ hu)).2

end Physical186.PackedNat
end

section
/-! Newton expansion of the eleven univariate radial polynomials. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Polynomial Finset

namespace Physical186.FiberTable
open PackedNat DickmanNat

abbrev lane : ℕ := 832

def signedPart (neg : Bool) (x : ℤ) : ℕ := (if neg then -x else x).toNat

theorem signedPart_sub (x : ℤ) :
    (signedPart false x:ℤ) - signedPart true x = x := by
  simp only [signedPart,Bool.false_eq_true,ite_false,ite_true]
  omega

noncomputable def radial (s : Basis) : ℝ[X] :=
  ((trialRadialPolynomial s).map (Rat.castHom ℝ)).comp
    ((X + C 20) * C (trialMesh:ℝ) - C (9/10))

theorem radial_degree (s : Basis) : (radial s).natDegree ≤ 6 := by
  have hdeg : (((X : ℝ[X]) + C 20) * C (trialMesh:ℝ) - C (9/10)).natDegree ≤ 1 := by
    refine natDegree_sub_le _ _ |>.trans (max_le ?_ (by simp))
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,Nat.add_zero]
    exact (natDegree_add_le _ _).trans (by simp)
  have hs : (trialRadialPolynomial s).natDegree ≤ 6 :=
    Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by decide : 1 ≤ 7)
      (fun d : Fin 7 => (trialCoefficientInteger s d : ℚ) / 10000000000))
  rw [radial,natDegree_comp]
  exact (Nat.mul_le_mul (natDegree_map_le.trans hs) hdeg).trans (by decide)

theorem radial_eval (s : Basis) (i : ℕ) : (radial s).eval (i:ℝ) = (baseNum s i:ℝ)/baseDen := by
  rw [radial,eval_comp,eval_map,← baseNum_correct,p]
  simp

theorem radial_newton (s : Basis) (i : ℕ) :
    (∑ k ∈ range 7, (i.choose k:ℤ) * difference (baseNum s) k) = baseNum s i := by
  have hz := newton_eval (radial_degree s) i
  have hd : 0 < (baseDen:ℝ) := Nat.cast_pos.mpr (by decide)
  apply Int.cast_inj (α := ℝ) |>.mp
  apply (div_left_inj' hd.ne').mp
  rw [← radial_eval,hz,Int.cast_sum,sum_div]
  refine sum_congr rfl ?_
  intro k hk
  have hk' : k ≤ 6 := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [difference_correct (fun j _ => radial_eval s j) hk',Int.cast_mul,Int.cast_natCast,
    mul_div_assoc]

def part (neg : Bool) (s : Basis) (i : ℕ) :=
  ∑ k ∈ range 7, i.choose k * signedPart neg (difference (baseNum s) k)

theorem part_eq (neg : Bool) (s : Basis) (i : ℕ) :
    part neg s i - part (!neg) s i = signedPart neg (baseNum s i) := by
  have he : (part false s i:ℤ) - (part true s i:ℤ) = baseNum s i := by
    simp only [part,Nat.cast_sum,Nat.cast_mul,← sum_sub_distrib,← mul_sub,
      signedPart_sub,radial_newton]
  cases neg <;> simp only [signedPart,Bool.false_eq_true,ite_false,ite_true,Bool.not_true,
    Bool.not_false] <;> omega

set_option maxHeartbeats 10000000 in
private theorem check_difference :
    ∀ (s : Basis) (k : Fin 7) (neg : Bool),
      signedPart neg (difference (baseNum s) k) ≤ 2^330 := by decide +kernel

set_option maxRecDepth 4000 in
theorem part_lt (neg : Bool) (s : Basis) {i : ℕ} (hi : i < N) :
    part neg s i < 2^831 := by
  calc
    _ ≤ ∑ _k ∈ range 7, N^6 * 2^330 := by
      refine sum_le_sum fun k hk => ?_
      apply Nat.mul_le_mul _ (check_difference s ⟨k,mem_range.mp hk⟩ neg)
      exact ((Nat.choose_le_pow i k).trans (Nat.pow_le_pow_left hi.le _)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hk)))
    _ < _ := by rw [sum_const,card_range,smul_eq_mul]; decide

end Physical186.FiberTable
end

section
/-! Generate all signed samples on a radial band without iterating over samples. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset

namespace Physical186.FiberTable
open PackedNat DickmanNat

def polyPacked (neg : Bool) (s : Basis) :=
  ∑ k ∈ range 7, chooseRow lane N k * signedPart neg (difference (baseNum s) k)

theorem polyPacked_eq (neg : Bool) (s : Basis) :
    polyPacked neg s = PackedNat.pack (2^lane) N (part neg s) := by
  simp only [polyPacked,chooseRow_eq (by decide : 0 < lane),PackedNat.pack,part,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def start (s : Fin 3) := if s=0 then 0 else if s=1 then 89197 else 95599
def finish (s : Fin 3) := if s=0 then 89197 else if s=1 then 95599 else N

theorem in_band (s : Fin 3) {i : ℕ} (hi : i < N) :
    shell i = s ↔ start s ≤ i ∧ i < finish s := by
  fin_cases s <;> simp only [shell,start,finish] <;>
    split_ifs <;> norm_num [N] at * <;> omega

def sample (neg : Bool) (s : Fin 3) (u : Basis) (i : ℕ) :=
  if shell i = s then signedPart neg (baseNum u i) else 0

def band (neg : Bool) (s : Fin 3) (u : Basis) :=
  let x := clipDiff 831 N (polyPacked neg u) (polyPacked (!neg) u)
  lowField lane (finish s) x - lowField lane (start s) x

private theorem low_eq {k : ℕ} (hk : k ≤ N) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2^lane) :
    lowField lane k (PackedNat.pack (2^lane) N f) =
    PackedNat.pack (2^lane) N (fun i => if i < k then f i else 0) := by
  rw [lowField_pack]
  conv_rhs => rw [show PackedNat.pack (2^lane) N (fun i => if i < k then f i else 0) =
      ∑ i ∈ range N, if i < k then f i * (2^lane)^i else 0 by simp [PackedNat.pack,ite_mul]]
  rw [← sum_filter,show (range N).filter (· < k) = range k by ext; simp; omega]
  rw [PackedNat.pack]
  exact sum_congr rfl fun _ hi => by
    rw [PackedNat.get_pack ((mem_range.mp hi).trans_le hk) _ hf]

set_option maxRecDepth 4096 in
theorem band_eq (neg : Bool) (s : Fin 3) (u : Basis) :
    band neg s u = PackedNat.pack (2^lane) N (sample neg s u) := by
  have hf (i : ℕ) (hi : i < N) : signedPart neg (baseNum u i) < 2^lane := by
    rw [← part_eq neg u i]
    exact ((Nat.sub_le _ _).trans_lt (part_lt neg u hi)).trans (by decide)
  have hf₁ : finish s ≤ N := by fin_cases s <;> decide
  have hf₂ : start s ≤ finish s := by fin_cases s <;> decide
  simp only [band,polyPacked_eq,lane,show 832 = 831+1 by decide]
  rw [clipDiff_eq _ _ (fun _ hi => part_lt neg u hi) (fun _ hi => part_lt _ u hi)]
  simp only [part_eq]
  rw [low_eq hf₁ _ hf, low_eq (hf₂.trans hf₁) _ hf]
  have h : PackedNat.pack (2^lane) N (fun i => if i < finish s then signedPart neg (baseNum u i) else 0) =
      PackedNat.pack (2^lane) N (sample neg s u) +
      PackedNat.pack (2^lane) N (fun i => if i < start s then signedPart neg (baseNum u i) else 0) := by
    rw [PackedNat.pack,PackedNat.pack,PackedNat.pack,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [sample, in_band s (mem_range.mp hi)]
    split_ifs <;> simp <;> omega
  exact Nat.sub_eq_of_eq_add h

end Physical186.FiberTable
end

section
/-! Scale-independent range estimates for the signed radial samples. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open DickmanNat ProfileInt

def denom : ℕ := 2^176 * D^6 * baseDen

theorem denom_pos : 0 < denom := by decide

theorem sample_le (neg : Bool) (s : Fin 3) (u : Basis) {i : ℕ} (hi : i < N) :
    sample neg s u i ≤ 2^307 := by
  have hc : coeffMass u ≤ 2*10^19 :=
    (single_le_sum (f := coeffMass) (fun _ _ => Nat.zero_le _) (mem_univ u)).trans coeffMass_le
  have h : |(baseNum u i:ℝ)| ≤ (2*10^9:ℕ) * (baseDen:ℝ) := by
    have hd : 0 < (baseDen:ℝ) := Nat.cast_pos.mpr (by decide)
    have hp := base_abs u hi
    have hu : (coeffMass u:ℝ) ≤ 2*10^19 := by exact_mod_cast hc
    rw [baseNum_correct,abs_div,abs_of_pos hd,boundBase,div_le_iff₀ hd] at hp
    refine hp.trans (mul_le_mul_of_nonneg_right ?_ hd.le)
    push_cast
    linarith only [hu]
  have hl : baseNum u i ≤ ((2*10^9*baseDen:ℕ):ℤ) := by
    exact_mod_cast (le_abs_self _).trans h
  have hn : -(baseNum u i) ≤ ((2*10^9*baseDen:ℕ):ℤ) := by
    exact_mod_cast (neg_le_abs _).trans h
  apply le_trans _ (show 2*10^9*baseDen ≤ 2^307 by decide)
  rw [sample]
  split
  · cases neg <;> simp only [signedPart,Bool.false_eq_true,ite_true,ite_false] <;> omega
  · exact Nat.zero_le _

set_option maxRecDepth 4096 in
theorem denom_limit : 2^697 < denom ∧ denom < 2^698 := by decide

end Physical186.FiberTable
end

section
/-! Componentwise multiplication by the index uses logarithmically many
bit masks and shifts. No multiplication of two full arrays is required. -/

namespace Physical186.PackedNat
open Finset

def indexed (w n h x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    indexed w n h x k + ((x &&& lowField w n (stripe w k (h-(k+1)))) <<< k)

theorem indexed_eq {w n h : ℕ} (hn : n ≤ 2^h) (x k : ℕ) :
    indexed w n h x k =
      pack (2^w) n (fun i => (i % 2^k) * get w x i) := by
  induction k with
  | zero => simp [indexed,pack,Nat.mod_one]
  | succ k ih =>
    have he (y : ℕ) : x &&& lowField w n y = lowField w n (x &&& y) := by
      simp only [lowField,Nat.and_assoc]
    rw [indexed,ih,he,lowField_pack,Nat.shiftLeft_eq,pack,pack,pack,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hi'' := (hi'.trans_le hn).trans_le (Nat.pow_le_pow_right (by decide)
      (show h ≤ k+1+(h-(k+1)) by omega))
    rw [land_stripe hi'' x,pow_succ (2:ℕ) k,Nat.mod_mul]
    unfold flag
    ring

def midpointRaw (w n h u x : ℕ) :=
  (lowField w n x + (indexed w n h x h <<< 1)) * u

theorem midpointRaw_eq {w n h : ℕ} (hn : n ≤ 2^h) (u x : ℕ) :
    midpointRaw w n h u x =
      pack (2^w) n (fun i => get w x i * ((2*i+1)*u)) := by
  rw [midpointRaw,indexed_eq hn,lowField_pack,Nat.shiftLeft_eq,pack,pack,pack,
    sum_mul,← sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hn)]
  ring

def midpointMul (w n h u b x : ℕ) : ℕ :=
  floorPacked b (midpointRaw w n h u x) (highMask w b n)

theorem midpointMul_get {w n h u b x i : ℕ} (hn : n ≤ 2^h)
    (hw : 0 < w) (hb : b ≤ w) (hi : i < n)
    (hf : ∀ j < n, get w x j * ((2*j+1)*u) < 2^w) :
    get w (midpointMul w n h u b x) i =
      get w x i * ((2*i+1)*u) / 2^b := by
  rw [midpointMul,get_rounded hw hb hi,midpointRaw_eq hn,get_pack hi _ hf]

end Physical186.PackedNat
end

section
/-! All exponent weights follow from one reversed profile and index masks. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open PackedNat DickmanNat ProfileInt

theorem t_le_nat {i : ℕ} (hi : i < N) : T i ≤ 2^42 := by
  unfold T N at *
  omega

def field (upper : Bool) (s : Fin 3) (e i : ℕ) := digit upper (ceiling s) i * T i ^ e

theorem field_le (upper : Bool) (s : Fin 3) {e i : ℕ} (he : e ≤ 6) (hi : i < N) :
    field upper s e i * D^(6-e) ≤ 2^429 := by
  rw [field,mul_assoc]
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (t_le_nat hi) e)
    (Nat.pow_le_pow_left (by decide : D ≤ 2^42) (6-e))
  rw [← pow_add,Nat.add_sub_of_le he] at h
  exact (Nat.mul_le_mul (digit_le upper s hi) h).trans (by decide)

set_option maxRecDepth 4096 in
theorem field_lt (upper : Bool) (s : Fin 3) {e i : ℕ} (he : e ≤ 6) (hi : i < N) :
    field upper s e i < 2^lane := by
  have h := Nat.le_mul_of_pos_right (field upper s e i) (pow_pos D_pos (6-e))
  exact (h.trans (field_le upper s he hi)).trans_lt (by decide)

end Physical186.FiberTable
end

section
/-! A reversed midpoint field satisfies t(N−1−i) + t(i) = 2 N h/2. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open PackedNat DickmanNat ProfileInt

def recPowers (upper : Bool) (s : Fin 3) : ℕ → ℕ
  | 0 => reversed upper s
  | e+1 =>
    let a := recPowers upper s e
    a * (2*N*13714985) - midpointRaw lane N 17 13714985 a

private theorem mirrorStep (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2^lane) :
    mirror lane N f * (2*N*13714985) - midpointRaw lane N 17 13714985 (mirror lane N f) =
      mirror lane N (fun i => f i * T i) := by
  apply Nat.sub_eq_of_eq_add
  rw [midpointRaw_eq (by decide : N ≤ 2^17)]
  unfold mirror
  have hb (i : ℕ) (hi : i < N) : f (N-1-i) < 2^lane := hf _ (by omega)
  rw [PackedNat.pack,PackedNat.pack,PackedNat.pack,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [← PackedNat.pack,PackedNat.get_pack hi' _ hb]
  have he : 2*N*13714985 = T (N-1-i) + (2*i+1)*13714985 := by
    unfold T
    omega
  rw [he]
  ring

theorem recPowers_eq (upper : Bool) (s : Fin 3) {e : ℕ} (he : e ≤ 6) :
    recPowers upper s e = mirror lane N (field upper s e) := by
  induction e with
  | zero =>
    rw [recPowers,reversed_eq]
    apply congrArg (mirror lane N)
    funext i
    simp [field]
  | succ e ih =>
    have he' : e ≤ 6 := by omega
    rw [recPowers,ih he',mirrorStep _ (fun i hi => field_lt upper s he' hi)]
    apply congrArg (mirror lane N)
    funext i
    simp only [field,pow_succ,mul_assoc]

def weight (upper : Bool) (s : Fin 3) (e i : ℕ) := field upper s e i * D^(6-e)

def power (upper : Bool) (s : Fin 3) (e : ℕ) := recPowers upper s e * D^(6-e)

theorem power_eq (upper : Bool) (s : Fin 3) {e : ℕ} (he : e ≤ 6) :
    power upper s e = mirror lane N (weight upper s e) := by
  rw [power,recPowers_eq _ _ he]
  simp only [mirror,PackedNat.pack,sum_mul,weight]
  exact sum_congr rfl fun _ _ => by ring

end Physical186.FiberTable
end

section
/-! One multiplication computes all erased correlations between one radial
column and one weighted input. The upper half starts with the term at zero. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open PackedNat DickmanNat ProfileInt

def corr (upper neg : Bool) (s : Fin 3) (u : Basis) (e : ℕ) :=
  (band neg s u * power upper s e) >>> (lane * (N-1))

def totalCorr (upper neg : Bool) (s : Fin 3) (u : Basis) (e r : ℕ) :=
  ∑ a ∈ range N, if r+a < N then sample neg s u (r+a) * weight upper s e a else 0

set_option maxRecDepth 4096 in
theorem corr_mass (upper neg : Bool) (s : Fin 3) (u : Basis) {e : ℕ} (he : e ≤ 6) :
    (∑ i ∈ range N, sample neg s u i) *
      (∑ i ∈ range N, weight upper s e (N-1-i)) < 2^lane := by
  have h₁ : (∑ i ∈ range N, sample neg s u i) ≤ ∑ _i ∈ range N, 2^307 :=
    sum_le_sum fun _ hi => sample_le neg s u (mem_range.mp hi)
  have h₂ : (∑ i ∈ range N, weight upper s e (N-1-i)) ≤ ∑ _i ∈ range N, 2^429 :=
    sum_le_sum fun _ hi => field_le upper s he (by have := mem_range.mp hi; omega)
  rw [sum_const,card_range,smul_eq_mul] at h₁ h₂
  exact (Nat.mul_le_mul h₁ h₂).trans_lt (by decide)

theorem corr_get (upper neg : Bool) (s : Fin 3) (u : Basis) {e r : ℕ}
    (he : e ≤ 6) (hr : r < N) :
    PackedNat.get lane (corr upper neg s u e) r = totalCorr upper neg s u e r := by
  have hh : PackedNat.get lane (corr upper neg s u e) r =
      PackedNat.get lane (band neg s u * power upper s e) (N-1+r) := by
    rw [PackedNat.get,PackedNat.get,corr,mul_add,Nat.shiftRight_add]
  rw [hh,band_eq,power_eq _ _ he,mirror,get_mul _ _ (by omega) (corr_mass upper neg s u he),
    forwardCorrelation (by decide)]
  rfl

set_option maxRecDepth 4096 in
theorem corr_lt (upper neg : Bool) (s : Fin 3) (u : Basis) {e : ℕ}
    (he : e ≤ 6) (r : ℕ) : totalCorr upper neg s u e r ≤ 2^753 := by
  unfold totalCorr
  calc
    _ ≤ ∑ _i ∈ range N, 2^307*2^429 := by
      apply sum_le_sum
      intro i hi
      split
      · exact Nat.mul_le_mul (sample_le _ _ _ (by assumption))
          (field_le _ _ he (mem_range.mp hi))
      · exact Nat.zero_le _
    _ ≤ _ := by rw [sum_const,card_range,smul_eq_mul]; decide

end Physical186.FiberTable
end

section
/-! Removing one coordinate leaves eleven possible signatures. For a fixed
pair, every way to remove it has the same erased exponent. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open DickmanNat ProfileInt

def erased (u v : Basis) : ℕ :=
  (trialAngularSignature u).sum - (trialAngularSignature v).sum

def ways (u v : Basis) : ℕ :=
  ((trialAngularSignature u).antidiagonal.map fun w =>
    if w.2 = trialAngularSignature v then (1:ℕ) else 0).sum

theorem erased_le : ∀ u v : Basis, erased u v ≤ 6 := by decide +kernel
theorem ways_le : ∀ u v : Basis, ways u v ≤ 3 := by decide +kernel

private theorem prod_pow (s : Multiset ℕ) (x : ℝ) :
    (s.map (fun e => x ^ e)).prod = x ^ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih => simp [ih,pow_add]

theorem splitTerm_eq (u v : Basis) (a : ℕ) :
    splitTerm u v a = (ways u v:ℝ) * t a ^ erased u v := by
  rw [splitTerm,ways,Nat.cast_multiset_sum,Multiset.map_map,← Multiset.sum_map_mul_right]
  refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
  intro w hw
  have h := congrArg Multiset.sum (Multiset.mem_antidiagonal.mp hw)
  rw [Multiset.sum_add] at h
  simp only [Function.comp_apply]
  split
  · rename_i h'
    simp only [prod_pow,erased,← h,← h',Nat.add_sub_cancel,Nat.cast_one,one_mul]
  · simp

theorem splitTerm_nonneg (u v : Basis) (a : ℕ) : 0 ≤ splitTerm u v a := by
  rw [splitTerm_eq]
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (t_pos a).le _)

end Physical186.FiberTable
end

section
/-! Canonical exponent references for sharing input calculations in the kernel. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset

namespace Physical186.ProfileInt
open DickmanNat AngularLists

def memo (f : ℕ → ℕ) (e : ℕ) : ℕ :=
  if e = 0 then f 0 else if e = 1 then f 1 else if e = 2 then f 2 else
  if e = 3 then f 3 else if e = 4 then f 4 else if e = 5 then f 5 else
  if e = 6 then f 6 else if e = 7 then f 7 else if e = 8 then f 8 else
  if e = 9 then f 9 else if e = 10 then f 10 else if e = 11 then f 11 else
  if e = 12 then f 12 else f e

theorem memo_id (f : ℕ → ℕ) : memo f = f := by
  funext e
  unfold memo
  have h (k : ℕ) : (if e = k then f k else f e) = f e := by split <;> simp_all
  simp only [h]

end Physical186.ProfileInt
end

section
/-! Executable signed tables for each erased angular coefficient. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open PackedNat DickmanNat ProfileInt

def memoBasis (f : Basis → ℕ) (i : Basis) :=
  if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2 else
  if i = 3 then f 3 else if i = 4 then f 4 else if i = 5 then f 5 else
  if i = 6 then f 6 else if i = 7 then f 7 else if i = 8 then f 8 else
  if i = 9 then f 9 else f 10

theorem memoBasis_id (f : Basis → ℕ) : memoBasis f = f := by
  funext i
  fin_cases i <;> simp [memoBasis]

def memoBand (f : Fin 3 → ℕ) (i : Fin 3) :=
  if i=0 then f 0 else if i=1 then f 1 else f 2

theorem memoBand_id (f : Fin 3 → ℕ) : memoBand f = f := by
  funext i
  fin_cases i <;> simp [memoBand]

theorem shift_corr (upper neg : Bool) (s : Fin 3) (u : Basis) (e : ℕ) :
    ((band neg s u >>> (lane * start s)) * power upper s e) >>>
      (lane * (N-1-start s)) = corr upper neg s u e := by
  have hd : 2^(lane*start s) ∣ band neg s u := by
    rw [band_eq,PackedNat.pack]
    refine Finset.dvd_sum fun i hi => ?_
    by_cases h : start s ≤ i
    · apply dvd_mul_of_dvd_right
      rw [← pow_mul]
      exact Nat.pow_dvd_pow _ (Nat.mul_le_mul_left lane h)
    · have hs : shell i ≠ s := fun hv => h ((in_band s (mem_range.mp hi)).mp hv).1
      simp [sample,hs]
  have hq : lane*(N-1) = lane*start s + lane*(N-1-start s) := by
    have h : start s ≤ N-1 := by fin_cases s <;> decide
    rw [← mul_add,Nat.add_sub_of_le h]
  have hz : ((band neg s u * power upper s e) >>> (lane*start s)) =
      (band neg s u >>> (lane*start s))*power upper s e := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    have h := Nat.div_mul_cancel hd
    calc
      _ = (band neg s u / 2^(lane*start s) * 2^(lane*start s) * power upper s e) /
            2^(lane*start s) := by rw [h]
      _ = _ := by rw [mul_right_comm,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [corr,hq,Nat.shiftRight_add,hz]

def point (upper neg : Bool) (s : Fin 3) (u : Basis) (e : ℕ) :=
  ((memoBasis (band neg s) u >>> (lane*start s)) * memo (power upper s) e) >>>
    (lane*(N-1-start s))

def row (upper neg : Bool) (s : Fin 3) (v : Basis) :=
  ∑ u : Basis, if ways u v = 0 then 0 else
    ways u v * lowField lane N (point upper neg s u (erased u v))

def num (upper neg : Bool) (s : Fin 3) (v : Basis) :=
  ∑ t : Fin 3, if t ≤ s then memoBand (fun k => memoBasis (row upper neg k) v) t else 0

def exactRow (upper neg : Bool) (s : Fin 3) (v : Basis) (r : ℕ) :=
  ∑ u : Basis, ways u v * totalCorr upper neg s u (erased u v) r

def exactNum (upper neg : Bool) (s : Fin 3) (v : Basis) (r : ℕ) :=
  ∑ t : Fin 3, if t ≤ s then exactRow upper neg t v r else 0

theorem row_eq (upper neg : Bool) (s : Fin 3) (v : Basis) :
    row upper neg s v = PackedNat.pack (2^lane) N (exactRow upper neg s v) := by
  have hp (u : Basis) : point upper neg s u (erased u v) = corr upper neg s u (erased u v) := by
    rw [point,memoBasis_id,memo_id,shift_corr]
  simp only [row,hp,exactRow,lowField_pack,PackedNat.pack,sum_mul]
  rw [sum_comm (s := range N)]
  refine sum_congr rfl fun u _ => ?_
  split
  · rename_i h
    simp [h]
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [corr_get _ _ _ _ (erased_le _ _) (mem_range.mp hi),mul_assoc]

theorem num_eq (upper neg : Bool) (s : Fin 3) (v : Basis) :
    num upper neg s v = PackedNat.pack (2^lane) N (exactNum upper neg s v) := by
  simp only [num,memoBand_id,memoBasis_id,row_eq,exactNum,PackedNat.pack,sum_mul]
  rw [sum_comm (s := range N)]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp_all

set_option maxRecDepth 4096 in
theorem exactNum_lt (upper neg : Bool) (s : Fin 3) (v : Basis) (r : ℕ) :
    exactNum upper neg s v r < 2^768 := by
  apply lt_of_le_of_lt (b := ∑ _t : Fin 3, ∑ _u : Basis, 3*2^753)
  · apply sum_le_sum
    intro t _
    split
    · exact sum_le_sum fun u _ => Nat.mul_le_mul (ways_le _ _) (corr_lt _ _ _ _ (erased_le _ _) _)
    · exact Nat.zero_le _
  · simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    decide

set_option maxRecDepth 4096 in
theorem num_get (upper neg : Bool) (s : Fin 3) (v : Basis) {r : ℕ} (hr : r < N) :
    PackedNat.get lane (num upper neg s v) r = exactNum upper neg s v r := by
  rw [num_eq,PackedNat.get_pack hr _ (fun i _ => (exactNum_lt _ _ _ _ i).trans (by decide))]

theorem num_lt (upper neg : Bool) (s : Fin 3) (v : Basis) {r : ℕ} (hr : r < N) :
    PackedNat.get lane (num upper neg s v) r < 2^768 := by
  rw [num_get _ _ _ _ hr]
  exact exactNum_lt _ _ _ _ _

end Physical186.FiberTable
end

section
/-! Exact interpretation of a signed correlation as an erased coordinate integral. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open PackedNat DickmanNat ProfileInt

noncomputable def coeff (neg : Bool) (u : Basis) (i : ℕ) :=
  (signedPart neg (baseNum u i):ℝ) / baseDen

noncomputable def terms (neg : Bool) (r a : ℕ) (v : Basis) :=
  ∑ u : Basis, coeff neg u (r+a) * splitTerm u v a

noncomputable def endpointWt (upper : Bool) (M i : ℕ) :=
  (digit upper M i : ℝ) / 2^176

noncomputable def piece (V : FiberWeight) (neg : Bool) (s : Fin 3) (r : ℕ) (v : Basis) :=
  ∑ a ∈ range N, if r+a < N ∧ shell (r+a) = s then
    V (ceiling s) a * terms neg r a v else 0

noncomputable def sumPiece (V : FiberWeight) (neg : Bool) (s : Fin 3) (r : ℕ) (v : Basis) :=
  ∑ t : Fin 3, if t ≤ s then piece V neg t r v else 0

theorem terms_eq (r a : ℕ) (v : Basis) :
    terms false r a v - terms true r a v = extraCoeff r a v := by
  rw [terms,terms,extraCoeff,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  have h := congrArg (fun n : ℤ => (n:ℝ)) (signedPart_sub (baseNum u (r+a)))
  simp only [Int.cast_sub,Int.cast_natCast] at h
  rw [← sub_mul,coeff,coeff,← sub_div,h,baseNum_correct]

theorem terms_nonneg (neg : Bool) (r a : ℕ) (v : Basis) : 0 ≤ terms neg r a v := by
  exact sum_nonneg fun _ _ => mul_nonneg (by unfold coeff; positivity) (splitTerm_nonneg _ _ _)

theorem weight_real (upper : Bool) (s : Fin 3) {e : ℕ} (he : e ≤ 6) (a : ℕ) :
    (weight upper s e a:ℝ)/(2^176*D^6:ℝ) = endpointWt upper (ceiling s) a * t a ^ e := by
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr D_pos
  have heq : (D:ℝ)^6 = (D:ℝ)^e * D^(6-e) := by rw [← pow_add,Nat.add_sub_of_le he]
  rw [weight,field,endpointWt,t_eq]
  push_cast
  rw [heq,div_pow]
  field_simp

theorem corr_real (upper neg : Bool) (s : Fin 3) (u v : Basis) (r : ℕ) :
    (ways u v:ℝ) * totalCorr upper neg s u (erased u v) r / denom =
      ∑ a ∈ range N, if r+a < N ∧ shell (r+a) = s then
        endpointWt upper (ceiling s) a * (coeff neg u (r+a) * splitTerm u v a) else 0 := by
  rw [totalCorr,Nat.cast_sum,mul_sum,sum_div]
  apply sum_congr rfl
  intro a _
  by_cases h : r+a < N ∧ shell (r+a) = s
  · rw [ite_eq_left h.1,ite_eq_left h,sample,ite_eq_left h.2,Nat.cast_mul,splitTerm_eq,
      denom,coeff,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
    have he := weight_real upper s (erased_le u v) a
    calc
      _ = (signedPart neg (baseNum u (r+a)):ℝ) / baseDen *
          ((ways u v:ℝ) * ((weight upper s (erased u v) a:ℝ)/(2^176*D^6:ℝ))) := by
            simp only [div_eq_mul_inv,mul_inv_rev]
            ring
      _ = _ := by rw [he]; ring
  · rw [ite_eq_right h]
    by_cases hr : r+a < N
    · simp [hr, sample,show shell (r+a) ≠ s from fun e => h ⟨hr,e⟩]
    · simp [hr]

theorem row_real (upper neg : Bool) (s : Fin 3) (r : ℕ) (v : Basis) :
    (exactRow upper neg s v r:ℝ)/denom = piece (endpointWt upper) neg s r v := by
  rw [exactRow,Nat.cast_sum,sum_div]
  simp only [Nat.cast_mul,corr_real]
  rw [sum_comm,piece]
  apply sum_congr rfl
  intro a _
  by_cases h : r+a < N ∧ shell (r+a) = s
  · simp only [h,and_self,ite_true,terms,mul_sum]
  · simp [h]

theorem num_real (upper neg : Bool) (s : Fin 3) (v : Basis) {r : ℕ} (hr : r < N) :
    (PackedNat.get lane (num upper neg s v) r:ℝ)/denom = sumPiece (endpointWt upper) neg s r v := by
  rw [num_get _ _ _ _ hr,exactNum,Nat.cast_sum,sum_div,sumPiece]
  apply sum_congr rfl
  intro i _
  split
  · exact row_real _ _ _ _ _
  · simp

end Physical186.FiberTable
end

section
/-! Both outward enclosures and the exact lower-coordinate replacement
use the same four nonnegative integer tables. -/

open PrimeGap186 Finset

namespace Physical186.FiberTable
open PackedNat DickmanNat ProfileInt

def scaled (upper neg : Bool) (s : Fin 3) (v : Basis) (r : ℕ) : ℕ :=
  PackedNat.get lane (num upper neg s v) r

noncomputable def reference (M a : ℕ) := ratio M a * g a

theorem piece_mono {U V : FiberWeight}
    (h : ∀ s a, U (ceiling s) a ≤ V (ceiling s) a)
    (neg : Bool) (s : Fin 3) (r : ℕ) (v : Basis) :
    sumPiece U neg s r v ≤ sumPiece V neg s r v := by
  exact sum_le_sum fun t _ => by
    split
    · exact sum_le_sum fun a _ => by
        split
        · exact mul_le_mul_of_nonneg_right (h t a) (terms_nonneg _ _ _ _)
        · exact le_rfl
    · exact le_rfl

theorem difference_real (V : FiberWeight) (s : Fin 3) (r : ℕ) (v : Basis) :
    sumPiece V false s r v - sumPiece V true s r v =
      newPrefixCoeff V s r v / (trialMesh:ℝ) := by
  rw [sumPiece,sumPiece,← sum_sub_distrib,newPrefixCoeff,sum_div]
  apply sum_congr rfl
  intro i _
  split
  · rw [piece,piece,← sum_sub_distrib,newFiberCoeff,sum_div]
    apply sum_congr rfl
    intro a _
    split
    · rw [← mul_sub,terms_eq]
      have h := mesh_pos.ne'
      field_simp
    · simp
  · simp

theorem reference_eq (s : Fin 3) (r : ℕ) (v : Basis) :
    newPrefixCoeff reference s r v = prefixCoeff s r v := by
  rw [newPrefixCoeff,prefixCoeff]
  apply sum_congr rfl
  intro i _
  split
  · rw [newFiberCoeff,fiberCoeff]
    apply sum_congr rfl
    intro a _
    split
    · rename_i h
      rw [outerCap,h.2,reference,ratio]
      have hm := mesh_pos.ne'
      field_simp
    · rfl
  · rfl

theorem sample_eq (s : Fin 3) (v : Basis) {r : ℕ} (hr : r < N) :
    newPrefixCoeff W s r v / (trialMesh:ℝ) =
    ((scaled false false s v r:ℝ) - scaled false true s v r) / denom := by
  rw [scaled,scaled,sub_div,num_real _ _ _ _ hr,num_real _ _ _ _ hr,difference_real]
  rfl

theorem actual_bounds (s : Fin 3) (v : Basis) {r : ℕ} (hr : r < N) :
    ((scaled false false s v r:ℝ) - scaled true true s v r) / denom ≤
      prefixCoeff s r v / (trialMesh:ℝ) ∧
    prefixCoeff s r v / (trialMesh:ℝ) ≤
      ((scaled true false s v r:ℝ) - scaled false true s v r) / denom := by
  have hlo : ∀ s a, endpointWt false (ceiling s) a ≤ reference (ceiling s) a :=
    fun s a => (digit_bounds (ceiling_pos s) (ceiling_top s) a).1
  have hhi : ∀ s a, reference (ceiling s) a ≤ endpointWt true (ceiling s) a :=
    fun s a => (digit_bounds (ceiling_pos s) (ceiling_top s) a).2
  simp only [scaled,sub_div,num_real _ _ _ _ hr,← reference_eq,← difference_real]
  exact ⟨sub_le_sub (piece_mono hlo _ _ _ _) (piece_mono hhi _ _ _ _),
    sub_le_sub (piece_mono hhi _ _ _ _) (piece_mono hlo _ _ _ _)⟩

end Physical186.FiberTable
end

section
/-! Test a complete packed radial vector, including both sides of the
rounding interval, by three lane comparisons. -/

open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open FiberTable PackedNat

def center : ℕ := 2^95
def unit : ℕ := 2^54

def compare (x y : ℕ) := DickmanNat.comparePrefix 831 N N 1 0 (x,y)

def verify (s : Fin 3) (u : Basis) (x : ℕ) :=
  let d := lowField lane N x
  let L := d*denom + num false true s u * unit
  let R := DickmanNat.rep lane N * (center*denom) + num false false s u * unit
  (floorPacked 96 d (highMask lane 96 N) == 0) && compare R L &&
    compare (L + DickmanNat.rep lane N * denom) R

def Valid (s : Fin 3) (f : Basis → ℕ) : Prop :=
  ∀ u, verify s u (f u) = true

theorem compare_sound {f g : ℕ → ℕ}
    (hf : ∀ i < N, f i < 2^831) (hg : ∀ i < N, g i < 2^831)
    (h : compare (pack (2^lane) N f) (pack (2^lane) N g) = true)
    {i : ℕ} (hi : i < N) : g i ≤ f i := by
  have ht := DickmanNat.comparePrefix_sound (p := 831) (J:=N) (L:=N) (C:=0) (D:=1)
    (a:=f) (b:=g) (by simpa) (by simpa using fun i h => (hg i h).le) h hi hi
  simpa using ht

theorem width {s : Fin 3} {u : Basis} {x : ℕ} (h : verify s u x = true)
    {i : ℕ} (hi : i < N) : get lane x i < 2^96 := by
  simp only [verify,Bool.and_eq_true_iff,beq_iff_eq] at h
  have hz := get_rounded (x := lowField lane N x) (p := 96)
    (by decide : 0 < lane) (by decide) hi
  rw [h.1.1,get_lowField _ _ hi,PackedNat.get,Nat.zero_shiftRight,Nat.zero_and] at hz
  exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) hz.symm

def left (s : Fin 3) (u : Basis) (x i : ℕ) :=
  get lane x i * denom + exactNum false true s u i * unit

def right (s : Fin 3) (u : Basis) (i : ℕ) :=
  center * denom + exactNum false false s u i * unit

set_option maxRecDepth 8192 in
theorem testDigit {s : Fin 3} {u : Basis} {x : ℕ} (h : verify s u x = true)
    {i : ℕ} (hi : i < N) : left s u x i ≤ right s u i ∧ right s u i ≤ left s u x i + denom := by
  have hl (i : ℕ) (hi : i < N) : left s u x i + denom < 2^831 := by
    refine lt_of_le_of_lt (b := 2^96*denom+2^768*unit+denom) ?_ (by decide)
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ (width h hi).le)
      (Nat.mul_le_mul_right _ (exactNum_lt _ _ _ _ _).le)) _
  have hr (i : ℕ) (_ : i < N) : right s u i < 2^831 := by
    refine lt_of_le_of_lt (b := center*denom+2^768*unit) ?_ (by decide)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (exactNum_lt _ _ _ _ _).le) _
  have hL : lowField lane N x * denom + num false true s u * unit =
      pack (2^lane) N (left s u x) := by
    rw [lowField_pack,num_eq]
    simp only [pack,left,sum_mul,add_mul,sum_add_distrib]
    apply congrArg₂ Nat.add <;> exact sum_congr rfl fun _ _ => by ring
  have hR : DickmanNat.rep lane N * (center*denom) + num false false s u * unit =
      pack (2^lane) N (right s u) := by
    rw [DickmanNat.rep_eq_pack (by decide : 0 < lane),DickmanNat.pack_eq_packedNat,num_eq]
    simp only [pack,right,sum_mul,add_mul,sum_add_distrib]
    apply congrArg₂ Nat.add
    · rfl
    · exact sum_congr rfl fun _ _ => by ring
  have hE : pack (2^lane) N (left s u x) + DickmanNat.rep lane N * denom =
      pack (2^lane) N (fun i => left s u x i + denom) := by
    rw [DickmanNat.rep_eq_pack (by decide : 0 < lane),DickmanNat.pack_eq_packedNat]
    simp only [pack,add_mul,sum_add_distrib]
  simp only [verify,Bool.and_eq_true_iff,hL,hR,hE] at h
  exact ⟨compare_sound hr (fun j hj => (Nat.le_add_right _ _).trans_lt (hl j hj)) h.1.2 hi,
    compare_sound hl hr h.2 hi⟩

end Physical186.FaceMatrix
end

section
/-! A balanced sum of products of three packed vectors. The first two
coordinates are signed and encoded by translation by 2^95. The output
is still a natural number, with the compensating term proportional to
the sum of the third vector. -/

open Finset

namespace Physical186.FaceMatrix
open PackedNat



def pairDot (a b : ℕ) := 2*center^2 + a*b - (a+b)*center

theorem translated_mul {a b T : ℕ} (ha : a ≤ 2*T) (hb : b ≤ 2*T) :
    ((2*T^2+a*b-(a+b)*T:ℕ):ℤ) - (T:ℤ)^2 = ((a:ℤ)-T)*((b:ℤ)-T) := by
  have h : (a+b)*T ≤ 2*T^2 + a*b := by
    have hz : 0 ≤ (2*(T:ℤ)-a)*(2*(T:ℤ)-b) := mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast ha)) (sub_nonneg.mpr (by exact_mod_cast hb))
    have hh : ((a:ℤ)+b)*T ≤ 2*(T:ℤ)^2+a*b := by
      nlinarith only [hz, mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)]
    exact_mod_cast hh
  rw [Int.ofNat_sub h]
  push_cast
  ring

theorem pairDot_eq {a b : ℕ} (ha : a ≤ 2*center) (hb : b ≤ 2*center) :
    (pairDot a b:ℤ) - (center:ℤ)^2 = ((a:ℤ)-center)*((b:ℤ)-center) := by
  exact translated_mul ha hb

def termDot (a b c i : ℕ) :=
  pairDot (get 832 a i) (get 832 b i) * get 448 c i

def k832 : ℕ := (1 <<< 832)-1
def k448 : ℕ := (1 <<< 448)-1

def eightDot (a b c : ℕ) :=
  pairDot (a &&& k832) (b &&& k832) * (c &&& k448) +
  pairDot ((a >>> 832) &&& k832) ((b >>> 832) &&& k832) * ((c >>> 448) &&& k448) +
  pairDot ((a >>> 1664) &&& k832) ((b >>> 1664) &&& k832) * ((c >>> 896) &&& k448) +
  pairDot ((a >>> 2496) &&& k832) ((b >>> 2496) &&& k832) * ((c >>> 1344) &&& k448) +
  pairDot ((a >>> 3328) &&& k832) ((b >>> 3328) &&& k832) * ((c >>> 1792) &&& k448) +
  pairDot ((a >>> 4160) &&& k832) ((b >>> 4160) &&& k832) * ((c >>> 2240) &&& k448) +
  pairDot ((a >>> 4992) &&& k832) ((b >>> 4992) &&& k832) * ((c >>> 2688) &&& k448) +
  pairDot ((a >>> 5824) &&& k832) ((b >>> 5824) &&& k832) * ((c >>> 3136) &&& k448)

theorem eightDot_eq (a b c : ℕ) :
    eightDot a b c = ∑ i ∈ range 8, termDot a b c i := by
  simp only [sum_range_succ,sum_range_zero,Nat.zero_add]
  rfl

def treeDot : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, b, c => eightDot a b c
  | k+1, n, a, b, c =>
    if n = 1 then eightDot a b c else
    let l := n/2
    treeDot k l (lowField 6656 l a) (lowField 6656 l b) (lowField 3584 l c) +
    treeDot k (n-l) (a >>> (6656*l)) (b >>> (6656*l)) (c >>> (3584*l))

set_option maxRecDepth 8192 in
theorem treeDot_eq {k n : ℕ} (hn : 0 < n) (hk : n ≤ 2^k) (a b c : ℕ) :
    treeDot k n a b c = ∑ i ∈ range (8*n), termDot a b c i := by
  induction k generalizing n a b c with
  | zero =>
    rw [pow_zero] at hk
    rw [show n=1 by omega,mul_one,treeDot,eightDot_eq]
  | succ k ih =>
    rw [treeDot]
    split
    · subst n
      rw [mul_one,eightDot_eq]
    rw [pow_succ] at hk
    dsimp only
    let l := n/2
    rw [ih (show 0 < l by unfold l;omega) (by unfold l;omega),
        ih (show 0 < n-l by unfold l;omega) (by unfold l;omega),
        show 8*n = 8*l+8*(n-l) by unfold l;omega,sum_range_add]
    have h₁ (x : ℕ) : lowField 6656 l x = lowField 832 (8*l) x := by
      rw [lowField,lowField,show 6656*l=832*(8*l) by omega]
    have h₂ : lowField 3584 l c = lowField 448 (8*l) c := by
      rw [lowField,lowField,show 3584*l=448*(8*l) by omega]
    apply congrArg₂ Nat.add
    · refine sum_congr rfl fun i hi => ?_
      change termDot (lowField 6656 l a) (lowField 6656 l b) (lowField 3584 l c) i = _
      rw [termDot,h₁,h₁,h₂,get_lowField _ _ (mem_range.mp hi),
        get_lowField _ _ (mem_range.mp hi),get_lowField _ _ (mem_range.mp hi),termDot]
    · refine sum_congr rfl fun i _ => ?_
      change termDot (a >>> (6656*l)) (b >>> (6656*l)) (c >>> (3584*l)) i = _
      simp only [termDot,PackedNat.get,Nat.mul_add,← Nat.mul_assoc,Nat.shiftRight_add]

end Physical186.FaceMatrix
end

section
namespace Physical186.FaceCache

def sharedWeight := (append 12283 (append 3070 WeightP0
 (append 3071 WeightP1
 WeightP2))
 (append 36849 (append 12283 WeightP3
 WeightP4)
 (append 24566 WeightP5
 WeightP6)))

end Physical186.FaceCache
end

section
/-! One rational evaluation per cell. Subsequent powers use bit masks. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset

namespace Physical186.ProfileInt
open DickmanNat AngularLists PackedNat

def alpha : ℕ := 17911241978134623492759374431534382791366496881928650718574616

def fineBase (i y : ℕ) : ℕ :=
  ((1 <<< 224)*S*y*(U i)^2) / (2^96*(V i)^2*zFixed)

def basic (s : Window) : ℕ :=
  mapFields 97 448 fineBase 17 (s.n) 0 (grid (s.cap) (2^96) 97 (s.n)).1

def fine (s : Window) : ℕ → ℕ
  | 0 => basic s
  | e+1 => midpointMul 448 (s.n) 17 alpha 221 (fine s e)

def packedInput : Window → ℕ → ℕ := fun s e =>
  floorPacked 16 (fine s e) (highMask 448 16 (s.n))

def fast : Inputs := fun s => packedInput (outerWindow s)

def fastRow (s : Fin 3) (off n : ℕ) : ℤ :=
  ∑ σ ∈ trialMergedSignatures, shellDot (generate fast) σ s off n

theorem of_fast
    (h : Accurate fast)
    (hl : (23685317817:ℤ) * denominator ≤
      (fastRow 0 0 89197 + fastRow 1 89197 6402 + fastRow 2 95599 2665)*10^24)
    (hu : (fastRow 0 0 89197 + fastRow 1 89197 6402 + fastRow 2 95599 2665)*10^24 ≤
      (23685317861:ℤ) * denominator) :
    (23685317816:ℝ) / 10^24 ≤ trialIH ∧ trialIH ≤ (23685317890:ℝ) / 10^24 := by
  apply trialIH_of_inputs h
  · simpa only [fastRow,numerator,sum_add_distrib] using hl
  · simpa only [fastRow,numerator,sum_add_distrib] using hu

end Physical186.ProfileInt
end

section
/-! Directed rounding for the shared input and midpoint multiplier. -/

open PrimeGap186 Finset

namespace Physical186.ProfileInt
open DickmanNat AngularLists PackedNat

def seed (s : Window) (i : ℕ) := fineBase i (mass (s.cap) (2^96) i).1

noncomputable def fraction (s : Window) (e i : ℕ) : ℝ :=
  (PackedNat.get 448 (fine s e) i : ℝ) / 2^224

noncomputable def slope (i : ℕ) : ℝ := ((2*i+1:ℕ)*alpha : ℕ) / (2^221:ℝ)

theorem bias_half {n : ℕ} (hn : N ≤ 2*n) : bias ≤ (n:ℝ) /(2*S) := by
  have hn' : (N:ℝ) ≤ 2*n := by exact_mod_cast hn
  have hs : 4*(S:ℝ) ≤ Zup := by
    rw [zFixed_eq]
    exact_mod_cast (by decide : 4*S ≤ zFixed)
  rw [bias,← div_self Zup_real_pos.ne',← sub_div,
    div_le_div_iff₀ Zup_real_pos (by have := S_real_pos; positivity)]
  calc
    _ ≤ (2*n:ℝ)*(2*S) := mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add'.mpr (z_bounds.2.trans (add_le_add le_rfl hn')))
      (mul_nonneg (by norm_num) S_real_pos.le)
    _ = (n:ℝ)*(4*S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

theorem slope_error {i : ℕ} (hi : i < N) :
    slope i ≤ t i ∧ t i - slope i ≤ (2*N:ℝ) / 2^221 := by
  have hi' : (i:ℝ) < 98264 := by exact_mod_cast hi
  have hj : (i:ℝ) ≤ 98263 := by exact_mod_cast (show i ≤ 98263 by exact Nat.le_of_lt_succ hi)
  have := Nat.cast_nonneg (α := ℝ) i
  rw [t_eq]
  norm_num [slope,D,T,alpha,N]
  constructor <;> linarith

theorem seed_floor (s : Window) (i : ℕ) :
    let v := ideal (s.cap) 0 i * (1-bias) * 2^224
    (seed s i:ℝ) ≤ v ∧ v ≤ (seed s i:ℝ)+1 := by
  let y := (mass (s.cap) (2^96) i).1
  let u := (1 <<< 224)*S*y*(U i)^2
  let d := 2^96*(V i)^2*Zup
  have hd : 0 < d := by
    have := V_pos i
    have := Zup_pos
    unfold d
    positivity
  have h : ideal (s.cap) 0 i * (1-bias) * 2^224 = (u:ℝ) / d := by
    have hz := Z_pos
    have hz' := Zup_real_pos
    have hv : 0 < (V i:ℝ) := Nat.cast_pos.mpr (V_pos i)
    rw [bias,sub_sub_cancel,ideal,kernel,g_eq,down,← Z,pow_zero,mul_one,div_pow]
    dsimp only [u,d,y]
    rw [Nat.shiftLeft_eq,one_mul]
    push_cast
    field_simp
    ring
  dsimp only
  rw [h,seed,fineBase,← zFixed_eq]
  exact div_loss _ _ hd

theorem seed_bound (s : Window) (i : ℕ) :
    let u := (seed s i:ℝ)/2^224
    u ≤ ideal (s.cap) 0 i ∧
    ideal (s.cap) 0 i - u ≤ ideal (s.cap) 0 i*bias + 1/2^224 := by
  obtain ⟨hl,hu⟩ := seed_floor s i
  dsimp only
  constructor
  · rw [div_le_iff₀ (by positivity : (0:ℝ)<2^224)]
    exact hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (ideal_nonneg _ _ _) (sub_le_self _ bias_nonneg)) (by positivity))
  · have hv : ideal (s.cap) 0 i * (1-bias) ≤ (seed s i:ℝ)/2^224 + 1/2^224 := by
      rw [← add_div,le_div_iff₀ (by positivity : (0:ℝ)<2^224)]
      exact hu
    linarith only [hv]

theorem stop_pos (s : Window) : 0 < s.n := by have h := s.lower; unfold N at h; omega
theorem stop_bits (s : Window) : s.n ≤ 2^17 := (s.upper).trans (by decide)

theorem basic_eq (s : Window) : basic s = PackedNat.pack (2^448) (s.n) (seed s) := by
  rw [basic,mapFields_eq (stop_pos s) (stop_bits s),PackedNat.pack,PackedNat.pack]
  apply sum_congr rfl
  intro i hi
  have hh := grid_digit (s.capPos) (s.capLe)
    (by decide : 2^96 < (2:ℕ)^97) (by decide) (mem_range.mp hi)
  have he := congrArg Prod.fst hh
  dsimp only at he ⊢
  rw [zero_add,he,seed]

end Physical186.ProfileInt
end

section
/-! One multiplication and downward rounding, all lanes in parallel. -/

open PrimeGap186 Finset

namespace Physical186.ProfileInt
open DickmanNat AngularLists PackedNat

theorem ideal_le {s : Window} {e i : ℕ} (hi : i < s.n) (he : e ≤ 12) :
    ideal (s.cap) e i ≤ 2 := by
  have hi' := single_le_sum (f := ideal (s.cap) e)
    (fun _ _ => ideal_nonneg _ _ _) (mem_range.mpr hi)
  exact hi'.trans ((ideal_sum s e).trans (capFactor_le he))

theorem fraction_nonneg (s : Window) (e i : ℕ) : 0 ≤ fraction s e i := by
  unfold fraction
  positivity

theorem fraction_base (s : Window) {i : ℕ} (hi : i < s.n) :
    fraction s 0 i = (seed s i:ℝ) / 2^224 := by
  have hfit (j : ℕ) (hj : j < s.n) : seed s j < 2^448 := by
    have h := (seed_bound s j).1.trans (ideal_le hj (by decide))
    rw [div_le_iff₀ (by positivity : (0:ℝ)<2^224)] at h
    have hh : seed s j ≤ 2*2^224 := by exact_mod_cast h
    exact hh.trans_lt (by decide)
  rw [fraction,fine,basic_eq,get_pack hi _ hfit]

theorem fraction_step (s : Window) {e : ℕ}
    (he : e ≤ 12) (h : ∀ j < s.n, fraction s e j ≤ ideal (s.cap) e j)
    {i : ℕ} (hi : i < s.n) :
    fraction s (e+1) i ≤ fraction s e i * slope i ∧
    fraction s e i * slope i ≤ fraction s (e+1) i + 1 / 2^224 := by
  have hf (j : ℕ) (hj : j < s.n) :
      PackedNat.get 448 (fine s e) j * ((2*j+1)*alpha) < 2^448 := by
    have hv := (h _ hj).trans (ideal_le hj he)
    rw [fraction,div_le_iff₀ (by positivity : (0:ℝ)<2^224)] at hv
    have hv' : PackedNat.get 448 (fine s e) j ≤ 2*2^224 := by exact_mod_cast hv
    have hu : 2*j+1 ≤ 2*N := by have := s.upper; omega
    exact (Nat.mul_le_mul hv' (Nat.mul_le_mul_right alpha hu)).trans_lt (by decide)
  have hd := div_loss (PackedNat.get 448 (fine s e) i * ((2*i+1)*alpha)) (2^221) (by decide)
  rw [fraction,fine,midpointMul_get (stop_bits s) (by decide) (by decide) hi hf,fraction,slope]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hd
  rw [div_mul_div_comm,mul_comm (2^224:ℝ),← div_div,← add_div]
  exact ⟨div_le_div_of_nonneg_right hd.1 (by positivity),
    div_le_div_of_nonneg_right hd.2 (by positivity)⟩

theorem ideal_step (c e i : ℕ) : ideal c (e+1) i = ideal c e i * t i := by
  rw [ideal,ideal,pow_succ,mul_assoc]

theorem fraction_le (s : Window) {e : ℕ} (he : e ≤ 12) :
    ∀ j < s.n, fraction s e j ≤ ideal (s.cap) e j := by
  induction e with
  | zero =>
    intro i hi
    rw [fraction_base s hi]
    exact (seed_bound _ _).1
  | succ e ih =>
    intro i hi
    have hh := ih (by omega)
    apply (fraction_step s (by omega) hh hi).1.trans
    rw [ideal_step]
    exact mul_le_mul (hh i hi) (slope_error (hi.trans_le (s.upper))).1
      (by unfold slope; positivity) (ideal_nonneg _ _ _)

end Physical186.ProfileInt
end

section
/-! Accumulated loss for the successive midpoint multiplications. -/

open PrimeGap186 Finset

namespace Physical186.ProfileInt
open DickmanNat AngularLists PackedNat

noncomputable def Δ (s : Window) (e : ℕ) :=
  ∑ i ∈ range (s.n), (ideal (s.cap) e i - fraction s e i)

theorem Δ_zero (s : Window) :
    Δ s 0 ≤ (s.n:ℝ)/(2*S) + (s.n:ℝ) / 2^224 := by
  unfold Δ
  calc
    _ ≤ ∑ i ∈ range (s.n), (ideal (s.cap) 0 i * bias + 1/2^224) := by
      apply sum_le_sum
      intro i hi
      rw [fraction_base s (mem_range.mp hi)]
      exact (seed_bound s i).2
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul,mul_one_div]
      have hu : (∑ i ∈ range (s.n), ideal (s.cap) 0 i) ≤ 1 := by
        simpa only [capFactor,pow_zero] using ideal_sum s 0
      exact add_le_add ((mul_le_of_le_one_left bias_nonneg hu).trans (bias_half (s.lower)))
        le_rfl

theorem Δ_step (s : Window) (e : ℕ) (he : e ≤ 12) :
    Δ s (e+1) ≤ Δ s e * (21/20) + capFactor e * ((2*N:ℝ)/2^221) +
      (s.n:ℝ)/2^224 := by
  have hle := fraction_le s he
  calc
    _ ≤ ∑ i ∈ range (s.n),
        ((ideal (s.cap) e i - fraction s e i) * (21/20) +
          ideal (s.cap) e i * ((2*N:ℝ)/2^221) + 1/2^224) := by
      refine sum_le_sum ?_
      intro i hi
      have hi' := mem_range.mp hi
      have hn := hi'.trans_le (s.upper)
      have h₀ := mul_le_mul_of_nonneg_left (t_le hn) (sub_nonneg.mpr (hle i hi'))
      have h₁ := mul_le_mul_of_nonneg_left (slope_error hn).2 (fraction_nonneg s e i)
      have h₂ := mul_le_mul_of_nonneg_right (hle i hi') (show 0 ≤ (2*N:ℝ)/2^221 by positivity)
      have h₃ := (fraction_step s he hle hi').2
      rw [ideal_step]
      linarith only [h₀,h₁,h₂,h₃]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,sum_const,card_range,
        nsmul_eq_mul,mul_one_div]
      exact add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (ideal_sum _ _) (by positivity))) le_rfl

noncomputable def err (s : Window) (e : ℕ) :=
  (s.n:ℝ)/(2*S) + ((e:ℝ)+1)*(s.n:ℝ)/2^224 + e*((2*N:ℝ)/2^221)

theorem Δ_le (s : Window) {e : ℕ} (he : e ≤ 12) :
    Δ s e ≤ err s e * capFactor e := by
  induction e with
  | zero => simpa [err,capFactor] using Δ_zero s
  | succ e ih =>
    have he' : e ≤ 12 := by omega
    apply (Δ_step s e he').trans
    have h₀ := mul_le_mul_of_nonneg_right (ih he') (show (0:ℝ) ≤ 21/20 by norm_num)
    have h₁ : capFactor e ≤ capFactor (e+1) := by
      unfold capFactor
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ (2*N:ℝ)/2^221 by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (capFactor_ge (e+1))
      (show (0:ℝ) ≤ (s.n:ℝ)/2^224 by positivity)
    rw [one_mul] at h₃
    apply (add_le_add (add_le_add h₀ h₂) h₃).trans
    unfold err
    rw [Nat.cast_add e 1,Nat.cast_one,capFactor_add,show capFactor 1 = 21/20 by simp [capFactor]]
    exact le_of_eq (by ring)

theorem err_le (s : Window) {e : ℕ} (he : e ≤ 12) : err s e ≤ (s.n:ℝ)/2^208 := by
  have hs : (N:ℝ) ≤ 2*s.n := by exact_mod_cast s.lower
  have hu : (e:ℝ) ≤ 12 := by exact_mod_cast he
  have hv := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (s.n))
  have hw := mul_le_mul hu hs (Nat.cast_nonneg _) (by norm_num)
  unfold err
  rw [S_real]
  norm_num only [N,Nat.cast_ofNat] at hw ⊢
  linarith only [hv,hw,Nat.cast_nonneg (α := ℝ) (s.n)]

end Physical186.ProfileInt
end

section
/-! Conversion of the higher precision midpoint powers to the convolution scale. -/

open PrimeGap186 Finset

namespace Physical186.ProfileInt
open DickmanNat AngularLists PackedNat

theorem fast_floor (s : Window) (e : ℕ) {i : ℕ} (hi : i < s.n) :
    let u := (PackedNat.get 448 (packedInput s e) i:ℝ)/2^208
    u ≤ fraction s e i ∧ fraction s e i - u ≤ 1 / 2^208 := by
  have h := div_loss (PackedNat.get 448 (fine s e) i) (2^16) (by decide)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  dsimp only
  rw [packedInput,get_rounded (by decide) (by decide) hi,fraction,
    show (2:ℝ)^224=2^16*2^208 by norm_num, ← div_div]
  refine ⟨div_le_div_of_nonneg_right h.1 (by positivity),?_⟩
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [h.2]) (by positivity)

theorem fast_loss (s : Window) {e : ℕ} (he : e ≤ 12) :
    (∑ i ∈ range (s.n), (ideal (s.cap) e i -
      (PackedNat.get 448 (packedInput s e) i:ℝ)/2^208)) ≤
      (3*(1:ℝ)-1) * (s.n:ℝ) * capFactor e / 2^208 := by
  calc
    _ ≤ ∑ i ∈ range (s.n), (ideal (s.cap) e i - fraction s e i + 1/2^208) := by
      refine sum_le_sum fun i hi => ?_
      have h := (fast_floor s e (mem_range.mp hi)).2
      linarith only [h]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul]
      have h₀ := (Δ_le s he).trans
        (mul_le_mul_of_nonneg_right (err_le s he) (capFactor_nonneg _))
      have h₁ : (s.n:ℝ) * (1/2^208) ≤ (s.n:ℝ) * (capFactor e / 2^208) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (capFactor_ge _) (by positivity))
          (Nat.cast_nonneg _)
      apply (add_le_add h₀ h₁).trans
      exact le_of_eq (by ring)

theorem packedInput_accurate : ∀ (s : Window) (e : ℕ), e ≤ 12 →
    Product s.n 1 e (inputSeries s.cap e) (packedInput s e) := by
  intro s e he
  have hc (i : Fin (s.n)) : truncate (s.n) (inputSeries (s.cap) e) i =
      ideal (s.cap) e i := ideal_coeff _ _ (i.isLt.trans_le (s.upper))
  constructor
  · intro i
    rw [hc,PackedNat.scaled]
    exact (fast_floor s e i.isLt).1.trans (fraction_le s he i i.isLt)
  · rw [ConvolutionError.mass]
    simpa only [hc,← Fin.sum_univ_eq_sum_range] using ideal_sum s e
  · rw [ConvolutionError.mass]
    simp only [Pi.sub_apply,hc,PackedNat.scaled]
    simpa only [Nat.cast_one,← Fin.sum_univ_eq_sum_range] using fast_loss s he

theorem fast_accurate : Accurate fast := fun s => packedInput_accurate (outerWindow s)

end Physical186.ProfileInt
end

section
open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset

namespace Physical186.ProfileInt
open DickmanNat AngularLists

def byExp : Inputs := fun s => memo (fast s)

theorem byExp_eq : byExp = fast := funext fun s => memo_id (fast s)

def byExpRow (s : Fin 3) (off n : ℕ) : ℤ :=
  ∑ σ ∈ trialMergedSignatures, shellDot (generate byExp) σ s off n

theorem fastRow_eq (s : Fin 3) (off n : ℕ) :
    fastRow s off n = byExpRow s off n := by
  rw [byExpRow,byExp_eq]
  rfl

end Physical186.ProfileInt
end

section
/-! Share identical angular factors and the seven powers used across signatures. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset

namespace Physical186.ProfileInt
open DickmanNat AngularLists PackedNat

def parts : List (List ℕ) :=
  [[],[2],[2,2],[2,2,2],[2,2,2,2],[2,2,2,2,2],
    [2,2,2,2,2,2],[2,2,2,2,3],[2,2,2,2,4],[2,2,2,3],[2,2,2,3,3],[2,2,2,4],
    [2,2,2,5],[2,2,2,6],[2,2,3],[2,2,3,3],[2,2,3,4],[2,2,3,5],
    [2,2,4],[2,2,4,4],[2,2,5],[2,2,6],[2,2,7],[2,2,8],
    [2,3],[2,3,3],[2,3,3,3],[2,3,3,4],[2,3,4],[2,3,5],
    [2,3,6],[2,3,7],[2,4],[2,4,4],[2,4,5],[2,4,6],
    [2,5],[2,5,5],[2,6],[2,7],[2,8],[2,9],
    [2,10],[3],[3,3],[3,3,3],[3,3,3,3],[3,3,4],
    [3,3,5],[3,3,6],[3,4],[3,4,4],[3,4,5],[3,5],
    [3,6],[3,7],[3,8],[3,9],[4],[4,4],
    [4,4,4],[4,5],[4,6],[4,7],[4,8],[5],
    [5,5],[5,6],[5,7],[6],[6,6],[7],
    [8],[9],[10],[11],[12]]

def cached (f : List ℕ → ℕ) (b : List ℕ) : List (List ℕ) → ℕ
  | [] => f b
  | u::v => if b = u then f u else cached f b v

theorem cached_eq (f : List ℕ → ℕ) (b : List ℕ) (l : List (List ℕ)) :
    cached f b l = f b := by
  induction l with
  | nil => rfl
  | cons u v ih =>
    rw [cached, ih]
    split
    · congr
      exact Eq.symm (by assumption)
    · rfl

def shared (n : ℕ) (X : ℕ → ℕ) (b : List ℕ) : ℕ :=
  let a := memo (fun j => binaryPower n (X 0) 6 (40-j)) b.length
  if b = [] then a else roundedMul 448 208 n a (product n X b.reverse)

theorem shared_eq (n : ℕ) (X : ℕ → ℕ) : shared n X = output n X := by
  funext b
  rw [shared,memo_id]
  rfl

def rows : Rows :=
  fun s σ => combine 448 (stop s) (blocks σ) (multiplicity 40 σ)
    (fun b => cached (shared (stop s) (byExp s)) b parts)

theorem rows_eq : rows = generate byExp := by
  funext s σ
  simp only [rows,cached_eq,shared_eq,generate]

def blockRow (s : Fin 3) (off n : ℕ) : ℤ :=
  ∑ σ ∈ trialMergedSignatures, shellDot rows σ s off n

theorem fastRow_eq_blockRow (s : Fin 3) (off n : ℕ) :
    fastRow s off n = blockRow s off n := by
  rw [fastRow_eq,blockRow,rows_eq]
  rfl

end Physical186.ProfileInt
end

section
/-! The same 77 normalized angular factors for the 39-coordinate face. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset Polynomial

namespace Physical186.FaceAngular
open DickmanNat ProfileInt AngularLists PackedNat

variable {n : ℕ}

def faceProduct (n : ℕ) (X : ℕ → ℕ) (b : List ℕ) : ℕ :=
  let a := memo (fun j => binaryPower n (X 0) 6 (39-j)) b.length
  if b = [] then a else roundedMul 448 208 n a (product n X b.reverse)

theorem faceProduct_ok {X : ℕ → ℕ} {F : ℕ → ℝ[X]}
    (hx : ∀ e, e ≤ 12 → Product n 1 e (F e) (X e))
    {b : List ℕ} (hb : b.length ≤ 6) (he : b.sum ≤ 12) :
    Product n 39 b.sum (component 39 F b) (faceProduct n X b) := by
  have hp := binaryPower_ok (hx 0 (by decide))
    (m := 39-b.length) (k := 6) (by omega) (by norm_num; omega)
  by_cases h : b = []
  · subst b
    simpa only [List.length_nil,List.sum_nil,Nat.sub_zero,faceProduct,memo_id,ite_true,component,
      List.map_nil,List.prod_nil,mul_one] using hp
  · have hv := product_ok hx (b := b.reverse) (by simpa) (by simpa using he)
    rw [List.length_reverse,List.sum_reverse,List.map_reverse,List.prod_reverse] at hv
    have hh := hp.mul hv (by omega)
    rw [Nat.sub_add_cancel (by omega : b.length ≤ 39),zero_add] at hh
    rw [faceProduct,memo_id,ite_eq_right h,component]
    exact hh

theorem to_forty {e x : ℕ} {P : ℝ[X]} (h : Product n 39 e P x) :
    Product n 40 e P x := by
  refine ⟨h.below,h.bound,h.loss.trans ?_⟩
  have hh : (3*((39:ℕ):ℝ)-1) ≤ 3*((40:ℕ):ℝ)-1 := by norm_num
  gcongr
  exact capFactor_nonneg _

def input (M : ℕ) (h : 0 < M ∧ M ≤ 68225) : Window :=
  ⟨M,N,h.1,h.2,by decide,le_rfl⟩

def productRow (M : ℕ) (h : 0 < M ∧ M ≤ 68225) (σ : Multiset ℕ) :=
  let X := memo (packedInput (input M h))
  combine 448 N (blocks σ) (multiplicity 39 σ)
    (fun b => cached (faceProduct N X) b parts)

theorem productRow_ready (M : ℕ) (h : 0 < M ∧ M ≤ 68225) :
    ∀ σ ∈ trialMergedSignatures,
      AngularRow N (contracted 39 (inputSeries M) σ) (productRow M h σ) := by
  intro σ hσ
  have ⟨hc,he⟩ := trial_angular_index_data.2.2.2 σ hσ
  have hd : σ.card ≤ 39 := hc.trans (by decide)
  have hm : (∑ b ∈ blocks σ, multiplicity 39 σ b) ≤ 40^6 := by
    rw [multiplicity_sum hd]
    exact (Nat.pow_le_pow_right (by decide) hc).trans (by decide)
  simp only [productRow,cached_eq,memo_id]
  apply angularRow_combine (F := component 39 (inputSeries M)) le_rfl he hm
  · intro i
    unfold inputSeries
    rw [contracted_patterns _ _ _ _ hd]
    simp only [finsetSum_coeff,coeff_C_mul]
  · intro b hb
    have ⟨h₁,h₂⟩ := blocks_mem hb
    have hq := faceProduct_ok (packedInput_accurate (input M h)) (h₁.trans hc) (h₂.le.trans he)
    rw [h₂] at hq
    exact to_forty hq

end Physical186.FaceAngular
end

section
/-! Same angular product using one of the verified basic arrays. -/

open PrimeGap186 Finset

namespace Physical186.FaceCache
open PackedNat ProfileInt FaceAngular AngularLists

def fine (Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | e+1 => midpointMul 448 N 17 alpha 221 (fine Y e)

def flat (Y e : ℕ) := floorPacked 16 (fine Y e) (highMask 448 16 N)

def angular (Y : ℕ) (σ : Multiset ℕ) :=
  let X := memo (flat Y)
  combine 448 N (blocks σ) (multiplicity 39 σ)
    (fun b => cached (faceProduct N X) b parts)

theorem angular_eq {M Y : ℕ} (h : 0 < M ∧ M ≤ 68225) (hY : Y = basic (input M h)) :
    angular Y = productRow M h := by
  have hh : fine Y = ProfileInt.fine (input M h) := by
    funext e
    induction e with
    | zero => exact hY
    | succ e ih =>
      rw [fine,ProfileInt.fine,ih]
      rfl
  have he : flat Y = packedInput (input M h) := by
    funext e
    rw [flat,packedInput,hh]
    rfl
  funext σ
  rw [angular,productRow,he]

end Physical186.FaceCache
end

section
/-! Multiplying two signed and one unsigned field over any interval. -/

open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open PackedNat

def tripleWindow (a b x y z : ℕ) : ℤ :=
  let Z := window 448 a (b-a) z
  let m := (b-a+7)/8
  (treeDot 14 m (x >>> (832*a)) (y >>> (832*a)) Z:ℤ) - (center:ℤ)^2 * digitSum 448 Z

theorem window_in {a n i : ℕ} (hi : i < n) (w x : ℕ) :
    get w (window w a n x) i = get w x (a+i) := by
  rw [window_pack,get_pack hi _ (fun _ _ => get_lt _ _ _)]

theorem window_out {a n i : ℕ} (hi : n ≤ i) (w x : ℕ) :
    get w (window w a n x) i = 0 := by
  rw [window_pack,get_eq_div_mod,Nat.div_eq_of_lt,Nat.zero_mod]
  exact (pack_lt _ (fun _ _ => get_lt _ _ _)).trans_le
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) hi)

theorem get_shifted (w x a i : ℕ) : get w (x >>> (w*a)) i = get w x (a+i) := by
  rw [PackedNat.get,PackedNat.get,mul_add,Nat.shiftRight_add]

set_option maxRecDepth 8192 in
theorem tripleWindow_eq {a b x y z : ℕ} (hab : a < b) (hb : b ≤ N)
    (hx : ∀ i < N, get 832 x i ≤ 2*center)
    (hy : ∀ i < N, get 832 y i ≤ 2*center)
    (hz : (∑ i ∈ range N, get 448 z i) < 2^448 - 1) :
    tripleWindow a b x y z = ∑ r ∈ Ico a b,
      ((get 832 x r:ℤ)-center)*((get 832 y r:ℤ)-center)*(get 448 z r:ℤ) := by
  let m := (b-a+7)/8
  let t := window 448 a (b-a) z
  have hm : m ≤ 2^14 := by unfold m; change b ≤ 98264 at hb; omega
  have hm₀ : 0 < m := by unfold m; omega
  have hm₁ : b-a ≤ 8*m := by unfold m; omega
  have hsub : Ico a b ⊆ range N := fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hb)
  have ht : digitSum 448 t = ∑ i ∈ range (b-a), get 448 z (a+i) := by
    have h : (∑ i ∈ Ico a b, get 448 z i) < 2^448 - 1 :=
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _).trans_lt hz
    rw [sum_Ico_eq_sum_range] at h
    rw [show t = window 448 a (b-a) z from rfl,window_pack,digitSum_pack _ h]
  let f := termDot (x >>> (832*a)) (y >>> (832*a)) t
  have hf : ∑ i ∈ range (8*m), f i = ∑ i ∈ range (b-a), f i := by
    symm
    refine sum_subset (range_mono hm₁) fun i _ hi => ?_
    rw [mem_range] at hi
    unfold f termDot t
    rw [window_out (le_of_not_gt hi),mul_zero]
  change (treeDot 14 m (x >>> (832*a)) (y >>> (832*a)) t:ℤ) - (center:ℤ)^2*digitSum 448 t = _
  rw [treeDot_eq hm₀ hm,hf,ht,sum_Ico_eq_sum_range,Nat.cast_sum,Nat.cast_sum,mul_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have hr : a+i < N := by have := mem_range.mp hi; omega
  unfold f termDot t
  rw [get_shifted,get_shifted,window_in (mem_range.mp hi),Nat.cast_mul,← sub_mul,
    pairDot_eq (hx _ hr) (hy _ hr)]

end Physical186.FaceMatrix
end

section
/-! Real interpretation of the 96-bit rounded weights. -/

open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open FiberTable PackedNat

def entry (x i : ℕ) : ℤ := (get lane x i:ℤ) - center

noncomputable def coeff (x i : ℕ) : ℝ := (entry x i:ℝ) / unit

noncomputable def q (f : Basis → ℕ) : RoundedWeight := fun _ r u => coeff (f u) r

set_option maxRecDepth 8192 in
theorem coeff_abs {s : Fin 3} {u : Basis} {x : ℕ} (h : verify s u x = true)
    {i : ℕ} (hi : i < N) : |coeff x i| ≤ 10^13 := by
  have hh : (get lane x i:ℝ) < 2^96 := by exact_mod_cast width h hi
  have hn := Nat.cast_nonneg (α:=ℝ) (get lane x i)
  simp only [coeff,entry,Int.cast_sub,Int.cast_natCast,unit,center,Nat.cast_pow,Nat.cast_ofNat]
  rw [abs_le]
  constructor <;> linarith only [hh,hn]

set_option maxRecDepth 8192 in
theorem coeff_approx {s : Fin 3} {u : Basis} {x : ℕ} (h : verify s u x = true)
    {i : ℕ} (hi : i < N) : |coeff x i - newPrefixCoeff W s i u / (trialMesh:ℝ)| ≤ 1/2^54 := by
  obtain ⟨hl,hr⟩ := testDigit h hi
  have hl' := Nat.cast_le (α:=ℝ) |>.mpr hl
  have hr' := Nat.cast_le (α:=ℝ) |>.mpr hr
  simp only [left,right,Nat.cast_add,Nat.cast_mul] at hl' hr'
  have hd : (0:ℝ) < denom := Nat.cast_pos.mpr denom_pos
  have hu : (0:ℝ) < unit := Nat.cast_pos.mpr (by decide)
  have hu' : (unit:ℝ) = 2^54 := by norm_num [unit]
  rw [sample_eq s u hi,FiberTable.scaled,FiberTable.scaled,num_get _ _ _ _ hi,num_get _ _ _ _ hi,
    coeff,entry,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,← hu',abs_le]
  constructor <;> field_simp <;> linarith only [hl',hr',hd]

end Physical186.FaceMatrix
end

section
open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open PackedNat FaceCache

def term (F : Basis → ℕ) (Y a b : ℕ) (i j : Basis) :=
  tripleWindow a b (F i) (F j) (angular Y (merge (i,j)))

def weighted (F : Basis → ℕ) (Y a b : ℕ) (i j : Basis) :=
  if i < j then 2 * term F Y a b i j
  else if i=j then term F Y a b i j else 0

def line (F : Basis → ℕ) (Y a b : ℕ) (i : Basis) :=
  ∑ j : Basis, weighted F Y a b i j

def full (F : Basis → ℕ) (Y a b : ℕ) :=
  ∑ i : Basis, line F Y a b i

end Physical186.FaceMatrix
end

section
/-! Error transfer between the rounded radial matrix and each angular block. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset

namespace Physical186.FaceMatrix
open PackedNat FaceCache FiberTable FaceAngular

variable {M : ℕ} (h : 0 < M ∧ M ≤ 68225) {Y : ℕ}
  (hY : Y = ProfileInt.basic (input M h))
  {s : Fin 3} {F : Basis → ℕ} (hF : Valid s F)
  {a b : ℕ} (ha : a < b) (hb : b ≤ N)

include hY hF ha hb in
theorem term_real (i j : Basis) :
    (∑ r ∈ Ico a b, q F s r i * q F s r j *
      (get 448 (angular Y (merge (i,j))) r:ℝ)) = (term F Y a b i j:ℝ) / (unit:ℝ)^2 := by
  have hz := (productRow_ready M h (merge (i,j)) (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)).small
    |>.trans_lt (by decide : 40^6*(2*2^208) < (2:ℕ)^448-1)
  have hx (u : Basis) (r : ℕ) (hr : r < N) :
      get 832 (F u) r ≤ 2*center :=
    (width (hF u) hr).le.trans (by decide)
  rw [term,angular_eq h hY,tripleWindow_eq ha hb (hx i) (hx j) hz,Int.cast_sum,sum_div]
  refine sum_congr rfl fun r hr => ?_
  unfold q coeff entry
  push_cast
  ring

include hY hF ha hb in
theorem term_symm (i j : Basis) : term F Y a b i j = term F Y a b j i := by
  have h₁ := term_real h hY hF ha hb i j
  have h₂ := term_real h hY hF ha hb j i
  have hσ : merge (i,j) = merge (j,i) := add_comm _ _
  have hd : (unit:ℝ)^2 ≠ 0 := by norm_num [unit]
  rw [hσ] at h₁
  apply Int.cast_injective (α := ℝ)
  apply (div_left_inj₀ hd).mp
  rw [← h₁,← h₂]
  exact sum_congr rfl fun _ _ => congrArg (· * _) (mul_comm _ _)

include hY hF ha hb in
theorem full_pair : full F Y a b = ∑ i : Basis, ∑ j : Basis, term F Y a b i j := by
  let w := weighted F Y a b
  let p := term F Y a b
  have hs (i j : Basis) : w i j + w j i = 2 * p i j := by
    have hr : p j i = p i j := term_symm h hY hF ha hb j i
    change (if i < j then 2*p i j else if i=j then p i j else 0) +
      (if j < i then 2*p j i else if j=i then p j i else 0) = _
    rw [hr]
    rcases lt_trichotomy i j with hlt|he|hgt
    · simp [hlt,not_lt_of_ge hlt.le,hlt.ne']
    · subst j; simp [two_mul]
    · simp [hgt,not_lt_of_ge hgt.le,hgt.ne']
  have ht : (∑ i, ∑ j, w i j) + (∑ j, ∑ i, w i j) = 2 * ∑ i, ∑ j, p i j := by
    simp only [← sum_add_distrib,mul_sum,hs]
  rw [sum_comm (f := w)] at ht
  change ∑ i, ∑ j, w i j = ∑ i, ∑ j, p i j
  rw [sum_comm]
  omega

noncomputable def convert (v : ℤ) :=
  40 * (trialMesh:ℝ) / (ProfileInt.zFixed:ℝ) * ((v:ℝ)/(unit:ℝ)^2)

include hY hF ha hb in
theorem full_real : roundedApprox (q F) (angular Y) a b s = convert (full F Y a b) := by
  rw [roundedApprox,convert,full_pair h hY hF ha hb,sum_comm (s := trialMergedSignatures)]
  apply congrArg (fun x : ℝ => (40 * (trialMesh:ℝ) / (ProfileInt.zFixed:ℝ)) * x)
  let A (r : ℕ) := squareForm (q F s r)
  let X (r : ℕ) (σ : Multiset ℕ) := (get 448 (angular Y σ) r:ℝ)
  have he (r : ℕ) :
      (∑ σ ∈ trialMergedSignatures, roundedRadial (q F) s σ r * X r σ) =
        ∑ i : Basis, ∑ j : Basis, A r i j * X r (merge (i,j)) := by
    rw [← Fintype.sum_prod_type (f := fun u : Basis × Basis => A r u.1 u.2 * X r (merge u))]
    exact (sum_merged (A r) (X r)).symm
  change ∑ r ∈ Ico a b, ∑ σ ∈ trialMergedSignatures, roundedRadial (q F) s σ r * X r σ = _
  simp only [he,Int.cast_sum,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => term_real h hY hF ha hb i j

include hY hF ha hb in
theorem full_bounds {v : ℤ} (hv : full F Y a b = v) :
    (1-1/10^11)*convert v - 3/10^24 ≤ Physical186.S W M a b s ∧
    Physical186.S W M a b s ≤ (1+1/10^11)*convert v + 3/10^24 := by
  rw [← hv,← full_real h hY hF ha hb]
  refine rounded_error h hb ?_ ?_ ?_
  · rw [angular_eq h hY]
    exact productRow_ready M h
  · exact fun _ hr u => coeff_abs (hF u) ((mem_Ico.mp hr).2.trans_le hb)
  · exact fun _ hr u => coeff_approx (hF u) ((mem_Ico.mp hr).2.trans_le hb)

end Physical186.FaceMatrix
end

section
/-! Combine rows after splitting the symmetric square along its first index. -/

open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open FiberTable

def lines (F : Basis → ℕ) (Y a b k : ℕ) :=
  line F Y a b (Fin.ofNat 11 k)

theorem full_eq (F : Basis → ℕ) (Y a b : ℕ) :
    full F Y a b = ∑ k ∈ Ico 0 11, lines F Y a b k := by
  rw [full,Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range (lines F Y a b) 11]
  exact sum_congr rfl fun i _ => by
    rw [lines,show Fin.ofNat 11 i.val = i by apply Fin.ext;exact Nat.mod_eq_of_lt i.isLt]

theorem S_join (M : ℕ) (s : Fin 3) {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    S W M a c s = S W M a b s + S W M b c s := by
  rw [S,S,S,← mul_add,← sum_add_distrib]
  apply congrArg (fun r : ℝ => 40*(trialMesh:ℝ)/(trialProfileNormalizer:ℝ)*r)
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | simp_all

end Physical186.FaceMatrix
end

section
/-! Move adjacent runs inward by their nominal width difference. -/

namespace Physical186.PackedNat
open Finset

def narrowPairs (w W k x : ℕ) :=
  let m := runMask w k
  (x &&& m) + (((x >>> w) &&& m) <<< W)

def narrow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | k+1, w, W, x => narrow k (2*w) (2*W) (narrowPairs w W k x)

theorem narrow_pairs {w k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < 2^(k+1), f i < 2^w) (W : ℕ) :
    narrowPairs w W k (pack (2^w) (2^(k+1)) f) =
      pack (2^(2*w)) (2^k) (fun i => f (2*i)+f (2*i+1)*2^W) := by
  have hr (x : ℕ) (i : ℕ) : get w (x >>> w) (2*i) = get w x (2*i+1) := by
    rw [get,get,Nat.mul_add,Nat.mul_one,Nat.add_comm _ w,Nat.shiftRight_add]
  rw [narrowPairs,cutMask,cutMask,Nat.shiftLeft_eq]
  simp only [pack,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi₀ := mem_range.mp hi
  have hi₁ : 2*i+1 < 2^(k+1) := by rw [pow_succ];omega
  rw [← pack,hr,get_pack hi₁ _ hf,get_pack (show 2*i < 2^(k+1) by omega) _ hf]
  ring

theorem pair_fits {w k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < 2^(k+1), f i < 2^w) :
    ∀ i < 2^k, f (2*i)+f (2*i+1)*2^w < 2^(2*w) := by
  intro i hi
  have h₁ := hf (2*i) (by rw [pow_succ];omega)
  have h₂ := hf (2*i+1) (by rw [pow_succ];omega)
  rw [two_mul w,pow_add]
  exact (Nat.add_lt_add_right h₁ _).trans_le (by
    rw [← one_add_mul]
    exact Nat.mul_le_mul_right _ (by omega))

theorem pack_narrow {w W k : ℕ} (hw : W ≤ w) (f : ℕ → ℕ)
    (hf : ∀ i < 2^k, f i < 2^W) :
    narrow k w W (pack (2^w) (2^k) f) = pack (2^W) (2^k) f := by
  induction k generalizing w W f with
  | zero => simp [narrow,pack]
  | succ k ih =>
    have hf' : ∀ i < 2^(k+1), f i < 2^w := fun i hi =>
      (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hw)
    rw [narrow,narrow_pairs hf',ih (show 2*W ≤ 2*w by omega) _ (pair_fits hf),groupPack,pow_succ']

def resize (w W k n x : ℕ) :=
  narrow k w W (lowField w n x)

theorem resize_eq {w W k n x : ℕ} (hw : W ≤ w) (hn : n ≤ 2^k)
    (hf : ∀ i < n, get w x i < 2^W) :
    resize w W k n x = pack (2^W) n (get w x) := by
  let f (i : ℕ) := if i < n then get w x i else 0
  have h₁ (b : ℕ) : pack (2^b) n (get w x) = pack (2^b) (2^k) f := by
    rw [pack,pack]
    trans ∑ i ∈ range n, f i * (2^b)^i
    · exact sum_congr rfl fun i hi => by unfold f;rw [ite_eq_left (mem_range.mp hi)]
    · refine sum_subset (range_mono hn) fun i _ hi => ?_
      unfold f
      rw [ite_eq_right (mt mem_range.mpr hi),zero_mul]
  have h₂ (i : ℕ) (_ : i < 2^k) : f i < 2^W := by
    unfold f
    split
    · exact hf _ (by assumption)
    · exact Nat.two_pow_pos _
  rw [resize,lowField_pack,h₁,h₁,pack_narrow hw _ h₂]

theorem get_resize {w W k n x i : ℕ} (hw : W ≤ w) (hn : n ≤ 2^k)
    (hf : ∀ j < n, get w x j < 2^W) (hi : i < n) :
    get W (resize w W k n x) i = get w x i := by
  rw [resize_eq hw hn hf,get_pack hi _ hf]

end Physical186.PackedNat
end

section
/-! The two selection masks already cut off the unused high fields. -/

namespace Physical186.PackedNat

def directMask (w n b x k : ℕ) :=
  ((x >>> k) &&& DickmanNat.rep w n) * ((1 <<< b)-1)

def directProduct (w n b x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    directProduct w n b x y k + ((y &&& directMask w n b x k) <<< k)

def fastHadamard (w n b x y : ℕ) := directProduct w n b x y b

def mixedHadamard (w n bits mask x y : ℕ) := directProduct w n mask x y bits

theorem directProduct_eq {w n b x y k : ℕ} (hw : b ≤ w) (hk : k ≤ b) :
    directProduct w n b x y k = bitProduct w n b x y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw0 : 0 < w := by omega
    have hrep : DickmanNat.rep w n < (2^w)^n := by
      rw [← mul_one (DickmanNat.rep w n),DickmanNat.rep_eq_pack hw0,
        DickmanNat.pack_eq_packedNat]
      exact pack_lt _ fun _ _ => one_lt_pow₀ (by decide) hw0.ne'
    have hmask : directMask w n b x k = selectMask w n b x k := by
      rw [directMask,selectMask,low_of_lt (Nat.and_le_right.trans_lt hrep)]
    have ht : directMask w n b x k < (2^w)^n := by
      refine (Nat.mul_le_mul_right _ Nat.and_le_right).trans_lt ?_
      rw [DickmanNat.rep_eq_pack hw0,DickmanNat.pack_eq_packedNat,Nat.shiftLeft_eq,one_mul]
      exact pack_lt _ fun _ _ => (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
        (Nat.pow_le_pow_right (by decide) hw)
    rw [directProduct,bitProduct,← hmask,low_of_lt (Nat.and_le_right.trans_lt ht),ih (by omega)]

theorem fastHadamard_eq {w n b x y : ℕ} (hw : b ≤ w)
    (hx : ∀ i < n, get w x i < 2^b) (hy : ∀ i < n, get w y i < 2^b) :
    fastHadamard w n b x y = pack (2^w) n (fun i => get w x i * get w y i) := by
  rw [fastHadamard,directProduct_eq hw le_rfl,← hadamard,hadamard_eq hw hx hy]

theorem mixedHadamard_eq {w n bits mask x y : ℕ} (hw : mask ≤ w) (hbit : bits ≤ mask)
    (hx : ∀ i < n, get w x i < 2^bits) (hy : ∀ i < n, get w y i < 2^mask) :
    mixedHadamard w n bits mask x y = pack (2^w) n (fun i => get w x i * get w y i) := by
  rw [mixedHadamard,directProduct_eq hw hbit,bitProduct_eq hw hbit hy]
  unfold pack
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only
  rw [Nat.mod_eq_of_lt (hx _ (Finset.mem_range.mp hi))]

theorem get_fastHadamard {w n b x y i : ℕ} (hw : 2*b ≤ w)
    (hx : ∀ i < n, get w x i < 2^b) (hy : ∀ i < n, get w y i < 2^b)
    (hi : i < n) : get w (fastHadamard w n b x y) i = get w x i * get w y i := by
  rw [fastHadamard,directProduct_eq (by omega) le_rfl,← hadamard,get_hadamard hw hx hy hi]

end Physical186.PackedNat
end

section
/-! The lower endpoint has 97 significant bits. A simultaneous product
with the shared profile recovers the full grid in 97 passes. -/

namespace Physical186.FaceCache
open PackedNat

def quickSeed (R : ℕ) :=
  floorPacked 124 (directProduct 448 N 250 R sharedWeight 97) (highMask 448 124 N)

end Physical186.FaceCache
end

section
/-! Use the checked face seed on the initial segment for the forty-coordinate integral. -/

open PrimeGap186 PrimeGap186.PhysicalIntegralBridge Finset

namespace Physical186.ProfileInt
open DickmanNat AngularLists PackedNat FaceAngular

set_option maxRecDepth 8192 in
theorem basic_get (s : Window) {i : ℕ} (hi : i < s.n) : PackedNat.get 448 (basic s) i = seed s i := by
  have h := fraction_base s hi
  rw [fraction,fine] at h
  exact Nat.cast_injective (R:=ℝ) ((div_left_inj₀ (by positivity : (2:ℝ)^224 ≠ 0)).mp h)

set_option maxRecDepth 8192 in
theorem basic_restrict (s : Fin 3) (Y : ℕ)
    (h : Y = basic (input (ceiling s) ⟨ceiling_pos s,ceiling_top s⟩)) :
    lowField 448 (stop s) Y = basic (outerWindow s) := by
  rw [h,lowField_pack,basic_eq (outerWindow s)]
  change PackedNat.pack (2^448) (stop s) _ = PackedNat.pack (2^448) (stop s) _
  rw [PackedNat.pack,PackedNat.pack]
  refine sum_congr rfl fun i hi => ?_
  rw [basic_get _ (show i < N from (mem_range.mp hi).trans_le (stop_le _))]
  rfl

def cachedFine (n Y : ℕ) : ℕ → ℕ
  | 0 => lowField 448 n Y
  | e+1 => midpointMul 448 n 17 alpha 221 (cachedFine n Y e)

def cachedBy (n Y e : ℕ) := floorPacked 16 (cachedFine n Y e) (highMask 448 16 n)

def cachedRows (Y : ℕ) : Rows :=
  fun s σ => combine 448 (stop s) (blocks σ) (multiplicity 40 σ)
    (fun b => cached (shared (stop s) (memo (cachedBy (stop s) Y))) b parts)

def cachedShell (Y : ℕ) (s : Fin 3) (off n : ℕ) : ℤ :=
  ∑ σ ∈ trialMergedSignatures, shellDot (cachedRows Y) σ s off n

theorem fastRow_eq_cached (s : Fin 3) (off n Y : ℕ)
    (h : Y = basic (input (ceiling s) ⟨ceiling_pos s,ceiling_top s⟩)) :
    fastRow s off n = cachedShell Y s off n := by
  have hc : cachedFine (stop s) Y = fine (outerWindow s) := by
    funext e
    induction e with
    | zero => exact basic_restrict s Y h
    | succ e ih =>
      rw [cachedFine,fine,ih]
      rfl
  have hb : cachedBy (stop s) Y = fast s := by
    funext e
    rw [cachedBy,hc]
    rfl
  rw [fastRow_eq_blockRow,blockRow,cachedShell]
  simp only [shellDot,cachedRows,hb,rows,byExp]

end Physical186.ProfileInt
end

section
/-! Insert widening gaps, starting from the longest runs. -/

namespace Physical186.PackedNat
open Finset

def gapMask (w width : ℕ) : ℕ → ℕ
  | 0 => (1 <<< w)-1
  | k+1 =>
    let z := gapMask w width k
    z + (z <<< (width*(2^k)))

theorem gapMask_eq (w : ℕ) {W : ℕ} (hw : 0<W) (k : ℕ) :
    gapMask w W k = DickmanNat.rep W (2^k) * ((1 <<< w)-1) := by
  rw [DickmanNat.rep_eq_pack hw]
  induction k with
  | zero =>
    rw [gapMask,pow_zero,DickmanNat.pack.eq_def]
    simp [DickmanNat.pack]
  | succ k ih =>
    rw [gapMask,ih,pow_succ,Nat.mul_two,DickmanNat.pack_add]

def separate (w W k x : ℕ) :=
  let l := x &&& gapMask w (2*W) k
  l + ((x-l) <<< (W-w))

def spread : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | k+1, w, W, x => separate w W k (spread k (2*w) (2*W) x)

theorem separate_pairs {w W k : ℕ} {f : ℕ → ℕ} (hw : w ≤ W) (hw0 : 0 < W)
    (hf : ∀ i < 2^(k+1), f i < 2^w) :
    separate w W k (pack (2^(2*W)) (2^k) (fun i => f (2*i) + f (2*i+1)*2^w)) =
      pack (2^(2*W)) (2^k) (fun i => f (2*i) + f (2*i+1)*2^W) := by
  let x := pack (2^(2*W)) (2^k) (fun i => f (2*i) + f (2*i+1)*2^w)
  let l := pack (2^(2*W)) (2^k) (fun i => f (2*i))
  let r := pack (2^(2*W)) (2^k) (fun i => f (2*i+1))
  have hx : x = l + r*2^w := by
    simp only [x,l,r,pack,sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hmask : x &&& (DickmanNat.rep (2*W) (2^k)*((1 <<< w)-1)) = l := by
    rw [DickmanNat.rep_eq_pack (by omega : 0 < 2*W),DickmanNat.pack_eq_packedNat,
      Nat.shiftLeft_eq,one_mul]
    have hlt (j : ℕ) (_ : j < 2^k) : 2^w-1 < (2:ℕ)^(2*W) :=
      (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hf' (i : ℕ) (hi : i < 2^k) : f (2*i)+f (2*i+1)*2^w < 2^(2*W) :=
      (pair_fits hf i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have ht := Nat.and_le_right (n:=x) |>.trans_lt (pack_lt _ hlt)
    rw [← low_of_lt ht,lowField_pack]
    unfold l x
    rw [pack,pack]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [get_land,get_pack hi' _ hlt,← pack,get_pack hi' _ hf',Nat.and_two_pow_sub_one_eq_mod,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hf _ (by rw [pow_succ];omega))]
  change separate w W k x = _
  rw [separate,gapMask_eq w (by omega : 0<2*W),hmask,hx,Nat.add_sub_cancel_left,Nat.shiftLeft_eq,mul_assoc,← pow_add,
    Nat.add_sub_of_le hw]
  simp only [l,r,pack,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem pack_spread {w W k : ℕ} (hw : w ≤ W) (hw0 : 0 < W) (f : ℕ → ℕ)
    (hf : ∀ i < 2^k, f i < 2^w) :
    spread k w W (pack (2^w) (2^k) f) = pack (2^W) (2^k) f := by
  induction k generalizing w W f with
  | zero => simp [spread,pack]
  | succ k ih =>
    rw [spread,pow_succ',← groupPack,ih (show 2*w ≤ 2*W by omega)
      (by omega) _ (pair_fits hf),separate_pairs hw hw0 hf,groupPack]

def widen (w W k n x : ℕ) := spread k w W (lowField w n x)

theorem widen_eq {w W k n x : ℕ} (hw : w ≤ W) (hw0 : 0 < W) (hn : n ≤ 2^k) :
    widen w W k n x = pack (2^W) n (get w x) := by
  let f (i : ℕ) := if i < n then get w x i else 0
  have h₁ (b : ℕ) : pack (2^b) n (get w x) = pack (2^b) (2^k) f := by
    rw [pack,pack]
    trans ∑ i ∈ range n, f i * (2^b)^i
    · exact sum_congr rfl fun i hi => by unfold f;rw [ite_eq_left (mem_range.mp hi)]
    · refine sum_subset (range_mono hn) fun i _ hi => ?_
      unfold f
      rw [ite_eq_right (mt mem_range.mpr hi),zero_mul]
  have h₂ (i : ℕ) (_ : i < 2^k) : f i < 2^w := by
    unfold f
    split
    · rw [get_eq_div_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.two_pow_pos _
  rw [widen,lowField_pack,h₁,h₁,pack_spread hw hw0 _ h₂]

theorem get_widen {w W k n x i : ℕ} (hw : w ≤ W) (hw0 : 0 < W) (hn : n ≤ 2^k)
    (hi : i < n) : get W (widen w W k n x) i = get w x i := by
  rw [widen_eq hw hw0 hn,get_pack hi]
  intro j _
  rw [get_eq_div_mod]
  exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) hw)

end Physical186.PackedNat
end

section
/-! Centered products of two radial vectors, encoded with one extra
positive offset to make all coefficients nonnegative. -/

open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open PackedNat

def narrowRev (x : ℕ) := revResize 832 192 17 N x

def translateP (x y : ℕ) :=
  widen 192 448 17 N (fastHadamard 192 N 96 (narrowRev x) (narrowRev y) +
    (DickmanNat.rep 192 N <<< 191) - ((narrowRev x+narrowRev y) <<< 95))

theorem pairDot_le {a b : ℕ} (ha : a ≤ 2*center) (hb : b ≤ 2*center) :
    pairDot a b ≤ 2*center^2 := by
  have h : a*b ≤ (a+b)*center := by
    have h₁ := Nat.mul_le_mul_right b ha
    have h₂ := Nat.mul_le_mul_left a hb
    nlinarith only [h₁,h₂]
  unfold pairDot
  omega

theorem pairDot_add {a b : ℕ} (ha : a ≤ 2*center) (hb : b ≤ 2*center) :
    pairDot a b + (a+b)*center = 2*center^2 + a*b := by
  have h := pairDot_eq ha hb
  apply Nat.cast_injective (R:=ℤ)
  push_cast
  linarith only [h]

theorem get_narrowRev {x i : ℕ} (hx : ∀ j < N, get 832 x j < 2^96) (hi : i < N) :
    get 192 (narrowRev x) i = get 832 x (N-1-i) :=
  get_revResize (by decide : 192 ≤ 832) (by decide : N ≤ 2^17)
    (fun j hj => (hx j hj).trans_le (by decide)) hi

set_option maxRecDepth 8192 in
theorem narrowRev_pack {x : ℕ} (hx : ∀ j < N, get 832 x j < 2^96) :
    narrowRev x = pack (2^192) N (get 192 (narrowRev x)) := by
  conv =>
    lhs
    rw [narrowRev,revResize_eq (by decide) (by decide)
      (fun j hj => (hx j hj).trans_le (by decide)),mirror]
  rw [pack,pack]
  exact sum_congr rfl fun j hj => by rw [get_narrowRev hx (mem_range.mp hj)]

set_option maxRecDepth 8192 in
theorem get_translateP {x y i : ℕ}
    (hx : ∀ j < N, get 832 x j < 2^96)
    (hy : ∀ j < N, get 832 y j < 2^96) (hi : i < N) :
    get 448 (translateP x y) i = pairDot (get 832 x (N-1-i)) (get 832 y (N-1-i)) := by
  let X := narrowRev x
  let Y := narrowRev y
  let f (j : ℕ) := get 192 X j
  let g (j : ℕ) := get 192 Y j
  have hf (j : ℕ) (hj : j < N) : f j < 2^96 := by
    unfold f X
    rw [get_narrowRev hx hj]
    exact hx _ (by omega)
  have hg (j : ℕ) (hj : j < N) : g j < 2^96 := by
    unfold g Y
    rw [get_narrowRev hy hj]
    exact hy _ (by omega)
  have hf' (j : ℕ) (hj : j < N) : f j ≤ 2*center := (hf j hj).le.trans (by decide)
  have hg' (j : ℕ) (hj : j < N) : g j ≤ 2*center := (hg j hj).le.trans (by decide)
  have he : fastHadamard 192 N 96 X Y + (DickmanNat.rep 192 N <<< 191)
      = pack (2^192) N (fun j => pairDot (f j) (g j)) + ((X+Y) <<< 95) := by
    have hx' : X = pack (2^192) N f := narrowRev_pack hx
    have hy' : Y = pack (2^192) N g := narrowRev_pack hy
    rw [fastHadamard_eq (by decide) hf hg,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
      DickmanNat.rep_eq_pack (by decide),DickmanNat.pack_eq_packedNat]
    change pack (2^192) N (fun j => f j * g j) + _ = _ + (X+Y)*2^95
    rw [hx',hy']
    simp only [pack,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hh := pairDot_add (hf' j (mem_range.mp hj)) (hg' j (mem_range.mp hj))
    rw [show (2:ℕ)^191=2*center^2 by decide,show (2:ℕ)^95=center by rfl]
    rw [show f j * g j * (2^192)^j + 2*center^2*(2^192)^j = (2*center^2 + f j*g j)*(2^192)^j by ring,←hh]
    ring
  rw [translateP,get_widen (by decide) (by decide) (by decide) hi,he,Nat.add_sub_cancel,
    get_pack hi _ (fun j hj => (pairDot_le (hf' j hj) (hg' j hj)).trans_lt (by decide))]
  unfold f g X Y
  rw [get_narrowRev hx hi,get_narrowRev hy hi]

end Physical186.FaceMatrix
end

section
/-! A single multiplication recovers the complete centered dot product.
Only the largest radial entry is needed for the no-carry bound. -/

open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open PackedNat

def vecTrip (a b x y z : ℕ) : ℤ :=
  let Z := window 448 a (b-a) z
  let P := window 448 (N-b) (b-a) (translateP x y)
  (get 448 (P*Z) (b-a-1):ℤ) - (center:ℤ)^2 * digitSum 448 Z

theorem conv_mass_max {m n B : ℕ} {a b : ℕ → ℕ}
    (hb : ∀ j < n, b j ≤ B) (k : ℕ) :
    convolution m n a b k ≤ (∑ i ∈ range m, a i)*B := by
  unfold PackedNat.convolution
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i ≤ k
  · have he (j : ℕ) : i+j=k ↔ j=k-i := by omega
    simp only [he,sum_ite_eq',mem_range]
    split
    · exact Nat.mul_le_mul_left _ (hb _ (by assumption))
    · exact Nat.zero_le _
  · have he (j : ℕ) : i+j ≠ k := by omega
    simp [he]

set_option maxRecDepth 8192 in
theorem vecTrip_eq {a b x y z : ℕ} (hab : a < b) (hb : b ≤ N)
    (hx : ∀ i < N, get 832 x i < 2^96)
    (hy : ∀ i < N, get 832 y i < 2^96)
    (hz : (∑ i ∈ range N, get 448 z i) ≤ 40^6*(2*2^208)) :
    vecTrip a b x y z = ∑ r ∈ Ico a b,
      ((get 832 x r:ℤ)-center)*((get 832 y r:ℤ)-center)*(get 448 z r:ℤ) := by
  let f (i : ℕ) := get 448 z (a+i)
  let g (i : ℕ) := pairDot (get 832 x (a+i)) (get 832 y (a+i))
  have hsub : Ico a b ⊆ range N := fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hb)
  have hf : ∑ i ∈ range (b-a), f i ≤ 40^6*(2*2^208) := by
    unfold f
    rw [← sum_Ico_eq_sum_range]
    exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _).trans hz
  have hg (j : ℕ) (hj : j < b-a) : g (b-a-1-j) ≤ 2*center^2 := by
    apply pairDot_le
    · exact (hx _ (by omega)).le.trans (by decide)
    · exact (hy _ (by omega)).le.trans (by decide)
  have hP : window 448 (N-b) (b-a) (translateP x y) =
      pack (2^448) (b-a) (fun j => g (b-a-1-j)) := by
    rw [window_pack,pack,pack]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [get_translateP hx hy (by omega),show N-1-(N-b+j) = a+(b-a-1-j) by omega]
  have hZ : window 448 a (b-a) z = pack (2^448) (b-a) f := window_pack _ _ _ _
  have hcoef (k : ℕ) (_ : k < (b-a)+(b-a)) :
      convolution (b-a) (b-a) f (fun j => g (b-a-1-j)) k < 2^448 :=
    (conv_mass_max hg k).trans_lt ((Nat.mul_le_mul_right _ hf).trans_lt (by decide))
  rw [vecTrip,hP,hZ,digitSum_pack _ (hf.trans_lt (by decide : 40^6*(2*2^208)<2^448-1)),
    mul_comm (pack _ _ _),← pack_convolution,get_pack (by omega) _ hcoef,
    convolution_reverse _ (by omega),sum_Ico_eq_sum_range,Nat.cast_sum,Nat.cast_sum,mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hr : a+i < N := by have := mem_range.mp hi; omega
  unfold f g
  rw [Nat.cast_mul,mul_comm (get 448 z (a+i):ℤ),← sub_mul,
    pairDot_eq ((hx _ hr).le.trans (by decide)) ((hy _ hr).le.trans (by decide))]

end Physical186.FaceMatrix
end

section
/-! A compact reversed table first expands to 832 bits to verify its
meaning. The dot products use only the original 192-bit lanes. -/

open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open PackedNat

def liftRaw (x : ℕ) := widen 192 832 17 N (revResize 192 192 17 N x)

theorem get_liftRaw {x i : ℕ} (hi : i < N) :
    get 832 (liftRaw x) i = get 192 x (N-1-i) := by
  rw [liftRaw,get_widen (by decide) (by decide) (by decide) hi,
    get_revResize le_rfl (by decide) (fun _ _ => get_lt _ _ _) hi]

theorem liftRaw_round (x : ℕ) : narrowRev (liftRaw x) = lowField 192 N x := by
  have hx (j : ℕ) (hj : j < N) : get 832 (liftRaw x) j < 2^192 := by
    rw [get_liftRaw hj]
    exact get_lt _ _ _
  rw [narrowRev,revResize_eq (by decide) (by decide) hx,lowField_pack,mirror,pack,pack]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [get_liftRaw (by omega),show N-1-(N-1-j)=j by omega]

def rawCenter (x y : ℕ) :=
  let X := lowField 192 N x
  let Y := lowField 192 N y
  widen 192 448 17 N (fastHadamard 192 N 96 X Y +
    (DickmanNat.rep 192 N <<< 191) - ((X+Y) <<< 95))

def rawTrip (a b x y z : ℕ) : ℤ :=
  let Z := window 448 a (b-a) z
  let P := window 448 (N-b) (b-a) (rawCenter x y)
  (get 448 (P*Z) (b-a-1):ℤ) - (center:ℤ)^2 * digitSum 448 Z

theorem rawTrip_lift (a b x y z : ℕ) :
    rawTrip a b x y z = vecTrip a b (liftRaw x) (liftRaw y) z := by
  rw [vecTrip,translateP,liftRaw_round,liftRaw_round]
  rfl

theorem rawTrip_eq {a b x y z : ℕ} (hab : a < b) (hb : b ≤ N)
    (hx : ∀ i < N, get 832 (liftRaw x) i < 2^96)
    (hy : ∀ i < N, get 832 (liftRaw y) i < 2^96)
    (hz : (∑ i ∈ range N, get 448 z i) ≤ 40^6*(2*2^208)) :
    rawTrip a b x y z = tripleWindow a b (liftRaw x) (liftRaw y) z := by
  rw [rawTrip_lift,vecTrip_eq hab hb hx hy hz,tripleWindow_eq hab hb
    (fun j hj => (hx j hj).le.trans (by decide)) (fun j hj => (hy j hj).le.trans (by decide))
    (hz.trans_lt (by decide))]

end Physical186.FaceMatrix
end

section
/-! Use the direct array for a full interval. Arithmetic equivalence
holds before summation over the angular basis. -/

open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open PackedNat FaceCache FiberTable FaceAngular

def rawTerm (F : Basis → ℕ) (Y a b : ℕ) (i j : Basis) :=
  rawTrip a b (F i) (F j) (angular Y (merge (i,j)))

def rawWeighted (F : Basis → ℕ) (Y a b : ℕ) (i j : Basis) :=
  if i < j then 2 * rawTerm F Y a b i j
  else if i=j then rawTerm F Y a b i j else 0

def rawLine (F : Basis → ℕ) (Y a b : ℕ) (i : Basis) :=
  ∑ j : Basis, rawWeighted F Y a b i j

def inflate (F : Basis → ℕ) (i : Basis) := liftRaw (F i)

theorem full_raw {M : ℕ} (h : 0 < M ∧ M ≤ 68225) {Y : ℕ}
    (hY : Y = ProfileInt.basic (input M h))
    {s : Fin 3} {F : Basis → ℕ} (hF : Valid s (inflate F))
    {a b : ℕ} (ha : a < b) (hb : b ≤ N) :
    full (inflate F) Y a b = ∑ k ∈ Ico 0 11, rawLine F Y a b (Fin.ofNat 11 k) := by
  have he (i j : Basis) : rawTerm F Y a b i j = term (inflate F) Y a b i j := by
    have hz := (productRow_ready M h (merge (i,j)) (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)).small
    rw [rawTerm,term,angular_eq h hY,inflate,inflate]
    exact rawTrip_eq ha hb (fun _ hr => width (hF i) hr) (fun _ hr => width (hF j) hr) hz
  rw [full_eq]
  simp only [lines,line,rawLine,rawWeighted,he,weighted]

end Physical186.FaceMatrix
end

section
namespace Physical186.Raw192

def strip2 (i : Fin 11) : ℕ :=
  if i = 0 then x2_0 else
  if i = 1 then x2_1 else
  if i = 2 then x2_2 else
  if i = 3 then x2_3 else
  if i = 4 then x2_4 else
  if i = 5 then x2_5 else
  if i = 6 then x2_6 else
  if i = 7 then x2_7 else
  if i = 8 then x2_8 else
  if i = 9 then x2_9 else x2_10

end Physical186.Raw192
end

section
namespace Physical186.Raw192

def strip1 (i : Fin 11) : ℕ :=
  if i = 0 then x1_0 else
  if i = 1 then x1_1 else
  if i = 2 then x1_2 else
  if i = 3 then x1_3 else
  if i = 4 then x1_4 else
  if i = 5 then x1_5 else
  if i = 6 then x1_6 else
  if i = 7 then x1_7 else
  if i = 8 then x1_8 else
  if i = 9 then x1_9 else x1_10

end Physical186.Raw192
end

section
namespace Physical186.Raw192

def strip0 (i : Fin 11) : ℕ :=
  if i = 0 then x0_0 else
  if i = 1 then x0_1 else
  if i = 2 then x0_2 else
  if i = 3 then x0_3 else
  if i = 4 then x0_4 else
  if i = 5 then x0_5 else
  if i = 6 then x0_6 else
  if i = 7 then x0_7 else
  if i = 8 then x0_8 else
  if i = 9 then x0_9 else x0_10

end Physical186.Raw192
end

section
open PrimeGap186 Finset

namespace Physical186.FaceMatrix
open FiberTable PackedNat

def radialTest (neg : Bool) (s : Fin 3) (u : Basis) (x : ℕ) :=
  let d := lowField lane N x
  (floorPacked 48 d (highMask lane 48 N) == 0) &&
    compare (d*denom + num false neg s u * unit) (num true neg s u * unit)

def Covered (neg : Bool) (s : Fin 3) (f : Basis → ℕ) : Prop :=
  ∀ u, radialTest neg s u (f u) = true

end Physical186.FaceMatrix
end

section
/-! The directional width of each erased column has a separate upper
bound. Only the inexact side of each elementary enclosure is charged. -/

open PrimeGap186

namespace Physical186.FaceMatrix
open FiberTable PackedNat

theorem radial_size {neg : Bool} {s : Fin 3} {u : Basis} {x : ℕ}
    (h : radialTest neg s u x = true) {i : ℕ} (hi : i < N) : get lane x i < 2^48 := by
  simp only [radialTest,Bool.and_eq_true_iff,beq_iff_eq] at h
  have hz := get_rounded (x := lowField lane N x) (p := 48)
    (by decide : 0 < lane) (by decide) hi
  rw [h.1,get_lowField _ _ hi,PackedNat.get,Nat.zero_shiftRight,Nat.zero_and] at hz
  exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) hz.symm

set_option maxRecDepth 8192 in
theorem radial_value {neg : Bool} {s : Fin 3} {u : Basis} {x : ℕ}
    (h : radialTest neg s u x = true) {i : ℕ} (hi : i < N) :
    exactNum true neg s u i * unit ≤ get lane x i * denom + exactNum false neg s u i * unit := by
  let f (j : ℕ) := get lane x j * denom + exactNum false neg s u j * unit
  let g (j : ℕ) := exactNum true neg s u j * unit
  have hf (j : ℕ) (hj : j < N) : f j < 2^831 := by
    refine lt_of_le_of_lt (b := 2^48*denom+2^768*unit) ?_ (by decide)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (radial_size h hj).le)
      (Nat.mul_le_mul_right _ (exactNum_lt _ _ _ _ _).le)
  have hg (j : ℕ) (_ : j < N) : g j < 2^831 := by
    refine lt_of_le_of_lt (b := 2^768*unit) ?_ (by decide)
    exact Nat.mul_le_mul_right _ (exactNum_lt _ _ _ _ _).le
  have hL : lowField lane N x * denom + num false neg s u * unit = pack (2^lane) N f := by
    rw [lowField_pack,num_eq]
    simp only [pack,f,Finset.sum_mul,add_mul,Finset.sum_add_distrib]
    apply congrArg₂ Nat.add <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : num true neg s u * unit = pack (2^lane) N g := by
    rw [num_eq]
    simp only [pack,g,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [radialTest,Bool.and_eq_true_iff,hL,hR] at h
  exact compare_sound hf hg h.2 hi

set_option maxRecDepth 8192 in
theorem radius_from_digits {s : Fin 3} {u : Basis} {x y z : ℕ} (h : verify s u x = true)
    (hL : radialTest true s u y = true) (hU : radialTest false s u z = true)
    {i : ℕ} (hi : i < N) :
    ((entry x i:ℝ)-get lane y i)/2^54 ≤ prefixCoeff s i u / (trialMesh:ℝ) ∧
    prefixCoeff s i u / (trialMesh:ℝ) ≤ ((entry x i:ℝ)+1+get lane z i)/2^54 := by
  obtain ⟨ha,hb⟩ := testDigit h hi
  have ha' := Nat.cast_le (α:=ℝ) |>.mpr ha
  have hb' := Nat.cast_le (α:=ℝ) |>.mpr hb
  have hl' := Nat.cast_le (α:=ℝ) |>.mpr (radial_value hL hi)
  have hu' := Nat.cast_le (α:=ℝ) |>.mpr (radial_value hU hi)
  simp only [left,right,Nat.cast_add,Nat.cast_mul] at ha' hb' hl' hu'
  have hc := actual_bounds s u hi
  simp only [FiberTable.scaled,num_get _ _ _ _ hi] at hc
  have hd : (0:ℝ) < denom := Nat.cast_pos.mpr denom_pos
  have hp : (0:ℝ) < unit := Nat.cast_pos.mpr (by decide)
  have ht : (unit:ℝ) = 2^54 := by norm_num [unit]
  rw [entry,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,← ht]
  refine ⟨le_trans ?_ hc.1, le_trans hc.2 ?_⟩
  · rw [div_le_div_iff₀ hp hd]
    linarith only [ha',hl']
  · rw [div_le_div_iff₀ hd hp]
    linarith only [hb',hu']

end Physical186.FaceMatrix
end

section
open PrimeGap186 Finset

namespace Physical186.FaceMatrix

def rawStrip (s : Fin 3) (u : Basis) :=
  if s=0 then Raw192.strip0 u else if s=1 then Raw192.strip1 u else Raw192.strip2 u

def strip (s : Fin 3) := inflate (rawStrip s)

end Physical186.FaceMatrix
end

section
open PrimeGap186 Finset
namespace Physical186.PackedNat

def intervalMask (w stride : ℕ) : ℕ → ℕ
  | 0 => (1 <<< w)-1
  | k+1 =>
    let z := intervalMask w stride k
    z + (z <<< (stride*2^k))

theorem intervalMask_eq (w : ℕ) {W : ℕ} (hw : 0<W) (k : ℕ) :
    intervalMask w W k = DickmanNat.rep W (2^k) * ((1 <<< w)-1) := by
  rw [DickmanNat.rep_eq_pack hw]
  induction k with
  | zero =>
    rw [intervalMask,pow_zero,DickmanNat.pack.eq_def]
    simp [DickmanNat.pack]
  | succ k ih =>
    rw [intervalMask,ih,pow_succ,Nat.mul_two,DickmanNat.pack_add]

def intervalRepeat (w n : ℕ) :=
  lowField w n (intervalMask 1 w (n.log2+1))

theorem intervalRepeat_eq {w : ℕ} (hw : 0<w) (n : ℕ) :
    intervalRepeat w n = DickmanNat.rep w n := by
  have hone : (1 <<< 1)-1 = 1 := by decide
  have ht : n ≤ 2^(n.log2+1) := Nat.lt_log2_self.le
  have hd : 1 < 2^w := Nat.one_lt_pow (by omega : w ≠ 0) (by decide)
  have hp (m : ℕ) : DickmanNat.rep w m = pack (2^w) m (fun _ => 1) := by
    simpa only [Nat.mul_one,DickmanNat.pack_eq_packedNat]
      using DickmanNat.rep_eq_pack hw m 1
  rw [intervalRepeat,intervalMask_eq 1 hw,hone,mul_one,hp,hp,lowField_pack]
  conv_lhs => rw [pack]
  conv_rhs => rw [pack]
  exact sum_congr rfl (fun _ hi => by
    rw [get_pack ((mem_range.mp hi).trans_le ht) _ (fun _ _ => hd)])

def intervalHigh (w p n : ℕ) :=
  intervalRepeat w n * (((1 : ℕ) <<< w)-((1 : ℕ) <<< p))

theorem intervalHigh_eq {w : ℕ} (hw : 0<w) (p n : ℕ) :
    intervalHigh w p n = highMask w p n := by
  rw [intervalHigh,intervalRepeat_eq hw]
  rfl


def intervalClipDiff (b n x y : ℕ) :=
  let mask := intervalHigh (b+1) b n
  let z := mask + x - y
  let u := lowField (b+1) n (floorPacked b z mask)
  lowField (b+1) n (z &&& (u * ((1 <<< b)-1)))

theorem intervalClipDiff_eq (b n x y : ℕ) :
    intervalClipDiff b n x y = clipDiff b n x y := by
  simp only [intervalClipDiff,clipDiff,intervalHigh_eq (Nat.zero_lt_succ b)]

end Physical186.PackedNat

namespace Physical186.FiberTable
open PackedNat ProfileInt

def intervalLow (w n x : ℕ) := x % (1 <<< (w*n))

theorem intervalLow_eq (w n x : ℕ) : intervalLow w n x = lowField w n x := by
  simp only [intervalLow,lowField,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]

def intervalBand (neg : Bool) (s : Fin 3) (u : Basis) :=
  let x := intervalClipDiff 831 N (polyPacked neg u) (polyPacked (!neg) u)
  intervalLow lane (finish s) x - intervalLow lane (start s) x

theorem intervalBand_eq (neg : Bool) (s : Fin 3) (u : Basis) :
    intervalBand neg s u = band neg s u := by
  simp only [intervalBand,band,intervalClipDiff_eq,intervalLow_eq]

def intervalPoint (upper neg : Bool) (s : Fin 3) (u : Basis) (e : ℕ) :=
  ((memoBasis (intervalBand neg s) u >>> (lane*start s)) * memo (power upper s) e) >>>
    (lane*(N-1-start s))

theorem intervalPoint_eq (upper neg : Bool) (s : Fin 3) (u : Basis) (e : ℕ) :
    intervalPoint upper neg s u e = point upper neg s u e := by
  have h : intervalBand neg s = band neg s := funext (intervalBand_eq neg s)
  rw [intervalPoint,point,h]

def intervalRow (upper neg : Bool) (s : Fin 3) (v : Basis) :=
  ∑ u : Basis, if ways u v = 0 then 0 else
    ways u v * intervalLow lane N (intervalPoint upper neg s u (erased u v))

theorem intervalRow_eq (upper neg : Bool) (s : Fin 3) (v : Basis) :
    intervalRow upper neg s v = row upper neg s v := by
  simp only [intervalRow,row,intervalPoint_eq,intervalLow_eq]

def intervalNum (upper neg : Bool) (s : Fin 3) (v : Basis) :=
  ∑ t : Fin 3, if t ≤ s then memoBand (fun k => memoBasis (intervalRow upper neg k) v) t else 0

theorem intervalNum_eq (upper neg : Bool) (s : Fin 3) (v : Basis) :
    intervalNum upper neg s v = num upper neg s v := by
  have h (s : Fin 3) : intervalRow upper neg s = row upper neg s :=
    funext (intervalRow_eq upper neg s)
  simp only [intervalNum,num,h]

end Physical186.FiberTable

namespace Physical186.FaceMatrix
open PackedNat FiberTable

def intervalLift (x : ℕ) :=
  widen 192 832 17 N (revResize 192 192 17 N x)

theorem intervalLift_eq (x : ℕ) : intervalLift x = liftRaw x := rfl

def intervalCompare (x y : ℕ) :=
  let mask := intervalRepeat 832 N <<< 831
  ((mask+x-y) &&& mask) == mask

theorem intervalCompare_eq (x y : ℕ) : intervalCompare x y = compare x y := by
  simp only [intervalCompare,compare,DickmanNat.comparePrefix,intervalRepeat_eq (by decide : 0<832),
    Nat.shiftLeft_eq,one_mul,Nat.mul_one,Nat.add_zero]

def intervalVerify (s : Fin 3) (u : Basis) (x : ℕ) :=
  let d := intervalLow lane N x
  let rep := intervalRepeat lane N
  let L := d*denom + intervalNum false true s u * unit
  let R := rep * (center*denom) + intervalNum false false s u * unit
  (floorPacked 96 d (intervalHigh lane 96 N) == 0) && intervalCompare R L &&
    intervalCompare (L + rep*denom) R

theorem intervalVerify_eq (s : Fin 3) (u : Basis) (x : ℕ) :
    intervalVerify s u x = verify s u x := by
  simp only [intervalVerify,verify,intervalHigh_eq (by decide : 0<lane),
    intervalRepeat_eq (by decide : 0<lane),intervalCompare_eq,intervalNum_eq,intervalLow_eq]

def intervalRadial (neg : Bool) (s : Fin 3) (u : Basis) (x : ℕ) :=
  let d := intervalLow lane N x
  (floorPacked 48 d (intervalHigh lane 48 N) == 0) &&
    intervalCompare (d*denom + intervalNum false neg s u * unit)
        (intervalNum true neg s u * unit)

theorem intervalRadial_eq (neg : Bool) (s : Fin 3) (u : Basis) (x : ℕ) :
    intervalRadial neg s u x = radialTest neg s u x := by
  simp only [intervalRadial,radialTest,intervalHigh_eq (by decide : 0<lane),
    intervalCompare_eq,intervalNum_eq,intervalLow_eq]

theorem intervalValid (s : Fin 3) (f : Basis → ℕ)
    (h : ∀ u,intervalVerify s u (intervalLift (f u)) = true) :
    Valid s (inflate f) := by
  intro u
  simpa only [inflate,intervalVerify_eq,intervalLift_eq] using h u

theorem intervalCovered (neg : Bool) (s : Fin 3) (f : Basis → ℕ)
    (h : ∀ u,intervalRadial neg s u (f u) = true) : Covered neg s f := by
  intro u
  simpa only [intervalRadial_eq] using h u

end Physical186.FaceMatrix
end

open PrimeGap186
namespace Physical186.FaceMatrix
open PackedNat FiberTable

def widthCheck (p x : ℕ) :=
  floorPacked p (intervalLow lane N x) (intervalHigh lane p N) == 0

def centerCheck (loNeg loPos x : ℕ) :=
  let d := intervalLow lane N x
  let rep := intervalRepeat lane N
  let L := d*denom + loNeg*unit
  let R := rep*(center*denom) + loPos*unit
  widthCheck 96 x && intervalCompare R L && intervalCompare (L+rep*denom) R

def radiusCheck (lo hi x : ℕ) :=
  let d := intervalLow lane N x
  widthCheck 48 x && intervalCompare (d*denom + lo*unit) (hi*unit)

def jointCheck (f : Bool → Bool → Fin 3 → Basis → ℕ)
    (s : Fin 3) (u : Basis) (x y z : ℕ) : Bool :=
  let loPos := f false false s u
  let loNeg := f false true s u
  centerCheck loNeg loPos (intervalLift x) &&
    radiusCheck loNeg (f true true s u) y &&
    radiusCheck loPos (f true false s u) z

theorem jointCheck_sound {f : Bool → Bool → Fin 3 → Basis → ℕ}
    (hf : ∀ a b s u, f a b s u = num a b s u)
    {s : Fin 3} {u : Basis} {x y z : ℕ}
    (h : jointCheck f s u x y z = true) :
    verify s u (liftRaw x) = true ∧
    radialTest true s u y = true ∧
    radialTest false s u z = true := by
  have hcenter : centerCheck (f false true s u) (f false false s u) (intervalLift x) = true := by
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have hlo : radiusCheck (f false true s u) (f true true s u) y = true := by
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have hhi : radiusCheck (f false false s u) (f true false s u) z = true := by
    exact (Bool.and_eq_true_iff.mp h).2
  refine ⟨?_,?_,?_⟩
  · rw [← intervalLift_eq,← intervalVerify_eq]
    rw [hf,hf] at hcenter
    rw [intervalVerify,intervalNum_eq,intervalNum_eq]
    exact hcenter
  · rw [← intervalRadial_eq]
    rw [hf,hf] at hlo
    rw [intervalRadial,intervalNum_eq,intervalNum_eq]
    exact hlo
  · rw [← intervalRadial_eq]
    rw [hf,hf] at hhi
    rw [intervalRadial,intervalNum_eq,intervalNum_eq]
    exact hhi

theorem jointCovered {f : Bool → Bool → Fin 3 → Basis → ℕ}
    (hf : ∀ a b s u, f a b s u = num a b s u)
    {s : Fin 3} {x y z : Basis → ℕ}
    (h : ∀ u, jointCheck f s u (x u) (y u) (z u) = true) :
    Valid s (inflate x) ∧ Covered true s y ∧ Covered false s z :=
  ⟨fun u => (jointCheck_sound hf (h u)).1,
   fun u => (jointCheck_sound hf (h u)).2.1,
   fun u => (jointCheck_sound hf (h u)).2.2⟩

end Physical186.FaceMatrix
