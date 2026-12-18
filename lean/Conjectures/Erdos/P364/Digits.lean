import Mathlib

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Pack.lean -/
section
namespace BealWork.Packed

def digit (w x i : ℕ) := x / (2^w)^i % 2^w
def Small (w x M : ℕ) : Prop := ∀ i : ℕ, digit w x i ≤ M

variable {w x y i M N : ℕ}

lemma digit_lt (w x i : ℕ) : digit w x i < 2^w :=
  Nat.mod_lt _ (by positivity)

lemma digit_zero (w i : ℕ) : digit w 0 i = 0 := by simp [digit]

lemma digit_bit (w x i k : ℕ) :
    (digit w x i).testBit k = (decide (k < w) && x.testBit (w*i+k)) := by
  rw [digit,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

lemma digit_and (w x y i : ℕ) : digit w (x &&& y) i = digit w x i &&& digit w y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [digit_bit,Nat.testBit_and]
  cases decide (k < w) <;> simp

lemma digit_or (w x y i : ℕ) : digit w (x ||| y) i = digit w x i ||| digit w y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [digit_bit,Nat.testBit_or]
  cases decide (k < w) <;> simp

lemma digit_xor (w x y i : ℕ) : digit w (x ^^^ y) i = digit w x i ^^^ digit w y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [digit_bit,Nat.testBit_xor]
  cases decide (k < w) <;> simp

lemma digit_mask (w x y k i : ℕ) (h : digit w y i = 2^k-1) :
    digit w (x &&& y) i = digit w x i % 2^k := by
  rw [digit_and,h,Nat.and_two_pow_sub_one_eq_mod]

private lemma div_add (n a b : ℕ) (hn : 0 < n) (h : a % n+b % n < n) :
    (a+b)/n = a/n+b/n := by
  have he : a+b = a % n+b % n + n*(a/n+b/n) := by
    rw [mul_add]
    have h₁ := Nat.mod_add_div a n
    have h₂ := Nat.mod_add_div b n
    omega
  rw [he,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt h,zero_add]

private lemma div_mul (n a b : ℕ) (hn : 0 < n) (h : a % n*b < n) :
    (a*b)/n = a/n*b := by
  have he : a*b = a % n*b + n*(a/n*b) := by
    rw [← mul_assoc,← add_mul,Nat.mod_add_div]
  rw [he,Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt h,zero_add]

lemma no_carry_add (h : ∀ j, digit w x j + digit w y j < 2^w) (i : ℕ) :
    (x+y)/(2^w)^i = x/(2^w)^i + y/(2^w)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [pow_succ,← Nat.div_div_eq_div_mul,ih]
    exact div_add _ _ _ (by positivity) (h i)

lemma no_carry_mul (h : ∀ j, digit w x j * y < 2^w) (i : ℕ) :
    (x*y)/(2^w)^i = x/(2^w)^i * y := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [pow_succ,← Nat.div_div_eq_div_mul,ih]
    exact div_mul _ _ _ (by positivity) (h i)

lemma digit_add (h : ∀ j, digit w x j + digit w y j < 2^w) (i : ℕ) :
    digit w (x+y) i = digit w x i + digit w y i := by
  unfold digit at h ⊢
  rw [no_carry_add h,Nat.add_mod,Nat.mod_eq_of_lt (h i)]

lemma digit_mul (h : ∀ j, digit w x j * y < 2^w) (i : ℕ) :
    digit w (x*y) i = digit w x i * y := by
  unfold digit at h ⊢
  rw [no_carry_mul h,← Nat.mod_mul_mod,Nat.mod_eq_of_lt (h i)]

lemma Small.add_digit (hx : Small w x M) (hy : Small w y N) (hs : M+N < 2^w) (i : ℕ) :
    digit w (x+y) i = digit w x i + digit w y i :=
  digit_add (fun j => lt_of_le_of_lt (Nat.add_le_add (hx j) (hy j)) hs) i

lemma Small.mul_digit (hx : Small w x M) (hs : M*y < 2^w) (i : ℕ) :
    digit w (x*y) i = digit w x i * y :=
  digit_mul (fun j => lt_of_le_of_lt (Nat.mul_le_mul_right _ (hx j)) hs) i

lemma Small.add (hx : Small w x M) (hy : Small w y N) (hs : M+N < 2^w) :
    Small w (x+y) (M+N) := fun i => by
  rw [hx.add_digit hy hs]; exact Nat.add_le_add (hx i) (hy i)

lemma Small.mul (hx : Small w x M) (hs : M*y < 2^w) :
    Small w (x*y) (M*y) := fun i => by
  rw [hx.mul_digit hs]; exact Nat.mul_le_mul_right _ (hx i)

end BealWork.Packed
end

/- Broadcast.lean -/
section
namespace BealWork.Packed

def ones (w n : ℕ) : ℕ := (2^(w*n)-1)/(2^w-1)
def fill (w n x : ℕ) : ℕ := ones w n * x

variable {w n x y k i m : ℕ}

lemma base_gt (hw : 0 < w) : 1 < 2^w :=
  one_lt_pow₀ (by decide) hw.ne'

private lemma rep_eq (w n : ℕ) :
    2^(w*(n+1))-1 = (2^w-1) + 2^w * (2^(w*n)-1) := by
  have h0 : 1 ≤ 2^(w*n) := one_le_pow₀ (by decide)
  rw [Nat.mul_succ,pow_add,mul_comm (2^(w*n)),Nat.mul_sub,mul_one]
  have := Nat.mul_le_mul_left (2^w) h0
  have h1 : 1 ≤ 2^w := one_le_pow₀ (by decide)
  omega

lemma ones_succ (hw : 0 < w) (n : ℕ) :
    ones w (n+1) = 1 + 2^w * ones w n := by
  have h := base_gt hw
  have hdiv : 2^w-1 ∣ 2^(w*n)-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [rep_eq]
      exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)
  have he : 2^(w*(n+1))-1 = (2^w-1)*(1+2^w*ones w n) := by
    rw [rep_eq,mul_add,mul_one,mul_left_comm (2^w-1),ones,Nat.mul_div_cancel' hdiv]
  change (2^(w*(n+1))-1)/(2^w-1) = _
  rw [he,Nat.mul_div_cancel_left _ (by omega : 0 < 2^w-1)]

lemma ones_small (hw : 0 < w) (n : ℕ) (i : ℕ) :
    digit w (ones w n) i = if i<n then 1 else 0 := by
  have hv := base_gt hw
  induction n generalizing i with
  | zero => simp [ones,digit]
  | succ n ih =>
    rw [ones_succ hw]
    cases i with
    | zero =>
      simp only [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hv, Nat.succ_pos,ite_true]
    | succ i =>
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt hv,zero_add]
      simpa only [digit,Nat.succ_lt_succ_iff] using ih i

lemma digit_fill (hw : 0 < w) (hx : x < 2^w) (n i : ℕ) :
    digit w (fill w n x) i = if i<n then x else 0 := by
  have ho : Small w (ones w n) 1 := fun j => by rw [ones_small hw]; split <;> decide
  unfold fill
  rw [ho.mul_digit (by simpa using hx : 1*x < 2^w),ones_small hw]
  split <;> simp

lemma small_fill (hw : 0 < w) (hx : x < 2^w) (n : ℕ) : Small w (fill w n x) x :=
  fun j => by rw [digit_fill hw hx]; split <;> omega

lemma filled (hw : 0 < w) (hx : x < 2^w) (hi : i<n) :
    digit w (fill w n x) i = x := by rw [digit_fill hw hx,ite_eq_left hi]

lemma small_mask (hx : Small w y m) (x : ℕ) : Small w (x &&& y) m := fun j => by
  rw [digit_and]
  exact Nat.and_le_right.trans (hx j)

lemma shifted_bit (hw : 0 < w) (hk : k<w) (x i : ℕ) :
    digit w (x >>> k) i % 2 = digit w x i / 2^k % 2 := by
  have h : digit w (x >>> k) i % 2 = 1 ↔ digit w x i / 2^k % 2 = 1 := by
    have he : (digit w (x >>> k) i).testBit 0 = (digit w x i).testBit k := by
      rw [digit_bit,digit_bit,decide_eq_true hw,decide_eq_true hk,Nat.testBit_shiftRight]
      simp [Nat.add_comm k]
    simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_decide] at he
    exact he
  omega

def bits (w n k x : ℕ) := (x >>> k) &&& ones w n

lemma bit_digit (hw : 0 < w) (hk : k<w) (hi : i<n) (x : ℕ) :
    digit w (bits w n k x) i = digit w x i / 2^k % 2 := by
  rw [bits,digit_mask _ _ _ 1 _ (by rw [ones_small hw,ite_eq_left hi]; decide),pow_one,shifted_bit hw hk]

lemma bits_small (hw : 0 < w) (n k x : ℕ) : Small w (bits w n k x) 1 :=
  small_mask (fun j => by rw [ones_small hw]; split <;> decide) _

end BealWork.Packed
end

/- Wire.lean -/
section
namespace BealWork.Packed

abbrev width : ℕ := 80
abbrev bias : ℕ := 2^55
abbrev span : ℕ := 2^56
abbrev top : ℕ := 2^79
abbrev gate : ℕ := 2^40

structure Wire (i x h : ℕ) (v : ℤ) : Prop where
  small : Small width x h
  exact' : (digit width x i : ℤ) = v

variable {i x y h h' n k r : ℕ} {u v : ℤ}

lemma Wire.add (ha : Wire i x h u) (hb : Wire i y h' v) (hc : h+h' < 2^width) :
    Wire i (x+y) (h+h') (u+v) := by
  refine ⟨ha.small.add hb.small hc,?_⟩
  rw [ha.small.add_digit hb.small hc,Int.natCast_add,ha.exact',hb.exact']

lemma Wire.scale (ha : Wire i x h u) (r : ℕ) (hc : h*r < 2^width) :
    Wire i (x*r) (h*r) (u*r) := by
  refine ⟨ha.small.mul hc,?_⟩
  rw [ha.small.mul_digit hc,Int.natCast_mul,ha.exact']

lemma Wire.times (ha : Wire i x h u) (hr : r ≤ 128) (hc : h*128 < 2^width) :
    Wire i (x*r) (h*128) (u*r) := by
  have hh := Nat.mul_le_mul_left h hr
  have he := ha.scale r (hh.trans_lt hc)
  exact ⟨fun j => le_trans (he.small j) hh,he.exact'⟩

lemma Wire.weaken (ha : Wire i x h u) (hh : h ≤ h') (he : u = v) :
    Wire i x h' v := ⟨fun j => (ha.small j).trans hh,ha.exact'.trans he⟩

lemma Wire.value (ha : Wire i x h u) (he : u = v) :
    Wire i x h v := ha.weaken (le_refl _) he

lemma Wire.fixed (hi : i < n) (hh : h < 2^width) :
    Wire i (fill width n h) h h :=
  ⟨small_fill (by decide) hh n,by rw [filled (by decide) hh hi]⟩

def lane (n k x : ℕ) := bits width n k x
def IsOn (i m : ℕ) := digit width m i = 1
instance (i m : ℕ) : Decidable (IsOn i m) := by unfold IsOn; infer_instance

lemma lane_eq (hi : i<n) (hk : k<width) :
    IsOn i (lane n k x) ↔ digit width x i / 2^k % 2 = 1 := by
  rw [IsOn,lane,bit_digit (by decide) hk hi]

lemma bit_gate (hi : i<n) (hk : k<width) (hh : Wire i x h u)
    (hu : u < (2:ℤ)^(k+1)) :
    IsOn i (lane n k x) ↔ (2:ℤ)^k ≤ u := by
  rw [lane_eq hi hk,← hh.exact']
  rw [← hh.exact'] at hu
  have he : digit width x i < 2^(k+1) := by exact_mod_cast hu
  have ht : digit width x i / 2^k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ']
    exact he
  have hy : 1 ≤ digit width x i / 2^k ↔ 1 * 2^k ≤ digit width x i :=
    Nat.le_div_iff_mul_le (by positivity)
  norm_cast
  rw [Nat.mod_eq_of_lt ht]
  simp only [one_mul] at hy
  omega

def selector (m : ℕ) := m * (span-1)
def choose (n m x y : ℕ) :=
  let z := selector m
  (x &&& z) ||| (y &&& (fill width n (span-1) ^^^ z))

structure Switch (n m : ℕ) : Prop where
  bit : Small width m 1
  stop : ∀ j, n ≤ j → digit width m j = 0

lemma lane_switch (n k x : ℕ) : Switch n (lane n k x) := by
  refine ⟨bits_small (by decide) n k x,?_⟩
  intro j hj
  rw [lane,bits,digit_and,ones_small (by decide),ite_eq_right (by omega : ¬ j<n),
    Nat.and_zero]

lemma choose_digit {m : ℕ} (hm : Switch n m) (x y i : ℕ) :
    digit width (choose n m x y) i =
      if i < n then (if IsOn i m then digit width x i else digit width y i) % span else 0 := by
  unfold choose selector IsOn
  simp only [digit_or,digit_and,digit_xor,
    hm.bit.mul_digit (by decide : 1*(span-1) < 2^width),
    digit_fill (by decide : 0<width) (by decide : span-1 < 2^width)]
  split_ifs with hi he
  · rw [he,one_mul,Nat.xor_self,Nat.and_zero,Nat.or_zero,Nat.and_two_pow_sub_one_eq_mod]
  · have := hm.bit i
    rw [show digit width m i=0 by omega,zero_mul,Nat.xor_zero,Nat.and_zero,
      Nat.zero_or,Nat.and_two_pow_sub_one_eq_mod]
  · rw [hm.stop i (by omega),zero_mul,Nat.xor_zero,Nat.and_zero,Nat.and_zero,Nat.zero_or]

lemma choose_small {m : ℕ} (hm : Switch n m) (x y : ℕ) :
    Small width (choose n m x y) (span-1) := by
  intro i
  rw [choose_digit hm]
  split
  · have := Nat.mod_lt (if IsOn i m then digit width x i else digit width y i)
      (by decide : 0<span)
    omega
  · exact Nat.zero_le _

end BealWork.Packed
end

/- WheelScan.lean -/
section
namespace BealWork.Sieve
open BealWork.Packed

def eachBit (test : ℕ → Bool) (offset : ℕ) : ℕ → ℕ → Bool
  | 0, m => m == 0
  | h+1, m => if m = 0 then true else
    test (offset+m.log2) && eachBit test offset h (m ^^^ (1 <<< m.log2))

def scan (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, off, t, m => eachBit test off t m
  | h+1, off, t, m =>
    if t ≤ 1024 then eachBit test off t m else
    let u := t/2
    scan test h off u (m &&& (2^u-1)) && scan test h (off+u) (t-u) (m >>> u)

variable {test : ℕ → Bool} {i t h m off w r : ℕ}

lemma eachBit_ok (hh : eachBit test off h m = true) (hi : m.testBit i = true) :
    test (off+i) = true := by
  induction h generalizing m with
  | zero =>
    rw [eachBit,beq_iff_eq] at hh
    simp [hh] at hi
  | succ h ih =>
    rw [eachBit] at hh
    split at hh
    · subst m; simp at hi
    rw [Bool.and_eq_true] at hh
    by_cases e : m.log2 = i
    · rw [← e,hh.1]
    apply ih hh.2
    rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      decide_eq_false e,hi]
    rfl

lemma scan_ok (hh : scan test h off t m = true) (hi : m.testBit i = true) :
    test (off+i) = true := by
  induction h generalizing i t off m with
  | zero => exact eachBit_ok hh hi
  | succ h ih =>
    rw [scan] at hh
    split at hh
    · exact eachBit_ok hh hi
    dsimp only at hh
    rw [Bool.and_eq_true] at hh
    by_cases e : i < t / 2
    · apply ih hh.1
      rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi,decide_eq_true e]
      rfl
    rw [show off+i=off+t/2+(i-t/2) by omega]
    apply ih hh.2
    rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega : t/2 ≤ i),hi]

def residueMask (t w r : ℕ) :=
  if t ≤ w then (if r < t then 1 <<< r else 0)
  else ones w (t/w+1) <<< r

lemma ones_bit (hw : 0 < w) {n : ℕ} (ht : i/w < n) :
    (ones w n).testBit i = decide (i % w=0) := by
  have hm := Nat.mod_lt i hw
  have hh := digit_bit w (ones w n) (i/w) (i % w)
  rw [ones_small hw,ite_eq_left ht,decide_eq_true hm,Bool.true_and,
    Nat.div_add_mod] at hh
  rw [← hh,show 1 = (2:ℕ)^0 by rfl,Nat.testBit_two_pow]
  simp [eq_comm]

lemma in_mask (hw : 0 < w) (hr : r<w) (hi : i<t) :
    (residueMask t w r).testBit i = true ↔ i % w = r := by
  unfold residueMask
  split
  · rw [Nat.mod_eq_of_lt (show i<w by omega)]
    split
    · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]
    simp; omega
  rw [Nat.testBit_shiftLeft,ones_bit hw (by
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i-r ≤ t))),
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨hir,h⟩
    rw [← Nat.sub_add_cancel hir,Nat.add_mod,h,Nat.mod_eq_of_lt hr,zero_add,Nat.mod_eq_of_lt hr]
  intro h
  have hh := Nat.mod_add_div i w
  rw [h] at hh
  exact ⟨by omega,by rw [show i-r=w*(i/w) by omega,Nat.mul_mod_right]⟩

end BealWork.Sieve
end

/- WheelBits.lean -/
section
namespace BealWork.Sieve


 
def indexTable : ℕ :=
  43919274816343997405390788135388552461022785242418086481824497263820325300439144304674754830834465675360172668727639997068614146861176994487092559178390189019351704127577150995349147241531686248472080790692243891326359284852663552762555023946018507891569598969717653676217003839785708974759636292999463472003755453673078340681502964684075186904857029202236836926650369957125739639880944281769398807262394087456472737919862140689881494780065027610749284459855710749310916368189133220458437747854 * 10^2700 +
  240209841992285077634894003604257250583547267981134754358614356689359237972495606046802989479199536751073774902814462349234417370563761542485931972189271590844428068343330855060818943777220616497494326694936252274508314656230672584979423627393144893471778105542511533720618887078589818567274644599087735152896700222476781639170783042695201285168596883345860129204933249393597708143629372743513094267765869877306408330927591533470537348993472941344454944066112708744911569901719660856508349148458342322966460830702007687110531106307779582740 * 10^2160 +
  517903254766122979172369686388951895484677196595563207828109482636115039603917866827450552146048852317493130991386194775476428929870993587609650521320814935005126228815842021863567679462547966838667589893758075523987415791418242442229206544679509373058078706570242799986214709642501044906037570612419967213123509831444471922478121595285349827015584677262282847307739070595863284711476058317314241823918090493707797956982093684827435039859274222712149149516940079841906318055934960409592335208911139150798939038790426802518409983344267102112 * 10^1620 +
  577548562347837242440534970153817383876979672868164500360013370744544687823373728586101281262353124101916812408604114914349102734045239613066962021544998254133804917374232012508617927047318060883140260266302774433217952435517943180734040795976911096423824414543672844985880210999869521725772058946836268004580843720207653248277016628369136846320088324932449793678179010333503425001484733038787485327282823692827734971561375355753075528333624861528070060142512182365116341858401006076624062642440293048284221949722771838651106325802675200728 * 10^1080 +
  480729529195904116865622367774036720182734080370687952361038494074070739527043781136605656099644441701000317937899967803825354938889180780072646266194901526852767497713950847470170636372530605350961891697611461453334147970863498836493357011105590442948688947551524256913718597808451432418887650768809442573108520267317432767273561637564484807043223571973218751750800886690469329005805653144444212909514950881310422194474726735464842830988213114192341462246806110618897027125559366604134355175143020707694095894729926337474876000666119776041 * 10^540 +
  57588699998875093398909004983595890004773541173554151000463742265188440668463905571741939661916976730578463606012976571539844481505782727996840333410466527868191056511536573766049842258688370961856388097366483119732156220014774484167260170980365869941394011293532520320534697649735794786306692504886872301694605606655023200059430212840255590614860301569034902820283976492639236138700021207588710601346421278833019774353431476908423480147009235183724616352313761626287328842181351868548725061992107899992415249610217228581377429459723878400 * 10^0

def bitOf (m : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight indexTable (Nat.mul 10 (Nat.mod m 1061))) 1024

def checkBits (test : ℕ → Bool) (offset : ℕ) : ℕ → ℕ → Bool
  | 0, m => m == 0
  | h+1, m =>
    bif Nat.beq m 0 then true else
    let y := Nat.land m (Nat.sub m 1)
    let b := Nat.xor m y
    let j := bitOf b
    (Nat.beq b (Nat.shiftLeft 1 j) && test (Nat.add offset j)) && checkBits test offset h y

def scanBits (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, off, t, m => checkBits test off t m
  | h+1, off, t, m =>
    if t ≤ 1024 then checkBits test off t m else
    let u := t/2
    scanBits test h off u (m &&& (2^u-1)) && scanBits test h (off+u) (t-u) (m >>> u)

variable {test : ℕ → Bool} {i t h m off w r : ℕ}

lemma checkBits_ok (hh : checkBits test off h m = true) (hi : m.testBit i = true) :
    test (off+i) = true := by
  induction h generalizing m with
  | zero =>
    rw [checkBits,beq_iff_eq] at hh
    simp [hh] at hi
  | succ h ih =>
    rw [checkBits] at hh
    cases h0 : Nat.beq m 0 with
    | true =>
      rw [Nat.beq_eq] at h0
      simp [h0] at hi
    | false =>
      rw [h0] at hh
      let y := m &&& (m-1)
      let b := m ^^^ y
      let j := bitOf b
      change ((Nat.beq b (1 <<< j) && test (off+j)) && checkBits test off h y) = true at hh
      rw [Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at hh
      by_cases e : j = i
      · rw [← e,hh.1.2]
      apply ih hh.2
      have hbit := congrArg (fun z : ℕ => z.testBit i) hh.1.1
      change (m ^^^ y).testBit i = (1 <<< j : ℕ).testBit i at hbit
      rw [Nat.testBit_xor,hi,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
        decide_eq_false e] at hbit
      simpa using hbit

lemma scanBits_ok (hh : scanBits test h off t m = true) (hi : m.testBit i = true) :
    test (off+i) = true := by
  induction h generalizing i t off m with
  | zero => exact checkBits_ok hh hi
  | succ h ih =>
    rw [scanBits] at hh
    split at hh
    · exact checkBits_ok hh hi
    dsimp only at hh
    rw [Bool.and_eq_true] at hh
    by_cases e : i < t / 2
    · apply ih hh.1
      rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi,decide_eq_true e]
      rfl
    rw [show off+i=off+t/2+(i-t/2) by omega]
    apply ih hh.2
    rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (by omega : t/2 ≤ i),hi]

end BealWork.Sieve
end
