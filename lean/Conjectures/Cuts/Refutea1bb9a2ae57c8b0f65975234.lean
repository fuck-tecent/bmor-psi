import Mathlib

/- A segmented sieve on 2763 consecutive positions. In this interval
   88 distinct primes work for the first target, and the two masks
   for the second target have empty intersection. -/

namespace Window

private theorem segBits (p m i : ℕ) (hp : 0 < p) (hi : i < p * m) :
    ((2 ^ (p * m) - 1) / (2 ^ p - 1)).testBit i = true ↔ p ∣ i := by
  have hp' : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have step : (2 ^ (p * (m + 1)) - 1) / (2 ^ p - 1) =
        2 ^ p * ((2 ^ (p * m) - 1) / (2 ^ p - 1)) + 1 := by
      obtain ⟨q,hq⟩ := Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p m)
      have hk : 2 ^ (p * m) = (2 ^ p - 1) * q + 1 := by
        rw [← hq, Nat.sub_add_cancel (Nat.two_pow_pos _)]
      have he : 2 ^ (p * (m + 1)) - 1 = (2 ^ p - 1) * (2 ^ p * q + 1) := by
        rw [Nat.mul_succ, pow_add, hk, add_mul, one_mul, Nat.add_sub_assoc hp'.le]
        ring
      have hpos : 0 < 2 ^ p - 1 := by omega
      rw [he,hq,Nat.mul_div_cancel_left _ hpos,Nat.mul_div_cancel_left _ hpos]
    rw [step,Nat.testBit_two_pow_mul_add _ hp']
    split
    · rename_i h
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      exact (ih (i-p) (by omega)).trans (Nat.dvd_sub_iff_left (by omega) (dvd_refl p))

def A : ℕ := 2785146369905436111041237133792263312236568562022882126533498422158404756236217377971837249843511521572170010931481648319877811988189517280068562811799066774550133238150929569367081262146267751948782236236082796407371849313236051902480165783828438299713431992700861920490981336678957358177731576130899879226920089755945251850541760211732353919403740881132054998742062118342008166542630097006352528373536129565884235154617401204368882341043627289045876451231332709925031637479853081910879722159969186412498526228073873744672507772808392858299901819323039534085094895339645020027382173243868412272170539097462847266220403049360707052822383274336144076766905549119724097912795589013920130318858105771395977217890670062355882562268581718540127027194844425782955000547849574882959436043952405953076222993966759144236945113575788579405829

def B : ℕ := 3482112930404935382610801985028298946319928305819669385505297603851566384822150594874613335076091566180754677699693619819833868103038782778656800951815942343087118473892323731815293892304671843087857260167878005901523277974517386373761923531935053356940630186612568529130023572328173245333141682319945170839179849461689851483442446002428782449273931415903213331284745267655572650124498217490609491088803119636150298931214199951011642905427119115873769364117092836222127308668952384617940423396034351560392149353954318837056640586444404066841492007243355785868611935909420080444999314560904519925156503290409611298260692031498474620402814046002984895407569133857558563273683414389503195745219973304705513523725899754358419231475076999047802599280436529422167827480675371062803434946789775640703050143191243800194857125605180757245953

def C : ℕ := 174071814126710664527316661147780561991382779194198454103948884434553412056244298474969017745503387151043869381814156444317010815156668271360270657753937933164691695483144629400876616275195481939661185910634842961098322913415035258367706647049909345933567303178110023203272956854283738541385339467686100041833932888329031312493836011911937047280661270892242050015149387802187634069414564251929279368325553974428907647501007540605758802391475434406626197450011972963550912650413413060684103575571378795099679152637880449378292807057272683719451004084289060938680067440531538692538504420252791148876951602855134630371003096163880742514083208512901205893933673028510250730885664071877753785281538227455215001894059892665392234315197224632978096787063657328959848914346394543899616788900666699172087787376956020716640271090312431075328

private def point (n : ℕ) (rev : Bool) (i : ℕ) :=
  if rev then n-i else n+i

private def seg (n : ℕ) (rev : Bool) (p : ℕ) : ℕ :=
  (((1 <<< (p * (2763/p + 2))) - 1) / ((1 <<< p) - 1)) >>>
    (if rev then p - n % p else n % p)

private theorem seg_spec (n : ℕ) (rev : Bool) (hn : 1000000 ≤ n)
    (p i : ℕ) (hp : 0 < p) (hi : i < 2763) :
    (seg n rev p).testBit i = true ↔ p ∣ point n rev i := by
  simp only [seg,Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul]
  have hb : (if rev then p - n % p else n % p)+i < p * (2763/p + 2) := by
    have := Nat.mod_lt n hp
    have := Nat.lt_mul_div_succ 2763 hp
    rw [Nat.mul_succ]
    split <;> omega
  rw [segBits _ _ _ hp hb]
  cases rev
  · change p ∣ n % p + i ↔ p ∣ n+i
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
  · change p ∣ p - n % p + i ↔ p ∣ n-i
    have he : p - n % p + i + (n-i) = p*(n/p+1) := by
      rw [Nat.mul_succ]
      have := Nat.mod_add_div n p
      have := Nat.mod_lt n hp
      omega
    have hd : p ∣ p - n % p + i + (n-i) := he.symm ▸ dvd_mul_right p _
    exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hd,fun h => (Nat.dvd_add_iff_left h).mpr hd⟩

private def many (n : ℕ) (rev : Bool) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => many n rev a k ||| seg n rev (a+k)

private theorem many_spec (n : ℕ) (rev : Bool) (hn : 1000000 ≤ n) (a k i : ℕ) (ha : 0 < a) (hi : i < 2763) :
    (many n rev a k).testBit i = true ↔ ∃ p, a ≤ p ∧ p < a+k ∧ p ∣ point n rev i := by
  induction k with
  | zero =>
    simp only [many,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨p,h₁,h₂,_⟩
    omega
  | succ k ih =>
    rw [many,Nat.testBit_or,Bool.or_eq_true,ih,seg_spec _ _ hn _ _ (by omega) hi]
    constructor
    · rintro (⟨p,h₁,h₂,hd⟩|hd)
      · exact ⟨p,h₁,by omega,hd⟩
      · exact ⟨a+k,by omega,by omega,hd⟩
    · rintro ⟨p,h₁,h₂,hd⟩
      by_cases hp : p = a+k
      · exact Or.inr (hp ▸ hd)
      · exact Or.inl ⟨p,h₁,by omega,hd⟩

private def whole (n : ℕ) (rev : Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => whole n rev k ||| many n rev (2+64*k) 64

private theorem whole_spec (n : ℕ) (rev : Bool) (hn : 1000000 ≤ n) (k i : ℕ) (hi : i < 2763) :
    (whole n rev k).testBit i = true ↔ ∃ p, 2 ≤ p ∧ p < 2+64*k ∧ p ∣ point n rev i := by
  induction k with
  | zero =>
    simp only [whole,Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨p,h₁,h₂,_⟩
    omega
  | succ k ih =>
    rw [whole,Nat.testBit_or,Bool.or_eq_true,ih,many_spec _ _ hn _ _ _ (by omega) hi]
    constructor
    · rintro (⟨p,h₁,h₂,hd⟩|⟨p,h₁,h₂,hd⟩) <;> exact ⟨p,by omega,by omega,hd⟩
    · rintro ⟨p,h₁,h₂,hd⟩
      by_cases hp : p < 2+64*k
      · exact Or.inl ⟨p,h₁,hp,hd⟩
      · exact Or.inr ⟨p,by omega,by omega,hd⟩

private def bits (n : ℕ) (rev : Bool) : ℕ :=
  ((1 <<< 2763) - 1) ^^^ (whole n rev 42 % (1 <<< 2763))

private theorem bits_ok (n : ℕ) (rev : Bool) (hn : 1000000 ≤ n) (hn' : n ≤ 7000000)
    (i : ℕ) (hi : i < 2763) :
    (bits n rev).testBit i = true ↔ Nat.Prime (point n rev i) := by
  simp only [bits,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  rw [← Bool.not_eq_true,whole_spec _ _ hn _ _ hi]
  have hb : 9999 ≤ point n rev i ∧ point n rev i ≤ 7003000 := by
    unfold point
    split <;> omega
  constructor
  · intro h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega,?_⟩
    intro p hp hq hd
    have hs := Nat.sqrt_le_sqrt hb.2
    exact h ⟨p,hp,lt_of_le_of_lt (hq.trans hs) (Nat.sqrt_lt.mpr (by decide)),hd⟩
  · rintro hp ⟨p,h₁,h₂,hd⟩
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem eq_A : A = bits 1383377 false := by
  decide +kernel

theorem A_ok (i : ℕ) (hi : i < 2763) :
    A.testBit i = true ↔ Nat.Prime (1383377 + i) := by
  rw [eq_A, bits_ok _ _ (by decide) (by decide) _ hi]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem eq_B : B = bits 6844843 true := by
  decide +kernel

theorem B_ok (i : ℕ) (hi : i < 2763) :
    B.testBit i = true ↔ Nat.Prime (8228220 - (1383377 + i)) := by
  rw [eq_B, bits_ok _ _ (by decide) (by decide) _ hi]
  change Nat.Prime (6844843 - i) ↔ _
  rw [show 8228220 - (1383377 + i) = 6844843 - i by omega]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem eq_C : C = bits 3986457 true := by
  decide +kernel

theorem C_ok (i : ℕ) (hi : i < 2763) :
    C.testBit i = true ↔ Nat.Prime (5369834 - (1383377 + i)) := by
  rw [eq_C, bits_ok _ _ (by decide) (by decide) _ hi]
  change Nat.Prime (3986457 - i) ↔ _
  rw [show 5369834 - (1383377 + i) = 3986457 - i by omega]

end Window

namespace Window
open Finset

def witness (i : Fin 88) : ℕ :=
  (0xacaa98a92a74a4ca32a28a10a0a9da9d49ce9b69b499c9989629609569488de8b88b289083681080c7e87e67e07da79e78678277a72c72270e7026ec6ea6cc6c86b46a467e6686426326185fc5cc5c05be5ba55453652a5105044e64d43f63ce39e35633032c2e82dc2d22ca2be2b428a21c2181f818817c16e1681140d40ce08c048000 >>> (12*i.val)) % 4096

theorem large : 88 ≤ ((Icc 1383377 1386139).filter
    (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (8228220-p))).card := by
  have hm : StrictMono witness := by
    apply Fin.strictMono_iff_lt_succ.mpr
    decide +kernel
  have bits : ∀ i : Fin 88, witness i < 2763 ∧ A.testBit (witness i) = true ∧
      B.testBit (witness i) = true := by decide +kernel
  let val (i : Fin 88) := 1383377 + witness i
  have hinj : Function.Injective val := by
    intro i j h
    exact hm.injective (Nat.add_left_cancel h)
  rw [← Fintype.card_fin 88, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn val _ hinj.injOn
  intro i _
  obtain ⟨hi,ha,hb⟩ := bits i
  exact mem_filter.mpr ⟨mem_Icc.mpr (by unfold val; omega),(A_ok _ hi).mp ha,(B_ok _ hi).mp hb⟩

theorem empty (q : ℕ) (hq : q ∈ Icc 1383377 1386139)
    (ha : Nat.Prime q) (hc : Nat.Prime (5369834-q)) : False := by
  have mask : A &&& C = 0 := by decide +kernel
  obtain ⟨lo,hi⟩ := mem_Icc.mp hq
  let i := q-1383377
  have hlt : i < 2763 := by unfold i; omega
  have h : (A &&& C).testBit i = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,A_ok _ hlt,C_ok _ hlt,show 1383377+i=q by unfold i;omega]
    exact ⟨ha,hc⟩
  simp [mask] at h
end Window



theorem Conjectures.Cuts.Refutea1bb9a2ae57c8b0f65975234 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 22 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        ∀ m : ℕ, N ≤ m → m < 2*N → Even m →
          ∀ u v : ℕ, 3 ≤ u → u ≤ v → 2*v ≤ N →
            k * Nat.log 2 k ≤ ((Finset.Icc u v).filter
              (fun p => Nat.Prime p ∧ Nat.Prime (n-p))).card →
              ∃ q ∈ Finset.Icc u v, Nat.Prime q ∧ Nat.Prime (m-q)) := by
  intro h
  have bound : 22 * Nat.log 2 22 = 88 := by decide +kernel
  obtain ⟨q,hq,ha,hc⟩ := h 22 (by decide) 8228220 (by decide) (by decide) (by decide)
    5369834 (by decide) (by decide) (by decide) 1383377 1386139
    (by decide) (by decide) (by decide) (bound.le.trans Window.large)
  exact Window.empty q hq ha hc
