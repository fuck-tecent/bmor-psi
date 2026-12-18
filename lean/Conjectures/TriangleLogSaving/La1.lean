import Conjectures.TriangleLogSaving.La1.Core

section
namespace LA1.Cert
open Finset
def allProd : Nat → Nat → Nat
  | 0, a => a + 1
  | k+1, a => allProd k (2*a) * allProd k (2*a+1)

def candidate (m : Nat) : Nat :=
  if 29 < m && Nat.gcd m (allProd (if m ≤ 256 then 4 else 8) 0) == 1 then m else 1

def prodTree : Nat → Nat → Nat
  | 0, a => candidate (a+1)
  | k+1, a => prodTree k (2*a) * prodTree k (2*a+1)


abbrev Fr := ℕ × ℕ

noncomputable def FrVal (v : Fr) : ℝ := v.1 / (v.2:ℝ)
def FrMul (x y : Fr) : Fr := (x.1*y.1, x.2*y.2)

theorem FrVal_mul (x y : Fr) : FrVal (FrMul x y) = FrVal x * FrVal y := by
  simp only [FrVal, FrMul, Nat.cast_mul, div_mul_div_comm]

theorem FrVal_nonneg (x : Fr) : 0 ≤ FrVal x := by
  unfold FrVal
  positivity

def fold (m : Nat) : Nat → Nat → Fr
  | 0, a => if 29 < a+1 ∧ (a+1) ∣ m then (a,a-1) else (1,1)
  | k+1, a => let x := Nat.gcd m (prodTree (k+1) a)
              if x = 1 then (1,1) else FrMul (fold x k (2*a)) (fold x k (2*a+1))

theorem coprime_all {p : ℕ} (hp : p.Prime) (k a : ℕ) (h : (a+1)*2^k < p) :
    p.Coprime (allProd k a) := by
  induction k generalizing a with
  | zero =>
    rw [allProd]
    simp only [pow_zero, mul_one] at h
    exact hp.coprime_iff_not_dvd.mpr (fun hf => (Nat.le_of_dvd (by omega) hf).not_gt h)
  | succ k ih =>
    rw [allProd]
    rw [pow_succ, ← mul_assoc, mul_right_comm] at h
    apply Nat.Coprime.mul_right
    · exact ih _ ((Nat.mul_le_mul_right _ (by omega : 2*a + 1 ≤ (a+1)*2)).trans_lt h)
    · exact ih _ ((Nat.mul_le_mul_right _ (by omega : 2*a+1 + 1 ≤ (a+1)*2)).trans_lt h)

theorem candidate_prime {p : ℕ} (hp : p.Prime) (hb : 29 < p) : candidate p = p := by
  have hg : Nat.gcd p (allProd (if p ≤ 256 then 4 else 8) 0) = 1 := by
    apply Nat.Coprime.gcd_eq_one
    apply coprime_all hp
    split <;> norm_num <;> omega
  simp [candidate, hb, hg]

theorem tree_dvd {p : ℕ} (hp : p.Prime) (hb : 29 < p) (k a : ℕ) (h₁ : a*2^k < p)
    (h₂ : p ≤ (a+1)*2^k) : p ∣ prodTree k a := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero, mul_one] at h₁ h₂
    rw [prodTree, show a+1 = p by omega, candidate_prime hp hb]
  | succ k ih =>
    rw [prodTree]
    have h₃ : 2*a*2^k < p := by convert h₁ using 1; ring
    have h₄ : p ≤ (2*a+1+1)*2^k := by convert h₂ using 1; ring
    by_cases h : p ≤ (2*a+1)*2^k
    · exact dvd_mul_of_dvd_left (ih _ h₃ h) _
    · exact dvd_mul_of_dvd_right (ih _ (lt_of_not_ge h) h₄) _

noncomputable def ratio (p : ℕ) : ℝ := ((p:ℝ)-1)/((p:ℝ)-2)

theorem ratio_one {p : ℕ} (h : 29 < p) : 1 ≤ ratio p := by
  have hp : (29:ℝ) < p := by exact_mod_cast h
  unfold ratio
  rw [le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)]
  linarith

theorem leaf_bound (P : Finset ℕ) (m a : ℕ)
    (hp : ∀ p ∈ P, 29 < p ∧ p ∣ m ∧ a < p ∧ p ≤ a+1) :
    (∏ p ∈ P, ratio p) ≤ FrVal (fold m 0 a) := by
  rw [fold]
  by_cases h : 29 < a+1 ∧ a+1 ∣ m
  · rw [ite_eq_left h]
    have hv : FrVal (a, a-1) = ratio (a+1) := by
      simp only [FrVal, ratio, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1 ≤ a by omega)]
      congr 1 <;> ring
    rw [hv]
    by_cases hm : a+1 ∈ P
    · rw [prod_eq_single_of_mem _ hm]
      intro p hpm hne
      have := hp p hpm
      omega
    · have he : P = ∅ := eq_empty_of_forall_notMem (by
        intro p hpm
        have := hp p hpm
        exact hm (by rwa [← show p = a+1 by omega]))
      rw [he,prod_empty]
      exact ratio_one h.1
  · have he : P = ∅ := eq_empty_of_forall_notMem (by
      intro p hpm
      obtain ⟨hb, hd, hl, hu⟩ := hp p hpm
      have hh : a+1 = p := by omega
      exact h (hh.symm ▸ And.intro hb hd))
    rw [he,prod_empty,ite_eq_right h]
    simp [FrVal]

theorem fold_bound (P : Finset ℕ) (m k a : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 29 < p ∧ p ∣ m ∧ a*2^k < p ∧ p ≤ (a+1)*2^k) :
    (∏ p ∈ P, ratio p) ≤ FrVal (fold m k a) := by
  induction k generalizing P a m with
  | zero =>
    apply leaf_bound
    intro p hm
    simpa only [pow_zero,mul_one] using (hp p hm).2
  | succ k ih =>
    let x := Nat.gcd m (prodTree (k+1) a)
    have hx (p : ℕ) (h : p ∈ P) : p ∣ x := by
      obtain ⟨h1,h2,h3,h4,h5⟩ := hp p h
      exact Nat.dvd_gcd h3 (tree_dvd h1 h2 _ _ h4 h5)
    rw [fold]
    change _ ≤ FrVal (if x = 1 then (1,1) else _)
    split
    next h =>
      have he : P = ∅ := eq_empty_of_forall_notMem (by
        intro p hpm
        exact (hp p hpm).1.ne_one (Nat.dvd_one.mp (h ▸ hx p hpm)))
      simp [he, FrVal]
    next h =>
      rw [FrVal_mul, ← prod_filter_mul_prod_filter_not P (fun p => p ≤ (2*a+1)*2^k)]
      apply mul_le_mul _ _ _ (FrVal_nonneg _)
      · apply ih
        intro p hpm
        obtain ⟨hpm,hs⟩ := mem_filter.mp hpm
        obtain ⟨h1,h2,_,h4,_⟩ := hp p hpm
        refine ⟨h1,h2,hx p hpm,?_,hs⟩
        convert h4 using 1; ring
      · apply ih
        intro p hpm
        obtain ⟨hpm,hs⟩ := mem_filter.mp hpm
        obtain ⟨h1,h2,_,_,h5⟩ := hp p hpm
        refine ⟨h1,h2,hx p hpm,lt_of_not_ge hs,?_⟩
        convert h5 using 1; ring
      · exact prod_nonneg fun p hpm => zero_le_one.trans (ratio_one (hp p (mem_filter.mp hpm).1).2.1)

theorem large_card (P : Finset ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hp : ∀ p ∈ P, p.Prime ∧ 65536 < p ∧ p ∣ 2^n-1) : 16 * P.card ≤ n := by
  have hdiv : (∏ p ∈ P, p) ∣ 2^n-1 := prod_primes_dvd _ (fun p h => (hp p h).1.prime)
    (fun p h => (hp p h).2.2)
  have hpw : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) (by omega)
  have hh : (2:ℕ)^(16*P.card) ≤ 2^n := by
    rw [pow_mul, ← prod_const]
    refine (prod_le_prod ?_).trans ((Nat.le_of_dvd (by omega) hdiv).trans (Nat.sub_le _ _))
    intro p h
    exact (hp p h).2.1.le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hh

theorem large_exp (k n : ℕ) (hk : 16*k ≤ n) (hn : n ≤ 4096) :
    (1 + 1/65535 : ℝ)^k ≤ 1 + (n:ℝ)/1000000 := by
  have h1 : (16:ℝ)*k ≤ n := by exact_mod_cast hk
  have h2 : (n:ℝ) ≤ 4096 := by exact_mod_cast hn
  have h0 : 0 ≤ (n:ℝ) := by positivity
  have h3 : (k:ℝ) * (1 / 65535) ≤ n / 1048560 := by linarith
  have he : 1 + 1/65535 ≤ Real.exp (1/65535) := by
    simpa only [add_comm] using Real.add_one_le_exp (1/65535)
  calc
    _ ≤ Real.exp (1/65535)^k := pow_le_pow_left₀ (by norm_num) he _
    _ = Real.exp ((k:ℝ) * (1/65535)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (n / 1048560) := Real.exp_le_exp.mpr h3
    _ ≤ 1 / (1 - n / 1048560) := Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
    _ ≤ _ := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - (n:ℝ)/1048560)]
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h2)]

theorem large_bound (P : Finset ℕ) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4096)
    (hp : ∀ p ∈ P, p.Prime ∧ 65536 < p ∧ p ∣ 2^n-1) :
    (∏ p ∈ P, ratio p) ≤ 1 + (n:ℝ)/1000000 := by
  refine le_trans ?_ (large_exp _ _ (large_card P n hn hp) hn')
  rw [← prod_const]
  apply prod_le_prod₀
  · intro p h
    exact zero_le_one.trans (ratio_one ((by decide : 29 < 65536).trans (hp p h).2.1))
  intro p h
  have h1 : (65537:ℝ) ≤ p := by exact_mod_cast (hp p h).2.1
  unfold ratio
  rw [div_le_iff₀ (by linarith : 0 < (p:ℝ)-2)]
  linarith

def upper (n : ℕ) : Fr := FrMul (fold (2^n-1) 16 0) (1000000+n,1000000)

theorem upper_bound (P : Finset ℕ) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4096)
    (hp : ∀ p ∈ P, p.Prime ∧ 29 < p) :
    (∏ p ∈ P.filter (fun p => p ∣ 2^n-1), ((p:ℝ)-1)/((p:ℝ)-2)) ≤ FrVal (upper n) := by
  let V := P.filter (fun p => p ∣ 2^n-1)
  change (∏ p ∈ V, ratio p) ≤ _
  rw [← prod_filter_mul_prod_filter_not V (fun p => p ≤ 65536),upper,FrVal_mul]
  apply mul_le_mul _ _ _ (FrVal_nonneg _)
  · apply fold_bound
    intro p h
    obtain ⟨hmem,hb⟩ := mem_filter.mp h
    obtain ⟨hm,hd⟩ := mem_filter.mp hmem
    exact ⟨(hp p hm).1,(hp p hm).2,hd,by simp [(hp p hm).1.pos],hb⟩
  · have hf : FrVal (1000000+n,1000000) = 1 + (n:ℝ)/1000000 := by
      simp only [FrVal,Nat.cast_add]
      push_cast
      ring
    rw [hf]
    apply large_bound _ n hn hn'
    intro p h
    obtain ⟨hmem,hb⟩ := mem_filter.mp h
    obtain ⟨hm,hd⟩ := mem_filter.mp hmem
    exact ⟨(hp p hm).1,lt_of_not_ge hb,hd⟩
  · exact prod_nonneg fun p h => zero_le_one.trans
      (ratio_one (hp p (mem_filter.mp (mem_filter.mp h).1).1).2)

end LA1.Cert
end

section
namespace LA1.Cert
open Finset

def period (b : ℕ) : ℕ :=
  if b = 1365 then 12 else
  if b = 11 then 10 else
  if b = 17 then 8 else
  if b = 19 then 18 else
  if b = 23 then 11 else
  if b = 29 then 28 else 1
def den (b : ℕ) : ℕ :=
  if b = 1365 then 512 else
  if b = 11 then 4 else
  if b = 17 then 8 else
  if b = 19 then 66 else
  if b = 23 then 10 else
  if b = 29 then 260 else 1
def corrData (b : ℕ) : ℕ :=
  if b = 1365 then 0x603f74213104d43082870ae29ff76250612a2b21a0ef0010612a2b229ff7625082870ae13104d430603f7424343741e else
  if b = 11 then 0xb0000000ab000000b0000000ab000000b0000000ab000000b0000000ab000000b0000000c4 else
  if b = 17 then 0x3fc0000044000000484000002a80000048400000440000003fc000005d8 else
  if b = 19 then 0x145bf000145bf000141f6000145bf00013e660001349a000145bf00013e66000145f800013e66000145bf0001349a00013e66000145bf000141f6000145bf000145bf000160b0 else
  if b = 23 then 0x8f1000008f1000008f1000008f1000008f1000008f1000008f1000008f1000008f1000008f10000096a else
  if b = 29 then 0x1de9d0001de50e001de9d0001dab2b001de9d0001df5b5001de9d0001dbbd2001de9d0001de50e001de9d0001dbbd2001de9d0001de50e001de9d0001dbbd2001de9d0001de50e001de9d0001dbbd2001de9d0001df5b5001de9d0001dab2b001de9d0001de50e001de9d0001f1f12 else 1

def corrNat (b n : ℕ) : ℕ := corrData b / 2^(32*(n % period b)) % 4294967296

def responseNat (n : ℕ) : ℕ :=
  corrNat 1365 n * corrNat 11 n * corrNat 17 n * corrNat 19 n * corrNat 23 n * corrNat 29 n

def responseDen : ℕ := 25569847530734188127846400000

def treeSum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | k+1, a => treeSum f k a + treeSum f k (a+2^k)

def entry (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  let v := upper n
  ((1000000000 * (4096-n) * responseNat n * v.1) / (responseDen * v.2)) + 1

theorem kernel_sum : treeSum entry 12 0 = 8710116692642704 := by decide +kernel

theorem kernel_zero : 4 * responseNat 0 ≤ 23 * responseDen := by decide +kernel

end LA1.Cert
end

section
namespace LA1.Cert
open Finset

def data (b : ℕ) : ℕ :=
  if b = 1365 then 0x2003d2800073a00000000005f80000001f38000000000000043a82d0000744000000198905c00000000000000005160000a9180800018b80000003b5178800000081b0000cc4b820001889ed8000000000000000053b00000000000001b6932c00022d62700002c000000012906d20000000f540003ab37d000063c00000001900000001a09adc0000001de80008945fc00000010000000cb00000005b300000000004e30000e4c000000147a0280002e100000000003810000000c1e00024f800000021d606000044a0000000de070600000010380000002c40000548bf30000a6800000019e00000000002fc00007344e70000d48f8c000000000000037734c80000000000000db09fc0000e5afa80000000000000a9c42400000007880001ce1c140002ec00000003f40000000ecc992000000108c0005b127b80000007fc00004440000002d1000000000025e80000006b30000a250fa0001c60000000000214800000000000014440000001519d700001c100000007a63340000000972000000171c0002475de0000738000000000068c000000183400036627b000062682d00000000000001ac955800000000000007864dd000091d8880000ae000000049b1ca80000003f90000d7921c00000000000001b6000000074851d00000009c20002e5000000000044b800031c00000014b80000000000fac00037045c80001d6c050000c340000000000fc400000030b000099e00000009acfc80000c980000003790000000000409000000095a000118b04c000320000000066a408000000101a0001ba12880001e95fd80000000000000f58ea800000000000003b62cc800042a00000007a80000002540d4800000021380008106f9000094400000011980000003e221f80000004b200000009aa00000020100001da0000000a0c00000000000000001bb1b2c00029940c00006a800000000006060000001f8c00047d00000004ca80300004440000000000d1000000026c00000004bd00004f18180000f800000003201ad80000005e00000e1ca0e0001ca226c000000000000067e4f200000000000001a917980000005f8800037200000015685fa000000136c000391000000078c00000007040000001c1151800000020c00009965640000001800000122800000048e00000000003e60000cbce0e00014920f400028900000000000000000000c100002c3800000027242c00003e80000000d207e8000000131400000028f800042b80000000000000001ce109000000030080006f45e20000cfc00000000000000003ab27d80000000000000e109b6000109af0800018e00000009482f900000009940000001b4800031a00000003ca0000000db8f9a000000000000053826d000000083b0000728000000238000000000026a00006c099a0000984e1a00014c00000000001a5000000081600012e4000000132a1a400015f000000071038e000000082000000014b000024b608000052a0000000d6c7a800000017f80003892f0800000081f00000000000001d7936400000000000006dc0000000a9181a0000c380000004b31b3800000040c0000e0910c0001810000000232000000067e50200000008180002319804000000397000024c0000001214000000000104400040935e00004268060000ea00000000000f84000000307000094c00000008597de00000000000003aa21800000003ef0000000b3800011c80000003b100000007862c30000000c140001e514500003af38d00000000000000ec8ab200000000000000002570000276bf4000083800000028c109000000000000007066de0000e6c0000000e480000003ab28300000004d30001420bbc0000001ec00001d1000000000000000000009aa0001991c300001f9414000063e0000000000752000000185c000581000000044884500005f40000001908bcc0000001ef80000005f9000000181e000168800000041b10f80000008100000e7c0000001cca19c00000000000006d45ae00000000000001a297dc00026ec00000047e0000001248664000000100000033e44a0000758000000054c0000001ac00000000001f0000098c4d300000010180000ec800000049300000000004ca0000d00ddc0001062fd000000000000000004360000000be00002d600000000fc00000003c00000000e1c5da000000100000000027a0000410bb20000b1c0000001e68bc00000002f480000004c50000cad044000000000000034d29280000000000000d8c9e800012b2f8c0001ed0000000b8e34100000009b20001a59b6400037700000003640000000000a80000000139c00048826d8000000801000058c00000024800000000001fc00007666e7000095106e00015980000000001b6800000061300014980000000001f40000192000000076a35e00000009aa000000000000028b60e80006b80000000dc86cc000000181400035c2c1000066ec1100000000000001971acc00000000000006785980000a917f8000020000000053a000000000043c0000e94e0e00019f000000020700000006d079e000000095400024f93600000006000000000000000127c0000000000fc80003bb461800040a0000000f8400000000008140000002f580009320000000790f6c0000e180000003a716580000004c9000000096c00010230f800042400000006e844b00000000000001cd135c00038c40900000000000000ed0a4000000000000003832ed80003f8bee000087c0000000000cb4000000263800067e6d50000d68000000097800000033f2b0800000041300012a49e000000021100001d5000000097a000000000080c0001a59b380000004088000540000000000062600000017f000046100000004ea7fd00007380000001bc0d80000000211800000057d000072d82c0001f9800000033d1dc00000005ea0000de0b580001d09fac00000000000006d200000000000000001dc12fc00024b5f8000040400000012f079400000012e800033f37880006c800000000000000001c994cc00000020b0000afc599000000000000010b000000058100000000004090000ebcdaa000 else
  if b = 11 then 0x1000800500200100080050028014008000 else
  if b = 17 then 0x8008001c01e006007001401a004006000c0160020050004012000 else
  if b = 19 then 0x10808005001d812006604b021818c066044021818c08203b0208120096000 else
  if b = 23 then 0x2801400a005002801600a005802801400b005802801400b005802801600a005802c016000 else
  if b = 29 then 0x104083041c20012d09684b420c10109a042020e10109a041c202106083842020010608004b41fe0ff0830420202000 else 1

def weightN (b x : ℕ) : ℕ := data b / 2^(13*x) % 8192

noncomputable def wt (b x : ℕ) : ℝ := (weightN b x : ℝ) / den b

theorem wt_nonneg (b x : ℕ) : 0 ≤ wt b x := by
  unfold wt
  positivity

def allTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | k+1, a => allTree f k a && allTree f k (a+2^k)

theorem allTree_of_true (f : ℕ → Bool) (k a : ℕ) (h : allTree f k a = true)
    (x : ℕ) (hl : a ≤ x) (hu : x < a + 2^k) : f x = true := by
  induction k generalizing a with
  | zero =>
    rw [allTree] at h
    simpa only [show x = a by omega] using h
  | succ k ih =>
    rw [allTree, Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases hm : x < a + 2^k
    · exact ih a h.1 hl hm
    · exact ih _ h.2 (by omega) (by omega)

def testRow (b x : ℕ) : Bool :=
  if x < b then
    let r := treeSum (fun i => if i < LA1.span b then weightN b ((x*2^(prior b*i)) % b) else 0) 4 0
    (r * (if b = 1365 then 576 else b-1)) ==
      (if x.gcd b = 1 then b * den b * LA1.span b else 0)
  else true

def testCorr (b n : ℕ) : Bool :=
  if n < period b then
    let r := treeSum (fun y => if y < b then
      weightN b ((y + (b-1)) % b) * weightN b ((y*2^n + (b-1)) % b) else 0) 11 0
    r == corrNat b n
  else true

def verify (b : ℕ) : Bool := allTree (testRow b) 11 0 && allTree (testCorr b) 5 0

theorem cert_blocks : ∀ b ∈ blocks, verify b = true := by
  intro b hb
  simp only [blocks, mem_insert, mem_singleton] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem phi_blocks : ∀ b ∈ blocks, b.totient = (if b = 1365 then 576 else b-1) := by
  intro b hb
  simp only [blocks, mem_insert, mem_singleton] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
end LA1.Cert
end

section
namespace LA1.Cert
open Finset

theorem treeSum_eq (f : ℕ → ℕ) (k a : ℕ) :
    treeSum f k a = ∑ i ∈ range (2^k), f (a+i) := by
  induction k generalizing a with
  | zero => simp [treeSum]
  | succ k ih =>
    rw [treeSum, ih, ih, pow_succ, Nat.mul_two, Finset.sum_range_add]
    simp only [Nat.add_assoc, Nat.add_comm (2^k)]

private lemma eval_round (a b N : ℕ) (hN : 0 < N) :
    (a:ℝ)/b ≤ ((N*a/b+1:ℕ):ℝ)/N := by
  by_cases hb : b = 0
  · subst b
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have hb' : 0 < b := Nat.pos_of_ne_zero hb
    have hrem := Nat.mod_lt (N*a) hb'
    have hsplit := Nat.mod_add_div (N*a) b
    have hlt : N*a < (N*a/b+1)*b := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N*a/b) b]
      omega
    have hc : (N:ℝ)*(a:ℝ) ≤ ((N*a/b+1:ℕ):ℝ) * (b:ℝ) := by exact_mod_cast hlt.le
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb') (Nat.cast_pos.mpr hN), mul_comm (a:ℝ)]
    exact hc

private lemma eval_entry (w : ℕ → ℕ → ℝ)
    (hr : ∀ i : ℕ, response w i = (responseNat i : ℝ) / responseDen)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 29 < p) (n : ℕ)
    (hn : 1 ≤ n) (hn' : n ≤ 4096) :
    (4096-(n:ℝ))*response w n*(∏ p ∈ P.filter (fun p => p ∣ 2^n - 1),
      ((p:ℝ)-1)/((p:ℝ)-2)) ≤ (entry n:ℝ)/1000000000 := by
  rw [hr]
  have hnR : (n:ℝ) ≤ 4096 := by exact_mod_cast hn'
  have hnn : 0 ≤ (4096-(n:ℝ))*((responseNat n:ℝ)/responseDen) :=
    mul_nonneg (sub_nonneg.mpr hnR) (by positivity)
  apply (mul_le_mul_of_nonneg_left (upper_bound P n hn hn' hp) hnn).trans
  let v := upper n
  calc
    (4096-(n:ℝ))*((responseNat n:ℝ)/responseDen)*FrVal v =
        (↑((4096-n)*responseNat n*v.1):ℝ) / ↑(responseDen*v.2) := by
      simp only [Nat.cast_mul, Nat.cast_sub hn', Nat.cast_ofNat, FrVal]
      rw [← mul_div_assoc (4096-(n:ℝ)) (responseNat n:ℝ) (responseDen:ℝ), div_mul_div_comm]
    _ ≤ _ := by
      unfold entry
      rw [ite_eq_right (show n ≠ 0 by omega)]
      simpa only [Nat.mul_assoc, Nat.cast_ofNat] using
        eval_round ((4096-n)*responseNat n*v.1) (responseDen*v.2) 1000000000 (by decide)

private lemma eval_entry_sum : (∑ i ∈ Ico (1:ℕ) 4096, entry i) ≤ 8710116692642704 := by
  calc
    _ ≤ ∑ i ∈ range 4096, entry i := by
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => Nat.zero_le _)
      exact mem_range.mpr (mem_Ico.mp hi).2
    _ = treeSum entry 12 0 := by
      simpa only [zero_add, show (2^12:ℕ) = 4096 by decide] using (treeSum_eq entry 12 0).symm
    _ = _ := kernel_sum

private lemma eval_diag (w : ℕ → ℕ → ℝ)
    (hr : ∀ i : ℕ, response w i = (responseNat i : ℝ) / responseDen) :
    response w 0 * (1 + Real.log 4096) / 4096 ≤ (23/4:ℝ) * (47/5) / 4096 := by
  have hlog : Real.log 4096 ≤ 42/5 := by
    rw [show (4096:ℝ) = 2^12 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hR : response w 0 ≤ 23/4 := by
    rw [hr 0, div_le_iff₀ (by norm_num [responseDen] : (0:ℝ) < responseDen)]
    have hh : (4:ℝ)*(responseNat 0:ℝ) ≤ 23*(responseDen:ℝ) := by exact_mod_cast kernel_zero
    linarith only [hh]
  have hlog' : 0 ≤ 1 + Real.log 4096 :=
    by linarith only [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4096)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hR (by linarith only [hlog]) hlog' (by norm_num)) (by norm_num)

theorem numerical (w : ℕ → ℕ → ℝ)
    (hr : ∀ i : ℕ, response w i = (responseNat i : ℝ) / responseDen)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 29 < p) :
    response w 0 * (1 + Real.log 4096) / 4096 + (2 / ((4096:ℝ)^2)) *
      (∑ i ∈ Finset.Ico (1:ℕ) 4096, (4096 - (i:ℝ)) * response w i *
        (∏ p ∈ P.filter (fun p => p ∣ 2^i - 1), ((p:ℝ)-1)/((p:ℝ)-2))) ≤ 1053/1000 := by
  have hs := Finset.sum_le_sum (s := Ico (1:ℕ) 4096) (fun i hi =>
    eval_entry w hr P hp i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le)
  rw [← Finset.sum_div] at hs
  have ht : (∑ i ∈ Ico (1:ℕ) 4096, (entry i:ℝ)) / 1000000000 ≤ (8710116692642704:ℝ) / 1000000000 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← Nat.cast_sum]
    exact_mod_cast eval_entry_sum
  calc
    _ ≤ (23/4:ℝ) * (47/5) / 4096 + (2/(4096:ℝ)^2) * (8710116692642704/1000000000) :=
      by exact add_le_add (eval_diag w hr) (mul_le_mul_of_nonneg_left (hs.trans ht) (by norm_num))
    _ ≤ _ := by norm_num

end LA1.Cert
end

section
namespace LA1.Cert
open Finset

theorem block_facts : ∀ b ∈ blocks,
    b ≤ 2^11 ∧ period b ≤ 2^5 ∧ 0 < period b ∧ 2^period b % b = 1 := by
  intro b hb
  simp only [blocks, mem_insert, mem_singleton] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def corrFn (b n y : ℕ) : ℕ :=
  weightN b ((y + (b-1)) % b) * weightN b ((y*2^n + (b-1)) % b)

theorem corr_period (b n y : ℕ) (hb : b ∈ blocks) :
    corrFn b (n % period b) y = corrFn b n y := by
  have hp : Function.Periodic (fun j : ℕ => (y*2^j + (b-1)) % b) (period b) := by
    intro j
    dsimp only
    rw [pow_add, ← mul_assoc, Nat.add_mod (y*2^j*2^period b), Nat.mul_mod (y*2^j),
      (block_facts b hb).2.2.2, mul_one, Nat.mod_mod, ← Nat.add_mod]
  unfold corrFn
  rw [show (y*2^(n % period b)+(b-1)) % b = (y*2^n+(b-1)) % b from hp.map_mod_nat n]

theorem corr_sum (ht : ∀ (f : ℕ → ℕ) (k b : ℕ), b ≤ 2^k →
    treeSum (fun i => if i < b then f i else 0) k 0 = ∑ i ∈ range b, f i)
    (b : ℕ) (hb : b ∈ blocks) (n : ℕ) : (∑ y ∈ range b, corrFn b n y) = corrNat b n := by
  obtain ⟨hu,hv,hpos,_⟩ := block_facts b hb
  have htest := (Bool.and_eq_true _ _).mp (cert_blocks b hb)
  have hlt : n % period b < period b := Nat.mod_lt _ hpos
  have hc := allTree_of_true _ _ _ htest.2 _ (Nat.zero_le (n % period b))
    (by simpa only [zero_add] using hlt.trans_le hv)
  rw [testCorr, ite_eq_left hlt, beq_iff_eq] at hc
  change treeSum (fun y => if y < b then corrFn b (n % period b) y else 0) 11 0 =
    corrNat b (n % period b) at hc
  rw [ht _ _ _ hu, show corrNat b (n % period b) = corrNat b n by
    simp only [corrNat, Nat.mod_mod]] at hc
  refine Eq.trans ?_ hc
  exact sum_congr rfl fun y _ => (corr_period b n y hb).symm

theorem corr_local (ht : ∀ (f : ℕ → ℕ) (k b : ℕ), b ≤ 2^k →
    treeSum (fun i => if i < b then f i else 0) k 0 = ∑ i ∈ range b, f i)
    (b : ℕ) (hb : b ∈ blocks) (n : ℕ) :
    corr (wt b) b n = (corrNat b n : ℝ) / ((den b : ℝ) * den b * b) := by
  rw [← corr_sum ht b hb n]
  unfold corr
  rw [← div_div, Nat.cast_sum]
  congr 1
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro y _
  simp only [wt, corrFn, Nat.cast_mul, div_mul_div_comm]

theorem response_den : (∏ b ∈ blocks, den b * den b * b) = responseDen := by
  norm_num [blocks, den, responseDen]

theorem response_num (n : ℕ) : (∏ b ∈ blocks, corrNat b n) = responseNat n := by
  simp only [blocks, prod_insert (by decide : 1365 ∉ ({11,17,19,23,29} : Finset ℕ)),
    prod_insert (by decide : 11 ∉ ({17,19,23,29} : Finset ℕ)),
    prod_insert (by decide : 17 ∉ ({19,23,29} : Finset ℕ)),
    prod_insert (by decide : 19 ∉ ({23,29} : Finset ℕ)),
    prod_insert (by decide : 23 ∉ ({29} : Finset ℕ)), prod_singleton, responseNat, mul_assoc]

theorem response_wt (ht : ∀ (f : ℕ → ℕ) (k b : ℕ), b ≤ 2^k →
    treeSum (fun i => if i < b then f i else 0) k 0 = ∑ i ∈ range b, f i)
    (n : ℕ) : response wt n = (responseNat n : ℝ) / responseDen := by
  unfold response
  rw [← response_den, ← response_num, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro b hb
  simpa only [Nat.cast_mul] using corr_local ht b hb n

end LA1.Cert
end

section
namespace LA1.Cert

open Finset

lemma trunc_sum (f : ℕ → ℕ) (k b : ℕ) (hb : b ≤ 2^k) :
    treeSum (fun i => if i < b then f i else 0) k 0 = ∑ i ∈ range b, f i := by
  rw [treeSum_eq]
  simp only [zero_add]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨lt_of_lt_of_le h hb,h⟩⟩

private lemma row_sum {b x : ℕ} (hb : b ∈ blocks) (hx : x < b) :
    (∑ i ∈ range (LA1.span b), weightN b ((x * 2^(prior b*i)) % b)) * b.totient =
      if x.Coprime b then b * den b * LA1.span b else 0 := by
  have hf : ∀ b ∈ blocks, b ≤ 2^11 ∧ LA1.span b ≤ 2^4 := by decide
  have hv := cert_blocks b hb
  rw [verify, Bool.and_eq_true] at hv
  have h := allTree_of_true (testRow b) 11 0 hv.1 x (Nat.zero_le _) (by
    rw [zero_add]
    exact lt_of_lt_of_le hx (hf b hb).1)
  rw [testRow, ite_eq_left hx] at h
  dsimp only at h
  rw [beq_iff_eq, ← phi_blocks b hb,
    trunc_sum (fun i => weightN b ((x*2^(prior b*i)) % b)) 4 (LA1.span b) (hf b hb).2] at h
  exact h

private lemma row_quotient (b n r t : ℕ) (hn : 0 < n) (hr : 0 < r) (ht : 0 < t)
    (m : ℕ) (hm : m*t = b*n*r) :
    (m:ℝ)/n/r = (b:ℝ)/t := by
  have hh : (m:ℝ) * t = (b:ℝ)*n*r := by exact_mod_cast hm
  field_simp
  nlinarith only [hh]

theorem row_wt : LA1.RowLaw LA1.Cert.wt := by
  intro b hb x hx
  have hf : ∀ b ∈ blocks, 0 < b ∧ 0 < den b ∧ 0 < LA1.span b := by decide
  obtain ⟨hp,hn,hr⟩ := hf b hb
  have ht := Nat.totient_pos.mpr hp
  have hs := row_sum hb hx
  unfold wt
  rw [← Finset.sum_div, ← Nat.cast_sum]
  by_cases hc : x.Coprime b
  · rw [ite_eq_left hc] at hs ⊢
    exact row_quotient _ _ _ _ hn hr ht _ hs
  · rw [ite_eq_right hc] at hs ⊢
    have hz := (Nat.mul_eq_zero.mp hs).resolve_right ht.ne'
    rw [hz,Nat.cast_zero,zero_div,zero_div]

end LA1.Cert
end

section
namespace LA1

open Finset

private def main_small : Finset ℕ := {3,5,7,11,13,17,19,23,29}

private lemma main_small_prod : (∏ p ∈ main_small, p) = 3234846615 := by
  norm_num [main_small]

private lemma main_parts {Q : ℕ} (hQ : 0 < Q) (ho : Odd Q) (hd : 3234846615 ∣ Q) :
    Q.primeFactors = main_small ∪ Q.primeFactors.filter (fun p => 29 < p) := by
  have hs : ∀ p ∈ main_small, p.Prime ∧ p ∣ 3234846615 := by decide
  have hk : ∀ p ∈ Finset.Icc 3 29, p.Prime → p ∈ main_small := by decide
  ext p
  rw [mem_union, mem_filter]
  constructor
  · intro h
    by_cases hg : 29 < p
    · exact Or.inr ⟨h,hg⟩
    have hp := Nat.mem_primeFactors.mp h
    have h2 := hp.1.two_le
    have hn : p ≠ 2 := by
      intro he
      apply Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr ho)
      exact he ▸ hp.2.1
    exact Or.inl (hk p (mem_Icc.mpr (by omega)) hp.1)
  · rintro (h|h)
    · exact Nat.mem_primeFactors.mpr ⟨(hs p h).1, dvd_trans (hs p h).2 hd, hQ.ne'⟩
    · exact h.1

private lemma main_parts_prod (Q : ℕ) (P : Finset ℕ)
    (hpart : Q.primeFactors = main_small ∪ P)
    (hp : ∀ p ∈ P, p.Prime ∧ 29 < p) :
    (∏ b ∈ blocks, b) * (∏ p ∈ P, p) = ∏ p ∈ Q.primeFactors, p := by
  have hdis : Disjoint main_small P := by
    have hs : ∀ p ∈ main_small, p ≤ 29 := by decide
    exact disjoint_left.mpr fun p h k => not_le.mpr (hp p k).2 (hs p h)
  rw [hpart, prod_union hdis, blocks_prod, main_small_prod]

private lemma main_phi_small :
    (∏ b ∈ blocks, b.totient) = ∏ p ∈ main_small, (p-1) := by
  have hf : (1365:ℕ).totient = 576 := by
    rw [show (1365:ℕ) = 3*5*7*13 by decide, Nat.totient_mul (by decide),
      Nat.totient_mul (by decide), Nat.totient_mul (by decide),
      Nat.totient_prime (by decide : Nat.Prime 3), Nat.totient_prime (by decide : Nat.Prime 5),
      Nat.totient_prime (by decide : Nat.Prime 7), Nat.totient_prime (by decide : Nat.Prime 13)]
  norm_num [blocks, main_small, hf, Nat.totient_prime (by decide : Nat.Prime 11),
    Nat.totient_prime (by decide : Nat.Prime 17), Nat.totient_prime (by decide : Nat.Prime 19),
    Nat.totient_prime (by decide : Nat.Prime 23), Nat.totient_prime (by decide : Nat.Prime 29)]

private lemma main_phi (Q : ℕ) (P : Finset ℕ)
    (hpart : Q.primeFactors = main_small ∪ P)
    (hp : ∀ p ∈ P, p.Prime ∧ 29 < p) :
    (∏ b ∈ blocks, b.totient) * (∏ p ∈ P, p.totient) = ∏ p ∈ Q.primeFactors, (p-1) := by
  have hdis : Disjoint main_small P := by
    have hs : ∀ p ∈ main_small, p ≤ 29 := by decide
    exact disjoint_left.mpr fun p h k => not_le.mpr (hp p k).2 (hs p h)
  rw [hpart, prod_union hdis, main_phi_small]
  exact congrArg (fun z => (∏ p ∈ main_small, (p-1)) * z)
    (prod_congr rfl (fun p h => Nat.totient_prime (hp p h).1))

private lemma main_euler (Q : ℕ) (P : Finset ℕ) (hQ : 0 < Q)
    (hpart : Q.primeFactors = main_small ∪ P)
    (hp : ∀ p ∈ P, p.Prime ∧ 29 < p) :
    (∏ b ∈ blocks, (b:ℝ)/b.totient) * (∏ p ∈ P, (p:ℝ)/p.totient) =
      (Q:ℝ)/Q.totient := by
  have ha : (0:ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hb : 0 < ∏ p ∈ Q.primeFactors, (p-1) := 
    prod_pos (fun p h => Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp h).1.one_lt)
  rw [prod_div_distrib, prod_div_distrib, div_mul_div_comm,
    ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.cast_mul, ← Nat.cast_mul, main_parts_prod Q P hpart hp, main_phi Q P hpart hp]
  apply (div_eq_div_iff (by exact_mod_cast hb.ne') ha.ne').2
  rw [mul_comm _ (Q.totient:ℝ)]
  exact_mod_cast Nat.totient_mul_prod_primeFactors Q

private lemma main_coprime (Q : ℕ) (P : Finset ℕ) (hQ : 0 < Q)
    (hpart : Q.primeFactors = main_small ∪ P)
    (hp : ∀ p ∈ P, p.Prime ∧ 29 < p) (x : ℕ) :
    ((∀ b ∈ blocks, x.Coprime b) ∧ (∀ p ∈ P, x.Coprime p)) ↔ x.Coprime Q := by
  rw [← Nat.coprime_prod_right_iff (s := fun b => b),
    ← Nat.coprime_prod_right_iff (s := fun p => p),
    ← Nat.coprime_mul_iff_right, main_parts_prod Q P hpart hp]
  refine ⟨?_, Nat.Coprime.of_dvd_right (Nat.prod_primeFactors_dvd Q)⟩
  intro h
  by_contra hn
  obtain ⟨p,hpr,hx,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hmem := Nat.mem_primeFactors.mpr ⟨hpr,hpq,hQ.ne'⟩
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpr,hx,Finset.dvd_prod_of_mem id hmem⟩ h

private lemma main_norm (w : ℕ → ℕ → ℝ) (hrow : RowLaw w) (Q D : ℕ)
    (P : Finset ℕ) (hQ : 0 < Q) (hD : 0 < D) (hD' : 27720 ∣ D)
    (hpart : Q.primeFactors = main_small ∪ P)
    (hp : ∀ p ∈ P, p.Prime ∧ 29 < p) (x : ℕ) :
    (∑ i ∈ range D, joint w P ((x*2^i) % Q)) / D =
      if x.Coprime Q then (Q:ℝ)/Q.totient else 0 := by
  have hd : (∏ b ∈ blocks, b) * (∏ p ∈ P, p) ∣ Q :=
    (main_parts_prod Q P hpart hp).symm ▸ Nat.prod_primeFactors_dvd Q
  have hb : ∀ b ∈ blocks, b ∣ Q :=
    fun _ h => dvd_trans (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id h) _) hd
  have hz : ∀ p ∈ P, p ∣ Q :=
    fun _ h => dvd_trans (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id h) _) hd
  have hpoint (i : ℕ) : joint w P ((x*2^i) % Q) =
      (∏ b ∈ blocks, w b ((x*2^i) % b)) *
      (∏ p ∈ P, if x.Coprime p then (p:ℝ)/p.totient else 0) := by
    unfold joint
    congr 1
    · exact prod_congr rfl (fun b h => by rw [Nat.mod_mod_of_dvd _ (hb b h)])
    · refine prod_congr rfl (fun p h => ?_)
      rw [Nat.mod_mod_of_dvd _ (hz p h), regular_scale p (hp p h).1 (hp p h).2]
  simp_rw [hpoint]
  rw [← sum_mul, mul_div_right_comm, block_norm w hrow D hD hD' x,
    prod_ite_zero, prod_ite_zero]
  by_cases hx : x.Coprime Q
  · obtain ⟨ha,hb'⟩ := (main_coprime Q P hQ hpart hp x).mpr hx
    simp only [ite_eq_left hx, ite_eq_left ha, ite_eq_left hb']
    exact main_euler Q P hQ hpart hp
  · have hn := mt (main_coprime Q P hQ hpart hp x).mp hx
    by_cases ha : ∀ b ∈ blocks, x.Coprime b
    · have hc := fun h => hn ⟨ha,h⟩
      rw [ite_eq_right hc, mul_zero, ite_eq_right hx]
    · rw [ite_eq_right ha, zero_mul, ite_eq_right hx]

theorem main_one (w : ℕ → ℕ → ℝ) (hw : ∀ b x, 0 ≤ w b x)
    (hrow : RowLaw w)
    (hnum : ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ 29 < p) →
      response w 0 * (1 + Real.log 4096) / 4096 + (2 / ((4096:ℝ)^2)) *
      (∑ i ∈ Finset.Ico (1:ℕ) 4096, (4096 - (i:ℝ)) * response w i *
        (∏ p ∈ P.filter (fun p => p ∣ 2^i - 1), ((p:ℝ)-1)/((p:ℝ)-2))) ≤ 1053/1000) :
    One := by
  intro q W hq ho hW
  let Q := q * 3234846615
  let D := 27720 * Q.totient
  let P := Q.primeFactors.filter (fun p => 29 < p)
  have hqQ : q ∣ Q := dvd_mul_right _ _
  have hQ1 : 1 < Q := by unfold Q; omega
  have hQ : 0 < Q := by omega
  have hoQ : Odd Q := ho.mul (by decide : Odd (3234846615:ℕ))
  have ht : 0 < Q.totient := Nat.totient_pos.mpr hQ
  have hD : 0 < D := Nat.mul_pos (by decide) ht
  have hD' : 27720 ∣ D := dvd_mul_right _ _
  have hpow : 2^D % Q = 1 := by
    have he := (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hoQ)).pow 27720
    rw [← pow_mul, mul_comm Q.totient, one_pow] at he
    exact Eq.trans he (Nat.mod_eq_of_lt hQ1)
  have hp : ∀ p ∈ P, p.Prime ∧ 29 < p := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨(Nat.mem_primeFactors.mp h₁).1, h₂⟩
  have hpart : Q.primeFactors = main_small ∪ P := main_parts hQ hoQ (dvd_mul_left _ _)
  have hd : (∏ b ∈ blocks, b) * (∏ p ∈ P, p) ∣ Q := by
    rw [main_parts_prod Q P hpart hp]
    exact Nat.prod_primeFactors_dvd Q
  have hv (x : ℕ) : 0 ≤ joint w P x :=
    mul_nonneg (prod_nonneg (fun b _ => hw b _))
      (prod_nonneg (fun p h => regular_nonneg p (hp p h).2 _))
  have hc := coupling q W hq ho hW Q D (joint w P) hQ hqQ hD hpow hv
    (main_norm w hrow Q D P hQ hD hD' hpart hp)
  exact ⟨Q,rho (joint w P) Q D,hQ,hqQ,hc.1,
    bridge w hw P hp Q D hQ hoQ hD hpow hd (hnum P hp),hc.2⟩

end LA1
end

theorem Conjectures.TriangleLogSaving.La1 : (
open scoped Classical in
let f : ℕ → ℝ → ℝ := Nat.rec (fun _ : ℝ => (1:ℝ)) (fun _ g u =>
 if u ≤ 2 then 1 else 1 + ∫ t in (1:ℝ)..(u-1), g t/t)
let F := fun u : ℝ => f ⌈u⌉₊ u
let β := 1/F 4
∃ c : ℝ, 0 < c ∧ ∀ l : ℕ, ∀ (q : Fin l → ℕ) (W : Fin l → Finset ℕ) (w : Fin l → ℝ),
 (∀ j, 3 ≤ q j ∧ Odd (q j) ∧ W j ⊆ Finset.range (q j) ∧ 0 ≤ w j) →
 (∑ j, w j) = 1 → (∑ j, w j*(W j).card/q j) ≤ 1/3 →
 let K := fun j => (Finset.range (q j)).filter fun x =>
    Nat.Coprime x (q j) ∧ ∀ i ∈ Finset.range (q j), (x+2^i) % q j ∈ W j
 (∑ j, w j*(K j).card/(q j).totient) ≤ β-c
) := by
  exact LA1.mix (LA1.main_one LA1.Cert.wt LA1.Cert.wt_nonneg LA1.Cert.row_wt
    (LA1.Cert.numerical LA1.Cert.wt (LA1.Cert.response_wt LA1.Cert.trunc_sum)))
