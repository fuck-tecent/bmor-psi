import Conjectures.Goldbach.FqMonicThreeIrreducibles.FiniteCore
import Mathlib.FieldTheory.Finite.Extension



 
open Polynomial
namespace FqMonicThreeOrbit
variable {q : ℕ} [Fact q.Prime]

theorem irreducible_via_trace {f : (ZMod q)[X]} {d:ℕ} (dp:0<d) (hd:f.natDegree=d)
    (R : ℕ→(ZMod q)[X]) (R0:R 0=X) (Rd:R d=X)
    (step:∀ j<d, f ∣ R j ^ q - R (j+1))
    (bez:∀ m, m∣d → m≠d → IsCoprime f (R m-X)) : Irreducible f := by
  have hr : ∀ j, j≤d → f ∣ X^(q^j)-R j := by
    intro j;induction j with
    | zero => intro _; simp [R0]
    | succ j ih =>
      intro hj
      have h1 := (ih (by omega)).trans (sub_dvd_pow_sub_pow (X^(q^j)) (R j) q)
      have h2 := dvd_add h1 (step j (by omega))
      rw [pow_succ,pow_mul]
      convert h2 using 1; ring
  rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (hd ▸ dp), hd,
     Nat.card_eq_fintype_card,ZMod.card]
  constructor
  · simpa [Rd] using hr d le_rfl
  · intro m hm hne
    obtain ⟨a,b,hab⟩ := bez m hm hne
    obtain ⟨t,ht⟩ := hr m (Nat.le_of_dvd dp hm)
    refine ⟨a-b*t,b,?_⟩
    calc (a-b*t)*f + b*(X^(q^m)-X)
        = a*f + b*(R m-X) + b*((X^(q^m)-R m)-f*t) := by ring
      _ = 1 := by rw [ht,sub_self,mul_zero,add_zero,hab]

def pval (q L c i:ℕ) : ZMod q := if i<L then digit q c i else 0
noncomputable def plain (q L c:ℕ): (ZMod q)[X] := ∑ i ∈ Finset.range L,C (digit q c i)*X^i

omit [Fact q.Prime] in
theorem plain_coeff (L c i:ℕ) : (plain q L c).coeff i=pval q L c i := by
  classical
  simp only [plain,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,
    Finset.mem_range,pval]

omit [Fact q.Prime] in
theorem plain_degree_le (L c:ℕ) : (plain q L c).natDegree ≤ L := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [plain_coeff,pval,Nat.not_lt_of_ge hi.le]

def conv (q:ℕ) (a b:ℕ→ZMod q) (i:ℕ) : ZMod q :=
  ∑ j ∈ Finset.range (i+1), a j * b (i-j)

theorem mul_coeff_conv (a b:(ZMod q)[X]) (i:ℕ) :
    (a*b).coeff i=conv q a.coeff b.coeff i := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk];rfl

def frobVal (q d c i:ℕ) : ZMod q := if q∣i then pval q d c (i/q) else 0

theorem frob_coeff (d c i:ℕ) : ((plain q d c)^q).coeff i=frobVal q d c i := by
  rw [← ZMod.expand_card,coeff_expand (Fact.out : q.Prime).pos,plain_coeff];rfl

 
theorem eq_of_prefix {a b : (ZMod q)[X]} {cap:ℕ}
    (da:a.natDegree≤cap) (db:b.natDegree≤cap)
    (he:∀ i : Fin (cap+1), a.coeff i.val=b.coeff i.val) : a=b := by
  ext i
  by_cases h:i≤cap
  · exact he ⟨i,by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < i)]

 
def StepCheck (q d code r r' wlen w cap:ℕ) : Prop :=
  ∀ i:Fin (cap+1),conv q (vals q d code) (pval q wlen w) i.val + pval q d r' i.val
        = frobVal q d r i.val

theorem step_of_check (d code r r' wlen w cap:ℕ) (dc:d≤cap) (wx:d+wlen≤cap)
    (fx:d*q≤cap) (h:StepCheck q d code r r' wlen w cap) :
    wordPoly q d code ∣ (plain q d r)^q-plain q d r' := by
  refine ⟨plain q wlen w,?_⟩
  apply sub_eq_iff_eq_add.mpr
  symm
  apply eq_of_prefix (cap:=cap)
  · apply (natDegree_add_le ..).trans
    apply max_le
    · refine (natDegree_mul_le ..).trans ?_
      rw [word_degree]
      exact (Nat.add_le_add_left (plain_degree_le wlen w) d).trans wx
    · exact (plain_degree_le ..).trans dc
  · rw [natDegree_pow]
    exact (Nat.mul_le_mul_left q (plain_degree_le d r)).trans (by simpa [Nat.mul_comm] using fx)
  · intro i
    simpa only [coeff_add,mul_coeff_conv,conv,word_coeff,plain_coeff,frob_coeff] using h i

end FqMonicThreeOrbit



open Polynomial
namespace FqMonicThreeOrbit
variable {q:ℕ} [Fact q.Prime]

omit [Fact q.Prime] in
theorem digit_zero' (i:ℕ) : digitNat q 0 i=0 := by
  induction i with
  | zero => simp [digitNat]
  | succ i ih => simpa only [digitNat,Nat.zero_div] using ih

theorem digit_one' (i:ℕ) : digitNat q 1 i=if i=0 then 1 else 0 := by
  have hl := (Fact.out : q.Prime).one_lt
  cases i with
  | zero => simp [digitNat,Nat.mod_eq_of_lt hl]
  | succ i => simp [digitNat,Nat.div_eq_of_lt hl,digit_zero']

theorem plain_base_eq_x {d:ℕ} (hd:2≤d) : plain q d q=X := by
  have hq := (Fact.out : q.Prime).pos
  ext i
  rw [plain_coeff,coeff_X]
  cases i with
  | zero => simp [pval,digit,digitNat]
  | succ i =>
    simp only [pval,digit,digitNat,Nat.div_self hq,digit_one']
    by_cases h:i=0
    · subst i;simp [show 1<d by omega]
    · by_cases hu:i+1<d <;> simp [h,hu]

 
def BezCheck (q d c r u v : ℕ) : Prop := ∀ i:Fin (d+d+1),
  conv q (pval q d u) (vals q d c) i.val +
  conv q (pval q d v) (fun j => pval q d r j - if 1=j then 1 else 0) i.val =
    if i.val=0 then 1 else 0

theorem bez_of_check (d c r u v : ℕ) (dp:2≤d) (h:BezCheck q d c r u v) :
    IsCoprime (wordPoly q d c) (plain q d r-X) := by
  refine ⟨plain q d u,plain q d v,?_⟩
  apply eq_of_prefix (cap:=d+d)
  · apply (natDegree_add_le ..).trans
    apply max_le
    · refine (natDegree_mul_le ..).trans ?_
      rw [word_degree]; exact Nat.add_le_add_right (plain_degree_le d u) _
    · refine (natDegree_mul_le ..).trans (Nat.add_le_add (plain_degree_le ..) ?_)
      exact (natDegree_sub_le ..).trans (max_le (plain_degree_le ..) (by rw [natDegree_X];omega))
  · simp
  · intro i
    simpa only [coeff_add,mul_coeff_conv,conv,plain_coeff,word_coeff,coeff_sub,coeff_X,coeff_one]
      using h i

def RabinCheck (q d c:ℕ) (r w u v:ℕ→ℕ) : Prop :=
  r 0=q ∧ r d=q ∧
  (∀ j:Fin d, StepCheck q d c (r j.val) (r (j.val+1)) ((q-1)*d) (w j.val) (q*d)) ∧
  (∀ j:Fin d, j.val∣d → BezCheck q d c (r j.val) (u j.val) (v j.val))

theorem irreducible_of_rabin_words (d c:ℕ) (r w u v:ℕ→ℕ) (dp:2≤d)
    (h:RabinCheck q d c r w u v) : Irreducible (wordPoly q d c) := by
  obtain ⟨h0,hd,hs,hb⟩ := h
  have hq := (Fact.out : q.Prime).pos
  have H : d + (q-1)*d = q*d := by
    calc d + (q-1)*d = (q-1+1)*d := by ring
         _ = q*d := by rw [Nat.sub_add_cancel hq]
  apply irreducible_via_trace (d:=d) (by omega) (word_degree d c)
    (fun j ↦ plain q d (r j))
  · rw [h0,plain_base_eq_x dp]
  · rw [hd,plain_base_eq_x dp]
  · intro i hi; apply step_of_check (cap:=q*d) (wlen:=(q-1)*d) (w:=w i)
    · omega
    · exact H.le
    · exact le_of_eq (Nat.mul_comm ..)
    · exact hs ⟨i,hi⟩
  · intro m hm hmd
    have ml := Nat.le_of_dvd (by omega : 0<d) hm
    exact bez_of_check d c (r m) (u m) (v m) dp (hb ⟨m,by omega⟩ hm)

end FqMonicThreeOrbit



open Polynomial
namespace FqMonicThreeOrbit
variable {q : ℕ} [Fact q.Prime]

def nplain (q d w i:ℕ) : ℕ := if i<d then digitNat q w i else 0

theorem cast_nplain (q d w i:ℕ) : (nplain q d w i : ZMod q)=pval q d w i := by
  by_cases h:i<d <;> simp [nplain,pval,digit,h]

theorem cast_of_two_mod {a b q:ℕ} (h:a % q=b % q) : (a:ZMod q)=(b:ZMod q) := by
  simpa only [ZMod.natCast_mod] using congrArg (fun n:ℕ ↦ (n:ZMod q)) h

omit [Fact q.Prime] in
theorem plain_degree_pred (d c:ℕ) (hd:0<d) : (plain q d c).natDegree ≤ d-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [plain_coeff,pval,show ¬j<d by omega]

theorem x_coeff (p:(ZMod q)[X]) (i:ℕ) : (X*p).coeff i= if i=0 then 0 else p.coeff (i-1) := by
  cases i with
  | zero => simp
  | succ i => simp only [coeff_X_mul,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]

 
def XCheck (q d c u w:ℕ) : Prop := ∀ i:Fin (d+1),
  ((nplain q d w i.val) + (nplain q d u (d-1))*(natVal q d c i.val)) % q =
    (if i.val=0 then 0 else nplain q d u (i.val-1)) % q

theorem xcheck_dvd (d c u w:ℕ) (dp:0<d) (h:XCheck q d c u w) :
    wordPoly q d c ∣ X*plain q d u-plain q d w := by
  refine ⟨C (pval q d u (d-1)),?_⟩
  apply sub_eq_iff_eq_add.mpr
  apply eq_of_prefix (cap:=d)
  · refine (natDegree_mul_le ..).trans ?_
    rw [natDegree_X]
    have hdu := plain_degree_pred (q:=q) d u dp
    omega
  · refine (natDegree_add_le ..).trans (max_le ?_ (plain_degree_le ..))
    exact (natDegree_mul_le ..).trans (by rw [word_degree,natDegree_C,add_zero])
  · intro i
    have hi := (cast_of_two_mod (h i)).symm
    simp only [x_coeff,coeff_add,coeff_mul_C,word_coeff,plain_coeff]
    simpa only [Nat.cast_add,Nat.cast_mul,cast_nplain,cast_natVal,Nat.cast_ite,Nat.cast_zero,mul_comm,add_comm] using hi

theorem plain_one (d:ℕ) (dp:0<d) : plain q d 1=1 := by
  ext i
  rw [plain_coeff,coeff_one]
  by_cases h:i=0
  · subst i; simp [pval,dp,digit,digit_one']
  · by_cases hu:i<d <;> simp [pval,digit,digit_one',hu,h]

theorem frob_lin (d c:ℕ) : (plain q d c)^q =
    ∑ j ∈ Finset.range d,C (digit q c j)*X^(q*j) := by
  rw [←ZMod.expand_card]
  simp [plain,←pow_mul]

def dotN (q d u:ℕ) (e:ℕ→ℕ) (i:ℕ) : ℕ→ℕ
  | 0 => 0
  | k+1 => dotN q d u e i k + digitNat q u k * nplain q d (e (q*k)) i

theorem cast_dotN (d c:ℕ) (e:ℕ→ℕ) (i l:ℕ) : (dotN q d c e i l : ZMod q) =
    ∑ j ∈ Finset.range l, digit q c j*pval q d (e (q*j)) i := by
  induction l with
  | zero => simp [dotN]
  | succ k ih => simp only [dotN,Finset.sum_range_succ,Nat.cast_add,Nat.cast_mul,cast_nplain,ih,digit]

def DCheck (q d u w:ℕ) (e:ℕ→ℕ) : Prop := ∀ i : Fin d,
    (dotN q d u e i.val d) % q=digitNat q w i.val

theorem dot_identity (d u w:ℕ) (e:ℕ→ℕ) (h:DCheck q d u w e) :
    plain q d w = ∑ j ∈ Finset.range d,C (digit q u j)*plain q d (e (q*j)) := by
  ext i
  simp only [finsetSum_coeff,coeff_C_mul,plain_coeff]
  by_cases hi:i<d
  · have hh := zmod_of_mod_eq (h ⟨i,hi⟩)
    rw [cast_dotN] at hh
    simpa [pval,hi,digit] using hh.symm
  · simp [pval,hi]

def FastCheck (q d c:ℕ) (e r u v:ℕ→ℕ) : Prop := e 0=1 ∧ r 0=q ∧ r d=q ∧
  (∀ i:Fin (q*d),XCheck q d c (e i.val) (e (i.val+1))) ∧
  (∀ i:Fin d,DCheck q d (r i.val) (r (i.val+1)) e) ∧
  (∀ i:Fin d,i.val∣d → BezCheck q d c (r i.val) (u i.val) (v i.val))

theorem irr_of_fast (d c:ℕ) (e r u v:ℕ→ℕ) (dp:2≤d) (h:FastCheck q d c e r u v) :
    Irreducible (wordPoly q d c) := by
  obtain ⟨e0,h0,hd,hx,hD,hB⟩ := h
  have h1 (m:ℕ) (hm:m≤q*d) : wordPoly q d c ∣ X^m-plain q d (e m) := by
    induction m with
    | zero => simp [e0,plain_one d (by omega)]
    | succ m ih =>
      have hh := dvd_mul_of_dvd_right (ih (by omega)) X
      have hk := xcheck_dvd d c (e m) (e (m+1)) (by omega) (hx ⟨m,by omega⟩)
      have ha := dvd_add hh hk
      rw [pow_succ]; convert ha using 1; ring
  apply irreducible_via_trace (d:=d) (by omega) (word_degree d c) (fun j ↦ plain q d (r j))
  · rw [h0,plain_base_eq_x dp]
  · rw [hd,plain_base_eq_x dp]
  · intro i hi
    rw [frob_lin,dot_identity _ _ _ _ (hD ⟨i,hi⟩),←Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j hj
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right (h1 (q*j) (Nat.mul_le_mul_left q (Finset.mem_range.mp hj).le)) _
  · intro m hm hne
    exact bez_of_check d c (r m) (u m) (v m) dp
      (hB ⟨m,lt_of_le_of_ne (Nat.le_of_dvd (by omega) hm) hne⟩ hm)

end FqMonicThreeOrbit



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveHigh10
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def codeA : Array ℕ := #[
0x8583b6123e4839b820a9d381b34202fc67fcaddfb5c47de2b1f3ba27bfa55ec1be7a121de47797829bddcd6d337fccca2e331975cc28cd2faf146ea201ab3f866fff18cbb45f60504c4d40f44302dc7407a1b00f43c00021,
0x2386408d24da30c2e8b3c922921a89544a2180f876c3e19dfb]
def code : ℕ→ℕ := fixedWidth 22 codeA
private def selA : Array ℕ := #[
0x2023a07f8e619a2d04d89312a2484a09111222c4408a10e2384808d11e23042086106214410690a00dc0f005,
0x2fc594a61332c852c991192fa5f0b194a262460680b713c408748b5138400738ce17027c818ea1a233c5b09d,
0x2725a4a813723c608b6153274484c291f3065a8a89383025a0a793623a59ca71352386008d97f2cc5349a11a,
0x38e6b8ca8ba142414760d31a82ec511061da3545e0a320e3b85e8a42103bc6b1041d63485c8a0240610b5952,
0x3c872cd91993fae99c6bf17b0efdf6bd4776e89c4b706aecf992b0c5e6b6960aa851e9d92ea44456848fc9e0,
0x7e0f5dad341650c3db9af65bab1155a9242a9e53024745cdd1adb42652c4162aac526bdd6f2164f49852422f,
0x36065cfd9e2748e2df7bd677ac39b9359680c9d7aadc586aa948a5f48c8b50a278362660fe1e3394ef9d2b8c,
0x5287f8f29cc366669b8b5867ec9986aa9520bd16dac24bc915162134ee658fd1e13906bdde3a3714fb9ea9c9,
0x688cad892634948c50c27c782ea1c7bf37b4dd5ae343654c453da624928c10bbf27b2f01d3b8e5f0b7d632ad,
0x5f4b85642af52c738da99c40079d89b776bcd15962644968c90ca7d55ca557cae058e66cff9e639a6d1bb35d,
0x7baf11e1baa722fd5ee2fb5c4b255829736c675009e839ed7da332d628de10d27e4ca93119ba9720fd1edbc2,
0x6c2d2197b164067a8e89b833eb2958a985f8b8cf49d036e679013796c0d1d973154369fd3324d468eadc93f6,
0x62e681021eb3a46e559a9a5fcb95663c675ae51fc3df5fab9165ab2532fddef3c5758e4d4026749c8d50e37a,
0x6c6d29989d3374685029ec5feb9966ab4536eb9cabf97c0f1d34a5046e8794126849e8d90ea816f6d89a4b30,
0x760e5dfdbe2792d91a5b32632df4dd9a240c7b4ea3005ceb395aa9c790ebdcb3fa7c287d41a6a4a28e18c37c,
0x668c6dfe3e3794ec5cc2083de758de9a4440a1135a52472df9b2b4c666c68f71d537868d03acf56ca7580ae8,
0x5129c12ba3e5a8aed513065dae0db5351670c7ddab9c800f9de72854d894d1d221604ba5682b753cdfdb334d,
0x50ec15762d3574a85b4b5066ec79c13cd768e6dffbe638069d059f23b28914426f4ac8f4f99da3826a106225,
0x69ccd58e3cb764e65febe4608bad692b9540c75c0b6869ecd9d9b9a7fcf95e61d837e699051f14dc9551e223,
0x1a54127c0eb9be4da9511da2250cae14fb035d4b45c0367]
def sel : ℕ→ℕ := fixedWidth 11 selA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem fromGate (k:ℕ) (h:Gate10 (digit 5 (k) 0) (digit 5 (k) 1) (digit 5 (k) 2) (digit 5 (k) 3) (digit 5 (k) 4) (digit 5 (k) 5) (digit 5 (k) 6) (digit 5 (k) 7) (digit 5 (k) 8) (digit 5 (k) 9)) : Irreducible (wordPoly 5 10 k) := by
  have h' := form10 (word_monic (q:=5) 10 k) (word_degree (q:=5) 10 k)
  have he : wordPoly 5 10 k = P10 (digit 5 (k) 0) (digit 5 (k) 1) (digit 5 (k) 2) (digit 5 (k) 3) (digit 5 (k) 4) (digit 5 (k) 5) (digit 5 (k) 6) (digit 5 (k) 7) (digit 5 (k) 8) (digit 5 (k) 9) := by norm_num [word_coeff,vals] at h'; exact h'
  rw [he]; exact irr10 h
def ix (i:ℕ) := sel i/25 % 41
def v (i:ℕ) := digitNat 5 (sel i) 1
def b (i:ℕ) := digitNat 5 (sel i) 0
def primeTest (i:ℕ) : Prop := Gate10 (digit 5 (code i) 0) (digit 5 (code i) 1) (digit 5 (code i) 2) (digit 5 (code i) 3) (digit 5 (code i) 4) (digit 5 (code i) 5) (digit 5 (code i) 6) (digit 5 (code i) 7) (digit 5 (code i) 8) (digit 5 (code i) 9)
instance (i:ℕ) : Decidable (primeTest i) := by unfold primeTest Gate10; infer_instance
def rowTest (i:ℕ) : Prop := (v i:ZMod 5) ≠ 0 ∧ ∀ j: Fin 4,
  (rowN 5 10 (code (ix i)) (v i) (b i) (6+j.val)) % 5=digitNat 5 i j.val
instance (i:ℕ) : Decidable (rowTest i) := by unfold rowTest; infer_instance
end FqCertV3.FiveHigh10



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveHigh11
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private def codeA : Array ℕ := #[
0x15ef3e2aea5853eca0a408a1407042719c84c4b7094c6c121ec423493844aa30858411036921f78ec3d0930764200e4e2e1ba8203567f8670080c65d617d794280ed04c4d407a1220e501414fb382627c02dc8c04c4cc01e8500000b,
0x4db97e9a7ef93315a2625a44bd13696ae512b74325319649e8ec92ddb923d34243d6b4800a28f0d251861ba2cf2345245c876c290cefb2160fc4153b081b359017e59f78ba3e77447bfa74f23bd9e0a7c3b9ad62ebb245b8d98b34b7,
0x5cfbe6b90365701e52dc6c25b139eb532d9687d3acd29f592b38b1627160dc52bde7e5742f4ad919d593b52aea57555aaea9c1ed519a729f638537256a5f0a549f96a90212518a1ea2204542598a80dec4fa1c09e4fa53ab6a2719c7,
0x88da4710c0721f98443b60486f1e90cefba17f7242c1da8509a7091f1e1055f41cdb883216f03664a04e45c05f8f7f50eafdad6df9729be77387c7480f7f4e9ea307bd0906799806f05379debf1bb9acb5ee41ebcd3fd77bfeaebaf7,
0x981c772f45165ca1c4b57209634352b744255001ca630f944bed27a3a24d5f2496eee92639923d32e45bdd487ab9907b8720027e3e1d04786908e93211c3216367bec6926a8caadf1861662eda8c59e508ac2891490ce2739844aa2b,
0x4d3f6d9a04b9331576644284c4b50]
def code : ℕ→ℕ := fixedWidth 23 codeA
private def selA : Array ℕ := #[
0xca85f02c614a09884601fe0f507803ac1cc0cd06182f81720b404d824411808704101a40be05a02a814006e02d014008c03c005,
0x10e099c46a2030e8867c3d41b80c3055024416d09d84246ae33e1928c305e62da1608aa051e27612e89104562120fc878038e1ae,
0x17c0ab45be29416309ec46026210b89243fc1b30f2866839818109b05a023a14f0820d2062c3611978bf45962991720ac850024e,
0x1d10e246e031b19a0d346cc30214f0adc5a02e9142888447425313608203481bd0eb07bc3161270a005642e410e1950d70622343,
0x2e416bcb2c57d2b2152ca64519280139c9884dd26712d4938479249120c8d4451217111c87041f2030f8c7f83ed1ea0eec7303b1,
0x474233d16c89d44221ad0a4839410201cfdc7d53de1e8cf147713ac1cfce4c70d37a1b6cd846a934819dccbc645316184cbf45e1,
0x4c6a69937e95b47ba44125294246f21e91268ac462a184ffa816417a120fc87803cc9ec8f967674d8265d2fc9654a624cd234901,
0x50a27c54149fb4f12724e0671c39a9d38dd468634f9ae0da266d3049888c766542f81630b4a5be2eb95cca1e5282a095689ec974,
0x636314d874c216042fbd7acbbd5d22e2d6e4b595a02c7566cb275872bd55a4aeb56e2b0d554a875502a454f0a5f51e295548ca2d,
0x7c63dcdeb4f417943c3ddecedd7623aadd24e79730391dc5ce156fe378db94db16cc35fdaccd4d69a346da04ce966832dd93cc85,
0x5d9ad3df9afe67ffc061f68f507b4be09f36f37769bbb1e0af1e75d3959cdee88750b8f5bb2df2705b891b810097f83f5df7cfa5,
0x51ba8c94a0a1950027b13cea054e73571aead8e6d3b50d9becf8688b4a998cc6263db25195ac495f2aff982ec305e62da1702b9a,
0x796bb89e28ec977dbac1ccae9772639f9c66de870d373dc02db65962c61626b3157d2b8559aac85732abd52ca8253eaa6d4c8a4b,
0x6d135c1a7cd0c66d34959e6cc1647b175950c7662230497c0c2b5fcaf1d72ab635d72df1694fdc8073f0dfeafaa7afbe45e8cf78,
0x7033751c3eded6ddb5adb3ad526c234e59dcd2066ab41d978c71651b161914c3f5fa30997b6c0d5e12ddd752b5e5c82d15b12d57,
0x221102c7e43de1ec8fdc7803a71c98e387583757fd3f22026fe17d7bdf5e96f967b23cc9e00ece78cbb9dd6ae83728ba71cd4e38,
0x49c23b523e8d4444a2ed0e08a242ba03107c7f34129f68f1e7c13bb1ea0eba4d325f92e89b04a124411d08de48d22b10f4852424,
0x2761cc0dfc74938b9b94d666813661a68cd0636302193cc3a5eb2dc961cba45a02b714f0a1455529193c53069b54b526712a2906,
0x421a044fbe7ad3bd9f18f287623891d10df272b3701a54d8e67c357198cc3064a2ff98c4bcc59b2e69608b6856928f1540a0a537,
0x47022810606a04a80e00c605c02c014404c01f00300c40549a14b7a6e931095649223c927a90b46ca29d0ea8c044721710547f8,
0xf087202c814b099046420030d17a0d6067e3261610aa452027716d87e84bc245116084c1f20f2077039c19c0b504e031c1800bc,
0xc206d83d019d1410b345362e615a09a446e20512808783a61a10f606e831013d085855824816f18c0d8c6622ff1a506bc32c17d,
0xbb0d446d430618f8ce05442bb16a0bb451216b090054820e13917d8cb46be3141a30a5c59227e1580b8846626510d09304021cf,
0x36e1d00e4e6c33551a44cf065f2fd9788c8c62d30a16c0b2e57e2b297244e020c11288f84ae1c10ed07cc31e1a808904ac28815d,
0x44f22150d885345b9f590748214041fbcf167723ac9ef4f489b14cc25fd2cc94d474a34126891b48113a0a9853328d1404e1c6f5,
0x35e1b54c7e6582fa1834c4c9c34afa5e13229aa48a24b528c8e247da1950fc897458232506684c3f420050347843ce9ed8f9e76b,
0x1de0f9c8003ee1da8e8c7143711ce12749904e126792d8b205a92e1176caee55e27d144ca585453901ce4ea46ee38399c4d146a3,
0x730b7f5bc8dcb6d93859f4d00a7f8bf61f7ef5b7a13ca5f1af747883bdddbcec575612108d645223e925886444b21c908080e3d5,
0x601306d868f547b6be19f3ef3b7913af9daeef0784b9cdd18ea5720b969b88ddd6fb383dc5100380e3ee1fa2fea72438bdd26e7a,
0x587abd9642b3a5942bbd5baac4555ab5973cbb75a9adb170ad606bcb649b56d4769733299c6cfc68ab1fd930cb1626b1997a0be9,
0x67533458dac5461db27d90cc22604afc17aebbe5ad2d0574ab8c5b9a981516aa454929e548ea2e50aa9014b29f550727f13c69ca,
0x646b1098e8ca65fbb0a57bcc105e2ae4d690b7a5d62d85b40d556c3b4f1adccbf678b48d9b0d0a6c0359da9cd356ccb2e1a38d03,
0x5592a754cea995422a01f62ffc7e54055fc6f987b33cd1efef4d7813b41e36ee975bb9b1c74e85729ba79bace216f7b6f5c10c5b,
0x74d393dd02dd270236e5bd6e1d7efc045f8cff87d6a8e546aa5250e29393a2a034f727a940eb16599abf565eb1a5722b3d596ae8,
0x6b93501b16d596d23371a4ecf5661b43988cc9162fb2a98f0c2d5fdaf25828be27bdbcc1ec4f947a4bc5dd98efe759bb95c6ce68,
0x1fc8f0d1e893f486a36d24c85e454a1dd184890422a04cfc282c3fd1ebcefa7c83cb1d913149584d1a5c5378b975b2aec16fcb4c,
0x4c326e12da99f47824891ae90949d8eb86f03aa1ca8e449824bd26d12909ac45924591d88e448f213911081c4402158fd47c03dc,
0x335187cbda6383031944b125d42d115c0b764f329f1430aae52544622f90e68a542d20a0fba80f4209fd8f887793d59d80f24954,
0x2e81614b6e50829d13bca4255338a9d1cdf872e3719ac4ccc69836519fcc9a60231a17a4c3674b38c9b9ce6470035a9a0cd9c69c,
0x1938c385ea3591a003e01e80ec074033c1840ba05b027418c08804201ac12809002900e40c405e02b001c06002c0120080ad859e,
0x9305c460234c18d0d946662cf14e8ba056c28414889e05b82c315507ec4be24611688503c41c90d8065c2fc14c0998468202165,
0xb484782a01051ae8c486882f91958a5458e27c1570b804941ff118898c43022013588e440e2520f706f03141d50d184fc21a158,
0x4d905702ea111095050c6d230518f0cdc6a02881508ae85a62ec11208f44ac26f10587003b21f20c7069c3041b40f3066c39a137,
0x4bba6413528e147d244d258945481a3a91a293548e21b50a88b844fa218fae83b4112024fe07be3d29e30ee675a4cca6012ce94e,
0x3831c7ce707513769a88d766d43381a24c7c6572f99830c4a87d44b22bd19086440ca0c90967e74001ed4f9c76a3c19e7138495e,
0x1b90e6c9a04b724f131c9c046c22991f092a48520410c489443a2108f987fe3ef1eb0ef4bb45762c796a0b824f928914aca8855d,
0x664b3899f6d1436e9d04e5070f37b1b10d5669233c9980c5c6152fe178cc8e5982bf9598b945b128113a4a9a53428d8ed074838b,
0x5882b555dcade562aab1546a9353d2985514c4c632b1f992ecb05f43005834c335e7ae1173abb65a92dadb22daa6a3357daf0d2d,
0x6a7b4d9b34ceb66932e5a3ad0462ab0f1940c876372efd846c0a5f8af61490a2f50b28fd4b09e44e5a7d141a9fd57bac81672b29,
0x7e03e9e016ff27ecbca9f1cf757ae3d0de22ef876fbb19d5ae7b7313925c60e946f2b731b66e176ff2e9971ab745adad09b02d68,
0x7a3bde5dc6f157653bf1d62f6c7c2be79e74f537843c85d7aed6777ba91c80e597393a2db86ddc6fab839c4efd07f4c00a036fb7,
0x694b3dd98ad1065631e9890c93630aff5796c165f230bdd30e4d73fb8d1cccdd070136ddbd2e1b7fb3eadfbb00f7e23cb9ec0f92,
0x6cf342197acef690b359880c726523165916bf5613af7181cbc35d52d7d722b465bc2d39732b675d92e01b1ad5b6d335d1a84cde,
0x5582b895a2f817a7be69ed0f367693c75dd6eb97823a81cdce3c743b955be2dbf7053761c46fb37ff3f3202efe56a9b615a74d6c,
0x3259800c645e730c960cb6a56a2ce173953ea6554baa194fca1a52628ed466a54500a7c13d0a094e7ac71628b3557dacb5592aea,
0x49423d9124860455a1e51887e34171ff108e8153d89dfcf947983b314e09da51f2a89418dc27133a29be8e5869636419f4d5e664,
0x24491e08e049121f10b484a4462060f887b43fb1e08fcc71e3b01bb0ea072e4dc25113509864bb4b9a6f931895a4d2a50521e8dd,
0x36817bcc7460832998850e28a342c22291788263eda03507e7f43af1e40f847773d4a61136c96b4cea5492728ee490235520e457,
0x49823411605902980e80c205b014809c04200801796f4b165d62d215c8a1c55929393d4a8074d38d9ba4e6870234f19b0d6e685,
0x1940c3c5ec35a1a08b1055629213c8b744c024711708543f817f0f1872836219807b83c41de0e9068027818a0bf05e82dc10a06c,
0x16509fc3401eb0dc861c3a415509185b827810a17f0d2462e3621980acc5022cc14d0b944d0236102093c43a11b081059829a134,
0x9485082b61741b40c1063a3361a7880846826610d89343a01850db87a433c1210a9842027416c1b00c5468e2fc1970ac45c6298,
0x44aa06106284a3f31ffcf0479b3da1f34ed295d4bb263d3509c11690bac50e2a015c88f04aa26e105088c34c1bf0ec07c431a110,
0x3a81bb0e0a6883509ae8da666f2f9182cc4863d32b1764aea58e2d39700a8655c27c1444a5494447023e522492b457231d0c687c,
0x2fe9790c9062f30b0dcc7343b31d28e3097049f263137c9a248623691508f649422490ec8444092180f947fc3f01eb8ef8e3c737,
0x3d31e353029684a7a6cd33491d48223ad1a49362cc9600ace5cb2d914d4a385032751538e847293881bdcdbc6613629ab0d2667a,
0x605afc97b2bc05a1ae9d71cb755ae3541a6ed9b6c135a59d8cd365d3479a0a8b9450221d0dc8553ec20f104680a3f89dd0eb67bf,
0x706bcadf1ef767aebd11d8eeae7893be5dc0e6372538c5d2ae7c6ffb799b9adb470c4031fe6fda7e0bea1910c6f62b30f5942c24,
0x625b1918fac0060cb0c979cbe7800c069f6cfcf7f43dadf08f9d79cbd49daaeee783bc81d78e3f72c39c5d14ea37133709bb6df4,
0x59c2ca9622af858fab515daadf5632ab54c4a895512a514f6b6a5c1ae7176ab516a2b579aeed906d4b4b1990ce167d344d92ccaf,
0x74eb9adbdcdbc703b755c410147f13ec1ff6fc97a63e5decaf337bf3c05d9ef1a7743ad9460a1751f295d4929fe4f2a7313e6a0c,
0x7e3bfe5f5cfe0540aa714d0a9a541a8e146ca5150ea93d4089ed4f5a8193a4afe5982c6562eb32573aacd5caace56638e5d08e52,
0x648304d7c2c2c5fd2f21696b965b22ebd6faf637cabd29ef8f3175a3b99e30ecd77fba09c6ee6974db941ba6e056dd37b1c3d012,
0x6ab3621a7acc067934919b2d0b647310d8eaca762e2f7d822bc65fc30a9ae2d3f6c53561b46d2667a3309a1acdb62f32a58eec45,
0x2ab14909e453d2859bfce947183731cc4d686823669a6ccd25ec31b9814ca061e2d095bcb745882e9aeb56c4b945a4adedadeda1,
0x4c4a55d1b4925479a4f921859f2e89618b7056d2781488aa850929d9cbcdc87163a41bf4d006b23339a64d9664e30198d4bd461c,
0x1fb0f7c7ba3f81d68de47563941c912f89b24a526b930111e85d45421d91828444091f810567f93be1f1cf2a7633d726892e09bb,
0x4d0248d1b090a49e23c50e88a642da23517e8423fba0a4fbc8103c99f14ef47ac3b091d48e648e22d123088242a214110c81e3c4,
0x1560a4c4f40f607983b41d40d105d82e013e0c406081b412408f04482180ba05702a00ec0c002200480b80560254aaa61d37296e,
0x128887c4d423810307b43761890ea068845e2160fe89844901800f2072c3641990a704d42381030b38c405ee35b1a10ca45bc2c5,
0x132086436a1e70ce073830611f0a8841827016a17d0cb06bc3131a284302ae1250b804f86323641990c006962b51418b385382e7,
0xc6069437c1d709405042b41730878d386ce30318e0cd450c29f15c0b445d423b12a09b44122221708a5859027d157892c400232,
0x1c693789a44b92501314a525422ad93dca2074f3759c10e3a7363439a80d726d233718f0caa5f1305188cae858d2d316fcbb01f0,
0x3951c44df06ad34a19eccc46c62ff1794c9263030b91b88aa47a249921c85e44821e108c8143f11ec0efc7c83fd1ba0e647643a6,
0x469a4dd23c905476228511086f42b22e8fe47d941ea0910167c03d39e38eea75c2e616ccb345812b41474a084eb2a794d8dbe743,
0x78fbaed0c487b44a22b518c8174182124fca7fe3e61da0f0279a3d9a5d531c9a74e0257125494346fa3e12229824b4a54136899b,
0x5ffb061862bcd5cdaed16a0b695c13a25d44e3e72bb9c1b82dda6f9b831c4afe78004065f6afce7ce3ce1ea2f6a7c1bb51ddaf06,
0x52527c94169ff4f32735656b1257cac7966eaae569abb15c0ac76a23575aecd8f6d433e5a24d2b663b38195cc4a631b1f192abe6,
0x5d42e3d6ecd9c6c1b5a9aa2d38676b351976d1f68330f9944c89638315d818bf35ed2f0584aaa154aa9f14c6a88518a86147aa56,
0x66eb4a19eccc4687be41eeef5e7a2bcb1dc2ec8757bc4ddf4e3274b39f5cc8e4b700379db9cdb570cbf09f5300d7fa3f6d6bab44,
0x66bb42594ac5a64631058e6c0f5e22fd9850bdd63cb11d924c60655b0557c6c2e5fe2f29762b7f5a6ae616ccd416c63569b4ad73,
0x781bb45e38eea72a3a7dcdae3b74337c1b7ce096ebb889ffafcb80b3f91f64b795d5ad81724b476aa3619a76d6d6cfb2f99e0d22,
0x701a86d49aa3a51a294d3de9e95042741404b3457e2cb9636b15571ab41594ae9558a9fd53ca6654c2a15f32f6779abe01e9ceb8,
0x3bc1ea8ebe96c4cf254d30a9b78083f15feefac7ef3de9e5ef617c9bd21dc8f16765bbf5d64e4e74038d5ccee996dc37a9c38dd1,
0x3999c04e9871a3741b3cd3a66b35b1a10bdc6393039948c408d648424e91de92145ea1c9148859445a09cfb880e4201fd4f227c3,
0x3a31becd2e6c933f1ac0cca60131997a0c3464c2b59674b9e5842db1548a0e5392771480b145d52d195c4b7852627a14fca1a558,
0x1f08f6c7f43c245521e118689142fa1190287e24169fececa7b03bf1f24f2e9724dea62d2b29a4487237124e8f54a01cb4dc4714,
0x3901d78ddc75239625193549844bc26d91dc8e249022c122888a40d21f90b084c3f4]
def sel : ℕ→ℕ := fixedWidth 13 selA
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem fromGate (k:ℕ) (h:Gate11 (digit 5 (k) 0) (digit 5 (k) 1) (digit 5 (k) 2) (digit 5 (k) 3) (digit 5 (k) 4) (digit 5 (k) 5) (digit 5 (k) 6) (digit 5 (k) 7) (digit 5 (k) 8) (digit 5 (k) 9) (digit 5 (k) 10)) : Irreducible (wordPoly 5 11 k) := by
  have h' := form11 (word_monic (q:=5) 11 k) (word_degree (q:=5) 11 k)
  have he : wordPoly 5 11 k = P11 (digit 5 (k) 0) (digit 5 (k) 1) (digit 5 (k) 2) (digit 5 (k) 3) (digit 5 (k) 4) (digit 5 (k) 5) (digit 5 (k) 6) (digit 5 (k) 7) (digit 5 (k) 8) (digit 5 (k) 9) (digit 5 (k) 10) := by norm_num [word_coeff,vals] at h'; exact h'
  rw [he]; exact irr11 h
def ix (i:ℕ) := sel i/25 % 165
def v (i:ℕ) := digitNat 5 (sel i) 1
def b (i:ℕ) := digitNat 5 (sel i) 0
def primeTest (i:ℕ) : Prop := Gate11 (digit 5 (code i) 0) (digit 5 (code i) 1) (digit 5 (code i) 2) (digit 5 (code i) 3) (digit 5 (code i) 4) (digit 5 (code i) 5) (digit 5 (code i) 6) (digit 5 (code i) 7) (digit 5 (code i) 8) (digit 5 (code i) 9) (digit 5 (code i) 10)
instance (i:ℕ) : Decidable (primeTest i) := by unfold primeTest Gate11; infer_instance
def rowTest (i:ℕ) : Prop := (v i:ZMod 5) ≠ 0 ∧ ∀ j: Fin 5,
  (rowN 5 11 (code (ix i)) (v i) (b i) (6+j.val)) % 5=digitNat 5 i j.val
instance (i:ℕ) : Decidable (rowTest i) := by unfold rowTest; infer_instance
end FqCertV3.FiveHigh11



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveHigh10
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB1 : span rowTest 0 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB2 : span rowTest 156 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB3 : span rowTest 312 156 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB4 : span rowTest 468 157 :=
  bisect (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))) (bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestRoot : span rowTest 0 625 :=
  bisect (bisect (rowTestB1) (rowTestB2)) (bisect (rowTestB3) (rowTestB4))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rowTestAll : ∀ i : Fin 625, rowTest i.val := by simpa only [span,Nat.zero_add] using rowTestRoot
end FqCertV3.FiveHigh10



open Polynomial FqSmallGate FqMonicThreeOrbit
namespace FqCertV3.FiveHigh11
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB1 : span rowTest 0 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB2 : span rowTest 97 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB3 : span rowTest 195 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB4 : span rowTest 292 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB5 : span rowTest 390 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB6 : span rowTest 487 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB7 : span rowTest 585 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB8 : span rowTest 683 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB9 : span rowTest 781 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB10 : span rowTest 878 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB11 : span rowTest 976 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB12 : span rowTest 1073 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB13 : span rowTest 1171 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB14 : span rowTest 1268 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB15 : span rowTest 1366 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB16 : span rowTest 1464 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB17 : span rowTest 1562 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB18 : span rowTest 1659 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB19 : span rowTest 1757 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB20 : span rowTest 1854 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB21 : span rowTest 1952 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB22 : span rowTest 2049 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB23 : span rowTest 2147 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB24 : span rowTest 2245 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB25 : span rowTest 2343 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB26 : span rowTest 2440 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB27 : span rowTest 2538 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB28 : span rowTest 2636 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB29 : span rowTest 2734 97 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB30 : span rowTest 2831 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB31 : span rowTest 2929 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestB32 : span rowTest 3027 98 :=
  bisect (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide))) (bisect (bisect (by decide) (by decide)) (bisect (by decide) (by decide)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem rowTestRoot : span rowTest 0 3125 :=
  bisect (bisect (bisect (bisect (bisect (rowTestB1) (rowTestB2)) (bisect (rowTestB3) (rowTestB4))) (bisect (bisect (rowTestB5) (rowTestB6)) (bisect (rowTestB7) (rowTestB8)))) (bisect (bisect (bisect (rowTestB9) (rowTestB10)) (bisect (rowTestB11) (rowTestB12))) (bisect (bisect (rowTestB13) (rowTestB14)) (bisect (rowTestB15) (rowTestB16))))) (bisect (bisect (bisect (bisect (rowTestB17) (rowTestB18)) (bisect (rowTestB19) (rowTestB20))) (bisect (bisect (rowTestB21) (rowTestB22)) (bisect (rowTestB23) (rowTestB24)))) (bisect (bisect (bisect (rowTestB25) (rowTestB26)) (bisect (rowTestB27) (rowTestB28))) (bisect (bisect (rowTestB29) (rowTestB30)) (bisect (rowTestB31) (rowTestB32)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem rowTestAll : ∀ i : Fin 3125, rowTest i.val := by simpa only [span,Nat.zero_add] using rowTestRoot
end FqCertV3.FiveHigh11

open Polynomial FqMonicThreeOrbit
namespace FqCertV3
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

 
def blobGet (w h j:ℕ) : ℕ := (w >>> (h*j)) % (2^h)
def blobE (d h w j:ℕ) : ℕ := if j<d then 5^j else blobGet w h (j-d)
def blobR (d h w j:ℕ) : ℕ := if j=0 ∨ j=d then 5 else blobGet w h (4*d+1+(j-1))
def blobDivSlot (d j:ℕ) : ℕ := if d=10 then if j=1 then 0 else if j=2 then 1 else 2 else 0
def blobNDiv (d:ℕ) : ℕ := if d=10 then 3 else 1
def blobU (d h w j:ℕ) : ℕ := blobGet w h (5*d+blobDivSlot d j)
def blobV (d h w j:ℕ) : ℕ := blobGet w h (5*d+blobNDiv d+blobDivSlot d j)
def blobOK (d h c w:ℕ) : Prop :=
  FastCheck 5 d c (blobE d h w) (blobR d h w) (blobU d h w) (blobV d h w)
instance (d h c w:ℕ) : Decidable (blobOK d h c w) := by
  unfold blobOK FastCheck XCheck DCheck BezCheck;infer_instance

theorem goodBlob {d h c w:ℕ} (dp:2≤d) (hc:blobOK d h c w) : Irreducible (wordPoly 5 d c) :=
  irr_of_fast d c _ _ _ _ dp hc

theorem span_one {P:ℕ→Prop} {a:ℕ} (h:P a) : span P a 1 := by
  intro j;have e:j.val=0 := by omega
  simpa only [e,Nat.add_zero] using h
end FqCertV3
open FqMonicThreeOrbit FqSmallGate
namespace FqCertV3.Matrix5x11c165
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def isIrr (i:ℕ) : Prop := Irreducible (wordPoly 5 11 (FiveHigh11.code i))
end FqCertV3.Matrix5x11c165
