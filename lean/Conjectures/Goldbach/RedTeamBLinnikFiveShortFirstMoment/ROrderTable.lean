import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrderWord0
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrderWord1
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrderWord2
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrderWord3
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrderWord4
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.OrderWord5
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.ROrbitDivisors

/-! Short-shift estimates adapted from BlueLinnikSubpowerTripleVariance.OrderTable
(Goldbach-Proofs, d602db3e9). -/

/- AliasOrderTable -/
section

/-!
Compressed lists of the candidate primes at each binary order.
Each payload stores (p-1)/k, with nine-bit offsets within its block.
No correctness assumption about the tables is used in the proofs.
-/

namespace GBLin.Alias
namespace OrderData

def packed (k : ℕ) : ℕ :=
  if k < 62208 then
    if k < 17920 then
      block0 k
    else
      if k < 39168 then
        block1 k
      else
        block2 k
  else
    if k < 111616 then
      if k < 86528 then
        block3 k
      else
        block4 k
    else
      if k < 136960 then
        block5 k
      else
        block6 k

def width (k : ℕ) := if k < 2048 then 21 else if k < 16384 then 14 else
  if k < 65536 then 11 else 9

def payload (k : ℕ) : ℕ :=
  let x := packed k
  let idx := (x >>> (9 * (k % 256))) &&& 262143
  let start := idx &&& 511
  let stop := idx >>> 9
  let w := width k
  ((x >>> (2313 + w*start)) &&& ((1 <<< (w*(stop-start))) - 1))

def unpack (k w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => if x == 0 then [] else
      (k * (x &&& ((1 <<< w) - 1)) + 1) :: unpack k w n (x >>> w)

def bucket (k : ℕ) := unpack k (width k) 6 (payload k)

def primeNum (p : ℕ) : ℕ := (p-1)^2 + p
def primeDen (p : ℕ) : ℕ := (p-1)^2

def acc (ps : List ℕ) : ℕ × ℕ :=
  ps.foldr (fun p z => (primeNum p * z.1, primeDen p * z.2)) (1,1)

def rat (n : ℕ) : ℕ × ℕ :=
  (divs n).foldr (fun d z => let b := acc (bucket d); (b.1 * z.1, b.2 * z.2)) (1,1)

end OrderData

def Jlo (n : ℕ) : ℕ :=
  let z := OrderData.rat n
  10^18 * z.1 / z.2

def Jhi (n : ℕ) : ℕ := Jlo n + 1

end GBLin.Alias

end

/- AliasOrderCheckDef -/
section

/-! Direct arithmetic tests of the candidates for each order. -/

namespace GBLin.Alias.OrderData

def smallMask : ℕ := 0x208000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

def smallProduct : ℕ := 0x267785f7c5ec6d5d01c6fe0bede293b5f6e9bdb0ed78881daa28b727c42589ef8fbc65183115a4217917b95d2db36f7964721658ae4a9767b9d7d352b3badc4160351860b0a68c749217e2d67e0b453b8ff551c4a23f342f5a610b8ec7832790fef9fa15cf1e1061112ae931cac5730a1b3562f95d29bf9081e028e1d4044ab1353657aa657091d0f1810daaacdac828ff9d4718954270802018ebdcfd18a506b69d040ed2f245531f72b1181f8e8ab850d191186b0b8da96e4d341d0496af71e18ee1af4065c816a4cea9ef0beb2d9e44c448cecc3b91e991d0a1db7e547f5b9ea3c53b9804cf0e5c78f588f09d9c32224b352f5b6517702e8b56c2a41f653e25c0b15f5b26cfcf7ee9267bd633e19f6290664bbd0ba924a528f86b15ea3fbdf6576eff1bc73ebcba43a1394fa27525d7e65721d34043839aac65d0f1dc935e2f019f72e414d7ea4f6c749f75ede73c96ab574e5a38ab75e7aaed23e0cab090368ce4b9dcf455926609ae214e0db7e41dfdf8e1da344936a5dc1e25d7d733af81af835385cda338c9eec3604ff671fbfb01ec9f20da2ac5ae2f1c6e91b25ff6b60cba0ee30b97a7ac9ee756dd52f7856a4ac770af880f185a5c6e66795f47fce5357374eaf679fbe5b6773ab157dac2751867b727bdd6f02ba4fe2900e934bf12f1a97207d40c1eaccc682b2e8dacbc8b562635e23392a741181e28a46a38999c272b8d901ff229a8913aa3a6d4743d4a3644232ebd4a0bde6598cee5c0653589c7795a7e8d90f05ab69b19b9b133512c012c57b0d00fe2fc3d34b2d75a0621fc79048fc6c953a7d49b0053fe088378279ccd877f980cde1aded66236b6409b8d4ed1f27edfe4ea2b2b676efd67d1c547a75cd767cbc41640c77427375492115b2f6fbf2dc9e91977e33af93c6b6d3a76f951ac58f2fa059c95f7226085fbe71e93ebb7a363b0a0c36e14f9b401333c93fe57dafd3ad2f5bc46d41e16918d1d88993797caf1b7989d94feb40a00173c307ef1067bb7035342567dfd75287faa9df1ed05674c7cd05c07e0d45ada6a21c5b759a0db08069fe60d190c6ccee6f924acc502b95ac7db26c93d92146e7839ba1ed5f966f830db1a529d6f8a27eb9ab6afb358654201844f2c99b87e045b436b240db5e91817fda12b11dbbbd1a15471009206d95803ca4faacee9cb470d271fe29ac427e53974a59ec5ae85b5f7733c52348a9ef2410cf55ac2f3efd917d2c2d410c1a8c82a7650ecee2a3208f0a70e5934d57e939822b31e06cf65d6c88ec2df5217ecda76d59992e8669328d640d26ea66ff612885e49b7dce82ccc97b12044095ba40ea93ac9569713f9ecde54b5ccf5bd5fc459f541e

def ptest (p : ℕ) : Bool :=
  if p ≤ 5477 then smallMask.testBit p else p.gcd smallProduct == 1

def primesAt : ℕ → ℕ → List ℕ
  | 0, _ => []
  | i+1, k => if k ≤ 1 then [] else
      let d := factor150 k
      d :: primesAt i (k / d)

def orderCheck (p k : ℕ) : Bool :=
  (2 < p && p ≤ 30000000 && ptest p && ((1 <<< k) % p == 1)) &&
    (primesAt 18 k).all (fun d => ((1 <<< (k / d)) % p != 1))

def checkAt (k : ℕ) : Bool :=
  let ps := bucket k
  decide ps.Nodup && ps.all (fun p => orderCheck p k)

def checkBlock (i : ℕ) := (List.range 50).all (fun j => checkAt (i * 50 + j + 1))
def checkBatch (i : ℕ) := (List.range 100).all (fun j => checkBlock (i * 100 + j))

end GBLin.Alias.OrderData

end

/- AliasOrderPack -/
section

/-! Products of the certified candidates, organized in blocks for normalization. -/

namespace GBLin.Alias.OrderData

def packedBlock (i : ℕ) : ℕ :=
  ((List.range 50).map (fun j => (bucket (i * 50 + j + 1)).prod)).prod

def packedBatch (i : ℕ) : ℕ :=
  ((List.range 100).map (fun j => packedBlock (i * 100 + j))).prod

end GBLin.Alias.OrderData

end

/- AliasOrderSmallCheck -/
section

/-! For small primes the table of prime factors supplies a test in both directions. -/

namespace GBLin.Alias.OrderData

private def smallCheck (p : ℕ) : Bool :=
  (smallMask.testBit p == (factor150 p == p)) &&
    (!(smallMask.testBit p) || smallProduct % p == 0)

set_option maxHeartbeats 5000000 in
private theorem smallCheck_all :
    (List.range 74).all (fun i =>
      (List.range 74).all (fun j => smallCheck (2 + 74*i + j))) = true := by
  decide +kernel

private theorem smallCheck_spec {p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 5477) :
    (smallMask.testBit p = true ↔ p.Prime) ∧ (p.Prime → p ∣ smallProduct) := by
  have ht := List.all_eq_true.mp smallCheck_all ((p-2)/74) (List.mem_range.mpr (by omega))
  have hs := List.all_eq_true.mp ht ((p-2) % 74) (List.mem_range.mpr (by omega))
  rw [show 2 + 74*((p-2)/74) + (p-2) % 74 = p by omega] at hs
  simp only [smallCheck, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨hh, hd⟩ := factor150_prime hp (by omega)
  have hm : smallMask.testBit p = true ↔ p.Prime := by
    rw [hs.1, beq_iff_eq]
    exact ⟨fun he => he ▸ hh, fun hp => (Nat.prime_dvd_prime_iff_eq hh hp).mp hd⟩
  refine ⟨hm, fun h => Nat.dvd_of_mod_eq_zero ?_⟩
  simpa [hm.mpr h] using hs.2

theorem smallProduct_dvd {p : ℕ} (hp : p.Prime) (hp' : p ≤ 5477) : p ∣ smallProduct :=
  (smallCheck_spec hp.two_le hp').2 hp

theorem ptest_prime {p : ℕ} (hp : 2 < p) (hp' : p ≤ 30000000) (ht : ptest p = true) :
    p.Prime := by
  unfold ptest at ht
  split_ifs at ht with hsm
  · exact (smallCheck_spec (by omega) hsm).1.mp ht
  rw [beq_iff_eq] at ht
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro m hm hmp hd
  have hlt : p.sqrt < 5478 := Nat.sqrt_lt.mpr (by omega)
  have hmin := Nat.minFac_prime (n := m) (by omega)
  have hm' := Nat.minFac_dvd m
  have hle := Nat.le_of_dvd (by omega : 0 < m) hm'
  have h1 := Nat.dvd_gcd (hm'.trans hd) (smallProduct_dvd hmin (by omega))
  rw [ht, Nat.dvd_one] at h1
  exact hmin.ne_one h1

end GBLin.Alias.OrderData

end

/- AliasOrderCheckSound -/
section

/-! The order test follows the prime-removal criterion in the Goldbach project's
Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8 (Apache-2.0).
Here the factorizations are supplied by the certified least-factor table. -/

namespace GBLin.Alias.OrderData

private theorem primesAt_mem (i : ℕ) {n r : ℕ} (hn : 0 < n) (h : n ≤ 150000)
    (h' : n < 2^i) (hr : r.Prime) (hd : r ∣ n) : r ∈ primesAt i n := by
  induction i generalizing n with
  | zero => simp only [pow_zero] at h'; omega
  | succ i ih =>
    have hn' := hr.two_le.trans (Nat.le_of_dvd hn hd)
    obtain ⟨hP, hD⟩ := factor150_prime hn' h
    rw [primesAt, ite_eq_right (show ¬ n ≤ 1 by omega), List.mem_cons]
    have he := Nat.mul_div_cancel' hD
    have hp := hP.two_le
    have hq : 2 * (n / factor150 n) ≤ n :=
      (Nat.mul_le_mul_right _ hp).trans he.le
    rw [pow_succ] at h'
    rw [← he] at hd
    rcases hr.dvd_mul.mp hd with hp' | hd'
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hP).mp hp')
    · exact Or.inr (ih (Nat.div_pos (Nat.le_of_dvd hn hD) hP.pos) (by omega) (by omega) hd')

theorem shift_order {p e : ℕ} (hp : 1 < p) :
    (1 <<< e) % p = 1 ↔ tailOrder p ∣ e := by
  rw [Nat.shiftLeft_eq, one_mul, tailOrder, orderOf_dvd_iff_pow_eq_one]
  have h := ZMod.natCast_eq_natCast_iff' (2^e) 1 p
  rw [Nat.mod_eq_of_lt hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.symm

theorem orderCheck_sound {p k : ℕ} (hk : 0 < k) (hk' : k ≤ 150000)
    (ht : orderCheck p k = true) : p ∈ knownPrimes ∧ tailOrder p = k := by
  simp only [orderCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨hp, hB⟩, ht⟩, hpow⟩, hall⟩ := ht
  have hpr := ptest_prime hp hB ht
  refine ⟨mem_knownPrimes.mpr ⟨hB, hpr, hpr.odd_of_ne_two (by omega)⟩, ?_⟩
  have hp' : 1 < p := by omega
  have hd := (shift_order hp').mp hpow
  have hle := Nat.le_of_dvd hk hd
  apply le_antisymm hle
  by_contra h
  obtain ⟨n,hn⟩ := hd
  have hn1 : n ≠ 1 := by rintro rfl; simp at hn; omega
  have hr := Nat.minFac_prime hn1
  have hrd := Nat.minFac_dvd n
  have hrk : n.minFac ∣ k := hn ▸ dvd_mul_of_dvd_right hrd (tailOrder p)
  have hm := primesAt_mem 18 hk hk' (by norm_num; omega) hr hrk
  have hbad := List.all_eq_true.mp hall n.minFac hm
  have hd' : tailOrder p ∣ k / n.minFac := by
    rw [hn, Nat.mul_div_assoc _ hrd]
    exact dvd_mul_right _ _
  simp [(shift_order hp').mpr hd'] at hbad

theorem order_table_sound (hv : ∀ i < 30, checkBatch i = true)
    {k : ℕ} (hk : 0 < k) (h : k ≤ 150000) :
    (bucket k).Nodup ∧ ∀ p ∈ bucket k, p ∈ knownPrimes ∧ tailOrder p = k := by
  have h₁ := List.all_eq_true.mp (hv ((k-1)/50/100) (by omega)) ((k-1)/50 % 100)
    (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ ((k-1) % 50) (List.mem_range.mpr (by omega))
  rw [show ((k-1)/50/100 * 100 + (k-1)/50 % 100) * 50 + (k-1) % 50 + 1 = k by omega] at h₂
  simp only [checkAt, Bool.and_eq_true, decide_eq_true_eq] at h₂
  exact ⟨h₂.1, fun p hp => orderCheck_sound hk h (List.all_eq_true.mp h₂.2 p hp)⟩

end GBLin.Alias.OrderData

end

/- AliasOrderCover -/
section

/-!
A product test for the omitted orders. The upper-half covering argument
uses the idea from the Goldbach project, Conjectures.Cuts.Task6fd7a6e0b05b27520b40eae8
(Apache-2.0). Products are balanced inside each modular reduction.
-/

namespace GBLin.Alias.OrderData

def mers (x : ℕ) : ℕ → ℕ
  | 0 => (1 <<< x) - 1
  | n + 1 => mers x n * mers (x + (1 <<< n)) n

def foldmod (n base m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i b =>
    (b * (mers (base + (i <<< 8)) 8 % m)) % m) n

private theorem mers_dvd (n : ℕ) {x j : ℕ} (h : x ≤ j) (hu : j < x + 2^n) :
    (1 <<< j) - 1 ∣ mers x n := by
  induction n generalizing x with
  | zero =>
    have : x = j := by simp only [pow_zero] at hu; omega
    rw [mers, this]
  | succ n ih =>
    rw [mers, show 1 <<< n = (2:ℕ)^n by rw [Nat.shiftLeft_eq, one_mul]]
    rw [pow_succ] at hu
    by_cases hj : j < x + 2^n
    · exact dvd_mul_of_dvd_left (ih h hj) _
    · exact dvd_mul_of_dvd_right (ih (by omega) (by omega)) _

private theorem mod_dvd {p m v : ℕ} (hm : p ∣ m) (hv : p ∣ v) : p ∣ v % m := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mod_mod_of_dvd _ hm, Nat.mod_eq_zero_of_dvd hv]

private theorem foldmod_dvd (n : ℕ) {x j p m : ℕ} (hm : p ∣ m)
    (hj : p ∣ (1 <<< j) - 1) (h : x ≤ j) (hu : j < x + n * 256) :
    p ∣ foldmod n x m := by
  induction n with
  | zero => omega
  | succ n ih =>
    change p ∣ (foldmod n x m * (mers (x + (n <<< 8)) 8 % m)) % m
    apply mod_dvd hm
    by_cases h' : j < x + n * 256
    · exact dvd_mul_of_dvd_left (ih h') _
    · apply dvd_mul_of_dvd_right
      apply mod_dvd hm
      rw [Nat.shiftLeft_eq]
      exact hj.trans (mers_dvd 8 (by omega) (by norm_num; omega))

private theorem cover_multiple {t : ℕ} (ht : 0 < t) (ht' : t ≤ 150000) :
    ∃ m, 75000 < m ∧ m ≤ 150000 ∧ t ∣ m := by
  let m := t * (150000 / t)
  have hm : 150000 % t + m = 150000 := Nat.mod_add_div 150000 t
  have hrem := Nat.mod_lt 150000 ht
  have hq : 1 ≤ 150000 / t := (Nat.le_div_iff_mul_le ht).mpr (by omega)
  have htm : t ≤ m := by simpa only [mul_one] using Nat.mul_le_mul_left t hq
  exact ⟨m, by omega, by omega, dvd_mul_right _ _⟩

def sectionTest (m i : ℕ) : Prop :=
  (foldmod 60 (73201 + i * 15360) m).gcd m = 1

theorem omitted_impossible {p m : ℕ} (hp : p ∈ knownPrimes) (ht : tailOrder p ≤ 150000)
    (hm : p ∣ m) (hv : ∀ i < 5, sectionTest m i) : False := by
  obtain ⟨_, hp', ho⟩ := mem_knownPrimes.mp hp
  obtain ⟨j, hj, hj', hd⟩ := cover_multiple (tailOrder_pos ho) ht
  have hdiv : p ∣ (1 <<< j) - 1 := by
    have h1 : 1 ≤ (1 <<< j) := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_pow _ _ (by decide)
    rw [← Nat.modEq_iff_dvd' h1, Nat.ModEq, Nat.mod_eq_of_lt hp'.one_lt]
    exact ((shift_order hp'.one_lt).mpr hd).symm
  let i := (j - 73201) / 15360
  have hi : i < 5 := by unfold i; omega
  have hn := foldmod_dvd 60 (x := 73201 + i * 15360) hm hdiv
    (by unfold i; omega) (by unfold i; omega)
  have hg := Nat.dvd_gcd hn hm
  have he := hv i hi
  unfold sectionTest at he
  rw [he] at hg
  exact hp'.not_dvd_one hg

end GBLin.Alias.OrderData

end

/- AliasOrderOutput -/
section

/-! A prime dividing the product of all listed primes occurs at its true order. -/

namespace GBLin.Alias.OrderData

private theorem extract {p : ℕ} (hp : p.Prime) (l : ℕ) (f : ℕ → ℕ)
    (hd : p ∣ ((List.range l).map f).prod) : ∃ i < l, p ∣ f i := by
  obtain ⟨q, hq, hdq⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  exact ⟨i, List.mem_range.mp hi, hdq⟩

theorem covered_prime (hv : ∀ i < 30, checkBatch i = true)
    (cache : (i : ℕ) → {v : ℕ // v = packedBatch i})
    {p : ℕ} (hp : p.Prime) (hd : p ∣ ((List.range 30).map (fun i => (cache i).val)).prod) :
    p ∈ bucket (tailOrder p) := by
  obtain ⟨i, hi, h₁⟩ := extract hp _ _ hd
  rw [(cache i).property, packedBatch] at h₁
  obtain ⟨j, hj, h₂⟩ := extract hp _ _ h₁
  obtain ⟨k, hk, h₃⟩ := extract hp 50 _ h₂
  let d := (i * 100 + j) * 50 + k + 1
  have hvalid := (order_table_sound hv (k := d) (by unfold d; omega) (by unfold d; omega)).2
  have hp' : p ∈ bucket d :=
    mem_list_primes_of_dvd_prod hp.prime
      (fun q hq => (mem_knownPrimes.mp (hvalid q hq).1).2.1.prime) h₃
  rw [(hvalid p hp').2]
  exact hp'

end GBLin.Alias.OrderData

end

/- AliasOrderReflect -/
section

/-! Reflection from the two numerical checks to the exact lists of primes. -/

namespace GBLin.Alias.OrderData

structure Verified : Prop where
  valid : ∀ i < 30, checkBatch i = true
  complete : ∀ {p : ℕ}, p ∈ knownPrimes → tailOrder p ≤ 150000 → p ∈ bucket (tailOrder p)

theorem verify_of_split (hv : ∀ i < 30, checkBatch i = true)
    (cache : (i : ℕ) → {v : ℕ // v = packedBatch i})
    (m : ℕ) (hprime : ∀ p ∈ knownPrimes, p ∣ ((List.range 30).map (fun i => (cache i).val)).prod * m)
    (hsec : ∀ i < 5, sectionTest m i) : Verified := by
  refine ⟨hv, ?_⟩
  intro p hp ht
  have hp' := (mem_knownPrimes.mp hp).2.1
  rcases hp'.dvd_mul.mp (hprime p hp) with hd | hd
  · exact covered_prime hv cache hp' hd
  · exact (omitted_impossible hp ht hd hsec).elim

theorem Verified.nodup (v : Verified) {k : ℕ} (hk : 0 < k) (h : k ≤ 150000) :
    (bucket k).Nodup :=
  (order_table_sound v.valid hk h).1

theorem Verified.mem (v : Verified) {k p : ℕ} (hk : 0 < k) (h : k ≤ 150000) :
    p ∈ bucket k ↔ p ∈ knownPrimes ∧ tailOrder p = k := by
  refine ⟨(order_table_sound v.valid hk h).2 p, ?_⟩
  rintro ⟨hp, rfl⟩
  exact v.complete hp h

private theorem in_range {n d : ℕ} (hn : 0 < n) (h : n ≤ 150000) (hd : d ∈ divs n) :
    0 < d ∧ d ≤ 150000 := by
  have hd' := List.mem_toFinset.mpr hd
  rw [divs_eq hn h] at hd'
  exact ⟨Nat.pos_of_mem_divisors hd', (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd').1).trans h⟩

theorem Verified.flat_nodup (v : Verified) {n : ℕ} (hn : 0 < n) (h : n ≤ 150000) :
    ((divs n).flatMap bucket).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun _ hd => v.nodup (in_range hn h hd).1 (in_range hn h hd).2, ?_⟩
  apply List.Pairwise.imp_of_mem _ (divs_nodup hn h)
  intro d e hd he hde p hp hp'
  obtain ⟨d₀, d₁⟩ := in_range hn h hd
  obtain ⟨e₀, e₁⟩ := in_range hn h he
  exact hde (((v.mem d₀ d₁).mp hp).2.symm.trans ((v.mem e₀ e₁).mp hp').2)

theorem Verified.flat_eq (v : Verified) {n : ℕ} (hn : 0 < n) (h : n ≤ 150000) :
    ((divs n).flatMap bucket).toFinset = knownPrimes.filter (fun p => tailOrder p ∣ n) := by
  ext p
  rw [List.mem_toFinset, List.mem_flatMap, Finset.mem_filter]
  have hm : ∀ d, d ∈ divs n ↔ d ∣ n := fun d => by
    rw [← List.mem_toFinset, divs_eq hn h, Nat.mem_divisors, and_iff_left hn.ne']
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨d₀, d₁⟩ := in_range hn h hd
    obtain ⟨hp', horder⟩ := (v.mem d₀ d₁).mp hp
    exact ⟨hp', horder.symm ▸ (hm d).mp hd⟩
  · rintro ⟨hp, hd⟩
    exact ⟨tailOrder p, (hm _).mpr hd, v.complete hp ((Nat.le_of_dvd hn hd).trans h)⟩

end GBLin.Alias.OrderData

end

/- AliasOrderValue -/
section

/-! Integer numerator and denominator of the finite Euler product. -/

noncomputable section
namespace GBLin.Alias.OrderData
open Finset

private theorem acc_prod (ps : List ℕ) :
    acc ps = ((ps.map primeNum).prod, (ps.map primeDen).prod) := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    simp only [acc, List.foldr_cons, List.map_cons, List.prod_cons]
    simp only [acc] at ih
    rw [ih]

private theorem rat_prod (n : ℕ) :
    let ps := (divs n).flatMap bucket
    rat n = ((ps.map primeNum).prod, (ps.map primeDen).prod) := by
  unfold rat
  induction divs n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.flatMap_cons, List.map_append, List.prod_append]
    rw [acc_prod, ih]

private theorem den_pos {p : ℕ} (hp : p ∈ knownPrimes) : 0 < primeDen p := by
  have hp' := (mem_knownPrimes.mp hp).2.1.one_lt
  exact pow_pos (Nat.sub_pos_of_lt hp') _

private theorem factor_eq {p : ℕ} (hp : p ∈ knownPrimes) :
    1 + (p : ℝ) / ((p:ℝ)-1)^2 = (primeNum p : ℝ) / (primeDen p : ℝ) := by
  have hp' := (mem_knownPrimes.mp hp).2.1.one_lt
  have hd : 0 < (p:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp')
  simp only [primeNum, primeDen, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hp'.le,
    Nat.cast_one, add_div, div_self (ne_of_gt (pow_pos hd 2))]

private theorem rat_aux (s : Finset ℕ) (hs : ∀ p ∈ s, p ∈ knownPrimes)
    (z : ℕ × ℕ) (he : z = (∏ p ∈ s, primeNum p, ∏ p ∈ s, primeDen p)) :
    0 < z.2 ∧ (∏ p ∈ s, (1 + (p:ℝ) / ((p:ℝ)-1)^2)) = (z.1:ℝ) / (z.2:ℝ) := by
  subst z
  simp only [Nat.cast_prod, ← Finset.prod_div_distrib]
  exact ⟨Finset.prod_pos (fun p hp => den_pos (hs p hp)),
    Finset.prod_congr rfl (fun p hp => factor_eq (hs p hp))⟩

theorem Verified.rat_eq (v : Verified) {n : ℕ} (hn : 0 < n) (h : n ≤ 150000) :
    0 < (rat n).2 ∧ J n = ((rat n).1 : ℝ) / ((rat n).2 : ℝ) := by
  let s := knownPrimes.filter (fun p => tailOrder p ∣ n)
  have he : rat n = (∏ p ∈ s, primeNum p, ∏ p ∈ s, primeDen p) := by
    unfold s
    rw [← v.flat_eq hn h, List.prod_toFinset _ (v.flat_nodup hn h),
      List.prod_toFinset _ (v.flat_nodup hn h)]
    exact rat_prod n
  exact rat_aux s (fun p hp => (mem_filter.mp hp).1) (rat n) he

private theorem round_ratio (a b : ℕ) (hb : 0 < b) :
    (((10^18 * a / b : ℕ) : ℝ) / 10^18 ≤ (a:ℝ) / b) ∧
      (a:ℝ) / b ≤ ((10^18 * a / b + 1 : ℕ) : ℝ) / 10^18 := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [div_le_div_iff₀ (by norm_num) hb', div_le_div_iff₀ hb' (by norm_num)]
  constructor
  · have hle : 10^18 * a / b * b ≤ a * 10^18 := by
      rw [Nat.mul_comm a]
      exact Nat.div_mul_le_self _ _
    exact_mod_cast hle
  · have hle : a * 10^18 ≤ (10^18 * a / b + 1) * b := by
      rw [Nat.mul_comm a, Nat.add_mul, Nat.one_mul, Nat.mul_comm _ b]
      have he := Nat.mod_add_div (10^18*a) b
      have hl := Nat.mod_lt (10^18*a) hb
      omega
    exact_mod_cast hle

theorem Verified.J_bounds (v : Verified) {n : ℕ} (hn : 0 < n) (h : n ≤ 150000) :
    (Jlo n : ℝ)/10^18 ≤ J n ∧ J n ≤ (Jhi n : ℝ)/10^18 := by
  obtain ⟨hb, he⟩ := v.rat_eq hn h
  rw [he]
  exact round_ratio _ _ hb

end GBLin.Alias.OrderData

end

end

/- AliasOrderShortcut -/
section

/-!
A compressed polynomial test for the possible omitted orders.
The coefficients of the candidate polynomial are generated in base 2^33000.
Only its explicitly checked roots are needed for the proof.
-/

namespace GBLin.Alias.OrderData

def makeBits (x : ℕ) : ℕ → ℕ
  | 0 => (1 <<< x) + 1
  | n + 1 => makeBits x n * makeBits (x + (1 <<< n)) n

def coeffBits : ℕ := makeBits 33000 8
def coeffTop : ℕ := coeffBits >>> 8448000
def coeffLow : ℕ := coeffBits &&& ((1 <<< 8448000) - 1)

def cutBits (n c : ℕ) : ℕ × ℕ :=
  let k := 66000 <<< n
  (c &&& ((1 <<< k) - 1), c >>> k)

def admissible : ℕ → ℕ → Bool
  | 0, c => decide (c &&& ((1 <<< 33000) - 1) ≤ ((c >>> 33000) <<< 33000))
  | n+1, c =>
    let d := cutBits n c
    admissible n d.1 && admissible n d.2

def revEval (j : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, c => ((c >>> 33000) <<< j, (c &&& ((1 <<< 33000) - 1)) <<< (2*j))
  | n+1, c =>
    let d := cutBits n c
    let l := revEval j n d.1
    let r := revEval j n d.2
    let s := (2*j) <<< n
    ((l.1 <<< s) + r.1, (l.2 <<< s) + r.2)

def checkRoot (j : ℕ) : Bool :=
  let z := revEval j 7 coeffLow
  z.1 == z.2 + coeffTop

def evalBits (x : ℕ) : ℕ → ℕ → ℕ
  | 0, c => ((c >>> 33000) <<< x) - (c &&& ((1 <<< 33000) - 1))
  | n+1, c =>
    let d := cutBits n c
    evalBits x n d.1 + (evalBits x n d.2 <<< ((2*x) <<< n))

def fastProd (x : ℕ) : ℕ := (coeffTop <<< (256*x)) - evalBits x 7 coeffLow

def fastFold (n base m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i b =>
    (b * (fastProd (base + (i <<< 8)) % m)) % m) n

private def revVal (p j n c : ℕ) : ZMod p :=
  ((revEval j n c).1 : ZMod p) - ((revEval j n c).2 : ZMod p)

private theorem cast_shift (p x y : ℕ) : ((x <<< y : ℕ) : ZMod p) = x * (2 : ZMod p)^y := by
  rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem revVal_succ (p j n c : ℕ) :
    revVal p j (n+1) c = revVal p j n (cutBits n c).1 * 2^((2*j) <<< n) +
      revVal p j n (cutBits n c).2 := by
  simp only [revVal, revEval, Nat.cast_add, cast_shift]
  ring

private theorem base_poly {R : Type*} [CommRing R] {u v : R} (h : u*v = 1) (a b : R) :
    a*u-b = u^2 * (a*v-b*v^2) := by
  linear_combination (b*(u*v+1)-a*u) * h

private theorem lift_poly {R : Type*} [CommRing R] {u v : R} (h : u*v = 1) (a b : R) :
    u*a + u*b*u = u^2 * (a*v+b) := by
  linear_combination -(u*a) * h

private theorem cancel_len {x j p : ℕ} (h : (2 : ZMod p)^(x+j) = 1) (n : ℕ) :
    (2 : ZMod p)^((2*x) <<< n) * (2 : ZMod p)^((2*j) <<< n) = 1 := by
  rw [← pow_add, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    show 2*x*2^n + 2*j*2^n = (x+j)*(2*2^n) by ring, pow_mul, h, one_pow]

private theorem shift_le (a : ℕ) {x y : ℕ} (h : x ≤ y) : a <<< x ≤ a <<< y := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

private theorem evalBits_cast {x j p : ℕ} (h : (2 : ZMod p)^(x+j) = 1)
    (hx : 33000 ≤ x) (n c : ℕ) (ha : admissible n c = true) :
    (evalBits x n c : ZMod p) = (2 : ZMod p)^((2*x) <<< n) * revVal p j n c := by
  induction n generalizing c with
  | zero =>
    have hq : c &&& ((1 <<< 33000) - 1) ≤ (c >>> 33000) <<< x := by
      rw [admissible, decide_eq_true_eq] at ha
      exact ha.trans (shift_le _ hx)
    rw [evalBits, Nat.cast_sub hq, revVal, revEval]
    simp only [Nat.shiftLeft_zero, cast_shift, pow_mul' (2 : ZMod p) 2]
    rw [pow_add] at h
    exact base_poly h _ _
  | succ n ih =>
    rw [admissible, Bool.and_eq_true] at ha
    have hlen : ((2*x) <<< (n+1)) = ((2*x) <<< n)*2 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ, ← mul_assoc]
    rw [evalBits, Nat.cast_add, cast_shift, ih _ ha.1, ih _ ha.2, revVal_succ,
      hlen, pow_mul]
    exact lift_poly (cancel_len h n) _ _

theorem fastProd_dvd {x j p : ℕ} (h : (2 : ZMod p)^(x+j) = 1) (hx : 33000 ≤ x)
    (ha : admissible 7 coeffLow = true) (hc : checkRoot j = true) :
    p ∣ fastProd x := by
  have hroot : revVal p j 7 coeffLow = coeffTop := by
    simp only [checkRoot, beq_iff_eq] at hc
    rw [revVal, hc, Nat.cast_add, add_sub_cancel_left]
  have he := evalBits_cast h hx 7 coeffLow ha
  rw [hroot, show ((2*x) <<< 7) = 256*x by rw [Nat.shiftLeft_eq]; ring,
    mul_comm, ← cast_shift] at he
  unfold fastProd
  by_cases hu : evalBits x 7 coeffLow ≤ coeffTop <<< (256*x)
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hu, he, sub_self]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hu)]
    exact dvd_zero _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem coeffAdmissible : admissible 7 coeffLow = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem checkRoots0 :
    (List.range 32).all (fun j => checkRoot (32*0 + j)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem checkRoots1 :
    (List.range 32).all (fun j => checkRoot (32*1 + j)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem checkRoots2 :
    (List.range 32).all (fun j => checkRoot (32*2 + j)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem checkRoots3 :
    (List.range 32).all (fun j => checkRoot (32*3 + j)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem checkRoots4 :
    (List.range 32).all (fun j => checkRoot (32*4 + j)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem checkRoots5 :
    (List.range 32).all (fun j => checkRoot (32*5 + j)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem checkRoots6 :
    (List.range 32).all (fun j => checkRoot (32*6 + j)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem checkRoots7 :
    (List.range 32).all (fun j => checkRoot (32*7 + j)) = true := by decide +kernel

private theorem allRoots (j : ℕ) (hj : j < 256) : checkRoot j = true := by
  have batches (i : ℕ) (hi : i < 8) :
      (List.range 32).all (fun t => checkRoot (32*i+t)) = true := by
    interval_cases i
    · exact checkRoots0
    · exact checkRoots1
    · exact checkRoots2
    · exact checkRoots3
    · exact checkRoots4
    · exact checkRoots5
    · exact checkRoots6
    · exact checkRoots7
  have h := List.all_eq_true.mp (batches (j/32) (by omega)) (j % 32)
    (List.mem_range.mpr (by omega))
  rw [show 32*(j/32) + j % 32 = j by omega] at h
  exact h

private theorem rem_dvd {p m v : ℕ} (hm : p ∣ m) : p ∣ v % m ↔ p ∣ v := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hm, Nat.dvd_iff_mod_eq_zero]

private theorem extract_root {x p : ℕ} (hp : p.Prime) (n : ℕ) (h : p ∣ mers x n) :
    ∃ j < 2^n, (2 : ZMod p)^(x+j) = 1 := by
  induction n generalizing x with
  | zero =>
    have he : 1 ≤ (1 <<< x) := by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.one_le_pow _ _ (by decide)
    rw [mers, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub he, cast_shift,
      Nat.cast_one, one_mul, sub_eq_zero] at h
    exact ⟨0, by decide, h⟩
  | succ n ih =>
    rw [mers, Nat.one_shiftLeft] at h
    rw [pow_succ]
    rcases hp.dvd_mul.mp h with h | h
    · obtain ⟨j, hj, he⟩ := ih h
      exact ⟨j, by omega, he⟩
    · obtain ⟨j, hj, he⟩ := ih h
      exact ⟨2^n+j, by omega, by rw [← add_assoc]; exact he⟩

private theorem fastFold_dvd {x p m : ℕ} (hp : p.Prime) (hx : 33000 ≤ x)
    (hm : p ∣ m) (n : ℕ) (h : p ∣ foldmod n x m) : p ∣ fastFold n x m := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change p ∣ (foldmod n x m * (mers (x + (n <<< 8)) 8 % m)) % m at h
    change p ∣ (fastFold n x m * (fastProd (x + (n <<< 8)) % m)) % m
    apply (rem_dvd hm).mpr
    rcases hp.dvd_mul.mp ((rem_dvd hm).mp h) with h | h
    · exact dvd_mul_of_dvd_left (ih h) _
    · obtain ⟨j, hj, he⟩ := extract_root hp 8 ((rem_dvd hm).mp h)
      exact dvd_mul_of_dvd_right ((rem_dvd hm).mpr
        (fastProd_dvd he (by omega) coeffAdmissible (allRoots j hj))) _

theorem section_of_fast {m i : ℕ}
    (h : (fastFold 60 (73201 + i*15360) m).gcd m = 1) : sectionTest m i := by
  change Nat.Coprime _ _
  apply Nat.coprime_of_dvd
  intro p hp hd hm
  have he := Nat.dvd_gcd (fastFold_dvd hp (by omega) hm _ hd) hm
  rw [h] at he
  exact hp.not_dvd_one he

end GBLin.Alias.OrderData

end

/- AliasK11Data -/
section

/-!
Finite certificate for the binary order sums. This table is a candidate
dual solution on the distinct integer quotients of 150000. Its identities
are checked at every quotient. The three signed coordinates in each row
are stored with the common offset 2048. A fourth coordinate records
the sum of the unweighted Euler products.
-/

namespace GBLin.Alias.K11Data
open Finset

def index (u : ℕ) := if u ≤ 400 then u else 400 + 150000 / u

private def page (k : ℕ) : ℕ :=
  if k < 384 then
    if k < 192 then
      if k < 64 then
        0x7f67ff7ff7f67ff7ff7f57ff7fe7f77ff7ff7f67fe7ff7f87fe8007f77fe7ff7f67fe7fe7f67fd7fe7f67fd7fd7f57fd7fd7f77fd7fe7f77fe7fe7f67fe7fd7f67fe7fd7f77fe7fd7f67fe7fd7f87fe7fe7f77fe7fd7e87fe7fd7e87ff7fd7ea7ff7fe7eb7ff7ff7ed7ff8007ed7fe8007ed7fe7ff7ec7fe7fe7ee7fe7ff7ee7fe7ff7ee7fe7fe7ed7fe7fd7ed7fe7fc7ed7fe7fc7ef7fe7fd7e17fe7fe7e37fe7ff7e47ff7ff7e57ff7ff7e57ff7fe7e67ff7fe7e77fe7fe7e97fe7ff7e97fe7fe7e97fe7fd7ea7ff7fd7ec7ff7fe7ed7ff7fe7ef7ff7ff7f07ff7ff7ff7ff7fe7fe7ff7fd7ff7ff7fe7ff8007fe8008007ff7ff8007fe7ff8007fe7ff8017fe8008017ff7ff8017fe8008017ff8008007ff801800800802800801800800800
      else
        if k < 128 then
          0x8017fc7fe8037fc7ff8027fc7ff8027fc7ff8027fd7ff8017fd7fe8007fd7fd8017fd7fd8007fe7fd7ff7fe7fc7fe7fe7fb7fe7fe7fb7fe7ff7fb7fd7ff7fa7fe7ff7fb8007ff7fc7ff7ff7fc7fe7ff7fb7fe7ff7fc8007ff7fd8007ff7fd8027ff7fe8017ff7fd7f17ff7fe7f17fe7fe7f37fe7ff7f47fe8007f67fe8017f57fe8017f57fe8017f57fe8017f77fe8027f77fe8027f67fe8017f57fe8007f47fe7ff7f47ff7ff7f47ff7fe8027ff7fe8047ff7ff8047fe7ff8037fe7fe8027fe7fd8017fe7fc8007fd7fc8027fd7fd8017fd7fc8017fd7fc8007fd7fc8027fd7fd8027fd7fe8027fd7fd8027fe7fd7f27fe7fd7f17fe7fc7f37fe7fd7f27fe7fd7f47fe7fe7f57fe7ff7f47fe7fe7f47ff7fe7f67ff7ff7f67ff8007f67ff7ff
        else
          0x7fd7fd7fb7ff7fd7fc8007fd7fd7ff7fd7fd7ff7fe7fd7fe7fe7fc7ff7fe7fd7fe7fe7fc7fe7fd7fc7fd7fd7fb7fd7fd7fc7ff7fd7fd7ff7fd7fd8017fd7fe8007fd7fd7ff7fd7fc7fe7fd7fc7fd7fd7fc7fe7fd7fd8007fd7fe8007fe7fe8007fe7fe8017fe7ff8027fe7ff8017ff7ff8037ff8008027ff7ff7f27ff8007f28008007f48008017f48008017f38008007f38008007f28007ff7f18007fe7f38007ff7f37ff7ff7f27ff7fe7f27ff7ff7f27ff7ff7f27fe7ff7f47fe8008037fe8008057fe8018057ff8018047ff8018037ff8008027ff7ff8027ff7ff8027ff7fe8017ff7fd8007ff7fc7fe7fe7fc8007fe7fd8017fe7fe8037fe7ff8037fd7ff8027fd7ff8017fd7fe8007fd7fd8007fc7fd8027fc7fe8027fc7ff8017fc7fe
    else
      if k < 256 then
        0x8017ff7ff7f27ff8007f17ff7ff7f07ff7fe7f07ff7fe7f27ff7ff7f27ff7ff7f17ff7fe7f17fe7fe7f07fe7fd7f17fe7fe7f07fe7fe7f07ff7fe7f07ff7fe7ef7ff7fe7f17ff7ff7f27ff7ff7f47ff8007f57ff8017f47ff8007f48008007f38007ff7f28007ff7f48008007f47ff8007f37ff8017f47ff8027f67ff8037f67fe8037f87fe8047f77fe8038067fe8038067fe8038087fe8048097fe8058087fe8048077fd8048067fd8038057fd8028047fd8018047fd8018037fd8008027fd7ff8017fd7fe8017fe7fe8037fe7ff8117fe7fe8107fe7fd80f7fe7fd80f7fe7fd80e7fe7fc80d7fe7fb80d7fd7fb80c7fd7fa80b7fd7f980a7fd7f880a7fd7f880c7fd7f980b7fd7f980d7fd7fa80c7fd7fa7fc7fd7fb7fb7fd7fa7fd7fd7fb
      else
        if k < 320 then
          0x7fe7fc7fc7fd7fc7fb7fe7fc7fc8007fc7fd8007fd7fd80f7fd7fd80e7fd7fc8107fd7fd80f7fe7fd8117fe7fe8127fe7ff8117fe7fe8107fd7fe8127fd7ff8117fd7ff8107fd7fe80f7fd7fe80e7fd7fd80d7fd7fc80c7fd7fb80d7fd7fb80c7fd7fa80b7fd7f980a7fd7f980a7fc7f98097fc7f88097fc7f880b7fc7f980b7fd7f980a7fd7f880b7fd7f980b7fd7f980b7fd7f980a7fd7f88097fd7f97fa7fd7fa7fa7fe7fa7fc7fe7fb7fd7fe7fc7ff7fe7fd7ff7ff7fd7ff7ff7fd7fe7ff7fc8007ff7fd8007fe7fd7ff7fe7fd7fe7fe7fc7fd7fe7fd7fc7fe7fd7fe7fe7fe7ff7fe7fe8017fe7ff8017ff7ff8007ff7fe8017ff7ff8007ff7fe7ff8007fe8018007ff8008007fe8008007fe7ff7ff7fe7fe7ff7fd7ff7ff7fe8017ff7ff
        else
          0x7ff8027fe8018027ff8008027fe7ff8027fd7fe8017fd8008017fe8018017fe8008017fd8008007fd8008007fd8008007fe8028007ff8027ff7ff8017ff7fe8027ff7ff8027ff7ff8017ff7ff8037ff8008047ff8018037ff8008027fe8008017fe8008007fe7ff8007fe7ff8017fe7ff8037fe8008027fe7ff8027fe8008027ff8008017ff7ff8027ff8008047ff8018047ff8018037ff8018037ff8018057ff8028057fe8028077fe8038067fe8027f77fe8037f77fd8037f77fd8037f67fd8037f57fd8027f47fc8027f37fc8017f27fc8017f47fc8027f57fc8027f47fc8017f37fc8007f37fc8007f37fd8007f57fd8018047fd8008037fd7ff8037fc7ff8027fc7fe8017fc7fd8007fc7fd8007fc7fd7fe7fc7fc7ff7fc7fd7fe7fc7fc
  else
    if k < 576 then
      if k < 448 then
        0x80c7ff8067d280180f7b67fd8117c580180f7ef80280b7e07ff8027fd8017fa7e88047f97ec8047f97ed8027f07f08007f280c7f97f083d7f77f48597f57f68007f47fd8137fb7fe82a7fe80a7e77fd8027b48017fe7f780180580c8088088088078077d67fd8007cc7fc7fa8267f17f48127f37f283a7fa7f78557fe80f8048047ff7a480581278a8088098097fe7fa8837ff7e97fc8057ed81d7ec80981e80480a7f480f8017b27f97f68967f07eb8137fe7fd7728058188797fa7eb7b480f8127d77fa7e76ed80a8177ef7fd81f9067e77ce7f48018018008008007f48018027f38018017f58018027f58018027f48018017f38018007f28017ff7f28017ff7f08017fe7ff8017fd8018017fe8018027fe8018027fe8008027fd7ff8027fe
      else
        if k < 512 then
          0x80d80180680e8028067f88038057fa8028087ea8018097df80080b7d07ff8097cb7ff8077d38008027d87ff8047d57ff8037cd7fd7fd7e07fe7fe7f17ff8018007fe8007fc7fe7fc80b8017fd7fe8027fc8078007f67fe8007f18147ff7f48168017f58187ff7f68217ff7f38357fd7f78267fa7f58297f97f780d7f97fa80a7fa7fb8107fa7fd7f37fb7ff7f17f97fe7f37fa7fd8017fa7fe7f87fb8038197fc8048067fa8057f37fb8027fb7fc8078197ff8058237ff8018027ff7fe7f48028017dd8048087ee8058097fb8068067f38058017ef8067fe7ed8057fb7c68027f37d47ff7f57e07fd7ff7f18007fe8017fa80382b7f880a8077f68058147f67f58007f87ee7fb7fd7e981e7fe7ec8357fe7f085c7fe7fa82f7fc7fa816800804
        else
          0x7f38007fe7f28017fe7f28017ff7e78038027e48048007e38048017ef8057ff7f08037ff7f38038007f78038007f58037ff7f48038018018018008048008037f68008047f57ff8047f58008037f48018027f58008037f77ff8047f77fe8047f57fe8037e37fe8027e37fd8027f27fe8027f27ff8028047fe8018027ff8007ff7ff7ff7fd7ff7fd7f97fd7f97ea7fe7f97ee7ff7fc7f97fe7fa7f97ff7fa8067ff7f780b7fe7f980d7fd7f98067fc7f68147fd7f58027fc7f38037fd7f38057fc7f58067fa7f480c7f87fa80b7f97f97fd7f87fb80b7f97fb80b7f97fa81c7f97fa81d7fb7fc8227fd7fe8227fe8008207fe7fe80f7ff7fd81f7fd7fd81f7fd7ff8257fc8018167fc8008057fd8018017fe7ff7f27ff7fe7f08007ff804801801
    else
      if k < 704 then
        if k < 640 then
          0x7ef7ff7fd7ff7fe7fe7fd7ff7fd8007ff8008018007ff7ff8007fe7fc8007fc80b8017fa80a8017fa80a8007f98088007f88098007f88057ff7f68047ff7f58058007f48087ff7f68087ff7f68077ff7f68047ff7f48067fe7f68047fe7f48077fe7f67f87fe7f77f97fd7f87fd7fc7fa7fe7fc7fc7fd7fc7fc80e7fc7fd80b7fd7fb80e7fe7fd8107fd7fd8107fd7fe8117fc7ff80f7fb7fe8107fb7fe80e7fc7fe8107fc7ff80e7fd7fc80f7fc7fd8107fd7fe8107fd7fe80f7fd7fd80e7fc7fc7ff7fb7fc7ff7fb7fd7fe7fa7fe8007fb7fd8037fa8008047fa8008027f97ff8027f98008107f87ff8147f88028157f98018147fa8018157fb8018177fb8038137fd8008007fd7fe7ff7fd7fd8007fe7fd7ff7ff7fe8037fe7ff8077ff801
        else
          0x80e7ff7fb80f7ff7fb80f7ff7fb80d7ff7fa80e7ff7fb80d7ff7fb80d7ff7fc80d7ff7fb80e7fe7fb7fe7fe7fb7ff7fe7fc8007fe7fc8027fe7fe8037ff7ff8037ff7ff8037fe7ff8027fe7fe8007fd7fd7f17fd7fe7f27fd7ff7f17fd7fe7f17fd7fe7f37fe7ff7f37fe7ff7f47ff8007f67ff8017f47ff8007f67ff8027f77ff8037f57ff8037f57fe8037f77fe8047f97fd8058097fd8058077fc8048097fc8058087fc8048077fc8048097fd8068097fe8067f97fe8067f77ff8057f77ff8057f87ff8057f77ff8057f98008067f98008067ea8018067e88018067e98018067eb8018077e88018057e98008067e78008047e48008027e47ff8027e27ff8007e27ff7ff7e27ff7ff7e17ff7ff7ee7fe7fd7eb7fe7fb7ee7ff7fc7ee7ff7fd
      else
        if k < 768 then
          0x7f37ff8007f17ff7ff7f07ff7fe7f17fe7ff7f27fe8007f37fe8007f47fe8017f47fe8017f57fe8027f57fe8017f17fd8007ef7fd7ff7f07fd8007f07fd8007f07fe8007f07fe7ff7f17fe8007f17fd8007f27fd7ff7ef7fd7fd7ef7fd7fd7ed7fd7fc7ec7fd7fb7fb7fc7fa7fd7fc7fb7fc7fc7fa7fa7fc7f97fa7fb7f97fa7fb7f87f87fb7f77f97fc7f87fa7fc7f97fb7fc7fa7f97fc7f98087fc7f98097fc7fa80a7fb7fb80b7fb7fc80c7fb7fb80b7fa7fa80c7fa7fb80e7fb7fb80c7fb7fa80c7fb7fb80b7fb7fa81a7fb7f98197fb7f98197fb7f98197fb7f981a7fb7fa81b7fc7fb81a7fc7fa81c7fd7fa81c7fd7fa81b7fd7fa81b7fd7fa81d7fd7fc81d7fd7fb81e7fd7fc81c7fd7fb81c7fe7fb81d7fe7fc81b7fe7fb81d7ff7fc
        else
          0x8008007fd8008007fd8008017fd8018017fe8008017fe7fe8017fd7ff8027fd8008027fe8018027ff7ff8027fe7ff8027fe8008027fd8018027fe8018027fe8018017fe7ff8017fd7f08017fe7f28017ff7f28017ff7f38018007f48018017f58018027f58018027f38018017f48018027f48018017f28018007f18017ff7f28018007f28008007f28008007f18007ff7f2800800

def weight (j u : ℕ) : ℕ :=
  let k := index u
  (page k >>> (36 * (k % 64) + 12*j)) &&& 4095

def base : ℕ := 2 ^ 96

def pack (a b c d : ℕ) : ℕ := a + base * (b + base * (c + base * d))

def dual (u : ℕ) := pack (weight 0 u) (weight 1 u) (weight 2 u) 1

def entry (d : ℕ) : ℕ := Jlo d * dual (150000 / d)

def fold (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => fold f s i + f (s + i + 1)

theorem fold_eq (f : ℕ → ℕ) (s n : ℕ) :
    fold f s n = ∑ d ∈ Ioc s (s+n), f d := by
  induction n with
  | zero => simp [fold]
  | succ i ih =>
    rw [fold, ih, ← Nat.add_assoc, Finset.sum_Ioc_succ_top (by omega)]

def collect (s n : ℕ) : ℕ := ∑ d ∈ Ioc s (s+n), entry d

theorem collect_eq (s n : ℕ) : collect s n = fold entry s n := (fold_eq _ _ _).symm

theorem collect_split (s n m : ℕ) :
    collect s (n+m) = collect s n + collect (s+n) m := by
  rw [collect, collect, collect, Nat.add_assoc, Finset.sum_Ioc_consecutive _ (by omega) (by omega)]

end GBLin.Alias.K11Data

end

/- AliasOrderFastJI -/
section

/-! The case splits normalize the index before lookup, so the kernel can
share entries common to several divisor lists in a batch. -/
namespace GBLin.Alias.OrderData
open K11Data

def ready (n : ℕ) : ℕ × ℕ :=
  Nat.casesOn (motive := fun _ => ℕ × ℕ) n (acc (bucket 0)) (fun k => acc (bucket (Nat.succ k)))

def fastD : ℕ → ℕ → List ℕ
  | 0, _ => [1]
  | k+1, n =>
    let step := fun m : ℕ =>
      if m == 1 then [1] else
      let p := factor150 m
      let L := fastD k (m/p)
      (L.filter (fun d => d % p != 0)) ++ L.map (p * ·)
    Nat.casesOn (motive := fun _ => List ℕ) n (step 0) (fun t => step (Nat.succ t))

def ratF (n : ℕ) : ℕ × ℕ :=
  (fastD 18 n).foldr (fun d z => let b := ready d; (b.1 * z.1, b.2 * z.2)) (1,1)

def useF (n : ℕ) :=
  let z := ratF n
  (10^18*z.1 / z.2) * dual (150000 / n)

def entryF (n : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) n (useF 0) (fun k => useF (Nat.succ k))

private theorem fastD_eq (k n : ℕ) : fastD k n = divsCore k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    cases n <;> simp only [fastD, divsCore, ih]
    rfl

private theorem ready_eq (n : ℕ) : ready n = acc (bucket n) := by
  cases n <;> rfl

private theorem ratF_eq (n : ℕ) : ratF n = rat n := by
  simp only [ratF, rat, ready_eq, fastD_eq, divs]

private theorem useF_eq (n : ℕ) : useF n = entry n := by
  simp only [useF, entry, ratF_eq, Jlo]

private theorem entryF_eq : entryF = entry := by
  funext n
  cases n with
  | zero => exact useF_eq 0
  | succ n => exact useF_eq (n+1)

theorem fold_fast_eq (s n : ℕ) : collect s n = fold entryF s n := by
  rw [entryF_eq, collect_eq]

end GBLin.Alias.OrderData

end

/- AliasK11Fast -/
section

/-! Divisor traversal adapted from the local proof AliasTailFastProof
by the contributor of AliasTailPrime. Optimized evaluation of the entry sum in AliasOrderFastJI, using the
same packed prime buckets as AliasOrderTable and forcing repeated indices. -/
namespace GBLin.Alias.K11Data
open OrderData

private def accumulate (k w : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | n+1, x =>
    if x == 0 then (1, 1) else
      let p := k * (x &&& ((1 <<< w) - 1))
      let z := accumulate k w n (x >>> w)
      ((p^2 + (p + 1))*z.1, p^2*z.2)

private theorem accumulate_eq (k w n x : ℕ) :
    accumulate k w n x = acc (unpack k w n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [accumulate, unpack]
    split
    · rfl
    · rw [ih]
      rfl

private def lookup (d : ℕ) : ℕ × ℕ :=
  Nat.casesOn d (accumulate 0 (width 0) 6 (payload 0)) (fun i =>
    accumulate i.succ (width i.succ) 6 (payload i.succ))

private theorem lookup_eq (d : ℕ) : lookup d = ready d := by
  cases d <;> exact accumulate_eq _ _ _ _

private def fuse (p : ℕ) (f : ℕ → ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  let b := f (p*x)
  if x % p == 0 then b else
    let a := f x
    (a.1*b.1, a.2*b.2)

private def run : ℕ → ℕ → (ℕ → ℕ × ℕ) → ℕ × ℕ
  | 0, _, f => f 1
  | k+1, n, f =>
    if n == 1 then f 1 else
    let p := factor150 n
    run k (n/p) (fuse p f)

private def forcedDual (u : ℕ) : ℕ :=
  Nat.casesOn u (dual 0) (fun i => dual i.succ)

private theorem forcedDual_eq (u : ℕ) : forcedDual u = dual u := by
  cases u <;> rfl

private def entryAt (d : ℕ) : ℕ :=
  let z := run 18 d lookup
  (10^18 * z.1 / z.2) * forcedDual (150000 / d)

def fastEntry (d : ℕ) : ℕ :=
  Nat.casesOn d (entryAt 0) (fun k => entryAt k.succ)

private theorem fuse_prod (p : ℕ) (d : List ℕ) (f : ℕ → ℕ × ℕ) :
    (d.map (fuse p f)).prod =
    ((((d.filter (fun x => x % p != 0)) ++ d.map (p * ·)).map f).prod) := by
  induction d with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_append, List.prod_append] at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.filter_cons, List.map_cons, List.map_cons,
        List.prod_cons]
    have e : fuse p f x = (if x % p == 0 then f (p*x) else f x * f (p*x)) := by
      unfold fuse
      split <;> rfl
    rw [e]
    by_cases h : x % p = 0
    · simp only [h, bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
      ac_rfl
    · simp only [bne_iff_ne, h, ne_eq, not_false_eq_true, beq_iff_eq, ite_true, ite_false,
        List.map_cons, List.prod_cons]
      ac_rfl

private theorem run_eq (k n : ℕ) (f : ℕ → ℕ × ℕ) :
    run k n f = ((fastD k n).map f).prod := by
  induction k generalizing n f with
  | zero => simp [run, fastD]
  | succ k ih =>
    have h : fastD (k+1) n = if n == 1 then [1] else
        let p := factor150 n
        let L := fastD k (n/p)
        (L.filter (fun d => d % p != 0)) ++ L.map (p * ·) := by cases n <;> rfl
    rw [run, h]
    split
    · simp
    · rw [ih, fuse_prod]

private theorem prod_eq (ds : List ℕ) :
    (ds.map lookup).prod =
      ds.foldr (fun d z => let b := ready d; (b.1 * z.1, b.2 * z.2)) (1,1) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons, List.prod_cons, lookup_eq, ih]
    rfl

theorem collect_fast (s n : ℕ) : collect s n = fold fastEntry s n := by
  have h : fastEntry = entryF := by
    funext d
    have : fastEntry d = entryAt d := by cases d <;> rfl
    have hf : entryF d = useF d := by cases d <;> rfl
    rw [this, hf]
    simp only [entryAt, run_eq, prod_eq, useF, ratF, forcedDual_eq]
  rw [h, fold_fast_eq]

end GBLin.Alias.K11Data

end

/- AliasK11Dual -/
section

/-!
Verification of all three integer duals. There are fewer than 775
possible values of floor D/n. For the recurrence at u = floor D/n,
the terms with k greater than floor u/21 are grouped by floor u/k.
-/

namespace GBLin.Alias.K11Data
open Finset

theorem weight_le (j u : ℕ) : weight j u ≤ 4095 := Nat.and_le_right

theorem sum_pack (s : Finset ℕ) (a b c d : ℕ → ℕ) :
    (∑ k ∈ s, pack (a k) (b k) (c k) (d k)) =
      pack (∑ k ∈ s, a k) (∑ k ∈ s, b k) (∑ k ∈ s, c k) (∑ k ∈ s, d k) := by
  simp only [pack, sum_add_distrib, ← mul_sum]

theorem unpack {x y z w a b c d : ℕ} (h : pack x y z w = pack a b c d)
    (hx : x < base) (hy : y < base) (hz : z < base)
    (ha : a < base) (hb : b < base) (hc : c < base) :
    x = a ∧ y = b ∧ z = c ∧ w = d := by
  have aux {u v r s : ℕ} (h : u + base * r = v + base * s) (hu : u < base)
      (hv : v < base) : u = v ∧ r = s := by
    have hu' := congrArg (fun i => i % base) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hu'
    rw [hu'] at h
    exact ⟨hu', Nat.eq_of_mul_eq_mul_left (by decide : 0 < base) (Nat.add_left_cancel h)⟩
  obtain ⟨hx',h'⟩ := aux h hx ha
  obtain ⟨hy',h''⟩ := aux h' hy hb
  exact ⟨hx',hy',aux h'' hz hc⟩

private theorem split_sum (f : ℕ → ℕ) (u : ℕ) :
    (∑ k ∈ Icc 1 u, f (u/k)) =
    fold (fun k => f (u/k)) 0 (u/21) +
      fold (fun j => (u/j-u/(j+1))*f j) 0 20 := by
  have hl (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : 0 < j) : j ≤ u/k ↔ k ≤ u/j := by
    rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hj, Nat.mul_comm]
  have hi (j : ℕ) (hj : j ∈ Ioc 0 20) :
      (Ioc (u/21) u).filter (fun k => u/k = j) = Ioc (u/(j+1)) (u/j) := by
    obtain ⟨hj0,hj1⟩ := mem_Ioc.mp hj
    ext k
    simp only [mem_filter, mem_Ioc]
    have hl' : u/21 ≤ u/(j+1) := Nat.div_le_div_left (by omega) (by omega)
    have hu : u/j ≤ u := Nat.div_le_self _ _
    by_cases hk : 0 < k
    · have h1 := hl k hk j hj0
      have h2 := hl k hk (j+1) (by omega)
      omega
    · omega
  have hm : ∀ k ∈ Ioc (u/21) u, u/k ∈ Ioc 0 20 := by
    intro k hk
    obtain ⟨hk₁,hk₂⟩ := mem_Ioc.mp hk
    exact mem_Ioc.mpr ⟨Nat.div_pos hk₂ (by omega),
      Nat.lt_succ_iff.mp (lt_of_not_ge (fun h => hk₁.not_ge ((hl k (by omega) 21 (by decide)).mp h)))⟩
  rw [fold_eq, fold_eq, zero_add, zero_add, show Icc 1 u = Ioc 0 u by ext; simp only [mem_Icc, mem_Ioc]; omega]
  rw [← sum_Ioc_consecutive (fun k => f (u/k)) (Nat.zero_le (u/21)) (Nat.div_le_self _ _)]
  refine congrArg (fun z => (∑ k ∈ Ioc 0 (u/21), f (u/k)) + z) ?_
  rw [← sum_fiberwise_of_maps_to' hm f]
  refine sum_congr rfl fun j hj => ?_
  rw [hi j hj, sum_const, Nat.card_Ioc, smul_eq_mul]

def vec (j u : ℕ) : ℕ :=
  if j = 0 then 1 else if j = 1 then (if 4 ≤ u then 1 else 0) else
    (if u < 15 then u + 1 else 0)

private def rhs (u : ℕ) : ℕ :=
  pack (u*2048+vec 0 u) (u*2048+vec 1 u) (u*2048+vec 2 u) u

private def check (u : ℕ) : Bool :=
  (fold (fun k => dual (u/k)) 0 (u/21) +
      fold (fun j => (u/j-u/(j+1))*dual j) 0 20) == rhs u

private def slot (i : ℕ) := if i ≤ 375 then i else 150000 / (i - 375)

private def batch (i : ℕ) : Bool :=
  (List.range 25).all (fun k => check (slot (25*i+k+1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert0 : batch 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert1 : batch 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert2 : batch 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert3 : batch 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert4 : batch 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert5 : batch 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert6 : batch 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert7 : batch 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert8 : batch 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert9 : batch 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert10 : batch 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert11 : batch 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert12 : batch 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert13 : batch 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert14 : batch 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert15 : batch 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert16 : batch 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert17 : batch 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert18 : batch 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert19 : batch 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert20 : batch 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert21 : batch 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert22 : batch 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert23 : batch 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert24 : batch 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert25 : batch 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert26 : batch 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert27 : batch 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert28 : batch 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert29 : batch 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem cert30 : batch 30 = true := by decide +kernel

private theorem checked (i : ℕ) (hi : i < 31) : batch i = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20
  · exact cert21
  · exact cert22
  · exact cert23
  · exact cert24
  · exact cert25
  · exact cert26
  · exact cert27
  · exact cert28
  · exact cert29
  · exact cert30

private theorem rec_eq (d : ℕ) (hd : d ∈ Icc 1 150000) :
    (∑ k ∈ Icc 1 (150000/d), dual (150000/d/k)) = rhs (150000/d) := by
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  have he : ∃ i < 775, slot (i+1) = 150000/d := by
    by_cases h : d ≤ 400
    · refine ⟨375+d-1,by omega,?_⟩
      rw [slot, ite_eq_right (by omega), show 375+d-1+1-375 = d by omega]
    · have hx : 150000/d ≤ 375 := (Nat.div_le_div_left (by omega : 400 ≤ d)
        (by decide : 0 < 400)).trans (by decide)
      have hy : 0 < 150000/d := Nat.div_pos hd₂ hd₁
      refine ⟨150000/d-1,by omega,?_⟩
      rw [slot, ite_eq_left (by omega), Nat.sub_add_cancel hy]
  obtain ⟨i,hi,hslot⟩ := he
  have hc := List.all_eq_true.mp (checked (i/25) (by omega)) (i % 25)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 25)))
  rw [show 25 * (i/25) + i % 25 = i by omega, hslot] at hc
  rw [split_sum]
  exact beq_iff_eq.mp hc

theorem weight_eq {d : ℕ} (hd : d ∈ Icc 1 150000) {j : ℕ} (hj : j < 3) :
    (∑ k ∈ Icc 1 (150000/d), weight j (150000/d/k)) =
      (150000/d) * 2048 + vec j (150000/d) := by
  have h := rec_eq d hd
  have hu := Nat.div_le_self 150000 d
  generalize 150000/d = u at h hu ⊢
  have hc : (Icc 1 u).card = u := by rw [Nat.card_Icc]; omega
  have hs (j : ℕ) : (∑ k ∈ Icc 1 u, weight j (u/k)) < base := by
    refine lt_of_le_of_lt (sum_le_sum (fun k _ => weight_le j (u/k))) ?_
    rw [sum_const, hc, smul_eq_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (by decide)
  have hb (j : ℕ) : u * 2048 + vec j u < base := by
    have h' : vec j u ≤ 15 := by unfold vec; split_ifs <;> omega
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ hu) h') (by decide)
  simp only [dual, sum_pack, rhs] at h
  have hh := unpack h (hs 0) (hs 1) (hs 2) (hb 0) (hb 1) (hb 2)
  interval_cases j
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2.1

end GBLin.Alias.K11Data

end

/- AliasK11Values -/
section

/-!
Extraction of the three dual sums and the common denominator from the
integer certificate. The leading digit bounds all lower digits before
we perform any decoding.
-/

namespace GBLin.Alias.K11Data
open Finset

def raw (j : ℕ) := ∑ n ∈ Icc 1 150000, Jlo n * weight j (150000/n)
def mass := ∑ n ∈ Icc 1 150000, Jlo n

def checkedValue : ℕ :=
  130353463329630013169150715817644238287861347596576076292877529617006295485089415398722131008111813625593444648

private theorem decode (x : ℕ → ℕ) (m : ℕ)
    (he : pack (x 0) (x 1) (x 2) m = checkedValue)
    (hu : ∀ j, x j ≤ m * 4095) :
    x 0 = 536801578451271897995524392 ∧
    x 1 = 536801577417317572600908590 ∧
    x 2 = 536801579185048227081962696 ∧
    m = 262110140420265380183150 := by
  have hm : m ≤ 262110140420265380183150 := by
    have hh : base * (base * (base * m)) ≤ checkedValue := by
      rw [← he]
      exact le_trans (Nat.mul_le_mul_left _
        (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
          (Nat.le_add_left _ _))) (Nat.le_add_left _ _)
    rw [← mul_assoc, ← mul_assoc, Nat.mul_comm] at hh
    exact ((Nat.le_div_iff_mul_le (by decide : 0 < base * base * base)).mpr hh).trans (by decide)
  have hv (j : ℕ) : x j < base :=
    lt_of_le_of_lt ((hu j).trans (Nat.mul_le_mul_right 4095 hm)) (by decide)
  rw [show checkedValue = pack 536801578451271897995524392
    536801577417317572600908590 536801579185048227081962696 262110140420265380183150
    by decide] at he
  exact unpack he (hv 0) (hv 1) (hv 2) (by decide) (by decide) (by decide)

private theorem pack_val (s : Finset ℕ) :
    pack (∑ n ∈ s, Jlo n * weight 0 (150000/n))
      (∑ n ∈ s, Jlo n * weight 1 (150000/n))
      (∑ n ∈ s, Jlo n * weight 2 (150000/n)) (∑ n ∈ s, Jlo n) =
      ∑ n ∈ s, entry n := by
  rw [← sum_pack]
  refine sum_congr rfl fun i _ => ?_
  simp only [entry, dual, pack]
  ring

private theorem wei_val (s : Finset ℕ) (j : ℕ) :
    (∑ n ∈ s, Jlo n * weight j (150000/n)) ≤ (∑ n ∈ s, Jlo n) * 4095 := by
  rw [sum_mul]
  exact sum_le_sum fun k _ => Nat.mul_le_mul_left _ (weight_le _ _)

theorem totals (h : collect 0 150000 = checkedValue) :
    raw 0 = 536801578451271897995524392 ∧
    raw 1 = 536801577417317572600908590 ∧
    raw 2 = 536801579185048227081962696 ∧
    mass = 262110140420265380183150 := by
  refine decode raw mass ?_ ?_
  · rw [collect, zero_add, show Ioc 0 (150000:ℕ) = Icc 1 150000 by
        ext; simp only [mem_Icc, mem_Ioc]; omega] at h
    rw [raw, raw, raw, mass, pack_val, h]
  · intro j
    rw [raw, mass]
    exact wei_val (Icc 1 150000) j

end GBLin.Alias.K11Data

end

/- AliasK11Transform -/
section

/-!
Dual bounds for three positive order sums.
The divisor rearrangement adapts the sum bijection of the companion
module AliasTailKnownDual, applied here to A_sum in the forward direction.
-/

noncomputable section
namespace GBLin.Alias.K11Data
open Finset

private theorem transform (D : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ Icc 1 D, J n * F n) =
      ∑ d ∈ Icc 1 D, A d * ∑ k ∈ Icc 1 (D/d), F (d*k) := by
  calc
    _ = ∑ n ∈ Icc 1 D, ∑ d ∈ n.divisors, A d * F n := by
      exact sum_congr rfl fun n hn => by rw [← A_sum n (mem_Icc.mp hn).1, sum_mul]
    _ = _ := by
      simp only [mul_sum]
      rw [sum_sigma' (σ := fun _ => ℕ), sum_sigma' (σ := fun _ => ℕ)]
      refine sum_bij' (fun x _ => ⟨x.2,x.1/x.2⟩) (fun y _ => ⟨y.1*y.2,y.1⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨n,d⟩ hx
        obtain ⟨hn,hd⟩ := mem_sigma.mp hx
        obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
        have hd₁ := Nat.pos_of_mem_divisors hd
        have hd₂ := Nat.le_of_dvd hn₁ (Nat.mem_divisors.mp hd).1
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd₁,hd₂.trans hn₂⟩,
          mem_Icc.mpr ⟨Nat.div_pos hd₂ hd₁,Nat.div_le_div_right hn₂⟩⟩
      · rintro ⟨d,k⟩ hy
        obtain ⟨hd,hk⟩ := mem_sigma.mp hy
        have hd₁ := (mem_Icc.mp hd).1
        obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
        have hp := Nat.mul_pos hd₁ hk₁
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp, by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd₁).mp hk₂⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hp.ne'⟩⟩
      · rintro ⟨n,d⟩ hx
        simp only [Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1]
      · rintro ⟨d,k⟩ hy
        simp only [Nat.mul_div_cancel_left _ (show 0 < d from (mem_Icc.mp (mem_sigma.mp hy).1).1)]
      · rintro ⟨n,d⟩ hx
        simp only [Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1]

private theorem dual_id {j : ℕ} (hj : j < 3) :
    (∑ d ∈ Icc 1 150000, A d * (vec j (150000/d):ℝ)) =
    (∑ n ∈ Icc 1 150000, J n * (weight j (150000/n):ℝ)) -
      2048 * ∑ n ∈ Icc 1 150000, J n := by
  have hA : (∑ n ∈ Icc 1 150000, J n) =
      ∑ d ∈ Icc 1 150000, A d * ((150000/d:ℕ):ℝ) := by
    have h := transform 150000 (fun _ => 1)
    simpa [sum_const, Nat.card_Icc] using h
  rw [hA, transform 150000 (fun n => (weight j (150000/n):ℝ)), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hw := congrArg (fun z : ℕ => (z:ℝ)) (weight_eq hd hj)
  push_cast at hw
  simp only [← Nat.div_div_eq_div_mul]
  rw [hw]
  ring

def Approx : Prop := ∀ {n : ℕ}, 0 < n → n ≤ 150000 →
    (Jlo n:ℝ)/10^18 ≤ J n ∧ J n ≤ (Jhi n:ℝ)/10^18

theorem apx_sum (hb : Approx) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 4095) :
    ((∑ n ∈ Icc 1 150000, Jlo n * f n : ℕ) : ℝ) ≤
      10^18 * ∑ n ∈ Icc 1 150000, J n * (f n:ℝ) ∧
    10^18 * (∑ n ∈ Icc 1 150000, J n * (f n:ℝ)) ≤
      ((∑ n ∈ Icc 1 150000, Jlo n * f n : ℕ) : ℝ) + 150000 * 4095 := by
  rw [Nat.cast_sum, mul_sum]
  constructor
  · refine sum_le_sum fun i hi => ?_
    have h := (div_le_iff₀ (by norm_num : (0:ℝ) < 10^18)).mp
      (hb (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).1
    rw [Nat.cast_mul, ← mul_assoc, mul_comm (10^18:ℝ)]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  · have htotal : (150000:ℝ) * 4095 = ∑ _i ∈ Icc 1 (150000:ℕ), (4095:ℝ) := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
      norm_num
    rw [htotal, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h := (le_div_iff₀ (by norm_num : (0:ℝ) < 10^18)).mp
      (hb (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).2
    rw [Nat.cast_mul, ← mul_assoc, mul_comm (10^18:ℝ)]
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (f i))
    rw [Jhi, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h'
    exact h'.trans (by gcongr; exact_mod_cast hf i)

theorem bounds (hb : Approx) (h : collect 0 150000 = checkedValue) :
    (∑ n ∈ Icc 1 150000, J n) ≤ 262111 ∧
    (10.87 ≤ ∑ d ∈ Icc 1 150000, A d) ∧
    (∑ d ∈ Icc 1 150000, A d) ≤ 10.88 ∧
    (9.83 ≤ ∑ d ∈ Icc 1 37500, A d) ∧
    (∑ d ∈ Icc 10001 150000, A d / (d:ℝ)) ≤ 0.000078 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := totals h
  rw [raw] at h₀ h₁ h₂
  rw [mass] at h₃
  have hx := apx_sum hb (fun _ => 1) (by intro; decide)
  simp only [Nat.cast_one, mul_one, h₃] at hx
  have hp (j : ℕ) := apx_sum hb (fun n => weight j (150000/n)) (fun _ => weight_le _ _)
  have hp₀ := hp 0
  have hp₁ := hp 1
  have hp₂ := hp 2
  simp only [h₀] at hp₀
  simp only [h₁] at hp₁
  simp only [h₂] at hp₂
  norm_num only [Nat.cast_ofNat] at hx hp₀ hp₁ hp₂
  have he₀ := dual_id (by decide : 0 < 3)
  have he₁ := dual_id (by decide : 1 < 3)
  have he₂ := dual_id (by decide : 2 < 3)
  have g₀ (u : ℕ) : vec 0 u = 1 := rfl
  have g₁ (d : ℕ) (hd : d ∈ Icc 1 150000) :
      vec 1 (150000/d) = if d ≤ 37500 then 1 else 0 := by
    have hh : 4 ≤ 150000/d ↔ 4*d ≤ 150000 := Nat.le_div_iff_mul_le (mem_Icc.mp hd).1
    simp only [vec]
    split_ifs <;> omega
  have gg₁ : (∑ d ∈ Icc 1 150000, A d * (vec 1 (150000/d):ℝ)) =
      ∑ d ∈ Icc 1 37500, A d := by
    rw [← show (Icc 1 150000).filter (fun d : ℕ => d ≤ 37500) = Icc 1 37500 by
          ext d; simp only [mem_Icc, mem_filter]; omega,
        sum_filter]
    exact sum_congr rfl fun d hd => by rw [g₁ d hd]; split_ifs <;> simp
  have gg₂ : 150000 * (∑ d ∈ Icc 10001 150000, A d / (d:ℝ)) ≤
      ∑ d ∈ Icc 1 150000, A d * (vec 2 (150000/d):ℝ) := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show Icc 10001 (150000:ℕ) ⊆ Icc 1 150000 from
        fun _ h' => mem_Icc.mpr ⟨le_trans (by decide) (mem_Icc.mp h').1, (mem_Icc.mp h').2⟩)
      fun d _ _ => mul_nonneg (A_nonneg d) (Nat.cast_nonneg _))
    refine sum_le_sum fun d hd => ?_
    have hd₁ := (mem_Icc.mp hd).1
    have hd₀ : 0 < d := by omega
    have hu : 150000/d < 15 := (Nat.div_lt_iff_lt_mul hd₀).mpr (by omega)
    have ht : (150000:ℝ) ≤ (((150000/d:ℕ):ℝ)+1) * d := by
      exact_mod_cast (Nat.lt_mul_div_succ 150000 hd₀).le.trans_eq (Nat.mul_comm _ _)
    have hd' : (0:ℝ) < d := by exact_mod_cast hd₀
    have hg : vec 2 (150000/d) = 150000/d + 1 := by simp [vec, hu]
    rw [hg, Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_comm (150000:ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hd').mpr ht) (A_nonneg d)
  simp only [g₀, Nat.cast_one, mul_one] at he₀
  rw [gg₁] at he₁
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hx.2]
  · linarith only [he₀,hp₀.1,hx.2]
  · linarith only [he₀,hp₀.2,hx.1]
  · linarith only [he₁,hp₁.1,hx.2]
  · linarith only [gg₂,he₂,hp₂.2,hx.1]

end GBLin.Alias.K11Data

end

end
