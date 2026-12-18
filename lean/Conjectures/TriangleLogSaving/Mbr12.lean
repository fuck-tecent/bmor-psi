import Mathlib
import Conjectures.TriangleLogSaving.Mbt4

/- Five-bit Latin square, paired differences, and the weighted test bound. -/
namespace Mbr12Block
abbrev W := Fin 32

def readWord (n : Nat) (k x : W) : W :=
  ⟨(n >>> (5 * (32 * k.val + x.val))) % 32, Nat.mod_lt _ (by decide)⟩

def step : W → W → W := readWord 0xc6abb47a2ecd2f301c83598b67c1a99082ce2bbfffbb3db426521d7e4a9a62e18c95e23a6241daa096420d3c7fe60a4609ca9f930a557b8d9b7474c7d481c7fd09ee5740b3101cc9eac4ceb5d47d89a58d737e6d8244bb67ace5fe004f3a6a4860369a9acbd41c68e3a405d9ee3693b865dc15278ad623e97ba125e3d62314d1fc34d03b9488e62a2b19eefcb32ed52e7b89f4383ca448832453b97601ff578662daf217ba09bd54f3201471fda2c3bb8f4849533aa901d7e0b8886c97adda271d792be31f6938382a0e61492dadde1a6add8287c62f3e04ffb2622e21a2b90b384d9053dd817d74372b6d983bca7e1e1888c980c83c690ddbefaa64b505d7c735dcf8ad10d27042d13102a77af32e9ace6f08fd2557af3d0044372ae7b262b336ace6e9396918ee485fbfd0080a44b96c97eb168d5cf1d0f176f6c9a90c6a7ba1f9e6b0b5f8079ec35b43d4ebcc5231178b45216df79a105ec4ce04747f8daaa8265cd3cce2856cf59c93d3796f5888d617215e2373e056a7208f0b9d3da8e6051b6cfaa92e07057fe1870f76b31112bf27d8468458f1f520527337a2b42ff1f26aa41686248e9f97f39bbb25eb313e00b153a947a8e4544fecac9b0187a5a292716f6f501f94dadcf130685f4ce2f34a6567ef8379a42c924a2140f02bb4efeb518b5df09a8c2f65690c98719351a7f8071775aa716ba1b27eb8c244025656539a9f86fc1ecdc351351f8c0b7177cc4dbeb50c1ee6ac7c1093de42e4582f048f02f38d50d5efddb98cb06cae849eca34fe50a65cd6c07bb918c8fcd8da1d6544a5d1e441475359dddf3e916247b87346bfda5a99304091dc174af55313d2e907863de28c7c851b6ded019976dff64eb42861259bc8c34fdb00641453957357
def undo : W → W → W := readWord 0x6823e7affab3b6a1f2a5e1247891b939b1818b3ffbb3dc16ca0831e48ad4d74f75cd63e1441a320c385746fd62194b7fcecd44b34c1a3006b4ccbbcd32fc1fed131d7477950da032a97192240d78a7d7aebbd03aee53c14dbe59a879920f788a0c260cd09a8d96bfb541179be36f38835f402cb0a7c5789965a013d9a0e0b01f09dffa96dd5664a0f79aa2e20d21c5506efc4acb2f391f9ed6debb0230a39a5657325e22d3a684009c3e1bbff066a2db5b43ef0caa277ae60b935d68d9c28a064792efd255dd8382a20c24922b46f33682fa830b53b3eef3e36ee87100a44b738959c33efa17ad11e2af59fa9f66a068888699467449f5db6d48241c62dd8be43dff95a3c80b538298e4868171a1cdac153a8e5df6f7ebb184ef728c8cde2d62ea016e50a6ac9c4c85e77dfb3d50008e34a2a50de8466a78cc76d71bbc92ffebf27d8468458f1f520527337a2b42ff1f26aa41686248e9f97f39bbb25eb313e00b153a947a8e4544fecac9b0187a5a292716f6f501f94dadcf130685f4ce2f34a6567ef8379a42c924a2140f02bb4efa1f9e6b0b5f8079ec35b43d4ebcc5231178b45216df79a105ec4ce04747f8daaa8265cd3cce2856cf59c93d3796f5888d617215e2373e056a7208f0b9d3da8e6051b6cfaa92e07057fe1870f76b3111234fe50a65cd6c07bb918c8fcd8da1d6544a5d1e441475359dddf3e916247b87346bfda5a99304091dc174af55313d2e907863de28c7c851b6ded019976dff64eb42861259bc8c34fdb00641453957357eb518b5df09a8c2f65690c98719351a7f8071775aa716ba1b27eb8c244025656539a9f86fc1ecdc351351f8c0b7177cc4dbeb50c1ee6ac7c1093de42e4582f048f02f38d50d5efddb98cb06cae849eca
def key : W → W → W := readWord 0xf34e40f35f5e0cf6776ac81d741522b0eb49ca114f90b07faa7376c1f081d64f8bd8d57d04594e301b3cf71766c27f65aa99036e40ea47aa213147bc03d7cfb1c7d9841f64b6ba313a25aa954708935d2915bf753a31c2e9d18be45e0ce21f68917b5472e7c28de99938acd05572ec3cfc4466526ee2d093b66ea6a2898c80bc0fec388db806bcd4de4ebbc5eb843c5db4565e009a4727eb02a3938f98bd6d367ab9d10feeb46ba3c309315a85fa9b9c819606e4825a219b9dad11f76e7a0a99921e3ec5cb25d80f15f662e08bfb21342620af94de643471fb67ea435a345525e4f6efcf8213607268c84d1da9dc1eae41dfe992c51a995d05b8dca1d02eeea4526c8b9fcc9d7d54e2a4da42f8cfc0e3cdb14bf82c987428982c143efc9563e48b4d574b43c183d931f72f26716b07f9036e89992d3c9b2d1574e010778f9a97dc091b646011668ee9d5a2d3ef9b0f0aa4de5cec2752c8c8db0ba85e1ee87e80bf567687daa1e05950f3a5d0574a1d1b4c3e6924733fb0017fcab31bbf01522f3e67d228e2dd83c729b9013e8dba34aa66cb2bdbc17839d2446efd055d4f38335683c1490da0d944acd0fb87a39f16d6aad1d749bc72666068b09a1eb285ca6db903f4feceaad1cf08103d7a3546ee8b119c34953ce45f285b6ff266420bf90d92e364ba13bf147a7fa62e08313768f3f3a081953e99333638e7472a900575c3648bd95c14f47f74a9a8764d68207306cbdbb27a27f005bbb5150ff8c0674aa80feda57137304bb5f60ca4e2e3eda0c78e0dfe067043d74cd95791f7a1809d2b1d5f25a2a4fa0cc1552fb0335de28d90997d7a26cec6f1c1d47f83824dc93db816b419b8175dec476624aacbfd25986c3602ceabb0514566e69349ee383315fe
def pairing : W → W → W := readWord 0x9e54fac69c76beb27532f5ec301b61133083c1a5abe584dbc573779fc342e5c26a76241a81361d0bd49f8b9e7df133fe25016d85ba00b11adca854cca5f1367ebcdb84bcf903e95e031251d05363b60ab45c9eca1c66b287affbc14e3f4eb71040a6d0c48af7885aaf47d2256bd99f47791394685c061cc5de572affdd42981e634720290b98b31bda2b45c9d6713fc7d258f6d4704c304b5ed8178292f3928e6c7dbe93f75e67a7578c85a4fa60470950a48066cf771e52cac3a4bab7cf64ff0b9065400da0a4e2cf3f6adf5ec74eb8352f98d512b0d440362205d2ee2de2e7f7d7368781938064aa3627aa56371046f657fecf970e36e3ea0fad011b34a95107262046e7f79acbd6c2deed119185143e9d0298126286edcf6f36f375b6a4977d6a83cb8890fe40d82050c1923dacdbecedf02e556f74f658c287485aa31003

def wt (x : W) := ((x.val % 2) + (x.val / 2 % 2) + (x.val / 4 % 2) +
  (x.val / 8 % 2) + (x.val / 16 % 2)) % 2

def toggle (k : W) : W := ⟨(k.val ^^^ 1) % 32, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem certificate : ∀ k x : W,
    undo k (step k x) = x ∧ key x (step k x) = k ∧
    wt (step k x) = (wt x + k.val) % 2 ∧
    (k.val < 16 → pairing (toggle k) (pairing k x) = x ∧
      (x.val : ℤ) - (step k x).val =
        ((pairing k x).val : ℤ) - (step (toggle k) (pairing k x)).val) := by
  decide +kernel

noncomputable def column (k : W) : Equiv.Perm W :=
  Equiv.ofBijective (step k) (Finite.injective_iff_bijective.mp
    (Function.LeftInverse.injective (g := undo k) (fun x => (certificate k x).1)))

noncomputable def row (x : W) : Equiv.Perm W :=
  Equiv.ofBijective (fun k => step k x) (Finite.injective_iff_bijective.mp
    (Function.LeftInverse.injective (g := key x) (fun k => (certificate k x).2.1)))

noncomputable def matchInputs (k : W) (hk : k.val < 16) : Equiv.Perm W :=
  Equiv.ofBijective (pairing k) (Finite.injective_iff_bijective.mp
    (Function.LeftInverse.injective (g := pairing (toggle k))
      (fun x => ((certificate k x).2.2.2 hk).1)))

theorem switch (k : W) (hk : k.val < 16) :
    (∀ x, wt (column k x) ≠ wt (column (toggle k) x)) ∧
    ∀ x, (x.val : ℤ) - (column k x).val =
      ((matchInputs k hk x).val : ℤ) - (column (toggle k) (matchInputs k hk x)).val := by
  refine ⟨?_, fun x => ((certificate k x).2.2.2 hk).2⟩
  intro x
  change wt (step k x) ≠ wt (step (toggle k) x)
  rw [(certificate k x).2.2.1, (certificate (toggle k) x).2.2.1]
  have h : ∀ i : W, (toggle i).val % 2 ≠ i.val % 2 := by decide
  specialize h k
  omega

end Mbr12Block

namespace Mbr12Block

/-- Bound for the union of the Walsh tests, with d = m + 5*n. -/
theorem volume {m n t : ℕ} (hn : 11 ≤ n) (hm : 15*n ≤ m+20) (hu : m ≤ 15*n)
    (ht : t ≤ 2*n) :
    (2:ℝ)^n * (5/4)^(4*n) * (17/16)^(2*m) * 16^t < 2^(m-2) := by
  have h : (2:ℝ) * (5/4)^4 * (17/16)^30 * 16^2 < 2^13 := by norm_num
  calc
    _ ≤ (2:ℝ)^n * (5/4)^(4*n) * (17/16)^(30*n) * 16^(2*n) := by
      gcongr _ * _ ^ ?_ * _ ^ ?_ <;> try norm_num
      omega

    _ = ((2:ℝ) * (5/4)^4 * (17/16)^30 * 16^2)^n := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    _ < ((2:ℝ)^13)^n := by gcongr
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)

end Mbr12Block

namespace Mbr12Block
open Finset

lemma weight_sum (r : ℕ) (q : ℝ) :
    ∑ A : Finset (Fin r), q ^ A.card = (1 + q)^r := by
  have h := prod_one_add (f := fun _ : Fin r => q) univ
  rw [show (univ : Finset (Fin r)).powerset = univ by ext; simp] at h
  simpa only [prod_const, card_univ, Fintype.card_fin] using h.symm

abbrev Test (m n : ℕ) :=
  Finset (Fin n) × Finset (Fin (4*n)) × Finset (Fin m) × Finset (Fin m)

def cost {m n} (p : Test m n) : ℕ :=
  p.2.1.card + 2*p.2.2.1.card + 2*p.2.2.2.card

lemma test_count {m n t : ℕ} (hn : 11 ≤ n) (hm : 15*n ≤ m+20) (hu : m ≤ 15*n)
    (ht : t ≤ 2*n) :
    ((univ.filter fun p : Test m n => cost p ≤ 2*t).card : ℝ) < 2^(m-2) := by
  have hs : ∑ p : Test m n, (1/4:ℝ)^cost p =
      (2:ℝ)^n * (5/4)^(4*n) * (17/16)^(2*m) := by
    simp only [Test, Fintype.sum_prod_type, cost, pow_add, pow_mul,
      ← mul_sum, ← sum_mul, weight_sum, sum_const, card_univ, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul (17/16:ℝ) 2 m, mul_comm 2 m, pow_mul]
    norm_num
    ring
  apply lt_of_le_of_lt _ (volume hn hm hu ht)
  rw [← hs, sum_mul, ← sum_boole]
  apply sum_le_sum
  intro p _
  split
  · rename_i h
    rw [one_div_pow, one_div, ← div_eq_inv_mul, show (16:ℝ) = 4^2 by norm_num, ← pow_mul]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)
  · positivity

end Mbr12Block

/- Choose a linear tail permutation and linear key bits simultaneously. -/
open Finset CubeMix Mbr12Block
open scoped Classical
noncomputable section
namespace MB
variable {m n : ℕ}

abbrev Z (n : ℕ) := X n × X (4*n)
def plus (u v : Z n) : Z n := (add u.1 v.1, add u.2 v.2)
def low (z : Z n) : X n := fun i => z.2 (finProdFinEquiv (0,i))
def valid (z : Z n) := ch univ z.1 = 1 ∧ ch univ (low z) = 1
def nilZ (n : ℕ) : Z n := (fun _ => false, fun _ => false)
lemma vnil : valid (nilZ n) := by simp [valid,nilZ,low,ch,sign]
lemma vp {u v : Z n} (hu : valid u) (hv : valid v) : valid (plus u v) := by
  change ch univ (add u.1 v.1) = 1 ∧ ch univ (add (low u) (low v)) = 1
  rw [ch_add,ch_add,hu.1,hu.2,hv.1,hv.2,one_mul]; exact ⟨rfl,rfl⟩
def χ (I : S n) (J : S (4*n)) (z : Z n) := ch I z.1 * ch J z.2
lemma cp (I : S n) (J : S (4*n)) (u v : Z n) :
    χ I J (plus u v) = χ I J u * χ I J v := by
  simp only [χ,plus,ch_add]; ring
lemma csq (I : S n) (J : S (4*n)) (u : Z n) : χ I J u * χ I J u = 1 := by
  unfold χ
  rw [mul_mul_mul_comm,ch_sq,ch_sq,one_mul]
def Hom (L : X m → Z n) := (∀ y, valid (L y)) ∧ ∀ x y, L (add x y) = plus (L x) (L y)
abbrev Draw (m n : ℕ) := P m × (X m → Z n)
def samples (m n : ℕ) : Finset (Draw m n) := pool m ×ˢ (univ.filter Hom)
lemma smem {r : Draw m n} : r ∈ samples m n ↔ Good r.1 ∧ Hom r.2 := by
  simp [samples,pool_mem]
def corr (r : Draw m n) (p : Test m n) (y : X m) :=
  ch p.2.2.1 y * ch p.2.2.2 (r.1 y) * χ p.1 p.2.1 (r.2 y)
def fail (p : Test m n) := (samples m n).filter fun r => ∀ y, corr r p y = 1
def rankOne (z : Z n) (C : S m) (x : X m) := if mask C x then z else nilZ n
lemma ra (z : Z n) (C : S m) (x y : X m) :
    rankOne z C (add x y) = plus (rankOne z C x) (rankOne z C y) := by
  have e : mask C (add x y) = xor (mask C x) (mask C y) := by
    apply sinj; rw [sgn,maskval,maskval,maskval,ch_add]
  unfold rankOne
  rw [e]
  cases mask C x <;> cases mask C y <;> ext i <;> simp [plus,nilZ,add]
def bump (z : Z n) (a : S m × Draw m n) : Draw m n :=
  (a.2.1, fun y => plus (a.2.2 y) (rankOne z a.1 y))
lemma bump_mem {z : Z n} (hz : valid z) {a : S m × Draw m n} (ha : a.2 ∈ samples m n) :
    bump z a ∈ samples m n := by
  obtain ⟨hf,hL⟩ := smem.mp ha
  refine smem.mpr ⟨hf,fun y => vp (hL.1 y) ?_,?_⟩
  · unfold rankOne; split <;> [exact hz; exact vnil]
  · intro x y
    simp only [bump,hL.2,ra]
    ext i <;> simp [plus,add,Bool.xor_left_comm,Bool.xor_comm]
lemma bump_corr {p : Test m n} {z : Z n} (hz : χ p.1 p.2.1 z = -1)
    (a : S m × Draw m n) (ha : a.2 ∈ fail p) (y : X m) :
    corr (bump z a) p y = ch a.1 y := by
  have h := (mem_filter.mp ha).2 y
  unfold corr at *
  simp only [bump,cp,← mul_assoc,h,one_mul]
  rw [← maskval]
  unfold rankOne
  cases mask a.1 y <;> simp [hz,sign]
  simp [χ,nilZ,ch,sign]
lemma fail_bound {p : Test m n} (hm : p.2.2.1.card < m)
    (hp : 0 < p.2.2.1.card + p.2.2.2.card ∨ ∃ z, valid z ∧ χ p.1 p.2.1 z ≠ 1) :
    2^(m-2) * (fail p).card ≤ (samples m n).card := by
  by_cases h : ∃ z, valid z ∧ χ p.1 p.2.1 z ≠ 1
  · obtain ⟨z,hz,he⟩ := h
    have hn : χ p.1 p.2.1 z = -1 := by
      have e := csq p.1 p.2.1 z
      exact (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
        (show (χ p.1 p.2.1 z - 1)*(χ p.1 p.2.1 z + 1) = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr he)))
    have le : 2^(m-2) ≤ (univ : Finset (S m)).card := by
      simp [S]; exact Nat.pow_le_pow_right (by decide) (by omega)
    refine le_trans (Nat.mul_le_mul_right _ le) ?_
    rw [← card_product]
    apply card_le_card_of_injOn (bump z)
    · exact fun a ha => bump_mem hz (mem_filter.mp (mem_product.mp ha).2).1
    intro a ha b hb e
    have hc : a.1 = b.1 := by
      apply ch_ext
      intro y
      rw [← bump_corr hn a (mem_product.mp ha).2,← bump_corr hn b (mem_product.mp hb).2,e]
    have ef := congrArg Prod.fst e
    have el := congrArg Prod.snd e
    simp only [bump,hc] at el
    refine Prod.ext hc (Prod.ext ef ?_)
    funext y
    have hy := congrFun el y
    have cancel (u v w : Z n) (e : plus u w = plus v w) : u = v := by
      have h := congrArg (fun a => plus a w) e
      simp [plus,add,funext_iff] at h
      exact Prod.ext (funext h.1) (funext h.2)
    exact cancel _ _ _ hy
  · push Not at h
    have hs : fail p ⊆ bad p.2.2.1 p.2.2.2 ×ˢ (univ.filter Hom) := by
      intro r hr
      obtain ⟨hr,he⟩ := mem_filter.mp hr
      obtain ⟨hf,hL⟩ := smem.mp hr
      refine mem_product.mpr ⟨bad_mem.mpr ⟨hf,fun y => ?_⟩,mem_filter.mpr ⟨mem_univ _,hL⟩⟩
      specialize he y
      unfold corr at he
      rw [h _ (hL.1 y),mul_one] at he
      have e := congrArg (· * ch p.2.2.2 (r.1 y)) he
      rwa [mul_assoc,ch_sq,mul_one,one_mul] at e
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card hs)) ?_
    rw [card_product,← mul_assoc,samples,card_product]
    exact Nat.mul_le_mul_right _ (badbound hm (hp.resolve_right (by simpa using h)))


def Works (t : ℕ) (r : Draw m n) := Good r.1 ∧ Hom r.2 ∧
  ∀ p : Test m n, cost p ≤ 2*t →
    (0 < p.2.2.1.card + p.2.2.2.card ∨ ∃ z, valid z ∧ χ p.1 p.2.1 z ≠ 1) →
    ∑ y, corr r p y = 0

lemma exists_draw {t : ℕ} (hn : 11 ≤ n) (hm : 15*n ≤ m+20) (hu : m ≤ 15*n)
    (ht : t ≤ 2*n) : ∃ r : Draw m n, Works t r := by
  let Q := (univ.filter fun p : Test m n => cost p ≤ 2*t).filter fun p =>
    0 < p.2.2.1.card + p.2.2.2.card ∨ ∃ z, valid z ∧ χ p.1 p.2.1 z ≠ 1
  have hq : Q.card < 2^(m-2) := by
    have h : (univ.filter fun p : Test m n => cost p ≤ 2*t).card < 2^(m-2) := by
      exact_mod_cast test_count hn hm hu ht
    exact lt_of_le_of_lt (card_filter_le _ _) h
  have hs : 0 < (samples m n).card := by
    refine card_pos.mpr ⟨(Equiv.refl _,fun _ => nilZ n), smem.mpr ⟨⟨fun _ _ => rfl,fun _ => rfl⟩,fun _ => vnil,?_⟩⟩
    intro x y; ext i <;> simp [nilZ,plus,add]
  have hcard : (Q.biUnion fail).card < (samples m n).card := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(m-2))
    calc
      _ ≤ 2^(m-2) * (∑ p ∈ Q, (fail p).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _p ∈ Q, (samples m n).card := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp,hp'⟩ := mem_filter.mp hp
        have e := (mem_filter.mp hp).2
        unfold cost at e
        exact fail_bound (by omega) hp'
      _ = Q.card*(samples m n).card := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right hq hs
  obtain ⟨r,hr,hout⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hf,hL⟩ := smem.mp hr
  refine ⟨r,hf,hL,fun p hc hp => ?_⟩
  have he : ¬ ∀ y, corr r p y = 1 := fun e =>
    hout (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,hp⟩,
      mem_filter.mpr ⟨hr,e⟩⟩)
  obtain ⟨u,hu⟩ := not_forall.mp he
  have e (y : X m) : corr r p (flip u y) = corr r p u * corr r p y := by
    change corr r p (add u y) = _
    simp only [corr,hf.1,hL.2,ch_add,cp]; ring
  have a := Equiv.sum_comp (flip u) (corr r p)
  simp_rw [e,← mul_sum] at a
  exact (mul_eq_zero.mp (show (corr r p u - 1) * ∑ y, corr r p y = 0 by
    rw [sub_mul,one_mul,a,sub_self])).resolve_left (sub_ne_zero.mpr hu)

end MB
end

/- Walsh expansion on the observed key bits. -/
open Finset CubeMix Mbr12Block
open scoped Classical
noncomputable section
namespace MB
variable {m n : ℕ}

def seeds (n : ℕ) : Finset (Z n) := univ.filter valid
lemma seedmem {z : Z n} : z ∈ seeds n ↔ valid z := by simp [seeds]
lemma shift_sum (v : Z n) (hv : valid v) (H : Z n → ℝ) :
    ∑ z ∈ seeds n, H (plus z v) = ∑ z ∈ seeds n, H z := by
  have e (z : Z n) : plus (plus z v) v = z := by ext i <;> simp [plus,add]
  have h (z) (hz : z ∈ seeds n) := seedmem.mpr (vp (seedmem.mp hz) hv)
  exact sum_nbij' (fun z => plus z v) (fun z => plus z v) h h
    (fun z _ => e z) (fun z _ => e z) (fun _ _ => rfl)

def ker (J : S (4*n)) (z u : Z n) :=
  ∑ p ∈ (univ : S n).powerset ×ˢ J.powerset, χ p.1 p.2 z * χ p.1 p.2 u

lemma ke (J : S (4*n)) (z u : Z n) :
    ker J z u = (if ∀ i ∈ (univ : S n), u.1 i = z.1 i then (2:ℝ)^n else 0) *
      (if ∀ j ∈ J, u.2 j = z.2 j then (2:ℝ)^J.card else 0) := by
  unfold ker
  rw [sum_product]
  simp only [χ,mul_mul_mul_comm (ch _ z.1) (ch _ z.2) (ch _ u.1) (ch _ u.2)]
  rw [← sum_mul_sum,expansion,expansion,card_univ,Fintype.card_fin]

lemma avg {t : ℕ} {r : Draw m n} (hr : Works t r) (A B : S m) (J : S (4*n))
    (hc : J.card + 2*A.card + 2*B.card ≤ 2*t) (H : Z n → ℝ)
    (hH : ∀ z u, valid z → valid u → u.1 = z.1 → (∀ j ∈ J, u.2 j = z.2 j) → H u = H z)
    (hz : ∑ z ∈ seeds n, H z = 0) :
    ∑ y, ch A y * ch B (r.1 y) * H (r.2 y) = 0 := by
  let C := ∑ z ∈ seeds n, ker J z (nilZ n)
  have pos : 0 < C := by
    refine sum_pos' (fun z _ => ?_) ⟨nilZ n,seedmem.mpr vnil,?_⟩
    · rw [ke]; split_ifs <;> positivity
    · simp [ke,nilZ]
  have hker (u : Z n) (hu : valid u) :
      ∑ z ∈ seeds n, ker J z u * H z = C * H u := by
    unfold C
    rw [← shift_sum u hu (fun z => ker J z (nilZ n)),sum_mul]
    apply sum_congr rfl
    intro z hz
    have e : ker J (plus z u) (nilZ n) = ker J z u := by
      apply sum_congr rfl
      intro p _
      rw [cp]
      simp [χ,nilZ,ch,sign]
    rw [e,ke]
    split_ifs with h1 h2
    · rw [hH z u (seedmem.mp hz) hu (funext fun i => h1 i (mem_univ _)) h2]
    all_goals simp
  apply (mul_eq_zero.mp (show C * (∑ y, ch A y * ch B (r.1 y) * H (r.2 y)) = 0 from ?_)).resolve_left pos.ne'
  rw [mul_sum]
  simp_rw [mul_left_comm C,← hker _ (hr.2.1.1 _),mul_sum]
  rw [sum_comm]
  simp_rw [ker,sum_mul,mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (X m))) (t := (univ : S n).powerset ×ˢ J.powerset)]
  rw [sum_comm]
  apply sum_eq_zero
  intro p hp
  have hp' := card_le_card (mem_powerset.mp (mem_product.mp hp).2)
  let q : Test m n := (p.1,p.2,A,B)
  have eqn (z : Z n) (y : X m) :
      ch A y * ch B (r.1 y) * (χ p.1 p.2 z * χ p.1 p.2 (r.2 y) * H z) =
        χ p.1 p.2 z * H z * corr r q y := by simp only [q,corr]; ring
  simp_rw [eqn,← mul_sum univ (corr r q)]
  by_cases h : ∃ z, valid z ∧ χ p.1 p.2 z ≠ 1
  · have hq := hr.2.2 q (by simp only [q,cost]; omega) (Or.inr h)
    simp [hq]
  push Not at h
  rw [← sum_mul]
  have h0 : ∑ z ∈ seeds n, χ p.1 p.2 z * H z = 0 := by
    refine Eq.trans (sum_congr rfl (fun z hz' => ?_)) hz
    rw [h z (seedmem.mp hz'),one_mul]
  rw [h0,zero_mul]

end MB
end

/- Binary encoding and the parity of the key schedule. -/
open Finset CubeMix Mbr12Block
open scoped Classical
noncomputable section
namespace MB
variable {m n : ℕ}

def bits (x : W) : X 5 := fun i => decide ((x.val / 2^i.val) % 2 = 1)
def pack (v : X 5) : ℕ := ∑ i, if v i then 2^i.val else 0
lemma pack_bits (x : W) : pack (bits x) = x.val := by
  unfold pack
  simp only [Fin.sum_univ_succ]
  revert x
  decide +kernel
def word : W ≃ X 5 := Equiv.ofBijective bits
  ((Fintype.bijective_iff_injective_and_card bits).mpr
    ⟨fun x y e => Fin.ext (by rw [← pack_bits,← pack_bits,e]),by simp [W,X]⟩)
lemma wbit (k : W) : word k 4 = false ↔ k.val < 16 := by
  change bits k 4 = false ↔ _
  revert k; decide
lemma wtoggle (k : W) : word (toggle k) = add (word k) (unit 0) := by
  change bits (toggle k) = add (bits k) (unit 0)
  funext i
  revert k i
  decide +kernel
lemma wpar (k x : W) : ch univ (word (step k x)) = ch univ (word x) * sign (word k 0) := by
  have h (u : W) : parity (word u) = wt u := by
    change parity (bits u) = _
    unfold parity
    rw [show (univ.filter fun i => bits u i = true).card = ∑ i, if bits u i then (1:ℕ) else 0 by simp]
    simp only [Fin.sum_univ_succ]
    revert u
    decide +kernel
  rw [chpar,chpar,h,h,(certificate k x).2.2.1]
  have e : word k 0 = decide (k.val % 2 = 1) := by simp [word,bits]
  rw [e,Nat.add_mod]
  have hx : wt x < 2 := Nat.mod_lt _ (by decide)
  have hk : k.val % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases wt x <;> interval_cases k.val % 2 <;> norm_num [sign]

def ix (i : Fin n) (j : Fin 4) : Fin (4*n) := finProdFinEquiv (j,i)
def raw (z : Z n) (i : Fin n) : X 5 :=
  Fin.snoc (α := fun _ => Bool) (fun j => z.2 (ix i j)) (z.1 i)
lemma r4 (z : Z n) (i : Fin n) : raw z i 4 = z.1 i := by
  exact Fin.snoc_last _ _
lemma rj (z : Z n) (i : Fin n) (j : Fin 4) : raw z i j.castSucc = z.2 (ix i j) := by
  simp [raw]
lemma rp (z u : Z n) (i : Fin n) : raw (plus z u) i = add (raw z i) (raw u i) := by
  funext j
  cases j using Fin.lastCases with
  | last => change raw _ _ 4 = add (raw z i) (raw u i) 4; simp only [add,r4,plus]
  | cast j => simp only [rj,plus,add]
def delta (i k : Fin n) (v : X 5) : Z n :=
  (fun l => (decide (l=i) ^^ decide (l=k)) && v 4,
   fun a => (decide ((finProdFinEquiv.symm a).2=i) ^^ decide ((finProdFinEquiv.symm a).2=k)) &&
     v (finProdFinEquiv.symm a).1.castSucc)
lemma rd (i k l : Fin n) (v : X 5) :
    raw (delta i k v) l = adjust v (decide (l=i) ^^ decide (l=k)) := by
  funext j
  cases j using Fin.lastCases with
  | last => change raw _ _ 4 = _; rw [r4]; rfl
  | cast j => simp only [rj,delta,ix,adjust,Equiv.symm_apply_apply]
lemma dv (i k : Fin n) (v : X 5) : valid (delta i k v) := by
  have e (j : Fin 5) : ch univ (fun l => raw (delta i k v) l j) = 1 := by
    have eq : (fun l => raw (delta i k v) l j) = adjust (add (unit i) (unit k)) (v j) := by
      funext l; simp [rd,adjust,add,unit,Bool.and_comm]
    rw [eq,adj,ch_add,ch_unit,ch_unit]; simp
  constructor
  · simpa only [r4] using e 4
  · have h := e (Fin.castSucc (0 : Fin 4))
    simp only [rj] at h
    exact h


variable [NeZero n]
def high (a : X n) (i : Fin n) := !(a i ^^ unit 0 i)
def pick (a : X n) : Fin n := if h : ∃ i, high a i = false then h.choose else 0
lemma picked (z : Z n) (hz : valid z) : high z.1 (pick z.1) = false := by
  have e : ∃ i, high z.1 i = false := by
    by_contra! h
    have he : z.1 = unit 0 := by
      funext i
      specialize h i
      unfold high at h
      simpa using h
    have := hz.1
    rw [he,ch_unit,ite_eq_left (mem_univ _)] at this
    norm_num at this
  rw [pick,dite_eq_left e]
  exact e.choose_spec
def pad (i : Fin n) : X 5 := adjust (unit 4) (!(unit 0 i))
def base (z : Z n) (i : Fin n) : W := word.symm (add (raw z i) (pad i))
def label (b : Bool) (z : Z n) (i : Fin n) :=
  if b = true ∧ i = pick z.1 then toggle (base z i) else base z i
lemma active (z : Z n) (hz : valid z) : (base z (pick z.1)).val < 16 := by
  rw [← wbit,base,Equiv.apply_symm_apply]
  have e := picked z hz
  simp only [add,r4,pad,adjust,unit,decide_true,Bool.and_true]
  simpa [high,unit] using e
lemma labelpar (b : Bool) (z : Z n) (hz : valid z) :
    ∏ i, sign (word (label b z i) 0) = sign b := by
  have he (i : Fin n) : sign (word (label b z i) 0) =
      sign (low z i) * (if pick z.1 = i then sign b else 1) := by
    have e : word (base z i) 0 = low z i := by
      rw [base,Equiv.apply_symm_apply]
      change (raw z i (Fin.castSucc (0 : Fin 4)) ^^ pad i 0) = _
      rw [rj]
      simp [pad,adjust,unit,low,ix]
    by_cases h : i = pick z.1
    · subst i; cases b <;> simp [label,wtoggle,add,e,unit,sign]; split <;> simp_all
    · simp [label,h,Ne.symm h,e]
  simp_rw [he]
  rw [prod_mul_distrib,prod_ite_eq,ite_eq_left (mem_univ _)]
  change ch univ (low z) * sign b = _
  rw [hz.2,one_mul]

end MB
end

/- An unobserved block absorbs the compensating bit flip. -/
open Finset CubeMix Mbr12Block
open scoped Classical
noncomputable section
namespace MB
variable {m n : ℕ}

variable [NeZero n]
def twistZ (k : Fin n) (z : Z n) := plus z (delta (pick z.1) k (unit 0))
lemma twistF (k : Fin n) (z : Z n) : (twistZ k z).1 = z.1 := by
  funext l; simp [twistZ,plus,delta,unit,add]
lemma twist2 (k : Fin n) (z : Z n) : twistZ k (twistZ k z) = z := by
  unfold twistZ at *
  rw [show (plus z (delta (pick z.1) k (unit 0))).1 = z.1 from twistF k z]
  ext l <;> simp [plus,add]
lemma twistLabel (k i : Fin n) (hi : i ≠ k) (z : Z n) :
    base (twistZ k z) i = label true z i := by
  apply word.injective
  unfold label
  split_ifs with h
  · rw [wtoggle]
    simp only [base,twistZ,Equiv.apply_symm_apply,rp,rd,h.2,decide_true]
    funext j
    have hk := h.2 ▸ hi
    simp [adjust,add,hk,bne_comm]
  · have hn : i ≠ pick z.1 := fun e => h ⟨rfl,e⟩
    simp only [base,twistZ,Equiv.apply_symm_apply,rp,rd]
    funext j; simp [adjust,add,hi,hn]

lemma average_zero (b : Bool) (k i : Fin n) (hi : i ≠ k)
    (F : Fin n → W → ℝ) (hk : ∀ x, F k x = F k 0)
    (h0 : ∑ w, F i w = 0) :
    ∑ z ∈ seeds n, ∏ l, F l (label b z l) = 0 := by
  let G (z : Z n) := ∏ l, F l (base z l)
  have eq : ∑ z ∈ seeds n, ∏ l, F l (label b z l) = ∑ z ∈ seeds n, G z := by
    cases b
    · simp [label,G]
    have ht (z) (hz : z ∈ seeds n) := seedmem.mpr (vp (seedmem.mp hz) (dv (pick z.1) k (unit 0)))
    refine sum_nbij' (twistZ k) (twistZ k) ht ht (fun z _ => twist2 k z) (fun z _ => twist2 k z) ?_
    intro z _
    apply prod_congr rfl
    intro l _
    by_cases h : l = k
    · subst l; rw [hk,hk (base _ _)]
    rw [twistLabel k l h]
  rw [eq]
  have hz (z : Z n) : ∑ v : X 5, G (plus z (delta i k v)) = 0 := by
    let E : X 5 ≃ W := (flip (add (raw z i) (pad i))).trans word.symm
    have he (v) : base (plus z (delta i k v)) i = E v := by
      change word.symm _ = word.symm (add (add (raw z i) (pad i)) v)
      rw [rp,rd]; congr 1
      funext j; simp [adjust,hi,add]; cases v j <;> cases pad i j <;> simp
    have e (v : X 5) : G (plus z (delta i k v)) =
        F i (E v) * ∏ l ∈ univ.erase i, F l (base z l) := by
      unfold G
      rw [← mul_prod_erase _ _ (mem_univ i),he]
      congr 1
      apply prod_congr rfl
      intro l hl
      have hn := (mem_erase.mp hl).1
      by_cases h : l = k
      · subst l; rw [hk,hk (base z k)]
      have a : raw (plus z (delta i k v)) l = raw z l := by
        rw [rp,rd]; funext j; simp [add,adjust,hn,h]
      unfold base; rw [a]
    simp_rw [e,← sum_mul,E.sum_comp (F i),h0,zero_mul]
  have a : ∑ v : X 5, ∑ z ∈ seeds n, G (plus z (delta i k v)) = 0 := by
    rw [sum_comm]; exact sum_eq_zero fun z _ => hz z
  simp_rw [fun v => shift_sum _ (dv i k v) G,sum_const,nsmul_eq_mul] at a
  exact (mul_eq_zero.mp a).resolve_left (by positivity)

end MB
end

/- Local correlations and the decomposition into consecutive binary blocks. -/
open Finset CubeMix Mbr12Block
open scoped Classical
noncomputable section
namespace MB
variable {m n : ℕ}

def F (A B : S 5) (k : W) := ∑ x : W, ch A (word x) * ch B (word (step k x))
lemma zch {B : S 5} (hb : B.Nonempty) : ∑ x : W, ch B (word x) = 0 := by
  obtain ⟨i,hi⟩ := hb
  rw [word.sum_comp]
  have he := Equiv.sum_comp (flip (unit i)) (ch B)
  change ∑ x, ch B (add (unit i) x) = _ at he
  simp_rw [ch_add,ch_unit,ite_eq_left hi,neg_one_mul,sum_neg_distrib] at he
  linarith
lemma Fsum (A B : S 5) (hb : B.Nonempty) : ∑ k, F A B k = 0 := by
  unfold F; rw [sum_comm]; apply sum_eq_zero
  intro x _
  rw [← mul_sum]
  change _ * (∑ k, (fun w => ch B (word w)) (row x k)) = _
  rw [Equiv.sum_comp (row x) (fun w => ch B (word w)),zch hb,mul_zero]
lemma Fleft (A : S 5) (k : W) (ha : A.Nonempty) : F A ∅ k = 0 := by
  simpa [F,ch] using zch ha
lemma Fright (B : S 5) (k : W) (hb : B.Nonempty) : F ∅ B k = 0 := by
  unfold F
  simp only [show ∀ x : X 5, ch ∅ x = 1 by simp [ch],one_mul]
  change ∑ x, (fun w => ch B (word w)) (column k x) = _
  rw [Equiv.sum_comp (column k) (fun w => ch B (word w)),zch hb]

variable [NeZero n]
def watch (D : S n) : S (4*n) := ((univ : S 4) ×ˢ D).map finProdFinEquiv.toEmbedding
lemma lab_eq {D : S n} {z u : Z n} (h : u.1 = z.1)
    (e : ∀ j ∈ watch D, u.2 j = z.2 j) (b : Bool) {i} (hi : i ∈ D) :
    label b u i = label b z i := by
  have hr : raw u i = raw z i := by
    funext j
    cases j using Fin.lastCases with
    | last => change raw _ _ 4 = raw _ _ 4; rw [r4,r4,h]
    | cast j =>
      rw [rj,rj]
      exact e _ (mem_map.mpr ⟨(j,i),mem_product.mpr ⟨mem_univ _,hi⟩,rfl⟩)
  simp only [label,base,hr,h]


lemma mixed {t : ℕ} {r : Draw m n} (hr : Works t r) (ht : t < 2*n)
    (b : Bool) (A B : S m) (I J : Fin n → S 5)
    (h : 0 < A.card+B.card + ∑ i, ((I i).card+(J i).card))
    (hc : A.card+B.card + ∑ i, ((I i).card+(J i).card) ≤ t) :
    ∑ y, ch A y * ch B (r.1 y) * ∏ i, F (I i) (J i) (label b (r.2 y) i) = 0 := by
  by_cases he : ∀ i, (I i).Nonempty ↔ (J i).Nonempty
  · let D := univ.filter fun i => (J i).Nonempty
    have mem (i) : i ∈ D ↔ (J i).Nonempty := by simp [D]
    have bd : 2*D.card ≤ ∑ i, ((I i).card+(J i).card) := by
      rw [mul_comm,← smul_eq_mul,← sum_const]
      refine le_trans (sum_le_sum (s := D) (g := fun i => (I i).card+(J i).card) ?_)
        (sum_le_sum_of_subset (subset_univ _))
      intro i hi
      have hj := (mem i).mp hi
      exact Nat.add_le_add (card_pos.mpr ((he i).mpr hj)) (card_pos.mpr hj)
    have ez (i) (hi : i ∉ D) : I i = ∅ ∧ J i = ∅ := by
      have hj := mt (mem i).mpr hi
      exact ⟨not_nonempty_iff_eq_empty.mp (mt (he i).mp hj),not_nonempty_iff_eq_empty.mp hj⟩
    by_cases hd : D.Nonempty
    · obtain ⟨i,hi⟩ := hd
      obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
        (show D.card < (univ : S n).card by rw [card_univ,Fintype.card_fin]; omega)
      apply avg hr A B (watch D) _ (fun z => ∏ i, F (I i) (J i) (label b z i))
      · intro z u _ _ hu e
        apply prod_congr rfl
        intro l _
        by_cases hl : l ∈ D
        · rw [lab_eq hu e b hl]
        · simp [(ez l hl).1,(ez l hl).2,F,ch]
      · exact average_zero b k i (by rintro rfl; contradiction) (fun l => F (I l) (J l))
          (by simp [(ez k hk).1,(ez k hk).2,F,ch]) (Fsum _ _ ((mem i).mp hi))
      · simp only [watch,card_map,card_product,card_univ,Fintype.card_fin]; omega
    · have e (i) := ez i (fun hi => hd ⟨i,hi⟩)
      simp only [fun i => (e i).1,fun i => (e i).2,card_empty,sum_const_zero,add_zero] at h hc ⊢
      have hz := hr.2.2 (∅,∅,A,B) (by simp only [cost,card_empty]; omega) (Or.inl h)
      change ∑ y, ch A y * ch B (r.1 y) * (ch ∅ (r.2 y).1 * ch ∅ (r.2 y).2) = 0 at hz
      simp [ch] at hz
      have ef (k) : F ∅ ∅ k = 32 := by simp [F,ch,W]
      simp_rw [ef]; rw [← sum_mul]; simp [ch,hz]
  · push Not at he
    obtain ⟨i,hi⟩ := he
    apply sum_eq_zero
    intro y _
    rw [prod_eq_zero (mem_univ i) _,mul_zero]
    rcases hi with ⟨e,hj⟩|⟨e,hj⟩
    · rw [hj]; exact Fleft _ _ e
    rw [e]; exact Fright _ _ hj


end MB
end
open Finset CubeMix Mbr12Block
open scoped Classical
noncomputable section
namespace MB
variable {m n : ℕ}

abbrev Space (n m : ℕ) := X m × (Fin n → W)
def idx (n m : ℕ) : ((Fin n × Fin 5) ⊕ Fin m) ≃ Fin (n*5+m) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
def join (p : Space n m) : X (n*5+m) :=
  fun i => Sum.elim (fun a => word (p.2 a.1) a.2) p.1 ((idx n m).symm i)
lemma leftBit (p : Space n m) (i : Fin n) (j : Fin 5) :
    join p (idx n m (.inl (i,j))) = word (p.2 i) j := by simp only [join,Equiv.symm_apply_apply,Sum.elim_inl]
lemma rightBit (p : Space n m) (i : Fin m) :
    join p (idx n m (.inr i)) = p.1 i := by simp only [join,Equiv.symm_apply_apply,Sum.elim_inr]
def coords (n m : ℕ) : Space n m ≃ X (n*5+m) where
  toFun := join
  invFun x := (fun i => x (idx n m (.inr i)),fun i => word.symm fun j => x (idx n m (.inl (i,j))))
  left_inv p := by simp only [rightBit,leftBit,Equiv.symm_apply_apply]
  right_inv x := by
    funext i
    obtain ⟨a,rfl⟩ := (idx n m).surjective i
    rcases a with ⟨i,j⟩|i
    · rw [leftBit]; simp
    rw [rightBit]

def Iset (A : S (n*5+m)) (i : Fin n) : S 5 := univ.filter fun j => idx n m (.inl (i,j)) ∈ A
def Tset (n m : ℕ) (A : S (n*5+m)) : S m := univ.filter fun j => idx n m (.inr j) ∈ A
lemma size (n m : ℕ) (A : S (n*5+m)) :
    A.card = (Tset n m A).card + ∑ i : Fin n, (Iset A i).card := by
  have h := Equiv.sum_comp (idx n m) (fun j => if j ∈ A then (1:ℕ) else 0)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at h
  simp only [← sum_filter,sum_const,smul_eq_mul,mul_one] at h
  simpa [Tset,Iset,add_comm] using h.symm
lemma cj (A : S (n*5+m)) (p : Space n m) :
    ch A (join p) = ch (Tset n m A) p.1 * ∏ i : Fin n, ch (Iset A i) (word (p.2 i)) := by
  have h := Equiv.prod_comp (idx n m) (fun j => if j ∈ A then sign (join p j) else 1)
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type] at h
  simp only [leftBit,rightBit,← prod_filter] at h
  simpa [ch,Tset,Iset,mul_comm] using h.symm
lemma cju (p : Space n m) :
    ch univ (join p) = ch univ p.1 * ∏ i : Fin n, ch univ (word (p.2 i)) := by
  simp [cj,Tset,Iset]

def value {d : ℕ} (x : X d) := ∑ i : Fin d, if x i = true then (2:ℕ)^i.val else 0
lemma vj (p : Space n m) :
    value (join p) = (∑ i, (p.2 i).val * 2^(5*i.val)) + value p.1 * 2^(n*5) := by
  unfold value
  rw [← Equiv.sum_comp (idx n m),Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← pack_bits,pack,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [leftBit]
    change (if bits (p.2 i) j then 2^(j.val + 5*i.val) else 0) = _
    rw [pow_add,ite_mul,zero_mul]
  · rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [rightBit]
    change (if p.1 i then 2^(n*5+i.val) else 0) = _
    rw [Nat.add_comm,pow_add,ite_mul,zero_mul]

end MB
end

/- The global permutations and the difference-preserving input bijection. -/
open Finset CubeMix Mbr12Block
open scoped Classical
noncomputable section
namespace MB
variable {m n : ℕ}


def liftP (T : P m) (C : X m → Fin n → Equiv.Perm W) : Equiv.Perm (X (n*5+m)) :=
  let f : Space n m → Space n m := fun p => (T p.1, fun i => C p.1 i (p.2 i))
  let E : Equiv.Perm (Space n m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    rintro ⟨y,x⟩ ⟨v,u⟩ e
    have hy : y = v := T.injective (congrArg Prod.fst e)
    subst v
    exact Prod.ext rfl (funext fun i => (C y i).injective (congrFun (congrArg Prod.snd e) i))))
  ((coords n m).symm.trans E).trans (coords n m)
lemma lift_join (T : P m) (C : X m → Fin n → Equiv.Perm W) (p : Space n m) :
    liftP T C (join p) = join (T p.1,fun i => C p.1 i (p.2 i)) := by
  change liftP T C (coords n m p) = _
  simp only [liftP,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

variable [NeZero n]
def graph (r : Draw m n) (b : Bool) := liftP r.1 (fun y i => column (label b (r.2 y) i))
lemma gj (r : Draw m n) (b : Bool) (p : Space n m) :
    graph r b (join p) = join (r.1 p.1,fun i => step (label b (r.2 p.1) i) (p.2 i)) := by
  unfold graph; rw [lift_join]; rfl

lemma gp {t : ℕ} {r : Draw m n} (hr : Works t r) (b : Bool) (x : X (n*5+m)) :
    ch univ (graph r b x) = ch univ x * sign b := by
  obtain ⟨p,rfl⟩ := (coords n m).surjective x
  change ch univ (graph r b (join p)) = ch univ (join p) * sign b
  rw [gj,cju,cju]
  simp only [wpar,prod_mul_distrib,hr.1.2,labelpar b _ (hr.2.1.1 _),mul_assoc]

lemma gv {t : ℕ} {r : Draw m n} (hr : Works t r) (ht : t < 2*n)
    (b : Bool) (A B : S (n*5+m)) (hp : 0 < A.card+B.card) (hc : A.card+B.card ≤ t) :
    ∑ x, ch A x * ch B (graph r b x) = 0 := by
  have e : A.card+B.card = (Tset n m A).card + (Tset n m B).card +
      ∑ i : Fin n, ((Iset A i).card+(Iset B i).card) := by
    rw [size n m A,size n m B,sum_add_distrib]; omega
  rw [e] at hp hc
  rw [← Equiv.sum_comp (coords n m),Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl ?_) (mixed hr ht b _ _ _ _ hp hc)
  intro y _
  change (∑ x : Fin n → W, ch A (join (y,x)) * ch B (graph r b (join (y,x)))) = _
  simp only [gj,cj]
  rw [show (∏ i : Fin n, F (Iset A i) (Iset B i) (label b (r.2 y) i)) =
    ∑ x : Fin n → W, ∏ i, ch (Iset A i) (word (x i)) *
      ch (Iset B i) (word (step (label b (r.2 y) i) (x i))) by
       unfold F; rw [Fintype.prod_sum]]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,mul_mul_mul_comm]

def D (f : P m) (k : ℤ) := (univ.filter fun x => (value x : ℤ) - value (f x) = k).card

lemma gd {t : ℕ} {r : Draw m n} (hr : Works t r) (k : ℤ) :
    D (graph r false) k = D (graph r true) k := by
  let R (y : X m) (i : Fin n) := if i = pick (r.2 y).1 then
    matchInputs _ (active (r.2 y) (hr.2.1.1 y)) else Equiv.refl W
  let E := liftP (Equiv.refl (X m)) R
  have hd (y : X m) (i : Fin n) (x : W) :
      (x.val : ℤ) - (step (label false (r.2 y) i) x).val =
        ((R y i x).val : ℤ) - (step (label true (r.2 y) i) (R y i x)).val := by
    by_cases e : i = pick (r.2 y).1
    · subst i
      simpa only [R,label,ite_true,ite_false,and_true,Bool.false_eq_true,column,Equiv.ofBijective_apply]
        using (switch _ (active (r.2 y) (hr.2.1.1 y))).2 x
    simp [R,label,e]
  have eq (x : X (n*5+m)) : (value x : ℤ) - value (graph r false x) =
      (value (E x) : ℤ) - value (graph r true (E x)) := by
    obtain ⟨p,rfl⟩ := (coords n m).surjective x
    change (value (join p) : ℤ) - value (graph r false (join p)) =
      (value (liftP _ R (join p)) : ℤ) - value (graph r true (liftP _ R (join p)))
    rw [lift_join,gj,gj,vj,vj,vj,vj]
    simp only [Equiv.refl_apply,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,add_sub_add_comm,
      ← sum_sub_distrib,← sub_mul,hd]
  unfold D
  apply card_equiv E
  intro x; simp only [mem_filter,mem_univ,true_and,eq x]

end MB
end

/- Recover the exact cylinder counts. -/
open Finset CubeMix
namespace MB
variable {d : ℕ}

-- Adapted from CubeMix.flat_of in Conjectures.TriangleLogSaving.Mbt4
-- by little-cabbage-bag (Apache-2.0), using zero correlations directly.
lemma from_zero {f : P d}
    (ht : ∀ A B : S d, 0 < A.card+B.card → A.card+B.card ≤ d/10 →
      ∑ x, ch A x * ch B (f x) = 0) : Flat f := by
  classical
  intro A B hk u v
  let K := fun x : X d => (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, f x j = v j)
  let H := fun (t : S d × S d) (x : X d) => (ch t.1 u * ch t.1 x)*(ch t.2 v * ch t.2 (f x))
  let R := A.powerset ×ˢ B.powerset
  have h1 (x : X d) : (∑ t ∈ R, H t x) = if K x then (2:ℝ)^(A.card+B.card) else 0 := by
    unfold H R
    rw [sum_product]
    change (∑ I ∈ A.powerset, ∑ J ∈ B.powerset, (ch I u * ch I x) * (ch J v * ch J (f x))) = _
    rw [← sum_mul_sum,expansion,expansion,pow_add]
    unfold K
    by_cases e : ∀ i ∈ A, x i = u i
    · by_cases e' : ∀ i ∈ B, f x i = v i
      · rw [ite_eq_left e,ite_eq_left e',ite_eq_left ⟨e,e'⟩]
      · rw [ite_eq_right e',mul_zero,ite_eq_right (fun h => e' h.2)]
    · rw [ite_eq_right e,zero_mul,ite_eq_right (fun h => e h.1)]
  have h2 (t : S d × S d) (ht' : t ∈ R) :
      (∑ x : X d, H t x) = if t = (∅,∅) then (2:ℝ)^d else 0 := by
    obtain ⟨I,J⟩ := t
    by_cases he : (I,J) = ((∅,∅) : S d × S d)
    · simp only [Prod.mk.injEq] at he
      simp [he.1,he.2,H,ch,X]
    rw [ite_eq_right he]
    obtain ⟨hI,hJ⟩ := mem_product.mp ht'
    have hle := card_le_card (mem_powerset.mp hI)
    have hle' := card_le_card (mem_powerset.mp hJ)
    change I.card ≤ A.card at hle
    change J.card ≤ B.card at hle'
    have hpo : 0 < I.card+J.card := by
      by_contra! h
      exact he (Prod.ext (card_eq_zero.mp (by omega : I.card=0))
        (card_eq_zero.mp (by omega : J.card=0)))
    have hx := ht I J hpo (by omega)
    calc
      _ = ch I u * ch J v * ∑ y : X d, ch I y * ch J (f y) := by
        rw [mul_sum]
        exact sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
      _ = _ := by rw [hx,mul_zero]
  have e : ((univ.filter K).card:ℝ)*2^(A.card+B.card) = 2^d := by
    calc
      _ = ∑ x : X d, ∑ t ∈ R, H t x := by
        simp_rw [h1]
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      _ = _ := by
        rw [sum_comm,sum_congr rfl h2]
        simp [R]
  have hh : (univ.filter K).card * 2^(A.card+B.card) = 2^d := by exact_mod_cast e
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^(A.card+B.card) by positivity)
  rw [← pow_add,Nat.sub_add_cancel (show A.card+B.card ≤ d by omega)]
  exact hh


end MB
open MB

theorem Conjectures.TriangleLogSaving.Mbr12 : (open scoped Classical in
∃ d₀ : ℕ, 10 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
let val := fun x : Fin d → Bool => ∑ i : Fin d, if x i = true then (2:ℕ)^i.val else 0
let par := fun x : Fin d → Bool => (Finset.univ.filter fun i => x i = true).card % 2
let flat := fun f : Equiv.Perm (Fin d → Bool) =>
 ∀ A B : Finset (Fin d), A.card+B.card ≤ d/10 → ∀ u v : Fin d → Bool,
 (Finset.univ.filter fun x : Fin d → Bool =>
  (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, f x j = v j)).card = 2^(d-(A.card+B.card))
let D := fun (f : Equiv.Perm (Fin d → Bool)) (k : ℤ) =>
 (Finset.univ.filter fun x => (val x:ℤ)-val (f x) = k).card
∃ f g, flat f ∧ flat g ∧ (∀ x, par (f x) = par x) ∧
 (∀ x, par (g x) ≠ par x) ∧ ∀ k, D f k = D g k) := by
  refine ⟨200,by decide,?_⟩
  intro d hd
  obtain ⟨n,m,hn,hm,hu,ht,rfl⟩ : ∃ n m : ℕ, 11 ≤ n ∧ 15*n ≤ m+20 ∧ m ≤ 15*n ∧
      d/10 < 2*n ∧ d = n*5+m := by
    refine ⟨d/20+1,d-(d/20+1)*5,?_⟩
    omega
  intro val par flat D
  let : NeZero n := ⟨by omega⟩
  obtain ⟨r,hr⟩ := exists_draw hn hm hu ht.le
  have hf (b : Bool) : Flat (graph r b) := from_zero (gv hr ht b)
  refine ⟨graph r false,graph r true,hf false,hf true,?_,?_,gd hr⟩
  · intro x
    apply parEq
    rw [gp hr]; simp [sign]
  · intro x he
    change parity (graph r true x) = parity x at he
    have h : ch univ (graph r true x) = ch univ x := by rw [chpar,chpar,he]
    rw [gp hr] at h
    norm_num [sign] at h
    nlinarith [ch_sq univ x]
