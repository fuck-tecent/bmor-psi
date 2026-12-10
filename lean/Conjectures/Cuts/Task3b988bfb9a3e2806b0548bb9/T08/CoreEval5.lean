import Mathlib
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.CoreEval4


section
namespace O08DCountPoly
open Finset Polynomial O08DAtomTuples O08DBinTransfer O08DFourier O08DLanes O08DWords O08DPackedProducts

structure GroupSpec (q : ℕ) where
  size : ℕ
  res : ℕ → ℕ
  dl : ℕ → ℕ
  gop : ℕ → ℕ → ℕ
  cdiv : ℕ → ℕ → ℕ
  hq : 0 < q
  res_lt : ∀ c < size, res c < q
  res_cop : ∀ c < size, (res c).Coprime q
  res_inj : ∀ a < size, ∀ b < size, res a = res b → a = b
  dl_spec : ∀ r < q, r.Coprime q → dl r < size ∧ res (dl r) = r
  gop_lt : ∀ a < size, ∀ b < size, gop a b < size
  res_gop : ∀ a < size, ∀ b < size, res (gop a b) = (res a * res b) % q
  cdiv_lt : ∀ a < size, ∀ b < size, cdiv a b < size
  gop_eq_iff : ∀ a < size, ∀ b < size, ∀ c < size, gop a b = c ↔ b = cdiv c a

section WithGroup
variable {q : ℕ} (G : GroupSpec q)

def cls (n : ℕ) : ℕ := G.dl (n % q)

theorem cls_spec {n : ℕ} (hn : n.Coprime q) : cls G n < G.size ∧ G.res (cls G n) = n % q := by
  have hcm : (n % q).Coprime q := by
    unfold Nat.Coprime at *; rw [← Nat.gcd_rec, Nat.gcd_comm, hn]
  exact G.dl_spec _ (Nat.mod_lt _ G.hq) hcm

theorem cls_mul {m n : ℕ} (hm : m.Coprime q) (hn : n.Coprime q) :
    cls G (m * n) = G.gop (cls G m) (cls G n) := by
  obtain ⟨a1, a2⟩ := cls_spec G hm
  obtain ⟨b1, b2⟩ := cls_spec G hn
  obtain ⟨c1, c2⟩ := cls_spec G (Nat.Coprime.mul_left hm hn)
  apply G.res_inj _ c1 _ (G.gop_lt _ a1 _ b1)
  rw [c2, G.res_gop _ a1 _ b1, a2, b2, Nat.mul_mod]

theorem cls_eq_iff {n c : ℕ} (hn : n.Coprime q) (hc : c < G.size) :
    cls G n = c ↔ n % q = G.res c % q := by
  obtain ⟨h1, h2⟩ := cls_spec G hn
  rw [Nat.mod_eq_of_lt (G.res_lt c hc)]
  constructor
  · intro h; rw [← h2, h]
  · intro h; exact G.res_inj _ h1 _ hc (h2.trans h)

theorem index_append {B a b : ℕ} (bin : ℕ → ℕ) (u : Tuple B a) (v : Tuple B b) :
    index bin (Fin.append u v) = index bin u + index bin v := by
  simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem product_append {B a b : ℕ} (u : Tuple B a) (v : Tuple B b) :
    product (Fin.append u v) = product u * product v := by
  simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

noncomputable def tp (B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, if (product t).Coprime q ∧ cls G (product t) = c then X ^ index bin t else 0

noncomputable def sp (B : ℕ) (bin : ℕ → ℕ) (k : ℕ) : ℕ[X] :=
  ∑ t : Tuple B k, X ^ index bin t

theorem tp_add (B : ℕ) (bin : ℕ → ℕ) (a b c : ℕ) (hc : c < G.size) :
    tp G B bin (a + b) c = ∑ d ∈ range G.size, tp G B bin a d * tp G B bin b (G.cdiv c d) := by
  unfold tp
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (if (product t).Coprime q ∧ cls G (product t) = c then X ^ index bin t else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if (product (Fin.append u v)).Coprime q ∧ cls G (product (Fin.append u v)) = c then X ^ index bin (Fin.append u v) else 0) = _
  simp only [product_append, index_append, Nat.coprime_mul_iff_left, pow_add]
  by_cases huc : (product u).Coprime q
  · by_cases hvc : (product v).Coprime q
    · rw [cls_mul G huc hvc]
      have hu := (cls_spec G huc).1
      have hv := (cls_spec G hvc).1
      rw [Finset.sum_eq_single (cls G (product u))]
      · by_cases h : G.gop (cls G (product u)) (cls G (product v)) = c
        · rw [ite_eq_left ⟨⟨huc, hvc⟩, h⟩, ite_eq_left ⟨huc, rfl⟩, ite_eq_left ⟨hvc, (G.gop_eq_iff _ hu _ hv _ hc).mp h⟩]
        · have hndv : cls G (product v) ≠ G.cdiv c (cls G (product u)) :=
            fun he => h ((G.gop_eq_iff _ hu _ hv _ hc).mpr he)
          rw [ite_eq_right (fun hx => h hx.2), ite_eq_left ⟨huc, rfl⟩, ite_eq_right (fun hx => hndv hx.2), mul_zero]
      · intro d _ hd; simp [Ne.symm hd]
      · intro h; exact absurd (mem_range.mpr hu) h
    · simp [hvc]
  · simp [huc]

theorem sp_add (B : ℕ) (bin : ℕ → ℕ) (a b : ℕ) : sp B bin (a + b) = sp B bin a * sp B bin b := by
  unfold sp
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (X ^ index bin t : ℕ[X])), Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  change X ^ index bin (Fin.append u v) = _; rw [index_append, pow_add]

theorem sum_tp_coeff_le_sp (B : ℕ) (bin : ℕ → ℕ) (k s : ℕ) :
    ∑ c ∈ range G.size, (tp G B bin k c).coeff s ≤ (sp B bin k).coeff s := by
  simp only [tp, sp, finsetSum_coeff]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro t _
  by_cases htc : (product t).Coprime q
  · have hmem : cls G (product t) ∈ range G.size := mem_range.mpr (cls_spec G htc).1
    rw [Finset.sum_eq_single (cls G (product t))]
    · rw [ite_eq_left ⟨htc, rfl⟩]
    · intro c _ hne; rw [ite_eq_right (fun e => hne e.2.symm), coeff_zero]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro c _; rw [ite_eq_right (fun e => htc e.1), coeff_zero]

theorem tp_coeff (B : ℕ) (bin : ℕ → ℕ) (k c s : ℕ) (hc : c < G.size) :
    (tp G B bin k c).coeff s = count q B bin k (G.res c) s := by
  rw [count_tuples, tp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hrc : (G.res c).Coprime q := G.res_cop c hc
  by_cases htc : (product t).Coprime q
  · have hiff := cls_eq_iff G htc hc
    by_cases h : cls G (product t) = c
    · rw [ite_eq_left ⟨htc, h⟩, coeff_X_pow]
      by_cases h2 : index bin t = s
      · rw [ite_eq_left h2.symm, ite_eq_left ⟨h2, hiff.mp h⟩]
      · rw [ite_eq_right (Ne.symm h2), ite_eq_right (fun e => h2 e.1)]
    · rw [ite_eq_right (fun e => h e.2), coeff_zero, ite_eq_right (fun e => h (hiff.mpr e.2))]
  · rw [ite_eq_right (fun e => htc e.1), coeff_zero]
    symm; apply ite_eq_right
    rintro ⟨_, hmod⟩
    apply htc
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
    have hcm : (G.res c % q).Coprime q := by
      unfold Nat.Coprime at *; rw [← Nat.gcd_rec, Nat.gcd_comm, hrc]
    exact hcm

theorem sp_coeff (B : ℕ) (bin : ℕ → ℕ) (k s : ℕ) :
    (sp B bin k).coeff s = count 1 B bin k 0 s := by
  rw [count_tuples, sp, finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_X_pow]
  by_cases h2 : index bin t = s
  · rw [ite_eq_left h2.symm, ite_eq_left ⟨h2, Nat.mod_one _⟩]
  · rw [ite_eq_right (Ne.symm h2), ite_eq_right (fun e => h2 e.1)]

def gpow {S : Type} [CommSemiring S] (size : ℕ) (cdiv : ℕ → ℕ → ℕ) (f : ℕ → S) : ℕ → ℕ → S
  | 0 => f
  | k + 1 => gconv size cdiv f (gpow size cdiv f k)

theorem gpow_congr {S : Type} [CommSemiring S] (f g : ℕ → S) (h : ∀ d < G.size, f d = g d) (k : ℕ) :
    ∀ c < G.size, gpow G.size G.cdiv f k c = gpow G.size G.cdiv g k c := by
  induction k with
  | zero => intro c hc; exact h c hc
  | succ k ih =>
    intro c hc
    show gconv G.size G.cdiv f (gpow G.size G.cdiv f k) c = gconv G.size G.cdiv g (gpow G.size G.cdiv g k) c
    unfold gconv
    exact Finset.sum_congr rfl fun d hd => by
      rw [h d (mem_range.mp hd), ih _ (G.cdiv_lt c hc d (mem_range.mp hd))]

theorem gpow_map {S T : Type} [CommSemiring S] [CommSemiring T] (φ : S →+* T) (f : ℕ → S)
    (k : ℕ) : ∀ c, gpow G.size G.cdiv (fun d => φ (f d)) k c = φ (gpow G.size G.cdiv f k c) := by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro c
    show gconv G.size G.cdiv _ _ c = φ (gconv G.size G.cdiv f _ c)
    unfold gconv; rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [map_mul, ih]

theorem gpow_tp (B : ℕ) (bin : ℕ → ℕ) (k : ℕ) :
    ∀ c < G.size, gpow G.size G.cdiv (tp G B bin 1) k c = tp G B bin (k + 1) c := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro c hc
    show gconv G.size G.cdiv (tp G B bin 1) _ c = _
    unfold gconv
    rw [show k + 1 + 1 = 1 + (k + 1) by ring, tp_add G B bin 1 (k + 1) c hc]
    exact Finset.sum_congr rfl fun d hd => by rw [ih _ (G.cdiv_lt c hc d (mem_range.mp hd))]

theorem tf_fwd_gpow {S O : Type} [CommRing S] [CommRing O] (T : Tf S O)
    (hsize : T.size = G.size) (hcdiv : T.cdiv = G.cdiv) (u : ℕ → S) (k : ℕ) :
    T.fwd (gpow G.size G.cdiv u k) = T.fwd u ^ (k + 1) := by
  induction k with
  | zero => simp [gpow]
  | succ k ih =>
    show T.fwd (gconv G.size G.cdiv u (gpow G.size G.cdiv u k)) = _
    rw [← hsize, ← hcdiv, T.conv, hsize, hcdiv, ih, ← pow_succ']

theorem tf_fwd_tp_eval {O : Type} [CommRing O] {M : ℕ} (T : Tf (ZMod M) O)
    (hsize : T.size = G.size) (hcdiv : T.cdiv = G.cdiv)
    (B : ℕ) (bin : ℕ → ℕ) (x : ℕ) (k : ℕ) (hk : 1 ≤ k) :
    T.fwd (fun c => (((tp G B bin k c).eval x : ℕ) : ZMod M)) =
      T.fwd (fun c => (((tp G B bin 1 c).eval x : ℕ) : ZMod M)) ^ k := by
  let hom : ℕ[X] →+* ZMod M := (Nat.castRingHom (ZMod M)).comp (Polynomial.evalRingHom x)
  have h1 : T.fwd (fun c => (((tp G B bin k c).eval x : ℕ) : ZMod M)) =
      T.fwd (gpow G.size G.cdiv (fun d => hom (tp G B bin 1 d)) (k - 1)) := by
    apply T.congr
    intro c hc
    rw [hsize] at hc
    rw [gpow_map G hom, gpow_tp G B bin (k - 1) c hc, Nat.sub_add_cancel hk]
    rfl
  rw [h1, tf_fwd_gpow G T hsize hcdiv _ (k - 1), Nat.sub_add_cancel hk]
  rfl

end WithGroup

theorem atom_ge_29 {B : ℕ} (a : Atom B) : 29 ≤ value a := by
  by_contra h'
  have h : value a < 29 := Nat.lt_of_not_le h'
  have h1 : 1 < value a := a.prop.1
  have hc : (value a).Coprime O08DLogShort.wheel := a.prop.2
  have key : ∀ n < 29, 1 < n → ¬ n.Coprime 223092870 := by decide +kernel
  exact key _ h h1 hc

theorem atom_le {B : ℕ} (a : Atom B) : value a ≤ B := Nat.lt_succ_iff.mp a.val.isLt

theorem index_shift {B k b0 : ℕ} (bin : ℕ → ℕ) (hge : ∀ a : Atom B, b0 ≤ bin (value a)) (t : Tuple B k) :
    index bin t = k * b0 + index (fun m => bin m - b0) t := by
  unfold index
  have : ∑ i : Fin k, bin (value (t i)) = ∑ i : Fin k, (b0 + (bin (value (t i)) - b0)) :=
    Finset.sum_congr rfl fun i _ => (Nat.add_sub_cancel' (hge (t i))).symm
  rw [this, Finset.sum_add_distrib]; simp

theorem count_shift {q B k r s b0 : ℕ} (bin : ℕ → ℕ) (hge : ∀ a : Atom B, b0 ≤ bin (value a)) :
    count q B (fun m => bin m - b0) k r s = count q B bin k r (k * b0 + s) := by
  rw [count_tuples, count_tuples]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [index_shift bin hge t]
  by_cases h : index (fun m => bin m - b0) t = s
  · simp [h]
  · simp [h]

theorem count_zero_of_lt {q B k r i b0 : ℕ} (bin : ℕ → ℕ) (hge : ∀ a : Atom B, b0 ≤ bin (value a))
    (hlt : i < k * b0) : count q B bin k r i = 0 := by
  rw [count_tuples]
  apply Finset.sum_eq_zero
  intro t _
  have := index_shift bin hge t
  rw [ite_eq_right]; omega

theorem count_zero_of_gt {q B k r i top : ℕ} (bin : ℕ → ℕ)
    (hle : ∀ a : Atom B, bin (value a) ≤ top) (hgt : k * top < i) : count q B bin k r i = 0 := by
  rw [count_tuples]
  apply Finset.sum_eq_zero
  intro t _
  have hle' : index bin t ≤ k * top := by
    calc ∑ j : Fin k, bin (value (t j)) ≤ ∑ _j : Fin k, top := Finset.sum_le_sum fun j _ => hle (t j)
      _ = k * top := by simp
  rw [ite_eq_right]; omega

theorem sp_pow_eq (B : ℕ) (bin : ℕ → ℕ) (k : ℕ) : sp B bin k = sp B bin 1 ^ k := by
  induction k with
  | zero => unfold sp; simp [index]
  | succ k ih => rw [sp_add, ih, pow_succ]

theorem eval_mod_pow_eq_sum {w n : ℕ} (p : ℕ[X]) :
    ((p.eval (2 ^ w) : ℕ) : ZMod (2 ^ (w * n))) =
      ∑ i ∈ range n, ((p.coeff i : ℕ) : ZMod (2 ^ (w * n))) * ((2 ^ w : ℕ) : ZMod (2 ^ (w * n))) ^ i := by
  have h1 := eval_prefix w n p
  have h2 : ((p.eval (2 ^ w) : ℕ) : ZMod ((2 ^ w) ^ n)) = ((packedWord w n p : ℕ) : ZMod ((2 ^ w) ^ n)) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  rw [← pow_mul] at h2
  rw [h2]
  simp [packedWord, word, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

/-- Exact lane-bound check on a 64-bit packed word `w = packed 64 n f`: if `w &&& hiMask == 0`, then `∀ i < n, f i < 2 ^ cap`. -/
theorem lane_lt_of_mask {n cap : ℕ} (hcap : cap ≤ 64) {f : ℕ → ℕ} (hfit : Fits 64 n f)
    (hmask : Nat.land (packed 64 n f) (ones 64 n * (2 ^ 64 - 2 ^ cap)) = 0) :
    ∀ i < n, f i < 2 ^ cap := by
  have hm : ones 64 n * (2 ^ 64 - 2 ^ cap) = packed 64 n (fun _ => 2 ^ 64 - 2 ^ cap) :=
    constant_eq 64 n _ (by decide)
  have hmlt : Fits 64 n (fun _ => 2 ^ 64 - 2 ^ cap) := fun _ _ => by
    dsimp only; have := Nat.two_pow_pos cap; omega
  have hb := bitwise_eq (w := 64) (n := n) (by decide) Bool.and rfl f (fun _ => 2 ^ 64 - 2 ^ cap) hfit hmlt
  rw [← hm] at hb
  intro i hi
  have h0 : packed 64 n (fun j => f j &&& (2 ^ 64 - 2 ^ cap)) = 0 := by
    change packed 64 n (fun j => Nat.bitwise Bool.and (f j) (2 ^ 64 - 2 ^ cap)) = 0
    rw [← hb]; exact hmask
  have hl := lane_word 64 n (fun j => f j &&& (2 ^ 64 - 2 ^ cap))
    (fun j hj => Nat.and_le_left.trans_lt (hfit j hj)) hi
  change lane 64 i (packed 64 n (fun j => f j &&& (2 ^ 64 - 2 ^ cap))) = _ at hl
  rw [h0] at hl
  have hz : f i &&& (2 ^ 64 - 2 ^ cap) = 0 := by simpa [lane] using hl.symm
  apply Nat.lt_pow_two_of_testBit
  intro b hb_ge
  by_cases hb64 : 64 ≤ b
  · exact Nat.testBit_lt_two_pow ((hfit i hi).trans_le (Nat.pow_le_pow_right (by decide) hb64))
  · have htb := congrArg (fun z => z.testBit b) hz
    simp only [Nat.testBit_and, Nat.zero_testBit] at htb
    have hbit : (2 ^ 64 - 2 ^ cap).testBit b = true := by
      have h1 : 2 ^ 64 - 2 ^ cap = ((2 ^ (64 - cap) - 1) <<< cap) := by
        rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← pow_add, show 64 - cap + cap = 64 by omega]
      rw [h1, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      simp [hb_ge, show b - cap < 64 - cap by omega]
    rw [hbit, Bool.and_true] at htb
    exact htb

/-- Analytic `step` for the 64-bit scalar chain: given `p.coeff ≤ A`, `r.coeff ≤ B`, `n * A * B < 2^64`,
    `(wp * wr) % 2^(64*n)` is exact `packedWord 64 n (p * r)`, and the hi-mask proves `(p * r).coeff < 2^cap`! -/
theorem scalar64_step {p r : ℕ[X]} {n lA lB cap : ℕ}
    (hp : n ≤ lA ∨ p.natDegree < lA) (hr : n ≤ lB ∨ r.natDegree < lB)
    (hcap : cap ≤ 64) {A B : ℕ}
    (hA : ∀ i < n, p.coeff i < A) (hB : ∀ i < n, r.coeff i < B)
    (hfit : n * (A * B) < 2 ^ 64)
    (hmask : Nat.land (md (64 * n) (packedWord 64 lA p * packedWord 64 lB r))
      (ones 64 n * (2 ^ 64 - 2 ^ cap)) = 0) :
    md (64 * n) (packedWord 64 lA p * packedWord 64 lB r) = packedWord 64 n (p * r) ∧
      ∀ i < n, (p * r).coeff i < 2 ^ cap := by
  have hpr : ∀ i < n, (p * r).coeff i < 2 ^ 64 := by
    intro i hi
    have h1 := coeff_bound (p := p) (r := r) (i := i) (A := A) (B := B)
      (fun j hj => (hA j (by omega)).le) (fun j hj => (hB j (by omega)).le)
    have h2 : (i + 1) * (A * B) ≤ n * (A * B) := Nat.mul_le_mul_right _ (by omega)
    omega
  have heq : md (64 * n) (packedWord 64 lA p * packedWord 64 lB r) = packedWord 64 n (p * r) := by
    rw [md_eq, pow_mul]
    exact multiply hp hr hpr
  rw [heq] at hmask
  exact ⟨heq, lane_lt_of_mask hcap hpr hmask⟩

/-- `ev`/`od`/`sumIf`/`nat16`: builds exact 16-bit packed word of `+1` or `-1` classes for `φ ≤ 48`! -/
def ev8 (D x : ℕ) : ℕ := Nat.land x (blockMask D 16 8)
def od8 (D x : ℕ) : ℕ := Nat.land (Nat.shiftRight x 8) (blockMask D 16 8)
def nat16 (D e o : ℕ) : ℕ := Nat.add (expand D 16 32 e) (Nat.shiftLeft (expand D 16 32 o) 16)

private theorem pair_bound8 {x y : ℕ} (hx : x < 2 ^ 8) (hy : y < 2 ^ 8) :
    x + y * 2 ^ 8 < 2 ^ 16 := by omega

theorem ev8_eq (D : ℕ) (f : ℕ → ℕ) (hf : Fits 8 (2 ^ (D + 1)) f) :
    ev8 D (packed 8 (2 ^ (D + 1)) f) = packed 16 (2 ^ D) (fun i => f (2 * i)) := by
  rw [pow_succ', O08DCompact.pairs 8 (2 ^ D) f]
  have hpf : Fits 16 (2 ^ D) (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ 8) := fun i hi =>
    pair_bound8 (hf _ (by rw [pow_succ']; omega)) (hf _ (by rw [pow_succ']; omega))
  unfold ev8
  rw [mask_ok (by decide : 0 < 16)]
  change O08DLanes.slice 16 (2 ^ D) 0 8 (packed 16 (2 ^ D) (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ 8)) = _
  rw [slice_eq (by decide) 0 8 _ hpf (by decide)]
  apply same_pack; intro i hi
  rw [Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf _ (by rw [pow_succ']; omega))]

theorem od8_eq (D : ℕ) (f : ℕ → ℕ) (hf : Fits 8 (2 ^ (D + 1)) f) :
    od8 D (packed 8 (2 ^ (D + 1)) f) = packed 16 (2 ^ D) (fun i => f (2 * i + 1)) := by
  rw [pow_succ', O08DCompact.pairs 8 (2 ^ D) f]
  have hpf : Fits 16 (2 ^ D) (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ 8) := fun i hi =>
    pair_bound8 (hf _ (by rw [pow_succ']; omega)) (hf _ (by rw [pow_succ']; omega))
  unfold od8
  rw [mask_ok (by decide : 0 < 16)]
  change O08DLanes.slice 16 (2 ^ D) 8 8 (packed 16 (2 ^ D) (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ 8)) = _
  rw [slice_eq (by decide) 8 8 _ hpf (by decide)]
  apply same_pack; intro i hi
  rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 8),
      Nat.div_eq_of_lt (hf _ (by rw [pow_succ']; omega)), Nat.zero_add,
      Nat.mod_eq_of_lt (hf _ (by rw [pow_succ']; omega))]

theorem nat16_eq (D : ℕ) (s : ℕ → ℕ) (hs : Fits 16 (2 ^ (D + 1)) s) :
    nat16 D (packed 16 (2 ^ D) (fun i => s (2 * i))) (packed 16 (2 ^ D) (fun i => s (2 * i + 1))) =
      packed 16 (2 ^ (D + 1)) s := by
  rw [pow_succ', O08DCompact.pairs 16 (2 ^ D) s]
  unfold nat16
  rw [expand_eq D 16 32 (by decide) (by decide) _ (fun i hi => hs _ (by rw [pow_succ']; omega)),
      expand_eq D 16 32 (by decide) (by decide) _ (fun i hi => hs _ (by rw [pow_succ']; omega))]
  rw [show Nat.add (packed 32 (2 ^ D) (fun i => s (2 * i))) (Nat.shiftLeft (packed 32 (2 ^ D) (fun i => s (2 * i + 1))) 16) =
      packed 32 (2 ^ D) (fun i => s (2 * i)) + packed 32 (2 ^ D) (fun i => s (2 * i + 1)) * 2 ^ 16 from by
    rw [← Nat.shiftLeft_eq]; rfl, pack_scale, pack_add]

def sumSigned (rows : ℕ → ℕ) (sgn : ℕ → ℤ) (want : ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if sgn n = want then Nat.add (sumSigned rows sgn want n) (rows n) else sumSigned rows sgn want n

theorem sumSigned_eq (w len : ℕ) (rows : ℕ → ℕ) (h : ℕ → ℕ → ℕ) (sgn : ℕ → ℤ) (want : ℤ) :
    ∀ n, (∀ c < n, rows c = packed w len (h c)) →
    sumSigned rows sgn want n = packed w len (fun i => ∑ c ∈ range n, if sgn c = want then h c i else 0) := by
  intro n
  induction n with
  | zero => intro _; simp [sumSigned, packed, word]
  | succ n ih =>
    intro hr
    have ih' := ih (fun c hc => hr c (by omega))
    unfold sumSigned
    split_ifs with hc
    · rw [show Nat.add (sumSigned rows sgn want n) (rows n) = sumSigned rows sgn want n + rows n from rfl,
          ih', hr n (by omega), pack_add]
      apply same_pack; intro i _; rw [sum_range_succ, ite_eq_left hc]
    · rw [ih']; apply same_pack; intro i _; rw [sum_range_succ, ite_eq_right hc, Nat.add_zero]

/-- Builds exact 24-bit `ZMod (2^(24*N2))` word for `∑ c < sz, sgn c * cw c` from 8-bit class words `cw c` padded to `2^(D+1)`! -/
def fwdCoord24 (D sz N2 : ℕ) (cw : ℕ → ℕ) (sgn : ℕ → ℤ) : ℕ :=
  let ev := fun c => ev8 D (cw c)
  let od := fun c => od8 D (cw c)
  let p16 := nat16 D (sumSigned ev sgn 1 sz) (sumSigned od sgn 1 sz)
  let m16 := nat16 D (sumSigned ev sgn (-1) sz) (sumSigned od sgn (-1) sz)
  sb (24 * N2) (expand (D + 1) 16 24 p16) (expand (D + 1) 16 24 m16)

theorem fwdCoord24_cast {D sz N1 N2 M : ℕ} (hsz : sz ≤ 64) (hN : N1 ≤ 2 ^ (D + 1)) (hM : M ∣ 2 ^ (24 * N2))
    (cw : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (sgn : ℕ → ℤ) (hsgn : ∀ c < sz, sgn c = 1 ∨ sgn c = -1 ∨ sgn c = 0)
    (hg8 : ∀ c < sz, Fits 8 N1 (g c))
    (hcw : ∀ c < sz, cw c = packed 8 N1 (g c)) :
    ((fwdCoord24 D sz N2 cw sgn : ℕ) : ZMod M) =
      ∑ c ∈ range sz, (sgn c : ZMod M) * ((packed 24 N1 (g c) : ℕ) : ZMod M) := by
  let g' := fun c i => if i < N1 then g c i else 0
  have hg'8 : ∀ c < sz, Fits 8 (2 ^ (D + 1)) (g' c) := fun c hc i _ => by
    dsimp only [g']; split_ifs with hi; exact hg8 c hc i hi; decide
  have hcw' : ∀ c < sz, cw c = packed 8 (2 ^ (D + 1)) (g' c) := fun c hc => by
    rw [hcw c hc, padded 8 N1 (2 ^ (D + 1)) (g c) hN]
  have hcap (want : ℤ) : Fits 16 (2 ^ (D + 1)) (fun i => ∑ c ∈ range sz, if sgn c = want then g' c i else 0) := by
    intro i hi
    dsimp only
    have h1 := Finset.sum_le_card_nsmul (range sz) (fun c => if sgn c = want then g' c i else 0) 255 (fun c hc => by
      have := hg'8 c (mem_range.mp hc) i hi
      split_ifs <;> omega)
    simp only [card_range, smul_eq_mul] at h1
    omega
  have hp16 : nat16 D (sumSigned (fun c => ev8 D (cw c)) sgn 1 sz) (sumSigned (fun c => od8 D (cw c)) sgn 1 sz) =
      packed 16 (2 ^ (D + 1)) (fun i => ∑ c ∈ range sz, if sgn c = 1 then g' c i else 0) := by
    rw [sumSigned_eq 16 (2 ^ D) _ (fun c i => g' c (2 * i)) sgn 1 sz (fun c hc => by rw [hcw' c hc]; exact ev8_eq D _ (hg'8 c hc)),
        sumSigned_eq 16 (2 ^ D) _ (fun c i => g' c (2 * i + 1)) sgn 1 sz (fun c hc => by rw [hcw' c hc]; exact od8_eq D _ (hg'8 c hc))]
    exact nat16_eq D (fun i => ∑ c ∈ range sz, if sgn c = 1 then g' c i else 0) (hcap 1)
  have hm16 : nat16 D (sumSigned (fun c => ev8 D (cw c)) sgn (-1) sz) (sumSigned (fun c => od8 D (cw c)) sgn (-1) sz) =
      packed 16 (2 ^ (D + 1)) (fun i => ∑ c ∈ range sz, if sgn c = -1 then g' c i else 0) := by
    rw [sumSigned_eq 16 (2 ^ D) _ (fun c i => g' c (2 * i)) sgn (-1) sz (fun c hc => by rw [hcw' c hc]; exact ev8_eq D _ (hg'8 c hc)),
        sumSigned_eq 16 (2 ^ D) _ (fun c i => g' c (2 * i + 1)) sgn (-1) sz (fun c hc => by rw [hcw' c hc]; exact od8_eq D _ (hg'8 c hc))]
    exact nat16_eq D (fun i => ∑ c ∈ range sz, if sgn c = -1 then g' c i else 0) (hcap (-1))
  unfold fwdCoord24
  dsimp only
  rw [hp16, hm16, expand_eq (D + 1) 16 24 (by decide) (by decide) _ (hcap 1),
      expand_eq (D + 1) 16 24 (by decide) (by decide) _ (hcap (-1)), sb_cast hM]
  have hpad : ∀ (want : ℤ), packed 24 (2 ^ (D + 1)) (fun i => ∑ c ∈ range sz, if sgn c = want then g' c i else 0) =
      packed 24 N1 (fun i => ∑ c ∈ range sz, if sgn c = want then g c i else 0) := fun want => by
    rw [← padded 24 N1 (2 ^ (D + 1)) _ hN]
    apply same_pack; intro i _
    split_ifs with hi
    · exact sum_congr rfl fun c _ => by simp [g', hi]
    · exact sum_eq_zero fun c _ => by simp [g', hi]
  rw [hpad 1, hpad (-1)]
  have hsplit (want : ℤ) :
      ((packed 24 N1 (fun i => ∑ c ∈ range sz, if sgn c = want then g c i else 0) : ℕ) : ZMod M) =
      ∑ c ∈ range sz, (if sgn c = want then ((packed 24 N1 (g c) : ℕ) : ZMod M) else 0) := by
    simp only [packed, word, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro c _
    by_cases hw : sgn c = want <;> simp [hw]
  rw [hsplit 1, hsplit (-1), ← Finset.sum_sub_distrib]
  apply sum_congr rfl; intro c hc
  rcases hsgn c (mem_range.mp hc) with h | h | h <;> simp [h]

end O08DCountPoly
end

section
namespace O08DShortBridge
open Finset O08DFourLaw O08DBinTransfer O08DCountPoly O08DFourier O08DLanes O08DWords O08DStride4

/-- Relates `requested (k * b0) k 0 n f j` to the lower sum `∑ i ∈ (range (j+1)).filter (i + k ≤ j), i * count`. -/
theorem requested_lo_eq {q B k a b0 top n j : ℕ} (hk : 1 ≤ k) (bin : ℕ → ℕ)
    (hge : ∀ at0 : O08DAtomTuples.Atom B, b0 ≤ bin (O08DAtomTuples.value at0))
    (hle : ∀ at0 : O08DAtomTuples.Atom B, bin (O08DAtomTuples.value at0) ≤ top)
    (hcov : j + 1 - (k * b0 + k) ≤ n ∨ k * (top - b0) < n) :
    requested (k * b0) k 0 n (fun t => count q B bin k a (k * b0 + t)) j =
      ∑ i ∈ (range (j + 1)).filter (fun i => i + k ≤ j), i * count q B bin k a i := by
  unfold requested
  let L := min (j + 1 - (k * b0 + k)) n
  have h1 : ∑ t ∈ range L, (k * b0 + 0 + t) * count q B bin k a (k * b0 + t) =
      ∑ i ∈ (range (j + 1)).filter (fun i => i + k ≤ j ∧ k * b0 ≤ i ∧ i < k * b0 + L),
        i * count q B bin k a i := by
    apply Finset.sum_bij (fun t _ => k * b0 + t)
    · intro t ht
      have ht' := mem_range.mp ht
      have hL1 : L ≤ j + 1 - (k * b0 + k) := min_le_left _ _
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro i hi
      obtain ⟨_, _, h2, h3⟩ := mem_filter.mp hi
      exact ⟨i - k * b0, mem_range.mpr (by omega), by omega⟩
    · intro t _; simp
  rw [h1]
  apply Finset.sum_subset (fun i hi => by
    obtain ⟨h1, h2, _, _⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h1, h2⟩)
  intro i hi hnot
  obtain ⟨h1, h2⟩ := mem_filter.mp hi
  have hlt_or : i < k * b0 ∨ k * b0 + L ≤ i := by
    by_contra h; push Not at h
    exact hnot (mem_filter.mpr ⟨h1, h2, h.1, h.2⟩)
  rcases hlt_or with hlt | hge'
  · rw [count_zero_of_lt bin hge hlt, Nat.mul_zero]
  · rcases hcov with hc1 | hc2
    · have : L = j + 1 - (k * b0 + k) := min_eq_left hc1
      omega
    · by_cases hne : Nonempty (O08DAtomTuples.Atom B)
      · obtain ⟨a0⟩ := hne
        have hbt : b0 ≤ top := (hge a0).trans (hle a0)
        have hEq : k * b0 + k * (top - b0) = k * top := by rw [← Nat.mul_add, Nat.add_sub_cancel' hbt]
        have hL : L = n := by
          rcases min_choice (j + 1 - (k * b0 + k)) n with h | h
          · omega
          · exact h
        rw [hL] at hge'
        rw [count_zero_of_gt bin hle (by omega), Nat.mul_zero]
      · have : count q B bin k a i = 0 := by
          rw [count_tuples]; apply Finset.sum_eq_zero; intro t _
          exact absurd ⟨t ⟨0, by omega⟩⟩ hne
        rw [this, Nat.mul_zero]

/-- Relates `requested (k * b0) 0 k n f j` to the upper sum `∑ i ∈ range (j+1), (i + k) * count`. -/
theorem requested_hi_eq {q B k a b0 top n j : ℕ} (hk : 1 ≤ k) (bin : ℕ → ℕ)
    (hge : ∀ at0 : O08DAtomTuples.Atom B, b0 ≤ bin (O08DAtomTuples.value at0))
    (hle : ∀ at0 : O08DAtomTuples.Atom B, bin (O08DAtomTuples.value at0) ≤ top)
    (hcov : j + 1 - k * b0 ≤ n ∨ k * (top - b0) < n) :
    requested (k * b0) 0 k n (fun t => count q B bin k a (k * b0 + t)) j =
      ∑ i ∈ range (j + 1), (i + k) * count q B bin k a i := by
  unfold requested
  let L := min (j + 1 - (k * b0 + 0)) n
  have h1 : ∑ t ∈ range L, (k * b0 + k + t) * count q B bin k a (k * b0 + t) =
      ∑ i ∈ (range (j + 1)).filter (fun i => k * b0 ≤ i ∧ i < k * b0 + L),
        (i + k) * count q B bin k a i := by
    apply Finset.sum_bij (fun t _ => k * b0 + t)
    · intro t ht
      have ht' := mem_range.mp ht
      have hL1 : L ≤ j + 1 - (k * b0 + 0) := min_le_left _ _
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro i hi
      obtain ⟨_, h2, h3⟩ := mem_filter.mp hi
      exact ⟨i - k * b0, mem_range.mpr (by omega), by omega⟩
    · intro t _; congr 1; omega
  rw [h1]
  apply Finset.sum_subset (fun i hi => (mem_filter.mp hi).1)
  intro i hi hnot
  have hi' := mem_range.mp hi
  have hlt_or : i < k * b0 ∨ k * b0 + L ≤ i := by
    by_contra h; push Not at h
    exact hnot (mem_filter.mpr ⟨hi, h.1, h.2⟩)
  rcases hlt_or with hlt | hge'
  · rw [count_zero_of_lt bin hge hlt, Nat.mul_zero]
  · rcases hcov with hc1 | hc2
    · have : L = j + 1 - (k * b0 + 0) := min_eq_left (by omega)
      omega
    · by_cases hne : Nonempty (O08DAtomTuples.Atom B)
      · obtain ⟨a0⟩ := hne
        have hbt : b0 ≤ top := (hge a0).trans (hle a0)
        have hEq : k * b0 + k * (top - b0) = k * top := by rw [← Nat.mul_add, Nat.add_sub_cancel' hbt]
        have hL : L = n := by
          rcases min_choice (j + 1 - (k * b0 + 0)) n with h | h
          · omega
          · exact h
        rw [hL] at hge'
        rw [count_zero_of_gt bin hle (by omega), Nat.mul_zero]
      · have : count q B bin k a i = 0 := by
          rw [count_tuples]; apply Finset.sum_eq_zero; intro t _
          exact absurd ⟨t ⟨0, by omega⟩⟩ hne
        rw [this, Nat.mul_zero]

/-- Signed linearity of `requested`: `requested o s e n (fun t => (z t + B).toNat) j` equals
    `∑ t, (o + e + t) * z t + requested o s e n (fun _ => B) j` in `ℤ`! -/
theorem requested_unbias_int {o s e n B j : ℕ} {z : ℕ → ℤ}
    (hb : ∀ t < n, |z t| < (B : ℤ)) :
    ((requested o s e n (fun t => (z t + (B : ℤ)).toNat) j : ℕ) : ℤ) =
      (∑ t ∈ range (min (j + 1 - (o + s)) n), ((o + e + t : ℕ) : ℤ) * z t) +
        ((requested o s e n (fun _ => B) j : ℕ) : ℤ) := by
  unfold requested
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t < n := (mem_range.mp ht).trans_le (min_le_right _ _)
  have hnn : 0 ≤ z t + (B : ℤ) := by have := abs_lt.mp (hb t ht'); omega
  rw [Int.toNat_of_nonneg hnn]
  ring

/-- Universal analytic magnitude bound: `|φ * shortBox| < 2 ^ 86` when `φ ≤ 52`, `j ≤ 14000000`, `count < 2^20`! -/
theorem shortBox_abs_lt {φ j capVal : ℕ}
    (hfit : (φ : ℤ) * (1089 * (((j + 1) * (j + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ))
    (lo hi : ℕ → ℕ)
    (hlo : ∀ k, 1 ≤ k → k ≤ 7 → lo k ≤ hi k)
    (hhi : ∀ k, 1 ≤ k → k ≤ 7 → hi k ≤ (j + 1) * (j + 7) * capVal) :
    let sLo : ℤ := 420 * (lo 1 : ℤ) - 210 * hi 2 + 140 * lo 3 - 105 * hi 4 + 84 * lo 5 - 70 * hi 6 + 60 * lo 7
    let sHi : ℤ := 420 * (hi 1 : ℤ) - 210 * lo 2 + 140 * hi 3 - 105 * lo 4 + 84 * hi 5 - 70 * lo 6 + 60 * hi 7
    |(φ : ℤ) * sLo| < (2 ^ 86 : ℤ) ∧ |(φ : ℤ) * sHi| < (2 ^ 86 : ℤ) := by
  set M : ℤ := (((j + 1) * (j + 7) * capVal : ℕ) : ℤ)
  have hb (k : ℕ) (hk1 : 1 ≤ k) (hk7 : k ≤ 7) : (lo k : ℤ) ≤ M ∧ (hi k : ℤ) ≤ M :=
    ⟨Nat.cast_le.mpr ((hlo k hk1 hk7).trans (hhi k hk1 hk7)), Nat.cast_le.mpr (hhi k hk1 hk7)⟩
  have h1 := hb 1 (by decide) (by decide); have h2 := hb 2 (by decide) (by decide)
  have h3 := hb 3 (by decide) (by decide); have h4 := hb 4 (by decide) (by decide)
  have h5 := hb 5 (by decide) (by decide); have h6 := hb 6 (by decide) (by decide)
  have h7 := hb 7 (by decide) (by decide)
  have hcap : ∀ s : ℤ, |s| ≤ 1089 * M → |(φ : ℤ) * s| < (2 ^ 86 : ℤ) := fun s hs => by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg φ)]
    exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg φ)).trans_lt hfit
  constructor <;> apply hcap <;> rw [abs_le] <;> constructor <;> omega

/-- Universal combiner for one Fourier coordinate `κ`: takes `(L1..L7, U1..U7)` from `stride4` and subtracts
    the shared `(biasLoTot, biasHiTot)` in `ZMod (2^(96 * nodes))`! -/
def combineNode (nodes biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7 : ℕ) : ℕ × ℕ :=
  let N := Nat.mul 96 nodes
  let posLo := Nat.add (Nat.add (Nat.mul 420 L1) (Nat.mul 140 L3)) (Nat.add (Nat.mul 84 L5) (Nat.mul 60 L7))
  let negLo := Nat.add (Nat.add (Nat.mul 210 U2) (Nat.mul 105 U4)) (Nat.mul 70 U6)
  let posHi := Nat.add (Nat.add (Nat.mul 420 U1) (Nat.mul 140 U3)) (Nat.add (Nat.mul 84 U5) (Nat.mul 60 U7))
  let negHi := Nat.add (Nat.add (Nat.mul 210 L2) (Nat.mul 105 L4)) (Nat.mul 70 L6)
  (md N (sb N (sb N posLo negLo) biasLo), md N (sb N (sb N posHi negHi) biasHi))

theorem combineNode_cast (nodes biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7 : ℕ) :
    let p := combineNode nodes biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
    ((p.1 : ℕ) : ZMod (2 ^ (96 * nodes))) =
      420 * L1 - 210 * U2 + 140 * L3 - 105 * U4 + 84 * L5 - 70 * U6 + 60 * L7 - biasLo ∧
    ((p.2 : ℕ) : ZMod (2 ^ (96 * nodes))) =
      420 * U1 - 210 * L2 + 140 * U3 - 105 * L4 + 84 * U5 - 70 * L6 + 60 * U7 - biasHi := by
  dsimp only [combineNode]
  change ((md (96 * nodes) (sb (96 * nodes) (sb (96 * nodes)
        ((420 * L1 + 140 * L3) + (84 * L5 + 60 * L7))
        ((210 * U2 + 105 * U4) + 70 * U6)) biasLo) : ℕ) : ZMod (2 ^ (96 * nodes))) = _ ∧
    ((md (96 * nodes) (sb (96 * nodes) (sb (96 * nodes)
        ((420 * U1 + 140 * U3) + (84 * U5 + 60 * U7))
        ((210 * L2 + 105 * L4) + 70 * L6)) biasHi) : ℕ) : ZMod (2 ^ (96 * nodes))) = _
  simp only [md_cast dvd_rfl, sb_cast dvd_rfl, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> ring

/-- Structural depth-bounded range check (`O(n)` with depth `d`, zero `List.range`). -/
def allRange : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, n, o, p => if n = 0 then true else p o
  | d + 1, n, o, p =>
    let h := Nat.shiftLeft 1 d
    if n ≤ h then allRange d n o p
    else allRange d h o p && allRange d (n - h) (o + h) p

theorem allRange_eq : ∀ d n o (p : ℕ → Bool), n ≤ 2 ^ d →
    (allRange d n o p = true ↔ ∀ i < n, p (o + i) = true)
  | 0, n, o, p, hn => by
    unfold allRange
    by_cases hz : n = 0
    · subst hz; simp
    · have hn1 : n = 1 := by omega
      subst hn1; simp only [show (1 : ℕ) ≠ 0 by decide, ite_false]
      constructor
      · intro h i hi; rw [show i = 0 by omega, Nat.add_zero]; exact h
      · intro h; simpa using h 0 (by decide)
  | d + 1, n, o, p, hn => by
    unfold allRange
    change (if n ≤ 1 <<< d then allRange d n o p
      else allRange d (1 <<< d) o p && allRange d (n - (1 <<< d)) (o + (1 <<< d)) p) = true ↔ _
    rw [Nat.one_shiftLeft]
    by_cases hle : n ≤ 2 ^ d
    · rw [ite_eq_left hle]; exact allRange_eq d n o p hle
    · rw [ite_eq_right hle, Bool.and_eq_true, allRange_eq d (2 ^ d) o p le_rfl,
          allRange_eq d (n - 2 ^ d) (o + 2 ^ d) p (by rw [pow_succ] at hn; omega)]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        by_cases hi' : i < 2 ^ d
        · exact h1 i hi'
        · have := h2 (i - 2 ^ d) (by omega)
          rwa [show o + 2 ^ d + (i - 2 ^ d) = o + i by omega] at this
      · intro h
        refine ⟨fun i hi => h i (by omega), fun i hi => ?_⟩
        rw [show o + 2 ^ d + i = o + (2 ^ d + i) by omega]
        exact h (2 ^ d + i) (by omega)

/-- Structural binary-tree lane packer (`O(n log n)` bit ops, zero `WellFounded.fix`). -/
def packTree (w : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, n, o, f => if n = 0 then 0 else f o
  | d + 1, n, o, f =>
    let h := Nat.shiftLeft 1 d
    if n ≤ h then packTree w d n o f
    else Nat.add (packTree w d h o f)
      (Nat.shiftLeft (packTree w d (n - h) (o + h) f) (Nat.mul w h))

theorem packed_split (w a b : ℕ) (f : ℕ → ℕ) :
    packed w (a + b) f = packed w a f + packed w b (fun i => f (a + i)) * (2 ^ w) ^ a := by
  unfold packed O08DWords.word
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1; apply Finset.sum_congr rfl; intro i _; rw [pow_add]; ring

theorem packTree_eq (w : ℕ) : ∀ d n o (f : ℕ → ℕ), n ≤ 2 ^ d →
    packTree w d n o f = packed w n (fun i => f (o + i))
  | 0, n, o, f, hn => by
    unfold packTree
    by_cases hz : n = 0
    · subst hz; simp [packed, O08DWords.word]
    · have hn1 : n = 1 := by omega
      subst hn1; simp [packed, O08DWords.word]
  | d + 1, n, o, f, hn => by
    unfold packTree
    change (if n ≤ 1 <<< d then packTree w d n o f
      else packTree w d (1 <<< d) o f + (packTree w d (n - (1 <<< d)) (o + (1 <<< d)) f <<< (w * (1 <<< d)))) = _
    rw [Nat.one_shiftLeft]
    by_cases hle : n ≤ 2 ^ d
    · rw [ite_eq_left hle]; exact packTree_eq w d n o f hle
    · rw [ite_eq_right hle, packTree_eq w d (2 ^ d) o f le_rfl,
          packTree_eq w d (n - 2 ^ d) (o + 2 ^ d) f (by rw [pow_succ] at hn; omega),
          Nat.shiftLeft_eq, pow_mul]
      have hsp := packed_split w (2 ^ d) (n - 2 ^ d) (fun i => f (o + i))
      rw [Nat.add_sub_cancel' (by omega)] at hsp
      rw [hsp]
      congr 1; congr 1
      apply same_pack; intro i _; congr 1; omega

/-- Clamped 95-bit unbiased encoding with `B96 = 2^86`: satisfies `< 2^95` unconditionally! -/
def clamp95 (z : ℤ) : ℕ := min (z + (2 ^ 86 : ℤ)).toNat (2 ^ 95 - 1)

theorem clamp95_lt (z : ℤ) : clamp95 z < O08DCompare.half :=
  (min_le_right _ _).trans_lt (by decide)

theorem le_of_clamp95_le {T S : ℤ} (hS : |S| < (2 ^ 86 : ℤ))
    (hle : clamp95 T ≤ (S + (2 ^ 86 : ℤ)).toNat) : T ≤ S := by
  have hSb := abs_lt.mp hS
  have hSlt : (S + (2 ^ 86 : ℤ)).toNat < 2 ^ 95 - 1 := by omega
  have hmin : clamp95 T = (T + (2 ^ 86 : ℤ)).toNat := by
    rcases min_choice (T + (2 ^ 86 : ℤ)).toNat (2 ^ 95 - 1) with h | h
    · exact h
    · rw [clamp95, h] at hle; omega
  rw [hmin] at hle
  omega

theorem le_of_le_clamp95 {S T : ℤ} (hS : |S| < (2 ^ 86 : ℤ))
    (hle : (S + (2 ^ 86 : ℤ)).toNat ≤ clamp95 T) : S ≤ T := by
  have hSb := abs_lt.mp hS
  have h1 : (S + (2 ^ 86 : ℤ)).toNat ≤ (T + (2 ^ 86 : ℤ)).toNat := hle.trans (min_le_left _ _)
  have hpos : 0 < (S + (2 ^ 86 : ℤ)).toNat := by omega
  omega

theorem packed_trunc_96 {nodes : ℕ} (h1 : 1 ≤ nodes) (f : ℕ → ℕ) (hf : Fits 96 nodes f) :
    md (96 * (nodes - 1)) (packed 96 nodes f) = packed 96 (nodes - 1) f := by
  have hs := splitWord 96 (nodes - 1) 1 f (fun i hi => hf i (by omega))
  rw [show nodes - 1 + 1 = nodes by omega, Nat.one_shiftLeft] at hs
  rw [md_eq]; exact hs.1

theorem packed_tail_96 {nodes : ℕ} (h1 : 1 ≤ nodes) (f : ℕ → ℕ) (hf : Fits 96 nodes f) :
    packed 96 nodes f >>> 96 = packed 96 (nodes - 1) (fun i => f (i + 1)) := by
  have hs := splitWord 96 1 (nodes - 1) f (fun i hi => hf i (by omega))
  rw [show 1 + (nodes - 1) = nodes by omega, Nat.mul_one] at hs
  rw [hs.2]; apply same_pack; intro i _; congr 1; omega

theorem exists_node_bracket {nodes : ℕ} {xNode : ℕ → ℕ} {x : ℕ}
    (h2 : 2 ≤ nodes) (h0 : xNode 0 ≤ x) (hlast : x ≤ xNode (nodes - 1)) :
    ∃ k < nodes - 1, xNode k ≤ x ∧ x ≤ xNode (k + 1) := by
  have haux : ∀ m, 1 ≤ m → xNode 0 ≤ x → x ≤ xNode m →
      ∃ k < m, xNode k ≤ x ∧ x ≤ xNode (k + 1) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ _ hx
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨0, by decide, h0, hx⟩
      · by_cases hle : x ≤ xNode m
        · obtain ⟨k, hk, hbr⟩ := ih (by omega) h0 hle
          exact ⟨k, by omega, hbr⟩
        · exact ⟨m, by omega, by omega, hx⟩
  exact haux (nodes - 1) (by omega) h0 hlast

/-- Scale-agnostic short-box endpoints matching `O08DScale{17,18,19}ShortInt.shortBox`. -/
noncomputable def rowLoGen (q B : ℕ) (bin : ℕ → ℕ) (k a j : ℕ) : ℕ :=
  ∑ i ∈ (range (j + 1)).filter (fun i => i + k ≤ j), i * count q B bin k a i

noncomputable def rowHiGen (q B : ℕ) (bin : ℕ → ℕ) (k a j : ℕ) : ℕ :=
  ∑ i ∈ range (j + 1), (i + k) * count q B bin k a i

noncomputable def shortLoGen (q B : ℕ) (bin : ℕ → ℕ) (a j : ℕ) : ℤ :=
  420 * (rowLoGen q B bin 1 a j : ℤ) - 210 * (rowHiGen q B bin 2 a j : ℤ) +
  140 * (rowLoGen q B bin 3 a j : ℤ) - 105 * (rowHiGen q B bin 4 a j : ℤ) +
  84 * (rowLoGen q B bin 5 a j : ℤ) - 70 * (rowHiGen q B bin 6 a j : ℤ) +
  60 * (rowLoGen q B bin 7 a j : ℤ)

noncomputable def shortHiGen (q B : ℕ) (bin : ℕ → ℕ) (a j : ℕ) : ℤ :=
  420 * (rowHiGen q B bin 1 a j : ℤ) - 210 * (rowLoGen q B bin 2 a j : ℤ) +
  140 * (rowHiGen q B bin 3 a j : ℤ) - 105 * (rowLoGen q B bin 4 a j : ℤ) +
  84 * (rowHiGen q B bin 5 a j : ℤ) - 70 * (rowLoGen q B bin 6 a j : ℤ) +
  60 * (rowHiGen q B bin 7 a j : ℤ)


theorem shortBox16_eq (q B a j : ℕ) :
    (O08DScale16ShortInt.shortBox q B a j).lo = shortLoGen q B O08DScale16Edges.logBin a j ∧
    (O08DScale16ShortInt.shortBox q B a j).hi = shortHiGen q B O08DScale16Edges.logBin a j := by
  simp only [O08DScale16ShortInt.shortBox, O08DScale16Boxes.sum, sum_range_succ, sum_range_zero,
    O08DScale16Boxes.times, O08DScale16ShortInt.coeff, O08DScale16ShortInt.row, shortLoGen, shortHiGen,
    rowLoGen, rowHiGen, show (0 : ℤ) ≤ 420 by decide, show ¬(0 : ℤ) ≤ -210 by decide,
    show (0 : ℤ) ≤ 140 by decide, show ¬(0 : ℤ) ≤ -105 by decide, show (0 : ℤ) ≤ 84 by decide,
    show ¬(0 : ℤ) ≤ -70 by decide, show (0 : ℤ) ≤ 60 by decide, ite_true, ite_false]
  constructor <;> ring

theorem shortBox20_eq (q B a j : ℕ) :
    (O08DScale20ShortInt.shortBox q B a j).lo = shortLoGen q B O08DScale20Edges.logBin a j ∧
    (O08DScale20ShortInt.shortBox q B a j).hi = shortHiGen q B O08DScale20Edges.logBin a j := by
  simp only [O08DScale20ShortInt.shortBox, O08DScale20Boxes.sum, sum_range_succ, sum_range_zero,
    O08DScale20Boxes.times, O08DScale20ShortInt.coeff, O08DScale20ShortInt.row, shortLoGen, shortHiGen,
    rowLoGen, rowHiGen, show (0 : ℤ) ≤ 420 by decide, show ¬(0 : ℤ) ≤ -210 by decide,
    show (0 : ℤ) ≤ 140 by decide, show ¬(0 : ℤ) ≤ -105 by decide, show (0 : ℤ) ≤ 84 by decide,
    show ¬(0 : ℤ) ≤ -70 by decide, show (0 : ℤ) ≤ 60 by decide, ite_true, ite_false]
  constructor <;> ring

theorem shortBox17_eq (q B a j : ℕ) :
    (O08DScale17ShortInt.shortBox q B a j).lo = shortLoGen q B O08DScale17Edges.logBin a j ∧
    (O08DScale17ShortInt.shortBox q B a j).hi = shortHiGen q B O08DScale17Edges.logBin a j := by
  simp only [O08DScale17ShortInt.shortBox, O08DScale17Boxes.sum, sum_range_succ, sum_range_zero,
    O08DScale17Boxes.times, O08DScale17ShortInt.coeff, O08DScale17ShortInt.row, shortLoGen, shortHiGen,
    rowLoGen, rowHiGen, show (0 : ℤ) ≤ 420 by decide, show ¬(0 : ℤ) ≤ -210 by decide,
    show (0 : ℤ) ≤ 140 by decide, show ¬(0 : ℤ) ≤ -105 by decide, show (0 : ℤ) ≤ 84 by decide,
    show ¬(0 : ℤ) ≤ -70 by decide, show (0 : ℤ) ≤ 60 by decide, ite_true, ite_false]
  constructor <;> ring

theorem shortBox18_eq (q B a j : ℕ) :
    (O08DScale18ShortInt.shortBox q B a j).lo = shortLoGen q B O08DScale18Edges.logBin a j ∧
    (O08DScale18ShortInt.shortBox q B a j).hi = shortHiGen q B O08DScale18Edges.logBin a j := by
  simp only [O08DScale18ShortInt.shortBox, O08DScale18Boxes.sum, sum_range_succ, sum_range_zero,
    O08DScale18Boxes.times, O08DScale18ShortInt.coeff, O08DScale18ShortInt.row, shortLoGen, shortHiGen,
    rowLoGen, rowHiGen, show (0 : ℤ) ≤ 420 by decide, show ¬(0 : ℤ) ≤ -210 by decide,
    show (0 : ℤ) ≤ 140 by decide, show ¬(0 : ℤ) ≤ -105 by decide, show (0 : ℤ) ≤ 84 by decide,
    show ¬(0 : ℤ) ≤ -70 by decide, show (0 : ℤ) ≤ 60 by decide, ite_true, ite_false]
  constructor <;> ring

theorem shortBox19_eq (q B a j : ℕ) :
    (O08DScale19ShortInt.shortBox q B a j).lo = shortLoGen q B O08DScale19Edges.logBin a j ∧
    (O08DScale19ShortInt.shortBox q B a j).hi = shortHiGen q B O08DScale19Edges.logBin a j := by
  simp only [O08DScale19ShortInt.shortBox, O08DScale19Boxes.sum, sum_range_succ, sum_range_zero,
    O08DScale19Boxes.times, O08DScale19ShortInt.coeff, O08DScale19ShortInt.row, shortLoGen, shortHiGen,
    rowLoGen, rowHiGen, show (0 : ℤ) ≤ 420 by decide, show ¬(0 : ℤ) ≤ -210 by decide,
    show (0 : ℤ) ≤ 140 by decide, show ¬(0 : ℤ) ≤ -105 by decide, show (0 : ℤ) ≤ 84 by decide,
    show ¬(0 : ℤ) ≤ -70 by decide, show (0 : ℤ) ≤ 60 by decide, ite_true, ite_false]
  constructor <;> ring

theorem count_le_scalar {q B k a b0 i : ℕ} (bin : ℕ → ℕ)
    (hge : ∀ at0 : O08DAtomTuples.Atom B, b0 ≤ bin (O08DAtomTuples.value at0)) :
    count q B bin k a (k * b0 + i) ≤ (O08DCountPoly.sp B (fun m => bin m - b0) k).coeff i := by
  rw [← O08DCountPoly.count_shift bin hge, O08DCountPoly.sp_coeff]
  rw [count_tuples, count_tuples]
  apply Finset.sum_le_sum
  intro t _; split_ifs <;> omega

theorem shortBox_abs_of_scalar {q B φ b0 j capVal : ℕ} (bin : ℕ → ℕ)
    (hfit : (φ : ℤ) * (1089 * (((j + 1) * (j + 7) * capVal : ℕ) : ℤ)) < (2 ^ 86 : ℤ))
    (hge : ∀ at0 : O08DAtomTuples.Atom B, b0 ≤ bin (O08DAtomTuples.value at0))
    (hcap : ∀ k, 1 ≤ k → k ≤ 7 → ∀ t, k * b0 + t ≤ j → (O08DCountPoly.sp B (fun m => bin m - b0) k).coeff t < capVal)
    (a : ℕ) :
    |(φ : ℤ) * shortLoGen q B bin a j| < (2 ^ 86 : ℤ) ∧
    |(φ : ℤ) * shortHiGen q B bin a j| < (2 ^ 86 : ℤ) := by
  have hlo : ∀ k, 1 ≤ k → k ≤ 7 → rowLoGen q B bin k a j ≤ rowHiGen q B bin k a j := fun k _ _ => by
    unfold rowLoGen rowHiGen
    calc ∑ i ∈ (range (j + 1)).filter (fun i => i + k ≤ j), i * count q B bin k a i
        ≤ ∑ i ∈ range (j + 1), i * count q B bin k a i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ i ∈ range (j + 1), (i + k) * count q B bin k a i :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by omega)
  have hhi : ∀ k, 1 ≤ k → k ≤ 7 → rowHiGen q B bin k a j ≤ (j + 1) * (j + 7) * capVal := fun k hk1 hk7 => by
    unfold rowHiGen
    have hterm : ∀ i ∈ range (j + 1), (i + k) * count q B bin k a i ≤ (j + 7) * capVal := by
      intro i hi
      have hi' := mem_range.mp hi
      have hc : count q B bin k a i ≤ capVal := by
        by_cases hlt : i < k * b0
        · rw [O08DCountPoly.count_zero_of_lt bin hge hlt]; exact Nat.zero_le _
        · have heq : i = k * b0 + (i - k * b0) := by omega
          rw [heq]
          exact (count_le_scalar bin hge).trans (hcap k hk1 hk7 (i - k * b0) (by omega)).le
      exact Nat.mul_le_mul (by omega) hc
    have hsum := Finset.sum_le_card_nsmul (range (j + 1)) _ ((j + 7) * capVal) hterm
    simp only [card_range, smul_eq_mul] at hsum
    simpa [Nat.mul_assoc] using hsum
  have := shortBox_abs_lt hfit (fun k => rowLoGen q B bin k a j) (fun k => rowHiGen q B bin k a j) hlo hhi
  simpa [shortLoGen, shortHiGen] using this

/-- Unbiased `stride4` minus its bias word casts cleanly in `ZMod (2^(96*nodes))`! -/
theorem stride4_unbias_sub_cast {q B sz start nodes blocks deg origin top k n z : ℕ}
    (hk : 1 ≤ k) (hb : blocks ≤ 7000000) (hrange : start + nodes ≤ blocks) (hdeg : nodes ≤ 2 ^ deg)
    (hs : k ≤ 4 * start) (bin : ℕ → ℕ) (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hge : ∀ at0 : O08DAtomTuples.Atom B, origin ≤ bin (O08DAtomTuples.value at0))
    (hle : ∀ at0 : O08DAtomTuples.Atom B, bin (O08DAtomTuples.value at0) ≤ top)
    (hcov : ∀ i < nodes, 4 * (start + i) + 1 - k * origin ≤ n ∨ k * (top - origin) < n)
    (hbd : ∀ t < n, |∑ c ∈ range sz, sgn c * (count q B bin k (res c) (k * origin + t) : ℤ)| < (2 ^ 23 : ℤ))
    (hz : ((z : ℕ) : ZMod (2 ^ (24 * n))) =
      ∑ t ∈ range n, ((∑ c ∈ range sz, sgn c * (count q B bin k (res c) (k * origin + t) : ℤ)) : ZMod (2 ^ (24 * n))) *
        ((2 ^ 24 : ℕ) : ZMod (2 ^ (24 * n))) ^ t) :
    let u := md (24 * n) (z + ones 24 n * 2 ^ 23)
    let L := stride4 start nodes blocks deg (k * origin) k 0 u
    let U := stride4 start nodes blocks deg (k * origin) 0 k u
    let bL := stride4 start nodes blocks deg (k * origin) k 0 (ones 24 n * 2 ^ 23)
    let bU := stride4 start nodes blocks deg (k * origin) 0 k (ones 24 n * 2 ^ 23)
    ((L : ℕ) : ZMod (2 ^ (96 * nodes))) - ((bL : ℕ) : ZMod (2 ^ (96 * nodes))) =
      ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) *
        (∑ i ∈ range nodes, ((rowLoGen q B bin k (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) *
          ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) ∧
    ((U : ℕ) : ZMod (2 ^ (96 * nodes))) - ((bU : ℕ) : ZMod (2 ^ (96 * nodes))) =
      ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) *
        (∑ i ∈ range nodes, ((rowHiGen q B bin k (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) *
          ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) := by
  let f : ℕ → ℤ := fun t => ∑ c ∈ range sz, sgn c * (count q B bin k (res c) (k * origin + t) : ℤ)
  let g : ℕ → ℕ := fun t => (f t + (2 ^ 23 : ℤ)).toNat
  have hz' : ((z : ℕ) : ZMod (2 ^ (24 * n))) =
      ∑ t ∈ range n, (f t : ZMod (2 ^ (24 * n))) * ((2 ^ 24 : ℕ) : ZMod (2 ^ (24 * n))) ^ t := by
    simpa only [f, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hz
  have hu : md (24 * n) (z + ones 24 n * 2 ^ 23) = packed 24 n g :=
    O08DFourier.unbias_eq (by decide) (by decide) hbd hz'
  have hgfit : Fits 24 n g := fun t ht => by
    have := abs_lt.mp (hbd t ht); dsimp only [g, f]; omega
  have hbfit : Fits 24 n (fun _ => 2 ^ 23) := fun _ _ => (by decide : 2 ^ 23 < 2 ^ 24)
  have hbone : ones 24 n * 2 ^ 23 = packed 24 n (fun _ => 2 ^ 23) := constant_eq 24 n (2 ^ 23) (by decide)
  have hL := stride4_ok (o := k * origin) (e := 0) hb hrange hdeg hs g hgfit
  have hU := stride4_ok (o := k * origin) (e := k) hb hrange hdeg (Nat.zero_le _) g hgfit
  have hbL := stride4_ok (o := k * origin) (e := 0) hb hrange hdeg hs (fun _ => 2 ^ 23) hbfit
  have hbU := stride4_ok (o := k * origin) (e := k) hb hrange hdeg (Nat.zero_le _) (fun _ => 2 ^ 23) hbfit
  dsimp only
  rw [hu, hbone, hL, hU, hbL, hbU]
  constructor
  · simp only [packed, O08DWords.word, Nat.cast_sum, Nat.cast_mul]
    simp_rw [Nat.cast_pow (2 ^ 96)]
    rw [← Finset.sum_sub_distrib]
    trans ∑ i ∈ range nodes,
        ((∑ c ∈ range sz, sgn c * (rowLoGen q B bin k (res c) (4 * (start + i)) : ℤ)) : ZMod (2 ^ (96 * nodes))) *
        ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i
    · apply Finset.sum_congr rfl; intro i hi
      have hi' := mem_range.mp hi
      rw [← sub_mul]
      congr 1
      have hru := requested_unbias_int (o := k * origin) (s := k) (e := 0) (n := n) (B := 2 ^ 23)
        (j := 4 * (start + i)) (z := f) hbd
      have hsub : ((requested (k * origin) k 0 n g (4 * (start + i)) : ℕ) : ℤ) -
          ((requested (k * origin) k 0 n (fun _ => 2 ^ 23) (4 * (start + i)) : ℕ) : ℤ) =
          ∑ t ∈ range (min (4 * (start + i) + 1 - (k * origin + k)) n), ((k * origin + 0 + t : ℕ) : ℤ) * f t :=
        sub_eq_of_eq_add hru
      have hswap : ∑ t ∈ range (min (4 * (start + i) + 1 - (k * origin + k)) n), ((k * origin + 0 + t : ℕ) : ℤ) * f t =
          ∑ c ∈ range sz, sgn c * (rowLoGen q B bin k (res c) (4 * (start + i)) : ℤ) := by
        simp only [f, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        have hcovL : 4 * (start + i) + 1 - (k * origin + k) ≤ n ∨ k * (top - origin) < n := by
          rcases hcov i hi' with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr h2
        have hreq := requested_lo_eq (q := q) (B := B) (a := res c) (j := 4 * (start + i)) hk bin hge hle hcovL
        change _ = sgn c * ((∑ i0 ∈ (range (4 * (start + i) + 1)).filter (fun i0 => i0 + k ≤ 4 * (start + i)),
            i0 * count q B bin k (res c) i0 : ℕ) : ℤ)
        rw [← hreq, requested]
        push_cast; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _; ring
      rw [hswap] at hsub
      have := congrArg (Int.cast (R := ZMod (2 ^ (96 * nodes)))) hsub
      simpa using this
    · simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro i _; ring
  · simp only [packed, O08DWords.word, Nat.cast_sum, Nat.cast_mul]
    simp_rw [Nat.cast_pow (2 ^ 96)]
    rw [← Finset.sum_sub_distrib]
    trans ∑ i ∈ range nodes,
        ((∑ c ∈ range sz, sgn c * (rowHiGen q B bin k (res c) (4 * (start + i)) : ℤ)) : ZMod (2 ^ (96 * nodes))) *
        ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i
    · apply Finset.sum_congr rfl; intro i hi
      have hi' := mem_range.mp hi
      rw [← sub_mul]
      congr 1
      have hru := requested_unbias_int (o := k * origin) (s := 0) (e := k) (n := n) (B := 2 ^ 23)
        (j := 4 * (start + i)) (z := f) hbd
      have hsub : ((requested (k * origin) 0 k n g (4 * (start + i)) : ℕ) : ℤ) -
          ((requested (k * origin) 0 k n (fun _ => 2 ^ 23) (4 * (start + i)) : ℕ) : ℤ) =
          ∑ t ∈ range (min (4 * (start + i) + 1 - (k * origin + 0)) n), ((k * origin + k + t : ℕ) : ℤ) * f t :=
        sub_eq_of_eq_add hru
      have hswap : ∑ t ∈ range (min (4 * (start + i) + 1 - (k * origin + 0)) n), ((k * origin + k + t : ℕ) : ℤ) * f t =
          ∑ c ∈ range sz, sgn c * (rowHiGen q B bin k (res c) (4 * (start + i)) : ℤ) := by
        simp only [f, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        have hreq := requested_hi_eq (q := q) (B := B) (a := res c) (j := 4 * (start + i)) hk bin hge hle (hcov i hi')
        change _ = sgn c * ((∑ i0 ∈ range (4 * (start + i) + 1),
            (i0 + k) * count q B bin k (res c) i0 : ℕ) : ℤ)
        rw [← hreq, requested]
        push_cast; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _; ring
      rw [hswap] at hsub
      have := congrArg (Int.cast (R := ZMod (2 ^ (96 * nodes)))) hsub
      simpa using this
    · simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro i _; ring

/-- Full coordinate bridge: combines `L1..U7` via `combineNode` against shared `(biasLo, biasHi)`! -/
private theorem lin7_sum {R : Type} [CommRing R] {ι : Type} (s : Finset ι)
    (a1 a2 a3 a4 a5 a6 a7 : ι → R) :
    420 * (∑ i ∈ s, a1 i) - 210 * (∑ i ∈ s, a2 i) + 140 * (∑ i ∈ s, a3 i) - 105 * (∑ i ∈ s, a4 i) +
      84 * (∑ i ∈ s, a5 i) - 70 * (∑ i ∈ s, a6 i) + 60 * (∑ i ∈ s, a7 i) =
    ∑ i ∈ s, (420 * a1 i - 210 * a2 i + 140 * a3 i - 105 * a4 i + 84 * a5 i - 70 * a6 i + 60 * a7 i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

theorem coord_combine_cast {q B sz start nodes : ℕ}
    (bin : ℕ → ℕ) (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    {biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
      bL1 bU1 bL2 bU2 bL3 bU3 bL4 bU4 bL5 bU5 bL6 bU6 bL7 bU7 : ℕ}
    (hbiasLo : ((biasLo : ℕ) : ZMod (2 ^ (96 * nodes))) =
      420 * bL1 - 210 * bU2 + 140 * bL3 - 105 * bU4 + 84 * bL5 - 70 * bU6 + 60 * bL7)
    (hbiasHi : ((biasHi : ℕ) : ZMod (2 ^ (96 * nodes))) =
      420 * bU1 - 210 * bL2 + 140 * bU3 - 105 * bL4 + 84 * bU5 - 70 * bL6 + 60 * bU7)
    (h1 : ((L1 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL1 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 1 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U1 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU1 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 1 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h2 : ((L2 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL2 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 2 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U2 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU2 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 2 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h3 : ((L3 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL3 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 3 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U3 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU3 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 3 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h4 : ((L4 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL4 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 4 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U4 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU4 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 4 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h5 : ((L5 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL5 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 5 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U5 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU5 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 5 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h6 : ((L6 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL6 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 6 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U6 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU6 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 6 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h7 : ((L7 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL7 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 7 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U7 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU7 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 7 (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) :
    let p := combineNode nodes biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
    ((p.1 : ℕ) : ZMod (2 ^ (96 * nodes))) =
      ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) *
        (∑ i ∈ range nodes, ((shortLoGen q B bin (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) *
          ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) ∧
    ((p.2 : ℕ) : ZMod (2 ^ (96 * nodes))) =
      ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) *
        (∑ i ∈ range nodes, ((shortHiGen q B bin (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) *
          ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) := by
  obtain ⟨hc1, hc2⟩ := combineNode_cast nodes biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
  dsimp only
  constructor
  · rw [hc1, hbiasLo]
    have rearr : (420 * (L1 : ZMod (2 ^ (96 * nodes))) - 210 * U2 + 140 * L3 - 105 * U4 + 84 * L5 - 70 * U6 + 60 * L7) -
        (420 * bL1 - 210 * bU2 + 140 * bL3 - 105 * bU4 + 84 * bL5 - 70 * bU6 + 60 * bL7) =
        420 * (L1 - bL1) - 210 * (U2 - bU2) + 140 * (L3 - bL3) - 105 * (U4 - bU4) +
        84 * (L5 - bL5) - 70 * (U6 - bU6) + 60 * (L7 - bL7) := by ring
    rw [rearr, h1.1, h2.2, h3.1, h4.2, h5.1, h6.2, h7.1, lin7_sum]
    apply Finset.sum_congr rfl; intro c _
    have hfac : ∀ a1 a2 a3 a4 a5 a6 a7 s : ZMod (2 ^ (96 * nodes)),
        420 * (s * a1) - 210 * (s * a2) + 140 * (s * a3) - 105 * (s * a4) +
          84 * (s * a5) - 70 * (s * a6) + 60 * (s * a7) =
        s * (420 * a1 - 210 * a2 + 140 * a3 - 105 * a4 + 84 * a5 - 70 * a6 + 60 * a7) := by
      intro _ _ _ _ _ _ _ _; ring
    rw [hfac, lin7_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _
    simp only [shortLoGen, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  · rw [hc2, hbiasHi]
    have rearr : (420 * (U1 : ZMod (2 ^ (96 * nodes))) - 210 * L2 + 140 * U3 - 105 * L4 + 84 * U5 - 70 * L6 + 60 * U7) -
        (420 * bU1 - 210 * bL2 + 140 * bU3 - 105 * bL4 + 84 * bU5 - 70 * bL6 + 60 * bU7) =
        420 * (U1 - bU1) - 210 * (L2 - bL2) + 140 * (U3 - bU3) - 105 * (L4 - bL4) +
        84 * (U5 - bU5) - 70 * (L6 - bL6) + 60 * (U7 - bU7) := by ring
    rw [rearr, h1.2, h2.1, h3.2, h4.1, h5.2, h6.1, h7.2, lin7_sum]
    apply Finset.sum_congr rfl; intro c _
    have hfac : ∀ a1 a2 a3 a4 a5 a6 a7 s : ZMod (2 ^ (96 * nodes)),
        420 * (s * a1) - 210 * (s * a2) + 140 * (s * a3) - 105 * (s * a4) +
          84 * (s * a5) - 70 * (s * a6) + 60 * (s * a7) =
        s * (420 * a1 - 210 * a2 + 140 * a3 - 105 * a4 + 84 * a5 - 70 * a6 + 60 * a7) := by
      intro _ _ _ _ _ _ _ _; ring
    rw [hfac, lin7_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _
    simp only [shortHiGen, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring

/-- Universal master interval bridge for ALL 5 scales, `dj ∈ {1, 4}`, and BOTH `q ∣ W` and `q ∤ W`! -/
theorem interval_of_allLe {s shMul q E E0 a nodes : ℕ}
    {xNode jNode nzNode sumLogNode : ℕ → ℕ} {cNode : ℕ → O08DScale17Boxes.Box} {shLo shHi : ℕ → ℤ}
    (hs : 0 < s) (hsh : 0 < shMul) (hq : 0 < q) (h2 : 2 ≤ nodes)
    (hstart : xNode 0 ≤ 10 ^ 10) (hend : 10 ^ 11 ≤ xNode (nodes - 1))
    (hsound : ∀ k < nodes,
      O08DScale17Boxes.Contains
        (O08DIntegerNode.boxWith s shMul q E E0 (jNode k) (nzNode k) (sumLogNode k) (shLo k) (shHi k) (cNode k))
        ((O08DIntegerNode.den s q : ℝ) * O08DIntegerNode.psi q a (xNode k)))
    (habs : ∀ k < nodes, |(q.totient : ℤ) * shLo k| < (2 ^ 86 : ℤ) ∧ |(q.totient : ℤ) * shHi k| < (2 ^ 86 : ℤ))
    {loTab hiTab shLoW shHiW : ℕ}
    (hloTab : loTab = packed 96 (nodes - 1) (fun k =>
      clamp95 (O08DIntegerNode.targetLo s shMul q E E0 (jNode k) (nzNode k) (sumLogNode k)
        (xNode (k + 1)) (xNode k) (cNode k).lo)))
    (hhiTab : hiTab = packed 96 (nodes - 1) (fun k =>
      clamp95 (O08DIntegerNode.targetHi s shMul q E E0 (jNode (k + 1)) (nzNode (k + 1)) (sumLogNode (k + 1))
        (xNode k) (cNode (k + 1)).hi)))
    (hshLoW : shLoW = packed 96 nodes (fun k => ((q.totient : ℤ) * shLo k + (2 ^ 86 : ℤ)).toNat))
    (hshHiW : shHiW = packed 96 nodes (fun k => ((q.totient : ℤ) * shHi k + (2 ^ 86 : ℤ)).toNat))
    (hLo : O08DCompare.allLe (nodes - 1) loTab (md (96 * (nodes - 1)) shLoW) = true)
    (hHi : O08DCompare.allLe (nodes - 1) (shHiW >>> 96) hiTab = true)
    {x : ℕ} (hx10 : 10 ^ 10 ≤ x) (hx11 : x ≤ 10 ^ 11) :
    |O08DIntegerNode.psi q a x - (x : ℝ) / (q.totient : ℝ)| ≤ 4 * √(x : ℝ) := by
  have h1 : 1 ≤ nodes := by omega
  obtain ⟨k, hk, hlx, hxu⟩ := exists_node_bracket h2 (hstart.trans hx10) (hx11.trans hend)
  have hshLoFit : Fits 96 nodes (fun i => ((q.totient : ℤ) * shLo i + (2 ^ 86 : ℤ)).toNat) := fun i hi => by
    have := abs_lt.mp (habs i hi).1; dsimp only; omega
  have hshHiFit : Fits 96 nodes (fun i => ((q.totient : ℤ) * shHi i + (2 ^ 86 : ℤ)).toNat) := fun i hi => by
    have := abs_lt.mp (habs i hi).2; dsimp only; omega
  have hshLoHalf : ∀ i < nodes - 1, ((q.totient : ℤ) * shLo i + (2 ^ 86 : ℤ)).toNat < O08DCompare.half := fun i hi => by
    have := abs_lt.mp (habs i (by omega)).1; change _ < 2 ^ 95; omega
  have hshHiHalf : ∀ i < nodes - 1, ((q.totient : ℤ) * shHi (i + 1) + (2 ^ 86 : ℤ)).toNat < O08DCompare.half := fun i hi => by
    have := abs_lt.mp (habs (i + 1) (by omega)).2; change _ < 2 ^ 95; omega
  rw [hloTab, hshLoW, packed_trunc_96 h1 _ hshLoFit] at hLo
  rw [hhiTab, hshHiW, packed_tail_96 h1 _ hshHiFit] at hHi
  have hlo_k := O08DCompare.of_allLe (fun i _ => clamp95_lt _) hshLoHalf hLo hk
  have hhi_k := O08DCompare.of_allLe hshHiHalf (fun i _ => clamp95_lt _) hHi hk
  have hTLo := le_of_clamp95_le (habs k (by omega)).1 hlo_k
  have hTHi := le_of_le_clamp95 (habs (k + 1) (by omega)).2 hhi_k
  have hsL := (hsound k (by omega)).1
  have hsU := (hsound (k + 1) (by omega)).2
  exact O08DIntegerNode.interpolate_int hs hsh hq hlx hxu hx10 hx11 hsL hsU hTLo hTHi

end O08DShortBridge
end

section
namespace O08DStride4Fast
open Finset O08DWords O08DLanes O08DCompact O08DStride4 O08DPrefix O08DFourData O08DFourLaw O08DIndexed

private theorem packed_split (w m n : ℕ) (f : ℕ → ℕ) :
    packed w (m + n) f = packed w m f + (2 ^ w) ^ m * packed w n (fun j => f (m + j)) :=
  O08DWords.split (2 ^ w) m n f

def fastLet (w x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, stripe, acc =>
    let wk := w <<< k
    bindN (((x >>> wk) &&& ((stripe <<< wk) - stripe)) <<< wk) fun u =>
    bindN (stripe + (stripe <<< wk)) fun stripe' =>
    bindN (2 * acc + u) fun acc' =>
    fastLet w x k stripe' acc'

private theorem ones_double (w n : ℕ) (hw : 0 < w) :
    ones (2 * w) n + (ones (2 * w) n <<< w) = ones w (2 * n) := by
  have h2w : 0 < 2 * w := by omega
  rw [ones_eq (2 * w) n h2w, ones_eq w (2 * n) hw, Nat.shiftLeft_eq]
  have h1 : ∀ m, packed (2 * w) m (fun _ => 1) + packed (2 * w) m (fun _ => 1) * 2 ^ w =
      packed w (2 * m) (fun _ => 1) := by
    intro m; induction m with
    | zero => simp [packed, word]
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, packed_split (2 * w) m 1, packed_split w (2 * m) 2]
      simp only [packed, word, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
        Nat.zero_add, one_mul, mul_one] at ih ⊢
      have hp1 : (2 ^ (2 * w)) ^ m = (2 ^ w) ^ (2 * m) := by rw [← pow_mul, ← pow_mul]; ring_nf
      rw [hp1]; linarith
  exact h1 n

private theorem fast_sum (d w x : ℕ) :
    fast d w x = ∑ j ∈ range d, 2 ^ j * upperDigits (d - 1 - j) (w * 2 ^ j) x := by
  induction d generalizing w with
  | zero => simp [fast]
  | succ d ih =>
    rw [fast, ih (2 * w), Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul, mul_one]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [← mul_assoc, ← pow_succ']
    have h1 : d - (j + 1) = d - 1 - j := by omega
    have h2 : 2 * w * 2 ^ j = w * 2 ^ (j + 1) := by rw [pow_succ]; ring
    rw [h1, h2]

private theorem fastLet_sum (w x : ℕ) (hw : 0 < w) :
    ∀ k m acc,
      fastLet w x k (ones (w * 2 ^ k) (2 ^ m)) acc =
        2 ^ k * acc + ∑ j ∈ range k, 2 ^ j * upperDigits (m + (k - 1 - j)) (w * 2 ^ j) x
  | 0, m, acc => by simp [fastLet]
  | k + 1, m, acc => by
    unfold fastLet; simp only [bindN_eq]
    have hwk : w <<< k = w * 2 ^ k := Nat.shiftLeft_eq w k
    have hwk_pos : 0 < w * 2 ^ k := Nat.mul_pos hw (Nat.two_pow_pos k)
    have hw2 : w * 2 ^ (k + 1) = 2 * (w * 2 ^ k) := by rw [pow_succ]; ring
    have hstripe : ones (w * 2 ^ (k + 1)) (2 ^ m) + (ones (w * 2 ^ (k + 1)) (2 ^ m) <<< (w <<< k)) =
        ones (w * 2 ^ k) (2 ^ (m + 1)) := by
      rw [hwk, hw2, ones_double (w * 2 ^ k) (2 ^ m) hwk_pos, show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ]; ring]
    have hu : ((x >>> (w <<< k)) &&& ((ones (w * 2 ^ (k + 1)) (2 ^ m) <<< (w <<< k)) - ones (w * 2 ^ (k + 1)) (2 ^ m))) <<< (w <<< k) =
        upperDigits m (w * 2 ^ k) x := by
      unfold upperDigits
      rw [repetitions_ok (2 * (w * 2 ^ k)) m (by omega), ← hw2, hwk]
    rw [hstripe, hu, fastLet_sum w x hw k (m + 1) _]
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero]
    have hsub : ∀ j ∈ range k, m + 1 + (k - 1 - j) = m + (k - j) := fun j hj => by
      have := mem_range.mp hj; omega
    have hsum : ∑ j ∈ range k, 2 ^ j * upperDigits (m + 1 + (k - 1 - j)) (w * 2 ^ j) x =
        ∑ j ∈ range k, 2 ^ j * upperDigits (m + (k - j)) (w * 2 ^ j) x :=
      Finset.sum_congr rfl fun j hj => by rw [hsub j hj]
    rw [hsum, pow_succ]
    ring

theorem fastLet_eq (w x d : ℕ) (hw : 0 < w) : fastLet w x d 1 0 = fast d w x := by
  have h1 : ones (w * 2 ^ d) (2 ^ 0) = 1 := by
    rw [pow_zero, ones_eq _ 1 (Nat.mul_pos hw (Nat.two_pow_pos d))]
    simp [packed, word]
  rw [← h1, fastLet_sum w x hw d 0 0, fast_sum]
  simp

def prefixLet (n x : ℕ) : ℕ :=
  bindN x fun x =>
  let r1 := 79228162514264337593543950335
  (((x % r1) <<< (96 * n)) - x) / r1

theorem prefixLet_eq (n x : ℕ) : prefixLet n x = prefixWord n x := by
  unfold prefixLet; rw [bindN_eq]; rfl

/-! ### Low-head scalar sums modulo `(2^96 - 1)^2` -/

private theorem lane_sub_24 (m r x : ℕ) (hr : r < 4) :
    (lane 96 m x >>> (24 * r)) % 2 ^ 24 = lane 24 (4 * m + r) x := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < 24
  · have h1 : 24 * r + j < 96 := by omega
    have h2 : 96 * m + (24 * r + j) = 24 * (4 * m + r) + j := by ring
    simp [hj, h1, h2]
  · simp [hj]

private theorem residue_word_24 (L r x : ℕ) (hr : r < 4) :
    ((x >>> (24 * r)) &&& O08DW96.mask96 L 24) = packed 96 L (fun m => lane 24 (4 * m + r) x) := by
  have ml : ∀ i < L, (2 : ℕ) ^ 24 - 1 < 2 ^ 96 := fun _ _ => by decide
  apply extWord (by decide)
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by rw [O08DW96.mask96_eq _ _ (by decide)]; exact word_bound _ _ _ (by decide) ml)
  · exact fun i _ => (Nat.mod_lt _ (by decide : 0 < 2 ^ 24)).trans (by decide)
  · intro i hi
    rw [lane_shift_mask (k := 24) (s := 24 * r) (by omega)
      (by rw [O08DW96.mask96_eq _ _ (by decide)]; exact lane_word 96 L _ ml hi)]
    exact lane_sub_24 i r x hr

private theorem pow_expand (u m : ℕ) : ∃ c, (u + 1) ^ m = 1 + m * u + u * u * c := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨m + c * u + c, by rw [pow_succ, hc]; ring⟩

private theorem mod_square_96 (L : ℕ) (h : ℕ → ℕ)
    (small : total h L + (2 ^ 96 - 1) * total (fun m => m * h m) L < (2 ^ 96 - 1) * (2 ^ 96 - 1)) :
    packed 96 L h % ((2 ^ 96 - 1) * (2 ^ 96 - 1)) =
      total h L + (2 ^ 96 - 1) * total (fun m => m * h m) L := by
  have e : (2 : ℕ) ^ 96 = (2 ^ 96 - 1) + 1 := by decide
  choose c hc using pow_expand (2 ^ 96 - 1)
  have eq : packed 96 L h = total h L + (2 ^ 96 - 1) * total (fun m => m * h m) L +
      (2 ^ 96 - 1) * (2 ^ 96 - 1) * (∑ m ∈ range L, h m * c m) := by
    simp only [packed, word, total, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl; intro m _
    rw [e, Nat.add_sub_cancel, hc m]; ring
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

private theorem regroup4 (F : ℕ → ℕ) (L : ℕ) :
    ∑ t ∈ range (4 * L), F t = ∑ m ∈ range L, (F (4 * m) + F (4 * m + 1) + F (4 * m + 2) + F (4 * m + 3)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show 4 * (L + 1) = 4 * L + 4 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ (n := L)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.add_zero]

private theorem sum_cut (F : ℕ → ℕ) {c l : ℕ} (hc : c ≤ l) :
    ∑ t ∈ range l, (if t < c then F t else 0) = ∑ t ∈ range c, F t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [Finset.sum_range_add]
  have z : ∑ t ∈ range d, (if c + t < c then F (c + t) else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => by simp
  rw [z, Nat.add_zero]
  exact sum_congr rfl fun t ht => by simp [mem_range.mp ht]

def lowC0Let (o e n cutN raw : ℕ) : ℕ :=
  if cutN = 0 then 0 else
  let L := (cutN + 3) / 4
  let u := (1 <<< 96) - 1
  let uu := u * u
  bindN (if cutN = n then raw else raw &&& ((1 <<< (24 * cutN)) - 1)) fun xl =>
  bindN (O08DW96.mask96 L 24) fun m =>
  bindN ((xl &&& m) % uu) fun a0 =>
  bindN (((xl >>> 24) &&& m) % uu) fun a1 =>
  bindN (((xl >>> 48) &&& m) % uu) fun a2 =>
  bindN (((xl >>> 72) &&& m) % uu) fun a3 =>
  bindN (a0 % u) fun s0 => bindN (a1 % u) fun s1 => bindN (a2 % u) fun s2 => bindN (a3 % u) fun s3 =>
  let q0 := a0 / u; let q1 := a1 / u; let q2 := a2 / u; let q3 := a3 / u
  let S0 := (s0 + s1) + (s2 + s3)
  let M0 := 4 * ((q0 + q1) + (q2 + q3)) + (s1 + (2 * s2 + 3 * s3))
  (o + e) * S0 + M0

theorem lowC0Let_eq {o e n cutN : ℕ} (hcut : cutN ≤ n) (hcap : cutN ≤ 25000000)
    (f : ℕ → ℕ) (fit : Fits 24 n f) :
    lowC0Let o e n cutN (packed 24 n f) = ∑ t ∈ range cutN, (o + e + t) * f t := by
  unfold lowC0Let
  by_cases hz : cutN = 0
  · subst hz; simp
  rw [ite_eq_right hz]; simp only [bindN_eq]
  have hu : (1 <<< 96) - 1 = 2 ^ 96 - 1 := by rw [Nat.one_shiftLeft]
  have hupos : 0 < 2 ^ 96 - 1 := by decide
  set L := (cutN + 3) / 4 with hLdef
  have hL4 : cutN ≤ 4 * L := by omega
  have hLcap : L ≤ 6250001 := by omega
  have hxl : (if cutN = n then packed 24 n f else packed 24 n f &&& ((1 <<< (24 * cutN)) - 1)) =
      packed 24 cutN f := by
    split_ifs with heq
    · subst heq; rfl
    · rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, ← Nat.one_shiftLeft]
      have hsp := packed_split 24 cutN (n - cutN) f
      rw [Nat.add_sub_of_le hcut] at hsp
      rw [hsp, Nat.one_shiftLeft, pow_mul, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by rw [← pow_mul]; exact packed_bound f (fun i hi => fit i (by omega)))]
  have hlane (t : ℕ) : lane 24 t (packed 24 cutN f) = if t < cutN then f t else 0 := by
    by_cases ht : t < cutN
    · rw [ite_eq_left ht]; exact lane_word 24 cutN f (fun i hi => fit i (by omega)) ht
    · rw [ite_eq_right ht]
      have big : packed 24 cutN f < 2 ^ (24 * t) :=
        (packed_bound f (fun i hi => fit i (by omega))).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 24 (Nat.le_of_not_lt ht)))
      simp [lane, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt big]
  have hres (r : ℕ) (hr : r < 4) :
      let hr_fn : ℕ → ℕ := fun m => if 4 * m + r < cutN then f (4 * m + r) else 0
      ((packed 24 cutN f >>> (24 * r)) &&& O08DW96.mask96 L 24) % ((2 ^ 96 - 1) * (2 ^ 96 - 1)) =
        total hr_fn L + (2 ^ 96 - 1) * total (fun m => m * hr_fn m) L ∧
      total hr_fn L < 2 ^ 96 - 1 := by
    intro hr_fn
    have hft : ∀ m < L, hr_fn m < 2 ^ 24 := fun m _ => by
      dsimp only [hr_fn]; split_ifs with h
      · exact fit _ (by omega)
      · decide
    have htot1 : total hr_fn L ≤ L * 2 ^ 24 := by
      calc total hr_fn L = ∑ m ∈ range L, hr_fn m := rfl
        _ ≤ ∑ _m ∈ range L, 2 ^ 24 := Finset.sum_le_sum fun m hm => (hft m (mem_range.mp hm)).le
        _ = L * 2 ^ 24 := by simp
    have htot2 : total (fun m => m * hr_fn m) L ≤ L * (L * 2 ^ 24) := by
      calc total (fun m => m * hr_fn m) L = ∑ m ∈ range L, m * hr_fn m := rfl
        _ ≤ ∑ _m ∈ range L, L * 2 ^ 24 := Finset.sum_le_sum fun m hm =>
            Nat.mul_le_mul (mem_range.mp hm).le (hft m (mem_range.mp hm)).le
        _ = L * (L * 2 ^ 24) := by simp
    have hlt1 : total hr_fn L < 2 ^ 96 - 1 := by
      have : L * 2 ^ 24 ≤ 6250001 * 2 ^ 24 := Nat.mul_le_mul_right _ hLcap
      have : 6250001 * 2 ^ 24 < 2 ^ 96 - 1 := by decide
      omega
    have hlt2 : total (fun m => m * hr_fn m) L < 2 ^ 96 - 1 := by
      have h1 : L * (L * 2 ^ 24) ≤ 6250001 * (6250001 * 2 ^ 24) :=
        Nat.mul_le_mul hLcap (Nat.mul_le_mul_right _ hLcap)
      have h2 : 6250001 * (6250001 * 2 ^ 24) < 2 ^ 96 - 1 := by decide
      omega
    have hsm : total hr_fn L + (2 ^ 96 - 1) * total (fun m => m * hr_fn m) L < (2 ^ 96 - 1) * (2 ^ 96 - 1) := by
      have h1 : total (fun m => m * hr_fn m) L + 1 ≤ 2 ^ 96 - 1 := hlt2
      have h2 := Nat.mul_le_mul_left (2 ^ 96 - 1) h1
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    have hrw := residue_word_24 L r (packed 24 cutN f) hr
    have hfn : (fun m => lane 24 (4 * m + r) (packed 24 cutN f)) = hr_fn := funext fun m => hlane (4 * m + r)
    rw [hfn] at hrw
    rw [hrw]
    exact ⟨mod_square_96 L hr_fn hsm, hlt1⟩
  have h0 := hres 0 (by decide)
  have h1 := hres 1 (by decide)
  have h2 := hres 2 (by decide)
  have h3 := hres 3 (by decide)
  have h0' := h0.1
  simp only [Nat.mul_zero, Nat.shiftRight_zero] at h0'
  rw [hxl]
  rw [hu]
  rw [h0', h1.1, h2.1, h3.1]
  simp only [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hupos,
    Nat.mod_eq_of_lt h0.2, Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.2, Nat.mod_eq_of_lt h3.2,
    Nat.div_eq_of_lt h0.2, Nat.div_eq_of_lt h1.2, Nat.div_eq_of_lt h2.2, Nat.div_eq_of_lt h3.2, Nat.zero_add]
  have hS : (total (fun m => if 4 * m + 0 < cutN then f (4 * m + 0) else 0) L +
      total (fun m => if 4 * m + 1 < cutN then f (4 * m + 1) else 0) L) +
      (total (fun m => if 4 * m + 2 < cutN then f (4 * m + 2) else 0) L +
      total (fun m => if 4 * m + 3 < cutN then f (4 * m + 3) else 0) L) = ∑ t ∈ range cutN, f t := by
    rw [← sum_cut f hL4, regroup4]
    simp only [total, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; simp only [Nat.add_zero]; ring
  have hM : 4 * ((total (fun m => m * if 4 * m + 0 < cutN then f (4 * m + 0) else 0) L +
      total (fun m => m * if 4 * m + 1 < cutN then f (4 * m + 1) else 0) L) +
      (total (fun m => m * if 4 * m + 2 < cutN then f (4 * m + 2) else 0) L +
      total (fun m => m * if 4 * m + 3 < cutN then f (4 * m + 3) else 0) L)) +
      (total (fun m => if 4 * m + 1 < cutN then f (4 * m + 1) else 0) L +
        (2 * total (fun m => if 4 * m + 2 < cutN then f (4 * m + 2) else 0) L +
         3 * total (fun m => if 4 * m + 3 < cutN then f (4 * m + 3) else 0) L)) =
      ∑ t ∈ range cutN, t * f t := by
    rw [← sum_cut (fun t => t * f t) hL4, regroup4]
    simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _
    simp only [Nat.add_zero]
    have hx : ∀ c : ℕ, (if 4 * m + c < cutN then (4 * m + c) * f (4 * m + c) else 0) =
        4 * (m * if 4 * m + c < cutN then f (4 * m + c) else 0) + c * (if 4 * m + c < cutN then f (4 * m + c) else 0) := by
      intro c; split_ifs <;> ring
    have hx0 : (if 4 * m < cutN then 4 * m * f (4 * m) else 0) = 4 * (m * if 4 * m < cutN then f (4 * m) else 0) := by
      split_ifs <;> ring
    rw [hx0, hx 1, hx 2, hx 3]; ring
  rw [hS, hM, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t _; ring

def stride4Win (nodes deg offHi coeffE raw : ℕ) : ℕ :=
  let blocks := nodes + 1
  bindN (raw <<< (24 * offHi)) fun z =>
  bindN (O08DW96.mask96 blocks 24) fun m =>
  bindN (z &&& m) fun f0 =>
  bindN ((z >>> 24) &&& m) fun f1 =>
  bindN ((z >>> 48) &&& m) fun f2 =>
  bindN ((z >>> 72) &&& m) fun f3 =>
  bindN (f0 + f1 + f2 + f3) fun sv =>
  bindN (f1 + 2 * f2 + 3 * f3) fun delta =>
  bindN (prefixLet blocks sv) fun p =>
  bindN (O08DStride4.cut 0 nodes ((p <<< 96) + f0)) fun c =>
  bindN (O08DStride4.cut 0 nodes (prefixLet blocks delta <<< 96)) fun off =>
  bindN (O08DStride4.cut 0 nodes (prefixLet blocks p <<< 96)) fun sec =>
  (coeffE * c + 4 * fastLet 96 c deg 1 0 + off) - 4 * sec

private theorem stride4Win_eq (nodes deg offHi coeffE raw : ℕ) :
    stride4Win nodes deg offHi coeffE raw = stride4 0 nodes (nodes + 1) deg offHi 0 coeffE raw := by
  unfold stride4Win stride4 regulars states O08DFourData.column
  have hAdd : ∀ x y : ℕ, x.add y = x + y := fun _ _ => rfl
  have hSub : ∀ x y : ℕ, x.sub y = x - y := fun _ _ => rfl
  have hMul : ∀ x y : ℕ, x.mul y = x * y := fun _ _ => rfl
  have hShl : ∀ x y : ℕ, x.shiftLeft y = x <<< y := fun _ _ => rfl
  simp only [bindN_eq, hAdd, hSub, hMul, hShl, Nat.add_zero, Nat.mul_zero, Nat.zero_sub, Nat.zero_add,
    Nat.shiftRight_zero, prefixLet_eq, fastLet_eq 96 _ deg (by decide)]

def stride4Let (start nodes deg o s e n raw : ℕ) : ℕ :=
  let b0 := 4 * start
  let os := o + s
  let cutN := min n (b0 - os)
  let offHi := os - b0
  bindN (lowC0Let o e n cutN raw) fun c0 =>
  if cutN = n then (c0 * ones 96 nodes) ^^^ 0 else
  bindN (stride4Win nodes deg offHi (b0 - s + e) (raw >>> (24 * cutN))) fun win =>
  (c0 * ones 96 nodes + win) ^^^ 0

private theorem packed_shr_24 (cutN n : ℕ) (hcut : cutN ≤ n) (f : ℕ → ℕ) (fit : Fits 24 n f) :
    packed 24 n f >>> (24 * cutN) = packed 24 (n - cutN) (fun u => f (cutN + u)) := by
  have hsp := packed_split 24 cutN (n - cutN) f
  rw [Nat.add_sub_of_le hcut] at hsp
  rw [hsp, Nat.shiftRight_eq_div_pow, pow_mul,
      Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 2 ^ 24) cutN),
      Nat.div_eq_of_lt (by rw [← pow_mul]; exact packed_bound f (fun i hi => fit i (by omega))),
      Nat.zero_add]

private theorem requested_split {start o s e n cutN : ℕ} (hcut : cutN = min n (4 * start - (o + s)))
    (hs : s ≤ 4 * start) (f : ℕ → ℕ) (i : ℕ) :
    (∑ t ∈ range cutN, (o + e + t) * f t) +
      requested ((o + s) - 4 * start) 0 (4 * start - s + e) (n - cutN) (fun u => f (cutN + u)) (4 * i) =
    requested o s e n f (4 * (start + i)) := by
  unfold requested
  by_cases hle : 4 * start ≤ o + s
  · have hcz : cutN = 0 := by omega
    subst hcz
    simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add, Nat.sub_zero, Nat.add_zero]
    have hlim : min (4 * i + 1 - (o + s - 4 * start)) n = min (4 * (start + i) + 1 - (o + s)) n := by omega
    rw [hlim]
    apply Finset.sum_congr rfl; intro t _
    congr 1; omega
  · have hoff : o + s - 4 * start = 0 := by omega
    rw [hoff, Nat.add_zero, Nat.sub_zero, Nat.zero_add]
    by_cases hfull : n ≤ 4 * start - (o + s)
    · have hcn : cutN = n := by omega
      have hmin : min (4 * (start + i) + 1 - (o + s)) n = n := by omega
      rw [hcn, Nat.sub_self, Nat.min_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero, hmin]
    · have hcn : cutN = 4 * start - (o + s) := by omega
      have hlim : cutN + min (4 * i + 1) (n - cutN) = min (4 * (start + i) + 1 - (o + s)) n := by omega
      rw [← hlim, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl; intro u _
      congr 1; omega

theorem stride4Let_eq {start nodes deg o s e n : ℕ}
    (hnodes : nodes + 1 ≤ 7000000) (hdeg : nodes ≤ 2 ^ deg)
    (hs : s ≤ 4 * start) (hn : n ≤ 25000000)
    (f : ℕ → ℕ) (fit : Fits 24 n f) :
    stride4Let start nodes deg o s e n (packed 24 n f) =
      packed 96 nodes (fun i => requested o s e n f (4 * (start + i))) := by
  unfold stride4Let; simp only [bindN_eq]
  set b0 := 4 * start
  set os := o + s
  set cutN := min n (b0 - os)
  set offHi := os - b0
  have hcut_le : cutN ≤ n := Nat.min_le_left _ _
  have hcut_cap : cutN ≤ 25000000 := hcut_le.trans hn
  have hc0 : lowC0Let o e n cutN (packed 24 n f) = ∑ t ∈ range cutN, (o + e + t) * f t :=
    lowC0Let_eq hcut_le hcut_cap f fit
  by_cases hfull : cutN = n
  · rw [ite_eq_left hfull, Nat.xor_zero, hc0, Nat.mul_comm, constant_eq 96 nodes _ (by decide)]
    apply same_pack; intro i _
    unfold requested
    have hmin : min (4 * (start + i) + 1 - (o + s)) n = n := by omega
    rw [hmin, hfull]
  · rw [ite_eq_right hfull, Nat.xor_zero, hc0, stride4Win_eq]
    rw [packed_shr_24 cutN n hcut_le f fit,
        stride4_ok hnodes (by omega) hdeg (Nat.zero_le _) (fun u => f (cutN + u)) (fun u hu => fit _ (by omega))]
    rw [Nat.mul_comm _ (ones 96 nodes), constant_eq 96 nodes _ (by decide), pack_add]
    apply same_pack; intro i _
    simpa only [Nat.zero_add] using requested_split rfl hs f i

theorem stride4Let_eq_stride4 {start nodes blocks deg o s e n : ℕ}
    (hb : blocks ≤ 7000000) (hrange : start + nodes ≤ blocks) (hnodes : nodes + 1 ≤ 7000000)
    (hdeg : nodes ≤ 2 ^ deg) (hs : s ≤ 4 * start) (hn : n ≤ 25000000)
    (f : ℕ → ℕ) (fit : Fits 24 n f) :
    stride4Let start nodes deg o s e n (packed 24 n f) =
      stride4 start nodes blocks deg o s e (packed 24 n f) := by
  rw [stride4Let_eq hnodes hdeg hs hn f fit, stride4_ok hb hrange hdeg hs f fit]

/-! ### Closed-form bias term (never allocates the 29MB head!) -/

private theorem sum_arith_nat (a L : ℕ) :
    2 * (∑ t ∈ range L, (a + t)) = L * (2 * a + (L - 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases L with
    | zero => simp
    | succ L => simp only [Nat.add_sub_cancel]; ring

def biasTermConst (start nodes deg o s e n : ℕ) : ℕ :=
  let b0 := 4 * start
  let os := o + s
  let cutN := min n (b0 - os)
  let offHi := os - b0
  let blocks := nodes + 1
  bindN (8388608 * (cutN * (2 * (o + e) + (cutN - 1)) / 2)) fun c0 =>
  let rem := min (n - cutN) (4 * blocks - offHi)
  if rem = 0 then (c0 * ones 96 nodes) ^^^ 0 else
  bindN (stride4Win nodes deg offHi (b0 - s + e) (ones 24 rem * 8388608)) fun win =>
  (c0 * ones 96 nodes + win) ^^^ 0

theorem biasTermConst_eq {start nodes deg o s e n : ℕ}
    (hnodes : nodes + 1 ≤ 7000000) (hdeg : nodes ≤ 2 ^ deg) (hs : s ≤ 4 * start) :
    biasTermConst start nodes deg o s e n =
      packed 96 nodes (fun i => requested o s e n (fun _ => 2 ^ 23) (4 * (start + i))) := by
  unfold biasTermConst; simp only [bindN_eq]
  set b0 := 4 * start
  set os := o + s
  set cutN := min n (b0 - os)
  set offHi := os - b0
  set rem := min (n - cutN) (4 * (nodes + 1) - offHi)
  have hc0 : 8388608 * (cutN * (2 * (o + e) + (cutN - 1)) / 2) =
      ∑ t ∈ range cutN, (o + e + t) * 2 ^ 23 := by
    rw [← Finset.sum_mul, Nat.mul_comm _ (2 ^ 23)]
    have h8 : (8388608 : ℕ) = 2 ^ 23 := by decide
    rw [h8]; congr 1
    rw [← sum_arith_nat (o + e) cutN, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hc0]
  have hrem_eq (i : ℕ) (hi : i < nodes) :
      requested offHi 0 (b0 - s + e) rem (fun _ => 2 ^ 23) (4 * i) =
      requested offHi 0 (b0 - s + e) (n - cutN) (fun _ => 2 ^ 23) (4 * i) := by
    unfold requested
    have hmin : min (4 * i + 1 - (offHi + 0)) rem = min (4 * i + 1 - (offHi + 0)) (n - cutN) := by omega
    rw [hmin]
  by_cases hrem0 : rem = 0
  · rw [ite_eq_left hrem0, Nat.xor_zero, Nat.mul_comm, constant_eq 96 nodes _ (by decide)]
    apply same_pack; intro i hi
    have h0 := requested_split (start := start) (o := o) (s := s) (e := e) (n := n) (cutN := cutN) rfl hs (fun _ => 2 ^ 23) i
    rw [← hrem_eq i hi, hrem0] at h0
    simp only [requested, Nat.min_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero] at h0
    exact h0
  · rw [ite_eq_right hrem0, Nat.xor_zero, stride4Win_eq]
    have hones : ones 24 rem * 8388608 = packed 24 rem (fun _ => 2 ^ 23) :=
      constant_eq 24 rem (2 ^ 23) (by decide)
    rw [hones, stride4_ok hnodes (by omega) hdeg (Nat.zero_le _) (fun _ => 2 ^ 23) (fun _ _ => (by decide : 2 ^ 23 < 2 ^ 24))]
    rw [Nat.mul_comm _ (ones 96 nodes), constant_eq 96 nodes _ (by decide), pack_add]
    apply same_pack; intro i hi
    rw [Nat.zero_add, hrem_eq i hi]
    exact requested_split rfl hs (fun _ => 2 ^ 23) i

theorem biasTermConst_eq_stride4 {start nodes blocks deg o s e n : ℕ}
    (hb : blocks ≤ 7000000) (hrange : start + nodes ≤ blocks) (hnodes : nodes + 1 ≤ 7000000)
    (hdeg : nodes ≤ 2 ^ deg) (hs : s ≤ 4 * start) :
    biasTermConst start nodes deg o s e n =
      stride4 start nodes blocks deg o s e (ones 24 n * 2 ^ 23) := by
  rw [biasTermConst_eq hnodes hdeg hs, constant_eq 24 n (2 ^ 23) (by decide),
      stride4_ok hb hrange hdeg hs (fun _ => 2 ^ 23) (fun _ _ => (by decide : 2 ^ 23 < 2 ^ 24))]

/-! ### `stride4Let_unbias_sub_cast` for `Mod*.lean` -/

theorem stride4Let_unbias_sub_cast {q B sz start nodes blocks deg origin top k n z : ℕ}
    (hk : 1 ≤ k) (hb : blocks ≤ 7000000) (hrange : start + nodes ≤ blocks)
    (hnodes : nodes + 1 ≤ 7000000) (hdeg : nodes ≤ 2 ^ deg)
    (hs : k ≤ 4 * start) (hn : n ≤ 25000000) (bin : ℕ → ℕ) (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hge : ∀ at0 : O08DAtomTuples.Atom B, origin ≤ bin (O08DAtomTuples.value at0))
    (hle : ∀ at0 : O08DAtomTuples.Atom B, bin (O08DAtomTuples.value at0) ≤ top)
    (hcov : ∀ i < nodes, 4 * (start + i) + 1 - k * origin ≤ n ∨ k * (top - origin) < n)
    (hbd : ∀ t < n, |∑ c ∈ range sz, sgn c * (O08DBinTransfer.count q B bin k (res c) (k * origin + t) : ℤ)| < (2 ^ 23 : ℤ))
    (hz : ((z : ℕ) : ZMod (2 ^ (24 * n))) =
      ∑ t ∈ range n, ((∑ c ∈ range sz, sgn c * (O08DBinTransfer.count q B bin k (res c) (k * origin + t) : ℤ)) : ZMod (2 ^ (24 * n))) *
        ((2 ^ 24 : ℕ) : ZMod (2 ^ (24 * n))) ^ t) :
    ((stride4Let start nodes deg (k * origin) k 0 n (O08DFourier.md (24 * n) (z + ones 24 n * 2 ^ 23)) : ℕ) : ZMod (2 ^ (96 * nodes))) -
        ((stride4 start nodes blocks deg (k * origin) k 0 (ones 24 n * 2 ^ 23) : ℕ) : ZMod (2 ^ (96 * nodes))) =
      ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) *
        (∑ i ∈ range nodes, ((O08DShortBridge.rowLoGen q B bin k (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) *
          ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) ∧
    ((stride4Let start nodes deg (k * origin) 0 k n (O08DFourier.md (24 * n) (z + ones 24 n * 2 ^ 23)) : ℕ) : ZMod (2 ^ (96 * nodes))) -
        ((stride4 start nodes blocks deg (k * origin) 0 k (ones 24 n * 2 ^ 23) : ℕ) : ZMod (2 ^ (96 * nodes))) =
      ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) *
        (∑ i ∈ range nodes, ((O08DShortBridge.rowHiGen q B bin k (res c) (4 * (start + i)) : ℤ) : ZMod (2 ^ (96 * nodes))) *
          ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) := by
  let f : ℕ → ℤ := fun t => ∑ c ∈ range sz, sgn c * (O08DBinTransfer.count q B bin k (res c) (k * origin + t) : ℤ)
  let g : ℕ → ℕ := fun t => (f t + (2 ^ 23 : ℤ)).toNat
  have hz' : ((z : ℕ) : ZMod (2 ^ (24 * n))) =
      ∑ t ∈ range n, (f t : ZMod (2 ^ (24 * n))) * ((2 ^ 24 : ℕ) : ZMod (2 ^ (24 * n))) ^ t := by
    simpa only [f, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hz
  have hu : O08DFourier.md (24 * n) (z + ones 24 n * 2 ^ 23) = packed 24 n g :=
    O08DFourier.unbias_eq (by decide) (by decide) hbd hz'
  have hgfit : Fits 24 n g := fun t ht => by
    have := abs_lt.mp (hbd t ht); dsimp only [g, f]; omega
  have hLeq : stride4Let start nodes deg (k * origin) k 0 n (O08DFourier.md (24 * n) (z + ones 24 n * 2 ^ 23)) =
      stride4 start nodes blocks deg (k * origin) k 0 (O08DFourier.md (24 * n) (z + ones 24 n * 2 ^ 23)) := by
    rw [hu]; exact stride4Let_eq_stride4 hb hrange hnodes hdeg hs hn g hgfit
  have hUeq : stride4Let start nodes deg (k * origin) 0 k n (O08DFourier.md (24 * n) (z + ones 24 n * 2 ^ 23)) =
      stride4 start nodes blocks deg (k * origin) 0 k (O08DFourier.md (24 * n) (z + ones 24 n * 2 ^ 23)) := by
    rw [hu]; exact stride4Let_eq_stride4 hb hrange hnodes hdeg (Nat.zero_le _) hn g hgfit
  rw [hLeq, hUeq]
  exact O08DShortBridge.stride4_unbias_sub_cast hk hb hrange hdeg hs bin res sgn hge hle hcov hbd hz

/-! ### Product-splitting `Qi (A × B)` and `Qw (A × B)` for composite Fourier blocks -/

theorem qi_fst_pow {A B : Type} [CommRing A] [CommRing B] (x : O08DFourier.Qi (A × B)) (k : ℕ) :
    (⟨(x ^ k).re.1, (x ^ k).im.1⟩ : O08DFourier.Qi A) = (⟨x.re.1, x.im.1⟩ : O08DFourier.Qi A) ^ k := by
  induction k with
  | zero => ext <;> rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext <;> rfl

theorem qi_snd_pow {A B : Type} [CommRing A] [CommRing B] (x : O08DFourier.Qi (A × B)) (k : ℕ) :
    (⟨(x ^ k).re.2, (x ^ k).im.2⟩ : O08DFourier.Qi B) = (⟨x.re.2, x.im.2⟩ : O08DFourier.Qi B) ^ k := by
  induction k with
  | zero => ext <;> rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext <;> rfl

theorem qw_fst_pow {A B : Type} [CommRing A] [CommRing B] (x : O08DFourier.Qw (A × B)) (k : ℕ) :
    (⟨(x ^ k).re.1, (x ^ k).im.1⟩ : O08DFourier.Qw A) = (⟨x.re.1, x.im.1⟩ : O08DFourier.Qw A) ^ k := by
  induction k with
  | zero => ext <;> rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext <;> rfl

theorem qw_snd_pow {A B : Type} [CommRing A] [CommRing B] (x : O08DFourier.Qw (A × B)) (k : ℕ) :
    (⟨(x ^ k).re.2, (x ^ k).im.2⟩ : O08DFourier.Qw B) = (⟨x.re.2, x.im.2⟩ : O08DFourier.Qw B) ^ k := by
  induction k with
  | zero => ext <;> rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext <;> rfl

end O08DStride4Fast
end


section
namespace O08DStride1Fast
open Finset O08DWords O08DLanes O08DCompact O08DStride4 O08DStride4Fast O08DPrefix O08DFourLaw O08DIndexed O08DShortBridge

private theorem packed_split (w m n : ℕ) (f : ℕ → ℕ) :
    packed w (m + n) f = packed w m f + (2 ^ w) ^ m * packed w n (fun j => f (m + j)) :=
  O08DWords.split (2 ^ w) m n f

private theorem packed_shr_24 (cutN n : ℕ) (hcut : cutN ≤ n) (f : ℕ → ℕ) (fit : Fits 24 n f) :
    packed 24 n f >>> (24 * cutN) = packed 24 (n - cutN) (fun u => f (cutN + u)) := by
  have hsp := packed_split 24 cutN (n - cutN) f
  rw [Nat.add_sub_of_le hcut] at hsp
  rw [hsp, Nat.shiftRight_eq_div_pow, pow_mul,
      Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 2 ^ 24) cutN),
      Nat.div_eq_of_lt (by rw [← pow_mul]; exact packed_bound f (fun i hi => fit i (by omega))),
      Nat.zero_add]

/-- Stride-1 window evaluator (`dj = 1`, `nodes ≤ 2^deg ≤ 3,400,000`):
    computes `packed 96 nodes (fun i => requested offHi 0 coeffE m g i)`! -/
def stride1Win (nodes deg offHi coeffE raw : ℕ) : ℕ :=
  bindN (O08DFourier.md (24 * nodes) (raw <<< (24 * offHi))) fun z24 =>
  bindN (expand deg 24 96 z24) fun g96 =>
  bindN (prefixLet nodes g96) fun c =>
  bindN (cut 0 nodes (prefixLet nodes c <<< 96)) fun sec =>
  (coeffE * c + fastLet 96 c deg 1 0) - sec

private theorem shift_trunc_24 {nodes offHi m : ℕ} (g : ℕ → ℕ) (fit : Fits 24 m g) :
    O08DFourier.md (24 * nodes) (packed 24 m g <<< (24 * offHi)) =
      packed 24 nodes (fun k => if offHi ≤ k ∧ k - offHi < m then g (k - offHi) else 0) := by
  let h : ℕ → ℕ := fun k => if offHi ≤ k ∧ k - offHi < m then g (k - offHi) else 0
  have hfit : Fits 24 nodes h := fun k _ => by dsimp only [h]; split_ifs with hc; exact fit _ hc.2; decide
  have hmod : O08DFourier.md (24 * nodes) (packed 24 m g <<< (24 * offHi)) < (2 ^ 24) ^ nodes := by
    rw [← pow_mul]; exact O08DFourier.md_lt _ _
  apply extWord (by decide) hmod hfit
  intro k hk
  -- lane 24 k (md (24*nodes) (x <<< 24*offHi)) = if offHi ≤ k then lane 24 (k - offHi) x else 0
  have h1 : lane 24 k (O08DFourier.md (24 * nodes) (packed 24 m g <<< (24 * offHi))) =
      lane 24 k (packed 24 m g <<< (24 * offHi)) := by
    apply Nat.eq_of_testBit_eq; intro b
    simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, O08DFourier.md_eq]
    by_cases hb : b < 24
    · have hlt : 24 * k + b < 24 * nodes := by omega
      simp [hb, hlt]
    · simp [hb]
  rw [h1]
  by_cases hge : offHi ≤ k
  · have h2 : lane 24 k (packed 24 m g <<< (24 * offHi)) = lane 24 (k - offHi) (packed 24 m g) := by
      apply Nat.eq_of_testBit_eq; intro b
      simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      by_cases hb : b < 24
      · have hle : 24 * offHi ≤ 24 * k + b := by omega
        have heq : 24 * k + b - 24 * offHi = 24 * (k - offHi) + b := by omega
        simp [hb, hle, heq]
      · simp [hb]
    rw [h2]
    by_cases hm : k - offHi < m
    · rw [lane_word 24 m g fit hm]; simp [h, hge, hm]
    · have big : packed 24 m g < 2 ^ (24 * (k - offHi)) :=
        (packed_bound g fit).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 24 (Nat.le_of_not_lt hm)))
      simp [h, hge, hm, lane, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt big]
  · have h2 : lane 24 k (packed 24 m g <<< (24 * offHi)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro b
      simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hb : b < 24
      · have hlt : ¬ (24 * offHi ≤ 24 * k + b) := by omega
        simp [hb, hlt]
      · simp [hb]
    simp [h2, h, hge]

private theorem stride1_lane_id (coeffE : ℕ) (h : ℕ → ℕ) (i : ℕ) :
    (∑ k ∈ range (i + 1), (coeffE + k) * h k) + total (cumulative h) i =
      coeffE * cumulative h i + i * cumulative h i := by
  have hm := O08DPrefix.moment i h
  have htot : cumulative h i = total h i + h i := by simp [cumulative, total, sum_range_succ]
  have hsum : ∑ k ∈ range (i + 1), (coeffE + k) * h k = coeffE * cumulative h i + ∑ k ∈ range (i + 1), k * h k := by
    rw [cumulative, total, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl; intro k _; ring
  rw [hsum, Finset.sum_range_succ, htot]
  linarith only [hm]

private theorem stride1Win_eq {nodes deg offHi coeffE m : ℕ}
    (hnodes : nodes ≤ 7000000) (hdeg : nodes ≤ 2 ^ deg) (g : ℕ → ℕ) (fit : Fits 24 m g) :
    stride1Win nodes deg offHi coeffE (packed 24 m g) =
      packed 96 nodes (fun i => requested offHi 0 coeffE m g i) := by
  let h : ℕ → ℕ := fun k => if offHi ≤ k ∧ k - offHi < m then g (k - offHi) else 0
  have hfit24 : Fits 24 nodes h := fun k _ => by dsimp only [h]; split_ifs with hc; exact fit _ hc.2; decide
  have hfit_pad : Fits 24 (2 ^ deg) (fun k => if k < nodes then h k else 0) := fun k _ => by
    dsimp only; split_ifs with hk; exact hfit24 k hk; decide
  have hpad : packed 24 nodes h = packed 24 (2 ^ deg) (fun k => if k < nodes then h k else 0) :=
    (padded 24 nodes (2 ^ deg) h hdeg).symm
  have hexp : expand deg 24 96 (packed 24 nodes h) = packed 96 nodes h := by
    rw [hpad, expand_eq deg 24 96 (by decide) (by decide) _ hfit_pad, ← padded 96 nodes (2 ^ deg) h hdeg]
  have htot1 : total h nodes < O08DW96.radix - 1 := by
    have h1 := total_cap (f := h) (n := nodes) (L := 16777216) (fun i hi => (hfit24 i hi).le)
    have h2 : nodes * 16777216 ≤ 7000000 * 16777216 := Nat.mul_le_mul_right _ hnodes
    have h3 : 7000000 * 16777216 < O08DW96.radix - 1 := by decide
    omega
  have hpref1 : prefixLet nodes (packed 96 nodes h) = packed 96 nodes (cumulative h) := by
    rw [prefixLet_eq]; exact prefix_eq h nodes htot1
  have hpref2 : prefixLet nodes (packed 96 nodes (cumulative h)) = packed 96 nodes (cumulative (cumulative h)) := by
    rw [prefixLet_eq, ← hpref1, prefixLet_eq]
    exact twice hnodes (fun i hi => hfit24 i hi)
  have hcum_fit : Fits 96 nodes (cumulative h) := fun i hi => by
    have h1 := total_cap (f := h) (n := i + 1) (L := 16777216) (fun k hk => (hfit24 k (by omega)).le)
    have h2 : (i + 1) * 16777216 ≤ 7000000 * 16777216 := Nat.mul_le_mul_right _ (by omega)
    have h3 : 7000000 * 16777216 < 2 ^ 96 := by decide
    exact (h1.trans h2).trans_lt h3
  have hcc_fit : Fits 96 nodes (cumulative (cumulative h)) := fun i hi => by
    have h1 := total_cap (f := cumulative h) (n := i + 1) (L := 7000000 * 16777216) (fun k hk => by
      have := total_cap (f := h) (n := k + 1) (L := 16777216) (fun r hr => (hfit24 r (by omega)).le)
      exact this.trans (Nat.mul_le_mul_right _ (by omega)))
    have h2 : (i + 1) * (7000000 * 16777216) ≤ 7000000 * (7000000 * 16777216) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 7000000 * (7000000 * 16777216) < 2 ^ 96 := by decide
    exact (h1.trans h2).trans_lt h3
  have hsec : cut 0 nodes (packed 96 nodes (cumulative (cumulative h)) <<< 96) =
      packed 96 nodes (fun i => total (cumulative h) i) := by
    rw [cut_ok]
    apply same_pack; intro i hi
    rw [Nat.zero_add]
    by_cases hi0 : i = 0
    · subst hi0
      have : lane 96 0 (packed 96 nodes (cumulative (cumulative h)) <<< 96) = 0 := by
        simp [lane, Nat.shiftLeft_eq]
      simp [this, total]
    · have hsh : lane 96 i (packed 96 nodes (cumulative (cumulative h)) <<< 96) =
          lane 96 (i - 1) (packed 96 nodes (cumulative (cumulative h))) := by
        apply Nat.eq_of_testBit_eq; intro b
        simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
        by_cases hb : b < 96
        · have hle : 96 ≤ 96 * i + b := by omega
          have heq : 96 * i + b - 96 = 96 * (i - 1) + b := by omega
          simp [hb, hle, heq]
        · simp [hb]
      rw [hsh, lane_word 96 nodes _ hcc_fit (by omega)]
      simp [cumulative, show i - 1 + 1 = i by omega]
  have hfast : fastLet 96 (packed 96 nodes (cumulative h)) deg 1 0 =
      packed 96 nodes (fun i => i * cumulative h i) := by
    rw [fastLet_eq 96 _ deg (by decide), O08DIndexed.fast_eq deg 96 _ (by decide)]
    exact O08DIndexed.weighted_length deg 96 nodes (by decide) hdeg _ hcum_fit
  unfold stride1Win
  simp only [bindN_eq]
  rw [shift_trunc_24 g fit, hexp, hpref1, hpref2, hsec, hfast]
  rw [Nat.mul_comm coeffE (packed 96 nodes (cumulative h)), pack_scale, pack_add]
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  apply sum_congr rfl; intro i hi
  have hi' := mem_range.mp hi
  apply congrArg (fun z : ℕ => z * (2 ^ 96) ^ i)
  dsimp only
  have hreq : requested offHi 0 coeffE m g i = ∑ k ∈ range (i + 1), (coeffE + k) * h k := by
    unfold requested
    rw [Nat.add_zero]
    have hsub : ∑ k ∈ range (i + 1), (coeffE + k) * h k =
        ∑ k ∈ (range (i + 1)).filter (fun k => offHi ≤ k ∧ k - offHi < m), (coeffE + k) * g (k - offHi) := by
      rw [Finset.sum_filter]
      apply sum_congr rfl; intro k _
      dsimp only [h]; split_ifs <;> simp
    rw [hsub]
    apply Finset.sum_bij (fun t _ => offHi + t)
    · intro t ht; have := mem_range.mp ht; exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega⟩
    · intro _ _ _ _ he; omega
    · intro k hk; obtain ⟨h1, h2, h3⟩ := mem_filter.mp hk; have := mem_range.mp h1
      exact ⟨k - offHi, mem_range.mpr (by omega), by omega⟩
    · intro t _; rw [Nat.add_sub_cancel_left]; ring
  rw [hreq, Nat.mul_comm (cumulative h i) coeffE]
  exact (stride1_lane_id coeffE h i).symm

private theorem requested_split1 {start o s e n cutN : ℕ} (hcut : cutN = min n (start - (o + s)))
    (hs : s ≤ start) (f : ℕ → ℕ) (i : ℕ) :
    (∑ t ∈ range cutN, (o + e + t) * f t) +
      requested ((o + s) - start) 0 (start - s + e) (n - cutN) (fun u => f (cutN + u)) i =
    requested o s e n f (start + i) := by
  unfold requested
  by_cases hle : start ≤ o + s
  · have hcz : cutN = 0 := by omega
    subst hcz; simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add, Nat.sub_zero, Nat.add_zero]
    have hlim : min (i + 1 - (o + s - start)) n = min (start + i + 1 - (o + s)) n := by omega
    rw [hlim]; apply Finset.sum_congr rfl; intro t _; congr 1; omega
  · have hoff : o + s - start = 0 := by omega
    rw [hoff, Nat.add_zero, Nat.sub_zero, Nat.zero_add]
    by_cases hfull : n ≤ start - (o + s)
    · have hcn : cutN = n := by omega
      have hmin : min (start + i + 1 - (o + s)) n = n := by omega
      rw [hcn, Nat.sub_self, Nat.min_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero, hmin]
    · have hcn : cutN = start - (o + s) := by omega
      have hlim : cutN + min (i + 1) (n - cutN) = min (start + i + 1 - (o + s)) n := by omega
      rw [← hlim, Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro u _; congr 1; omega

def stride1Let (start nodes deg o s e n raw : ℕ) : ℕ :=
  let os := o + s
  let cutN := min n (start - os)
  let offHi := os - start
  bindN (lowC0Let o e n cutN raw) fun c0 =>
  if cutN = n then (c0 * ones 96 nodes) ^^^ 0 else
  bindN (stride1Win nodes deg offHi (start - s + e) (raw >>> (24 * cutN))) fun win =>
  (c0 * ones 96 nodes + win) ^^^ 0

theorem stride1Let_eq {start nodes deg o s e n : ℕ}
    (hnodes : nodes ≤ 7000000) (hdeg : nodes ≤ 2 ^ deg)
    (hs : s ≤ start) (hn : n ≤ 25000000) (f : ℕ → ℕ) (fit : Fits 24 n f) :
    stride1Let start nodes deg o s e n (packed 24 n f) =
      packed 96 nodes (fun i => requested o s e n f (start + i)) := by
  unfold stride1Let; simp only [bindN_eq]
  set os := o + s; set cutN := min n (start - os); set offHi := os - start
  have hcut_le : cutN ≤ n := Nat.min_le_left _ _
  have hc0 : lowC0Let o e n cutN (packed 24 n f) = ∑ t ∈ range cutN, (o + e + t) * f t :=
    lowC0Let_eq hcut_le (hcut_le.trans hn) f fit
  by_cases hfull : cutN = n
  · rw [ite_eq_left hfull, Nat.xor_zero, hc0, Nat.mul_comm, constant_eq 96 nodes _ (by decide)]
    apply same_pack; intro i _
    unfold requested
    have hmin : min (start + i + 1 - (o + s)) n = n := by omega
    rw [hmin, hfull]
  · rw [ite_eq_right hfull, Nat.xor_zero, hc0, packed_shr_24 cutN n hcut_le f fit,
        stride1Win_eq hnodes hdeg (fun u => f (cutN + u)) (fun u hu => fit _ (by omega)),
        Nat.mul_comm _ (ones 96 nodes), constant_eq 96 nodes _ (by decide), pack_add]
    apply same_pack; intro i _
    exact requested_split1 rfl hs f i

private theorem sum_arith_nat1 (a L : ℕ) :
    2 * (∑ t ∈ range L, (a + t)) = L * (2 * a + (L - 1)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    cases L with
    | zero => simp
    | succ L => simp only [Nat.add_sub_cancel]; ring

def biasTermConst1 (start nodes deg o s e n : ℕ) : ℕ :=
  let os := o + s
  let cutN := min n (start - os)
  let offHi := os - start
  bindN (8388608 * (cutN * (2 * (o + e) + (cutN - 1)) / 2)) fun c0 =>
  let rem := min (n - cutN) (nodes - offHi)
  if rem = 0 then (c0 * ones 96 nodes) ^^^ 0 else
  bindN (stride1Win nodes deg offHi (start - s + e) (ones 24 rem * 8388608)) fun win =>
  (c0 * ones 96 nodes + win) ^^^ 0

theorem biasTermConst1_eq {start nodes deg o s e n : ℕ}
    (hnodes : nodes ≤ 7000000) (hdeg : nodes ≤ 2 ^ deg) (hs : s ≤ start) :
    biasTermConst1 start nodes deg o s e n =
      packed 96 nodes (fun i => requested o s e n (fun _ => 2 ^ 23) (start + i)) := by
  unfold biasTermConst1; simp only [bindN_eq]
  set os := o + s; set cutN := min n (start - os); set offHi := os - start
  set rem := min (n - cutN) (nodes - offHi)
  have hc0 : 8388608 * (cutN * (2 * (o + e) + (cutN - 1)) / 2) =
      ∑ t ∈ range cutN, (o + e + t) * 2 ^ 23 := by
    rw [← Finset.sum_mul, Nat.mul_comm _ (2 ^ 23), show (8388608 : ℕ) = 2 ^ 23 by decide]
    congr 1; rw [← sum_arith_nat1 (o + e) cutN, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [hc0]
  have hrem_eq (i : ℕ) (hi : i < nodes) :
      requested offHi 0 (start - s + e) rem (fun _ => 2 ^ 23) i =
      requested offHi 0 (start - s + e) (n - cutN) (fun _ => 2 ^ 23) i := by
    unfold requested
    have hmin : min (i + 1 - (offHi + 0)) rem = min (i + 1 - (offHi + 0)) (n - cutN) := by omega
    rw [hmin]
  by_cases hrem0 : rem = 0
  · rw [ite_eq_left hrem0, Nat.xor_zero, Nat.mul_comm, constant_eq 96 nodes _ (by decide)]
    apply same_pack; intro i hi
    have h0 := requested_split1 (start := start) (o := o) (s := s) (e := e) (n := n) (cutN := cutN) rfl hs (fun _ => 2 ^ 23) i
    rw [← hrem_eq i hi, hrem0] at h0
    simp only [requested, Nat.min_zero, Finset.range_zero, Finset.sum_empty, Nat.add_zero] at h0
    exact h0
  · rw [ite_eq_right hrem0, Nat.xor_zero]
    have hones : ones 24 rem * 8388608 = packed 24 rem (fun _ => 2 ^ 23) := constant_eq 24 rem (2 ^ 23) (by decide)
    rw [hones, stride1Win_eq hnodes hdeg (fun _ => 2 ^ 23) (fun _ _ => (by decide : 2 ^ 23 < 2 ^ 24)),
        Nat.mul_comm _ (ones 96 nodes), constant_eq 96 nodes _ (by decide), pack_add]
    apply same_pack; intro i hi
    rw [hrem_eq i hi]; exact requested_split1 rfl hs (fun _ => 2 ^ 23) i

theorem stride1Let_unbias_sub_cast {q B sz start nodes deg origin top k n z : ℕ}
    (hk : 1 ≤ k) (hnodes : nodes ≤ 7000000) (hdeg : nodes ≤ 2 ^ deg)
    (hs : k ≤ start) (hn : n ≤ 25000000) (bin : ℕ → ℕ) (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    (hge : ∀ at0 : O08DAtomTuples.Atom B, origin ≤ bin (O08DAtomTuples.value at0))
    (hle : ∀ at0 : O08DAtomTuples.Atom B, bin (O08DAtomTuples.value at0) ≤ top)
    (hcov : ∀ i < nodes, start + i + 1 - k * origin ≤ n ∨ k * (top - origin) < n)
    (hbd : ∀ t < n, |∑ c ∈ range sz, sgn c * (O08DBinTransfer.count q B bin k (res c) (k * origin + t) : ℤ)| < (2 ^ 23 : ℤ))
    (hz : ((z : ℕ) : ZMod (2 ^ (24 * n))) =
      ∑ t ∈ range n, ((∑ c ∈ range sz, sgn c * (O08DBinTransfer.count q B bin k (res c) (k * origin + t) : ℤ)) : ZMod (2 ^ (24 * n))) *
        ((2 ^ 24 : ℕ) : ZMod (2 ^ (24 * n))) ^ t) :
    ((stride1Let start nodes deg (k * origin) k 0 n (O08DFourier.md (24 * n) (z + ones 24 n * 2 ^ 23)) : ℕ) : ZMod (2 ^ (96 * nodes))) -
        ((biasTermConst1 start nodes deg (k * origin) k 0 n : ℕ) : ZMod (2 ^ (96 * nodes))) =
      ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) *
        (∑ i ∈ range nodes, ((rowLoGen q B bin k (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) *
          ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) ∧
    ((stride1Let start nodes deg (k * origin) 0 k n (O08DFourier.md (24 * n) (z + ones 24 n * 2 ^ 23)) : ℕ) : ZMod (2 ^ (96 * nodes))) -
        ((biasTermConst1 start nodes deg (k * origin) 0 k n : ℕ) : ZMod (2 ^ (96 * nodes))) =
      ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) *
        (∑ i ∈ range nodes, ((rowHiGen q B bin k (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) *
          ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) := by
  let f : ℕ → ℤ := fun t => ∑ c ∈ range sz, sgn c * (O08DBinTransfer.count q B bin k (res c) (k * origin + t) : ℤ)
  let g : ℕ → ℕ := fun t => (f t + (2 ^ 23 : ℤ)).toNat
  have hz' : ((z : ℕ) : ZMod (2 ^ (24 * n))) =
      ∑ t ∈ range n, (f t : ZMod (2 ^ (24 * n))) * ((2 ^ 24 : ℕ) : ZMod (2 ^ (24 * n))) ^ t := by
    simpa only [f, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hz
  have hu : O08DFourier.md (24 * n) (z + ones 24 n * 2 ^ 23) = packed 24 n g :=
    O08DFourier.unbias_eq (by decide) (by decide) hbd hz'
  have hgfit : Fits 24 n g := fun t ht => by have := abs_lt.mp (hbd t ht); dsimp only [g, f]; omega
  rw [hu, stride1Let_eq hnodes hdeg hs hn g hgfit, stride1Let_eq hnodes hdeg (Nat.zero_le _) hn g hgfit,
      biasTermConst1_eq hnodes hdeg hs, biasTermConst1_eq hnodes hdeg (Nat.zero_le _)]
  constructor
  · simp only [packed, O08DWords.word, Nat.cast_sum, Nat.cast_mul]
    simp_rw [Nat.cast_pow (2 ^ 96)]
    rw [← Finset.sum_sub_distrib]
    trans ∑ i ∈ range nodes,
        ((∑ c ∈ range sz, sgn c * (rowLoGen q B bin k (res c) (start + i) : ℤ)) : ZMod (2 ^ (96 * nodes))) *
        ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i
    · apply Finset.sum_congr rfl; intro i hi
      have hi' := mem_range.mp hi; rw [← sub_mul]; congr 1
      have hru := requested_unbias_int (o := k * origin) (s := k) (e := 0) (n := n) (B := 2 ^ 23) (j := start + i) (z := f) hbd
      have hsub := sub_eq_of_eq_add hru
      have hswap : ∑ t ∈ range (min (start + i + 1 - (k * origin + k)) n), ((k * origin + 0 + t : ℕ) : ℤ) * f t =
          ∑ c ∈ range sz, sgn c * (rowLoGen q B bin k (res c) (start + i) : ℤ) := by
        simp only [f, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        have hcovL : start + i + 1 - (k * origin + k) ≤ n ∨ k * (top - origin) < n := by
          rcases hcov i hi' with h1 | h2; exact Or.inl (by omega); exact Or.inr h2
        have hreq := requested_lo_eq (q := q) (B := B) (a := res c) (j := start + i) hk bin hge hle hcovL
        change _ = sgn c * ((∑ i0 ∈ (range (start + i + 1)).filter (fun i0 => i0 + k ≤ start + i), i0 * O08DBinTransfer.count q B bin k (res c) i0 : ℕ) : ℤ)
        rw [← hreq, requested]; push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
      rw [hswap] at hsub
      have hcast := congrArg (Int.cast (R := ZMod (2 ^ (96 * nodes)))) hsub
      simpa only [g, Int.cast_sub, Int.cast_natCast, Int.cast_sum, Int.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    · simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro i _; ring
  · simp only [packed, O08DWords.word, Nat.cast_sum, Nat.cast_mul]
    simp_rw [Nat.cast_pow (2 ^ 96)]
    rw [← Finset.sum_sub_distrib]
    trans ∑ i ∈ range nodes,
        ((∑ c ∈ range sz, sgn c * (rowHiGen q B bin k (res c) (start + i) : ℤ)) : ZMod (2 ^ (96 * nodes))) *
        ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i
    · apply Finset.sum_congr rfl; intro i hi
      have hi' := mem_range.mp hi; rw [← sub_mul]; congr 1
      have hru := requested_unbias_int (o := k * origin) (s := 0) (e := k) (n := n) (B := 2 ^ 23) (j := start + i) (z := f) hbd
      have hsub := sub_eq_of_eq_add hru
      have hswap : ∑ t ∈ range (min (start + i + 1 - (k * origin + 0)) n), ((k * origin + k + t : ℕ) : ℤ) * f t =
          ∑ c ∈ range sz, sgn c * (rowHiGen q B bin k (res c) (start + i) : ℤ) := by
        simp only [f, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c _
        have hreq := requested_hi_eq (q := q) (B := B) (a := res c) (j := start + i) hk bin hge hle (hcov i hi')
        change _ = sgn c * ((∑ i0 ∈ range (start + i + 1), (i0 + k) * O08DBinTransfer.count q B bin k (res c) i0 : ℕ) : ℤ)
        rw [← hreq, requested]; push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
      rw [hswap] at hsub
      have hcast := congrArg (Int.cast (R := ZMod (2 ^ (96 * nodes)))) hsub
      simpa only [g, Int.cast_sub, Int.cast_natCast, Int.cast_sum, Int.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    · simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro i _; ring

private theorem lin7_sum1 {R : Type} [CommRing R] {ι : Type} (s : Finset ι)
    (a1 a2 a3 a4 a5 a6 a7 : ι → R) :
    420 * (∑ i ∈ s, a1 i) - 210 * (∑ i ∈ s, a2 i) + 140 * (∑ i ∈ s, a3 i) - 105 * (∑ i ∈ s, a4 i) +
      84 * (∑ i ∈ s, a5 i) - 70 * (∑ i ∈ s, a6 i) + 60 * (∑ i ∈ s, a7 i) =
    ∑ i ∈ s, (420 * a1 i - 210 * a2 i + 140 * a3 i - 105 * a4 i + 84 * a5 i - 70 * a6 i + 60 * a7 i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

theorem coord_combine_cast1 {q B sz start nodes : ℕ}
    (bin : ℕ → ℕ) (res : ℕ → ℕ) (sgn : ℕ → ℤ)
    {biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
      bL1 bU1 bL2 bU2 bL3 bU3 bL4 bU4 bL5 bU5 bL6 bU6 bL7 bU7 : ℕ}
    (hbiasLo : ((biasLo : ℕ) : ZMod (2 ^ (96 * nodes))) =
      420 * bL1 - 210 * bU2 + 140 * bL3 - 105 * bU4 + 84 * bL5 - 70 * bU6 + 60 * bL7)
    (hbiasHi : ((biasHi : ℕ) : ZMod (2 ^ (96 * nodes))) =
      420 * bU1 - 210 * bL2 + 140 * bU3 - 105 * bL4 + 84 * bU5 - 70 * bL6 + 60 * bU7)
    (h1 : ((L1 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL1 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 1 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U1 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU1 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 1 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h2 : ((L2 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL2 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 2 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U2 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU2 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 2 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h3 : ((L3 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL3 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 3 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U3 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU3 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 3 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h4 : ((L4 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL4 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 4 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U4 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU4 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 4 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h5 : ((L5 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL5 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 5 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U5 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU5 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 5 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h6 : ((L6 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL6 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 6 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U6 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU6 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 6 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i)
    (h7 : ((L7 : ℕ) : ZMod (2 ^ (96 * nodes))) - bL7 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowLoGen q B bin 7 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i ∧
      ((U7 : ℕ) : ZMod (2 ^ (96 * nodes))) - bU7 =
        ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) * ∑ i ∈ range nodes, ((rowHiGen q B bin 7 (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) * ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) :
    let p := combineNode nodes biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
    ((p.1 : ℕ) : ZMod (2 ^ (96 * nodes))) =
      ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) *
        (∑ i ∈ range nodes, ((shortLoGen q B bin (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) *
          ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) ∧
    ((p.2 : ℕ) : ZMod (2 ^ (96 * nodes))) =
      ∑ c ∈ range sz, (sgn c : ZMod (2 ^ (96 * nodes))) *
        (∑ i ∈ range nodes, ((shortHiGen q B bin (res c) (start + i) : ℤ) : ZMod (2 ^ (96 * nodes))) *
          ((2 ^ 96 : ℕ) : ZMod (2 ^ (96 * nodes))) ^ i) := by
  obtain ⟨hc1, hc2⟩ := combineNode_cast nodes biasLo biasHi L1 U1 L2 U2 L3 U3 L4 U4 L5 U5 L6 U6 L7 U7
  dsimp only
  constructor
  · rw [hc1, hbiasLo]
    have rearr : (420 * (L1 : ZMod (2 ^ (96 * nodes))) - 210 * U2 + 140 * L3 - 105 * U4 + 84 * L5 - 70 * U6 + 60 * L7) -
        (420 * bL1 - 210 * bU2 + 140 * bL3 - 105 * bU4 + 84 * bL5 - 70 * bU6 + 60 * bL7) =
        420 * (L1 - bL1) - 210 * (U2 - bU2) + 140 * (L3 - bL3) - 105 * (U4 - bU4) +
        84 * (L5 - bL5) - 70 * (U6 - bU6) + 60 * (L7 - bL7) := by ring
    rw [rearr, h1.1, h2.2, h3.1, h4.2, h5.1, h6.2, h7.1, lin7_sum1]
    apply Finset.sum_congr rfl; intro c _
    have hfac : ∀ a1 a2 a3 a4 a5 a6 a7 s : ZMod (2 ^ (96 * nodes)),
        420 * (s * a1) - 210 * (s * a2) + 140 * (s * a3) - 105 * (s * a4) +
          84 * (s * a5) - 70 * (s * a6) + 60 * (s * a7) =
        s * (420 * a1 - 210 * a2 + 140 * a3 - 105 * a4 + 84 * a5 - 70 * a6 + 60 * a7) := by
      intro _ _ _ _ _ _ _ _; ring
    rw [hfac, lin7_sum1]
    congr 1; apply Finset.sum_congr rfl; intro i _
    simp only [shortLoGen, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; ring
  · rw [hc2, hbiasHi]
    have rearr : (420 * (U1 : ZMod (2 ^ (96 * nodes))) - 210 * L2 + 140 * U3 - 105 * L4 + 84 * U5 - 70 * L6 + 60 * U7) -
        (420 * bU1 - 210 * bL2 + 140 * bU3 - 105 * bL4 + 84 * bU5 - 70 * bL6 + 60 * bU7) =
        420 * (U1 - bU1) - 210 * (L2 - bL2) + 140 * (U3 - bU3) - 105 * (L4 - bL4) +
        84 * (U5 - bU5) - 70 * (L6 - bL6) + 60 * (U7 - bU7) := by ring
    rw [rearr, h1.2, h2.1, h3.2, h4.1, h5.2, h6.1, h7.2, lin7_sum1]
    apply Finset.sum_congr rfl; intro c _
    have hfac : ∀ a1 a2 a3 a4 a5 a6 a7 s : ZMod (2 ^ (96 * nodes)),
        420 * (s * a1) - 210 * (s * a2) + 140 * (s * a3) - 105 * (s * a4) +
          84 * (s * a5) - 70 * (s * a6) + 60 * (s * a7) =
        s * (420 * a1 - 210 * a2 + 140 * a3 - 105 * a4 + 84 * a5 - 70 * a6 + 60 * a7) := by
      intro _ _ _ _ _ _ _ _; ring
    rw [hfac, lin7_sum1]
    congr 1; apply Finset.sum_congr rfl; intro i _
    simp only [shortHiGen, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]; ring

end O08DStride1Fast
end
