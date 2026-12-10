import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.EngineA2

noncomputable section
namespace Ap2PowScalarChain
open Finset Ap2PowWords Ap2PowMomentLaw Ap2PowDilate Ap2PowIntPoly Ap2PowSignedOps Ap2PowHistBank Ap2PowLogShort


def checkHighZero (W b n x : ℕ) : Bool :=
  slice W n b (W - b) x == 0

theorem of_checkHighZero {W b n : ℕ} (hb : b ≤ W) (hW : 0 < W) {f : ℕ → ℕ}
    (fit : Fits W n f) (ok : checkHighZero W b n (packed W n f) = true) :
    ∀ i < n, f i < 2 ^ b := by
  have h0 : slice W n b (W - b) (packed W n f) = 0 := beq_iff_eq.mp ok
  have hks : (W - b) + b ≤ W := by omega
  rw [slice_eq hW b (W - b) f fit hks] at h0
  intro i hi
  have hl := congrArg (lane W i) h0
  have hfit' : Fits W n (fun j => (f j >>> b) % 2 ^ (W - b)) := fun j _ =>
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [lane_word W n _ hfit' hi] at hl
  have hzero : lane W i 0 = 0 := by simp [lane]
  rw [hzero] at hl
  have hlt : f i >>> b < 2 ^ (W - b) := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr
    rw [← pow_add, show W - b + b = W by omega]
    exact fit i hi
  rw [Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow] at hl
  exact (Nat.div_eq_zero_iff.mp hl).resolve_left (Nat.two_pow_pos b).ne'

def convN (K : ℕ) (f g : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ range (min K (m + 1)), if m - i < K then f i * g (m - i) else 0

theorem convN_le_Linf {K bf bg : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < K, f i < 2 ^ bf) (hg : ∀ j < K, g j < 2 ^ bg) (m : ℕ) :
    convN K f g m ≤ K * (2 ^ bf * 2 ^ bg) := by
  have h1 : ∀ i ∈ range (min K (m + 1)), (if m - i < K then f i * g (m - i) else 0) ≤ 2 ^ bf * 2 ^ bg := by
    intro i hi
    have hiK : i < K := (mem_range.mp hi).trans_le (min_le_left _ _)
    split_ifs with hmi
    · exact Nat.mul_le_mul (hf i hiK).le (hg (m - i) hmi).le
    · exact Nat.zero_le _
  calc convN K f g m
      ≤ ∑ _i ∈ range (min K (m + 1)), 2 ^ bf * 2 ^ bg := Finset.sum_le_sum h1
    _ = min K (m + 1) * (2 ^ bf * 2 ^ bg) := by simp
    _ ≤ K * (2 ^ bf * 2 ^ bg) := Nat.mul_le_mul_right _ (min_le_left _ _)

theorem mulN_eq {W K : ℕ} (hW : 0 < W) (f g : ℕ → ℕ)
    (hf : Fits W K f) (hg : Fits W K g) (hp : Fits W (2 * K) (convN K f g)) :
    packed W K f * packed W K g = packed W (2 * K) (convN K f g) := by
  have hz : ∀ (a b : ℕ) (x : ℕ → ℕ),
      evalZ W a (fun i => (x i : ℤ)) = (packed W a x : ℤ) := by
    intro a b x
    simp [evalZ, packed, word]
  have hf' : (packed W K f : ℤ) = evalZ W K (fun i => (f i : ℤ)) := by simp [evalZ, packed, word]
  have hg' : (packed W K g : ℤ) = evalZ W K (fun j => (g j : ℤ)) := by simp [evalZ, packed, word]
  have hc' : (packed W (2 * K) (convN K f g) : ℤ) = evalZ W (2 * K) (fun m => (convN K f g m : ℤ)) := by
    simp [evalZ, packed, word]
  have hconv : convZ K (fun i => (f i : ℤ)) (fun j => (g j : ℤ)) = fun m => (convN K f g m : ℤ) := by
    funext m
    simp [convZ, convN]
  have hmul := Ap2PowIntPoly.evalZ_mul W K (fun i => (f i : ℤ)) (fun j => (g j : ℤ))
  rw [hconv] at hmul
  zify
  rw [hf', hg', hc']
  exact hmul

def mulSplitN (W K a b : ℕ) : ℕ × ℕ :=
  let p := a * b
  let hi := p >>> (W * K)
  (p - (hi <<< (W * K)), hi)

theorem mulSplitN_eq {W K : ℕ} (hW : 0 < W) (f g : ℕ → ℕ)
    (hf : Fits W K f) (hg : Fits W K g) (hp : Fits W (2 * K) (convN K f g)) :
    mulSplitN W K (packed W K f) (packed W K g) =
      (packed W K (convN K f g), packed W K (fun j => convN K f g (K + j))) := by
  have hm := mulN_eq hW f g hf hg hp
  have hp1 : Fits W K (convN K f g) := fun i hi => hp i (by omega)
  have hlow := packed_lt W K (convN K f g) hp1
  have hK2 : 2 * K = K + K := by omega
  have hsp := Ap2PowWords.split (2 ^ W) K K (convN K f g)
  have hhi : (packed W (2 * K) (convN K f g)) >>> (W * K) = packed W K (fun j => convN K f g (K + j)) := by
    rw [Nat.shiftRight_eq_div_pow]
    change word (2 ^ W) (2 * K) (convN K f g) / 2 ^ (W * K) = _
    rw [hK2, hsp, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos W)),
      Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlow), Nat.zero_add]
  have hlo : packed W (2 * K) (convN K f g) - ((packed W (2 * K) (convN K f g) >>> (W * K)) <<< (W * K)) =
      packed W K (convN K f g) := by
    rw [hhi, Nat.shiftLeft_eq]
    change word (2 ^ W) (2 * K) (convN K f g) - word (2 ^ W) K _ * 2 ^ (W * K) = _
    rw [hK2, hsp, pow_mul, Nat.mul_comm _ ((2 ^ W) ^ K), Nat.add_sub_cancel]
  unfold mulSplitN
  dsimp only
  rw [hm, hlo, hhi]

/-! ## Fast Bound Checks, Unsigned Chunked Polynomials, and Scalar Chain `S_1..S_8` -/

def checkHighZeroFast (W b n x : ℕ) : Bool :=
  sliceFast W n b (W - b) x == 0

theorem of_checkHighZeroFast {W b n : ℕ} (hb : b ≤ W) (hW : 0 < W) (hn : n < 2 ^ 28)
    {f : ℕ → ℕ} (fit : Fits W n f) (ok : checkHighZeroFast W b n (packed W n f) = true) :
    ∀ i < n, f i < 2 ^ b := by
  apply of_checkHighZero hb hW fit
  unfold checkHighZeroFast checkHighZero at *
  rwa [sliceFast_eq (by omega) hn] at ok

def truncChunkN (W K lim c x : ℕ) : ℕ :=
  let lo := c * K
  if lim ≤ lo then 0
  else if lo + K ≤ lim then x
  else
    let sh := W * (lim - lo)
    x - ((x >>> sh) <<< sh)

theorem truncChunkN_eq {W K lim c : ℕ} (hW : 0 < W) {f : ℕ → ℕ} (fit : Fits W K f) :
    truncChunkN W K lim c (packed W K f) =
      packed W K (fun i => if c * K + i < lim then f i else 0) := by
  unfold truncChunkN
  dsimp only
  by_cases h1 : lim ≤ c * K
  · rw [if_pos h1]
    symm
    exact Finset.sum_eq_zero fun i _ => by dsimp only; rw [if_neg (by omega), zero_mul]
  · rw [if_neg h1]
    by_cases h2 : c * K + K ≤ lim
    · rw [if_pos h2]
      exact pack_congr W K fun i hi => by rw [if_pos (by omega)]
    · rw [if_neg h2]
      let r := lim - c * K
      have hr : r < K := by omega
      have hK : K = r + (K - r) := by omega
      have hsp := Ap2PowWords.split (2 ^ W) r (K - r) f
      have hlow : word (2 ^ W) r f < 2 ^ (W * r) :=
        packed_lt W r f fun i hi => fit i (by omega)
      have hsh : (packed W K f) >>> (W * r) = packed W (K - r) (fun j => f (r + j)) := by
        rw [Nat.shiftRight_eq_div_pow]
        change word (2 ^ W) K f / 2 ^ (W * r) = _
        conv_lhs => arg 1; arg 2; rw [hK]
        rw [hsp, pow_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos W)),
          Nat.div_eq_of_lt (by rw [← pow_mul]; exact hlow), Nat.zero_add]
      have hlo : packed W K f - ((packed W K f >>> (W * r)) <<< (W * r)) = packed W r f := by
        rw [hsh, Nat.shiftLeft_eq]
        change word (2 ^ W) K f - word (2 ^ W) (K - r) (fun j => f (r + j)) * 2 ^ (W * r) = _
        conv_lhs => arg 1; arg 2; rw [hK]
        rw [hsp, pow_mul, Nat.mul_comm ((2 ^ W) ^ r), Nat.add_sub_cancel]
      change packed W K f - ((packed W K f >>> (W * r)) <<< (W * r)) = _
      rw [hlo, ← padded W r K f (by omega)]
      exact pack_congr W K fun i _ => by
        by_cases hir : i < r
        · rw [if_pos hir, if_pos (by dsimp [r] at hir; omega)]
        · rw [if_neg hir, if_neg (by dsimp [r] at hir; omega)]

def nChunks (K lim : ℕ) : ℕ := (lim + K - 1) / K

theorem lt_nChunks_iff {K lim c : ℕ} (hK : 0 < K) : c < nChunks K lim ↔ c * K < lim := by
  unfold nChunks
  rw [Nat.lt_div_iff_mul_lt hK]
  omega

def truncChunksN (W K lim : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range (min xs.length (nChunks K lim))).map (fun c => truncChunkN W K lim c (xs.getD c 0))

theorem truncChunksN_len (W K lim : ℕ) (xs : List ℕ) :
    (truncChunksN W K lim xs).length = min xs.length (nChunks K lim) := by
  simp [truncChunksN]

theorem truncChunksN_get (W K lim : ℕ) (xs : List ℕ) {c : ℕ}
    (hc : c < min xs.length (nChunks K lim)) :
    (truncChunksN W K lim xs).getD c 0 = truncChunkN W K lim c (xs.getD c 0) := by
  unfold truncChunksN
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
    Option.map_some, Option.getD_some]

def fullConvN (F G : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ x ∈ range (m + 1), F x * G (m - x)

private theorem sum_range_mul (n K : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ range (n * K), f x = ∑ i ∈ range n, ∑ r ∈ range K, f (i * K + r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem fullConvN_chunk {K nA nB : ℕ} (hK : 0 < K) {F G : ℕ → ℕ}
    (hF : ∀ x, nA * K ≤ x → F x = 0) (hG : ∀ y, nB * K ≤ y → G y = 0)
    (c m : ℕ) (hm : m < K) :
    fullConvN F G (c * K + m) =
      ∑ i ∈ range nA, ∑ j ∈ range nB,
        ((if i + j = c then convN K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
         (if i + j + 1 = c then convN K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0)) := by
  have hreidx : fullConvN F G (c * K + m) =
      ∑ x ∈ range (nA * K), ∑ y ∈ range (nB * K), if x + y = c * K + m then F x * G y else 0 := by
    unfold fullConvN
    have hsplit : ∀ x ∈ range (c * K + m + 1),
        F x * G (c * K + m - x) = ∑ y ∈ range (nB * K), if x + y = c * K + m then F x * G y else 0 := by
      intro x hx
      have hxle : x ≤ c * K + m := Nat.lt_succ_iff.mp (mem_range.mp hx)
      by_cases hy : c * K + m - x < nB * K
      · rw [Finset.sum_eq_single (c * K + m - x)]
        · rw [if_pos (by omega)]
        · intro y _ hne; rw [if_neg (by omega)]
        · intro hnot; exact (hnot (mem_range.mpr hy)).elim
      · have hGz : G (c * K + m - x) = 0 := hG _ (by omega)
        rw [hGz, mul_zero]
        symm
        apply Finset.sum_eq_zero
        intro y hyy
        have hyK : y < nB * K := mem_range.mp hyy
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hsplit]
    by_cases hA : c * K + m + 1 ≤ nA * K
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hA
      let L := c * K + m + 1
      change (∑ x ∈ range L, _) = _
      conv_rhs => rw [show nA * K = L + d from hd, Finset.sum_range_add]
      have hz : (∑ x ∈ range d, ∑ y ∈ range (nB * K),
          if L + x + y = c * K + m then F (L + x) * G y else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        dsimp only [L]; rw [if_neg (by omega)]
      rw [hz, Nat.add_zero]
    · have hle : nA * K ≤ c * K + m + 1 := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      conv_lhs => rw [hd, Finset.sum_range_add]
      have hz : (∑ x ∈ range d, ∑ y ∈ range (nB * K),
          if nA * K + x + y = c * K + m then F (nA * K + x) * G y else 0) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        apply Finset.sum_eq_zero; intro y _
        split_ifs
        · rw [hF (nA * K + x) (by omega), zero_mul]
        · rfl
      rw [hz, Nat.add_zero]
  rw [hreidx, sum_range_mul nA K]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hswap : (∑ r ∈ range K, ∑ y ∈ range (nB * K), if i * K + r + y = c * K + m then F (i * K + r) * G y else 0) =
      ∑ j ∈ range nB, ∑ r ∈ range K, ∑ s ∈ range K,
        if (i * K + r) + (j * K + s) = c * K + m then F (i * K + r) * G (j * K + s) else 0 := by
    rw [Finset.sum_comm, sum_range_mul nB K]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconv_eq : ∀ z, z < 2 * K →
      convN K (fun r => F (i * K + r)) (fun s => G (j * K + s)) z =
        ∑ r ∈ range K, ∑ s ∈ range K, if r + s = z then F (i * K + r) * G (j * K + s) else 0 := by
    intro z _
    unfold convN
    have hsub : ∀ r ∈ range (min K (z + 1)),
        (if z - r < K then F (i * K + r) * G (j * K + (z - r)) else 0) =
          ∑ s ∈ range K, if r + s = z then F (i * K + r) * G (j * K + s) else 0 := by
      intro r hr
      have hr_le : r ≤ z := Nat.lt_succ_iff.mp ((mem_range.mp hr).trans_le (min_le_right _ _))
      by_cases hzs : z - r < K
      · rw [if_pos hzs, Finset.sum_eq_single (z - r)]
        · rw [if_pos (by omega)]
        · intro s _ hne; rw [if_neg (by omega)]
        · intro hnot; exact (hnot (mem_range.mpr hzs)).elim
      · rw [if_neg hzs]
        symm
        apply Finset.sum_eq_zero; intro s hs
        have hsK : s < K := mem_range.mp hs
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hsub]
    by_cases hmin : K ≤ z + 1
    · rw [min_eq_left hmin]
    · have hlt : z + 1 ≤ K := by omega
      rw [min_eq_right hlt]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
      let L := z + 1
      change (∑ r ∈ range L, _) = _
      conv_rhs => arg 1; arg 1; rw [show K = L + d from hd]
      conv_rhs => rw [Finset.sum_range_add]
      have hz : (∑ r ∈ range d, ∑ s ∈ range K,
          if L + r + s = z then F (i * K + (L + r)) * G (j * K + s) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro r _
        apply Finset.sum_eq_zero; intro s _
        dsimp only [L]; rw [if_neg (by omega)]
      rw [hz, Nat.add_zero]
  have hcell : (∑ r ∈ range K, ∑ s ∈ range K,
      if (i * K + r) + (j * K + s) = c * K + m then F (i * K + r) * G (j * K + s) else 0) =
      (if i + j = c then ∑ r ∈ range K, ∑ s ∈ range K, if r + s = m then F (i * K + r) * G (j * K + s) else 0 else 0) +
      (if i + j + 1 = c then ∑ r ∈ range K, ∑ s ∈ range K, if r + s = K + m then F (i * K + r) * G (j * K + s) else 0 else 0) := by
    have hdisj : ¬ (i + j = c ∧ i + j + 1 = c) := by omega
    by_cases hc0 : i + j = c
    · rw [if_pos hc0, if_neg (by omega), Nat.add_zero]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
      have hrK := mem_range.mp hr; have hsK := mem_range.mp hs
      have hiff : (i * K + r) + (j * K + s) = c * K + m ↔ r + s = m := by
        rw [show (i * K + r) + (j * K + s) = (i + j) * K + (r + s) by ring, hc0]
        constructor <;> omega
      simp [hiff]
    · by_cases hc1 : i + j + 1 = c
      · rw [if_neg hc0, if_pos hc1, Nat.zero_add]
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
        have hrK := mem_range.mp hr; have hsK := mem_range.mp hs
        have hiff : (i * K + r) + (j * K + s) = c * K + m ↔ r + s = K + m := by
          have heq : c * K + m = (i + j) * K + (K + m) := by rw [← hc1]; ring
          rw [show (i * K + r) + (j * K + s) = (i + j) * K + (r + s) by ring, heq]
          omega
        simp [hiff]
      · rw [if_neg hc0, if_neg hc1, Nat.zero_add]
        apply Finset.sum_eq_zero; intro r hr
        apply Finset.sum_eq_zero; intro s hs
        have hrK := mem_range.mp hr; have hsK := mem_range.mp hs
        have hne : (i * K + r) + (j * K + s) ≠ c * K + m := by
          intro heq
          have heq' : (i + j) * K + (r + s) = c * K + m := by linarith
          rcases Nat.lt_trichotomy (i + j) c with hlt | heqc | hgt
          · have hle : i + j + 1 ≤ c := hlt
            by_cases hcc : i + j + 1 = c
            · exact hc1 hcc
            · have h2 : i + j + 2 ≤ c := by omega
              have hmul : (i + j + 2) * K ≤ c * K := Nat.mul_le_mul_right K h2
              rw [Nat.add_mul, Nat.add_mul] at hmul
              omega
          · exact hc0 heqc
          · have h1 : c + 1 ≤ i + j := hgt
            have hmul : (c + 1) * K ≤ (i + j) * K := Nat.mul_le_mul_right K h1
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
        rw [if_neg hne]
  rw [hcell, hconv_eq m (by omega), hconv_eq (K + m) (by omega)]

def listAddAt : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, v, x :: xs => (x + v) :: xs
  | k + 1, v, x :: xs => x :: listAddAt k v xs

theorem listAddAt_len (k v : ℕ) (xs : List ℕ) : (listAddAt k v xs).length = xs.length := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [listAddAt]
  | succ k ih => cases xs <;> simp [listAddAt, ih]

theorem listAddAt_getD (k v : ℕ) (xs : List ℕ) {c : ℕ} (hc : c < xs.length) :
    (listAddAt k v xs).getD c 0 = xs.getD c 0 + (if c = k then v else 0) := by
  induction k generalizing xs c with
  | zero =>
    cases xs with
    | nil => simp at hc
    | cons x xs' =>
      cases c with
      | zero => simp [listAddAt]
      | succ c' => simp [listAddAt]
  | succ k ih =>
    cases xs with
    | nil => simp at hc
    | cons x xs' =>
      cases c with
      | zero => simp [listAddAt]
      | succ c' =>
        simp only [listAddAt, List.length_cons] at hc ⊢
        simpa [Nat.succ.injEq] using ih xs' (by omega)

def chunkMulInner (W K nOut i a : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], acc => acc
  | j, b :: bs, acc =>
    let c := i + j
    let acc' :=
      if c < nOut then
        let p := mulSplitN W K a b
        let acc1 := listAddAt c p.1 acc
        if c + 1 < nOut then listAddAt (c + 1) p.2 acc1 else acc1
      else acc
    chunkMulInner W K nOut i a (j + 1) bs acc'

theorem chunkMulInner_len (W K nOut i a j₀ : ℕ) (bs acc : List ℕ) :
    (chunkMulInner W K nOut i a j₀ bs acc).length = acc.length := by
  induction bs generalizing j₀ acc with
  | nil => simp [chunkMulInner]
  | cons b bs ih =>
    dsimp only [chunkMulInner]
    rw [ih]
    split_ifs <;> simp [listAddAt_len]

theorem chunkMulInner_getD (W K nOut i a j₀ : ℕ) (bs acc : List ℕ) (hacc : acc.length = nOut)
    {c : ℕ} (hc : c < nOut) :
    (chunkMulInner W K nOut i a j₀ bs acc).getD c 0 =
      acc.getD c 0 + ∑ j ∈ range bs.length,
        ((if i + (j₀ + j) = c then (mulSplitN W K a (bs.getD j 0)).1 else 0) +
         (if i + (j₀ + j) + 1 = c then (mulSplitN W K a (bs.getD j 0)).2 else 0)) := by
  induction bs generalizing j₀ acc with
  | nil => simp [chunkMulInner]
  | cons b bs ih =>
    dsimp only [chunkMulInner, List.length_cons]
    let p := mulSplitN W K a b
    let acc' :=
      if i + j₀ < nOut then
        if i + j₀ + 1 < nOut then listAddAt (i + j₀ + 1) p.2 (listAddAt (i + j₀) p.1 acc)
        else listAddAt (i + j₀) p.1 acc
      else acc
    have hlen' : acc'.length = nOut := by
      dsimp only [acc']; split_ifs <;> simp [listAddAt_len, hacc]
    rw [ih (j₀ + 1) acc' hlen', Finset.sum_range_succ']
    have hstep : acc'.getD c 0 =
        acc.getD c 0 + ((if i + j₀ = c then p.1 else 0) + (if i + j₀ + 1 = c then p.2 else 0)) := by
      dsimp only [acc']
      have hc_acc : c < acc.length := hacc ▸ hc
      by_cases hcn : i + j₀ < nOut
      · rw [if_pos hcn]
        by_cases hcn1 : i + j₀ + 1 < nOut
        · rw [if_pos hcn1, listAddAt_getD _ _ _ (by rw [listAddAt_len]; exact hc_acc),
            listAddAt_getD _ _ _ hc_acc]
          simp only [eq_comm]; ring
        · rw [if_neg hcn1, listAddAt_getD _ _ _ hc_acc]
          have hne : c ≠ i + j₀ + 1 := by omega
          simp only [eq_comm, if_neg hne, Nat.add_zero]
      · rw [if_neg hcn]
        have hne0 : i + j₀ ≠ c := by omega
        have hne1 : i + j₀ + 1 ≠ c := by omega
        simp [hne0, hne1]
    rw [hstep, add_assoc]
    congr 1
    rw [Nat.add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [List.getD_cons_succ]
      congr 2 <;> congr 1 <;> omega

def chunkMulOuter (W K nOut : ℕ) : ℕ → List ℕ → List ℕ → List ℕ → List ℕ
  | _, [], _, acc => acc
  | i, a :: as, bs, acc =>
    chunkMulOuter W K nOut (i + 1) as bs (chunkMulInner W K nOut i a 0 bs acc)

theorem chunkMulOuter_len (W K nOut i₀ : ℕ) (as bs acc : List ℕ) :
    (chunkMulOuter W K nOut i₀ as bs acc).length = acc.length := by
  induction as generalizing i₀ acc with
  | nil => simp [chunkMulOuter]
  | cons a as ih =>
    dsimp only [chunkMulOuter]
    rw [ih, chunkMulInner_len]

theorem chunkMulOuter_getD (W K nOut i₀ : ℕ) (as bs acc : List ℕ) (hacc : acc.length = nOut)
    {c : ℕ} (hc : c < nOut) :
    (chunkMulOuter W K nOut i₀ as bs acc).getD c 0 =
      acc.getD c 0 + ∑ i ∈ range as.length, ∑ j ∈ range bs.length,
        ((if (i₀ + i) + j = c then (mulSplitN W K (as.getD i 0) (bs.getD j 0)).1 else 0) +
         (if (i₀ + i) + j + 1 = c then (mulSplitN W K (as.getD i 0) (bs.getD j 0)).2 else 0)) := by
  induction as generalizing i₀ acc with
  | nil => simp [chunkMulOuter]
  | cons a as ih =>
    dsimp only [chunkMulOuter, List.length_cons]
    have hlen' : (chunkMulInner W K nOut i₀ a 0 bs acc).length = nOut := by
      rw [chunkMulInner_len, hacc]
    rw [ih (i₀ + 1) _ hlen', chunkMulInner_getD W K nOut i₀ a 0 bs acc hacc hc,
      Finset.sum_range_succ', add_assoc]
    congr 1
    rw [Nat.add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [List.getD_cons_succ, show i₀ + 1 + i = i₀ + (i + 1) by omega]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp

def chunkMulN (W K nOut : ℕ) (as bs : List ℕ) : List ℕ :=
  chunkMulOuter W K nOut 0 as bs (List.replicate nOut 0)

theorem chunkMulN_len (W K nOut : ℕ) (as bs : List ℕ) :
    (chunkMulN W K nOut as bs).length = nOut := by
  unfold chunkMulN
  rw [chunkMulOuter_len, List.length_replicate]

theorem chunkMulN_eq {W K nOut bf bg : ℕ} (hW : 0 < W) (hK : 0 < K)
    {as bs : List ℕ} {F G : ℕ → ℕ}
    (has : ∀ i < as.length, as.getD i 0 = packed W K (fun r => F (i * K + r)))
    (hbs : ∀ j < bs.length, bs.getD j 0 = packed W K (fun s => G (j * K + s)))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → G y = 0)
    (hF : ∀ x < as.length * K, F x < 2 ^ bf)
    (hG : ∀ y < bs.length * K, G y < 2 ^ bg)
    (hbf : bf ≤ W) (hbg : bg ≤ W)
    (hKcap : K * (2 ^ bf * 2 ^ bg) < 2 ^ W) :
    ∀ c < nOut, (chunkMulN W K nOut as bs).getD c 0 =
      packed W K (fun m => fullConvN F G (c * K + m)) := by
  intro c hc
  unfold chunkMulN
  have hrep : (List.replicate nOut 0).length = nOut := List.length_replicate ..
  rw [chunkMulOuter_getD W K nOut 0 as bs (List.replicate nOut 0) hrep hc]
  have hacc0 : (List.replicate nOut 0).getD c 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, hc]
  rw [hacc0, Nat.zero_add]
  have hpair : ∀ i ∈ range as.length, ∀ j ∈ range bs.length,
      mulSplitN W K (as.getD i 0) (bs.getD j 0) =
        (packed W K (convN K (fun r => F (i * K + r)) (fun s => G (j * K + s))),
         packed W K (fun m => convN K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m))) := by
    intro i hi j hj
    have hiL := mem_range.mp hi; have hjL := mem_range.mp hj
    rw [has i hiL, hbs j hjL]
    have hfi : Fits W K (fun r => F (i * K + r)) := fun r hr =>
      (hF (i * K + r) (by nlinarith)).trans_le (Nat.pow_le_pow_right (by decide) hbf)
    have hgj : Fits W K (fun s => G (j * K + s)) := fun s hs =>
      (hG (j * K + s) (by nlinarith)).trans_le (Nat.pow_le_pow_right (by decide) hbg)
    have hfi_b : ∀ r < K, F (i * K + r) < 2 ^ bf := fun r hr => hF _ (by nlinarith)
    have hgj_b : ∀ s < K, G (j * K + s) < 2 ^ bg := fun s hs => hG _ (by nlinarith)
    have hp : Fits W (2 * K) (convN K (fun r => F (i * K + r)) (fun s => G (j * K + s))) := fun z _ =>
      (convN_le_Linf hfi_b hgj_b z).trans_lt hKcap
    exact mulSplitN_eq hW _ _ hfi hgj hp
  have hsum_pack : ∀ {α : Type} (s : Finset α) (fn : α → ℕ → ℕ),
      (∑ x ∈ s, packed W K (fn x)) = packed W K (fun m => ∑ x ∈ s, fn x m) := by
    intro α s fn
    classical
    induction s using Finset.induction_on with
    | empty => simp [packed, word]
    | @insert x s hxs ih =>
      rw [Finset.sum_insert hxs, ih, pack_add]
      refine pack_congr W K fun m _ => by rw [Finset.sum_insert hxs]
  have hite : ∀ (P : Prop) [Decidable P] (fn : ℕ → ℕ),
      (if P then packed W K fn else 0) = packed W K (fun m => if P then fn m else 0) := fun P _ fn => by
    split_ifs <;> simp [packed, word]
  have hbody : (∑ i ∈ range as.length, ∑ j ∈ range bs.length,
      ((if 0 + i + j = c then (mulSplitN W K (as.getD i 0) (bs.getD j 0)).1 else 0) +
       (if 0 + i + j + 1 = c then (mulSplitN W K (as.getD i 0) (bs.getD j 0)).2 else 0))) =
      packed W K (fun m => ∑ i ∈ range as.length, ∑ j ∈ range bs.length,
        ((if i + j = c then convN K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
         (if i + j + 1 = c then convN K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0))) := by
    have h1 : (∑ i ∈ range as.length, ∑ j ∈ range bs.length,
        ((if 0 + i + j = c then (mulSplitN W K (as.getD i 0) (bs.getD j 0)).1 else 0) +
         (if 0 + i + j + 1 = c then (mulSplitN W K (as.getD i 0) (bs.getD j 0)).2 else 0))) =
        ∑ i ∈ range as.length, packed W K (fun m => ∑ j ∈ range bs.length,
          ((if i + j = c then convN K (fun r => F (i * K + r)) (fun s => G (j * K + s)) m else 0) +
           (if i + j + 1 = c then convN K (fun r => F (i * K + r)) (fun s => G (j * K + s)) (K + m) else 0))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hsum_pack]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hpair i hi j hj]
      simp only [Nat.zero_add, hite, pack_add]
    rw [h1, hsum_pack]
  rw [hbody]
  refine pack_congr W K fun m hm => ?_
  exact (fullConvN_chunk hK hF0 hG0 c m hm).symm

/-! ## Canonical Grid Parameters, Scalar Chain `S_1..S_8`, and `s8Mom` -/


def listAddAt2 (k v : ℕ) (xs : List ℕ) : List ℕ :=
  if k < xs.length then xs.set k (xs.getD k 0 + 2 * v) else xs

theorem listAddAt2_len (k v : ℕ) (xs : List ℕ) : (listAddAt2 k v xs).length = xs.length := by
  unfold listAddAt2; split_ifs <;> simp

theorem listAddAt2_getD (k v : ℕ) (xs : List ℕ) {c : ℕ} (hc : c < xs.length) :
    (listAddAt2 k v xs).getD c 0 = xs.getD c 0 + (if k = c then 2 * v else 0) := by
  unfold listAddAt2
  by_cases hk : k < xs.length
  · rw [if_pos hk]
    by_cases hkc : k = c
    · subst hkc
      simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_self hk, Option.getD_some]
    · simp only [hkc, ↓reduceIte, Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_set_ne hkc]
  · rw [if_neg hk]
    have hne : k ≠ c := fun h => hk (h ▸ hc)
    simp [hne]

def chunkSqDiag (W K nOut a idx : ℕ) (acc : List ℕ) : List ℕ :=
  if 2 * idx < nOut then
    let p := mulSplitN W K a a
    let acc1 := listAddAt (2 * idx) p.1 acc
    if 2 * idx + 1 < nOut then listAddAt (2 * idx + 1) p.2 acc1 else acc1
  else acc

theorem chunkSqDiag_len (W K nOut a idx : ℕ) (acc : List ℕ) :
    (chunkSqDiag W K nOut a idx acc).length = acc.length := by
  unfold chunkSqDiag; split_ifs <;> simp [listAddAt_len]

theorem chunkSqDiag_getD (W K nOut a idx : ℕ) (acc : List ℕ) (hacc : acc.length = nOut)
    {c : ℕ} (hc : c < nOut) :
    (chunkSqDiag W K nOut a idx acc).getD c 0 =
      acc.getD c 0 + ((if idx + idx = c then (mulSplitN W K a a).1 else 0) +
        (if idx + idx + 1 = c then (mulSplitN W K a a).2 else 0)) := by
  unfold chunkSqDiag
  by_cases h0 : 2 * idx < nOut
  · rw [if_pos h0]
    have hl1 : (listAddAt (2 * idx) (mulSplitN W K a a).1 acc).length = nOut := by
      rw [listAddAt_len, hacc]
    by_cases h1 : 2 * idx + 1 < nOut
    · rw [if_pos h1, listAddAt_getD _ _ _ (hl1 ▸ hc), listAddAt_getD _ _ _ (hacc ▸ hc)]
      simp only [Nat.two_mul]
      split_ifs <;> omega
    · rw [if_neg h1, listAddAt_getD _ _ _ (hacc ▸ hc)]
      simp only [Nat.two_mul]
      have hne : idx + idx + 1 ≠ c := by omega
      simp only [hne, ↓reduceIte]
      split_ifs <;> omega
  · rw [if_neg h0]
    have hne1 : idx + idx ≠ c := by omega
    have hne2 : idx + idx + 1 ≠ c := by omega
    simp [hne1, hne2]

def chunkSqOff (W K nOut i a : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], acc => acc
  | j, b :: bs, acc =>
    let acc' :=
      if i + j < nOut then
        let p := mulSplitN W K a b
        let acc1 := listAddAt2 (i + j) p.1 acc
        if i + j + 1 < nOut then listAddAt2 (i + j + 1) p.2 acc1 else acc1
      else acc
    chunkSqOff W K nOut i a (j + 1) bs acc'

theorem chunkSqOff_len (W K nOut i a j₀ : ℕ) (bs acc : List ℕ) :
    (chunkSqOff W K nOut i a j₀ bs acc).length = acc.length := by
  induction bs generalizing j₀ acc with
  | nil => simp [chunkSqOff]
  | cons b bs ih =>
    dsimp only [chunkSqOff]
    rw [ih]
    split_ifs <;> simp [listAddAt2_len]

theorem chunkSqOff_getD (W K nOut i a j₀ : ℕ) (bs acc : List ℕ) (hacc : acc.length = nOut)
    {c : ℕ} (hc : c < nOut) :
    (chunkSqOff W K nOut i a j₀ bs acc).getD c 0 =
      acc.getD c 0 + ∑ k ∈ range bs.length,
        2 * ((if i + (j₀ + k) = c then (mulSplitN W K a (bs.getD k 0)).1 else 0) +
             (if i + (j₀ + k) + 1 = c then (mulSplitN W K a (bs.getD k 0)).2 else 0)) := by
  induction bs generalizing j₀ acc with
  | nil => simp [chunkSqOff]
  | cons b bs ih =>
    have hstep_len : (if i + j₀ < nOut then
        let p := mulSplitN W K a b
        let acc1 := listAddAt2 (i + j₀) p.1 acc
        if i + j₀ + 1 < nOut then listAddAt2 (i + j₀ + 1) p.2 acc1 else acc1
      else acc).length = nOut := by
      split_ifs <;> simp [listAddAt2_len, hacc]
    have hstep_get : (if i + j₀ < nOut then
        let p := mulSplitN W K a b
        let acc1 := listAddAt2 (i + j₀) p.1 acc
        if i + j₀ + 1 < nOut then listAddAt2 (i + j₀ + 1) p.2 acc1 else acc1
      else acc).getD c 0 =
        acc.getD c 0 + 2 * ((if i + (j₀ + 0) = c then (mulSplitN W K a b).1 else 0) +
          (if i + (j₀ + 0) + 1 = c then (mulSplitN W K a b).2 else 0)) := by
      by_cases h0 : i + j₀ < nOut
      · rw [if_pos h0]
        have hl1 : (listAddAt2 (i + j₀) (mulSplitN W K a b).1 acc).length = nOut := by
          rw [listAddAt2_len, hacc]
        by_cases h1 : i + j₀ + 1 < nOut
        · rw [if_pos h1, listAddAt2_getD _ _ _ (hl1 ▸ hc), listAddAt2_getD _ _ _ (hacc ▸ hc)]
          simp only [Nat.add_zero]
          split_ifs <;> omega
        · rw [if_neg h1, listAddAt2_getD _ _ _ (hacc ▸ hc)]
          have hne : i + j₀ + 1 ≠ c := by omega
          simp only [Nat.add_zero, hne, ↓reduceIte]
          split_ifs <;> omega
      · rw [if_neg h0]
        have hne1 : i + j₀ ≠ c := by omega
        have hne2 : i + j₀ + 1 ≠ c := by omega
        simp [hne1, hne2]
    dsimp only [chunkSqOff]
    rw [ih (j₀ + 1) _ hstep_len, hstep_get, List.length_cons, Finset.sum_range_succ']
    have heq_s : (∑ k ∈ range bs.length,
        2 * ((if i + (j₀ + (k + 1)) = c then (mulSplitN W K a ((b :: bs).getD (k + 1) 0)).1 else 0) +
             (if i + (j₀ + (k + 1)) + 1 = c then (mulSplitN W K a ((b :: bs).getD (k + 1) 0)).2 else 0))) =
        ∑ k ∈ range bs.length,
        2 * ((if i + (j₀ + 1 + k) = c then (mulSplitN W K a (bs.getD k 0)).1 else 0) +
             (if i + (j₀ + 1 + k) + 1 = c then (mulSplitN W K a (bs.getD k 0)).2 else 0)) :=
      Finset.sum_congr rfl fun k _ => by simp only [List.getD_cons_succ, show j₀ + (k + 1) = j₀ + 1 + k by omega]
    rw [heq_s]
    simp only [List.getD_cons_zero, Nat.add_zero]
    rw [Nat.add_assoc]
    congr 1
    rw [Nat.add_comm]

def chunkSqOuter (W K nOut : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], acc => acc
  | i, a :: as, acc =>
    let acc1 := chunkSqDiag W K nOut a i acc
    let acc2 := chunkSqOff W K nOut i a (i + 1) as acc1
    chunkSqOuter W K nOut (i + 1) as acc2

theorem chunkSqOuter_len (W K nOut i₀ : ℕ) (as acc : List ℕ) :
    (chunkSqOuter W K nOut i₀ as acc).length = acc.length := by
  induction as generalizing i₀ acc with
  | nil => simp [chunkSqOuter]
  | cons a as ih =>
    dsimp only [chunkSqOuter]
    rw [ih, chunkSqOff_len, chunkSqDiag_len]

theorem chunkSqOuter_getD (W K nOut i₀ : ℕ) (as acc : List ℕ) (hacc : acc.length = nOut)
    {c : ℕ} (hc : c < nOut) :
    (chunkSqOuter W K nOut i₀ as acc).getD c 0 =
      acc.getD c 0 + ∑ i ∈ range as.length,
        (((if (i₀ + i) + (i₀ + i) = c then (mulSplitN W K (as.getD i 0) (as.getD i 0)).1 else 0) +
          (if (i₀ + i) + (i₀ + i) + 1 = c then (mulSplitN W K (as.getD i 0) (as.getD i 0)).2 else 0)) +
         ∑ k ∈ range (as.length - 1 - i),
           2 * ((if (i₀ + i) + ((i₀ + i + 1) + k) = c then
                   (mulSplitN W K (as.getD i 0) (as.getD (i + 1 + k) 0)).1 else 0) +
                (if (i₀ + i) + ((i₀ + i + 1) + k) + 1 = c then
                   (mulSplitN W K (as.getD i 0) (as.getD (i + 1 + k) 0)).2 else 0))) := by
  induction as generalizing i₀ acc with
  | nil => simp [chunkSqOuter]
  | cons a as ih =>
    have h1_len : (chunkSqDiag W K nOut a i₀ acc).length = nOut := by
      rw [chunkSqDiag_len, hacc]
    have h2_len : (chunkSqOff W K nOut i₀ a (i₀ + 1) as (chunkSqDiag W K nOut a i₀ acc)).length = nOut := by
      rw [chunkSqOff_len, h1_len]
    dsimp only [chunkSqOuter]
    rw [ih (i₀ + 1) _ h2_len, chunkSqOff_getD W K nOut i₀ a (i₀ + 1) as _ h1_len hc,
      chunkSqDiag_getD W K nOut a i₀ acc hacc hc]
    rw [List.length_cons, Finset.sum_range_succ']
    have htail : (∑ i ∈ range as.length,
        (((if i₀ + 1 + i + (i₀ + 1 + i) = c then (mulSplitN W K (as.getD i 0) (as.getD i 0)).1 else 0) +
          (if i₀ + 1 + i + (i₀ + 1 + i) + 1 = c then (mulSplitN W K (as.getD i 0) (as.getD i 0)).2 else 0)) +
         ∑ k ∈ range (as.length - 1 - i),
           2 * ((if i₀ + 1 + i + (i₀ + 1 + i + 1 + k) = c then
                   (mulSplitN W K (as.getD i 0) (as.getD (i + 1 + k) 0)).1 else 0) +
                (if i₀ + 1 + i + (i₀ + 1 + i + 1 + k) + 1 = c then
                   (mulSplitN W K (as.getD i 0) (as.getD (i + 1 + k) 0)).2 else 0)))) =
        ∑ i ∈ range as.length,
        (((if i₀ + (i + 1) + (i₀ + (i + 1)) = c then (mulSplitN W K ((a :: as).getD (i + 1) 0) ((a :: as).getD (i + 1) 0)).1 else 0) +
          (if i₀ + (i + 1) + (i₀ + (i + 1)) + 1 = c then (mulSplitN W K ((a :: as).getD (i + 1) 0) ((a :: as).getD (i + 1) 0)).2 else 0)) +
         ∑ k ∈ range (as.length + 1 - 1 - (i + 1)),
           2 * ((if i₀ + (i + 1) + (i₀ + (i + 1) + 1 + k) = c then
                   (mulSplitN W K ((a :: as).getD (i + 1) 0) ((a :: as).getD (i + 1 + 1 + k) 0)).1 else 0) +
                (if i₀ + (i + 1) + (i₀ + (i + 1) + 1 + k) + 1 = c then
                   (mulSplitN W K ((a :: as).getD (i + 1) 0) ((a :: as).getD (i + 1 + 1 + k) 0)).2 else 0))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.getD_cons_succ, show i₀ + 1 + i = i₀ + (i + 1) by omega,
        show as.length + 1 - 1 - (i + 1) = as.length - 1 - i by omega]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [show i + 1 + 1 + k = (i + 1 + k) + 1 by omega, List.getD_cons_succ]
    have hhead :
        ((if i₀ + i₀ = c then (mulSplitN W K a a).1 else 0) +
         (if i₀ + i₀ + 1 = c then (mulSplitN W K a a).2 else 0)) +
        ∑ k ∈ range as.length,
          2 * ((if i₀ + (i₀ + 1 + k) = c then (mulSplitN W K a (as.getD k 0)).1 else 0) +
               (if i₀ + (i₀ + 1 + k) + 1 = c then (mulSplitN W K a (as.getD k 0)).2 else 0)) =
        (((if i₀ + 0 + (i₀ + 0) = c then (mulSplitN W K ((a :: as).getD 0 0) ((a :: as).getD 0 0)).1 else 0) +
          (if i₀ + 0 + (i₀ + 0) + 1 = c then (mulSplitN W K ((a :: as).getD 0 0) ((a :: as).getD 0 0)).2 else 0)) +
         ∑ k ∈ range (as.length + 1 - 1 - 0),
           2 * ((if i₀ + 0 + (i₀ + 0 + 1 + k) = c then
                   (mulSplitN W K ((a :: as).getD 0 0) ((a :: as).getD (0 + 1 + k) 0)).1 else 0) +
                (if i₀ + 0 + (i₀ + 0 + 1 + k) + 1 = c then
                   (mulSplitN W K ((a :: as).getD 0 0) ((a :: as).getD (0 + 1 + k) 0)).2 else 0))) := by
      simp only [Nat.add_zero, Nat.zero_add, List.getD_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]
      congr 1; apply Finset.sum_congr rfl; intro k _
      rw [show (1 + k : ℕ) = k + 1 by omega, List.getD_cons_succ]
    rw [Nat.add_assoc, Nat.add_assoc]
    congr 1
    rw [htail, ← hhead]
    omega

private theorem sum_upper_eq (n : ℕ) (T : ℕ → ℕ → ℕ) (hsym : ∀ i j, T i j = T j i) :
    ∑ i ∈ range n, (T i i + ∑ k ∈ range (n - 1 - i), 2 * T i (i + 1 + k)) =
      ∑ i ∈ range n, ∑ j ∈ range n, T i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (∑ i ∈ range n, (T i i + ∑ k ∈ range (n - i), 2 * T i (i + 1 + k))) =
        (∑ i ∈ range n, (T i i + ∑ k ∈ range (n - 1 - i), 2 * T i (i + 1 + k))) +
        ∑ i ∈ range n, 2 * T i n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      have hlen : n - i = (n - 1 - i) + 1 := by omega
      rw [hlen, Finset.sum_range_succ, show i + 1 + (n - 1 - i) = n by omega]
      omega
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Finset.range_zero,
      Finset.sum_empty, Nat.add_zero, hsplit, ih]
    have hcol : ∑ i ∈ range n, 2 * T i n = (∑ i ∈ range n, T i n) + ∑ j ∈ range n, T n j := by
      rw [show (∑ i ∈ range n, 2 * T i n) = 2 * ∑ i ∈ range n, T i n by rw [Finset.mul_sum], two_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => hsym j n
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => T n j)]
    have hinner : ∑ i ∈ range n, ∑ j ∈ range (n + 1), T i j =
        (∑ i ∈ range n, ∑ j ∈ range n, T i j) + ∑ i ∈ range n, T i n := by
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [hinner, hcol]
    omega

theorem mulSplitN_comm (W K a b : ℕ) : mulSplitN W K a b = mulSplitN W K b a := by
  simp only [mulSplitN, Nat.mul_comm]

def chunkSqN (W K nOut : ℕ) (as : List ℕ) : List ℕ :=
  chunkSqOuter W K nOut 0 as (List.replicate nOut 0)

theorem chunkSqN_len (W K nOut : ℕ) (as : List ℕ) :
    (chunkSqN W K nOut as).length = nOut := by
  unfold chunkSqN
  rw [chunkSqOuter_len, List.length_replicate]

theorem chunkSqN_eq_chunkMulN (W K nOut : ℕ) (as : List ℕ) :
    chunkSqN W K nOut as = chunkMulN W K nOut as as := by
  refine List.ext_getElem (by rw [chunkSqN_len, chunkMulN_len]) fun c hc1 hc2 => ?_
  have hc : c < nOut := by rwa [chunkSqN_len] at hc1
  have hL : (chunkSqN W K nOut as).getD c 0 = (chunkSqN W K nOut as)[c] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1]
  have hR : (chunkMulN W K nOut as as).getD c 0 = (chunkMulN W K nOut as as)[c] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2]
  rw [← hL, ← hR]
  unfold chunkSqN chunkMulN
  have hrep : (List.replicate nOut 0).length = nOut := List.length_replicate ..
  rw [chunkSqOuter_getD W K nOut 0 as _ hrep hc, chunkMulOuter_getD W K nOut 0 as as _ hrep hc]
  congr 1
  let T : ℕ → ℕ → ℕ := fun i j =>
    (if i + j = c then (mulSplitN W K (as.getD i 0) (as.getD j 0)).1 else 0) +
    (if i + j + 1 = c then (mulSplitN W K (as.getD i 0) (as.getD j 0)).2 else 0)
  have hsym : ∀ i j, T i j = T j i := fun i j => by
    dsimp [T]; rw [Nat.add_comm j i, mulSplitN_comm W K (as.getD i 0) (as.getD j 0)]
  have hsu := sum_upper_eq as.length T hsym
  simp only [Nat.zero_add] at hsu ⊢
  exact hsu

def ws (k : ℕ) : ℕ := if k ≤ 2 then 16 else 8
def jBase (k : ℕ) : ℕ := (512 / 2 ^ k) * 29576
def Kchunk (k : ℕ) : ℕ := c1ChunkBlks k * 2 ^ (19 - k)

def d1Chunk (k : ℕ) : ℕ :=
  match k with
  | 0 => 24
  | 1 => 24
  | 2 => 24
  | 3 => 24
  | _ => 23

def JStart (k : ℕ) : ℕ :=
  match k with
  | 0 => 115892896
  | 1 => 57946448
  | 2 => 28973216
  | 3 => 14486608
  | _ => 7243304

def NGrid (k : ℕ) : ℕ :=
  match k with
  | 0 => 684216
  | 1 => 332098
  | 2 => 163936
  | 3 => 163397
  | _ => 81153

def JEnd (k : ℕ) : ℕ := JStart k + ws k * (NGrid k - 1)

def stageStride (p : ℕ) : ℕ :=
  match p with
  | 5 => 4
  | 6 => 16
  | 7 => 64
  | 8 => 256
  | _ => 1

def limStage (k p : ℕ) : ℕ :=
  JEnd k / stageStride p + 1 - (p * jBase k) / stageStride p

def KStage (k p : ℕ) : ℕ := Kchunk k / stageStride p

def nOutStage (k p : ℕ) : ℕ :=
  if p = 1 then c1NumChunks k else (limStage k p + KStage k p - 1) / KStage k p

def chunk8Groups {α : Type*} : List α → List (List α)
  | [] => []
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    [a, b, c, d, e, f, g, h] :: chunk8Groups rest
  | xs => [xs]

def sum8Groups : List ℕ → List ℕ
  | [] => []
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    (a + b + c + d + e + f + g + h) :: sum8Groups rest
  | xs => [xs.foldl (· + ·) 0]

theorem chunk8Groups_flatten {α : Type*} (xs : List α) : (chunk8Groups xs).flatten = xs := by
  induction xs using chunk8Groups.induct with
  | case1 => rfl
  | case2 a b c d e f g h rest ih => simp only [chunk8Groups, List.flatten_cons, ih, List.cons_append, List.nil_append]
  | case3 xs _ => simp [chunk8Groups]

theorem chunk8Groups_mem_le {α : Type*} {xs g : List α} (hg : g ∈ chunk8Groups xs) : g.length ≤ 8 := by
  induction xs using chunk8Groups.induct with
  | case1 => simp [chunk8Groups] at hg
  | case2 a b c d e f g' h rest ih =>
    simp only [chunk8Groups, List.mem_cons] at hg
    rcases hg with rfl | hmem
    · simp
    · exact ih hmem
  | case3 ys _ h2 =>
    simp only [chunk8Groups, List.mem_singleton] at hg
    subst hg
    cases g with
    | nil => simp
    | cons a l1 => cases l1 with | nil => simp | cons b l2 =>
      cases l2 with | nil => simp | cons c l3 =>
      cases l3 with | nil => simp | cons d l4 =>
      cases l4 with | nil => simp | cons e l5 =>
      cases l5 with | nil => simp | cons f l6 =>
      cases l6 with | nil => simp | cons g' l7 =>
      cases l7 with | nil => simp | cons h' rest =>
        exact absurd rfl (h2 a b c d e f g' h' rest)

theorem chunk8Groups_mem_elem {α : Type*} {xs g : List α} {x : α} (hg : g ∈ chunk8Groups xs) (hx : x ∈ g) : x ∈ xs := by
  rw [← chunk8Groups_flatten xs, List.mem_flatten]
  exact ⟨g, hg, hx⟩

theorem sum8Groups_eq_map_chunk8 {α : Type*} (fn : α → ℕ) (xs : List α) :
    sum8Groups (xs.map fn) = (chunk8Groups xs).map (fun g => (g.map fn).foldl (· + ·) 0) := by
  induction xs using chunk8Groups.induct with
  | case1 => rfl
  | case2 a b c d e f g h rest ih =>
    simp only [List.map_cons, List.map_nil, sum8Groups, chunk8Groups, List.foldl_cons, List.foldl_nil, Nat.zero_add, ih]
  | case3 ys _ h2 =>
    cases ys with
    | nil => rfl
    | cons a l1 => cases l1 with | nil => simp [sum8Groups, chunk8Groups] | cons b l2 =>
      cases l2 with | nil => simp [sum8Groups, chunk8Groups] | cons c l3 =>
      cases l3 with | nil => simp [sum8Groups, chunk8Groups] | cons d l4 =>
      cases l4 with | nil => simp [sum8Groups, chunk8Groups] | cons e l5 =>
      cases l5 with | nil => simp [sum8Groups, chunk8Groups] | cons f l6 =>
      cases l6 with | nil => simp [sum8Groups, chunk8Groups] | cons g l7 =>
      cases l7 with | nil => simp [sum8Groups, chunk8Groups] | cons h' rest =>
        exact absurd rfl (h2 a b c d e f g h' rest)

theorem foldl_add_packed {α : Type*} {W M : ℕ} (hW : 0 < W) (idx : List α) (f : α → ℕ → ℕ)
    (accFn : ℕ → ℕ) (hacc : ∀ i < M, accFn i + (idx.map (fun u => f u i)).sum < 2 ^ W) :
    (idx.map (fun u => packed W M (f u))).foldl (· + ·) (packed W M accFn) =
      packed W M (fun i => accFn i + (idx.map (fun u => f u i)).sum) := by
  induction idx generalizing accFn with
  | nil => simp
  | cons u rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hf_fit : Fits W M (f u) := fun i hi => by
      have := hacc i hi; simp only [List.map_cons, List.sum_cons] at this; omega
    have hacc_fit : Fits W M accFn := fun i hi => by
      have := hacc i hi; simp only [List.map_cons, List.sum_cons] at this; omega
    rw [pack_add W M accFn (f u)]
    have ih' := ih (fun i => accFn i + f u i) fun i hi => by
      have := hacc i hi; simp only [List.map_cons, List.sum_cons] at this; omega
    rw [ih']
    exact pack_congr W M fun i _ => by simp only [List.map_cons, List.sum_cons]; omega

private theorem list_sum_le_mul_bound {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (rest.length * B) B]
    exact Nat.add_le_add (hf x List.mem_cons_self) (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))

private theorem chunk8Groups_sum_map {α : Type*} (fn : α → ℕ) (xs : List α) :
    ((chunk8Groups xs).map (fun g => (g.map fn).sum)).sum = (xs.map fn).sum := by
  induction xs using chunk8Groups.induct with
  | case1 => rfl
  | case2 a b c d e f g h rest ih =>
    simp only [chunk8Groups, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ih, Nat.add_assoc]
  | case3 ys _ => simp [chunk8Groups]

theorem sum8Groups_ne_nil {xs : List ℕ} (hx : xs ≠ []) : sum8Groups xs ≠ [] := by
  induction xs using sum8Groups.induct <;> simp [sum8Groups] at *

theorem sum8Groups_packed_eq {α : Type*} {M : ℕ} (idx : List α) (f : α → ℕ → ℕ)
    (hf : ∀ u ∈ idx, ∀ i < M, f u i ≤ 30) :
    sum8Groups (idx.map (fun u => packed 8 M (f u))) =
      (chunk8Groups idx).map (fun g => packed 8 M (fun i => (g.map (fun u => f u i)).sum)) := by
  rw [sum8Groups_eq_map_chunk8]
  refine List.map_congr_left fun g hg => ?_
  have h0 : packed 8 M (fun _ => 0) = 0 := by simp [packed, word]
  conv_lhs => arg 2; rw [← h0]
  have hacc : ∀ i < M, (0 : ℕ) + (g.map (fun u => f u i)).sum < 2 ^ 8 := fun i hi => by
    have hle := list_sum_le_mul_bound g (fun u => f u i) 30 fun u hu =>
      hf u (chunk8Groups_mem_elem hg hu) i hi
    have hgl := chunk8Groups_mem_le hg
    calc (0 : ℕ) + (g.map (fun u => f u i)).sum = (g.map (fun u => f u i)).sum := Nat.zero_add _
      _ ≤ g.length * 30 := hle
      _ ≤ 8 * 30 := Nat.mul_le_mul_right 30 hgl
      _ < 2 ^ 8 := by decide
  rw [foldl_add_packed (by decide : 0 < 8) g f (fun _ => 0) hacc]
  exact pack_congr 8 M fun i _ => Nat.zero_add _

theorem sum8Groups_expandC1Fast_eq {α : Type*} {k c w1 : ℕ} (hk : k ≤ 4) (hc : c < c1NumChunks k)
    (hw1 : 8 ≤ w1) (idx : List α) (f : α → ℕ → ℕ)
    (hf : ∀ u ∈ idx, ∀ i < c1ChunkTiles k c * 2 ^ (19 - k), f u i ≤ 30)
    (hsum_lt : ∀ i < c1ChunkTiles k c * 2 ^ (19 - k), (idx.map (fun u => f u i)).sum < 2 ^ w1) :
    ((sum8Groups (idx.map (fun u => packed 8 (c1ChunkTiles k c * 2 ^ (19 - k)) (f u)))).map
        (expandC1Fast k c w1)).foldl (· + ·) 0 =
      packed w1 (c1ChunkBlks k * 2 ^ (19 - k))
        (fun i => if i < c1ChunkTiles k c * 2 ^ (19 - k) then (idx.map (fun u => f u i)).sum else 0) := by
  let Kt := c1ChunkTiles k c * 2 ^ (19 - k)
  let K := c1ChunkBlks k * 2 ^ (19 - k)
  rw [sum8Groups_packed_eq idx f hf, List.map_map]
  have hcongr : (chunk8Groups idx).map (expandC1Fast k c w1 ∘ fun g => packed 8 Kt (fun i => (g.map (fun u => f u i)).sum)) =
      (chunk8Groups idx).map (fun g => packed w1 K (fun i => if i < Kt then (g.map (fun u => f u i)).sum else 0)) := by
    refine List.map_congr_left fun g hg => ?_
    have hg_fit : Fits 8 Kt (fun i => (g.map (fun u => f u i)).sum) := fun i hi => by
      have hle := list_sum_le_mul_bound g (fun u => f u i) 30 fun u hu =>
        hf u (chunk8Groups_mem_elem hg hu) i hi
      have hgl := chunk8Groups_mem_le hg
      calc (g.map (fun u => f u i)).sum ≤ g.length * 30 := hle
        _ ≤ 8 * 30 := Nat.mul_le_mul_right 30 hgl
        _ < 2 ^ 8 := by decide
    exact expandC1Fast_eq hk hc hw1 _ hg_fit
  rw [hcongr]
  have h0 : packed w1 K (fun _ => 0) = 0 := by simp [packed, word]
  have hsum_groups : ∀ i,
      ((chunk8Groups idx).map (fun g => if i < Kt then (g.map (fun u => f u i)).sum else 0)).sum =
        if i < Kt then (idx.map (fun u => f u i)).sum else 0 := by
    intro i
    split_ifs with hi
    · exact chunk8Groups_sum_map (fun u => f u i) idx
    · simp
  have hacc : ∀ i < K, (0 : ℕ) + ((chunk8Groups idx).map
      (fun g => if i < Kt then (g.map (fun u => f u i)).sum else 0)).sum < 2 ^ w1 := fun i _ => by
    rw [Nat.zero_add, hsum_groups]
    split_ifs with hi
    · exact hsum_lt i hi
    · exact Nat.two_pow_pos w1
  conv_lhs => arg 2; rw [← h0]
  rw [foldl_add_packed (by omega : 0 < w1) (chunk8Groups idx)
    (fun g i => if i < Kt then (g.map (fun u => f u i)).sum else 0) (fun _ => 0) hacc]
  exact pack_congr w1 K fun i _ => by rw [Nat.zero_add, hsum_groups]

def s1Chunk (k c : ℕ) (c1Row : List ℕ) : ℕ :=
  match sum8Groups c1Row with
  | [g] => expandC1Fast k c 96 g
  | gs => expandC1From16Fast k c 96 ((gs.map (expandC1Fast k c 16)).foldl (· + ·) 0)

def s1Chunks (k : ℕ) (c1 : List (List ℕ)) : List ℕ :=
  (List.range (c1NumChunks k)).map (fun c => s1Chunk k c (c1.getD c []))

def coarsenListN (s d1 K : ℕ) (x : List ℕ) : List ℕ :=
  match s with
  | 4 => x.map (coarsen4N 96 (d1 - 2) (K / 4))
  | 16 => x.map (coarsen16N 96 (d1 - 4) (K / 16))
  | 64 => x.map (coarsen64N 96 (d1 - 6) (K / 64))
  | 256 => x.map (coarsen256N 96 (d1 - 8) (K / 256))
  | _ => x

theorem truncChunksN_coarsenList16_take_one {W d1 K lim : ℕ} (hK : 0 < K / 16) (hlim : lim ≤ K / 16) (xs : List ℕ) :
    truncChunksN W (K / 16) lim (coarsenListN 16 d1 K (xs.take 1)) =
      truncChunksN W (K / 16) lim (coarsenListN 16 d1 K xs) := by
  have hn1 : nChunks (K / 16) lim ≤ 1 := by
    by_contra hgt
    have h1 : 1 < nChunks (K / 16) lim := by omega
    rw [lt_nChunks_iff hK, Nat.one_mul] at h1
    omega
  cases xs with
  | nil => simp [coarsenListN, truncChunksN]
  | cons a rest =>
    simp only [List.take_succ_cons, List.take_zero, coarsenListN, List.map_cons, List.map_nil]
    have hmin1 : min 1 (nChunks (K / 16) lim) = nChunks (K / 16) lim := min_eq_right hn1
    have hmin2 : min (rest.map (coarsen16N 96 (d1 - 4) (K / 16))).length.succ (nChunks (K / 16) lim) =
        nChunks (K / 16) lim := min_eq_right (hn1.trans (Nat.succ_pos _))
    unfold truncChunksN
    rw [List.length_singleton, List.length_cons, hmin1, hmin2]
    refine List.map_congr_left fun c hc => ?_
    have hc0 : c = 0 := by have := List.mem_range.mp hc; omega
    subst hc0
    rfl

structure ScalarOut where
  s1 : List ℕ
  s2Raw : List ℕ
  s3Raw : List ℕ
  s4Raw : List ℕ
  s5Raw : List ℕ
  s6Raw : List ℕ
  s7Raw : List ℕ
  s8_0 : ℕ
  s2 : List ℕ
  s3 : List ℕ
  s4 : List ℕ
  s5 : List ℕ
  s6 : List ℕ
  s7 : List ℕ

def bindL {α β : Type} (x : α) (f : α → β) : β := f x

theorem bindL_apply {α : Type} (a : α) (f : α → ScalarOut) (P : ScalarOut → Prop)
    (h : ∀ x, x = a → P (f x)) : P (bindL a f) :=
  h a rfl

def runScalarChain (k : ℕ) (c1 : List (List ℕ)) : ScalarOut :=
  let K1 := Kchunk k
  let d1 := d1Chunk k
  bindL (s1Chunks k c1) fun s1 =>
  bindL (chunkSqN 96 K1 (nOutStage k 2 + 1) s1) fun s2Raw =>
  bindL (truncChunksN 96 K1 (limStage k 2) s2Raw) fun s2 =>
  bindL (truncChunksN 96 K1 (limStage k 3) s2) fun s2_3 =>
  bindL (chunkMulN 96 K1 (nOutStage k 3 + 1) s2_3 s1) fun s3Raw =>
  bindL (truncChunksN 96 K1 (limStage k 3) s3Raw) fun s3 =>
  bindL (truncChunksN 96 K1 (limStage k 4) s2) fun s2_4 =>
  bindL (chunkSqN 96 K1 (nOutStage k 4 + 1) s2_4) fun s4Raw =>
  bindL (truncChunksN 96 K1 (limStage k 4) s4Raw) fun s4 =>
  bindL (s4.map (coarsen4N 96 (d1 - 2) (K1 / 4))) fun s4_4 =>
  bindL (s4_4.map (coarsen4N 96 (d1 - 4) (K1 / 16))) fun s4_16 =>
  bindL (s4_16.map (coarsen4N 96 (d1 - 6) (K1 / 64))) fun s4_64 =>
  bindL (s4_64.map (coarsen4N 96 (d1 - 8) (K1 / 256))) fun s4_256 =>
  bindL (chunkMulN 96 (K1 / 4) (nOutStage k 5 + 1)
    (truncChunksN 96 (K1 / 4) (limStage k 5) s4_4)
    (truncChunksN 96 (K1 / 4) (limStage k 5) (coarsenListN 4 d1 K1 s1))) fun s5Raw =>
  bindL (truncChunksN 96 (K1 / 4) (limStage k 5) s5Raw) fun s5 =>
  bindL (chunkMulN 96 (K1 / 16) (nOutStage k 6 + 1)
    (truncChunksN 96 (K1 / 16) (limStage k 6) s4_16)
    (truncChunksN 96 (K1 / 16) (limStage k 6) (coarsenListN 16 d1 K1 s2))) fun s6Raw =>
  bindL (truncChunksN 96 (K1 / 16) (limStage k 6) s6Raw) fun s6 =>
  bindL (chunkMulN 96 (K1 / 64) (nOutStage k 7 + 1)
    (truncChunksN 96 (K1 / 64) (limStage k 7) s4_64)
    (truncChunksN 96 (K1 / 64) (limStage k 7) (coarsenListN 64 d1 K1 s3))) fun s7Raw =>
  bindL (truncChunksN 96 (K1 / 64) (limStage k 7) s7Raw) fun s7 =>
  let s8List := truncChunksN 96 (K1 / 256) (limStage k 8)
    (chunkSqN 96 (K1 / 256) (nOutStage k 8)
      (truncChunksN 96 (K1 / 256) (limStage k 8) s4_256))
  bindL (if nOutStage k 8 = 1 then s8List.getD 0 0
         else s8List.getD 0 0 + (s8List.getD 1 0 <<< (96 * (K1 / 256)))) fun s8_0 =>
  ⟨s1, s2Raw, s3Raw, s4Raw, s5Raw, s6Raw, s7Raw, s8_0, s2, s3, s4, s5, s6, s7⟩

def checkScalarOut (k : ℕ) (o : ScalarOut) : Bool :=
  let K1 := Kchunk k
  o.s1.all (checkHighZeroFast 96 27 K1) &&
  o.s2.all (checkHighZeroFast 96 27 K1) &&
  o.s2Raw.all (checkHighZeroFast 96 40 K1) &&
  o.s3.all (checkHighZeroFast 96 27 K1) &&
  o.s3Raw.all (checkHighZeroFast 96 40 K1) &&
  o.s4.all (checkHighZeroFast 96 27 K1) &&
  o.s4Raw.all (checkHighZeroFast 96 40 K1) &&
  o.s5.all (checkHighZeroFast 96 27 (K1 / 4)) &&
  o.s5Raw.all (checkHighZeroFast 96 40 (K1 / 4)) &&
  o.s6.all (checkHighZeroFast 96 27 (K1 / 16)) &&
  o.s6Raw.all (checkHighZeroFast 96 40 (K1 / 16)) &&
  o.s7.all (checkHighZeroFast 96 27 (K1 / 64)) &&
  o.s7Raw.all (checkHighZeroFast 96 40 (K1 / 64)) &&
  checkHighZeroFast 96 27 (nOutStage k 8 * (K1 / 256)) o.s8_0

def scalarCheckOk (k : ℕ) (c1 : List (List ℕ)) : Bool :=
  checkScalarOut k (runScalarChain k c1)

theorem scalar_params_ok : ∀ k ≤ 4,
    0 < Kchunk k ∧
    Kchunk k ≤ 2 ^ 24 ∧
    Kchunk k / 4 ≤ 2 ^ 22 ∧
    Kchunk k / 16 ≤ 2 ^ 20 ∧
    Kchunk k / 64 ≤ 2 ^ 18 ∧
    Kchunk k / 256 ≤ 2 ^ 16 ∧
    256 ∣ jBase k ∧
    256 ∣ Kchunk k ∧
    ws k ∣ 256 ∧
    ws k ∣ JStart k ∧
    JStart k ≤ 8 * jBase k ∧
    (nOutStage k 8 = 1 ∨ nOutStage k 8 = 2) ∧
    0 < limStage k 8 ∧
    limStage k 8 ≤ nOutStage k 8 * KStage k 8 ∧
    (limStage k 2 ≤ (2 * c1NumChunks k) * KStage k 2) ∧
    (limStage k 3 ≤ (nOutStage k 2 + c1NumChunks k) * KStage k 3) ∧
    (limStage k 4 ≤ (nOutStage k 2 + nOutStage k 2) * KStage k 4) ∧
    (limStage k 5 ≤ c1NumChunks k * KStage k 5) ∧
    (limStage k 5 ≤ nOutStage k 4 * KStage k 5) ∧
    (limStage k 6 ≤ nOutStage k 2 * KStage k 6) ∧
    (limStage k 6 ≤ nOutStage k 4 * KStage k 6) ∧
    (limStage k 7 ≤ nOutStage k 3 * KStage k 7) ∧
    (limStage k 7 ≤ nOutStage k 4 * KStage k 7) := by
  decide

def dup2 (d w x : ℕ) : ℕ :=
  let y := expandPow2 d w (2 * w) x
  y + (y <<< w)

theorem dup2_eq {d w : ℕ} (hw : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2 ^ d) f) :
    dup2 d w (packed w (2 ^ d) f) = packed w (2 * 2 ^ d) (fun i => f (i / 2)) := by
  unfold dup2
  have hy : expandPow2 d w (2 * w) (packed w (2 ^ d) f) = packed (2 * w) (2 ^ d) f :=
    expandPow2_eq d w (2 * w) (by omega) (by omega) f fit
  rw [hy]
  dsimp only
  rw [Nat.shiftLeft_eq, pack_scale, pack_add, pairs]
  refine pack_congr (2 * w) (2 ^ d) fun j _ => ?_
  simp [Nat.mul_div_right _ (by decide : 0 < 2),
    show (2 * j + 1) / 2 = j by omega]

def dupPow2 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | r + 1, d, w, x => dupPow2 r (d + 1) w (dup2 d w x)

theorem dupPow2_eq (r d w : ℕ) (hw : 0 < w) (f : ℕ → ℕ) (fit : Fits w (2 ^ d) f) :
    dupPow2 r d w (packed w (2 ^ d) f) = packed w (2 ^ (d + r)) (fun i => f (i / 2 ^ r)) := by
  induction r generalizing d f with
  | zero =>
    simp [dupPow2, Nat.div_one]
  | succ r ih =>
    rw [dupPow2, dup2_eq hw f fit, show 2 * 2 ^ d = 2 ^ (d + 1) by rw [pow_succ']]
    have hfit' : Fits w (2 ^ (d + 1)) (fun i => f (i / 2)) := fun i hi =>
      fit (i / 2) (by rw [pow_succ'] at hi; omega)
    rw [ih (d + 1) _ hfit', show d + 1 + r = d + (r + 1) by omega]
    refine pack_congr w (2 ^ (d + (r + 1))) fun i _ => ?_
    rw [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm]

def d8 (k : ℕ) : ℕ :=
  match k with
  | 0 => 15
  | 1 => 14
  | 2 => 13
  | _ => 12

def s8Mom (k s8_0 : ℕ) : ℕ :=
  let m := limStage k 8
  let d := d8 k
  let s240 := (expandPow2 16 96 240 s8_0) % (1 <<< (240 * m))
  let sum0 := prefixW 240 m s240
  let sum1 := prefixW 240 m (fast d 240 s240)
  let off := (8 * jBase k) / 256
  let mom := (256 * off + 518) * sum0 + 256 * sum1
  let r := if k ≤ 2 then 4 else 5
  let i_on := (8 * jBase k - JStart k) / ws k
  ((dupPow2 r d 240 mom) <<< (240 * i_on)) % (1 <<< (240 * NGrid k))

/-! ## Tuple Convolution & Soundness of `scalarCheckOk` and `s8Mom` -/

open Ap2PowAtomTuples Ap2PowBinTransfer Ap2PowCoarsePair Ap2PowEdges Ap2PowResolvedCoarse

theorem coprime_pow2_of_wheel' {q n : ℕ} (hq : q ∣ wheel) (hn : n.Coprime wheel) : n.Coprime q :=
  hn.coprime_dvd_right hq

theorem coprime_pow2_of_wheel {n : ℕ} (k : ℕ) (hn : n.Coprime wheel) : n.Coprime (4 * 2 ^ k) := by
  have h2 : (2 : ℕ) ∣ wheel := by decide
  have hc2 : n.Coprime 2 := hn.coprime_dvd_right h2
  rw [show 4 * 2 ^ k = 2 ^ (k + 2) by ring]
  exact hc2.pow_right _

theorem sum_oddResidues_count {k B p : ℕ} (hk : k ≤ 4) (bin : ℕ → ℕ) (i : ℕ) :
    (∑ u ∈ range (2 * 2 ^ k), count (4 * 2 ^ k) B bin p ((oddResidues k).getD u 0) i) =
      count 1 B bin p 0 i := by
  classical
  have hcov : ∀ r < 4 * 2 ^ k, r.Coprime (4 * 2 ^ k) →
      ∃! u, u < 2 * 2 ^ k ∧ (oddResidues k).getD u 0 = r := by
    have hok : ∀ k ≤ 4, (List.range (4 * 2 ^ k)).all (fun r =>
        !r.Coprime (4 * 2 ^ k) || (oddResidues k).contains r) = true := by decide
    have hlen : ∀ k ≤ 4, (oddResidues k).length = 2 * 2 ^ k := by decide
    have hnd : ∀ k ≤ 4, (oddResidues k).Nodup := by decide
    intro r hr hcop
    have hmem : r ∈ oddResidues k := by
      have ha := List.all_eq_true.mp (hok k hk) r (List.mem_range.mpr hr)
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at ha
      rcases ha with hfalse | hmem
      · exact absurd (decide_eq_true hcop) (by simp [hfalse])
      · exact hmem
    obtain ⟨u, hu, hget⟩ := List.mem_iff_getElem.mp hmem
    have hgetu : (oddResidues k).getD u 0 = r := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some, hget]
    refine ⟨u, ⟨by rw [← hlen k hk]; exact hu, hgetu⟩, ?_⟩
    rintro v ⟨hv, hgetv⟩
    have hv' : v < (oddResidues k).length := by rw [hlen k hk]; exact hv
    have h1 : (oddResidues k)[u]'hu = (oddResidues k)[v]'hv' := by
      have hg1 : (oddResidues k).getD u 0 = (oddResidues k)[u]'hu := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
      have hg2 : (oddResidues k).getD v 0 = (oddResidues k)[v]'hv' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', Option.getD_some]
      exact ((hg1.symm.trans hgetu).trans hgetv.symm).trans hg2
    exact ((List.Nodup.getElem_inj_iff (hnd k hk)).mp h1).symm
  simp_rw [count_tuples]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hi : index bin t = i
  · have hcop_prod : (product t).Coprime wheel := by
      unfold product
      exact Nat.Coprime.prod_left fun j _ => (t j).prop.2
    have hcop_q : (product t).Coprime (4 * 2 ^ k) := coprime_pow2_of_wheel k hcop_prod
    have hq_pos : 0 < 4 * 2 ^ k := by positivity
    have hcop_mod : (product t % (4 * 2 ^ k)).Coprime (4 * 2 ^ k) := by
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop_q
    obtain ⟨u0, ⟨hu0, hget0⟩, hu_uniq⟩ := hcov (product t % (4 * 2 ^ k)) (Nat.mod_lt _ hq_pos) hcop_mod
    have hlt_q : ∀ u < 2 * 2 ^ k, (oddResidues k).getD u 0 < 4 * 2 ^ k := by
      have hbd : ∀ k ≤ 4, (oddResidues k).all (fun r => r < 4 * 2 ^ k) = true := by decide
      have hlen : ∀ k ≤ 4, (oddResidues k).length = 2 * 2 ^ k := by decide
      intro u hu
      have hu' : u < (oddResidues k).length := by rw [hlen k hk]; exact hu
      have hm := List.all_eq_true.mp (hbd k hk) _ (List.getElem_mem hu')
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu', Option.getD_some,
        decide_eq_true_eq] using hm
    rw [Finset.sum_eq_single u0]
    · have hm0 : (oddResidues k)[u0]?.getD 0 % (4 * 2 ^ k) = product t % (4 * 2 ^ k) := by
        rw [← List.getD_eq_getElem?_getD, hget0, Nat.mod_mod]
      simp [hi, hm0, Nat.mod_one]
    · intro u hu hne
      have hu_lt := mem_range.mp hu
      have hne_mod : product t % (4 * 2 ^ k) ≠ (oddResidues k)[u]?.getD 0 % (4 * 2 ^ k) := by
        intro heq
        rw [← List.getD_eq_getElem?_getD, Nat.mod_eq_of_lt (hlt_q u hu_lt)] at heq
        exact hne (hu_uniq u ⟨hu_lt, heq.symm⟩)
      simp [hi, hne_mod, Nat.mod_one]
    · intro hnot; exact (hnot (mem_range.mpr hu0)).elim
  · simp [hi, Nat.mod_one]

theorem count_one_add_conv (B : ℕ) (bin : ℕ → ℕ) (p r m : ℕ) :
    count 1 B bin (p + r) 0 m = fullConvN (count 1 B bin p 0) (count 1 B bin r 0) m := by
  have hp := pairConvCount_tuples (by decide : 0 < 1) (by decide : 0 < 1) B bin p r 0 m
  have hc := count_tuples 1 B bin (p + r) 0 m
  have hpi : ∀ (t : Tuple B (p + r)), pairIndex 1 bin t = index bin t := fun t => by
    simp [pairIndex, index, splitL, splitR, Fin.sum_univ_add]
  have hcoarsen : ∀ k i, coarsenCount 1 B bin 1 k 0 i = count 1 B bin k 0 i := fun k i => by
    simp [coarsenCount, Finset.Ico_succ_right_eq_Icc]
  have hpc : pairConvCount 1 B bin 1 p r 0 m =
      fullConvN (count 1 B bin p 0) (count 1 B bin r 0) m := by
    unfold pairConvCount fullConvN
    refine Finset.sum_congr rfl fun i1 _ => ?_
    simp [Finset.sum_range_one, Nat.mod_one, hcoarsen]
  rw [← hpc, hp, hc]
  refine Finset.sum_congr rfl fun t _ => by simp [hpi t, Nat.mod_one]

theorem pairConvCount_one_conv (s B p r m : ℕ) (hs : 0 < s) (bin : ℕ → ℕ) :
    pairConvCount 1 B bin s p r 0 m =
      fullConvN (coarsenCount 1 B bin s p 0) (coarsenCount 1 B bin s r 0) m := by
  unfold pairConvCount fullConvN
  refine Finset.sum_congr rfl fun i1 _ => ?_
  simp [Finset.sum_range_one, Nat.mod_one]

theorem count_lo_zero {B p c : ℕ} {bin : ℕ → ℕ} {b0 : ℕ}
    (hb : ∀ a : Atom B, b0 ≤ bin (value a)) {m : ℕ} (hm : m < p * b0) :
    count 1 B bin p c m = 0 := by
  rw [count_tuples]
  apply Finset.sum_eq_zero; intro t _
  have hge : p * b0 ≤ index bin t := by
    unfold index
    calc p * b0 = ∑ _j : Fin p, b0 := by simp
      _ ≤ ∑ j : Fin p, bin (value (t j)) := Finset.sum_le_sum fun j _ => hb (t j)
  rw [if_neg (by omega)]

theorem count_hi_zero {q B c : ℕ} {bin : ℕ → ℕ} {b1 : ℕ}
    (hb : ∀ a : Atom B, bin (value a) < b1) {m : ℕ} (hm : b1 ≤ m) :
    count q B bin 1 c m = 0 := by
  rw [count_tuples]
  apply Finset.sum_eq_zero; intro t _
  have hlt : index bin t < b1 := by
    unfold index
    simpa using hb (t 0)
  rw [if_neg (by omega)]

def truncFn (lim : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ := if m < lim then f m else 0

theorem fullConvN_shift {F G : ℕ → ℕ} (o1 o2 m : ℕ)
    (hF : ∀ x < o1, F x = 0) (hG : ∀ y < o2, G y = 0) :
    fullConvN (fun x => F (o1 + x)) (fun y => G (o2 + y)) m = fullConvN F G (o1 + o2 + m) := by
  unfold fullConvN
  have hs : (∑ x ∈ range (o1 + o2 + m + 1), F x * G (o1 + o2 + m - x)) =
      (∑ x ∈ range o1, F x * G (o1 + o2 + m - x)) +
      (∑ x ∈ range (o2 + m + 1), F (o1 + x) * G (o2 + m - x)) := by
    rw [show o1 + o2 + m + 1 = o1 + (o2 + m + 1) by omega, Finset.sum_range_add]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_; congr 2; omega
  have hz1 : (∑ x ∈ range o1, F x * G (o1 + o2 + m - x)) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [hF x (mem_range.mp hx), zero_mul]
  have hs2 : (∑ x ∈ range (o2 + m + 1), F (o1 + x) * G (o2 + m - x)) =
      (∑ x ∈ range (m + 1), F (o1 + x) * G (o2 + m - x)) +
      (∑ x ∈ range o2, F (o1 + (m + 1 + x)) * G (o2 + m - (m + 1 + x))) := by
    rw [show o2 + m + 1 = (m + 1) + o2 by omega, Finset.sum_range_add]
  have hz2 : (∑ x ∈ range o2, F (o1 + (m + 1 + x)) * G (o2 + m - (m + 1 + x))) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hx' := mem_range.mp hx
      have hlt : o2 + m - (m + 1 + x) < o2 := by omega
      rw [hG _ hlt, mul_zero]
  rw [hs, hz1, zero_add, hs2, hz2, add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.lt_succ_iff.mp (mem_range.mp hx)
  dsimp only
  congr 1; congr 1; omega

theorem fullConvN_trunc_eq {F G F' G' : ℕ → ℕ} {lim1 lim2 : ℕ}
    (hF : ∀ x < lim1, F' x = F x) (hG : ∀ y < lim2, G' y = G y)
    {m : ℕ} (hm1 : m < lim1) (hm2 : m < lim2) :
    fullConvN F' G' m = fullConvN F G m := by
  unfold fullConvN
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxm := Nat.lt_succ_iff.mp (mem_range.mp hx)
  rw [hF x (by omega), hG (m - x) (by omega)]

def stageFn (k p m : ℕ) : ℕ :=
  let R := 4194304 / 2 ^ k
  if p ≤ 4 then count 1 capB (logBin R) p 0 (p * jBase k + m)
  else pairConvCount 1 capB (logBin R) (stageStride p) 4 (p - 4) 0
    ((p * jBase k) / stageStride p + m)

theorem oddRes_count_le_30 {k u j : ℕ} (hk : k ≤ 4) (hu : u < 2 * 2 ^ k) :
    count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1 ((oddResidues k).getD u 0) j ≤ 30 := by
  have hlt := oddResidues_lt hk hu
  have hle := Ap2PowHistTile.cntQ_le_30 k ((oddResidues k).getD u 0) j hk
  unfold Ap2PowHistTile.cntQ at hle
  rwa [if_pos hlt] at hle

theorem s1Chunk_eq_packed {k c : ℕ} (hk : k ≤ 4) (hc : c < c1NumChunks k)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + 132 * 2 ^ (19 - k))
    {row : List ℕ} (hrow_len : row.length = 2 * 2 ^ k)
    (hrow_get : ∀ u < 2 * 2 ^ k, row.getD u 0 =
      packed 8 (c1ChunkTiles k c * 2 ^ (19 - k))
        (fun i => count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1
          ((oddResidues k).getD u 0) (jBase k + c * Kchunk k + i))) :
    s1Chunk k c row = packed 96 (Kchunk k) (fun i => stageFn k 1 (c * Kchunk k + i)) := by
  let Kt := c1ChunkTiles k c * 2 ^ (19 - k)
  let K := Kchunk k
  let idx := List.range (2 * 2 ^ k)
  let fn : ℕ → ℕ → ℕ := fun u i =>
    count (4 * 2 ^ k) capB (logBin (4194304 / 2 ^ k)) 1 ((oddResidues k).getD u 0) (jBase k + c * K + i)
  have hrow_map : row = idx.map (fun u => packed 8 Kt (fn u)) := by
    refine List.ext_getElem (by simp [idx, hrow_len]) fun u hu1 hu2 => ?_
    have hu : u < 2 * 2 ^ k := hrow_len ▸ hu1
    have hL : row.getD u 0 = row[u] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu1]
    have hR : (idx.map (fun u => packed 8 Kt (fn u))).getD u 0 = (idx.map (fun u => packed 8 Kt (fn u)))[u] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu2]
    rw [← hL, ← hR, hrow_get u hu]
    simp only [idx, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
      Option.map_some, Option.getD_some]
    rfl
  have hfn_le : ∀ u ∈ idx, ∀ i < Kt, fn u i ≤ 30 := fun u hu _ _ =>
    oddRes_count_le_30 hk (List.mem_range.mp hu)
  have hidx_len : idx.length ≤ 32 := by
    dsimp [idx]; rw [List.length_range]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
  have hsum_le : ∀ i, (idx.map (fun u => fn u i)).sum ≤ 960 := fun i => by
    have h1 := list_sum_le_mul_bound idx (fun u => fn u i) 30 fun u hu =>
      oddRes_count_le_30 hk (List.mem_range.mp hu)
    omega
  have hk_tail_eq : ∀ i < K, Kt ≤ i → 132 * 2 ^ (19 - k) ≤ c * K + i := by
    intro i hiK hi
    by_cases hct : c + 1 < c1NumChunks k
    · have hblk : c1ChunkTiles k c = c1ChunkBlks k := by unfold c1ChunkTiles; exact if_pos hct
      change c1ChunkTiles k c * 2 ^ (19 - k) ≤ i at hi
      rw [hblk] at hi; exact absurd (show K ≤ i from hi) (not_le.mpr hiK)
    · have hc_eq : c = c1NumChunks k - 1 := by omega
      subst hc_eq
      have hsum_t : (c1NumChunks k - 1) * c1ChunkBlks k + c1ChunkTiles k (c1NumChunks k - 1) = 132 := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
      calc 132 * 2 ^ (19 - k)
          = ((c1NumChunks k - 1) * c1ChunkBlks k + c1ChunkTiles k (c1NumChunks k - 1)) * 2 ^ (19 - k) := by rw [hsum_t]
        _ = (c1NumChunks k - 1) * K + c1ChunkTiles k (c1NumChunks k - 1) * 2 ^ (19 - k) := by unfold K Kchunk; ring
        _ ≤ (c1NumChunks k - 1) * K + i := Nat.add_le_add_left hi _
  have htiles_le : Kt ≤ K := Nat.mul_le_mul_right _ (by
    unfold c1ChunkTiles; dsimp only; split_ifs
    · exact le_rfl
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hsum_stage : ∀ i < K, (if i < Kt then (idx.map (fun u => fn u i)).sum else 0) = stageFn k 1 (c * K + i) := by
    intro i hiK
    have hidx_sum : (idx.map (fun u => fn u i)).sum = ∑ u ∈ range (2 * 2 ^ k), fn u i := by
      dsimp [idx]
      clear hrow_map hsum_le hfn_le
      induction (2 * 2 ^ k) with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
    have hst : stageFn k 1 (c * K + i) = ∑ u ∈ range (2 * 2 ^ k), fn u i := by
      rw [sum_oddResidues_count hk]; simp only [stageFn, show (1 : ℕ) ≤ 4 by decide, ↓reduceIte, Nat.one_mul, Nat.add_assoc]
    rw [hst]
    split_ifs with hi
    · exact hidx_sum
    · have hge := hk_tail_eq i hiK (by omega)
      symm; apply Finset.sum_eq_zero; intro u _
      exact count_hi_zero (fun a => (hSupp a).2) (by omega)
  have hmain : (match sum8Groups row with
      | [g] => expandC1Fast k c 96 g
      | gs => expandC1From16Fast k c 96 ((gs.map (expandC1Fast k c 16)).foldl (· + ·) 0)) =
      packed 96 K (fun i => if i < Kt then (idx.map (fun u => fn u i)).sum else 0) := by
    cases hsg : sum8Groups row with
    | nil =>
      exfalso
      have hne : row ≠ [] := fun hnil => by
        have hp := Nat.two_pow_pos k
        rw [hnil, List.length_nil] at hrow_len
        omega
      exact sum8Groups_ne_nil hne hsg
    | cons a tail =>
      cases tail with
      | nil =>
        dsimp only
        have h96 := sum8Groups_expandC1Fast_eq (w1 := 96) hk hc (by decide) idx fn hfn_le (fun i _ => (hsum_le i).trans_lt (by norm_num))
        rw [← hrow_map, hsg, List.map_singleton, List.foldl_cons, List.foldl_nil, Nat.zero_add] at h96
        exact h96
      | cons b rest =>
        dsimp only
        have h16 := sum8Groups_expandC1Fast_eq (w1 := 16) hk hc (by decide) idx fn hfn_le (fun i _ => (hsum_le i).trans_lt (by norm_num))
        rw [← hrow_map, hsg] at h16
        rw [h16]
        have hpad : packed 16 K (fun i => if i < Kt then (idx.map (fun u => fn u i)).sum else 0) =
            packed 16 Kt (fun i => (idx.map (fun u => fn u i)).sum) := by
          rw [← padded 16 Kt K _ htiles_le]
        dsimp only [K, Kt, Kchunk] at hpad
        rw [hpad]
        exact expandC1From16Fast_eq hk hc (by decide) _ (fun i _ => (hsum_le i).trans_lt (by norm_num))
  unfold s1Chunk
  rw [hmain]
  exact pack_congr 96 K hsum_stage

def coarsenFn (s lim : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ u ∈ range s, truncFn lim f (s * m + u)

structure ScalarSound (k : ℕ) (o : ScalarOut) : Prop where
  s1_len : o.s1.length = c1NumChunks k
  s1_get : ∀ c < c1NumChunks k, o.s1.getD c 0 = packed 96 (Kchunk k) (fun i => stageFn k 1 (c * Kchunk k + i))
  s1_lt : ∀ m < c1NumChunks k * Kchunk k, stageFn k 1 m < 2 ^ 27
  s2_len : o.s2.length = nOutStage k 2
  s2_get : ∀ c < nOutStage k 2, o.s2.getD c 0 = packed 96 (KStage k 2) (fun i => truncFn (limStage k 2) (stageFn k 2) (c * KStage k 2 + i))
  s2_lt : ∀ m < limStage k 2, stageFn k 2 m < 2 ^ 27
  s2_guard : ∀ m < (nOutStage k 2 + 1) * KStage k 2,
    fullConvN (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1))
      (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)) m < 2 ^ 40
  s3_len : o.s3.length = nOutStage k 3
  s3_get : ∀ c < nOutStage k 3, o.s3.getD c 0 = packed 96 (KStage k 3) (fun i => truncFn (limStage k 3) (stageFn k 3) (c * KStage k 3 + i))
  s3_lt : ∀ m < limStage k 3, stageFn k 3 m < 2 ^ 27
  s3_guard : ∀ m < (nOutStage k 3 + 1) * KStage k 3,
    fullConvN (truncFn (limStage k 3) (stageFn k 2))
      (truncFn (c1NumChunks k * Kchunk k) (stageFn k 1)) m < 2 ^ 40
  s4_len : o.s4.length = nOutStage k 4
  s4_get : ∀ c < nOutStage k 4, o.s4.getD c 0 = packed 96 (KStage k 4) (fun i => truncFn (limStage k 4) (stageFn k 4) (c * KStage k 4 + i))
  s4_lt : ∀ m < limStage k 4, stageFn k 4 m < 2 ^ 27
  s4_guard : ∀ m < (nOutStage k 4 + 1) * KStage k 4,
    fullConvN (truncFn (limStage k 4) (stageFn k 2))
      (truncFn (limStage k 4) (stageFn k 2)) m < 2 ^ 40
  s5_len : o.s5.length = nOutStage k 5
  s5_get : ∀ c < nOutStage k 5, o.s5.getD c 0 = packed 96 (KStage k 5) (fun i => truncFn (limStage k 5) (stageFn k 5) (c * KStage k 5 + i))
  s5_lt : ∀ m < limStage k 5, stageFn k 5 m < 2 ^ 27
  s5_guard : ∀ m < (nOutStage k 5 + 1) * KStage k 5,
    fullConvN (truncFn (limStage k 5) (coarsenFn 4 (limStage k 4) (stageFn k 4)))
      (truncFn (limStage k 5) (coarsenFn 4 (c1NumChunks k * Kchunk k) (stageFn k 1))) m < 2 ^ 40
  s6_len : o.s6.length = nOutStage k 6
  s6_get : ∀ c < nOutStage k 6, o.s6.getD c 0 = packed 96 (KStage k 6) (fun i => truncFn (limStage k 6) (stageFn k 6) (c * KStage k 6 + i))
  s6_lt : ∀ m < limStage k 6, stageFn k 6 m < 2 ^ 27
  s6_guard : ∀ m < (nOutStage k 6 + 1) * KStage k 6,
    fullConvN (truncFn (limStage k 6) (coarsenFn 16 (limStage k 4) (stageFn k 4)))
      (truncFn (limStage k 6) (coarsenFn 16 (limStage k 2) (stageFn k 2))) m < 2 ^ 40
  s7_len : o.s7.length = nOutStage k 7
  s7_get : ∀ c < nOutStage k 7, o.s7.getD c 0 = packed 96 (KStage k 7) (fun i => truncFn (limStage k 7) (stageFn k 7) (c * KStage k 7 + i))
  s7_lt : ∀ m < limStage k 7, stageFn k 7 m < 2 ^ 27
  s7_guard : ∀ m < (nOutStage k 7 + 1) * KStage k 7,
    fullConvN (truncFn (limStage k 7) (coarsenFn 64 (limStage k 4) (stageFn k 4)))
      (truncFn (limStage k 7) (coarsenFn 64 (limStage k 3) (stageFn k 3))) m < 2 ^ 40
  s8_eq : o.s8_0 = packed 96 (nOutStage k 8 * KStage k 8) (fun i => truncFn (limStage k 8) (stageFn k 8) i)
  s8_lt : ∀ m < limStage k 8, stageFn k 8 m < 2 ^ 27

theorem scalar_params_ok2 : ∀ k ≤ 4,
    limStage k 3 ≤ limStage k 2 ∧
    limStage k 4 ≤ limStage k 2 ∧
    limStage k 5 * 4 ≤ limStage k 4 ∧
    limStage k 5 * 4 ≤ c1NumChunks k * Kchunk k ∧
    limStage k 6 * 16 ≤ limStage k 4 ∧
    limStage k 6 * 16 ≤ limStage k 2 ∧
    limStage k 7 * 64 ≤ limStage k 4 ∧
    limStage k 7 * 64 ≤ limStage k 3 ∧
    limStage k 8 * 256 ≤ limStage k 4 ∧
    (nOutStage k 2 + 1) * KStage k 2 * (2 ^ 27 * 2 ^ 27) < 2 ^ 96 ∧
    (nOutStage k 3 + 1) * KStage k 3 * (2 ^ 27 * 2 ^ 27) < 2 ^ 96 ∧
    (nOutStage k 4 + 1) * KStage k 4 * (2 ^ 27 * 2 ^ 27) < 2 ^ 96 ∧
    (nOutStage k 5 + 1) * KStage k 5 * (2 ^ 29 * 2 ^ 29) < 2 ^ 96 ∧
    (nOutStage k 6 + 1) * KStage k 6 * (2 ^ 31 * 2 ^ 31) < 2 ^ 96 ∧
    (nOutStage k 7 + 1) * KStage k 7 * (2 ^ 33 * 2 ^ 33) < 2 ^ 96 ∧
    (nOutStage k 8 * KStage k 8 + 1) * (2 ^ 35 * 2 ^ 35) < 2 ^ 96 ∧
    limStage k 8 ≤ 2 ^ d8 k ∧
    nOutStage k 8 * KStage k 8 ≤ 2 ^ 16 ∧
    KStage k 5 ≤ 2 ^ (d1Chunk k - 2) ∧
    KStage k 6 ≤ 2 ^ (d1Chunk k - 4) ∧
    KStage k 7 ≤ 2 ^ (d1Chunk k - 6) ∧
    KStage k 8 ≤ 2 ^ (d1Chunk k - 8) ∧
    nOutStage k 3 ≤ nOutStage k 2 ∧
    nOutStage k 4 ≤ nOutStage k 2 ∧
    nOutStage k 5 ≤ nOutStage k 4 ∧
    nOutStage k 5 ≤ c1NumChunks k ∧
    nOutStage k 6 ≤ nOutStage k 4 ∧
    nOutStage k 6 ≤ nOutStage k 2 ∧
    nOutStage k 7 ≤ nOutStage k 4 ∧
    nOutStage k 7 ≤ nOutStage k 3 ∧
    nOutStage k 8 ≤ nOutStage k 4 := by
  decide

theorem stageFn_add_conv {k p r : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + c1NumChunks k * Kchunk k)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hpr : p + r ≤ 4) (m : ℕ) :
    stageFn k (p + r) m = fullConvN (stageFn k p) (stageFn k r) m := by
  have h1 : p ≤ 4 := by omega
  have h2 : r ≤ 4 := by omega
  have h12 : p + r ≤ 4 := by omega
  have hs_fn : ∀ s ≤ 4, stageFn k s = fun x => count 1 capB (logBin (4194304 / 2 ^ k)) s 0 (s * jBase k + x) :=
    fun s hs => funext fun x => if_pos hs
  rw [hs_fn p h1, hs_fn r h2, hs_fn (p + r) h12]
  dsimp only
  rw [show (p + r) * jBase k + m = p * jBase k + r * jBase k + m by ring,
    count_one_add_conv, ← fullConvN_shift (p * jBase k) (r * jBase k) m
      (fun x hx => count_lo_zero (fun a => (hSupp a).1) hx)
      (fun y hy => count_lo_zero (fun a => (hSupp a).1) hy)]

theorem coarsenStage_trunc_eq {k p s lim limOut : ℕ} (hk : k ≤ 4) (hp : 1 ≤ p) (hp4 : p ≤ 4)
    (hs_dvd : s ∣ jBase k) (hlim_le : limOut * s ≤ lim) :
    ∀ m < limOut, coarsenFn s lim (stageFn k p) m =
      coarsenCount 1 capB (logBin (4194304 / 2 ^ k)) s p 0 ((p * jBase k) / s + m) := by
  intro m hm
  have hpj : s ∣ p * jBase k := dvd_mul_of_dvd_right hs_dvd p
  have hmul : s * ((p * jBase k) / s + m) = p * jBase k + s * m := by
    rw [Nat.mul_add, Nat.mul_div_cancel' hpj]
  unfold coarsenFn coarsenCount
  have hico : Ico (s * ((p * jBase k) / s + m)) (s * ((p * jBase k) / s + m) + s) =
      (range s).image (fun u => s * ((p * jBase k) / s + m) + u) := by
    ext x; simp only [mem_Ico, mem_image, mem_range]; constructor
    · intro ⟨hlo, hhi⟩; exact ⟨x - s * ((p * jBase k) / s + m), by omega, by omega⟩
    · rintro ⟨u, hu, rfl⟩; omega
  rw [hico, Finset.sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu_lt := mem_range.mp hu
  have hsmu : s * m + u < lim := by
    have hm1 : m + 1 ≤ limOut := hm
    have : s * m + s ≤ limOut * s := by
      calc s * m + s = (m + 1) * s := by ring
        _ ≤ limOut * s := Nat.mul_le_mul_right s hm1
    omega
  rw [hmul, Nat.add_assoc, truncFn, if_pos hsmu]
  simp [stageFn, hp4]

theorem pairStage_conv_eq {k r s : ℕ} (hk : k ≤ 4)
    (hSupp : ∀ a : Atom capB, jBase k ≤ logBin (4194304 / 2 ^ k) (value a) ∧
      logBin (4194304 / 2 ^ k) (value a) < jBase k + c1NumChunks k * Kchunk k)
    (hr : 1 ≤ r) (hr4 : r ≤ 4) (hs_pos : 0 < s) (hs_dvd : s ∣ jBase k)
    (lim4 limR limOut : ℕ) (h4 : limOut * s ≤ lim4) (hR : limOut * s ≤ limR)
    (hs_eq : stageStride (4 + r) = s) :
    ∀ m < limOut, stageFn k (4 + r) m =
      fullConvN (coarsenFn s lim4 (stageFn k 4)) (coarsenFn s limR (stageFn k r)) m := by
  intro m hm
  have hnot : ¬ (4 + r ≤ 4) := by omega
  simp only [stageFn, hnot, ↓reduceIte, Nat.add_sub_cancel_left, hs_eq]
  rw [pairConvCount_one_conv s capB 4 r _ hs_pos (logBin (4194304 / 2 ^ k))]
  have hoff : ((4 + r) * jBase k) / s = (4 * jBase k) / s + (r * jBase k) / s := by
    have h4d : s ∣ 4 * jBase k := dvd_mul_of_dvd_right hs_dvd 4
    rw [Nat.add_mul, Nat.add_div_of_dvd_right h4d]
  rw [hoff]
  have hzero4 : ∀ x < (4 * jBase k) / s, coarsenCount 1 capB (logBin (4194304 / 2 ^ k)) s 4 0 x = 0 := by
    intro x hx
    unfold coarsenCount
    apply Finset.sum_eq_zero; intro j hj
    have hj_lt := (mem_Ico.mp hj).2
    have hmul : s * ((4 * jBase k) / s) = 4 * jBase k := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hs_dvd 4)
    have hx_le : s * x + s ≤ s * ((4 * jBase k) / s) := by
      have : x + 1 ≤ (4 * jBase k) / s := hx
      calc s * x + s = s * (x + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left s this
    exact count_lo_zero (fun a => (hSupp a).1) (by omega)
  have hzeroR : ∀ y < (r * jBase k) / s, coarsenCount 1 capB (logBin (4194304 / 2 ^ k)) s r 0 y = 0 := by
    intro y hy
    unfold coarsenCount
    apply Finset.sum_eq_zero; intro j hj
    have hj_lt := (mem_Ico.mp hj).2
    have hmul : s * ((r * jBase k) / s) = r * jBase k := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hs_dvd r)
    have hy_le : s * y + s ≤ s * ((r * jBase k) / s) := by
      have : y + 1 ≤ (r * jBase k) / s := hy
      calc s * y + s = s * (y + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left s this
    exact count_lo_zero (fun a => (hSupp a).1) (by omega)
  rw [← fullConvN_shift ((4 * jBase k) / s) ((r * jBase k) / s) m hzero4 hzeroR]
  exact (fullConvN_trunc_eq
    (fun x hx => coarsenStage_trunc_eq hk (by decide) (by decide) hs_dvd h4 x hx)
    (fun y hy => coarsenStage_trunc_eq hk hr hr4 hs_dvd hR y hy) hm hm).symm

private theorem list_all_getD {α : Type*} (xs : List α) (p : α → Bool) (d : α) :
    xs.all p = true → ∀ i < xs.length, p (xs.getD i d) = true := by
  intro h i hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.all_eq_true.mp h _ (List.getElem_mem hi)

private theorem foldl_add_nat (l : List ℕ) (init : ℕ) :
    l.foldl (· + ·) init = init + ∑ i ∈ range l.length, l.getD i 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih (init + x)]
    have hsum : (∑ i ∈ range xs.length, (x :: xs).getD (i + 1) 0) = ∑ i ∈ range xs.length, xs.getD i 0 :=
      Finset.sum_congr rfl fun i _ => by simp
    have h0 : (x :: xs).getD 0 0 = x := by simp
    rw [hsum, h0]
    omega

theorem truncList_eq {W K lim : ℕ} (hW : 0 < W) (hK : 0 < K)
    {xs : List ℕ} {F : ℕ → ℕ}
    (hlen : nChunks K lim ≤ xs.length)
    (hxs : ∀ c < xs.length, xs.getD c 0 = packed W K (fun i => F (c * K + i)))
    (hfit : ∀ c < xs.length, Fits W K (fun i => F (c * K + i))) :
    (truncChunksN W K lim xs).length = nChunks K lim ∧
    ∀ c < nChunks K lim, (truncChunksN W K lim xs).getD c 0 =
      packed W K (fun i => truncFn lim F (c * K + i)) := by
  constructor
  · rw [truncChunksN_len, min_eq_right hlen]
  · intro c hc
    have hc' : c < min xs.length (nChunks K lim) := by rw [min_eq_right hlen]; exact hc
    rw [truncChunksN_get W K lim xs hc', hxs c (hc.trans_le hlen), truncChunkN_eq hW (hfit c (hc.trans_le hlen))]
    rfl

theorem all_checkHighZero_sound {b K len : ℕ} (hb : b ≤ 96) (hK : 0 < K) (hK28 : K < 2 ^ 28)
    {xs : List ℕ} {G : ℕ → ℕ}
    (hlen : xs.length = len)
    (hget : ∀ c < len, xs.getD c 0 = packed 96 K (fun i => G (c * K + i)))
    (hfit : ∀ c < len, Fits 96 K (fun i => G (c * K + i)))
    (hok : xs.all (checkHighZeroFast 96 b K) = true) :
    ∀ m < len * K, G m < 2 ^ b := by
  intro m hm
  let c := m / K
  let i := m % K
  have hi : i < K := Nat.mod_lt m hK
  have hc : c < len := (Nat.div_lt_iff_lt_mul hK).mpr hm
  have hci : c * K + i = m := by dsimp [c, i]; rw [Nat.mul_comm c K]; exact Nat.div_add_mod m K
  have hchk := list_all_getD _ _ 0 hok c (by rw [hlen]; exact hc)
  rw [hget c hc] at hchk
  have hbnd := of_checkHighZeroFast hb (by decide) hK28 (hfit c hc) hchk i hi
  simpa [hci] using hbnd

theorem stageMul_sound {K lim bf bg : ℕ} (hK : 0 < K) (hK28 : K < 2 ^ 28)
    (hbf : bf ≤ 96) (hbg : bg ≤ 96)
    {as bs : List ℕ} {F G H : ℕ → ℕ}
    (has : ∀ c < as.length, as.getD c 0 = packed 96 K (fun i => F (c * K + i)))
    (hbs : ∀ c < bs.length, bs.getD c 0 = packed 96 K (fun i => G (c * K + i)))
    (hF0 : ∀ x, as.length * K ≤ x → F x = 0)
    (hG0 : ∀ y, bs.length * K ≤ y → G y = 0)
    (hF_lt : ∀ x < as.length * K, F x < 2 ^ bf)
    (hG_lt : ∀ y < bs.length * K, G y < 2 ^ bg)
    (hcap : (nChunks K lim + 1) * K * (2 ^ bf * 2 ^ bg) < 2 ^ 96)
    (hH_eq : ∀ m < lim, H m = fullConvN F G m)
    (hokOut : (truncChunksN 96 K lim (chunkMulN 96 K (nChunks K lim + 1) as bs)).all (checkHighZeroFast 96 27 K) = true)
    (hokRaw : (chunkMulN 96 K (nChunks K lim + 1) as bs).all (checkHighZeroFast 96 40 K) = true) :
    (truncChunksN 96 K lim (chunkMulN 96 K (nChunks K lim + 1) as bs)).length = nChunks K lim ∧
    (∀ c < nChunks K lim, (truncChunksN 96 K lim (chunkMulN 96 K (nChunks K lim + 1) as bs)).getD c 0 =
      packed 96 K (fun i => truncFn lim H (c * K + i))) ∧
    (∀ m < lim, H m < 2 ^ 27) ∧
    (∀ m < (nChunks K lim + 1) * K, fullConvN F G m < 2 ^ 40) := by
  set raw := chunkMulN 96 K (nChunks K lim + 1) as bs
  set out := truncChunksN 96 K lim raw
  have hKcap : K * (2 ^ bf * 2 ^ bg) < 2 ^ 96 :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left K (by omega : 0 < nChunks K lim + 1))).trans_lt hcap
  have hraw_len : raw.length = nChunks K lim + 1 := chunkMulN_len ..
  have hraw_get : ∀ c < nChunks K lim + 1,
      raw.getD c 0 = packed 96 K (fun i => fullConvN F G (c * K + i)) :=
    chunkMulN_eq (by decide) hK has hbs hF0 hG0 hF_lt hG_lt hbf hbg hKcap
  have hfit : ∀ c < nChunks K lim + 1, Fits 96 K (fun i => fullConvN F G (c * K + i)) := by
    intro c hc i hi
    unfold fullConvN
    have hbd : ∀ x ∈ range (c * K + i + 1), F x * G (c * K + i - x) ≤ 2 ^ bf * 2 ^ bg := by
      intro x hx
      have hx_le := Nat.lt_succ_iff.mp (mem_range.mp hx)
      have hFx : F x ≤ 2 ^ bf := by
        by_cases hxa : x < as.length * K
        · exact (hF_lt x hxa).le
        · rw [hF0 x (by omega)]; exact Nat.zero_le _
      have hGy : G (c * K + i - x) ≤ 2 ^ bg := by
        by_cases hyb : c * K + i - x < bs.length * K
        · exact (hG_lt _ hyb).le
        · rw [hG0 _ (by omega)]; exact Nat.zero_le _
      exact Nat.mul_le_mul hFx hGy
    calc ∑ x ∈ range (c * K + i + 1), F x * G (c * K + i - x)
        ≤ ∑ _x ∈ range (c * K + i + 1), 2 ^ bf * 2 ^ bg := Finset.sum_le_sum hbd
      _ = (c * K + i + 1) * (2 ^ bf * 2 ^ bg) := by simp
      _ ≤ (nChunks K lim + 1) * K * (2 ^ bf * 2 ^ bg) := by
        refine Nat.mul_le_mul_right _ ?_
        have hcle : c ≤ nChunks K lim := by omega
        calc c * K + i + 1 ≤ c * K + K := by omega
          _ = (c + 1) * K := by ring
          _ ≤ (nChunks K lim + 1) * K := Nat.mul_le_mul_right K (by omega)
      _ < 2 ^ 96 := hcap
  have hlt40 : ∀ m < (nChunks K lim + 1) * K, fullConvN F G m < 2 ^ 40 :=
    all_checkHighZero_sound (by decide) hK hK28 hraw_len hraw_get hfit hokRaw
  have htrunc := truncList_eq (by decide : 0 < 96) hK (lim := lim) (by rw [hraw_len]; omega)
    (fun c hc => hraw_get c (hraw_len ▸ hc)) (fun c hc => hfit c (hraw_len ▸ hc))
  have hlim_le : lim ≤ nChunks K lim * K := by
    have hdiv := Nat.div_add_mod (lim + K - 1) K
    have hmod := Nat.mod_lt (lim + K - 1) hK
    rw [Nat.mul_comm] at hdiv
    unfold nChunks; omega
  have hout_get : ∀ c < nChunks K lim, out.getD c 0 = packed 96 K (fun i => truncFn lim H (c * K + i)) := by
    intro c hc
    rw [htrunc.2 c hc]
    exact pack_congr 96 K fun i _ => by
      unfold truncFn; split_ifs with hm
      · exact (hH_eq _ hm).symm
      · rfl
  have hout_fit : ∀ c < nChunks K lim, Fits 96 K (fun i => truncFn lim H (c * K + i)) := by
    intro c hc i hi
    by_cases hm : c * K + i < lim
    · dsimp only [truncFn]; rw [if_pos hm, hH_eq _ hm]; exact hfit c (by omega) i hi
    · dsimp only [truncFn]; rw [if_neg hm]; exact Nat.two_pow_pos 96
  have hlt27_all : ∀ m < nChunks K lim * K, truncFn lim H m < 2 ^ 27 :=
    all_checkHighZero_sound (by decide) hK hK28 htrunc.1 hout_get hout_fit hokOut
  have hlt27 : ∀ m < lim, H m < 2 ^ 27 := fun m hm => by
    have h := hlt27_all m (hm.trans_le hlim_le)
    rwa [truncFn, if_pos hm] at h
  exact ⟨htrunc.1, hout_get, hlt27, hlt40⟩

theorem coarsenList_step {s K len bIn bOut : ℕ} (hs_pos : 0 < s) (hK : 0 < K)
    (hsb : s * 2 ^ bIn ≤ 2 ^ bOut)
    (op : ℕ → ℕ)
    (hop : ∀ {f : ℕ → ℕ}, (∀ j < s * K, f j ≤ 2 ^ bIn) →
      op (packed 96 (s * K) f) = packed 96 K (fun i => ∑ u ∈ range s, f (s * i + u)))
    {xs : List ℕ} {G : ℕ → ℕ}
    (hxs_len : xs.length = len)
    (hxs : ∀ c < len, xs.getD c 0 = packed 96 (s * K) (fun i => G (c * (s * K) + i)))
    (hG0 : ∀ x, len * (s * K) ≤ x → G x = 0)
    (hG_lt : ∀ x < len * (s * K), G x < 2 ^ bIn) :
    let out := xs.map op
    out.length = len ∧
    (∀ c < len, out.getD c 0 = packed 96 K (fun i => ∑ u ∈ range s, G (s * (c * K + i) + u))) ∧
    (∀ x, len * K ≤ x → (∑ u ∈ range s, G (s * x + u)) = 0) ∧
    (∀ x < len * K, (∑ u ∈ range s, G (s * x + u)) < 2 ^ bOut) := by
  intro out
  have hle : ∀ j, G j ≤ 2 ^ bIn := fun j => by
    by_cases hj : j < len * (s * K)
    · exact (hG_lt j hj).le
    · rw [hG0 j (not_lt.mp hj)]; exact Nat.zero_le _
  refine ⟨by simp [out, hxs_len], ?_, ?_, ?_⟩
  · intro c hc
    have hc' : c < xs.length := by omega
    simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc',
      Option.map_some, Option.getD_some]
    rw [← show xs.getD c 0 = xs[c] by simp [List.getD_eq_getElem?_getD, hc'], hxs c hc,
      hop (fun j _ => hle _)]
    refine pack_congr 96 K fun i _ => Finset.sum_congr rfl fun u _ => by congr 1; ring
  · intro x hx
    apply Finset.sum_eq_zero; intro u _
    have : len * (s * K) ≤ s * x + u := by
      calc len * (s * K) = s * (len * K) := by ring
        _ ≤ s * x := Nat.mul_le_mul_left s hx
        _ ≤ s * x + u := Nat.le_add_right _ _
    exact hG0 _ this
  · intro x hx
    have hsum_le : (∑ u ∈ range s, G (s * x + u)) + 1 ≤ s * 2 ^ bIn := by
      have hbd : ∀ u ∈ range s, G (s * x + u) ≤ 2 ^ bIn - 1 := fun u _ => by
        have hlt : G (s * x + u) < 2 ^ bIn := hG_lt _ (by
          calc s * x + u < s * x + s := Nat.add_lt_add_left (mem_range.mp ‹_›) _
            _ = s * (x + 1) := by ring
            _ ≤ s * (len * K) := Nat.mul_le_mul_left s hx
            _ = len * (s * K) := by ring)
        omega
      calc (∑ u ∈ range s, G (s * x + u)) + 1
          ≤ (∑ _u ∈ range s, (2 ^ bIn - 1)) + 1 := Nat.add_le_add_right (Finset.sum_le_sum hbd) 1
        _ = s * (2 ^ bIn - 1) + 1 := by simp
        _ ≤ s * (2 ^ bIn - 1) + s := by omega
        _ = s * 2 ^ bIn := by
            have h1 : 1 ≤ 2 ^ bIn := Nat.two_pow_pos bIn
            have he : 2 ^ bIn - 1 + 1 = 2 ^ bIn := by omega
            rw [← Nat.mul_add_one, he]
    exact lt_of_lt_of_le (by omega) hsb

theorem coarsenFn_step (a b lim : ℕ) (F : ℕ → ℕ) (m : ℕ) :
    (∑ u ∈ range a, coarsenFn b lim F (a * m + u)) = coarsenFn (b * a) lim F m := by
  unfold coarsenFn
  have h := sum_block_mul (truncFn lim F) a b (a * m)
  have h2 : (∑ k ∈ range (a * b), truncFn lim F (b * (a * m) + k)) =
      ∑ k ∈ range (b * a), truncFn lim F (b * a * m + k) := by
    rw [show a * b = b * a by ring]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  exact h.trans h2

theorem preTrunc_sound {K limPrev lim bf : ℕ} (hK : 0 < K)
    (hlen : nChunks K lim ≤ nChunks K limPrev) (hl : lim ≤ limPrev)
    {xs : List ℕ} {F : ℕ → ℕ}
    (hxs_len : xs.length = nChunks K limPrev)
    (hxs_get : ∀ c < nChunks K limPrev, xs.getD c 0 = packed 96 K (fun i => truncFn limPrev F (c * K + i)))
    (hF_lt : ∀ m < limPrev, F m < 2 ^ bf) (hbf : bf ≤ 96) :
    let out := truncChunksN 96 K lim xs
    out.length = nChunks K lim ∧
    (∀ c < nChunks K lim, out.getD c 0 = packed 96 K (fun i => truncFn lim F (c * K + i))) ∧
    (∀ x, nChunks K lim * K ≤ x → truncFn lim F x = 0) ∧
    (∀ x < nChunks K lim * K, truncFn lim F x < 2 ^ bf) := by
  intro out
  have hfit : ∀ c < xs.length, Fits 96 K (fun i => truncFn limPrev F (c * K + i)) := fun c _ i _ => by
    by_cases hm : c * K + i < limPrev
    · dsimp only [truncFn]; rw [if_pos hm]; exact (hF_lt _ hm).trans_le (Nat.pow_le_pow_right (by decide) hbf)
    · dsimp only [truncFn]; rw [if_neg hm]; exact Nat.two_pow_pos 96
  have ht := truncList_eq (by decide : 0 < 96) hK (lim := lim) (by rw [hxs_len]; exact hlen)
    (fun c hc => hxs_get c (hxs_len ▸ hc)) hfit
  have hlim_le : lim ≤ nChunks K lim * K := by
    have hdiv := Nat.div_add_mod (lim + K - 1) K
    have hmod := Nat.mod_lt (lim + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  refine ⟨ht.1, fun c hc => ?_, fun x hx => ?_, fun x _ => ?_⟩
  · rw [ht.2 c hc]
    refine pack_congr 96 K fun i _ => ?_
    by_cases h1 : c * K + i < lim
    · simp only [truncFn, h1, h1.trans_le hl, ↓reduceIte]
    · simp only [truncFn, h1, ↓reduceIte]
  · unfold truncFn; rw [if_neg (by omega)]
  · unfold truncFn; split_ifs with hm
    · exact hF_lt _ (hm.trans_le hl)
    · exact Nat.two_pow_pos bf

theorem preTrunc_coarsen_sound {s K len limPrev lim bf : ℕ} (hK : 0 < K)
    {F : ℕ → ℕ} (hlen : nChunks K lim ≤ len) (hl : lim ≤ len * K) (hs_lt : ∀ m < lim, coarsenFn s limPrev F m < 2 ^ bf)
    (hbf : bf ≤ 96)
    {xs : List ℕ}
    (hxs_len : xs.length = len)
    (hxs_get : ∀ c < len, xs.getD c 0 = packed 96 K (fun i => coarsenFn s limPrev F (c * K + i)))
    (hG_lt : ∀ x < len * K, coarsenFn s limPrev F x < 2 ^ bf) :
    let out := truncChunksN 96 K lim xs
    out.length = nChunks K lim ∧
    (∀ c < nChunks K lim, out.getD c 0 = packed 96 K (fun i => truncFn lim (coarsenFn s limPrev F) (c * K + i))) ∧
    (∀ x, nChunks K lim * K ≤ x → truncFn lim (coarsenFn s limPrev F) x = 0) ∧
    (∀ x < nChunks K lim * K, truncFn lim (coarsenFn s limPrev F) x < 2 ^ bf) := by
  intro out
  have hfit : ∀ c < xs.length, Fits 96 K (fun i => coarsenFn s limPrev F (c * K + i)) := fun c hc i hi => by
    have hc' : c < len := hxs_len ▸ hc
    have hidx : c * K + i < len * K := by
      calc c * K + i < c * K + K := by omega
        _ = (c + 1) * K := by ring
        _ ≤ len * K := Nat.mul_le_mul_right K hc'
    exact (hG_lt (c * K + i) hidx).trans_le (Nat.pow_le_pow_right (by decide) hbf)
  have ht := truncList_eq (by decide : 0 < 96) hK (lim := lim) (by rw [hxs_len]; exact hlen)
    (fun c hc => hxs_get c (hxs_len ▸ hc)) hfit
  have hlim_le : lim ≤ nChunks K lim * K := by
    have hdiv := Nat.div_add_mod (lim + K - 1) K
    have hmod := Nat.mod_lt (lim + K - 1) hK
    rw [Nat.mul_comm] at hdiv; unfold nChunks; omega
  refine ⟨ht.1, ht.2, fun x hx => by unfold truncFn; rw [if_neg (by omega)], fun x _ => ?_⟩
  unfold truncFn; split_ifs with hm
  · exact hs_lt x hm
  · exact Nat.two_pow_pos bf


end Ap2PowScalarChain
end
