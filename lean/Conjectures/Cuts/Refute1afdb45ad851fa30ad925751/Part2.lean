import Mathlib
import Conjectures.Cuts.Refute1afdb45ad851fa30ad925751.Defs

namespace PCP4Refute.Part2

inductive TokKind : Type
  | bit0 | bit1 | pad1 | pad2 | halt
  deriving DecidableEq

def tkBit0 : ℕ := 0
def tkBit1 : ℕ := 1
def tkPad1 : ℕ := 2
def tkPad2 : ℕ := 3
def tkHalt : ℕ := 4

def codeToTok : ℕ → TokKind
  | 0 => .bit0
  | 1 => .bit1
  | 2 => .pad1
  | 3 => .pad2
  | _ => .halt

def tokToCode : TokKind → ℕ
  | .bit0 => 0
  | .bit1 => 1
  | .pad1 => 2
  | .pad2 => 3
  | .halt => 4

def codeD (d c : ℕ) : ℕ :=
  if c = 0 then 3 * d + 24
  else if c = 1 then 3 * d + 24
  else if c = 2 then 3 * d
  else if c = 3 then 4 * d
  else 3 * d + 1

def codeDelta (c : ℕ) : ℕ :=
  if c = 0 then 2
  else if c = 1 then 6
  else if c = 2 then 10
  else if c = 3 then 14
  else 1

def tokD (d : ℕ) (tk : TokKind) : ℕ := codeD d (tokToCode tk)
def tokDelta (tk : TokKind) : ℕ := codeDelta (tokToCode tk)
def tokLen (d : ℕ) (tk : TokKind) : ℕ := tokD d tk + 1

def tokLam (d : ℕ) (tk : TokKind) (var : Bool) : ℕ :=
  d + tokDelta tk + if var then 2 else 0

def tokWord (d : ℕ) (tk : TokKind) (var : Bool) : List Bool :=
  let lam := tokLam d tk var
  List.replicate lam false ++ [true] ++ List.replicate (tokD d tk - lam) false

def tokensWord (d : ℕ) (B : List (TokKind × Bool)) : List Bool :=
  B.flatMap (fun b => tokWord d b.1 b.2)

def appendTok (d guardShift : ℕ) (acc : List Bool) (code : ℕ) : List Bool :=
  let pos := acc.length
  let delta := codeDelta code
  let D := codeD d code
  let t0 := pos + d + delta
  let e := if (t0 + guardShift) % (d - 1) = 0 then 2 else 0
  let lam := d + delta + e
  acc ++ List.replicate lam false ++ [true] ++ List.replicate (D - lam) false

def encodeTokensNat (d guardShift : ℕ) (codes : List ℕ) : List Bool :=
  codes.foldl (appendTok d guardShift) []

def chooseVariants (d guardShift : ℕ) : ℕ → List ℕ → List (TokKind × Bool)
  | _, [] => []
  | pos, c :: rest =>
      let t0 := pos + d + codeDelta c
      let var := decide ((t0 + guardShift) % (d - 1) = 0)
      (codeToTok c, var) :: chooseVariants d guardShift (pos + codeD d c + 1) rest

def codesTokLen (d : ℕ) (codes : List ℕ) : ℕ :=
  codes.foldl (fun acc c => acc + codeD d c + 1) 0

def fillPadCodes (d target : ℕ) (baseCodes : List ℕ) : List ℕ :=
  let L1 := 3 * d + 1
  let L2 := 4 * d + 1
  let presc := 2 * L1 + codesTokLen d baseCodes
  let F := target - presc
  let v := (F * (3 * d - 2)) % L1
  let u := (F - v * L2) / L1
  [tkPad1] ++ baseCodes ++ List.replicate u tkPad1 ++ List.replicate v tkPad2 ++ [tkPad1]

def bitsToCodes (bits : List Bool) : List ℕ :=
  bits.map (fun b => if b then tkBit1 else tkBit0)

def maxAlphaLen (S : CyclicTagSource) : ℕ :=
  (List.ofFn (fun i : Fin S.p => (S.α i).length)).foldl max 0

def buildS (S : CyclicTagSource) (w0 : List Bool) : ℕ :=
  let d := 24 * S.p
  let k := d - 1
  let L1 := 3 * d + 1
  let L2 := 4 * d + 1
  let maxBits := max (maxAlphaLen S) (max 1 w0.length)
  let K := 2 * L1 + maxBits * (3 * d + 25)
  let sMin := max (2 * d + 3) (K + 3 * d * L2 + 1)
  ((sMin / k) + 1) * k + 1

def colSpec (S : CyclicTagSource) (j : Fin (24 * S.p)) : Option (ℕ × List ℕ) :=
  let q := j.val / 24
  let rem := j.val % 24
  let iVal := S.p - 1 - q
  if rem = 20 ∨ rem = 18 then
    some (if 0 < q then 2 else 3, [])
  else if rem = 16 ∨ rem = 14 then
    let baseCodes :=
      if h_i : iVal < S.p then
        if iVal = S.h.val then [tkHalt] else bitsToCodes (S.α ⟨iVal, h_i⟩)
      else []
    some (if 0 < q then 2 else 3, baseCodes)
  else if rem = 12 ∨ rem = 10 then
    some (2, [])
  else if rem = 8 ∨ rem = 6 then
    some (3, [])
  else
    none

def colFn (S : CyclicTagSource) (j : Fin (24 * S.p)) (w0 : List Bool) : List Bool :=
  let d := 24 * S.p
  let s := buildS S w0
  if j.val = d - 2 then
    true :: encodeTokensNat d (j.val + 2) (fillPadCodes d (s - 1) (bitsToCodes w0))
  else
    match colSpec S j with
    | some (r, baseCodes) =>
        ((encodeTokensNat d j.val (fillPadCodes d (s + 1 + r) baseCodes)).drop 1).take s
    | none =>
        List.replicate s false

def buildP (S : CyclicTagSource) (w0 : List Bool) : List Bool :=
  let d := 24 * S.p
  let s := buildS S w0
  let cols := List.ofFn (fun j : Fin d => colFn S j w0)
  (List.range (s * d)).map (fun pos => ((cols[pos % d]?).getD [])[pos / d]?.getD false)

/-! ### Basic token and padding arithmetic -/

private lemma codeD_eq_tokD (d c : ℕ) : tokD d (codeToTok c) = codeD d c := by
  match c with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | c + 4 =>
    simp [codeToTok, tokD, tokToCode, codeD]

private lemma codeDelta_eq_tokDelta (c : ℕ) : tokDelta (codeToTok c) = codeDelta c := by
  match c with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | c + 4 =>
    simp [codeToTok, tokDelta, tokToCode, codeDelta]

private lemma codeDelta_le (c : ℕ) : codeDelta c ≤ 14 := by
  unfold codeDelta
  split_ifs <;> omega

private lemma codeD_ge (d c : ℕ) : 3 * d ≤ codeD d c := by
  unfold codeD
  split_ifs <;> omega

private lemma tokLam_le_tokD {d : ℕ} (hd : 48 ≤ d) (tk : TokKind) (var : Bool) :
    tokLam d tk var + d ≤ tokD d tk := by
  cases tk <;> cases var <;> simp [tokLam, tokD, tokDelta, tokToCode, codeD, codeDelta] <;> omega

private lemma tokWord_length {d : ℕ} (hd : 48 ≤ d) (tk : TokKind) (var : Bool) :
    (tokWord d tk var).length = tokD d tk + 1 := by
  have h := tokLam_le_tokD hd tk var
  simp [tokWord]
  omega

private lemma appendTok_eq_tokWord (d guardShift : ℕ) (acc : List Bool) (c : ℕ) :
    appendTok d guardShift acc c =
      acc ++ tokWord d (codeToTok c)
        (decide ((acc.length + d + codeDelta c + guardShift) % (d - 1) = 0)) := by
  unfold appendTok tokWord tokLam
  rw [codeD_eq_tokD, codeDelta_eq_tokDelta]
  by_cases h : (acc.length + d + codeDelta c + guardShift) % (d - 1) = 0
  · simp [h, List.append_assoc]
  · simp [h, List.append_assoc]

private lemma foldl_appendTok_eq {d : ℕ} (hd : 48 ≤ d) (guardShift : ℕ) :
    ∀ (codes : List ℕ) (acc : List Bool),
      codes.foldl (appendTok d guardShift) acc =
        acc ++ tokensWord d (chooseVariants d guardShift acc.length codes)
  | [], acc => by simp [tokensWord, chooseVariants]
  | c :: rest, acc => by
    simp only [List.foldl_cons, chooseVariants, tokensWord, List.flatMap_cons]
    rw [appendTok_eq_tokWord]
    have hlen :
        (acc ++ tokWord d (codeToTok c)
          (decide ((acc.length + d + codeDelta c + guardShift) % (d - 1) = 0))).length =
        acc.length + codeD d c + 1 := by
      rw [List.length_append, tokWord_length hd, codeD_eq_tokD]
      omega
    rw [foldl_appendTok_eq hd guardShift rest, hlen]
    simp [tokensWord, List.append_assoc]

private lemma encodeTokensNat_eq_tokensWord {d : ℕ} (hd : 48 ≤ d) (guardShift : ℕ)
    (codes : List ℕ) :
    encodeTokensNat d guardShift codes =
      tokensWord d (chooseVariants d guardShift 0 codes) := by
  unfold encodeTokensNat
  simpa using foldl_appendTok_eq hd guardShift codes []

private lemma foldl_codesTokLen_shift (d : ℕ) :
    ∀ (codes : List ℕ) (acc : ℕ),
      codes.foldl (fun a c => a + codeD d c + 1) acc = acc + codesTokLen d codes
  | [], acc => by simp [codesTokLen]
  | c :: rest, acc => by
    unfold codesTokLen
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_codesTokLen_shift d rest (acc + codeD d c + 1)]
    rw [foldl_codesTokLen_shift d rest (codeD d c + 1)]
    omega

private lemma codesTokLen_append (d : ℕ) (a b : List ℕ) :
    codesTokLen d (a ++ b) = codesTokLen d a + codesTokLen d b := by
  unfold codesTokLen
  rw [List.foldl_append, foldl_codesTokLen_shift]
  rfl

private lemma codesTokLen_replicate (d n c : ℕ) :
    codesTokLen d (List.replicate n c) = n * (codeD d c + 1) := by
  induction n with
  | zero => simp [codesTokLen]
  | succ n ih =>
    rw [List.replicate_succ]
    have h : c :: List.replicate n c = [c] ++ List.replicate n c := rfl
    rw [h, codesTokLen_append, ih]
    have h1 : codesTokLen d [c] = codeD d c + 1 := by simp [codesTokLen]
    rw [h1]
    ring

private lemma codesTokLen_bitsToCodes (d : ℕ) (bits : List Bool) :
    codesTokLen d (bitsToCodes bits) = bits.length * (3 * d + 25) := by
  induction bits with
  | nil => simp [bitsToCodes, codesTokLen]
  | cons b rest ih =>
    have h : bitsToCodes (b :: rest) = [if b then tkBit1 else tkBit0] ++ bitsToCodes rest := rfl
    rw [h, codesTokLen_append, ih]
    have hb : codesTokLen d [if b then tkBit1 else tkBit0] = 3 * d + 25 := by
      cases b <;> simp [codesTokLen, tkBit0, tkBit1, codeD]
    rw [hb, List.length_cons]
    ring

private lemma tokensWord_chooseVariants_length {d : ℕ} (hd : 48 ≤ d) (guardShift : ℕ) :
    ∀ (codes : List ℕ) (pos : ℕ),
      (tokensWord d (chooseVariants d guardShift pos codes)).length = codesTokLen d codes
  | [], _ => by simp [tokensWord, chooseVariants, codesTokLen]
  | c :: rest, pos => by
    simp only [chooseVariants, tokensWord, List.flatMap_cons, List.length_append]
    rw [tokWord_length hd, codeD_eq_tokD]
    have hrest := tokensWord_chooseVariants_length hd guardShift rest (pos + codeD d c + 1)
    simp only [tokensWord] at hrest
    rw [hrest]
    have hc : c :: rest = [c] ++ rest := rfl
    rw [hc, codesTokLen_append]
    have h1 : codesTokLen d [c] = codeD d c + 1 := by simp [codesTokLen]
    rw [h1]

private lemma encodeTokensNat_length {d : ℕ} (hd : 48 ≤ d) (guardShift : ℕ) (codes : List ℕ) :
    (encodeTokensNat d guardShift codes).length = codesTokLen d codes := by
  rw [encodeTokensNat_eq_tokensWord hd, tokensWord_chooseVariants_length hd]

private lemma exact_pad_decomp {d F : ℕ} (hd : 48 ≤ d)
    (hF : 3 * d * (4 * d + 1) ≤ F) :
    let L1 := 3 * d + 1
    let L2 := 4 * d + 1
    let v := (F * (3 * d - 2)) % L1
    let u := (F - v * L2) / L1
    u * L1 + v * L2 = F := by
  intro L1 L2 v u
  have hL1_pos : 0 < L1 := by omega
  have hv_lt : v < L1 := Nat.mod_lt _ hL1_pos
  have hv_le : v * L2 ≤ F := by
    have hv1 : v ≤ 3 * d := by omega
    calc v * L2 ≤ 3 * d * L2 := Nat.mul_le_mul_right L2 hv1
      _ ≤ F := hF
  have hinv : (3 * d - 2) * L2 = (4 * d - 3) * L1 + 1 := by
    dsimp only [L1, L2]
    zify [show 2 ≤ 3 * d by omega, show 3 ≤ 4 * d by omega]
    ring
  have hmod : (v * L2) % L1 = F % L1 := by
    calc (v * L2) % L1
        = (((F * (3 * d - 2)) % L1) * L2) % L1 := rfl
      _ = (F * (3 * d - 2) * L2) % L1 := by rw [Nat.mod_mul_mod]
      _ = (F * ((3 * d - 2) * L2)) % L1 := by rw [Nat.mul_assoc]
      _ = (F * ((4 * d - 3) * L1 + 1)) % L1 := by rw [hinv]
      _ = (F + L1 * (F * (4 * d - 3))) % L1 := by congr 1; ring
      _ = F % L1 := Nat.add_mul_mod_self_left F L1 (F * (4 * d - 3))
  have hdiv : L1 ∣ (F - v * L2) := by
    have hq1 := Nat.div_add_mod F L1
    have hq2 := Nat.div_add_mod (v * L2) L1
    have hle_div : (v * L2) / L1 ≤ F / L1 := Nat.div_le_div_right hv_le
    refine ⟨F / L1 - (v * L2) / L1, ?_⟩
    zify [hv_le, hle_div]
    zify at hq1 hq2 hmod
    linarith
  have hu : u * L1 = F - v * L2 := by
    dsimp only [u]
    exact Nat.div_mul_cancel hdiv
  omega

private lemma codesTokLen_fillPadCodes {d target : ℕ} (hd : 48 ≤ d) (baseCodes : List ℕ)
    (ht : 2 * (3 * d + 1) + codesTokLen d baseCodes + 3 * d * (4 * d + 1) ≤ target) :
    codesTokLen d (fillPadCodes d target baseCodes) = target := by
  unfold fillPadCodes
  dsimp only
  rw [codesTokLen_append, codesTokLen_append, codesTokLen_append, codesTokLen_append]
  rw [codesTokLen_replicate, codesTokLen_replicate]
  have hp1 : codesTokLen d [tkPad1] = 3 * d + 1 := by simp [codesTokLen, tkPad1, codeD]
  have hd1 : codeD d tkPad1 + 1 = 3 * d + 1 := by simp [tkPad1, codeD]
  have hd2 : codeD d tkPad2 + 1 = 4 * d + 1 := by simp [tkPad2, codeD]
  rw [hp1, hd1, hd2]
  have hF : 3 * d * (4 * d + 1) ≤ target - (2 * (3 * d + 1) + codesTokLen d baseCodes) := by omega
  have hdec := exact_pad_decomp hd hF
  dsimp only at hdec
  omega

private lemma le_foldl_max : ∀ (l : List ℕ) (m a : ℕ), a ∈ l → a ≤ l.foldl max m
  | [], _, _, h => by cases h
  | x :: xs, m, a, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · have hbase : ∀ (ys : List ℕ) (n : ℕ), n ≤ ys.foldl max n := by
        intro ys
        induction ys with
        | nil => intro n; exact le_rfl
        | cons y ys ih =>
          intro n
          simp only [List.foldl_cons]
          exact le_trans (le_max_left n y) (ih (max n y))
      exact le_trans (le_max_right m a) (hbase xs (max m a))
    · exact le_foldl_max xs (max m x) a hmem

private lemma alpha_length_le_maxAlphaLen (S : CyclicTagSource) (i : Fin S.p) :
    (S.α i).length ≤ maxAlphaLen S := by
  unfold maxAlphaLen
  apply le_foldl_max
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

private lemma d_ge_48 (S : CyclicTagSource) : 48 ≤ 24 * S.p := by
  have := S.hp
  omega

private lemma buildS_ge_2d_add_3 (S : CyclicTagSource) (w0 : List Bool) :
    2 * (24 * S.p) + 3 ≤ buildS S w0 := by
  unfold buildS
  dsimp only
  have hd := d_ge_48 S
  have hk : 0 < 24 * S.p - 1 := by omega
  set sMin := max (2 * (24 * S.p) + 3)
      (2 * (3 * (24 * S.p) + 1) +
          max (maxAlphaLen S) (max 1 w0.length) * (3 * (24 * S.p) + 25) +
        3 * (24 * S.p) * (4 * (24 * S.p) + 1) + 1)
  have hdiv := Nat.div_add_mod sMin (24 * S.p - 1)
  have hmod := Nat.mod_lt sMin hk
  have hm : 2 * (24 * S.p) + 3 ≤ sMin := le_max_left _ _
  nlinarith

private lemma buildS_sub_one_ge (S : CyclicTagSource) (w0 : List Bool) :
    2 * (3 * (24 * S.p) + 1) +
        max (maxAlphaLen S) (max 1 w0.length) * (3 * (24 * S.p) + 25) +
      3 * (24 * S.p) * (4 * (24 * S.p) + 1) ≤
    buildS S w0 - 1 := by
  unfold buildS
  dsimp only
  rw [Nat.add_sub_cancel]
  have hd := d_ge_48 S
  have hk : 0 < 24 * S.p - 1 := by omega
  set sMin := max (2 * (24 * S.p) + 3)
      (2 * (3 * (24 * S.p) + 1) +
          max (maxAlphaLen S) (max 1 w0.length) * (3 * (24 * S.p) + 25) +
        3 * (24 * S.p) * (4 * (24 * S.p) + 1) + 1)
  have hdiv := Nat.div_add_mod sMin (24 * S.p - 1)
  have hmod := Nat.mod_lt sMin hk
  have hm : 2 * (3 * (24 * S.p) + 1) +
        max (maxAlphaLen S) (max 1 w0.length) * (3 * (24 * S.p) + 25) +
      3 * (24 * S.p) * (4 * (24 * S.p) + 1) + 1 ≤ sMin := le_max_right _ _
  nlinarith

private lemma colSpec_bounds (S : CyclicTagSource) (j : Fin (24 * S.p)) (w0 : List Bool)
    {r : ℕ} {baseCodes : List ℕ} (h : colSpec S j = some (r, baseCodes)) :
    r ≤ 3 ∧
      2 * (3 * (24 * S.p) + 1) + codesTokLen (24 * S.p) baseCodes +
        3 * (24 * S.p) * (4 * (24 * S.p) + 1) ≤ buildS S w0 + 1 + r := by
  have hs2 := buildS_sub_one_ge S w0
  have hs1 := buildS_ge_2d_add_3 S w0
  have hd := d_ge_48 S
  unfold colSpec at h
  dsimp only at h
  by_cases h1 : j.val % 24 = 20 ∨ j.val % 24 = 18
  · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [codesTokLen, List.foldl_nil]
    split_ifs <;> omega
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : j.val % 24 = 16 ∨ j.val % 24 = 14
    · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hr : (if 0 < j.val / 24 then 2 else 3) ≤ 3 := by split_ifs <;> omega
      refine ⟨hr, ?_⟩
      by_cases hi : S.p - 1 - j.val / 24 < S.p
      · simp only [hi, ↓reduceDIte]
        by_cases hh : S.p - 1 - j.val / 24 = S.h.val
        · simp only [hh, ↓reduceIte]
          have hht : codesTokLen (24 * S.p) [tkHalt] = 3 * (24 * S.p) + 2 := by
            simp [codesTokLen, tkHalt, codeD]
          rw [hht]
          have hle : 1 ≤ max (maxAlphaLen S) (max 1 w0.length) :=
            le_trans (le_max_left 1 w0.length) (le_max_right _ _)
          have hsub : buildS S w0 - 1 ≤ buildS S w0 + 1 + if 0 < j.val / 24 then 2 else 3 := by omega
          nlinarith
        · simp only [hh, ↓reduceIte, codesTokLen_bitsToCodes]
          have hle : (S.α ⟨S.p - 1 - j.val / 24, hi⟩).length ≤
              max (maxAlphaLen S) (max 1 w0.length) :=
            le_trans (alpha_length_le_maxAlphaLen S ⟨S.p - 1 - j.val / 24, hi⟩) (le_max_left _ _)
          have hsub : buildS S w0 - 1 ≤ buildS S w0 + 1 + if 0 < j.val / 24 then 2 else 3 := by omega
          nlinarith
      · simp only [hi, ↓reduceDIte, codesTokLen, List.foldl_nil]
        omega
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : j.val % 24 = 12 ∨ j.val % 24 = 10
      · simp only [h3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [codesTokLen, List.foldl_nil]
        omega
      · simp only [h3, ↓reduceIte] at h
        by_cases h4 : j.val % 24 = 8 ∨ j.val % 24 = 6
        · simp only [h4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [codesTokLen, List.foldl_nil]
          omega
        · simp only [h4, ↓reduceIte] at h
          cases h

private lemma colFn_length (S : CyclicTagSource) (j : Fin (24 * S.p)) (w0 : List Bool) :
    (colFn S j w0).length = buildS S w0 := by
  have hd := d_ge_48 S
  have hs1 := buildS_ge_2d_add_3 S w0
  have hs2 := buildS_sub_one_ge S w0
  unfold colFn
  dsimp only
  by_cases hstart : j.val = 24 * S.p - 2
  · simp only [hstart, ↓reduceIte, List.length_cons]
    rw [encodeTokensNat_length hd, codesTokLen_fillPadCodes hd]
    · omega
    · rw [codesTokLen_bitsToCodes]
      have hle : w0.length ≤ max (maxAlphaLen S) (max 1 w0.length) :=
        le_trans (le_max_right 1 w0.length) (le_max_right _ _)
      nlinarith
  · simp only [hstart, ↓reduceIte]
    cases hspec : colSpec S j with
    | none => simp
    | some p =>
      rcases p with ⟨r, baseCodes⟩
      have ⟨_, hbd⟩ := colSpec_bounds S j w0 hspec
      rw [List.length_take, List.length_drop, encodeTokensNat_length hd,
        codesTokLen_fillPadCodes hd baseCodes hbd]
      omega

private lemma buildP_length (S : CyclicTagSource) (w0 : List Bool) :
    (buildP S w0).length = buildS S w0 * (24 * S.p) := by
  simp [buildP]

private lemma buildP_getElem (S : CyclicTagSource) (w0 : List Bool)
    {ρ j : ℕ} (hρ : ρ < buildS S w0) (hj : j < 24 * S.p) :
    (buildP S w0)[ρ * (24 * S.p) + j]'(by
      rw [buildP_length]
      have : (ρ + 1) * (24 * S.p) ≤ buildS S w0 * (24 * S.p) :=
        Nat.mul_le_mul_right _ hρ
      linarith) =
    (colFn S ⟨j, hj⟩ w0)[ρ]'(by rw [colFn_length]; exact hρ) := by
  have hd_pos : 0 < 24 * S.p := by have := d_ge_48 S; omega
  have hmod : (ρ * (24 * S.p) + j) % (24 * S.p) = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hdiv : (ρ * (24 * S.p) + j) / (24 * S.p) = ρ := by
    rw [Nat.mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
  simp only [buildP, List.getElem_map, List.getElem_range]
  rw [hmod, hdiv]
  have hcol_get : (List.ofFn (fun c : Fin (24 * S.p) => colFn S c w0))[j]? =
      some (colFn S ⟨j, hj⟩ w0) := by
    simp [hj]
  rw [hcol_get, Option.getD_some]
  have hρ' : ρ < (colFn S ⟨j, hj⟩ w0).length := by rw [colFn_length]; exact hρ
  rw [List.getElem?_eq_getElem hρ', Option.getD_some]

/-! ### Primrec proof -/

private lemma primrec_list_replicate {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → ℕ} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => List.replicate (f a) (g a)) := by
  have h : (fun a => List.replicate (f a) (g a)) =
      (fun a => (List.range (f a)).map (fun _ => g a)) := by
    funext a
    simp [List.map_const']
  rw [h]
  exact Primrec.list_map (Primrec.list_range.comp hf) (hg.comp Primrec.fst)

private lemma primrec_codeD (d : ℕ) : Primrec (codeD d) := by
  unfold codeD
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const _) ?_
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const _) ?_
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const _) ?_
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3)) (Primrec.const _) ?_
  exact Primrec.const _

private lemma primrec_codeDelta : Primrec codeDelta := by
  unfold codeDelta
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const _) ?_
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const _) ?_
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 2)) (Primrec.const _) ?_
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 3)) (Primrec.const _) ?_
  exact Primrec.const _

private lemma primrec_codesTokLen (d : ℕ) : Primrec (codesTokLen d) := by
  unfold codesTokLen
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 + codeD d p.2 + 1) := by
    have h1 : Primrec (fun p : List ℕ × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
    have h2 : Primrec (fun p : List ℕ × (ℕ × ℕ) => codeD d p.2.2) :=
      (primrec_codeD d).comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.nat_add.comp (Primrec.nat_add.comp h1 h2) (Primrec.const 1)
  exact Primrec.list_foldl (f := fun l : List ℕ => l) (g := fun _ => (0 : ℕ))
    Primrec.id (Primrec.const 0) hstep

private lemma primrec_bitsToCodes : Primrec bitsToCodes := by
  unfold bitsToCodes
  have hstep : Primrec₂ (fun (_ : List Bool) (b : Bool) => if b then tkBit1 else tkBit0) := by
    have hb : Primrec (fun p : List Bool × Bool => p.2) := Primrec.snd
    have hc := Primrec.cond hb (Primrec.const tkBit1) (Primrec.const tkBit0)
    change Primrec (fun p : List Bool × Bool => if p.2 = true then tkBit1 else tkBit0)
    simpa [cond_eq_ite] using hc
  exact Primrec.list_map (f := fun l : List Bool => l) Primrec.id hstep

private lemma primrec_fillPadCodes (d : ℕ) :
    Primrec₂ (fillPadCodes d) := by
  unfold fillPadCodes
  dsimp only
  have htarget : Primrec (fun p : ℕ × List ℕ => p.1) := Primrec.fst
  have hbase : Primrec (fun p : ℕ × List ℕ => p.2) := Primrec.snd
  have hpresc : Primrec (fun p : ℕ × List ℕ => 2 * (3 * d + 1) + codesTokLen d p.2) :=
    Primrec.nat_add.comp (Primrec.const _) ((primrec_codesTokLen d).comp hbase)
  have hF : Primrec (fun p : ℕ × List ℕ => p.1 - (2 * (3 * d + 1) + codesTokLen d p.2)) :=
    Primrec.nat_sub.comp htarget hpresc
  have hv : Primrec (fun p : ℕ × List ℕ =>
      ((p.1 - (2 * (3 * d + 1) + codesTokLen d p.2)) * (3 * d - 2)) % (3 * d + 1)) :=
    Primrec.nat_mod.comp (Primrec.nat_mul.comp hF (Primrec.const _)) (Primrec.const _)
  have hu : Primrec (fun p : ℕ × List ℕ =>
      (p.1 - (2 * (3 * d + 1) + codesTokLen d p.2) -
        (((p.1 - (2 * (3 * d + 1) + codesTokLen d p.2)) * (3 * d - 2)) % (3 * d + 1)) *
          (4 * d + 1)) / (3 * d + 1)) :=
    Primrec.nat_div.comp
      (Primrec.nat_sub.comp hF (Primrec.nat_mul.comp hv (Primrec.const _)))
      (Primrec.const _)
  have hrep1 := primrec_list_replicate hu (Primrec.const tkPad1)
  have hrep2 := primrec_list_replicate hv (Primrec.const tkPad2)
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.const [tkPad1]) hbase)
        hrep1)
      hrep2)
    (Primrec.const [tkPad1])

private lemma primrec_appendTok (d guardShift : ℕ) :
    Primrec₂ (appendTok d guardShift) := by
  unfold appendTok
  dsimp only
  have hacc : Primrec (fun p : List Bool × ℕ => p.1) := Primrec.fst
  have hcode : Primrec (fun p : List Bool × ℕ => p.2) := Primrec.snd
  have hpos : Primrec (fun p : List Bool × ℕ => p.1.length) := Primrec.list_length.comp hacc
  have hdelta : Primrec (fun p : List Bool × ℕ => codeDelta p.2) := primrec_codeDelta.comp hcode
  have hD : Primrec (fun p : List Bool × ℕ => codeD d p.2) := (primrec_codeD d).comp hcode
  have ht0 : Primrec (fun p : List Bool × ℕ => p.1.length + d + codeDelta p.2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hpos (Primrec.const d)) hdelta
  have hcond : PrimrecPred (fun p : List Bool × ℕ =>
      (p.1.length + d + codeDelta p.2 + guardShift) % (d - 1) = 0) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp (Primrec.nat_add.comp ht0 (Primrec.const guardShift)) (Primrec.const _))
      (Primrec.const 0)
  have he : Primrec (fun p : List Bool × ℕ =>
      if (p.1.length + d + codeDelta p.2 + guardShift) % (d - 1) = 0 then 2 else 0) :=
    Primrec.ite hcond (Primrec.const 2) (Primrec.const 0)
  have hlam : Primrec (fun p : List Bool × ℕ =>
      d + codeDelta p.2 +
        if (p.1.length + d + codeDelta p.2 + guardShift) % (d - 1) = 0 then 2 else 0) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const d) hdelta) he
  have hrepL := primrec_list_replicate hlam (Primrec.const false)
  have hrepR := primrec_list_replicate (Primrec.nat_sub.comp hD hlam) (Primrec.const false)
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp hacc hrepL) (Primrec.const [true]))
    hrepR

private lemma primrec_encodeTokensNat (d guardShift : ℕ) :
    Primrec (encodeTokensNat d guardShift) := by
  unfold encodeTokensNat
  have hstep : Primrec₂ (fun (_ : List ℕ) (p : List Bool × ℕ) => appendTok d guardShift p.1 p.2) :=
    (primrec_appendTok d guardShift).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl (f := fun l : List ℕ => l) (g := fun _ => ([] : List Bool))
    Primrec.id (Primrec.const []) hstep

private lemma primrec_buildS (S : CyclicTagSource) : Primrec (buildS S) := by
  unfold buildS
  dsimp only
  have hlen : Primrec (fun w0 : List Bool => w0.length) := Primrec.list_length
  have hmaxBits : Primrec (fun w0 : List Bool => max (maxAlphaLen S) (max 1 w0.length)) :=
    Primrec.nat_max.comp (Primrec.const _) (Primrec.nat_max.comp (Primrec.const 1) hlen)
  have hK : Primrec (fun w0 : List Bool =>
      2 * (3 * (24 * S.p) + 1) +
        max (maxAlphaLen S) (max 1 w0.length) * (3 * (24 * S.p) + 25)) :=
    Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp hmaxBits (Primrec.const _))
  have hsMin : Primrec (fun w0 : List Bool =>
      max (2 * (24 * S.p) + 3)
        (2 * (3 * (24 * S.p) + 1) +
            max (maxAlphaLen S) (max 1 w0.length) * (3 * (24 * S.p) + 25) +
          3 * (24 * S.p) * (4 * (24 * S.p) + 1) + 1)) :=
    Primrec.nat_max.comp (Primrec.const _)
      (Primrec.nat_add.comp (Primrec.nat_add.comp hK (Primrec.const _)) (Primrec.const 1))
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_div.comp hsMin (Primrec.const _)) (Primrec.const 1))
      (Primrec.const _))
    (Primrec.const 1)

private lemma primrec_colFn (S : CyclicTagSource) (j : Fin (24 * S.p)) :
    Primrec (colFn S j) := by
  unfold colFn
  dsimp only
  by_cases hstart : j.val = 24 * S.p - 2
  · simp only [hstart, ↓reduceIte]
    exact Primrec.list_cons.comp (Primrec.const true)
      ((primrec_encodeTokensNat (24 * S.p) (24 * S.p - 2 + 2)).comp
        ((primrec_fillPadCodes (24 * S.p)).comp
          (Primrec.nat_sub.comp (primrec_buildS S) (Primrec.const 1))
          primrec_bitsToCodes))
  · simp only [hstart, ↓reduceIte]
    cases hspec : colSpec S j with
    | none =>
      exact primrec_list_replicate (primrec_buildS S) (Primrec.const false)
    | some p =>
      rcases p with ⟨r, baseCodes⟩
      exact Primrec.list_take.comp (primrec_buildS S)
        (Primrec.list_drop.comp (Primrec.const 1)
          ((primrec_encodeTokensNat (24 * S.p) j.val).comp
            ((primrec_fillPadCodes (24 * S.p)).comp
              (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_buildS S) (Primrec.const 1))
                (Primrec.const r))
              (Primrec.const baseCodes))))

theorem buildP_primrec (S : CyclicTagSource) : Primrec (buildP S) := by
  unfold buildP
  dsimp only
  have hcols : Primrec (fun w0 : List Bool => List.ofFn (fun j : Fin (24 * S.p) => colFn S j w0)) :=
    Primrec.list_ofFn (primrec_colFn S)
  have hrange : Primrec (fun w0 : List Bool => List.range (buildS S w0 * (24 * S.p))) :=
    Primrec.list_range.comp (Primrec.nat_mul.comp (primrec_buildS S) (Primrec.const _))
  refine Primrec.list_map hrange ?_
  have hcol : Primrec (fun p : List Bool × ℕ =>
      ((List.ofFn (fun j : Fin (24 * S.p) => colFn S j p.1))[p.2 % (24 * S.p)]?).getD []) :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (hcols.comp Primrec.fst)
        (Primrec.nat_mod.comp Primrec.snd (Primrec.const _)))
      (Primrec.const [])
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp hcol (Primrec.nat_div.comp Primrec.snd (Primrec.const _)))
    (Primrec.const false)

/-! ### Guard property proof -/

private lemma foldl_appendTok_guard {d : ℕ} (hd : 48 ≤ d) (guardShift : ℕ) :
    ∀ (codes : List ℕ) (acc : List Bool),
      (∀ t (ht : t < acc.length), acc[t] = true → (t + guardShift) % (d - 1) ≠ 0) →
      ∀ t (ht : t < (codes.foldl (appendTok d guardShift) acc).length),
        (codes.foldl (appendTok d guardShift) acc)[t] = true →
        (t + guardShift) % (d - 1) ≠ 0
  | [], acc, hacc, t, ht, htrue => hacc t ht htrue
  | c :: rest, acc, hacc, t, ht, htrue => by
    simp only [List.foldl_cons] at ht htrue ⊢
    refine foldl_appendTok_guard hd guardShift rest (appendTok d guardShift acc c) ?_ t ht htrue
    intro idx hidx hidx_true
    unfold appendTok at hidx hidx_true
    dsimp only at hidx hidx_true
    set delta := codeDelta c
    set D := codeD d c
    set t0 := acc.length + d + delta
    set e := if (t0 + guardShift) % (d - 1) = 0 then 2 else 0
    set lam := d + delta + e
    have hD : 3 * d ≤ D := codeD_ge d c
    have hdelta : delta ≤ 14 := codeDelta_le c
    have he_le : e ≤ 2 := by dsimp only [e]; split_ifs <;> omega
    have hlam_le : lam ≤ D := by omega
    by_cases h1 : idx < acc.length
    · have hget : (acc ++ List.replicate lam false ++ [true] ++ List.replicate (D - lam) false)[idx]'hidx =
          acc[idx]'h1 := by
        simp [List.getElem_append_left, h1]
      rw [hget] at hidx_true
      exact hacc idx h1 hidx_true
    · by_cases h2 : idx < acc.length + lam
      · have hget : (acc ++ List.replicate lam false ++ [true] ++ List.replicate (D - lam) false)[idx]'hidx =
            false := by
          have hlt1 : idx < (acc ++ List.replicate lam false).length := by simp; omega
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_left hlt1]
          rw [List.getElem_append_right (by omega)]
          simp
        rw [hget] at hidx_true
        cases hidx_true
      · by_cases h3 : idx = acc.length + lam
        · subst h3
          dsimp only [lam, e]
          by_cases hzero : (t0 + guardShift) % (d - 1) = 0
          · simp only [hzero, ↓reduceIte]
            have heq : acc.length + (d + delta + 2) + guardShift = (t0 + guardShift) + 2 := by
              dsimp only [t0]; omega
            rw [heq, Nat.add_mod, hzero, Nat.zero_add]
            have h2lt : 2 < d - 1 := by omega
            rw [Nat.mod_mod, Nat.mod_eq_of_lt h2lt]
            omega
          · simp only [hzero, ↓reduceIte]
            have heq : acc.length + (d + delta + 0) + guardShift = t0 + guardShift := by
              dsimp only [t0]; omega
            rw [heq]
            exact hzero
        · have hget : (acc ++ List.replicate lam false ++ [true] ++ List.replicate (D - lam) false)[idx]'hidx =
              false := by
            have hge : (acc ++ List.replicate lam false ++ [true]).length ≤ idx := by
              simp; omega
            rw [List.getElem_append_right hge]
            simp
          rw [hget] at hidx_true
          cases hidx_true

private lemma encodeTokensNat_guard {d : ℕ} (hd : 48 ≤ d) (guardShift : ℕ) (codes : List ℕ)
    {t : ℕ} (ht : t < (encodeTokensNat d guardShift codes).length)
    (htrue : (encodeTokensNat d guardShift codes)[t] = true) :
    (t + guardShift) % (d - 1) ≠ 0 := by
  exact foldl_appendTok_guard hd guardShift codes [] (fun _ h => by simp at h) t ht htrue

theorem buildP_guarded (S : CyclicTagSource) (w0 : List Bool) (hw : w0 ≠ []) :
    GuardedTagProp (24 * S.p) (buildP S w0) := by
  have _ := hw
  have hd : 48 ≤ 24 * S.p := d_ge_48 S
  have hs_ge : 2 * (24 * S.p) + 3 ≤ buildS S w0 := buildS_ge_2d_add_3 S w0
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · -- hlen
    rw [buildP_length]
    unfold buildS
    dsimp only
    set k := 24 * S.p - 1
    set m := (max (2 * (24 * S.p) + 3)
        (2 * (3 * (24 * S.p) + 1) +
            max (maxAlphaLen S) (max 1 w0.length) * (3 * (24 * S.p) + 25) +
          3 * (24 * S.p) * (4 * (24 * S.p) + 1) + 1)) / k + 1
    have hm1 : 1 ≤ m := Nat.le_add_left 1 _
    refine ⟨m * (24 * S.p) + 1, by nlinarith, ?_⟩
    zify
    have hdkz : (24 * S.p : ℤ) = (k : ℤ) + 1 := by omega
    rw [hdkz]
    ring
  · -- hlast
    have hlen := buildP_length S w0
    have hmul : 1 ≤ buildS S w0 * (24 * S.p) := by nlinarith
    have hidx : (buildP S w0).length - 1 = (buildS S w0 - 1) * (24 * S.p) + (24 * S.p - 1) := by
      rw [hlen]
      have : 1 ≤ buildS S w0 := by omega
      zify [this, show 1 ≤ 24 * S.p by omega, hmul]
      ring
    have hlt : (buildP S w0).length - 1 < (buildP S w0).length := by rw [hlen]; omega
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    have hρ : buildS S w0 - 1 < buildS S w0 := by omega
    have hj : 24 * S.p - 1 < 24 * S.p := by omega
    have hget := buildP_getElem S w0 hρ hj
    have heq : (buildP S w0)[(buildP S w0).length - 1]'hlt =
        (buildP S w0)[(buildS S w0 - 1) * (24 * S.p) + (24 * S.p - 1)]'(by rw [← hidx]; exact hlt) := by
      congr 1
    rw [heq, hget]
    have hrem : (24 * S.p - 1) % 24 = 23 := by omega
    have hne : 24 * S.p - 1 ≠ 24 * S.p - 2 := by omega
    have hspec : colSpec S ⟨24 * S.p - 1, hj⟩ = none := by
      unfold colSpec
      dsimp only
      rw [hrem]
      norm_num
    simp only [colFn, hne, ↓reduceIte, hspec]
    simp
  · -- hfirst
    have hmul : 24 * S.p ≤ buildS S w0 * (24 * S.p) := by nlinarith
    have hlt : 24 * S.p - 2 < (buildP S w0).length := by rw [buildP_length]; omega
    rw [List.getElem?_eq_getElem hlt]
    congr 1
    have hρ : 0 < buildS S w0 := by omega
    have hj : 24 * S.p - 2 < 24 * S.p := by omega
    have hget := buildP_getElem S w0 hρ hj
    have heq : (buildP S w0)[24 * S.p - 2]'hlt =
        (buildP S w0)[0 * (24 * S.p) + (24 * S.p - 2)]'(by simpa using hlt) := by
      congr 1
      omega
    rw [heq, hget]
    simp [colFn]
  · -- hrest
    intro m hm2 hm_lt
    have hlen := buildP_length S w0
    have hpos_lt : m * (24 * S.p - 1) - 1 < (buildP S w0).length := by omega
    rw [List.getElem?_eq_getElem hpos_lt]
    congr 1
    set pos := m * (24 * S.p - 1) - 1
    set ρ := pos / (24 * S.p)
    set j := pos % (24 * S.p)
    have hj : j < 24 * S.p := Nat.mod_lt pos (by omega)
    have hpos_eq : ρ * (24 * S.p) + j = pos := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod pos (24 * S.p)
    have hρ_lt : ρ < buildS S w0 := by
      rw [hlen] at hpos_lt
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 24 * S.p)).mpr hpos_lt
    have hρ_ge : 1 ≤ ρ := by
      have : 24 * S.p ≤ pos := by
        dsimp only [pos]
        have : 2 * (24 * S.p - 1) ≤ m * (24 * S.p - 1) := Nat.mul_le_mul_right _ hm2
        omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 24 * S.p)).mpr (by simpa using this)
    have hcong : (ρ + j + 1) % (24 * S.p - 1) = 0 := by
      have h1 : pos + 1 = m * (24 * S.p - 1) := by
        dsimp only [pos]
        have hpos1 : 1 ≤ m * (24 * S.p - 1) := Nat.mul_pos (by omega) (by omega)
        omega
      have h2 : pos + 1 = ρ * (24 * S.p - 1) + (ρ + j + 1) := by
        have : ρ * (24 * S.p) = ρ * (24 * S.p - 1) + ρ := by
          zify [show 1 ≤ 24 * S.p by omega]
          ring
        omega
      have h3 : (ρ * (24 * S.p - 1) + (ρ + j + 1)) % (24 * S.p - 1) = 0 := by
        rw [← h2, h1, Nat.mul_mod_left]
      rwa [Nat.mul_add_mod_self_right] at h3
    have hget := buildP_getElem S w0 hρ_lt hj
    have heq : (buildP S w0)[pos]'hpos_lt =
        (buildP S w0)[ρ * (24 * S.p) + j]'(by rw [hpos_eq]; exact hpos_lt) := by
      congr 1
      exact hpos_eq.symm
    rw [heq, hget]
    by_contra hne_false
    have htrue : (colFn S ⟨j, hj⟩ w0)[ρ]'(by rw [colFn_length]; exact hρ_lt) = true := by
      cases hval : (colFn S ⟨j, hj⟩ w0)[ρ]'(by rw [colFn_length]; exact hρ_lt)
      · exact (hne_false hval).elim
      · rfl
    unfold colFn at htrue
    dsimp only at htrue
    by_cases hstart : j = 24 * S.p - 2
    · simp only [hstart, ↓reduceIte] at htrue
      obtain ⟨ρ', hρ'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ρ ≠ 0)
      have hlen_enc : (encodeTokensNat (24 * S.p) (24 * S.p - 2 + 2)
          (fillPadCodes (24 * S.p) (buildS S w0 - 1) (bitsToCodes w0))).length = buildS S w0 - 1 := by
        rw [encodeTokensNat_length hd, codesTokLen_fillPadCodes hd]
        rw [codesTokLen_bitsToCodes]
        have hs2 := buildS_sub_one_ge S w0
        have hle : w0.length ≤ max (maxAlphaLen S) (max 1 w0.length) :=
          le_trans (le_max_right 1 w0.length) (le_max_right _ _)
        nlinarith
      have htrue' : (encodeTokensNat (24 * S.p) (24 * S.p - 2 + 2)
          (fillPadCodes (24 * S.p) (buildS S w0 - 1) (bitsToCodes w0)))[ρ']'(by omega) = true := by
        simp only [hρ', List.getElem_cons_succ] at htrue
        exact htrue
      have hguard := encodeTokensNat_guard hd (24 * S.p - 2 + 2) _ (by omega) htrue'
      have heq2 : ρ' + (24 * S.p - 2 + 2) = ρ + j + 1 := by omega
      rw [heq2] at hguard
      exact hguard hcong
    · simp only [hstart, ↓reduceIte] at htrue
      cases hspec : colSpec S ⟨j, hj⟩ with
      | none =>
        simp only [hspec] at htrue
        simp at htrue
      | some p =>
        rcases p with ⟨r, baseCodes⟩
        simp only [hspec] at htrue
        simp only [List.getElem_take, List.getElem_drop] at htrue
        have ⟨_, hbd⟩ := colSpec_bounds S ⟨j, hj⟩ w0 hspec
        have hlen_enc : (encodeTokensNat (24 * S.p) j
            (fillPadCodes (24 * S.p) (buildS S w0 + 1 + r) baseCodes)).length =
            buildS S w0 + 1 + r := by
          rw [encodeTokensNat_length hd, codesTokLen_fillPadCodes hd baseCodes hbd]
        have hguard := encodeTokensNat_guard hd j _ (by omega) htrue
        have heq2 : 1 + ρ + j = ρ + j + 1 := by omega
        rw [heq2] at hguard
        exact hguard hcong

/-! ### Morphism, tag step, and traversal lemmas -/

def phi (P v : List Bool) : List Bool :=
  v.flatMap (fun b => if b then P else [false])

def sampleWord (d : ℕ) (X : List Bool) (z m : ℕ) : List Bool :=
  (List.range m).map (fun t => X[z + t * d]?.getD false)

def blockWord (d : ℕ) (P : List Bool) (tk : TokKind) (var : Bool) : List Bool :=
  phi P (tokWord d tk var)

def blocksWord (d : ℕ) (P : List Bool) (B : List (TokKind × Bool)) : List Bool :=
  B.flatMap (fun b => blockWord d P b.1 b.2)

def IsOrdinary (B : List (TokKind × Bool)) : Prop :=
  ∀ b ∈ B, b.1 ≠ .halt

def decodeBits : List (TokKind × Bool) → List Bool
  | [] => []
  | (.bit0, _) :: rest => false :: decodeBits rest
  | (.bit1, _) :: rest => true :: decodeBits rest
  | _ :: rest => decodeBits rest

def zOf (p : ℕ) (i : Fin p) : ℕ :=
  24 * p - 2 - 24 * i.val

private lemma phi_nil (P : List Bool) : phi P [] = [] := rfl

private lemma phi_cons (P : List Bool) (b : Bool) (v : List Bool) :
    phi P (b :: v) = (if b then P else [false]) ++ phi P v := rfl

private lemma phi_append (P u v : List Bool) :
    phi P (u ++ v) = phi P u ++ phi P v := by
  simp [phi, List.flatMap_append]

private lemma phi_replicate_false (P : List Bool) :
    ∀ m, phi P (List.replicate m false) = List.replicate m false
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ, phi_cons, phi_replicate_false P m]
    simp

private lemma length_le_phi_length {P : List Bool} (hP : 0 < P.length) :
    ∀ v : List Bool, v.length ≤ (phi P v).length
  | [] => by simp [phi]
  | b :: v => by
    rw [phi_cons, List.length_append, List.length_cons]
    have ih := length_le_phi_length hP v
    cases b <;> simp <;> omega

private lemma tagStepN_add (d : ℕ) (P : List Bool) :
    ∀ (a b : ℕ) (W : List Bool),
      tagStepN d P (a + b) W = (tagStepN d P a W).bind (tagStepN d P b)
  | a, 0, W => by
    simp only [Nat.add_zero]
    cases tagStepN d P a W <;> rfl
  | a, b + 1, W => by
    rw [← Nat.add_assoc]
    simp only [tagStepN]
    rw [tagStepN_add d P a b W]
    cases tagStepN d P a W <;> rfl

private lemma tagStepN_none_of_lt {d : ℕ} {P W W' : List Bool} {t : ℕ}
    (ht : tagStepN d P t W = some W') (hlt : W'.length < d) :
    ∀ k, tagStepN d P (t + 1 + k) W = none
  | 0 => by
    simp only [tagStepN, ht, Option.bind_some, tagStep, hlt, ↓reduceIte]
  | k + 1 => by
    have hprev := tagStepN_none_of_lt ht hlt k
    have heq : t + 1 + (k + 1) = (t + 1 + k) + 1 := by omega
    rw [heq, tagStepN, hprev]
    rfl

private lemma tagHalts_of_stepN {d : ℕ} {P W0 W1 : List Bool} {m : ℕ}
    (h : tagStepN d P m W0 = some W1) :
    TagHalts d P W0 ↔ TagHalts d P W1 := by
  constructor
  · rintro ⟨t, W', ht, hlt⟩
    by_cases htm : t < m
    · have hnone := tagStepN_none_of_lt ht hlt (m - t - 1)
      have heq : t + 1 + (m - t - 1) = m := by omega
      rw [heq, h] at hnone
      cases hnone
    · refine ⟨t - m, W', ?_, hlt⟩
      have heq : m + (t - m) = t := by omega
      rw [← heq, tagStepN_add, h, Option.bind_some] at ht
      exact ht
  · rintro ⟨t, W', ht, hlt⟩
    refine ⟨m + t, W', ?_, hlt⟩
    rw [tagStepN_add, h, Option.bind_some]
    exact ht

private lemma not_tagHalts_of_unbounded {d : ℕ} {P W0 : List Bool}
    (h : ∀ N, ∃ t W', N ≤ t ∧ tagStepN d P t W0 = some W') :
    ¬ TagHalts d P W0 := by
  rintro ⟨t0, W0', ht0, hlt⟩
  obtain ⟨t, W', hge, ht⟩ := h (t0 + 1)
  have hnone := tagStepN_none_of_lt ht0 hlt (t - (t0 + 1))
  have heq : t0 + 1 + (t - (t0 + 1)) = t := by omega
  rw [heq, ht] at hnone
  cases hnone

private lemma tagHalts_replicate_false {d : ℕ} (hd : 2 ≤ d) (P : List Bool) :
    ∀ M : ℕ, TagHalts d P (List.replicate M false) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hlt : M < d
    · exact ⟨0, List.replicate M false, rfl, by simp [hlt]⟩
    · have hM_pos : 1 ≤ M := by omega
      have hstep : tagStepN d P 1 (List.replicate M false) =
          some (List.replicate (M - d + 1) false) := by
        simp only [tagStepN, Option.bind_some, tagStep, List.length_replicate]
        have hnot : ¬ M < d := hlt
        simp only [hnot, ↓reduceIte]
        congr 1
        obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
        rw [List.replicate_succ]
        have hdrop : (false :: List.replicate M' false).drop d = List.replicate (M' + 1 - d) false := by
          rw [← List.replicate_succ, List.drop_replicate]
        rw [hdrop]
        have h1 : [false] = List.replicate 1 false := rfl
        rw [h1, ← List.replicate_add]
      rw [tagHalts_of_stepN hstep]
      exact ih (M - d + 1) (by omega)

private lemma sampleWord_length (d : ℕ) (X : List Bool) (z m : ℕ) :
    (sampleWord d X z m).length = m := by
  simp [sampleWord]

private lemma sampleWord_getElem (d : ℕ) (X : List Bool) (z m t : ℕ)
    (ht : t < m) (hX : z + t * d < X.length) :
    (sampleWord d X z m)[t]'(by rw [sampleWord_length]; exact ht) = X[z + t * d]'hX := by
  simp [sampleWord, List.getElem?_eq_getElem hX]

private lemma traverse_intermediate {d : ℕ} {P X V : List Bool} {z m z' : ℕ}
    (hP : 0 < P.length) (hsum : z + m * d = X.length + z') (hz' : z' < d) (hm : 0 < m) :
    ∀ j, j ≤ m - 1 →
      tagStepN d P j (X.drop z ++ V) =
        some (X.drop (z + j * d) ++ V ++ phi P ((sampleWord d X z m).take j))
  | 0, _ => by simp [tagStepN, phi]
  | j + 1, hj => by
    have ih := traverse_intermediate (V := V) hP hsum hz' hm j (by omega)
    simp only [tagStepN, ih, Option.bind_some]
    have hjd : (j + 1) * d = j * d + d := by ring
    have hpos_lt : z + j * d < X.length := by
      have : (j + 1) * d ≤ (m - 1) * d := Nat.mul_le_mul_right d hj
      have : (m - 1) * d + d = m * d := by
        zify [show 1 ≤ m by omega]
        ring
      omega
    have hdrop_len : d ≤ (X.drop (z + j * d)).length := by
      rw [List.length_drop]
      have : (j + 1) * d ≤ (m - 1) * d := Nat.mul_le_mul_right d hj
      have : (m - 1) * d + d = m * d := by
        zify [show 1 ≤ m by omega]
        ring
      omega
    have hW_len : ¬ (X.drop (z + j * d) ++ V ++ phi P ((sampleWord d X z m).take j)).length < d := by
      simp only [List.length_append]
      omega
    unfold tagStep
    simp only [hW_len, ↓reduceIte]
    congr 1
    have hdrop_eq : (X.drop (z + j * d) ++ V ++ phi P ((sampleWord d X z m).take j)).drop d =
        X.drop (z + (j + 1) * d) ++ V ++ phi P ((sampleWord d X z m).take j) := by
      rw [List.append_assoc, List.drop_append_of_le_length hdrop_len, List.drop_drop,
        List.append_assoc]
      congr 2
      ring
    rw [hdrop_eq]
    have hhead : X.drop (z + j * d) = X[z + j * d]'hpos_lt :: X.drop (z + j * d + 1) :=
      List.drop_eq_getElem_cons hpos_lt
    rw [hhead, List.cons_append, List.cons_append]
    have hjt : j < (sampleWord d X z m).length := by rw [sampleWord_length]; omega
    have htake : (sampleWord d X z m).take (j + 1) =
        (sampleWord d X z m).take j ++ [X[z + j * d]'hpos_lt] := by
      rw [List.take_succ_eq_append_getElem hjt]
      congr 2
      exact sampleWord_getElem d X z m j (by omega) hpos_lt
    rw [htake, phi_append]
    simp only [List.append_assoc]
    congr 3
    cases X[z + j * d]'hpos_lt <;> simp [phi]

private lemma traverse_block {d : ℕ} {P X V : List Bool} {z m z' : ℕ}
    (hP : 0 < P.length) (hsum : z + m * d = X.length + z') (hz' : z' < d)
    (hm : 0 < m) (hz'le : z' ≤ m - 1) :
    tagStepN d P m (X.drop z ++ V) = some ((V ++ phi P (sampleWord d X z m)).drop z') := by
  have hm_eq : m = (m - 1) + 1 := by omega
  rw [hm_eq, tagStepN, traverse_intermediate hP hsum hz' hm (m - 1) le_rfl, Option.bind_some]
  set A := X.drop (z + (m - 1) * d)
  set B := V ++ phi P ((sampleWord d X z m).take (m - 1))
  have hmd : (m - 1) * d + d = m * d := by
    zify [show 1 ≤ m by omega]
    ring
  have hpos_lt : z + (m - 1) * d < X.length := by omega
  have hA_len : A.length = d - z' := by
    dsimp only [A]
    rw [List.length_drop]
    omega
  have hB_len : z' ≤ B.length := by
    dsimp only [B]
    rw [List.length_append]
    have hphi := length_le_phi_length hP ((sampleWord d X z m).take (m - 1))
    rw [List.length_take, sampleWord_length] at hphi
    omega
  have hW_len : ¬ (A ++ B).length < d := by
    rw [List.length_append, hA_len]
    omega
  have hW_eq :
      X.drop (z + (m - 1) * d) ++ V ++ phi P ((sampleWord d X z m).take (m - 1)) = A ++ B :=
    List.append_assoc _ _ _
  rw [hW_eq]
  unfold tagStep
  simp only [hW_len, ↓reduceIte]
  congr 1
  have hdrop : (A ++ B).drop d = B.drop z' := by
    rw [List.drop_append]
    have hAdrop : A.drop d = [] := List.drop_eq_nil_of_le (by omega)
    rw [hAdrop, List.nil_append, hA_len]
    congr 1
    omega
  rw [hdrop]
  have hhead : A = X[z + (m - 1) * d]'hpos_lt :: X.drop (z + (m - 1) * d + 1) :=
    List.drop_eq_getElem_cons hpos_lt
  rw [hhead, List.cons_append]
  have hdrop_app : B.drop z' ++ phi P [X[z + (m - 1) * d]'hpos_lt] =
      (B ++ phi P [X[z + (m - 1) * d]'hpos_lt]).drop z' := by
    rw [List.drop_append_of_le_length hB_len]
  have hgoal_rhs : (B ++ phi P [X[z + (m - 1) * d]'hpos_lt]).drop z' =
      (V ++ phi P (sampleWord d X z (m - 1 + 1))).drop z' := by
    congr 1
    dsimp only [B]
    rw [List.append_assoc, ← phi_append]
    congr 1
    have hlast : (sampleWord d X z m).take (m - 1) ++ [X[z + (m - 1) * d]'hpos_lt] =
        (sampleWord d X z m).take m := by
      have hlt : m - 1 < (sampleWord d X z m).length := by rw [sampleWord_length]; omega
      have h1 := List.take_succ_eq_append_getElem hlt
      have h2 : m - 1 + 1 = m := by omega
      rw [h2] at h1
      rw [h1]
      congr 2
      exact (sampleWord_getElem d X z m (m - 1) (by omega) hpos_lt).symm
    rw [hlast, List.take_of_length_le (by rw [sampleWord_length]), ← hm_eq]
  rw [← hgoal_rhs, ← hdrop_app]
  congr 1
  cases X[z + (m - 1) * d]'hpos_lt <;> simp [phi]

/-! ### Block and variant structure lemmas -/

private lemma blockWord_eq (d : ℕ) (P : List Bool) (tk : TokKind) (var : Bool) :
    blockWord d P tk var =
      List.replicate (tokLam d tk var) false ++ P ++
        List.replicate (tokD d tk - tokLam d tk var) false := by
  unfold blockWord tokWord
  rw [phi_append, phi_append, phi_replicate_false, phi_replicate_false]
  simp [phi]

private lemma blockWord_getElem_left {d : ℕ} {P : List Bool} {tk : TokKind} {var : Bool}
    {pos : ℕ} (hpos : pos < (blockWord d P tk var).length) (h1 : pos < tokLam d tk var) :
    (blockWord d P tk var)[pos]'hpos = false := by
  have heq := blockWord_eq d P tk var
  simp only [heq]
  have hlt1 : pos < (List.replicate (tokLam d tk var) false ++ P).length := by simp; omega
  rw [List.getElem_append_left hlt1, List.getElem_append_left (by simp; omega)]
  simp

private lemma blockWord_getElem_mid {d : ℕ} {P : List Bool} {tk : TokKind} {var : Bool}
    {pos : ℕ} (hpos : pos < (blockWord d P tk var).length)
    (h1 : tokLam d tk var ≤ pos) (h2 : pos < tokLam d tk var + P.length) :
    (blockWord d P tk var)[pos]'hpos = P[pos - tokLam d tk var]'(by omega) := by
  have heq := blockWord_eq d P tk var
  simp only [heq]
  have hlt1 : pos < (List.replicate (tokLam d tk var) false ++ P).length := by simp; omega
  rw [List.getElem_append_left hlt1, List.getElem_append_right (by simp; omega)]
  simp only [List.length_replicate]

private lemma blockWord_getElem_right {d : ℕ} {P : List Bool} {tk : TokKind} {var : Bool}
    {pos : ℕ} (hpos : pos < (blockWord d P tk var).length)
    (h1 : tokLam d tk var + P.length ≤ pos) :
    (blockWord d P tk var)[pos]'hpos = false := by
  have heq := blockWord_eq d P tk var
  simp only [heq]
  have hge : (List.replicate (tokLam d tk var) false ++ P).length ≤ pos := by simp; omega
  rw [List.getElem_append_right hge]
  simp

private lemma blockWord_length {d : ℕ} (hd : 48 ≤ d) (P : List Bool) (tk : TokKind) (var : Bool) :
    (blockWord d P tk var).length = P.length + tokD d tk := by
  have h := tokLam_le_tokD hd tk var
  rw [blockWord_eq]
  simp only [List.length_append, List.length_replicate]
  omega

private lemma phi_tokensWord (d : ℕ) (P : List Bool) :
    ∀ B : List (TokKind × Bool), phi P (tokensWord d B) = blocksWord d P B
  | [] => rfl
  | b :: rest => by
    simp only [tokensWord, blocksWord, List.flatMap_cons, phi_append]
    rw [← tokensWord, phi_tokensWord d P rest]
    rfl

private lemma blocksWord_append (d : ℕ) (P : List Bool) (B1 B2 : List (TokKind × Bool)) :
    blocksWord d P (B1 ++ B2) = blocksWord d P B1 ++ blocksWord d P B2 := by
  simp [blocksWord, List.flatMap_append]

private lemma decodeBits_append (B1 B2 : List (TokKind × Bool)) :
    decodeBits (B1 ++ B2) = decodeBits B1 ++ decodeBits B2 := by
  induction B1 with
  | nil => rfl
  | cons b rest ih =>
    rcases b with ⟨tk, var⟩
    cases tk <;> simp [decodeBits, ih]

private lemma chooseVariants_append (d guardShift : ℕ) :
    ∀ (a b : List ℕ) (pos : ℕ),
      chooseVariants d guardShift pos (a ++ b) =
        chooseVariants d guardShift pos a ++
          chooseVariants d guardShift (pos + codesTokLen d a) b
  | [], b, pos => by simp [chooseVariants, codesTokLen]
  | c :: rest, b, pos => by
    simp only [List.cons_append, chooseVariants, List.cons.injEq, true_and]
    rw [chooseVariants_append d guardShift rest b (pos + codeD d c + 1)]
    congr 2
    have h1 : codesTokLen d (c :: rest) = codeD d c + 1 + codesTokLen d rest := by
      have hc : c :: rest = [c] ++ rest := rfl
      rw [hc, codesTokLen_append]
      simp [codesTokLen]
    omega

private lemma isOrdinary_append {B1 B2 : List (TokKind × Bool)} :
    IsOrdinary (B1 ++ B2) ↔ IsOrdinary B1 ∧ IsOrdinary B2 := by
  simp [IsOrdinary, or_imp, forall_and]

private lemma isOrdinary_chooseVariants {d guardShift : ℕ} :
    ∀ (codes : List ℕ) (pos : ℕ),
      (∀ c ∈ codes, c < 4) → IsOrdinary (chooseVariants d guardShift pos codes)
  | [], _, _ => by intro b hb; cases hb
  | c :: rest, pos, hc => by
    intro b hb
    simp only [chooseVariants, List.mem_cons] at hb
    rcases hb with rfl | hmem
    · have hc4 : c < 4 := hc c (List.mem_cons_self ..)
      match c with
      | 0 => simp [codeToTok]
      | 1 => simp [codeToTok]
      | 2 => simp [codeToTok]
      | 3 => simp [codeToTok]
      | c + 4 => omega
    · exact isOrdinary_chooseVariants rest (pos + codeD d c + 1)
        (fun x hx => hc x (List.mem_cons_of_mem c hx)) b hmem

private lemma decodeBits_chooseVariants_pad1 (d guardShift : ℕ) :
    ∀ (n pos : ℕ), decodeBits (chooseVariants d guardShift pos (List.replicate n tkPad1)) = []
  | 0, _ => rfl
  | n + 1, pos => by
    rw [List.replicate_succ]
    simp only [chooseVariants, tkPad1, codeToTok, decodeBits]
    exact decodeBits_chooseVariants_pad1 d guardShift n _

private lemma decodeBits_chooseVariants_pad2 (d guardShift : ℕ) :
    ∀ (n pos : ℕ), decodeBits (chooseVariants d guardShift pos (List.replicate n tkPad2)) = []
  | 0, _ => rfl
  | n + 1, pos => by
    rw [List.replicate_succ]
    simp only [chooseVariants, tkPad2, codeToTok, decodeBits]
    exact decodeBits_chooseVariants_pad2 d guardShift n _

private lemma decodeBits_chooseVariants_bits (d guardShift : ℕ) :
    ∀ (bits : List Bool) (pos : ℕ),
      decodeBits (chooseVariants d guardShift pos (bitsToCodes bits)) = bits
  | [], _ => rfl
  | b :: rest, pos => by
    cases b
    · simp only [bitsToCodes, List.map_cons, Bool.false_eq_true, ↓reduceIte, chooseVariants,
        tkBit0, codeToTok, decodeBits]
      congr 1
      exact decodeBits_chooseVariants_bits d guardShift rest _
    · simp only [bitsToCodes, List.map_cons, ↓reduceIte, chooseVariants,
        tkBit1, codeToTok, decodeBits]
      congr 1
      exact decodeBits_chooseVariants_bits d guardShift rest _

private lemma bitsToCodes_lt_4 (bits : List Bool) :
    ∀ c ∈ bitsToCodes bits, c < 4 := by
  intro c hc
  simp only [bitsToCodes, List.mem_map] at hc
  rcases hc with ⟨b, _, rfl⟩
  cases b <;> simp [tkBit0, tkBit1]

private lemma fillPadCodes_ordinary_decode {d guardShift target : ℕ} (baseCodes : List ℕ)
    (hord : ∀ c ∈ baseCodes, c < 4) :
    let B := chooseVariants d guardShift 0 (fillPadCodes d target baseCodes)
    B ≠ [] ∧ IsOrdinary B ∧
      decodeBits B = decodeBits (chooseVariants d guardShift (3 * d + 1) baseCodes) := by
  dsimp only
  unfold fillPadCodes
  dsimp only
  set L1 := 3 * d + 1
  set L2 := 4 * d + 1
  set F := target - (2 * L1 + codesTokLen d baseCodes)
  set v := (F * (3 * d - 2)) % L1
  set u := (F - v * L2) / L1
  refine ⟨?_, ?_, ?_⟩
  · simp [chooseVariants]
  · apply isOrdinary_chooseVariants
    intro c hc
    simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hc
    rcases hc with (((rfl | hbase) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl
    · simp [tkPad1]
    · exact hord c hbase
    · simp [tkPad1]
    · simp [tkPad2]
    · simp [tkPad1]
  · rw [chooseVariants_append, chooseVariants_append, chooseVariants_append, chooseVariants_append]
    rw [decodeBits_append, decodeBits_append, decodeBits_append, decodeBits_append]
    have h1 : decodeBits (chooseVariants d guardShift 0 [tkPad1]) = [] := by
      simp [chooseVariants, tkPad1, codeToTok, decodeBits]
    have h2 : codesTokLen d [tkPad1] = 3 * d + 1 := by simp [codesTokLen, tkPad1, codeD]
    have h5 : ∀ p, decodeBits (chooseVariants d guardShift p [tkPad1]) = [] := fun p => by
      simp [chooseVariants, tkPad1, codeToTok, decodeBits]
    rw [h1, h2, decodeBits_chooseVariants_pad1, decodeBits_chooseVariants_pad2, h5]
    simp [L1]

private lemma fillPadCodes_halt_decomp {d guardShift target : ℕ} :
    ∃ B_pre varH B_post,
      chooseVariants d guardShift 0 (fillPadCodes d target [tkHalt]) =
        B_pre ++ [(.halt, varH)] ++ B_post ∧
      IsOrdinary B_pre ∧ IsOrdinary B_post ∧
      decodeBits B_pre = [] ∧ decodeBits B_post = [] := by
  unfold fillPadCodes
  dsimp only
  set L1 := 3 * d + 1
  set L2 := 4 * d + 1
  set F := target - (2 * L1 + codesTokLen d [tkHalt])
  set v := (F * (3 * d - 2)) % L1
  set u := (F - v * L2) / L1
  rw [chooseVariants_append, chooseVariants_append, chooseVariants_append, chooseVariants_append]
  set B_pre := chooseVariants d guardShift 0 [tkPad1]
  set p1 := 0 + codesTokLen d [tkPad1]
  set varH := decide ((p1 + d + codeDelta tkHalt + guardShift) % (d - 1) = 0)
  set B_post :=
    chooseVariants d guardShift (0 + codesTokLen d ([tkPad1] ++ [tkHalt]))
        (List.replicate u tkPad1) ++
      chooseVariants d guardShift
        (0 + codesTokLen d ([tkPad1] ++ [tkHalt] ++ List.replicate u tkPad1))
        (List.replicate v tkPad2) ++
      chooseVariants d guardShift
        (0 + codesTokLen d ([tkPad1] ++ [tkHalt] ++ List.replicate u tkPad1 ++ List.replicate v tkPad2))
        [tkPad1]
  refine ⟨B_pre, varH, B_post, ?_, ?_, ?_, ?_, ?_⟩
  · have hmid : chooseVariants d guardShift p1 [tkHalt] = [(.halt, varH)] := by
      simp [chooseVariants, tkHalt, codeToTok, varH]
    rw [hmid]
    simp [B_post, List.append_assoc]
  · apply isOrdinary_chooseVariants
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    simp [tkPad1]
  · dsimp only [B_post]
    rw [isOrdinary_append, isOrdinary_append]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply isOrdinary_chooseVariants
      intro c hc
      simp only [List.mem_replicate] at hc
      rw [hc.2]
      simp [tkPad1]
    · apply isOrdinary_chooseVariants
      intro c hc
      simp only [List.mem_replicate] at hc
      rw [hc.2]
      simp [tkPad2]
    · apply isOrdinary_chooseVariants
      intro c hc
      simp only [List.mem_singleton] at hc
      rw [hc]
      simp [tkPad1]
  · simp [B_pre, chooseVariants, tkPad1, codeToTok, decodeBits]
  · dsimp only [B_post]
    rw [decodeBits_append, decodeBits_append]
    rw [decodeBits_chooseVariants_pad1, decodeBits_chooseVariants_pad2]
    simp [chooseVariants, tkPad1, codeToTok, decodeBits]

private lemma encodeTokensNat_fillPadCodes_head_false {d guardShift target : ℕ} (hd : 48 ≤ d)
    (baseCodes : List ℕ)
    (ht : 0 < (encodeTokensNat d guardShift (fillPadCodes d target baseCodes)).length) :
    (encodeTokensNat d guardShift (fillPadCodes d target baseCodes))[0]'ht = false := by
  have heq := encodeTokensNat_eq_tokensWord hd guardShift (fillPadCodes d target baseCodes)
  simp only [heq]
  unfold fillPadCodes
  dsimp only
  simp only [List.cons_append, List.nil_append, chooseVariants, tokensWord, List.flatMap_cons]
  unfold tokWord
  dsimp only
  have hlam : 1 ≤ tokLam d (codeToTok tkPad1)
      (decide ((0 + d + codeDelta tkPad1 + guardShift) % (d - 1) = 0)) := by
    unfold tokLam
    omega
  set lam := tokLam d (codeToTok tkPad1)
      (decide ((0 + d + codeDelta tkPad1 + guardShift) % (d - 1) = 0))
  have hlt1 : 0 < (List.replicate lam false ++ [true]).length := by simp
  have hlt2 : 0 < (List.replicate lam false ++ [true] ++
      List.replicate (tokD d (codeToTok tkPad1) - lam) false).length := by simp
  rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1,
    List.getElem_append_left (by simp; omega)]
  simp

private lemma tokensWord_append_pad1_tail_false {d guardShift : ℕ} (hd : 48 ≤ d)
    (initCodes : List ℕ) {t : ℕ}
    (ht_lt : t < (tokensWord d (chooseVariants d guardShift 0 (initCodes ++ [tkPad1]))).length)
    (ht_ge : (tokensWord d (chooseVariants d guardShift 0 (initCodes ++ [tkPad1]))).length - 3 ≤ t) :
    (tokensWord d (chooseVariants d guardShift 0 (initCodes ++ [tkPad1])))[t]'ht_lt = false := by
  have heq1 : tokensWord d (chooseVariants d guardShift 0 (initCodes ++ [tkPad1])) =
      tokensWord d (chooseVariants d guardShift 0 initCodes) ++
        tokWord d .pad1
          (decide ((0 + codesTokLen d initCodes + d + codeDelta tkPad1 + guardShift) % (d - 1) = 0)) := by
    rw [chooseVariants_append]
    simp [tokensWord, chooseVariants, tkPad1, codeToTok]
  set W1 := tokensWord d (chooseVariants d guardShift 0 initCodes)
  set varLast :=
    decide ((0 + codesTokLen d initCodes + d + codeDelta tkPad1 + guardShift) % (d - 1) = 0)
  have heq2 : tokensWord d (chooseVariants d guardShift 0 (initCodes ++ [tkPad1])) =
      (W1 ++ (List.replicate (tokLam d .pad1 varLast) false ++ [true])) ++
        List.replicate (tokD d .pad1 - tokLam d .pad1 varLast) false := by
    rw [heq1]
    unfold tokWord
    simp [List.append_assoc]
  have htrail : 3 ≤ tokD d .pad1 - tokLam d .pad1 varLast := by
    have := tokLam_le_tokD hd .pad1 varLast
    omega
  have hge_mid : (W1 ++ (List.replicate (tokLam d .pad1 varLast) false ++ [true])).length ≤ t := by
    simp only [heq2, List.length_append, List.length_replicate, List.length_singleton] at ht_ge
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  simp only [heq2]
  rw [List.getElem_append_right hge_mid]
  simp

private lemma encodeTokensNat_fillPadCodes_tail_false {d guardShift target : ℕ} (hd : 48 ≤ d)
    (baseCodes : List ℕ) {t : ℕ}
    (ht_lt : t < (encodeTokensNat d guardShift (fillPadCodes d target baseCodes)).length)
    (ht_ge : (encodeTokensNat d guardShift (fillPadCodes d target baseCodes)).length - 3 ≤ t) :
    (encodeTokensNat d guardShift (fillPadCodes d target baseCodes))[t]'ht_lt = false := by
  have heq := encodeTokensNat_eq_tokensWord hd guardShift (fillPadCodes d target baseCodes)
  simp only [heq] at ht_lt ht_ge ⊢
  exact tokensWord_append_pad1_tail_false hd _ ht_lt ht_ge

/-! ### Startup and block traversal for `buildP` -/

private lemma zOf_bounds {p : ℕ} (hp : 2 ≤ p) (i : Fin p) :
    22 ≤ zOf p i ∧ zOf p i ≤ 24 * p - 2 ∧ zOf p i % 2 = 0 := by
  unfold zOf
  have hi := i.isLt
  omega

private lemma startup_step (S : CyclicTagSource) (w0 : List Bool) :
    ∃ B_start,
      B_start ≠ [] ∧ IsOrdinary B_start ∧ decodeBits B_start = w0 ∧
      tagStepN (24 * S.p) (buildP S w0) (buildS S w0 - 1)
        ((buildP S w0).drop (2 * (24 * S.p - 1))) =
      some ((blocksWord (24 * S.p) (buildP S w0) B_start).drop
        (zOf S.p ⟨0, by have := S.hp; omega⟩)) := by
  have hd := d_ge_48 S
  have hs1 := buildS_ge_2d_add_3 S w0
  have hs2 := buildS_sub_one_ge S w0
  set d := 24 * S.p
  set s := buildS S w0
  set P := buildP S w0
  set codes := fillPadCodes d (s - 1) (bitsToCodes w0)
  set B_start := chooseVariants d (d - 2 + 2) 0 codes
  have hP_len : P.length = s * d := buildP_length S w0
  have hP_pos : 0 < P.length := by rw [hP_len]; nlinarith
  have hfill_bd :
      2 * (3 * d + 1) + codesTokLen d (bitsToCodes w0) + 3 * d * (4 * d + 1) ≤ s - 1 := by
    rw [codesTokLen_bitsToCodes]
    have hle : w0.length ≤ max (maxAlphaLen S) (max 1 w0.length) :=
      le_trans (le_max_right 1 w0.length) (le_max_right _ _)
    nlinarith
  have hW_len : (encodeTokensNat d (d - 2 + 2) codes).length = s - 1 := by
    rw [encodeTokensNat_length hd, codesTokLen_fillPadCodes hd _ hfill_bd]
  obtain ⟨hne, hord, hdec⟩ := fillPadCodes_ordinary_decode (d := d) (guardShift := d - 2 + 2)
    (target := s - 1) (bitsToCodes w0) (bitsToCodes_lt_4 w0)
  rw [decodeBits_chooseVariants_bits] at hdec
  refine ⟨B_start, hne, hord, hdec, ?_⟩
  have hsum : 2 * (d - 1) + (s - 1) * d = P.length + (d - 2) := by
    rw [hP_len]
    zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 1 ≤ s by omega]
    ring
  have htrav := traverse_block (d := d) (P := P) (X := P) (V := []) (z := 2 * (d - 1))
    (m := s - 1) (z' := d - 2) hP_pos hsum (by omega) (by omega) (by omega)
  simp only [List.append_nil, List.nil_append] at htrav
  have hsample : sampleWord d P (2 * (d - 1)) (s - 1) = encodeTokensNat d (d - 2 + 2) codes := by
    apply List.ext_getElem
    · rw [sampleWord_length, hW_len]
    · intro t ht1 ht2
      rw [sampleWord_length] at ht1
      have hidx_eq : 2 * (d - 1) + t * d = (t + 1) * d + (d - 2) := by
        zify [show 1 ≤ d by omega, show 2 ≤ d by omega]
        ring
      have hX_lt : 2 * (d - 1) + t * d < P.length := by
        rw [hidx_eq, hP_len]
        have h1 : (t + 2) * d ≤ s * d := Nat.mul_le_mul_right d (by omega)
        have h2 : (t + 1) * d + (d - 2) < (t + 2) * d := by
          have : (t + 2) * d = (t + 1) * d + d := by ring
          omega
        omega
      rw [sampleWord_getElem d P (2 * (d - 1)) (s - 1) t ht1 hX_lt]
      have hget := buildP_getElem S w0 (ρ := t + 1) (j := d - 2) (by omega) (by omega)
      have heq1 : P[2 * (d - 1) + t * d]'hX_lt =
          P[(t + 1) * d + (d - 2)]'(by rw [← hidx_eq]; exact hX_lt) := by
        congr 1
      rw [heq1, hget]
      simp [colFn, d, s, codes]
  rw [htrav, hsample, encodeTokensNat_eq_tokensWord hd, phi_tokensWord]
  have hz0 : zOf S.p ⟨0, by have := S.hp; omega⟩ = d - 2 := by simp [zOf, d]
  rw [hz0]

private lemma ordinary_sample_eq (S : CyclicTagSource) (w0 : List Bool)
    (tk : TokKind) (var : Bool) (htk : tk ≠ .halt) (i : Fin S.p)
    {r : ℕ} {baseCodes : List ℕ}
    (hspec :
      let j := zOf S.p i - (tokDelta tk + if var then 2 else 0)
      ∃ hj : j < 24 * S.p,
        j ≠ 24 * S.p - 2 ∧
        colSpec S ⟨j, hj⟩ = some (r, baseCodes))
    (hr_le : r ≤ 3)
    (hpos_bound : ∀ t < 1 + buildS S w0 + r,
      zOf S.p i + t * (24 * S.p) < (blockWord (24 * S.p) (buildP S w0) tk var).length) :
    let d := 24 * S.p
    let s := buildS S w0
    let j := zOf S.p i - (tokDelta tk + if var then 2 else 0)
    sampleWord d (blockWord d (buildP S w0) tk var) (zOf S.p i) (1 + s + r) =
      encodeTokensNat d j (fillPadCodes d (s + 1 + r) baseCodes) := by
  intro d s j
  have hd : 48 ≤ d := d_ge_48 S
  have hs1 : 2 * d + 3 ≤ s := buildS_ge_2d_add_3 S w0
  have hz : 22 ≤ zOf S.p i ∧ zOf S.p i ≤ d - 2 ∧ zOf S.p i % 2 = 0 := zOf_bounds S.hp i
  obtain ⟨hj_lt, hj_ne, hcolspec⟩ := hspec
  have ⟨_, hbd⟩ := colSpec_bounds S ⟨j, hj_lt⟩ w0 hcolspec
  set P := buildP S w0
  set X := blockWord d P tk var
  set codes := fillPadCodes d (s + 1 + r) baseCodes
  set W := encodeTokensNat d j codes
  have hP_len : P.length = s * d := buildP_length S w0
  have hW_len : W.length = 1 + s + r := by
    dsimp only [W, codes]
    rw [encodeTokensNat_length hd, codesTokLen_fillPadCodes hd baseCodes hbd]
    omega
  have hdelta_range : 2 ≤ tokDelta tk + (if var then 2 else 0) ∧
      tokDelta tk + (if var then 2 else 0) ≤ 16 := by
    cases tk with
    | halt => exact (htk rfl).elim
    | bit0 => cases var <;> simp [tokDelta, tokToCode, codeDelta]
    | bit1 => cases var <;> simp [tokDelta, tokToCode, codeDelta]
    | pad1 => cases var <;> simp [tokDelta, tokToCode, codeDelta]
    | pad2 => cases var <;> simp [tokDelta, tokToCode, codeDelta]
  have hlam_eq : tokLam d tk var = d + (tokDelta tk + if var then 2 else 0) := by
    unfold tokLam; omega
  apply List.ext_getElem
  · rw [sampleWord_length, hW_len]
  · intro t ht1 ht2
    rw [sampleWord_length] at ht1
    have hpos_lt : zOf S.p i + t * d < X.length := hpos_bound t ht1
    rw [sampleWord_getElem d X (zOf S.p i) (1 + s + r) t ht1 hpos_lt]
    by_cases ht0 : t = 0
    · subst ht0
      have hX0 : X[zOf S.p i + 0 * d]'hpos_lt = false :=
        blockWord_getElem_left hpos_lt (by omega)
      rw [hX0]
      exact (encodeTokensNat_fillPadCodes_head_false hd baseCodes (by rw [hW_len]; omega)).symm
    · by_cases hts : t ≤ s
      · set ρ := t - 1
        have hρ_lt : ρ < s := by omega
        have ht_eq : t = ρ + 1 := by omega
        have hidx_eq : zOf S.p i + t * d = tokLam d tk var + (ρ * d + j) := by
          rw [ht_eq, hlam_eq]
          dsimp only [j]
          zify [show tokDelta tk + (if var then 2 else 0) ≤ zOf S.p i by omega]
          ring
        have hPj_lt : ρ * d + j < P.length := by
          rw [hP_len]
          have h1 : (ρ + 1) * d ≤ s * d := Nat.mul_le_mul_right d hρ_lt
          have h2 : (ρ + 1) * d = ρ * d + d := by ring
          have hj_d : j < d := hj_lt
          omega
        have hXt : X[zOf S.p i + t * d]'hpos_lt = P[ρ * d + j]'hPj_lt := by
          have hmid := blockWord_getElem_mid hpos_lt (by omega) (by omega)
          rw [hmid]
          congr 1
          omega
        rw [hXt, buildP_getElem S w0 hρ_lt hj_lt]
        simp only [colFn, hj_ne, ↓reduceIte, hcolspec, List.getElem_take, List.getElem_drop]
        congr 1
        omega
      · have hXt : X[zOf S.p i + t * d]'hpos_lt = false := by
          apply blockWord_getElem_right hpos_lt
          rw [hP_len, hlam_eq]
          have : (s + 1) * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
          nlinarith
        rw [hXt]
        exact (encodeTokensNat_fillPadCodes_tail_false hd baseCodes (t := t) ht2
          (by rw [hW_len]; omega)).symm

private lemma ordinary_track_decode (S : CyclicTagSource) (tk : TokKind) (var : Bool)
    (htk : tk ≠ .halt) (i : Fin S.p) :
    let j := zOf S.p i - (tokDelta tk + if var then 2 else 0)
    j < 24 * S.p ∧
      j ≠ 24 * S.p - 2 ∧
      j / 24 = S.p - 1 - i.val ∧
      j % 24 = 22 - (tokDelta tk + if var then 2 else 0) := by
  intro j
  have hp := S.hp
  have hi := i.isLt
  have hdelta : 2 ≤ tokDelta tk + (if var then 2 else 0) ∧
      tokDelta tk + (if var then 2 else 0) ≤ 16 := by
    cases tk with
    | halt => exact (htk rfl).elim
    | bit0 => cases var <;> simp [tokDelta, tokToCode, codeDelta]
    | bit1 => cases var <;> simp [tokDelta, tokToCode, codeDelta]
    | pad1 => cases var <;> simp [tokDelta, tokToCode, codeDelta]
    | pad2 => cases var <;> simp [tokDelta, tokToCode, codeDelta]
  have hj_eq : j = 24 * (S.p - 1 - i.val) + (22 - (tokDelta tk + if var then 2 else 0)) := by
    dsimp only [j, zOf]
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [hj_eq, Nat.mul_add_div (by omega : 0 < 24),
      Nat.div_eq_of_lt (by omega : 22 - (tokDelta tk + if var then 2 else 0) < 24), Nat.add_zero]
  · rw [hj_eq, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : 22 - (tokDelta tk + if var then 2 else 0) < 24)]

private lemma step_pad (S : CyclicTagSource) (w0 : List Bool) (i : Fin S.p)
    (tk : TokKind) (var : Bool) (hpad : tk = .pad1 ∨ tk = .pad2)
    (B : List (TokKind × Bool)) :
    ∃ m B_new, 1 ≤ m ∧ IsOrdinary B_new ∧ decodeBits B_new = [] ∧
      tagStepN (24 * S.p) (buildP S w0) m
        ((blocksWord (24 * S.p) (buildP S w0) ((tk, var) :: B)).drop (zOf S.p i)) =
      some ((blocksWord (24 * S.p) (buildP S w0) (B ++ B_new)).drop (zOf S.p i)) := by
  have hd := d_ge_48 S
  have hs1 := buildS_ge_2d_add_3 S w0
  have hz := zOf_bounds S.hp i
  have htk : tk ≠ .halt := by rcases hpad with rfl | rfl <;> decide
  set d := 24 * S.p
  set s := buildS S w0
  set P := buildP S w0
  set j := zOf S.p i - (tokDelta tk + if var then 2 else 0)
  obtain ⟨hj_lt, hj_ne, _, hj_mod⟩ := ordinary_track_decode S tk var htk i
  set r := if tk = .pad1 then 2 else 3
  have hspec : colSpec S ⟨j, hj_lt⟩ = some (r, []) := by
    unfold colSpec
    dsimp only
    rw [hj_mod]
    rcases hpad with rfl | rfl
    · cases var <;> simp [r, tokDelta, tokToCode, codeDelta]
    · cases var <;> simp [r, tokDelta, tokToCode, codeDelta]
  have hr_le : r ≤ 3 := by dsimp only [r]; split_ifs <;> omega
  set codes := fillPadCodes d (s + 1 + r) []
  set B_new := chooseVariants d j 0 codes
  obtain ⟨_, hord, hdec⟩ := fillPadCodes_ordinary_decode (d := d) (guardShift := j)
    (target := s + 1 + r) [] (fun _ h => by cases h)
  simp only [chooseVariants, decodeBits] at hdec
  refine ⟨1 + s + r, B_new, by omega, hord, hdec, ?_⟩
  have hP_len : P.length = s * d := buildP_length S w0
  have hP_pos : 0 < P.length := by rw [hP_len]; nlinarith
  have hX_len : (blockWord d P tk var).length = s * d + tokD d tk := by
    rw [blockWord_length hd, hP_len]
  have hdrop : (blocksWord d P ((tk, var) :: B)).drop (zOf S.p i) =
      (blockWord d P tk var).drop (zOf S.p i) ++ blocksWord d P B := by
    simp only [blocksWord, List.flatMap_cons]
    rw [List.drop_append_of_le_length]
    rw [hX_len]
    have hD : 3 * d ≤ tokD d tk := codeD_ge d (tokToCode tk)
    omega
  rw [hdrop]
  have hsum : zOf S.p i + (1 + s + r) * d = (blockWord d P tk var).length + zOf S.p i := by
    rw [hX_len]
    rcases hpad with rfl | rfl
    · have hr : r = 2 := rfl
      have hD : tokD d .pad1 = 3 * d := rfl
      rw [hr, hD]; ring
    · have hr : r = 3 := by decide
      have hD : tokD d .pad2 = 4 * d := rfl
      rw [hr, hD]; ring
  have htrav := traverse_block (d := d) (P := P) (X := blockWord d P tk var)
    (V := blocksWord d P B) (z := zOf S.p i) (m := 1 + s + r) (z' := zOf S.p i)
    hP_pos hsum (by omega) (by omega) (by omega)
  rw [htrav]
  have hpos_bound : ∀ t < 1 + s + r, zOf S.p i + t * d < (blockWord d P tk var).length := by
    intro t ht
    have h1 : t * d ≤ (s + r) * d := Nat.mul_le_mul_right d (by omega)
    have h2 : (1 + s + r) * d = (s + r) * d + d := by ring
    omega
  have hsample := ordinary_sample_eq S w0 tk var htk i ⟨hj_lt, hj_ne, hspec⟩ hr_le hpos_bound
  rw [hsample, encodeTokensNat_eq_tokensWord hd, phi_tokensWord, ← blocksWord_append]

private lemma step_bit_aux (S : CyclicTagSource) (w0 : List Bool) (i : Fin S.p)
    (tk : TokKind) (var : Bool) (hbit : tk = .bit0 ∨ tk = .bit1)
    {baseCodes : List ℕ}
    (hbase :
      let j := zOf S.p i - (tokDelta tk + if var then 2 else 0)
      let r := if i.val + 1 < S.p then 2 else 3
      ∃ hj : j < 24 * S.p, j ≠ 24 * S.p - 2 ∧ colSpec S ⟨j, hj⟩ = some (r, baseCodes))
    (B : List (TokKind × Bool)) :
    let d := 24 * S.p
    let s := buildS S w0
    let j := zOf S.p i - (tokDelta tk + if var then 2 else 0)
    let r := if i.val + 1 < S.p then 2 else 3
    let B_new := chooseVariants d j 0 (fillPadCodes d (s + 1 + r) baseCodes)
    tagStepN d (buildP S w0) (1 + s + r)
      ((blocksWord d (buildP S w0) ((tk, var) :: B)).drop (zOf S.p i)) =
    some ((blocksWord d (buildP S w0) (B ++ B_new)).drop
      (zOf S.p (ctNext (by have := S.hp; omega) i))) := by
  intro d s j r B_new
  have hd : 48 ≤ d := d_ge_48 S
  have hs1 : 2 * d + 3 ≤ s := buildS_ge_2d_add_3 S w0
  have hz : 22 ≤ zOf S.p i ∧ zOf S.p i ≤ d - 2 ∧ zOf S.p i % 2 = 0 := zOf_bounds S.hp i
  have htk : tk ≠ .halt := by rcases hbit with rfl | rfl <;> decide
  set P := buildP S w0
  obtain ⟨hj_lt, hj_ne, hcolspec⟩ := hbase
  have hr_le : r ≤ 3 := by dsimp only [r]; split_ifs <;> omega
  have hP_len : P.length = s * d := buildP_length S w0
  have hP_pos : 0 < P.length := by rw [hP_len]; nlinarith
  have hX_len : (blockWord d P tk var).length = s * d + (3 * d + 24) := by
    rw [blockWord_length hd, hP_len]
    rcases hbit with rfl | rfl <;> rfl
  have hdrop : (blocksWord d P ((tk, var) :: B)).drop (zOf S.p i) =
      (blockWord d P tk var).drop (zOf S.p i) ++ blocksWord d P B := by
    simp only [blocksWord, List.flatMap_cons]
    rw [List.drop_append_of_le_length]
    rw [hX_len]
    omega
  rw [hdrop]
  have hz_next : 22 ≤ zOf S.p (ctNext (by have := S.hp; omega) i) ∧
      zOf S.p (ctNext (by have := S.hp; omega) i) ≤ d - 2 ∧
      zOf S.p (ctNext (by have := S.hp; omega) i) % 2 = 0 :=
    zOf_bounds S.hp (ctNext (by have := S.hp; omega) i)
  have hsum : zOf S.p i + (1 + s + r) * d =
      (blockWord d P tk var).length + zOf S.p (ctNext (by have := S.hp; omega) i) := by
    rw [hX_len]
    by_cases hlt : i.val + 1 < S.p
    · have hr2 : r = 2 := by simp [r, hlt]
      have hnext : (ctNext (by have := S.hp; omega) i).val = i.val + 1 := by
        simp [ctNext, Nat.mod_eq_of_lt hlt]
      rw [hr2]
      unfold zOf
      rw [hnext]
      have h1 : 24 * (i.val + 1) ≤ 24 * S.p - 2 := by omega
      have h2 : 24 * i.val ≤ 24 * S.p - 2 := by omega
      zify [h1, h2, show 2 ≤ 24 * S.p by omega]
      ring
    · have hi_last : i.val + 1 = S.p := by have := i.isLt; omega
      have hr3 : r = 3 := by simp [r, hlt]
      have hnext : (ctNext (by have := S.hp; omega) i).val = 0 := by
        simp [ctNext, hi_last]
      rw [hr3]
      unfold zOf
      rw [hnext]
      have hz_i : 24 * S.p - 2 - 24 * i.val = 22 := by omega
      rw [hz_i]
      simp only [Nat.mul_zero, Nat.sub_zero]
      have hd_eq : 24 * S.p = d := rfl
      rw [hd_eq]
      zify [show 2 ≤ d by omega]
      ring
  have htrav := traverse_block (d := d) (P := P) (X := blockWord d P tk var)
    (V := blocksWord d P B) (z := zOf S.p i) (m := 1 + s + r)
    (z' := zOf S.p (ctNext (by have := S.hp; omega) i))
    hP_pos hsum (by omega) (by omega) (by omega)
  rw [htrav]
  have hpos_bound : ∀ t < 1 + s + r, zOf S.p i + t * d < (blockWord d P tk var).length := by
    intro t ht
    have h1 : t * d ≤ (s + r) * d := Nat.mul_le_mul_right d (by omega)
    have h2 : (1 + s + r) * d = (s + r) * d + d := by ring
    omega
  have hsample := ordinary_sample_eq S w0 tk var htk i ⟨hj_lt, hj_ne, hcolspec⟩ hr_le hpos_bound
  rw [hsample, encodeTokensNat_eq_tokensWord hd, phi_tokensWord, ← blocksWord_append]

private lemma step_bit0 (S : CyclicTagSource) (w0 : List Bool) (i : Fin S.p)
    (var : Bool) (B : List (TokKind × Bool)) :
    ∃ m B_new, 1 ≤ m ∧ IsOrdinary B_new ∧ decodeBits B_new = [] ∧
      tagStepN (24 * S.p) (buildP S w0) m
        ((blocksWord (24 * S.p) (buildP S w0) ((.bit0, var) :: B)).drop (zOf S.p i)) =
      some ((blocksWord (24 * S.p) (buildP S w0) (B ++ B_new)).drop
        (zOf S.p (ctNext (by have := S.hp; omega) i))) := by
  have hd := d_ge_48 S
  have hs1 := buildS_ge_2d_add_3 S w0
  set d := 24 * S.p
  set s := buildS S w0
  set j := zOf S.p i - (tokDelta .bit0 + if var then 2 else 0)
  set r := if i.val + 1 < S.p then 2 else 3
  obtain ⟨hj_lt, hj_ne, hj_div, hj_mod⟩ := ordinary_track_decode S .bit0 var (by decide) i
  have h24_iff : (24 ≤ j) ↔ (i.val + 1 < S.p) := by
    have : (0 < j / 24) ↔ (24 ≤ j) := by omega
    rw [← this, hj_div]
    omega
  have hspec : colSpec S ⟨j, hj_lt⟩ = some (r, []) := by
    unfold colSpec
    dsimp only
    rw [hj_mod]
    have hr_eq : (if 24 ≤ j then 2 else 3) = r := by
      dsimp only [r]
      by_cases h : i.val + 1 < S.p
      · simp [h, h24_iff.mpr h]
      · simp [h, mt h24_iff.mp h]
    cases var <;> simp [tokDelta, tokToCode, codeDelta, hr_eq]
  obtain ⟨_, hord, hdec⟩ := fillPadCodes_ordinary_decode (d := d) (guardShift := j)
    (target := s + 1 + r) [] (fun _ h => by cases h)
  simp only [chooseVariants, decodeBits] at hdec
  refine ⟨1 + s + r, _, by omega, hord, hdec, ?_⟩
  exact step_bit_aux S w0 i .bit0 var (Or.inl rfl) ⟨hj_lt, hj_ne, hspec⟩ B

private lemma step_bit1_ne_h (S : CyclicTagSource) (w0 : List Bool) (i : Fin S.p)
    (hi : i ≠ S.h) (var : Bool) (B : List (TokKind × Bool)) :
    ∃ m B_new, 1 ≤ m ∧ IsOrdinary B_new ∧ decodeBits B_new = S.α i ∧
      tagStepN (24 * S.p) (buildP S w0) m
        ((blocksWord (24 * S.p) (buildP S w0) ((.bit1, var) :: B)).drop (zOf S.p i)) =
      some ((blocksWord (24 * S.p) (buildP S w0) (B ++ B_new)).drop
        (zOf S.p (ctNext (by have := S.hp; omega) i))) := by
  have hd := d_ge_48 S
  have hs1 := buildS_ge_2d_add_3 S w0
  set d := 24 * S.p
  set s := buildS S w0
  set j := zOf S.p i - (tokDelta .bit1 + if var then 2 else 0)
  set r := if i.val + 1 < S.p then 2 else 3
  obtain ⟨hj_lt, hj_ne, hj_div, hj_mod⟩ := ordinary_track_decode S .bit1 var (by decide) i
  have h24_iff : (24 ≤ j) ↔ (i.val + 1 < S.p) := by
    have : (0 < j / 24) ↔ (24 ≤ j) := by omega
    rw [← this, hj_div]
    omega
  have hiVal : S.p - 1 - j / 24 = i.val := by rw [hj_div]; have := i.isLt; omega
  have hspec : colSpec S ⟨j, hj_lt⟩ = some (r, bitsToCodes (S.α i)) := by
    unfold colSpec
    dsimp only
    rw [hj_mod]
    have hr_eq : (if 24 ≤ j then 2 else 3) = r := by
      dsimp only [r]
      by_cases h : i.val + 1 < S.p
      · simp [h, h24_iff.mpr h]
      · simp [h, mt h24_iff.mp h]
    have hi_ne_val : i.val ≠ S.h.val := fun h => hi (Fin.ext h)
    have hbase_eq :
        (if h_i : S.p - 1 - j / 24 < S.p then
          if S.p - 1 - j / 24 = S.h.val then [tkHalt] else bitsToCodes (S.α ⟨S.p - 1 - j / 24, h_i⟩)
        else []) = bitsToCodes (S.α i) := by
      simp only [hiVal, i.isLt, ↓reduceDIte, hi_ne_val, ↓reduceIte, Fin.eta]
    cases var <;> simp [tokDelta, tokToCode, codeDelta, hr_eq, hbase_eq]
  obtain ⟨_, hord, hdec⟩ := fillPadCodes_ordinary_decode (d := d) (guardShift := j)
    (target := s + 1 + r) (bitsToCodes (S.α i)) (bitsToCodes_lt_4 (S.α i))
  rw [decodeBits_chooseVariants_bits] at hdec
  refine ⟨1 + s + r, _, by omega, hord, hdec, ?_⟩
  exact step_bit_aux S w0 i .bit1 var (Or.inr rfl) ⟨hj_lt, hj_ne, hspec⟩ B

private lemma step_bit1_eq_h (S : CyclicTagSource) (w0 : List Bool)
    (var : Bool) (B : List (TokKind × Bool)) :
    ∃ m B_pre varH B_post, 1 ≤ m ∧ IsOrdinary B_pre ∧ IsOrdinary B_post ∧
      decodeBits B_pre = [] ∧ decodeBits B_post = [] ∧
      tagStepN (24 * S.p) (buildP S w0) m
        ((blocksWord (24 * S.p) (buildP S w0) ((.bit1, var) :: B)).drop (zOf S.p S.h)) =
      some ((blocksWord (24 * S.p) (buildP S w0) (B ++ B_pre ++ [(.halt, varH)] ++ B_post)).drop
        (zOf S.p (ctNext (by have := S.hp; omega) S.h))) := by
  have hd := d_ge_48 S
  have hs1 := buildS_ge_2d_add_3 S w0
  set d := 24 * S.p
  set s := buildS S w0
  set j := zOf S.p S.h - (tokDelta .bit1 + if var then 2 else 0)
  set r := if S.h.val + 1 < S.p then 2 else 3
  obtain ⟨hj_lt, hj_ne, hj_div, hj_mod⟩ := ordinary_track_decode S .bit1 var (by decide) S.h
  have h24_iff : (24 ≤ j) ↔ (S.h.val + 1 < S.p) := by
    have : (0 < j / 24) ↔ (24 ≤ j) := by omega
    rw [← this, hj_div]
    omega
  have hiVal : S.p - 1 - j / 24 = S.h.val := by rw [hj_div]; have := S.h.isLt; omega
  have hspec : colSpec S ⟨j, hj_lt⟩ = some (r, [tkHalt]) := by
    unfold colSpec
    dsimp only
    rw [hj_mod]
    have hr_eq : (if 24 ≤ j then 2 else 3) = r := by
      dsimp only [r]
      by_cases h : S.h.val + 1 < S.p
      · simp [h, h24_iff.mpr h]
      · simp [h, mt h24_iff.mp h]
    have hbase_eq :
        (if h_i : S.p - 1 - j / 24 < S.p then
          if S.p - 1 - j / 24 = S.h.val then [tkHalt] else bitsToCodes (S.α ⟨S.p - 1 - j / 24, h_i⟩)
        else []) = [tkHalt] := by
      simp only [hiVal, S.h.isLt, ↓reduceDIte, ↓reduceIte]
    cases var <;> simp [tokDelta, tokToCode, codeDelta, hr_eq, hbase_eq]
  obtain ⟨B_pre, varH, B_post, hdecomp, hord1, hord2, hdec1, hdec2⟩ :=
    fillPadCodes_halt_decomp (d := d) (guardShift := j) (target := s + 1 + r)
  refine ⟨1 + s + r, B_pre, varH, B_post, by omega, hord1, hord2, hdec1, hdec2, ?_⟩
  have hstep := step_bit_aux S w0 S.h .bit1 var (Or.inr rfl) ⟨hj_lt, hj_ne, hspec⟩ B
  dsimp only at hstep
  rw [hdecomp] at hstep
  simpa [List.append_assoc] using hstep

/-! ### Odd tracks, halt traversal, and draining -/

private lemma buildP_odd_col_false (S : CyclicTagSource) (w0 : List Bool)
    {pos : ℕ} (hpos : pos < (buildP S w0).length) (hodd : pos % 2 = 1) :
    (buildP S w0)[pos]'hpos = false := by
  have hd := d_ge_48 S
  have hlen := buildP_length S w0
  set ρ := pos / (24 * S.p)
  set j := pos % (24 * S.p)
  have hj_lt : j < 24 * S.p := Nat.mod_lt pos (by omega)
  have hpos_eq : ρ * (24 * S.p) + j = pos := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod pos (24 * S.p)
  have hρ_lt : ρ < buildS S w0 := by
    rw [hlen] at hpos
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 24 * S.p)).mpr hpos
  have hj_odd : j % 2 = 1 := by
    have heven : (ρ * (24 * S.p)) % 2 = 0 := by
      rw [Nat.mul_mod]
      have hd2 : (24 * S.p) % 2 = 0 := by omega
      rw [hd2]
      simp
    omega
  have hj_ne : j ≠ 24 * S.p - 2 := by omega
  have hspec : colSpec S ⟨j, hj_lt⟩ = none := by
    unfold colSpec
    dsimp only
    have hmod_odd : (j % 24) % 2 = 1 := by omega
    have h1 : ¬ (j % 24 = 20 ∨ j % 24 = 18) := by omega
    have h2 : ¬ (j % 24 = 16 ∨ j % 24 = 14) := by omega
    have h3 : ¬ (j % 24 = 12 ∨ j % 24 = 10) := by omega
    have h4 : ¬ (j % 24 = 8 ∨ j % 24 = 6) := by omega
    simp [h1, h2, h3, h4]
  have hget := buildP_getElem S w0 hρ_lt hj_lt
  have heq : (buildP S w0)[pos]'hpos =
      (buildP S w0)[ρ * (24 * S.p) + j]'(by rw [hpos_eq]; exact hpos) := by
    congr 1
    exact hpos_eq.symm
  rw [heq, hget]
  simp [colFn, hj_ne, hspec]

private lemma sample_block_odd_track (S : CyclicTagSource) (w0 : List Bool)
    (tk : TokKind) (var : Bool) {z m : ℕ}
    (hpar : (z + tokLam (24 * S.p) tk var) % 2 = 1)
    (hlt : ∀ t < m, z + t * (24 * S.p) < (blockWord (24 * S.p) (buildP S w0) tk var).length) :
    sampleWord (24 * S.p) (blockWord (24 * S.p) (buildP S w0) tk var) z m =
      List.replicate m false := by
  set d := 24 * S.p
  set P := buildP S w0
  set X := blockWord d P tk var
  apply List.ext_getElem
  · simp [sampleWord]
  · intro t ht1 _
    rw [sampleWord_length] at ht1
    rw [sampleWord_getElem d X z m t ht1 (hlt t ht1), List.getElem_replicate]
    set pos := z + t * d
    by_cases h1 : pos < tokLam d tk var
    · exact blockWord_getElem_left (hlt t ht1) h1
    · by_cases h2 : pos < tokLam d tk var + P.length
      · rw [blockWord_getElem_mid (hlt t ht1) (by omega) h2]
        apply buildP_odd_col_false S w0
        have htd_even : (t * d) % 2 = 0 := by
          rw [Nat.mul_mod]
          have hd_even : d % 2 = 0 := by dsimp only [d]; omega
          rw [hd_even]
          simp
        have hpos_mod : pos % 2 = z % 2 := by
          dsimp only [pos]
          omega
        omega
      · exact blockWord_getElem_right (hlt t ht1) (by omega)

private lemma step_halt_block (S : CyclicTagSource) (w0 : List Bool) (i : Fin S.p)
    (varH : Bool) (B : List (TokKind × Bool)) :
    ∃ m z', z' < 24 * S.p ∧ z' % 2 = 1 ∧
      tagStepN (24 * S.p) (buildP S w0) m
        ((blocksWord (24 * S.p) (buildP S w0) ((.halt, varH) :: B)).drop (zOf S.p i)) =
      some ((blocksWord (24 * S.p) (buildP S w0) B ++ List.replicate m false).drop z') := by
  have hd := d_ge_48 S
  have hs1 := buildS_ge_2d_add_3 S w0
  have hz := zOf_bounds S.hp i
  set d := 24 * S.p
  set s := buildS S w0
  set P := buildP S w0
  have hP_len : P.length = s * d := buildP_length S w0
  have hP_pos : 0 < P.length := by rw [hP_len]; nlinarith
  have hX_len : (blockWord d P .halt varH).length = s * d + (3 * d + 1) := by
    rw [blockWord_length hd, hP_len]
    simp [tokD, tokToCode, codeD]
  refine ⟨s + 3, zOf S.p i - 1, by omega, by omega, ?_⟩
  have hdrop : (blocksWord d P ((.halt, varH) :: B)).drop (zOf S.p i) =
      (blockWord d P .halt varH).drop (zOf S.p i) ++ blocksWord d P B := by
    simp only [blocksWord, List.flatMap_cons]
    rw [List.drop_append_of_le_length]
    rw [hX_len]
    omega
  rw [hdrop]
  have hsum : zOf S.p i + (s + 3) * d = (blockWord d P .halt varH).length + (zOf S.p i - 1) := by
    rw [hX_len]
    zify [show 1 ≤ zOf S.p i by omega]
    ring
  have htrav := traverse_block (d := d) (P := P) (X := blockWord d P .halt varH)
    (V := blocksWord d P B) (z := zOf S.p i) (m := s + 3) (z' := zOf S.p i - 1)
    hP_pos hsum (by omega) (by omega) (by omega)
  rw [htrav]
  have hpar : (zOf S.p i + tokLam d .halt varH) % 2 = 1 := by
    have hlam : tokLam d .halt varH = d + 1 + if varH then 2 else 0 := by
      simp [tokLam, tokDelta, tokToCode, codeDelta]
    rw [hlam]
    cases varH <;> simp <;> omega
  have hlt : ∀ t < s + 3, zOf S.p i + t * d < (blockWord d P .halt varH).length := by
    intro t ht
    rw [hX_len]
    have h1 : t * d ≤ (s + 2) * d := Nat.mul_le_mul_right d (by omega)
    have h2 : zOf S.p i < d := by omega
    nlinarith
  have hsample := sample_block_odd_track S w0 .halt varH hpar hlt
  rw [hsample, phi_replicate_false]

private lemma step_odd_ordinary (S : CyclicTagSource) (w0 : List Bool)
    (tk : TokKind) (var : Bool) (htk : tk ≠ .halt)
    (B : List (TokKind × Bool)) (M z : ℕ) (hz_lt : z < 24 * S.p) (hz_odd : z % 2 = 1) :
    ∃ m z', z' < 24 * S.p ∧ z' % 2 = 1 ∧
      tagStepN (24 * S.p) (buildP S w0) m
        ((blocksWord (24 * S.p) (buildP S w0) ((tk, var) :: B) ++ List.replicate M false).drop z) =
      some ((blocksWord (24 * S.p) (buildP S w0) B ++ List.replicate (M + m) false).drop z') := by
  have hd := d_ge_48 S
  have hs1 := buildS_ge_2d_add_3 S w0
  set d := 24 * S.p
  set s := buildS S w0
  set P := buildP S w0
  set X := blockWord d P tk var
  have hP_len : P.length = s * d := buildP_length S w0
  have hP_pos : 0 < P.length := by rw [hP_len]; nlinarith
  have hX_len : X.length = s * d + tokD d tk := by
    rw [blockWord_length hd, hP_len]
  have hD_ge : 3 * d ≤ tokD d tk := codeD_ge d (tokToCode tk)
  have hD_even : tokD d tk % 2 = 0 := by
    cases tk with
    | halt => exact (htk rfl).elim
    | bit0 => simp [tokD, tokToCode, codeD]; omega
    | bit1 => simp [tokD, tokToCode, codeD]; omega
    | pad1 => simp [tokD, tokToCode, codeD]; omega
    | pad2 => simp [tokD, tokToCode, codeD]; omega
  have hlam_even : tokLam d tk var % 2 = 0 := by
    cases tk with
    | halt => exact (htk rfl).elim
    | bit0 => cases var <;> simp [tokLam, tokDelta, tokToCode, codeDelta] <;> omega
    | bit1 => cases var <;> simp [tokLam, tokDelta, tokToCode, codeDelta] <;> omega
    | pad1 => cases var <;> simp [tokLam, tokDelta, tokToCode, codeDelta] <;> omega
    | pad2 => cases var <;> simp [tokLam, tokDelta, tokToCode, codeDelta] <;> omega
  have hX_even : X.length % 2 = 0 := by
    rw [hX_len]
    have : (s * d) % 2 = 0 := by
      have hd_even : d % 2 = 0 := by dsimp only [d]; omega
      rw [Nat.mul_mod, hd_even]
      simp
    omega
  have hX_gt_z : z < X.length := by
    have : 3 * d ≤ X.length := by omega
    omega
  set rem := (X.length - z) % d
  have hrem_odd : rem % 2 = 1 := by
    dsimp only [rem]
    have hd_even : d % 2 = 0 := by dsimp only [d]; omega
    have hdiff_odd : (X.length - z) % 2 = 1 := by omega
    have hdiv := Nat.div_add_mod (X.length - z) d
    have hmul_even : (d * ((X.length - z) / d)) % 2 = 0 := by
      rw [Nat.mul_mod, hd_even]; simp
    omega
  have hrem_pos : 0 < rem := by omega
  have hrem_lt : rem < d := Nat.mod_lt _ (by omega)
  set m := (X.length - z) / d + 1
  set z' := d - rem
  have hm_ge : s + 2 ≤ m - 1 := by
    have hdiff_ge : (s + 2) * d ≤ X.length - z := by
      rw [hX_len]
      have h1 : (s + 2) * d + z ≤ s * d + tokD d tk := by nlinarith
      omega
    have hq_ge : s + 2 ≤ (X.length - z) / d :=
      (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hdiff_ge
    dsimp only [m]
    omega
  refine ⟨m, z', by omega, by omega, ?_⟩
  have hdrop : (blocksWord d P ((tk, var) :: B) ++ List.replicate M false).drop z =
      X.drop z ++ (blocksWord d P B ++ List.replicate M false) := by
    simp only [blocksWord, List.flatMap_cons, List.append_assoc]
    exact List.drop_append_of_le_length (le_of_lt hX_gt_z)
  rw [hdrop]
  have hsum : z + m * d = X.length + z' := by
    have hdiv := Nat.div_add_mod (X.length - z) d
    have hm_mul : m * d = d * ((X.length - z) / d) + d := by
      dsimp only [m]; ring
    dsimp only [z', rem] at *
    omega
  have htrav := traverse_block (d := d) (P := P) (X := X)
    (V := blocksWord d P B ++ List.replicate M false) (z := z) (m := m) (z' := z')
    hP_pos hsum (by omega) (by omega) (by omega)
  rw [htrav]
  have hpar : (z + tokLam d tk var) % 2 = 1 := by omega
  have hlt : ∀ t < m, z + t * d < X.length := by
    intro t ht
    have htd : t * d ≤ (m - 1) * d := Nat.mul_le_mul_right d (by omega)
    have hmd : (m - 1) * d + d = m * d := by
      zify [show 1 ≤ m by omega]
      ring
    omega
  have hsample := sample_block_odd_track S w0 tk var hpar hlt
  rw [hsample, phi_replicate_false, List.append_assoc, ← List.replicate_add]

private lemma drain_odd_blocks (S : CyclicTagSource) (w0 : List Bool) :
    ∀ (B : List (TokKind × Bool)), IsOrdinary B →
      ∀ (M z : ℕ), z < 24 * S.p → z % 2 = 1 →
        TagHalts (24 * S.p) (buildP S w0)
          ((blocksWord (24 * S.p) (buildP S w0) B ++ List.replicate M false).drop z)
  | [], _, M, z, _, _ => by
    have hd := d_ge_48 S
    simp only [blocksWord, List.flatMap_nil, List.nil_append, List.drop_replicate]
    exact tagHalts_replicate_false (by omega) (buildP S w0) (M - z)
  | (tk, var) :: rest, hord, M, z, hz_lt, hz_odd => by
    have htk : tk ≠ .halt := hord (tk, var) (List.mem_cons_self ..)
    have hord_rest : IsOrdinary rest := fun b hb => hord b (List.mem_cons_of_mem _ hb)
    obtain ⟨m, z', hz'_lt, hz'_odd, hstep⟩ :=
      step_odd_ordinary S w0 tk var htk rest M z hz_lt hz_odd
    rw [tagHalts_of_stepN hstep]
    exact drain_odd_blocks S w0 rest hord_rest (M + m) z' hz'_lt hz'_odd

/-! ### Simulation and main halting equivalence -/

private lemma split_first_bit :
    ∀ (B : List (TokKind × Bool)) (b : Bool) (u : List Bool),
      IsOrdinary B → decodeBits B = b :: u →
      ∃ B_pads var B_tail,
        (∀ p ∈ B_pads, p.1 = .pad1 ∨ p.1 = .pad2) ∧
        IsOrdinary B_tail ∧
        decodeBits B_tail = u ∧
        B = B_pads ++ [(if b then .bit1 else .bit0, var)] ++ B_tail
  | [], _, _, _, hdec => by simp [decodeBits] at hdec
  | (tk, var) :: rest, b, u, hord, hdec => by
    have htk : tk ≠ .halt := hord (tk, var) (List.mem_cons_self ..)
    have hord_rest : IsOrdinary rest := fun x hx => hord x (List.mem_cons_of_mem _ hx)
    cases tk with
    | halt => exact (htk rfl).elim
    | bit0 =>
      simp only [decodeBits, List.cons.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      exact ⟨[], var, rest, (fun _ h => by cases h), hord_rest, rfl, rfl⟩
    | bit1 =>
      simp only [decodeBits, List.cons.injEq] at hdec
      rcases hdec with ⟨rfl, rfl⟩
      exact ⟨[], var, rest, (fun _ h => by cases h), hord_rest, rfl, rfl⟩
    | pad1 =>
      simp only [decodeBits] at hdec
      obtain ⟨B_pads, var', B_tail, hpads, hord_t, hdec_t, hEq⟩ :=
        split_first_bit rest b u hord_rest hdec
      refine ⟨(.pad1, var) :: B_pads, var', B_tail, ?_, hord_t, hdec_t, by simp [hEq]⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inl rfl
      · exact hpads p hmem
    | pad2 =>
      simp only [decodeBits] at hdec
      obtain ⟨B_pads, var', B_tail, hpads, hord_t, hdec_t, hEq⟩ :=
        split_first_bit rest b u hord_rest hdec
      refine ⟨(.pad2, var) :: B_pads, var', B_tail, ?_, hord_t, hdec_t, by simp [hEq]⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inr rfl
      · exact hpads p hmem

private lemma skip_pads_aux (S : CyclicTagSource) (w0 : List Bool) (i : Fin S.p)
    (bitBlk : TokKind × Bool) :
    ∀ (B_pads B_tail : List (TokKind × Bool)),
      (∀ p ∈ B_pads, p.1 = .pad1 ∨ p.1 = .pad2) →
      IsOrdinary B_tail →
      ∃ steps B_tail',
        IsOrdinary B_tail' ∧
        decodeBits B_tail' = decodeBits B_tail ∧
        tagStepN (24 * S.p) (buildP S w0) steps
          ((blocksWord (24 * S.p) (buildP S w0) (B_pads ++ [bitBlk] ++ B_tail)).drop (zOf S.p i)) =
        some ((blocksWord (24 * S.p) (buildP S w0) (bitBlk :: B_tail')).drop (zOf S.p i))
  | [], B_tail, _, hord => ⟨0, B_tail, hord, rfl, rfl⟩
  | (tk, var) :: rest, B_tail, hpads, hord => by
    have hpad : tk = .pad1 ∨ tk = .pad2 := hpads (tk, var) (List.mem_cons_self ..)
    have hpads_rest : ∀ p ∈ rest, p.1 = .pad1 ∨ p.1 = .pad2 :=
      fun p hp => hpads p (List.mem_cons_of_mem _ hp)
    obtain ⟨m, B_new, _, hord_new, hdec_new, hstep⟩ :=
      step_pad S w0 i tk var hpad (rest ++ [bitBlk] ++ B_tail)
    have hord_tail : IsOrdinary (B_tail ++ B_new) := isOrdinary_append.mpr ⟨hord, hord_new⟩
    obtain ⟨steps, B_tail', hord', hdec', hnext⟩ :=
      skip_pads_aux S w0 i bitBlk rest (B_tail ++ B_new) hpads_rest hord_tail
    refine ⟨m + steps, B_tail', hord', ?_, ?_⟩
    · rw [hdec', decodeBits_append, hdec_new, List.append_nil]
    · rw [tagStepN_add]
      have hassoc : ((tk, var) :: rest) ++ [bitBlk] ++ B_tail =
          (tk, var) :: (rest ++ [bitBlk] ++ B_tail) := by simp [List.append_assoc]
      rw [hassoc, hstep, Option.bind_some]
      have hassoc2 : (rest ++ [bitBlk] ++ B_tail) ++ B_new =
          rest ++ [bitBlk] ++ (B_tail ++ B_new) := by simp [List.append_assoc]
      rw [hassoc2]
      exact hnext

private lemma simulate_no_fire (S : CyclicTagSource) (w0 : List Bool) :
    ∀ (t : ℕ) (i : Fin S.p) (w : List Bool),
      ctStepN (by have := S.hp; omega) S.α t (⟨0, by have := S.hp; omega⟩, w0) = some (i, w) →
      (∀ t' < t, ∀ v', ¬ CTFiresAt (by have := S.hp; omega) S.α S.h w0 t' v') →
      ∃ steps B,
        t ≤ steps ∧ IsOrdinary B ∧ decodeBits B = w ∧
        tagStepN (24 * S.p) (buildP S w0) steps ((buildP S w0).drop (2 * (24 * S.p - 1))) =
          some ((blocksWord (24 * S.p) (buildP S w0) B).drop (zOf S.p i))
  | 0, i, w, hct, _ => by
    simp only [ctStepN, Option.some.injEq, Prod.mk.injEq] at hct
    rcases hct with ⟨rfl, rfl⟩
    obtain ⟨B_start, _, hord, hdec, hstart⟩ := startup_step S w0
    exact ⟨buildS S w0 - 1, B_start, by omega, hord, hdec, hstart⟩
  | t + 1, i', w', hct, hnofire => by
    simp only [ctStepN] at hct
    cases hprev : ctStepN (by have := S.hp; omega) S.α t (⟨0, by have := S.hp; omega⟩, w0) with
    | none => simp [hprev] at hct
    | some cfg =>
      rcases cfg with ⟨i, w⟩
      simp only [hprev, Option.bind_some] at hct
      obtain ⟨steps, B, hsteps_ge, hord, hdec, htag⟩ :=
        simulate_no_fire S w0 t i w hprev (fun t' ht' => hnofire t' (by omega))
      cases w with
      | nil => simp [ctStep] at hct
      | cons b u =>
        obtain ⟨B_pads, var, B_tail, hpads, hord_t, hdec_t, hBeq⟩ :=
          split_first_bit B b u hord hdec
        obtain ⟨skipSteps, B_tail', hord_t', hdec_t', hskip⟩ :=
          skip_pads_aux S w0 i (if b then .bit1 else .bit0, var) B_pads B_tail hpads hord_t
        rw [hdec_t] at hdec_t'
        cases b with
        | false =>
          simp only [ctStep, Option.some.injEq, Prod.mk.injEq] at hct
          rcases hct with ⟨rfl, rfl⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hBeq hskip
          obtain ⟨m, B_new, hm1, hord_new, hdec_new, hbit⟩ := step_bit0 S w0 i var B_tail'
          refine ⟨steps + skipSteps + m, B_tail' ++ B_new, by omega,
            isOrdinary_append.mpr ⟨hord_t', hord_new⟩, ?_, ?_⟩
          · rw [decodeBits_append, hdec_t', hdec_new, List.append_nil]
          · rw [tagStepN_add, tagStepN_add, htag, Option.bind_some, hBeq, hskip,
              Option.bind_some, hbit]
        | true =>
          simp only [ctStep, Option.some.injEq, Prod.mk.injEq] at hct
          rcases hct with ⟨rfl, rfl⟩
          simp only [↓reduceIte] at hBeq hskip
          have hi_ne_h : i ≠ S.h := by
            intro heq
            subst heq
            exact hnofire t (by omega) u hprev
          obtain ⟨m, B_new, hm1, hord_new, hdec_new, hbit⟩ :=
            step_bit1_ne_h S w0 i hi_ne_h var B_tail'
          refine ⟨steps + skipSteps + m, B_tail' ++ B_new, by omega,
            isOrdinary_append.mpr ⟨hord_t', hord_new⟩, ?_, ?_⟩
          · rw [decodeBits_append, hdec_t', hdec_new]
          · rw [tagStepN_add, tagStepN_add, htag, Option.bind_some, hBeq, hskip,
              Option.bind_some, hbit]

private lemma consume_front_before_halt (S : CyclicTagSource) (w0 : List Bool) (varH : Bool) :
    ∀ (B_front B_back : List (TokKind × Bool)) (i : Fin S.p),
      IsOrdinary B_front → IsOrdinary B_back →
      (∀ idx (hidx : idx < (decodeBits B_front).length),
        (decodeBits B_front)[idx]'hidx = true → (i.val + idx) % S.p ≠ S.h.val) →
      ∃ steps i' B_back',
        IsOrdinary B_back' ∧
        tagStepN (24 * S.p) (buildP S w0) steps
          ((blocksWord (24 * S.p) (buildP S w0) (B_front ++ (.halt, varH) :: B_back)).drop
            (zOf S.p i)) =
        some ((blocksWord (24 * S.p) (buildP S w0) ((.halt, varH) :: B_back')).drop (zOf S.p i'))
  | [], B_back, i, _, hord_back, _ => ⟨0, i, B_back, hord_back, rfl⟩
  | (tk, var) :: rest, B_back, i, hord_front, hord_back, hnorefire => by
    have htk : tk ≠ .halt := hord_front (tk, var) (List.mem_cons_self ..)
    have hord_rest : IsOrdinary rest := fun b hb => hord_front b (List.mem_cons_of_mem _ hb)
    have hp : 0 < S.p := by have := S.hp; omega
    cases tk with
    | halt => exact (htk rfl).elim
    | pad1 =>
      obtain ⟨m, B_new, _, hord_new, _, hstep⟩ :=
        step_pad S w0 i .pad1 var (Or.inl rfl) (rest ++ (.halt, varH) :: B_back)
      have hord_back' : IsOrdinary (B_back ++ B_new) := isOrdinary_append.mpr ⟨hord_back, hord_new⟩
      have hnoref' : ∀ idx (hidx : idx < (decodeBits rest).length),
          (decodeBits rest)[idx]'hidx = true → (i.val + idx) % S.p ≠ S.h.val := by
        simpa [decodeBits] using hnorefire
      obtain ⟨steps, i', B_back', hord', hrest⟩ :=
        consume_front_before_halt S w0 varH rest (B_back ++ B_new) i hord_rest hord_back' hnoref'
      refine ⟨m + steps, i', B_back', hord', ?_⟩
      rw [tagStepN_add]
      have h1 : ((.pad1, var) :: rest) ++ (.halt, varH) :: B_back =
          (.pad1, var) :: (rest ++ (.halt, varH) :: B_back) := rfl
      rw [h1, hstep, Option.bind_some]
      have h2 : (rest ++ (.halt, varH) :: B_back) ++ B_new =
          rest ++ (.halt, varH) :: (B_back ++ B_new) := by simp [List.append_assoc]
      rw [h2]
      exact hrest
    | pad2 =>
      obtain ⟨m, B_new, _, hord_new, _, hstep⟩ :=
        step_pad S w0 i .pad2 var (Or.inr rfl) (rest ++ (.halt, varH) :: B_back)
      have hord_back' : IsOrdinary (B_back ++ B_new) := isOrdinary_append.mpr ⟨hord_back, hord_new⟩
      have hnoref' : ∀ idx (hidx : idx < (decodeBits rest).length),
          (decodeBits rest)[idx]'hidx = true → (i.val + idx) % S.p ≠ S.h.val := by
        simpa [decodeBits] using hnorefire
      obtain ⟨steps, i', B_back', hord', hrest⟩ :=
        consume_front_before_halt S w0 varH rest (B_back ++ B_new) i hord_rest hord_back' hnoref'
      refine ⟨m + steps, i', B_back', hord', ?_⟩
      rw [tagStepN_add]
      have h1 : ((.pad2, var) :: rest) ++ (.halt, varH) :: B_back =
          (.pad2, var) :: (rest ++ (.halt, varH) :: B_back) := rfl
      rw [h1, hstep, Option.bind_some]
      have h2 : (rest ++ (.halt, varH) :: B_back) ++ B_new =
          rest ++ (.halt, varH) :: (B_back ++ B_new) := by simp [List.append_assoc]
      rw [h2]
      exact hrest
    | bit0 =>
      obtain ⟨m, B_new, _, hord_new, _, hstep⟩ :=
        step_bit0 S w0 i var (rest ++ (.halt, varH) :: B_back)
      have hord_back' : IsOrdinary (B_back ++ B_new) := isOrdinary_append.mpr ⟨hord_back, hord_new⟩
      have hnoref' : ∀ idx (hidx : idx < (decodeBits rest).length),
          (decodeBits rest)[idx]'hidx = true → ((ctNext hp i).val + idx) % S.p ≠ S.h.val := by
        intro idx hidx htrue
        have hidx' : idx + 1 < (decodeBits ((.bit0, var) :: rest)).length := by
          simp [decodeBits]; omega
        have htrue' : (decodeBits ((.bit0, var) :: rest))[idx + 1]'hidx' = true := by
          simpa [decodeBits] using htrue
        have hne := hnorefire (idx + 1) hidx' htrue'
        have hmod : ((ctNext hp i).val + idx) % S.p = (i.val + (idx + 1)) % S.p := by
          simp only [ctNext]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
          omega
        rw [hmod]
        exact hne
      obtain ⟨steps, i', B_back', hord', hrest⟩ :=
        consume_front_before_halt S w0 varH rest (B_back ++ B_new) (ctNext hp i)
          hord_rest hord_back' hnoref'
      refine ⟨m + steps, i', B_back', hord', ?_⟩
      rw [tagStepN_add]
      have h1 : ((.bit0, var) :: rest) ++ (.halt, varH) :: B_back =
          (.bit0, var) :: (rest ++ (.halt, varH) :: B_back) := rfl
      rw [h1, hstep, Option.bind_some]
      have h2 : (rest ++ (.halt, varH) :: B_back) ++ B_new =
          rest ++ (.halt, varH) :: (B_back ++ B_new) := by simp [List.append_assoc]
      rw [h2]
      exact hrest
    | bit1 =>
      have hi_ne_h : i ≠ S.h := by
        intro heq
        have h0 : 0 < (decodeBits ((.bit1, var) :: rest)).length := by simp [decodeBits]
        have hne := hnorefire 0 h0 (by simp [decodeBits])
        rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at hne
        exact hne (congrArg Fin.val heq)
      obtain ⟨m, B_new, _, hord_new, _, hstep⟩ :=
        step_bit1_ne_h S w0 i hi_ne_h var (rest ++ (.halt, varH) :: B_back)
      have hord_back' : IsOrdinary (B_back ++ B_new) := isOrdinary_append.mpr ⟨hord_back, hord_new⟩
      have hnoref' : ∀ idx (hidx : idx < (decodeBits rest).length),
          (decodeBits rest)[idx]'hidx = true → ((ctNext hp i).val + idx) % S.p ≠ S.h.val := by
        intro idx hidx htrue
        have hidx' : idx + 1 < (decodeBits ((.bit1, var) :: rest)).length := by
          simp [decodeBits]; omega
        have htrue' : (decodeBits ((.bit1, var) :: rest))[idx + 1]'hidx' = true := by
          simpa [decodeBits] using htrue
        have hne := hnorefire (idx + 1) hidx' htrue'
        have hmod : ((ctNext hp i).val + idx) % S.p = (i.val + (idx + 1)) % S.p := by
          simp only [ctNext]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
          omega
        rw [hmod]
        exact hne
      obtain ⟨steps, i', B_back', hord', hrest⟩ :=
        consume_front_before_halt S w0 varH rest (B_back ++ B_new) (ctNext hp i)
          hord_rest hord_back' hnoref'
      refine ⟨m + steps, i', B_back', hord', ?_⟩
      rw [tagStepN_add]
      have h1 : ((.bit1, var) :: rest) ++ (.halt, varH) :: B_back =
          (.bit1, var) :: (rest ++ (.halt, varH) :: B_back) := rfl
      rw [h1, hstep, Option.bind_some]
      have h2 : (rest ++ (.halt, varH) :: B_back) ++ B_new =
          rest ++ (.halt, varH) :: (B_back ++ B_new) := by simp [List.append_assoc]
      rw [h2]
      exact hrest

theorem buildP_halts_iff (S : CyclicTagSource) (n : ℕ) :
    TagHalts (24 * S.p) (buildP S (S.w0 n)) ((buildP S (S.w0 n)).drop (2 * (24 * S.p - 1))) ↔
    CTReachesH (by have := S.hp; omega : 0 < S.p) S.α S.h (S.w0 n) := by
  have hp : 0 < S.p := by have := S.hp; omega
  constructor
  · intro hhalts
    by_contra hnot
    refine not_tagHalts_of_unbounded ?_ hhalts
    intro N
    obtain ⟨⟨i, w⟩, hct, _⟩ := S.nonhalt_inf n hnot N
    have hnofire : ∀ t' < N, ∀ v', ¬ CTFiresAt hp S.α S.h (S.w0 n) t' v' :=
      fun t' _ v' hf => hnot ⟨t', v', hf⟩
    obtain ⟨steps, B, hge, _, _, htag⟩ := simulate_no_fire S (S.w0 n) N i w hct hnofire
    exact ⟨steps, (blocksWord (24 * S.p) (buildP S (S.w0 n)) B).drop (zOf S.p i), hge, htag⟩
  · intro hreach
    classical
    have hex : ∃ t, ∃ v, CTFiresAt hp S.α S.h (S.w0 n) t v := hreach
    set t0 := Nat.find hex
    obtain ⟨v, hfire0⟩ := Nat.find_spec hex
    have hmin : ∀ t' < t0, ∀ v', ¬ CTFiresAt hp S.α S.h (S.w0 n) t' v' := by
      intro t' ht' v' hf
      exact Nat.find_min hex ht' ⟨v', hf⟩
    have hfirst : IsFirstFiring hp S.α S.h (S.w0 n) t0 v := ⟨hfire0, hmin⟩
    have hnoref := S.no_refire n t0 v hfirst
    obtain ⟨steps1, B, _, hordB, hdecB, htag1⟩ :=
      simulate_no_fire S (S.w0 n) t0 S.h (true :: v) hfire0 hmin
    rw [tagHalts_of_stepN htag1]
    obtain ⟨B_pads, var, B_tail, hpads, hord_t, hdec_t, hBeq⟩ :=
      split_first_bit B true v hordB hdecB
    simp only [↓reduceIte] at hBeq
    rw [hBeq]
    obtain ⟨steps2, B_tail', hord_t', hdec_t', hskip⟩ :=
      skip_pads_aux S (S.w0 n) S.h (.bit1, var) B_pads B_tail hpads hord_t
    rw [hdec_t] at hdec_t'
    rw [tagHalts_of_stepN hskip]
    obtain ⟨m3, B_pre, varH, B_post, _, hord_pre, hord_post, hdec_pre, _, hfireStep⟩ :=
      step_bit1_eq_h S (S.w0 n) var B_tail'
    rw [tagHalts_of_stepN hfireStep]
    have hassoc : B_tail' ++ B_pre ++ [(.halt, varH)] ++ B_post =
        (B_tail' ++ B_pre) ++ (.halt, varH) :: B_post := by simp [List.append_assoc]
    rw [hassoc]
    have hord_front : IsOrdinary (B_tail' ++ B_pre) := isOrdinary_append.mpr ⟨hord_t', hord_pre⟩
    have hdec_front : decodeBits (B_tail' ++ B_pre) = v := by
      rw [decodeBits_append, hdec_t', hdec_pre, List.append_nil]
    have hnoref_front :
        ∀ idx (hidx : idx < (decodeBits (B_tail' ++ B_pre)).length),
          (decodeBits (B_tail' ++ B_pre))[idx]'hidx = true →
          ((ctNext hp S.h).val + idx) % S.p ≠ S.h.val := by
      intro idx hidx htrue
      have hidx_v : idx < v.length := by rw [← hdec_front]; exact hidx
      have htrue_v : v[idx]'hidx_v = true := by
        simpa [hdec_front] using htrue
      have hmod : ((ctNext hp S.h).val + idx) % S.p = (S.h.val + 1 + idx) % S.p := by
        simp only [ctNext]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod]
      exact hnoref idx hidx_v htrue_v
    obtain ⟨steps4, i', B_back', hord_back', hconsume⟩ :=
      consume_front_before_halt S (S.w0 n) varH (B_tail' ++ B_pre) B_post (ctNext hp S.h)
        hord_front hord_post hnoref_front
    rw [tagHalts_of_stepN hconsume]
    obtain ⟨m5, z', hz'_lt, hz'_odd, hhaltStep⟩ := step_halt_block S (S.w0 n) i' varH B_back'
    rw [tagHalts_of_stepN hhaltStep]
    exact drain_odd_blocks S (S.w0 n) B_back' hord_back' m5 z' hz'_lt hz'_odd

end PCP4Refute.Part2
