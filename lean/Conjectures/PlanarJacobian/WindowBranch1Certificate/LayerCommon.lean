import Conjectures.PlanarJacobian.WindowBranch1Certificate.Frontend
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataAD

noncomputable section
open B1BranchRows B1Poly5 B1DataAD

namespace B1LayerCommon

structure LSpec where
  L : ℕ
  pLo : ℕ
  pLen : ℕ
  qLo : ℕ
  qLen : ℕ
  mLo : ℕ
  mLen : ℕ

def LSpec.nv (sp : LSpec) : ℕ := sp.pLen + sp.qLen

def spec1 : LSpec := ⟨1, 1, 8, 2, 11, 2, 18⟩
def spec2 : LSpec := ⟨2, 1, 8, 1, 12, 1, 19⟩
def spec3 : LSpec := ⟨3, 0, 8, 1, 12, 1, 19⟩
def spec4 : LSpec := ⟨4, 0, 7, 0, 12, 0, 19⟩
def spec5 : LSpec := ⟨5, 0, 6, 0, 11, 0, 18⟩
def spec6 : LSpec := ⟨6, 0, 5, 0, 10, 0, 17⟩
def spec7 : LSpec := ⟨7, 0, 4, 0, 9, 0, 16⟩

def lmatEntry (sp : LSpec) (r c : ℕ) : Q5 :=
  let m := sp.mLo + r
  if c < sp.pLen then
    let i := sp.pLo + c
    if i ≤ m + 1 then
      let j := m + 1 - i
      if 2 ≤ j ∧ j ≤ 12 then
        sc5 ((2 - (sp.L : ℤ)) * (j : ℤ) - 3 * (i : ℤ)) (Dint j)
      else zero5
    else zero5
  else if c < sp.nv then
    let j := sp.qLo + (c - sp.pLen)
    if j ≤ m + 1 then
      let i := m + 1 - j
      if 1 ≤ i ∧ i ≤ 8 then
        sc5 (2 * (j : ℤ) - (3 - (sp.L : ℤ)) * (i : ℤ)) (Aint i)
      else zero5
    else zero5
  else zero5

def isZero5 (a : Q5) : Bool :=
  (a.c0 == 0) && (a.c1 == 0) && (a.c2 == 0) && (a.c3 == 0) && (a.c4 == 0)

theorem eval5_eq_zero_of_isZero5 {R : Type*} [CommRing R] (a : Q5) (w : R)
    (h : isZero5 a = true) : eval5 a w = 0 := by
  dsimp only [isZero5] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  simp [eval5, h0, h1, h2, h3, h4]

def dotColAux (sp : LSpec) (c : ℕ) : ℕ → List Q5 → Q9
  | _, [] => zero9
  | r, a :: rest =>
    let b := lmatEntry sp r c
    if isZero5 b then dotColAux sp c (r + 1) rest
    else add9 (mul5 a b) (dotColAux sp c (r + 1) rest)

theorem eval9_dotColAux {R : Type*} [CommRing R] (sp : LSpec) (c : ℕ) (w : R) :
    ∀ (r0 : ℕ) (l : List Q5),
      eval9 (dotColAux sp c r0 l) w =
        ∑ k ∈ Finset.range l.length, eval5 (l.getD k zero5) w * eval5 (lmatEntry sp (r0 + k) c) w
  | r0, [] => by simp [dotColAux, eval9_zero9]
  | r0, a :: rest => by
    simp only [dotColAux, List.length_cons, Finset.sum_range_succ']
    have ih := eval9_dotColAux sp c w (r0 + 1) rest
    have hshift :
        ∑ k ∈ Finset.range rest.length,
          eval5 ((a :: rest).getD (k + 1) zero5) w * eval5 (lmatEntry sp (r0 + (k + 1)) c) w =
        ∑ k ∈ Finset.range rest.length,
          eval5 (rest.getD k zero5) w * eval5 (lmatEntry sp (r0 + 1 + k) c) w := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show r0 + (k + 1) = r0 + 1 + k by omega]
      rfl
    rw [hshift, ← ih]
    split_ifs with hz
    · have hb := eval5_eq_zero_of_isZero5 _ w hz
      simp [hb]
    · rw [eval9_add9, eval9_mul5]
      have h0 : (a :: rest).getD 0 zero5 = a := rfl
      rw [h0, Nat.add_zero]
      exact add_comm _ _

def subFcs (c : ℕ) : List (ℕ × Q5) → Q9 → Q9
  | [], acc => acc
  | (fc, a) :: rest, acc =>
    subFcs c rest (if c == fc then sub5 acc a else acc)

theorem eval9_subFcs {R : Type*} [CommRing R] (c : ℕ) (w : R) :
    ∀ (fcs : List (ℕ × Q5)) (acc : Q9),
      eval9 (subFcs c fcs acc) w =
        eval9 acc w - (fcs.map fun p => if c = p.1 then eval5 p.2 w else 0).sum
  | [], acc => by simp [subFcs]
  | (fc, a) :: rest, acc => by
    simp only [subFcs, List.map_cons, List.sum_cons]
    rw [eval9_subFcs c w rest]
    by_cases h : c = fc
    · simp only [h, beq_self_eq_true, ↓reduceIte, eval9_sub5]; ring
    · have hb : (c == fc) = false := beq_false_of_ne h
      simp only [hb, h, Bool.false_eq_true, ↓reduceIte]; ring

def checkOneCol (sp : LSpec) (prow : List Q5) (pc : Option ℕ) (dr : ℤ)
    (fcPairs : List (ℕ × Q5)) (c : ℕ) : Bool :=
  let target : ℤ := match pc with | some p => if c == p then dr else 0 | none => 0
  checkDivHw (subFcs c fcPairs (dotColAux sp c 0 prow)) target

def checkColsFrom (sp : LSpec) (prow : List Q5) (pc : Option ℕ) (dr : ℤ)
    (fcPairs : List (ℕ × Q5)) : ℕ → ℕ → Bool
  | _, 0 => true
  | c, n + 1 => checkOneCol sp prow pc dr fcPairs c && checkColsFrom sp prow pc dr fcPairs (c + 1) n

theorem checkOneCol_of_checkColsFrom (sp : LSpec) (prow : List Q5) (pc : Option ℕ) (dr : ℤ)
    (fcPairs : List (ℕ × Q5)) :
    ∀ (c0 n c : ℕ), c0 ≤ c → c < c0 + n →
      checkColsFrom sp prow pc dr fcPairs c0 n = true →
      checkOneCol sp prow pc dr fcPairs c = true
  | _, 0, _, _, hlt, _ => by omega
  | c0, n + 1, c, hle, hlt, h => by
    simp only [checkColsFrom, Bool.and_eq_true] at h
    by_cases heq : c = c0
    · exact heq ▸ h.1
    · exact checkOneCol_of_checkColsFrom sp prow pc dr fcPairs (c0 + 1) n c (by omega) (by omega) h.2

def checkPopRow (sp : LSpec) (prow : List Q5) (pc : ℕ) (dr : ℤ) (fcPairs : List (ℕ × Q5)) : Bool :=
  (prow.length == sp.mLen) && checkColsFrom sp prow (some pc) dr fcPairs 0 sp.nv

def checkCopRow (sp : LSpec) (cop : List Q5) : Bool :=
  (cop.length == sp.mLen) && checkColsFrom sp cop none 0 [] 0 sp.nv

theorem popRow_sound {R : Type*} [CommRing R] (sp : LSpec) (prow : List Q5) (pc : ℕ) (dr : ℤ)
    (fcPairs : List (ℕ × Q5)) (w : R) (hHw : Hw w = 0)
    (hchk : checkPopRow sp prow pc dr fcPairs = true)
    (hpc : pc < sp.nv)
    (hfcs : ∀ p ∈ fcPairs, p.1 < sp.nv)
    (x : ℕ → R) (rhs : ℕ → R)
    (hlin : ∀ r < sp.mLen,
      ∑ c ∈ Finset.range sp.nv, eval5 (lmatEntry sp r c) w * x c = rhs r) :
    (dr : R) * x pc + (fcPairs.map fun p => eval5 p.2 w * x p.1).sum =
      ∑ r ∈ Finset.range sp.mLen, eval5 (prow.getD r zero5) w * rhs r := by
  simp only [checkPopRow, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hlen, hcols⟩
  have hcol (c : ℕ) (hc : c < sp.nv) :
      ∑ r ∈ Finset.range sp.mLen, eval5 (prow.getD r zero5) w * eval5 (lmatEntry sp r c) w =
        (if c = pc then (dr : R) else 0) +
          (fcPairs.map fun p => if c = p.1 then eval5 p.2 w else 0).sum := by
    have h1 := checkOneCol_of_checkColsFrom sp prow (some pc) dr fcPairs 0 sp.nv c (Nat.zero_le _) (by omega) hcols
    dsimp only [checkOneCol] at h1
    have h2 := eval9_eq_of_checkDivHw _ _ w hHw h1
    rw [eval9_subFcs, eval9_dotColAux, hlen] at h2
    simp only [Nat.zero_add] at h2
    have ht : (((if c == pc then dr else 0 : ℤ) : R)) = (if c = pc then (dr : R) else 0) := by
      by_cases h : c = pc <;> simp [h]
    rw [ht] at h2
    linear_combination h2
  have hsum :
      ∑ r ∈ Finset.range sp.mLen, eval5 (prow.getD r zero5) w * rhs r =
        ∑ c ∈ Finset.range sp.nv,
          (∑ r ∈ Finset.range sp.mLen, eval5 (prow.getD r zero5) w * eval5 (lmatEntry sp r c) w) * x c := by
    calc
      ∑ r ∈ Finset.range sp.mLen, eval5 (prow.getD r zero5) w * rhs r
          = ∑ r ∈ Finset.range sp.mLen, eval5 (prow.getD r zero5) w *
              (∑ c ∈ Finset.range sp.nv, eval5 (lmatEntry sp r c) w * x c) := by
            apply Finset.sum_congr rfl; intro r hr
            rw [hlin r (Finset.mem_range.mp hr)]
      _ = ∑ r ∈ Finset.range sp.mLen, ∑ c ∈ Finset.range sp.nv,
            eval5 (prow.getD r zero5) w * eval5 (lmatEntry sp r c) w * x c := by
            apply Finset.sum_congr rfl; intro r _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
      _ = ∑ c ∈ Finset.range sp.nv, ∑ r ∈ Finset.range sp.mLen,
            eval5 (prow.getD r zero5) w * eval5 (lmatEntry sp r c) w * x c := Finset.sum_comm
      _ = _ := by
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.sum_mul]
  rw [hsum]
  have hrew :
      ∑ c ∈ Finset.range sp.nv,
        (∑ r ∈ Finset.range sp.mLen, eval5 (prow.getD r zero5) w * eval5 (lmatEntry sp r c) w) * x c =
      (∑ c ∈ Finset.range sp.nv, (if c = pc then (dr : R) else 0) * x c) +
      (∑ c ∈ Finset.range sp.nv,
        (fcPairs.map fun p => if c = p.1 then eval5 p.2 w else 0).sum * x c) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro c hc
    rw [hcol c (Finset.mem_range.mp hc), add_mul]
  rw [hrew]
  have hp1 : ∑ c ∈ Finset.range sp.nv, (if c = pc then (dr : R) else 0) * x c = (dr : R) * x pc := by
    rw [Finset.sum_eq_single pc]
    · simp
    · intro c _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_range.mpr hpc) h
  have hp2 : ∀ l : List (ℕ × Q5), (∀ p ∈ l, p.1 < sp.nv) →
      ∑ c ∈ Finset.range sp.nv, (l.map fun p => if c = p.1 then eval5 p.2 w else 0).sum * x c =
        (l.map fun p => eval5 p.2 w * x p.1).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hlt
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [ih (fun p hp => hlt p (List.mem_cons_of_mem hd hp))]
      congr 1
      rw [Finset.sum_eq_single hd.1]
      · simp
      · intro c _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (hlt hd List.mem_cons_self)) h
  rw [hp1, hp2 fcPairs hfcs]

theorem copRow_sound {R : Type*} [CommRing R] (sp : LSpec) (cop : List Q5) (w : R)
    (hHw : Hw w = 0) (hchk : checkCopRow sp cop = true)
    (x : ℕ → R) (rhs : ℕ → R)
    (hlin : ∀ r < sp.mLen,
      ∑ c ∈ Finset.range sp.nv, eval5 (lmatEntry sp r c) w * x c = rhs r) :
    ∑ r ∈ Finset.range sp.mLen, eval5 (cop.getD r zero5) w * rhs r = 0 := by
  simp only [checkCopRow, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hlen, hcols⟩
  have hcol (c : ℕ) (hc : c < sp.nv) :
      ∑ r ∈ Finset.range sp.mLen, eval5 (cop.getD r zero5) w * eval5 (lmatEntry sp r c) w = 0 := by
    have h1 := checkOneCol_of_checkColsFrom sp cop none 0 [] 0 sp.nv c (Nat.zero_le _) (by omega) hcols
    dsimp only [checkOneCol, subFcs] at h1
    have h2 := eval9_eq_of_checkDivHw _ 0 w hHw h1
    rw [eval9_dotColAux, hlen] at h2
    simpa only [Nat.zero_add, Int.cast_zero] using h2
  calc
    ∑ r ∈ Finset.range sp.mLen, eval5 (cop.getD r zero5) w * rhs r
        = ∑ r ∈ Finset.range sp.mLen, eval5 (cop.getD r zero5) w *
            (∑ c ∈ Finset.range sp.nv, eval5 (lmatEntry sp r c) w * x c) := by
          apply Finset.sum_congr rfl; intro r hr; rw [hlin r (Finset.mem_range.mp hr)]
    _ = ∑ r ∈ Finset.range sp.mLen, ∑ c ∈ Finset.range sp.nv,
          eval5 (cop.getD r zero5) w * eval5 (lmatEntry sp r c) w * x c := by
          apply Finset.sum_congr rfl; intro r _; rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c _; ring
    _ = ∑ c ∈ Finset.range sp.nv, ∑ r ∈ Finset.range sp.mLen,
          eval5 (cop.getD r zero5) w * eval5 (lmatEntry sp r c) w * x c := Finset.sum_comm
    _ = ∑ c ∈ Finset.range sp.nv,
          (∑ r ∈ Finset.range sp.mLen, eval5 (cop.getD r zero5) w * eval5 (lmatEntry sp r c) w) * x c := by
          apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]
    _ = 0 := by
          apply Finset.sum_eq_zero; intro c hc
          rw [hcol c (Finset.mem_range.mp hc), zero_mul]

-- Connect B1BranchRows.row p q L m to linear part + bilinear part!
def xVec {R : Type*} [CommRing R] (p q : ℕ → ℕ → R) (sp : LSpec) (c : ℕ) : R :=
  if c < sp.pLen then p sp.L (sp.pLo + c)
  else q sp.L (sp.qLo + (c - sp.pLen))

def bilSum {R : Type*} [CommRing R] (p q : ℕ → ℕ → R) (L m : ℕ) : R :=
  ∑ e ∈ ps1, ∑ f ∈ qs1,
    if e.2 + f.2 = m + 1 ∧ e.1 + f.1 = L ∧ 1 ≤ e.1 ∧ 1 ≤ f.1 then
      ((((2 : R) - e.1) * f.2 - ((3 : R) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2)
    else 0

theorem row_to_linear {K : Type*} [Field K] [CharZero K] (p q : ℕ → ℕ → K) (w : K)
    (sp : LSpec) (hL : 1 ≤ sp.L)
    (hpSpec : ∀ i, (sp.L, i) ∈ ps1 ↔ sp.pLo ≤ i ∧ i < sp.pLo + sp.pLen)
    (hqSpec : ∀ j, (sp.L, j) ∈ qs1 ↔ sp.qLo ≤ j ∧ j < sp.qLo + sp.qLen)
    (hA : ∀ i, 1 ≤ i → i ≤ 8 → p 0 i = eval5 (Aint i) w / 8788)
    (hD : ∀ j, 2 ≤ j → j ≤ 12 → q 0 j = eval5 (Dint j) w / 8788)
    (hrow : ∀ m, row p q sp.L m = 0)
    (r : ℕ) (_hr : r < sp.mLen) :
    ∑ c ∈ Finset.range sp.nv, eval5 (lmatEntry sp r c) w * xVec p q sp c =
      -(8788 : K) * bilSum p q sp.L (sp.mLo + r) := by
  classical
  let m := sp.mLo + r
  have h0 : row p q sp.L m = 0 := hrow m
  -- Split row p q sp.L m into (e.1 = sp.L, f.1 = 0) + (e.1 = 0, f.1 = sp.L) + (1 ≤ e.1 ∧ 1 ≤ f.1)!
  have hsplit :
      row p q sp.L m =
        (∑ e ∈ ps1, ∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = sp.L ∧ f.1 = 0 then
          ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) +
        (∑ e ∈ ps1, ∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = 0 ∧ f.1 = sp.L then
          ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) +
        bilSum p q sp.L m := by
    unfold row bilSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro f _
    by_cases hm : e.2 + f.2 = m + 1
    · by_cases hl : e.1 + f.1 = sp.L
      · by_cases he0 : e.1 = 0
        · have hfL : f.1 = sp.L := by omega
          have hL0 : sp.L ≠ 0 := by omega
          simp [hm, he0, hfL, hL0, hL0.symm]
        · by_cases hf0 : f.1 = 0
          · have heL : e.1 = sp.L := by omega
            have hL0 : sp.L ≠ 0 := by omega
            simp [hm, hf0, heL, hL0, hL0.symm]
          · have h1e : 1 ≤ e.1 := by omega
            have h1f : 1 ≤ f.1 := by omega
            simp [hm, hl, he0, hf0, h1e, h1f]
      · have h1 : ¬(e.1 = sp.L ∧ f.1 = 0) := by omega
        have h2 : ¬(e.1 = 0 ∧ f.1 = sp.L) := by omega
        simp [hm, hl, h1, h2]
    · simp [hm]
  -- Evaluate the first sum (e.1 = sp.L, f.1 = 0) = (1/8788) * sum_{c < pLen} lmatEntry * xVec!
  have hP0 : ∀ i, (0, i) ∈ ps1 ↔ 1 ≤ i ∧ i ≤ 8 := by
    intro i; simp only [ps1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hQ0 : ∀ j, (0, j) ∈ qs1 ↔ 2 ≤ j ∧ j ≤ 12 := by
    intro j; simp only [qs1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hsumP :
      (8788 : K) * (∑ e ∈ ps1, ∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = sp.L ∧ f.1 = 0 then
        ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) =
      ∑ c ∈ Finset.range sp.pLen, eval5 (lmatEntry sp r c) w * xVec p q sp c := by
    rw [Finset.mul_sum]
    have hinner : ∀ e ∈ ps1,
        (8788 : K) * (∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = sp.L ∧ f.1 = 0 then
          ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) =
        if e.1 = sp.L ∧ e.2 ≤ m + 1 ∧ 2 ≤ m + 1 - e.2 ∧ m + 1 - e.2 ≤ 12 then
          eval5 (sc5 ((2 - (sp.L : ℤ)) * ((m + 1 - e.2 : ℕ) : ℤ) - 3 * (e.2 : ℤ)) (Dint (m + 1 - e.2))) w *
            p sp.L e.2
        else 0 := by
      intro e _
      by_cases hcond : e.1 = sp.L ∧ e.2 ≤ m + 1 ∧ 2 ≤ m + 1 - e.2 ∧ m + 1 - e.2 ≤ 12
      · rcases hcond with ⟨heL, hle, hj2, hj12⟩
        have hmem : (0, m + 1 - e.2) ∈ qs1 := (hQ0 (m + 1 - e.2)).mpr ⟨hj2, hj12⟩
        rw [Finset.sum_eq_single (0, m + 1 - e.2)]
        · have heq : e.2 + (m + 1 - e.2) = m + 1 := by omega
          simp only [heq, heL, true_and, ↓reduceIte, hle, hj2, hj12, eval5_sc5]
          rw [hD (m + 1 - e.2) hj2 hj12]
          push_cast; field_simp; ring
        · intro f _ hne
          rw [ite_eq_right_iff]; rintro ⟨h1, _, h3⟩
          exact absurd (Prod.ext h3 (by omega)) hne
        · intro h; exact absurd hmem h
      · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim), Finset.sum_eq_zero, mul_zero]
        intro f hf
        rw [ite_eq_right_iff]; rintro ⟨h1, h2, h3⟩
        have hq : (0, f.2) ∈ qs1 := by rwa [← h3]
        have ⟨hj2, hj12⟩ := (hQ0 f.2).mp hq
        exact absurd ⟨h2, by omega, by omega, by omega⟩ hcond
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_filter_of_ne (p := fun e => e.1 = sp.L) (by
      intro e _ hne; by_contra h; exact hne (by simp [h]))]
    symm
    refine Finset.sum_nbij (fun c => (sp.L, sp.pLo + c)) ?_ ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_filter.mpr
        ⟨(hpSpec _).mpr ⟨Nat.le_add_right _ _, by have := Finset.mem_range.mp hc; omega⟩, rfl⟩
    · intro c1 _ c2 _ h; simp only [Prod.mk.injEq] at h; omega
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heP, heL⟩
      have he' : (sp.L, e.2) ∈ ps1 := heL ▸ heP
      have ⟨hlo, hhi⟩ := (hpSpec e.2).mp he'
      refine ⟨e.2 - sp.pLo, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only
      exact Prod.ext heL.symm (by omega)
    · intro c hc
      have hc' : c < sp.pLen := Finset.mem_range.mp hc
      simp only [lmatEntry, xVec, hc', ↓reduceIte, true_and]
      by_cases hcond : sp.pLo + c ≤ m + 1 ∧ 2 ≤ m + 1 - (sp.pLo + c) ∧ m + 1 - (sp.pLo + c) ≤ 12
      · rcases hcond with ⟨h1, h2, h3⟩
        simp [m, h1, h2, h3]
      · have h2 : ¬ (sp.pLo + c ≤ m + 1 ∧ 2 ≤ m + 1 - (sp.pLo + c) ∧ m + 1 - (sp.pLo + c) ≤ 12) := hcond
        rw [ite_eq_right_iff.mpr (fun h => (h2 h).elim)]
        split_ifs with hle hbd
        · exfalso; exact h2 ⟨hle, hbd.1, hbd.2⟩
        · simp [eval5_zero5]
        · simp [eval5_zero5]
  have hsumQ :
      (8788 : K) * (∑ e ∈ ps1, ∑ f ∈ qs1, if e.2 + f.2 = m + 1 ∧ e.1 = 0 ∧ f.1 = sp.L then
        ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) =
      ∑ c ∈ Finset.range sp.qLen,
        eval5 (lmatEntry sp r (sp.pLen + c)) w * xVec p q sp (sp.pLen + c) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hinner : ∀ f ∈ qs1,
        (8788 : K) * (∑ e ∈ ps1, if e.2 + f.2 = m + 1 ∧ e.1 = 0 ∧ f.1 = sp.L then
          ((((2 : K) - e.1) * f.2 - ((3 : K) - f.1) * e.2) * p e.1 e.2 * q f.1 f.2) else 0) =
        if f.1 = sp.L ∧ f.2 ≤ m + 1 ∧ 1 ≤ m + 1 - f.2 ∧ m + 1 - f.2 ≤ 8 then
          eval5 (sc5 (2 * (f.2 : ℤ) - (3 - (sp.L : ℤ)) * ((m + 1 - f.2 : ℕ) : ℤ)) (Aint (m + 1 - f.2))) w *
            q sp.L f.2
        else 0 := by
      intro f _
      by_cases hcond : f.1 = sp.L ∧ f.2 ≤ m + 1 ∧ 1 ≤ m + 1 - f.2 ∧ m + 1 - f.2 ≤ 8
      · rcases hcond with ⟨hfL, hle, hi1, hi8⟩
        have hmem : (0, m + 1 - f.2) ∈ ps1 := (hP0 (m + 1 - f.2)).mpr ⟨hi1, hi8⟩
        rw [Finset.sum_eq_single (0, m + 1 - f.2)]
        · have heq : (m + 1 - f.2) + f.2 = m + 1 := by omega
          simp only [heq, hfL, true_and, ↓reduceIte, hle, hi1, hi8, eval5_sc5]
          rw [hA (m + 1 - f.2) hi1 hi8]
          push_cast; field_simp; ring
        · intro e _ hne
          rw [ite_eq_right_iff]; rintro ⟨h1, h2, _⟩
          exact absurd (Prod.ext h2 (by omega)) hne
        · intro h; exact absurd hmem h
      · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim), Finset.sum_eq_zero, mul_zero]
        intro e he
        rw [ite_eq_right_iff]; rintro ⟨h1, h2, h3⟩
        have hp : (0, e.2) ∈ ps1 := by rwa [← h2]
        have ⟨hi1, hi8⟩ := (hP0 e.2).mp hp
        exact absurd ⟨h3, by omega, by omega, by omega⟩ hcond
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_filter_of_ne (p := fun f => f.1 = sp.L) (by
      intro f _ hne; by_contra h; exact hne (by simp [h]))]
    symm
    refine Finset.sum_nbij (fun c => (sp.L, sp.qLo + c)) ?_ ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_filter.mpr
        ⟨(hqSpec _).mpr ⟨Nat.le_add_right _ _, by have := Finset.mem_range.mp hc; omega⟩, rfl⟩
    · intro c1 _ c2 _ h; simp only [Prod.mk.injEq] at h; omega
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfQ, hfL⟩
      have hf' : (sp.L, f.2) ∈ qs1 := hfL ▸ hfQ
      have ⟨hlo, hhi⟩ := (hqSpec f.2).mp hf'
      refine ⟨f.2 - sp.qLo, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only
      exact Prod.ext hfL.symm (by omega)
    · intro c hc
      have hc' : c < sp.qLen := Finset.mem_range.mp hc
      have hnot : ¬ (sp.pLen + c < sp.pLen) := by omega
      have hlt : sp.pLen + c < sp.nv := by unfold LSpec.nv; omega
      simp only [lmatEntry, xVec, hnot, hlt, ↓reduceIte, Nat.add_sub_cancel_left, true_and]
      by_cases hcond : sp.qLo + c ≤ m + 1 ∧ 1 ≤ m + 1 - (sp.qLo + c) ∧ m + 1 - (sp.qLo + c) ≤ 8
      · rcases hcond with ⟨h1, h2, h3⟩
        simp [m, h1, h2, h3]
      · have h2 : ¬ (sp.qLo + c ≤ m + 1 ∧ 1 ≤ m + 1 - (sp.qLo + c) ∧ m + 1 - (sp.qLo + c) ≤ 8) := hcond
        rw [ite_eq_right_iff.mpr (fun h => (h2 h).elim)]
        split_ifs with hle hbd
        · exfalso; exact h2 ⟨hle, hbd.1, hbd.2⟩
        · simp [eval5_zero5]
        · simp [eval5_zero5]
  unfold LSpec.nv
  rw [Finset.sum_range_add, ← hsumP, ← hsumQ]
  rw [hsplit] at h0
  linear_combination 8788 * h0

end B1LayerCommon
