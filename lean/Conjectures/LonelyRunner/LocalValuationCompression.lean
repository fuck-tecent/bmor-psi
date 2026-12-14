import Mathlib

namespace LocalRowProof

open Finset
variable {n f : ℕ} (F : Fin f → Fin n → ℤ)

def valAt (i : Fin f) (x : Fin n → ℤ) : ℤ := ∑ j, F i j * x j

def isLevel (q : ℕ) (y : ℤ) (a : ℕ) : Prop :=
  (q : ℤ) ^ a ∣ y ∧ ¬ (q : ℤ) ^ (a+1) ∣ y

def block {k : ℕ} (r : Fin k → Fin f) (c : Fin k → Fin n) :
    Matrix (Fin k) (Fin k) ℤ := fun i j => F (r i) (c j)

def allowed (D : ℤ) : Prop :=
  ∃ (k : ℕ) (r : Fin k ↪ Fin f) (c : Fin k ↪ Fin n), D = (block F r c).det

lemma blockOk {k : ℕ} (r : Fin k → Fin f) (c : Fin k → Fin n)
    (h : (block F r c).det ≠ 0) :
    Function.Injective r ∧ Function.Injective c := by
  constructor
  · intro i j hij
    by_contra hne
    apply h
    apply Matrix.det_zero_of_row_eq hne
    funext l
    exact congrArg (fun b => F b (c l)) hij
  · intro i j hij
    by_contra hne
    apply h
    apply Matrix.det_zero_of_column_eq hne
    intro l
    exact congrArg (F (r l)) hij

lemma isAllowed {k : ℕ} (r : Fin k → Fin f) (c : Fin k → Fin n)
    (h : (block F r c).det ≠ 0) : allowed F (block F r c).det := by
  obtain ⟨hr, hc⟩ := blockOk F r c h
  exact ⟨k, ⟨r, hr⟩, ⟨c, hc⟩, rfl⟩

-- A maximal nonzero minor on a row set kills all one-row extensions there.
lemma biggest (S : Fin f → Prop) :
    ∃ (k : ℕ) (r : Fin k → Fin f) (c : Fin k → Fin n),
      (∀ i, S (r i)) ∧ (block F r c).det ≠ 0 ∧
      ∀ i, S i → ∀ j, (block F (Fin.cons i r) (Fin.cons j c)).det = 0 := by
  classical
  let P (k : ℕ) := ∃ (r : Fin k → Fin f) (c : Fin k → Fin n),
    (∀ i, S (r i)) ∧ (block F r c).det ≠ 0
  let T := (range (f + 1)).filter P
  have hne : T.Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Fin.elim0, Fin.elim0,
      fun i => Fin.elim0 i, ?_⟩⟩
    simp
  let k := T.max' hne
  obtain ⟨r,c,hr,hdet⟩ := (mem_filter.mp (show k ∈ T from T.max'_mem hne)).2
  refine ⟨k,r,c,hr,hdet,?_⟩
  intro i hi j
  by_contra h
  have hk : k+1 ≤ f := by
    simpa using Fintype.card_le_of_injective _ (blockOk F _ _ h).1
  have hp : P (k+1) := by
    refine ⟨Fin.cons i r, Fin.cons j c, ?_, h⟩
    intro t
    cases t using Fin.cases with
    | zero => simpa using hi
    | succ t => simpa using hr t
  have hle : k+1 ≤ k := T.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
  omega

lemma evalSum {k : ℕ} (i : Fin f) (coeff : Fin k → ℤ) (w : Fin k → Fin n → ℤ) :
    valAt F i (fun j => ∑ l, coeff l * w l j) =
      ∑ l, coeff l * valAt F i (w l) := by
  simp only [valAt, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

-- Any linear combination of selected entries is evaluation at a single vector.
lemma rep {k : ℕ} (c : Fin k → Fin n) (b : Fin k → ℤ) :
    ∃ w : Fin n → ℤ, ∀ i, (∑ p, b p * F i (c p)) = valAt F i w := by
  refine ⟨fun j => ∑ p, b p * (if c p = j then (1 : ℤ) else 0), ?_⟩
  intro i
  rw [evalSum F i b (fun p j => if c p = j then (1 : ℤ) else 0)]
  simp [valAt]

-- The cofactor in the new column depends linearly on the new row.
lemma cofactorRep {k : ℕ} (r : Fin k → Fin f) (c : Fin k → Fin n) (t : Fin k) :
    ∃ w : Fin n → ℤ, ∀ i : Fin f,
      (-1 : ℤ) ^ (t.succ : ℕ) *
        (block F ((Fin.cons i r) ∘ t.succ.succAbove) c).det = valAt F i w := by
  cases k with
  | zero => exact Fin.elim0 t
  | succ k =>
    let b (p : Fin (k+1)) : ℤ :=
      (-1 : ℤ) ^ (t.succ : ℕ) * (-1 : ℤ) ^ (p : ℕ) *
        (block F (r ∘ t.succAbove) (c ∘ p.succAbove)).det
    obtain ⟨w, hw⟩ := rep F c b
    refine ⟨w, fun i => ?_⟩
    rw [← hw, Matrix.det_succ_row_zero, Finset.mul_sum]
    refine sum_congr rfl ?_
    intro p _
    have heq : (block F (Fin.cons i r ∘ t.succ.succAbove) c).submatrix
        Fin.succ p.succAbove = block F (r ∘ t.succAbove) (c ∘ p.succAbove) := by
      ext l m
      simp only [Matrix.submatrix_apply, block, Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]
    rw [heq]
    have he : block F (Fin.cons i r ∘ t.succ.succAbove) c 0 p = F i (c p) := by
      simp [block]
    rw [he]
    dsimp only [b]
    ring

def bigDet {k : ℕ} (r : Fin k → Fin f) (c : Fin k → Fin n) (i : Fin f) (j : Fin n) :=
  (block F (Fin.cons i r) (Fin.cons j c)).det

lemma expand {k : ℕ} (r : Fin k → Fin f) (c : Fin k → Fin n) :
    ∃ w : Fin k → Fin n → ℤ, ∀ i j, bigDet F r c i j =
      (block F r c).det * F i j + ∑ t, valAt F i (w t) * F (r t) j := by
  choose w hw using cofactorRep F r c
  refine ⟨w, fun i j => ?_⟩
  unfold bigDet
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  congr 1
  · have he : (block F (Fin.cons i r) (Fin.cons j c)).submatrix
        (0 : Fin (k+1)).succAbove Fin.succ = block F r c := by
      ext l m
      simp [block]
    rw [he]
    simp [block, mul_comm]
  · apply sum_congr rfl
    intro t _
    have he : (block F (Fin.cons i r) (Fin.cons j c)).submatrix t.succ.succAbove Fin.succ =
        block F (Fin.cons i r ∘ t.succ.succAbove) c := by
      ext l m
      simp [block]
    rw [he, ← hw t i]
    have hrow : block F (Fin.cons i r) (Fin.cons j c) t.succ 0 = F (r t) j := by
      simp [block]
    rw [hrow]
    ring

lemma dotDiff (i : Fin f) (x y : Fin n → ℤ) :
    valAt F i (fun j => x j - y j) = valAt F i x - valAt F i y := by
  simp only [valAt, mul_sub, sum_sub_distrib]

lemma dotScale (i : Fin f) (x : Fin n → ℤ) (m : ℤ) :
    valAt F i (fun j => m * x j) = m * valAt F i x := by
  simp only [valAt, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma dotLinear (i : Fin f) (x y : Fin n → ℤ) (m : ℤ) :
    valAt F i (fun j => x j + m * y j) = valAt F i x + m * valAt F i y := by
  simp only [valAt, mul_add, sum_add_distrib, Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma dotDiv (i : Fin f) (x : Fin n → ℤ) (m : ℤ) (h : ∀ j, m ∣ x j) :
    m ∣ valAt F i x :=
  Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _

-- The needed projection has no denominators. Its high rows agree after scaling
-- by a nonzero minor. Every common divisor of the high values divides its entries.
lemma projection (S : Fin f → Prop) :
    ∃ D : ℤ, D ≠ 0 ∧ allowed F D ∧ ∀ x : Fin n → ℤ,
      ∃ y : Fin n → ℤ, (∀ i, S i → valAt F i y = D * valAt F i x) ∧
        ∀ m : ℤ, (∀ i, S i → m ∣ valAt F i x) → ∀ j, m ∣ y j := by
  obtain ⟨k,r,c,hr,hd,hkill⟩ := biggest F S
  obtain ⟨w,hw⟩ := expand F r c
  refine ⟨_,hd,isAllowed F r c hd,?_⟩
  intro x
  let u := fun t => -valAt F (r t) x
  refine ⟨fun j => ∑ t, u t * w t j, ?_, ?_⟩
  · intro i hi
    have hz (j : Fin n) : (block F r c).det * F i j =
        -(∑ t, valAt F i (w t) * F (r t) j) := by
      have e := hw i j
      rw [show bigDet F r c i j = 0 from hkill i hi j] at e
      exact eq_neg_of_add_eq_zero_left e.symm
    rw [evalSum F i u w]
    calc
      _ = ∑ j, -(∑ t, valAt F i (w t) * F (r t) j) * x j := by
        rw [show (∑ t, u t * valAt F i (w t)) =
            ∑ t, ∑ j, -(F (r t) j * x j) * valAt F i (w t) by
          apply Finset.sum_congr rfl
          intro t _
          rw [← Finset.sum_mul, Finset.sum_neg_distrib]
          rfl]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
      _ = _ := by
        simp only [← hz]
        rw [show valAt F i x = ∑ j, F i j * x j from rfl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  · intro m hm j
    apply Finset.dvd_sum
    exact fun t _ => dvd_mul_of_dvd_left (dvd_neg.mpr (hm _ (hr t))) _

def spanRows (S : Fin f → Prop) :=
  Submodule.span ℚ {w : Fin n → ℚ | ∃ k : Fin f, S k ∧ w = fun j => (F k j : ℚ)}

lemma ann (S : Fin f → Prop) (i : Fin f) (x : Fin n → ℤ)
    (hmem : (fun j => (F i j : ℚ)) ∈ spanRows F S)
    (hx : ∀ l, S l → valAt F l x = 0) : valAt F i x = 0 := by
  have h : ∀ v ∈ spanRows F S, (∑ j, v j * (x j : ℚ)) = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l,hl,rfl⟩ := hv
      have he := hx l hl
      unfold valAt at he
      change (∑ j, (F l j : ℚ) * (x j : ℚ)) = 0
      exact_mod_cast he
    | zero => simp
    | add v z _ _ hv hz => simp [add_mul, sum_add_distrib, hv, hz]
    | smul b v _ hv => simp [mul_assoc, ← Finset.mul_sum, hv]
  unfold valAt
  exact_mod_cast h _ hmem

lemma extraColumn {k : ℕ} (r : Fin k → Fin f) (c : Fin k → Fin n)
    (S : Fin f → Prop) (hr : ∀ l, S (r l)) (hd : (block F r c).det ≠ 0)
    (i : Fin f) (hmem : (fun j => (F i j : ℚ)) ∉ spanRows F S) :
    ∃ j, bigDet F r c i j ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨w,hw⟩ := expand F r c
  let D := (block F r c).det
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast hd
  let b := fun t => -(valAt F i (w t) : ℚ) / (D : ℚ)
  have he : (fun j => (F i j : ℚ)) = ∑ t, b t • (fun j => (F (r t) j : ℚ)) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ hD
    rw [Finset.mul_sum]
    have hh : (D : ℚ) * F i j + ∑ t, (valAt F i (w t) : ℚ) * F (r t) j = 0 := by
      exact_mod_cast (hw i j).symm.trans (h j)
    rw [eq_neg_of_add_eq_zero_left hh, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [b]
    field_simp
  apply hmem
  rw [he]
  apply Submodule.sum_mem
  intro t _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r t, hr t, rfl⟩)

lemma detector {q : ℕ}
    (good : ∀ D, allowed F D → D ≠ 0 → ¬ (q : ℤ) ∣ D)
    (S : Fin f → Prop) (i : Fin f) (hmem : (fun j => (F i j : ℚ)) ∉ spanRows F S) :
    ∃ z : Fin n → ℤ, (∀ l, S l → valAt F l z = 0) ∧ ¬ (q : ℤ) ∣ valAt F i z := by
  obtain ⟨k,r,c,hr,hd,hkill⟩ := biggest F S
  obtain ⟨j,hj⟩ := extraColumn F r c S hr hd i hmem
  obtain ⟨w,hw⟩ := expand F r c
  let z : Fin n → ℤ := fun p =>
    (if p = j then (block F r c).det else 0) + ∑ t, F (r t) j * w t p
  have hval (l : Fin f) : valAt F l z = bigDet F r c l j := by
    rw [hw]
    have he : valAt F l z =
        valAt F l (fun p => if p = j then (block F r c).det else 0) +
        valAt F l (fun p => ∑ t, F (r t) j * w t p) := by
      simp only [z, valAt, mul_add, sum_add_distrib]
    rw [he, evalSum F l (fun t => F (r t) j) w]
    congr 1
    · simp [valAt, mul_comm]
    · exact sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨z,fun l hl => (hval l).trans (hkill l hl j),?_⟩
  rw [hval]
  exact good _ (isAllowed F _ _ hj) hj

variable {q a b : ℕ} {x y m : ℤ}

lemma lowerDiv (h : isLevel q x a) (hba : b ≤ a) :
    (q : ℤ) ^ b ∣ x := dvd_trans (pow_dvd_pow _ hba) h.1

lemma stepDiv (hq : Nat.Prime q) (hm : ¬ (q : ℤ) ∣ m) (h : isLevel q x a) :
    isLevel q (m * x) a := by
  refine ⟨dvd_mul_of_dvd_right h.1 _, ?_⟩
  intro bad
  obtain ⟨s,hs⟩ := h.1
  have hnz : (q : ℤ)^a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
  have hh : (q : ℤ) ∣ m * s := by
    apply (mul_dvd_mul_iff_left hnz).mp
    rw [← pow_succ, mul_left_comm, ← hs]
    exact bad
  have hqs := ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hh).resolve_left hm
  apply h.2
  rw [hs, pow_succ]
  exact mul_dvd_mul_left _ hqs

lemma perturb (h : isLevel q x a) (hy : (q : ℤ)^(a+1) ∣ y) :
    isLevel q (x+y) a := by
  refine ⟨dvd_add h.1 (dvd_trans (pow_dvd_pow _ (by omega : a ≤ a+1)) hy), ?_⟩
  intro hbad
  apply h.2
  simpa using dvd_sub hbad hy

lemma removePow (hq : Nat.Prime q) (h : isLevel q ((q : ℤ)^b * y) (b+a)) :
    isLevel q y a := by
  have hnz : (q : ℤ)^b ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
  unfold isLevel at h
  rw [Nat.add_assoc, pow_add, pow_add (q : ℤ) b, mul_dvd_mul_iff_left hnz,
    mul_dvd_mul_iff_left hnz] at h
  exact h

lemma detectUnit (hq : Nat.Prime q) (h : ¬ (q : ℤ) ∣ x) (a : ℕ) :
    isLevel q ((q : ℤ)^a * x) a := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero a (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0))]
  exact h

lemma smallFactor {H : ℕ} (hq : Nat.Prime q) (hD : x ≠ 0) (hH : x.natAbs ≤ H) :
    ∃ (s : ℕ) (m : ℤ), s ≤ Nat.log 2 H ∧ ¬ (q : ℤ) ∣ m ∧ x = (q : ℤ)^s * m := by
  classical
  have no : ¬ (q : ℤ) ^ (Nat.log 2 H + 1) ∣ x := by
    intro hx
    have hh := Int.natAbs_dvd_natAbs.mpr hx
    rw [Int.natAbs_pow, Int.natAbs_natCast] at hh
    have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) hh
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) H
    exact (not_lt_of_ge (hl.trans hH)) (hu.trans_le (Nat.pow_le_pow_left hq.two_le _))
  have ex : ∃ k : ℕ, ¬ (q : ℤ) ^ (k+1) ∣ x := ⟨_, no⟩
  let s := Nat.find ex
  have hs : s ≤ Nat.log 2 H := Nat.find_min' ex no
  have dvd : (q : ℤ) ^ s ∣ x := by
    by_cases e : s = 0
    · simp [e]
    by_contra he
    have h' : ¬ (q : ℤ) ^ ((s-1)+1) ∣ x := by rwa [Nat.sub_add_cancel (by omega)]
    have : s ≤ s - 1 := Nat.find_min' ex h'
    omega
  obtain ⟨m,hm⟩ := dvd
  refine ⟨s,m,hs,?_,hm⟩
  intro h
  apply Nat.find_spec ex
  change (q : ℤ)^(s+1) ∣ x
  rw [hm,pow_succ]
  exact mul_dvd_mul_left _ h

-- Dividing all coordinates by a common power commutes with each row.
lemma divVector {p : ℤ} (z : Fin n → ℤ) (hz : ∀ j, p ∣ z j) (i : Fin f) :
    p * valAt F i (fun j => z j / p) = valAt F i z := by
  rw [← dotScale]
  have he : (fun j => p * (z j / p)) = z := by
    funext j
    rw [mul_comm, Int.ediv_mul_cancel (hz j)]
  rw [he]

def realises (q : ℕ) (x : Fin n → ℤ) (a : Fin f → ℕ) : Prop :=
  ∀ i, isLevel q (valAt F i x) (a i)

def compareLevels (a b : Fin f → ℕ) : Prop := ∀ i j, a i ≤ a j ↔ b i ≤ b j

-- Close one empty layer. At a high row the correction has exactly one
-- power less, and on all lower rows it is invisible at their current precision.
lemma dropGap {H : ℕ} (hbound : ∀ D, allowed F D → D.natAbs ≤ H)
    (hq : q.Prime) (x : Fin n → ℤ) (a : Fin f → ℕ) (hx : realises F q x a)
    (t : ℕ) (ht : 1 + Nat.log 2 H ≤ t)
    (gap : ∀ i, a i < t → a i + (1 + Nat.log 2 H) < t) :
    ∃ y, realises F q y (fun i => if t ≤ a i then a i - 1 else a i) := by
  obtain ⟨D,hD,hallow,hproj⟩ := projection F (fun i => t ≤ a i)
  obtain ⟨s,m,hs,hm,hfac⟩ := smallFactor hq hD (hbound D hallow)
  obtain ⟨y,hy,hdiv⟩ := hproj x
  have hyt : ∀ j, (q : ℤ)^t ∣ y j :=
    hdiv _ (fun i hi => lowerDiv (hx i) hi)
  have hd : ∀ j, (q : ℤ)^(s+1) ∣ y j :=
    fun j => dvd_trans (pow_dvd_pow _ (by omega : s+1 ≤ t)) (hyt j)
  let z := fun j => y j / (q : ℤ)^(s+1)
  have hz (i) : (q : ℤ)^(s+1) * valAt F i z = valAt F i y := divVector F y hd i
  refine ⟨fun j => x j + 1 * z j, ?_⟩
  intro i
  rw [dotLinear,one_mul]
  dsimp only
  split
  · rename_i hi
    have he : (q : ℤ)^1 * valAt F i z = m * valAt F i x := by
      apply mul_left_cancel₀ (pow_ne_zero s (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0))
      rw [← mul_assoc, ← pow_add, hz, hy i hi, hfac, mul_assoc]
    have hlev : isLevel q (valAt F i z) (a i - 1) := by
      apply removePow (b := 1) hq
      rw [he, show 1 + (a i - 1) = a i by omega]
      exact stepDiv hq hm (hx i)
    rw [add_comm]
    apply perturb hlev
    exact lowerDiv (hx i) (by omega)
  · rename_i hi
    apply perturb (hx i)
    have hg := gap i (by omega)
    apply (mul_dvd_mul_iff_left (pow_ne_zero (s+1)
      (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0))).mp
    rw [← pow_add, hz]
    exact dvd_trans (pow_dvd_pow _ (by omega)) (dotDiv F i y _ hyt)

lemma dropAll (coord : ∀ j, ∃ i, ∀ k, F i k = if j = k then 1 else 0)
    (hq : q.Prime) (x : Fin n → ℤ) (a : Fin f → ℕ) (hx : realises F q x a)
    (hpos : ∀ i, 0 < a i) :
    ∃ y, realises F q y (fun i => a i - 1) := by
  have hd (j) : (q : ℤ) ∣ x j := by
    obtain ⟨i,hi⟩ := coord j
    have he := lowerDiv (hx i) (hpos i)
    simpa [valAt, hi] using he
  refine ⟨fun j => x j / (q : ℤ), ?_⟩
  intro i
  apply removePow (b := 1) hq
  rw [pow_one, divVector F x hd, show 1 + (a i - 1) = a i by have := hpos i; omega]
  exact hx i

-- Minimize the sum over all realizations of the same weak order.
lemma minimal (q : ℕ) (x : Fin n → ℤ) (a : Fin f → ℕ) (hx : realises F q x a) :
    ∃ (y : Fin n → ℤ) (b : Fin f → ℕ), realises F q y b ∧ compareLevels a b ∧
      ∀ (z : Fin n → ℤ) (e : Fin f → ℕ), realises F q z e → compareLevels b e →
      (∑ i, b i) ≤ ∑ i, e i := by
  classical
  have h : ∃ N : ℕ, ∃ (y : Fin n → ℤ) (b : Fin f → ℕ),
      realises F q y b ∧ compareLevels a b ∧ (∑ i, b i) = N :=
    ⟨_,x,a,hx,fun _ _ => Iff.rfl,rfl⟩
  obtain ⟨y,b,hy,hb,he⟩ := Nat.find_spec h
  refine ⟨y,b,hy,hb,?_⟩
  intro z e hz he'
  rw [he]
  exact Nat.find_min' h ⟨z,e,hz,fun i j => (hb i j).trans (he' i j),rfl⟩

lemma closeLevels {H : ℕ}
    (coord : ∀ j, ∃ i, ∀ k, F i k = if j = k then 1 else 0)
    (hbound : ∀ D, allowed F D → D.natAbs ≤ H)
    (hq : q.Prime) (x : Fin n → ℤ) (a : Fin f → ℕ) (hx : realises F q x a)
    (hmin : ∀ (z : Fin n → ℤ) (e : Fin f → ℕ), realises F q z e → compareLevels a e →
      (∑ i, a i) ≤ ∑ i, e i) :
    ∀ i, 0 < a i → ∃ j, a j < a i ∧ a i ≤ a j + (1 + Nat.log 2 H) := by
  classical
  intro i hi
  have hasZero : ∃ j, a j = 0 := by
    by_contra! h
    have hpos : ∀ j, 0 < a j := fun j => Nat.pos_of_ne_zero (h j)
    obtain ⟨z,hz⟩ := dropAll F coord hq x a hx hpos
    have he : compareLevels a (fun j => a j - 1) := by
      intro k l
      have := hpos k
      have := hpos l
      dsimp only
      omega
    have hlt : (∑ j, (a j - 1)) < ∑ j, a j :=
      sum_lt_sum (fun j _ => Nat.sub_le _ _) ⟨i,mem_univ _,by omega⟩
    exact (not_lt_of_ge (hmin z _ hz he)) hlt
  by_contra! gap
  obtain ⟨j,hj⟩ := hasZero
  have big := gap j (by omega)
  obtain ⟨z,hz⟩ := dropGap F hbound hq x a hx (a i) (by omega) gap
  let e := fun j => if a i ≤ a j then a j - 1 else a j
  have he : compareLevels a e := by
    intro k l
    have hk := gap k
    have hl := gap l
    dsimp [e]
    split <;> split <;> omega
  have hlt : (∑ j, e j) < ∑ j, a j := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · dsimp [e]
      split <;> omega
    · simp [e]
      omega
  exact (not_lt_of_ge (hmin z _ hz he)) hlt

lemma rankBound (a : Fin f → ℕ) (B : ℕ)
    (close : ∀ i, 0 < a i → ∃ j, a j < a i ∧ a i ≤ a j + B) :
    ∀ i, a i < 1 + (f - 1) * B := by
  let low := fun i => univ.filter (fun j => a j < a i)
  have h : ∀ m, ∀ i, a i = m → a i ≤ (low i).card * B := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i he
      by_cases h0 : a i = 0
      · omega
      obtain ⟨j,hj,hb⟩ := close i (by omega)
      have hs : low j ⊆ low i := by
        intro l hl
        exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hl).2 hj⟩
      have hlt : low j ⊂ low i := (ssubset_iff_of_subset hs).mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,by simp [low]⟩
      have hr := Nat.mul_le_mul_right B (show (low j).card + 1 ≤ (low i).card from card_lt_card hlt)
      rw [Nat.add_mul, one_mul] at hr
      have := ih (a j) (by omega) j rfl
      omega
  intro i
  have hs : low i ⊂ univ := filter_ssubset.mpr ⟨i,mem_univ _,lt_irrefl _⟩
  have hl := card_lt_card hs
  rw [card_univ,Fintype.card_fin] at hl
  have hb := Nat.mul_le_mul_right B (show (low i).card ≤ f - 1 by omega)
  have := h _ i rfl
  omega

lemma truncateLevel {K : ℕ} (hq : q.Prime) (x : Fin n → ℤ) (a : Fin f → ℕ)
    (hx : realises F q x a) (hb : ∀ i, a i < K) :
    ∃ y : Fin n → ℤ, (∀ j, 0 ≤ y j ∧ y j < (q : ℤ)^K) ∧ realises F q y a := by
  let m := (q : ℤ)^K
  have hm : 0 < m := pow_pos (by exact_mod_cast hq.pos) K
  let z := fun j => x j / m
  let y := fun j => x j % m
  have he : y = fun j => x j + (-m) * z j := by
    funext j
    simp [y, z, Int.emod_def, sub_eq_add_neg]
  refine ⟨y,fun j => ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩,?_⟩
  intro i
  rw [he, dotLinear]
  apply perturb (hx i)
  apply dvd_mul_of_dvd_left
  exact dvd_neg.mpr (pow_dvd_pow _ (hb i))

lemma compression {H : ℕ}
    (coord : ∀ j, ∃ i, ∀ k, F i k = if j = k then 1 else 0)
    (hbound : ∀ D, allowed F D → D.natAbs ≤ H)
    (hq : q.Prime) (x : Fin n → ℤ) (a : Fin f → ℕ) (hx : realises F q x a) :
    let K := 1 + (f - 1) * (1 + Nat.log 2 H)
    ∃ (y : Fin n → ℤ) (b : Fin f → ℕ),
      (∀ j, 0 ≤ y j ∧ y j < (q : ℤ)^K) ∧
      (∀ i, b i < K ∧ isLevel q (valAt F i y) (b i)) ∧ compareLevels a b := by
  obtain ⟨z,b,hz,hb,hmin⟩ := minimal F q x a hx
  have hs := rankBound b _ (closeLevels F coord hbound hq z b hz hmin)
  obtain ⟨y,hy,hlev⟩ := truncateLevel F hq z b hz hs
  exact ⟨y,b,hy,fun i => ⟨hs i,hlev i⟩,hb⟩

-- On a line of trial vectors each relevant row forbids at most one scalar.
lemma atMostOne (hq : q.Prime) (a : ℕ) (s t : ℤ)
    (hok : isLevel q s a ∨ isLevel q t a)
    (c d : Fin q) (hc : (q : ℤ)^(a+1) ∣ s + (c.val : ℤ)*t)
    (hd : (q : ℤ)^(a+1) ∣ s + (d.val : ℤ)*t) : c = d := by
  apply Fin.ext
  by_contra hne
  have hnd : ¬ (q : ℤ) ∣ (c.val : ℤ) - d.val := by
    intro h
    have hp : 0 < ((c.val : ℤ) - d.val).natAbs := by omega
    have := Nat.le_of_dvd hp (Int.natCast_dvd.mp h)
    omega
  rcases hok with h | h
  · apply (stepDiv hq hnd h).2
    rw [show ((c.val : ℤ) - d.val)*s =
      (c.val : ℤ)*(s + (d.val : ℤ)*t) - (d.val : ℤ)*(s + (c.val : ℤ)*t) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hc _)
  · apply (stepDiv hq hnd h).2
    rw [show ((c.val : ℤ) - d.val)*t = (s + (c.val : ℤ)*t) - (s + (d.val : ℤ)*t) by ring]
    exact dvd_sub hc hd

lemma avoid (hq : q.Prime) (hfq : f < q) (a : Fin f → ℕ) (v : Fin f → Fin n → ℤ)
    (hdiv : ∀ i j, (q : ℤ)^(a j) ∣ valAt F j (v i))
    (hex : ∀ i, isLevel q (valAt F i (v i)) (a i)) :
    ∃ x : Fin n → ℤ, realises F q x a := by
  classical
  have build (T : Finset (Fin f)) : ∃ x : Fin n → ℤ,
      (∀ j, (q : ℤ)^(a j) ∣ valAt F j x) ∧
      ∀ j ∈ T, isLevel q (valAt F j x) (a j) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp [valAt], by simp⟩
    | @insert i T _ ih =>
      obtain ⟨x,hx,hgood⟩ := ih
      let z (c : Fin q) : Fin n → ℤ := fun l => x l + (c.val : ℤ) * v i l
      have lower (c : Fin q) (j : Fin f) : (q : ℤ)^a j ∣ valAt F j (z c) := by
        dsimp only [z]
        rw [dotLinear]
        exact dvd_add (hx j) (dvd_mul_of_dvd_right (hdiv i j) _)
      by_contra hn
      have bad (c : Fin q) : ∃ j ∈ insert i T,
          (q : ℤ)^(a j+1) ∣ valAt F j (z c) := by
        by_contra! hh
        exact hn ⟨z c,lower c,fun j hj => ⟨lower c j,hh j hj⟩⟩
      choose J hJ hbad using bad
      have hcard : Fintype.card (Fin f) < Fintype.card (Fin q) := by simpa using hfq
      obtain ⟨c,d,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt J hcard
      apply hne
      have hc := hbad c
      have hd := hbad d
      rw [← heq] at hd
      dsimp only [z] at hc hd
      rw [dotLinear] at hc hd
      refine atMostOne hq _ _ _ ?_ c d hc hd
      rcases mem_insert.mp (hJ c) with h | h
      · right
        rw [h]
        exact hex i
      · exact Or.inl (hgood _ h)
  obtain ⟨x,_,h⟩ := build univ
  exact ⟨x,fun j => h j (mem_univ _)⟩

lemma criterion (hq : q.Prime) (hfq : f < q)
    (good : ∀ D, allowed F D → D ≠ 0 → ¬ (q : ℤ) ∣ D) (a : Fin f → ℕ) :
    (∃ x, realises F q x a) ↔
    (∀ i, (fun j => (F i j : ℚ)) ∉ spanRows F (fun k => a i < a k)) := by
  constructor
  · rintro ⟨x,hx⟩ i hm
    obtain ⟨D,hd,ha,hproj⟩ := projection F (fun k => a i < a k)
    obtain ⟨y,he,hy⟩ := hproj x
    have hh := ann F _ i (fun j => D * x j - y j) hm (by
      intro l hl
      rw [dotDiff, dotScale, he l hl, sub_self])
    rw [dotDiff,dotScale,sub_eq_zero] at hh
    apply (stepDiv hq (good D ha hd) (hx i)).2
    rw [hh]
    exact dotDiv F i y _ (hy _ (fun l hl => lowerDiv (hx l) hl))
  · intro hmem
    choose w hw hval using fun i => detector F good _ i (hmem i)
    refine avoid F hq hfq a (fun i j => (q : ℤ)^(a i) * w i j) ?_ ?_
    · intro i j
      rw [dotScale]
      by_cases h : a i < a j
      · rw [hw i j h, mul_zero]
        exact dvd_zero _
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt h)) _
    · intro i
      rw [dotScale]
      exact detectUnit hq (hval i) (a i)

end LocalRowProof

open LocalRowProof

theorem Conjectures.LonelyRunner.LocalValuationCompression : (by
  classical
  exact ∀ (n f H : ℕ) (F : Fin f → Fin n → ℤ), 0 < n → 0 < H →
    (∀ i, ∃ j, F i j ≠ 0) →
    (∀ j, ∃ i, ∀ k, F i k = if j = k then 1 else 0) →
    let minor : (k : ℕ) → (Fin k ↪ Fin f) → (Fin k ↪ Fin n) → ℤ :=
      fun k r c => Matrix.det (fun i j : Fin k => F (r i) (c j))
    (∀ k (r : Fin k ↪ Fin f) (c : Fin k ↪ Fin n), (minor k r c).natAbs ≤ H) →
    let dot : Fin f → (Fin n → ℤ) → ℤ := fun i x => ∑ j, F i j * x j
    let ord : ℕ → ℤ → ℕ → Prop := fun q y a =>
      ((q : ℤ)^a ∣ y) ∧ ¬ ((q : ℤ)^(a+1) ∣ y)
    let K := 1 + (f - 1) * (1 + Nat.log 2 H)
    (∀ (q : ℕ) (x : Fin n → ℤ) (a : Fin f → ℕ), Nat.Prime q →
      (∀ i, ord q (dot i x) (a i)) →
      ∃ (y : Fin n → ℤ) (b : Fin f → ℕ),
        (∀ j, 0 ≤ y j ∧ y j < (q : ℤ)^K) ∧
        (∀ i, b i < K ∧ ord q (dot i y) (b i)) ∧
        (∀ i j, (a i ≤ a j ↔ b i ≤ b j))) ∧
    (∀ q : ℕ, Nat.Prime q → f < q →
      (∀ k (r : Fin k ↪ Fin f) (c : Fin k ↪ Fin n),
        minor k r c ≠ 0 → ¬ ((q : ℤ) ∣ minor k r c)) →
      ∀ a : Fin f → ℕ,
        ((∃ x : Fin n → ℤ, ∀ i, ord q (dot i x) (a i)) ↔
          (∀ i, (fun j : Fin n => (F i j : ℚ)) ∉
            Submodule.span ℚ {w : Fin n → ℚ |
              ∃ k : Fin f, a i < a k ∧ w = fun j => (F k j : ℚ)})))) := by
  classical
  intro n f H F _hn _hH _hnz coord minor bound dot ord K
  constructor
  · intro q x a hq hx
    have hbound : ∀ D, allowed F D → D.natAbs ≤ H := by
      rintro D ⟨k,r,c,rfl⟩
      exact bound k r c
    exact compression F coord hbound hq x a hx
  · intro q hq hfq hgood a
    have good : ∀ D, allowed F D → D ≠ 0 → ¬ (q : ℤ) ∣ D := by
      rintro D ⟨k,r,c,rfl⟩
      exact hgood k r c
    exact criterion F hq hfq good a
