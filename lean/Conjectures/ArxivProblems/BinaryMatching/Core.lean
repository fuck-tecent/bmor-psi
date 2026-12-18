import Mathlib

/-
来源：GuillaumeBAUD-coder/open-math-agents，完整 BGS 证明；Apache-2.0。
变更：拆分模块、展开二元空间缩写、删除不符合平台静态规则的注释；数学内容保留。
-/
open scoped BigOperators

namespace OMA.BGS
abbrev BinaryField := ZMod 2
abbrev BinarySpace (s : ℕ) := Fin s → BinaryField
end OMA.BGS

namespace OMA.BGS

def dot2 {s : ℕ} (a b : BinarySpace s) : ZMod 2 :=
  ∑ r : Fin s, a r * b r

def symp {s : ℕ} (u v : BinarySpace s × BinarySpace s) : ZMod 2 :=
  dot2 u.2 v.1 + dot2 v.2 u.1

def sign2 (c : ZMod 2) : ℚ :=
  if c = 0 then 1 else -1

lemma zz05 (c : ZMod 2) : c + c = 0 := by
  fin_cases c <;> decide

lemma zz0g (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

lemma zz0r {s : ℕ} (x : BinarySpace s) : x + x = 0 := by
  ext r; exact zz05 (x r)

lemma zz0y {s : ℕ} (b : BinarySpace s) : dot2 0 b = 0 := by
  simp [dot2]

lemma dot2_zero_right {s : ℕ} (a : BinarySpace s) : dot2 a 0 = 0 := by
  simp [dot2]

lemma zz2e {s : ℕ} (a₁ a₂ b : BinarySpace s) : dot2 (a₁ + a₂) b = dot2 a₁ b + dot2 a₂ b := by
  simp [dot2, add_mul, Finset.sum_add_distrib]

lemma zz1m {s : ℕ} (a b₁ b₂ : BinarySpace s) : dot2 a (b₁ + b₂) = dot2 a b₁ + dot2 a b₂ := by
  simp [dot2, mul_add, Finset.sum_add_distrib]

lemma dot2_comm {s : ℕ} (a b : BinarySpace s) : dot2 a b = dot2 b a := by
  simp [dot2, mul_comm]

lemma zz19 {s : ℕ} (j : Fin s) (x : BinarySpace s) : dot2 (Pi.single j 1) x = x j := by
  simp [dot2, Pi.single_apply]

lemma dot2_single_right {s : ℕ} (x : BinarySpace s) (j : Fin s) : dot2 x (Pi.single j 1) = x j := by
  rw [dot2_comm, zz19]

lemma symp_symm {s : ℕ} (u v : BinarySpace s × BinarySpace s) : symp u v = symp v u := by
  simp [symp, add_comm]

lemma symp_self {s : ℕ} (u : BinarySpace s × BinarySpace s) : symp u u = 0 := by
  exact zz05 (dot2 u.2 u.1)

lemma symp_zero_right {s : ℕ} (u : BinarySpace s × BinarySpace s) : symp u 0 = 0 := by
  simp [symp, zz0y, dot2_zero_right]

lemma zz2c {s : ℕ} (u₁ u₂ v : BinarySpace s × BinarySpace s) :
    symp (u₁ + u₂) v = symp u₁ v + symp u₂ v := by
  simp only [symp, Prod.fst_add, Prod.snd_add, zz2e, zz1m]
  ring

lemma zz0s {s : ℕ} (u v₁ v₂ : BinarySpace s × BinarySpace s) :
    symp u (v₁ + v₂) = symp u v₁ + symp u v₂ := by
  rw [symp_symm, zz2c, symp_symm v₁, symp_symm v₂]

lemma zz2b {s : ℕ} (δ a β : BinarySpace s) : symp (δ, 0) (a, β) = dot2 β δ := by
  simp [symp, zz0y]

lemma sign2_zero : sign2 0 = 1 := by decide
lemma sign2_one : sign2 1 = -1 := by decide

lemma sign2_add (a b : ZMod 2) : sign2 (a + b) = sign2 a * sign2 b := by
  rcases zz0g a with rfl | rfl <;>
    rcases zz0g b with rfl | rfl <;>
    simp [sign2_zero, sign2_one, zz05]

lemma zz0l (a : ZMod 2) : sign2 a = 1 ∨ sign2 a = -1 := by
  rcases zz0g a with rfl | rfl <;> simp [sign2_zero, sign2_one]

lemma zz13 {s : ℕ} {v : BinarySpace s} (hv : v ≠ 0) :
    (Finset.univ.filter fun j : Fin s => v j ≠ 0).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hv; ext j
  have hj : j ∉ Finset.univ.filter (fun j : Fin s => v j ≠ 0) := by rw [h]; simp
  simpa using hj

def vecHeight {s : ℕ} (v : BinarySpace s) (hv : v ≠ 0) : Fin s :=
  (Finset.univ.filter fun j : Fin s => v j ≠ 0).max' (zz13 hv)

lemma zz11 {s : ℕ} {v : BinarySpace s} (hv : v ≠ 0) : v (vecHeight v hv) = 1 := by
  have hmem := Finset.max'_mem (Finset.univ.filter fun j : Fin s => v j ≠ 0)
    (zz13 hv)
  have hne : v (vecHeight v hv) ≠ 0 := (Finset.mem_filter.1 hmem).2
  rcases zz0g (v (vecHeight v hv)) with h0 | h1
  · exact (hne h0).elim
  · exact h1

lemma zz09 {s : ℕ} {v : BinarySpace s} (hv : v ≠ 0)
    {m : Fin s} (hm : vecHeight v hv < m) : v m = 0 := by
  by_contra hne
  have hle : m ≤ vecHeight v hv :=
    Finset.le_max' _ m (Finset.mem_filter.2 ⟨Finset.mem_univ m, hne⟩)
  exact not_lt.2 hle hm

lemma zz1d {s : ℕ} {u w : BinarySpace s} (hu : u ≠ 0) (hw : w ≠ 0)
    (heq : vecHeight u hu = vecHeight w hw) {m : Fin s} (hm : vecHeight u hu ≤ m) :
    (u + w) m = 0 := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simp only [Pi.add_apply, zz11 hu]
    rw [heq, zz11 hw]
    exact zz05 1
  · simp [zz09 hu hlt, zz09 hw (heq ▸ hlt)]

def IsEvenBasis {s : ℕ} {ι : Type*} [Fintype ι] (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) : Prop :=
  ∀ j : Fin s, Even (Finset.univ.filter fun i : ι => vecHeight (d i) (hd i) = j).card

def eLast {s : ℕ} (hs : 1 ≤ s) : BinarySpace s :=
  Pi.single ⟨s - 1, by omega⟩ 1

def eta {s : ℕ} {ι : Type*} (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) (i : ι) : BinarySpace s :=
  Pi.single (vecHeight (d i) (hd i)) 1

lemma dot2_eta_self {s : ℕ} {ι : Type*} (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) (i : ι) :
    dot2 (eta d hd i) (d i) = 1 := by
  simp [eta, zz19, zz11 (hd i)]

lemma zz1f {s : ℕ} (hs : 1 ≤ s) : dot2 (eLast hs) (eLast hs) = 1 := by
  simp [eLast, zz19]

lemma sum_eta_eq_zero {s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) (heven : IsEvenBasis d hd) :
    ∑ i : ι, eta d hd i = 0 := by
  ext j
  rw [Finset.sum_apply, Pi.zero_apply]
  have hrew : (∑ i : ι, eta d hd i j) =
      ((Finset.univ.filter fun i : ι => vecHeight (d i) (hd i) = j).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : vecHeight (d i) (hd i) = j
    · simp [eta, h]
    · simp [eta, h, Ne.symm h]
  rw [hrew]
  obtain ⟨k, hk⟩ := heven j
  rw [hk, Nat.cast_add, zz05]

def bClass {s : ℕ} {ι : Type*} (hs : 1 ≤ s) (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) (i : ι) :
    BinarySpace s × BinarySpace s :=
  (eLast hs + d i, eLast hs + eta d hd i)

def bSum {α : Type*} {s : ℕ} (b : α → BinarySpace s × BinarySpace s) (S : Finset α) : BinarySpace s × BinarySpace s :=
  ∑ i ∈ S, b i

lemma zz24 {α : Type*} {s : ℕ} (b : α → BinarySpace s × BinarySpace s) (a : α) : bSum b {a} = b a := by
  simp [bSum]

lemma bSum_union {α : Type*} [DecidableEq α] {s : ℕ} (b : α → BinarySpace s × BinarySpace s)
    {S₁ S₂ : Finset α} (h : Disjoint S₁ S₂) :
    bSum b (S₁ ∪ S₂) = bSum b S₁ + bSum b S₂ := by
  simp [bSum, Finset.sum_union h]

lemma bSum_univ_eq_zero {s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hs : 1 ≤ s) (hcard : Even (Fintype.card ι))
    (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    (hsum : ∑ i : ι, d i = 0) (heven : IsEvenBasis d hd) :
    bSum (bClass hs d hd) Finset.univ = (0, 0) := by
  have hev_vec : ∀ x : BinarySpace s, (Fintype.card ι : ℕ) • x = 0 := fun x => by
    obtain ⟨k, hk⟩ := hcard
    rw [hk, add_nsmul, zz0r]
  apply Prod.ext
  · rw [bSum, Prod.fst_sum]
    simp [bClass, Finset.sum_add_distrib, hev_vec, hsum]
  · rw [bSum, Prod.snd_sum]
    simp [bClass, Finset.sum_add_distrib, hev_vec, sum_eta_eq_zero d hd heven]

def WMat {s : ℕ} (a β : BinarySpace s) : Matrix (BinarySpace s) (BinarySpace s) ℚ :=
  fun x y => if y = x + a then sign2 (dot2 β x) else 0

def J0Mat {s : ℕ} (hs : 1 ≤ s) : Matrix (BinarySpace s) (BinarySpace s) ℚ :=
  WMat (eLast hs) (eLast hs)

def JMat {s : ℕ} {ι : Type*} (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) (i : ι) :
    Matrix (BinarySpace s) (BinarySpace s) ℚ :=
  WMat (d i) (eta d hd i)

def BMat {s : ℕ} {ι : Type*} (hs : 1 ≤ s) (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) (i : ι) :
    Matrix (BinarySpace s) (BinarySpace s) ℚ :=
  -(J0Mat hs * JMat d hd i)

def BWord {s : ℕ} {ι : Type*} (hs : 1 ≤ s) (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    (w : List ι) : Matrix (BinarySpace s) (BinarySpace s) ℚ :=
  (w.map (BMat hs d hd)).prod

def IsSignedTrans {s : ℕ} (X : Matrix (BinarySpace s) (BinarySpace s) ℚ) (κ : BinarySpace s × BinarySpace s) : Prop :=
  ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ X = ε • WMat κ.1 κ.2

lemma WMat_zero {s : ℕ} : WMat (0 : BinarySpace s) 0 = (1 : Matrix (BinarySpace s) (BinarySpace s) ℚ) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [WMat, zz0y, sign2_zero]
  · simp [WMat, h, Ne.symm h]

lemma WMat_mul {s : ℕ} (a β c γ : BinarySpace s) :
    WMat a β * WMat c γ = sign2 (dot2 γ a) • WMat (a + c) (β + γ) := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum : (∑ z : BinarySpace s, WMat a β x z * WMat c γ z y) =
      sign2 (dot2 β x) * WMat c γ (x + a) y := by
    rw [Finset.sum_eq_single (x + a)]
    · simp [WMat]
    · intro z _ hz; simp [WMat, hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  by_cases h : y = x + (a + c)
  · have h' : y = x + a + c := by rw [h, add_assoc]
    simp only [WMat, if_pos h, if_pos h', zz2e, zz1m, sign2_add]
    ring
  · have h' : y ≠ x + a + c := fun h1 => h (by rw [h1, add_assoc])
    simp [WMat, h, h']

lemma WMat_comm {s : ℕ} (a β c γ : BinarySpace s) :
    WMat a β * WMat c γ = sign2 (symp (a, β) (c, γ)) • (WMat c γ * WMat a β) := by
  rw [WMat_mul, WMat_mul, add_comm c a, add_comm γ β, smul_smul, ← sign2_add]
  congr 2
  rw [symp, add_comm (dot2 β c) (dot2 γ a), add_assoc, zz05, add_zero]

lemma IsSignedTrans.mul {s : ℕ} {X Y : Matrix (BinarySpace s) (BinarySpace s) ℚ} {κ₁ κ₂ : BinarySpace s × BinarySpace s}
    (hX : IsSignedTrans X κ₁) (hY : IsSignedTrans Y κ₂) :
    IsSignedTrans (X * Y) (κ₁ + κ₂) := by
  rcases hX with ⟨ε₁, hε₁, rfl⟩
  rcases hY with ⟨ε₂, hε₂, rfl⟩
  refine ⟨ε₁ * ε₂ * sign2 (dot2 κ₂.2 κ₁.1), ?_, ?_⟩
  · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;>
      rcases zz0l (dot2 κ₂.2 κ₁.1) with h | h <;> simp [h]
  · rw [Matrix.smul_mul, Matrix.mul_smul, WMat_mul, smul_smul, smul_smul]
    rfl

lemma IsSignedTrans.comm {s : ℕ} {X Y : Matrix (BinarySpace s) (BinarySpace s) ℚ} {κ₁ κ₂ : BinarySpace s × BinarySpace s}
    (hX : IsSignedTrans X κ₁) (hY : IsSignedTrans Y κ₂) :
    X * Y = sign2 (symp κ₁ κ₂) • (Y * X) := by
  rcases hX with ⟨ε₁, _, rfl⟩
  rcases hY with ⟨ε₂, _, rfl⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    WMat_comm κ₁.1 κ₁.2 κ₂.1 κ₂.2, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1; ring

lemma zz2i {s : ℕ} {β : BinarySpace s} (hβ : β ≠ 0) :
    ∑ x : BinarySpace s, sign2 (dot2 β x) = 0 := by
  have hex : ∃ j : Fin s, β j ≠ 0 := by
    by_contra hall; push Not at hall; exact hβ (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hj1 : β j = 1 := by
    rcases zz0g (β j) with h0 | h1
    · exact (hj h0).elim
    · exact h1
  let e : BinarySpace s := Pi.single j 1
  have hdot : dot2 β e = 1 := by simp [e, dot2_single_right, hj1]
  have hshift : (∑ x : BinarySpace s, sign2 (dot2 β x)) = ∑ x : BinarySpace s, sign2 (dot2 β (x + e)) := by
    exact (Equiv.sum_comp (Equiv.addRight e) (fun x => sign2 (dot2 β x))).symm
  have hneg : (∑ x : BinarySpace s, sign2 (dot2 β (x + e))) = -∑ x : BinarySpace s, sign2 (dot2 β x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [zz1m, hdot, sign2_add, sign2_one, mul_neg_one]
  linarith

lemma trace_WMat {s : ℕ} (a β : BinarySpace s) :
    Matrix.trace (WMat a β) = if (a, β) = (0, 0) then (2 ^ s : ℚ) else 0 := by
  rw [Matrix.trace]
  by_cases ha : a = 0
  · subst ha
    by_cases hβ : β = 0
    · subst hβ
      simp only [Matrix.diag_apply, WMat, add_zero, ↓reduceIte, zz0y, sign2_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard : Fintype.card (BinarySpace s) = 2 ^ s := by
        simp [BinarySpace, BinaryField, ZMod.card]
      rw [hcard]; norm_cast
    · simp only [Prod.mk.injEq, true_and, hβ, ↓reduceIte, Matrix.diag_apply, WMat, add_zero]
      exact zz2i hβ
  · have hpair : (a, β) ≠ (0, 0) := fun h => ha (congrArg Prod.fst h)
    simp only [hpair, ↓reduceIte, Matrix.diag_apply, WMat]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : x ≠ x + a := fun h => ha (by simpa using h.symm)
    simp [hne]

lemma zz2h {s : ℕ} {X : Matrix (BinarySpace s) (BinarySpace s) ℚ} {κ : BinarySpace s × BinarySpace s}
    (hX : IsSignedTrans X κ) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      Matrix.trace X = if κ = (0, 0) then ε * (2 ^ s : ℚ) else 0 := by
  rcases hX with ⟨ε, hε, rfl⟩
  refine ⟨ε, hε, ?_⟩
  rw [Matrix.trace_smul, smul_eq_mul, trace_WMat]
  split_ifs <;> simp

lemma J0Mat_mul_self {s : ℕ} (hs : 1 ≤ s) :
    J0Mat hs * J0Mat hs = -(1 : Matrix (BinarySpace s) (BinarySpace s) ℚ) := by
  rw [J0Mat, WMat_mul, zz1f hs, sign2_one, zz0r, WMat_zero, neg_one_smul]

lemma BMat_isSignedTrans {s : ℕ} {ι : Type*} (hs : 1 ≤ s) (d : ι → BinarySpace s)
    (hd : ∀ i, d i ≠ 0) (i : ι) :
    IsSignedTrans (BMat hs d hd i) (bClass hs d hd i) := by
  rw [BMat, J0Mat, JMat, WMat_mul, ← neg_smul]
  refine ⟨-sign2 (dot2 (eta d hd i) (eLast hs)), ?_, rfl⟩
  rcases zz0l (dot2 (eta d hd i) (eLast hs)) with h | h <;> simp [h]

lemma BWord_singleton {s : ℕ} {ι : Type*} (hs : 1 ≤ s) (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) (i : ι) :
    BWord hs d hd [i] = BMat hs d hd i := by
  simp [BWord]

lemma BWord_append {s : ℕ} {ι : Type*} (hs : 1 ≤ s) (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0)
    (w₁ w₂ : List ι) :
    BWord hs d hd (w₁ ++ w₂) = BWord hs d hd w₁ * BWord hs d hd w₂ := by
  simp [BWord]

noncomputable def orderings {α : Type*} [DecidableEq α] (S : Finset α) : Finset (List α) :=
  S.toList.permutations.toFinset

lemma zz02 {α : Type*} [DecidableEq α] {S : Finset α} {w : List α} :
    w ∈ orderings S ↔ w.Nodup ∧ w.toFinset = S := by
  simp only [orderings, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro hperm
    refine ⟨hperm.nodup_iff.2 (Finset.nodup_toList S), ?_⟩
    ext x
    simp [List.mem_toFinset, hperm.mem_iff]
  · rintro ⟨hnodup, hfin⟩
    refine (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList S)).2 fun x => ?_
    have hx : x ∈ w.toFinset ↔ x ∈ S := by rw [hfin]
    simpa [List.mem_toFinset] using hx

lemma zz04 {α : Type*} [DecidableEq α] {S : Finset α} {w : List α}
    (hw : w ∈ orderings S) : w.length = S.card := by
  rcases zz02.1 hw with ⟨hnodup, hfin⟩
  rw [← hfin, List.toFinset_card_of_nodup hnodup]

noncomputable def Lcoeff {s : ℕ} {ι : Type*} [DecidableEq ι] (hs : 1 ≤ s)
    (d : ι → BinarySpace s) (hd : ∀ i, d i ≠ 0) (S : Finset ι) : ℚ :=
  ((-1 : ℚ) ^ (S.card - 1) / (2 * (S.card : ℚ))) *
    ∑ w ∈ orderings S, Matrix.trace (BWord hs d hd w)

def IsTree {α : Type*} [DecidableEq α] : ℕ → Finset α → Finset (Finset α) → Prop
  | 0, A, N => A.card = 1 ∧ N = {A}
  | k + 1, A, N =>
      ∃ A₁ A₂ N₁ N₂, Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A ∧
        IsTree k A₁ N₁ ∧ IsTree k A₂ N₂ ∧ N = insert A (N₁ ∪ N₂)

def IsGoodTree {α : Type*} [DecidableEq α] {s : ℕ} (b : α → BinarySpace s × BinarySpace s)
    (N : Finset (Finset α)) : Prop :=
  ∀ C₁ ∈ N, ∀ C₂ ∈ N, Disjoint C₁ C₂ → C₁.card = C₂.card → C₁ ∪ C₂ ∈ N →
    symp (bSum b C₁) (bSum b C₂) = 0

noncomputable def treesOn {α : Type*} [DecidableEq α] (k : ℕ) (A : Finset α) :
    Finset (Finset (Finset α)) := by
  classical
  exact A.powerset.powerset.filter (IsTree k A)

noncomputable def goodTreesOn {α : Type*} [DecidableEq α] {s : ℕ}
    (b : α → BinarySpace s × BinarySpace s) (k : ℕ) (A : Finset α) :
    Finset (Finset (Finset α)) := by
  classical
  exact (treesOn k A).filter (IsGoodTree b)

def Val2Ge (m : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Odd b ∧ q = (2 : ℚ) ^ m * (a : ℚ) / (b : ℚ)

def Val2Eq (m : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Odd a ∧ Odd b ∧ q = (2 : ℚ) ^ m * (a : ℚ) / (b : ℚ)

lemma val2Eq_ne_zero {m : ℕ} {q : ℚ} (h : Val2Eq m q) : q ≠ 0 := by
  rcases h with ⟨a, b, ha, hb, rfl⟩
  have ha0 : (a : ℚ) ≠ 0 := by
    exact_mod_cast (show a ≠ 0 from fun h0 => by subst h0; exact Int.not_odd_zero ha)
  have hb0 : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 from fun h0 => by subst h0; exact Nat.not_odd_zero hb)
  positivity

lemma val2Ge_zero (m : ℕ) : Val2Ge m 0 :=
  ⟨0, 1, odd_one, by simp⟩

lemma val2Ge_add {m : ℕ} {q₁ q₂ : ℚ} (h₁ : Val2Ge m q₁) (h₂ : Val2Ge m q₂) :
    Val2Ge m (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by exact_mod_cast hb₁.pos.ne'
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by exact_mod_cast hb₂.pos.ne'
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul hb₂, ?_⟩
  push_cast
  field_simp

lemma val2Ge_mul {m₁ m₂ : ℕ} {q₁ q₂ : ℚ} (h₁ : Val2Ge m₁ q₁) (h₂ : Val2Ge m₂ q₂) :
    Val2Ge (m₁ + m₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul hb₂, ?_⟩
  push_cast
  rw [pow_add]
  ring

lemma val2Eq_add_val2Ge {m : ℕ} {q₁ q₂ : ℚ} (h₁ : Val2Eq m q₁) (h₂ : Val2Ge (m + 1) q₂) :
    Val2Eq m (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by exact_mod_cast hb₁.pos.ne'
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by exact_mod_cast hb₂.pos.ne'
  have hodd : Odd (a₁ * (b₂ : ℤ) + 2 * a₂ * (b₁ : ℤ)) := by
    have h1 : Odd (a₁ * (b₂ : ℤ)) := ha₁.mul ((Int.odd_coe_nat b₂).2 hb₂)
    have h2 : Even (2 * a₂ * (b₁ : ℤ)) := ⟨a₂ * (b₁ : ℤ), by ring⟩
    exact h1.add_even h2
  refine ⟨a₁ * b₂ + 2 * a₂ * b₁, b₁ * b₂, hodd, hb₁.mul hb₂, ?_⟩
  push_cast
  rw [pow_succ]
  field_simp

lemma val2Ge_sum {ι : Type*} (S : Finset ι) (m : ℕ) (f : ι → ℚ)
    (hf : ∀ x ∈ S, Val2Ge m (f x)) : Val2Ge m (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using val2Ge_zero m
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact val2Ge_add (hf a (Finset.mem_insert_self a S))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma val2Ge_prod {ι : Type*} (S : Finset ι) (m : ι → ℕ) (f : ι → ℚ)
    (hf : ∀ x ∈ S, Val2Ge (m x) (f x)) : Val2Ge (∑ x ∈ S, m x) (∏ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 1, odd_one, by simp⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact val2Ge_mul (hf a (Finset.mem_insert_self a S))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

end OMA.BGS
