import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.GeneralPosition

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 把整数环上点的消失条件写成格表达式，估计相对维数和系数大小。 迭代多项式的消失条件，寻找使零空间中各式同时消失的素数。 以多项式的系数大小和消元估计控制曲线上点的高度。 -/

/- P.M49103 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)

section valEqZero23
def eCImpl (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
def mvPolyGt (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
def mvPolyBound (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * mvPolyGt k) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j)
def intermediateFieldAux_2 (k s : ℕ) : ℝ := mvPolyBound k s 1 * eCImpl k / (20 * (k : ℝ) ^ 2)
def intermediateFieldIoc (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * intermediateFieldAux_2 k s
def intermediateFieldIoc_2 (k s j : ℕ) : ℝ := intermediateFieldAux_2 k s + mvPolyGt k * ∑ i ∈ Finset.Ioc j s, mvPolyBound k s i
def max6 (k s j : ℕ) (N : ℝ) : ℕ := ⌊mvPolyBound k s j * N⌋₊
def maxAux_7 (k s j G : ℕ) : ℝ := G * (mvPolyBound k s j - 2 * mvPolyBound k s (j - 1) - 4 * intermediateFieldAux_2 k s) - 4 * intermediateFieldAux_2 k s
def maxIntermediateField (k s j G : ℕ) : ℝ := max 0 (maxAux_7 k s j G)
def intermediateFieldAux_14 (k s j : ℕ) (γ' : ℝ) : ℝ := mvPolyBound k s j * γ' + intermediateFieldIoc k s j + intermediateFieldAux_2 k s
def intermediateFieldAux_7 (k s : ℕ) : ℕ := ⌈(k : ℝ) / intermediateFieldAux_2 k s⌉₊
def gBA (d n k s : ℕ) : ℕ := arTuple2 d n (intermediateFieldAux_7 k s)
def arTuple (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * eCImpl k) + 2) ^ (j + 1) / (mvPolyBound k s 1 * eCImpl k)
end valEqZero23

def trEnd (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := gBA (Fintype.card ι) n k s

abbrev sgA (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) decAux_2 (ι κ φ : Type) (s : ℕ) : DecidableEq (sgA ι κ φ s) :=
    Classical.decEq _

abbrev elim6 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def subgroupAux_11 : sgA ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}

variable (κ)
open Classical in
def subgroupAux_10 (i : Fin s) : Finset (sgA ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
def subgroupAux_29 : Finset (sgA ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}

variable (κ)
def submodSubgroup_2 (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  .atom (.t (.inr (.inl i)) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s))
def natAddZeta : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) := .atom (.t (.inl ()) (subgroupAux_29 κ) (intermediateFieldAux_2 k s))

variable (ι φ s k)

end subgroupElim_2

section valBd9
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def eisensteinSeriesUpperHalfPlane (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def elimInrSubgroup (n : ℕ) (v : inrE (fun _ : ι => n)) : inrE (subgroupAux_11 ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
def supId (p : ℕ) [Fact p.Prime] (n : ℕ) :
    psIdl (ResGeo.PFC p) (fun _ : ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s) :=
  rename (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n)
end valBd9

end Arithmetic.ConstTuple
end
end

/- P.M54017 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.ContainsSpecialLinearNumField

section Pow
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {S S' W Z : Submodule K A}

/-- 给出 (S ⊔ S') ^ (a + b) 的上界。 -/
theorem powBoundAux_246 (h : S ≤ W) (h' : S' ≤ W) (a b : ℕ) : (S ⊔ S') ^ (a + b) ≤
    S ^ a * W ^ b ⊔ S' ^ b * W ^ a := by
  have hW : S ⊔ S' ≤ W := sup_le h h'
  induction a generalizing b with
  | zero =>
    rw [zero_add, pow_zero, one_mul]
    exact le_sup_of_le_left (pow_le_pow_left' hW b)
  | succ a iha =>
    induction b with
    | zero =>
      rw [add_zero, pow_zero S', one_mul]
      exact le_sup_of_le_right (pow_le_pow_left' hW _)
    | succ b ihb =>
      rw [← add_assoc, pow_succ', Submodule.sup_mul]
      refine sup_le ?_ ?_
      · rw [show a + 1 + b = a + (b + 1) by omega]
        refine (mul_le_mul' le_rfl (iha (b + 1))).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup (le_of_eq (by ring)) ((mul_le_mul' h le_rfl).trans (le_of_eq (by ring)))
      · refine (mul_le_mul' le_rfl ihb).trans ?_
        rw [Submodule.mul_sup]
        refine sup_le_sup ((mul_le_mul' h' le_rfl).trans (le_of_eq (by ring))) (le_of_eq (by ring))

theorem prodMemPow {m : ℕ} {P : Fin m → A} (h : ∀ a, P a ∈ S) : ∏ a, P a ∈ S ^ m := by
  induction m with
  | zero => simp [Submodule.one_le.1 le_rfl]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact Submodule.mul_mem_mul (h 0) (ih fun a => h _)

theorem powLeZ {m : ℕ} (h : ∀ P : Fin m → A, (∀ a, P a ∈ S) → ∏ a, P a ∈ Z) :
    S ^ m ≤ Z := by
  induction m generalizing Z with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using h (fun _ => 0) fun a => a.elim0
  | succ m ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    refine ih (Z := Z.comap (LinearMap.mulLeft K x)) (fun P hP => ?_) hy
    have := h (Fin.cons x P) (Fin.cases hx hP)
    rwa [Fin.prod_univ_succ] at this
end Pow

section Num
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem valuePos_40 : 0 < mvPolyGt k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold mvPolyGt; positivity

theorem mat3 : 0 < eCImpl k / (k : ℝ) ^ 2 ∧ eCImpl k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ h
  unfold eCImpl
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem valuePos_24 (j : ℕ) : 0 < mvPolyBound k s (j + 1) := by
  have := valuePos_40 hk
  have := (mat3 hk).1
  rw [mvPolyBound, ite_eq_right (Nat.succ_ne_zero j)]
  positivity

theorem mulLeAdd_8 {j : ℕ} (hj : j < s) : 12 * mvPolyBound k s j ≤ mvPolyBound k s (j + 1) := by
  cases j with
  | zero => rw [mvPolyBound, ite_eq_left rfl, mul_zero]; exact (valuePos_24 hk 0).le
  | succ j =>
    have e : mvPolyBound k s (j + 1) = mvPolyBound k s (j + 1 + 1) * (eCImpl k / (k : ℝ) ^ 2) := by
      rw [mvPolyBound, mvPolyBound, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _),
        show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
    have := mul_le_mul_of_nonneg_left (mat3 hk).2 (valuePos_24 (s := s) hk (j + 1)).le
    linarith

theorem rangeLeMul {j : ℕ} (hj : j ≤ s) : ∑ i ∈ Finset.range j, mvPolyBound k s (i + 1) ≤ 2 * mvPolyBound k s j := by
  induction j with
  | zero => simp [mvPolyBound]
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := mulLeAdd_8 hk (show j < s by omega)
    have h3 := valuePos_24 (s := s) hk j
    rw [Finset.sum_range_succ]
    linarith

theorem mulBoundAux_25 (j : ℕ) : mvPolyGt k * mvPolyBound k s j ≤ 1 / 4 := by
  have hq := valuePos_40 hk
  rw [mvPolyBound]
  split_ifs
  · norm_num
  · have h1 : (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 :=
        pow_le_one₀ (mat3 hk).1.le (by linarith [(mat3 hk).2])
    have e : mvPolyGt k * (1 / (4 * mvPolyGt k) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j)) =
        1 / 4 * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) := by
      field_simp
    rw [e]
    linarith

omit hk in
theorem inrEq_2 : intermediateFieldAux_2 k s = mvPolyBound k s 1 * (eCImpl k / (k : ℝ) ^ 2) / 20 := by
  rw [intermediateFieldAux_2]; ring

theorem intermediateFieldPos : 0 < intermediateFieldAux_2 k s := by
  have := valuePos_24 (s := s) hk 0
  have := (mat3 hk).1
  rw [inrEq_2]; positivity

theorem lamBound_18 {j : ℕ} (hj : j < s) : 240 * intermediateFieldAux_2 k s ≤ mvPolyBound k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (mat3 hk).2 (valuePos_24 (s := s) hk 0).le
    rw [inrEq_2]
    linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := mulLeAdd_8 hk hj
    have h3 := valuePos_24 (s := s) hk j
    linarith

omit hk in
theorem addEq_93 {j : ℕ} (hj : j < s) : intermediateFieldIoc_2 k s j = intermediateFieldIoc_2 k s (j + 1) + mvPolyGt k * mvPolyBound k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [intermediateFieldIoc_2, intermediateFieldIoc_2, e, Finset.sum_insert (by simp)]
  ring

theorem leInductionBaseLe {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : intermediateFieldIoc_2 k s j ≤ intermediateFieldIoc_2 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := addEq_93 (k := k) (show j < s by omega)
    have := mul_pos (valuePos_40 hk) (valuePos_24 (s := s) hk j)
    linarith [ih (by omega)]

theorem sqrtBound_5 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : intermediateFieldIoc_2 k s j ≤ 2 / 3 := by
  refine (leInductionBaseLe hk (Nat.zero_le j) hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i = ∑ i ∈ Finset.range s, mvPolyBound k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (mvPolyBound k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (rangeLeMul hk (le_refl s)) (valuePos_40 hk).le
  have h2 := mulBoundAux_25 (s := s) hk s
  have h3 := lamBound_18 hk hs
  have h4 := mulBoundAux_25 (s := s) hk (0 + 1)
  have h5 : 1 ≤ mvPolyGt k := by
    have h : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold mvPolyGt; nlinarith
  have h6Aux := le_mul_of_one_le_left (valuePos_24 (s := s) hk 0).le h5
  rw [intermediateFieldIoc_2, e]
  linarith

theorem intermediateFieldBound_4 {i j : ℕ} (h : i < j) (hj : j ≤ s) : intermediateFieldIoc k s j + 2 * intermediateFieldAux_2 k s ≤ intermediateFieldIoc k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (intermediateFieldPos (s := s) hk).le
  unfold intermediateFieldIoc
  linarith

end Num

end Arithmetic.ConstTuple.ContainsSpecialLinearNumField
end
end

/- P.M89925 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def submodSubfield_8 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) :
        Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ sm15 p _ n k r ⊔ null p _ n k r τ γ U j) * smDep p _ _ 1 k
end

end Arithmetic.ConstTuple
end
end

/- P.M72764 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ)
  [Fact p.Prime] (N : ℝ)

variable (n) in
def elimInrSubgroup_2 (i : Fin s) (v : inrE (fun _ : ι => n)) : inrE (subgroupAux_11 ι κ φ n s) :=
  ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def subfieldSubgroup (i : Fin s) : psIdl (ResGeo.PFC p) (fun _ : ι => n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p)
    (subgroupAux_11 ι κ φ n s) :=
  rename (elimInrSubgroup_2 (κ := κ) (φ := φ) n i)
def subgroupSubfield : Pt p (sgA ι κ φ s) (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) :=
  aevalId p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p)
def totalDegreeLeAeval (i : Fin s) : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := n) p (.inl l) - subgroupSubfield (κ := κ) (φ := φ) (n := n) p
      (.inr (.inr (.inr (.inl (i, l)))))
end

end Arithmetic.ConstTuple
end
end

/- P.M31552 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial

section depAux_159
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem supEq_16 :
    supId (κ := κ) (φ := φ) (s := s) p n =
      rename (SigDep.elimInrDep2 (natural37 := fun _ : ι => n) (dep := subgroupAux_11 ι κ φ n s) (fun l => Sum.inl l)
        (fun _ => rfl)) := rfl

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem supEq_7 {γ : ℝ} {Q : psIdl (ResGeo.PFC p) (fun _ : ι => n)} (hQ : Q ∈ smDep p _ _ 1 γ) :
    supId (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) 1 γ := by
  rw [supEq_16]
  exact SigDep.renameSmDep _ hQ

omit [Fintype ι] in
theorem grpOverMemDep (hn : 0 < n) {k : ℕ} (P : MvPolynomial ι (ResGeo.PFC p))
    (hP : P.totalDegree ≤ k) :
    grpOver p (fun _ : ι => n) (ResGeo.PFC p) P ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Submodule.sum_mem _ fun δ hδ => ?_
  have h := grpDep (p := p) (K := ResGeo.PFC p) (dep := fun _ : ι => n) (fun _ => hn)
    (homogeneousComponent_isHomogeneous δ P)
  refine depIffSupp.2 fun a ha => ?_
  rw [depIffSupp2.1 h a ha]
  have hcomapAux_2 : δ ≤ k := Nat.le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hδ)) hP
  exact_mod_cast hcomapAux_2

end depAux_159

end Arithmetic.ConstTuple
end
end

/- P.M31250 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)

namespace ContainsSpecialLinearNumField

section TotalTop
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (psIdl K dep)}

theorem depBound_3 (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
theorem depBound_13 : smDep p dep K ω x * smDep p dep K ω y ≤ smDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mulDep h h'
theorem powLeDep (h : S ≤ smDep p dep K ω x) (b : ℕ) : S ^ b ≤ smDep p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans depBound_13
theorem powLeDep_2 (h : S ≤ smDep3 p dep K ω x) (b : ℕ) : S ^ b ≤ smDep3 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep5 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mulDep4 h h')

theorem iteratedPreimage (e f : ℕ) : (S * smDep p dep K ω x) ^ e * smDep p dep K ω y ^ f ≤
    S ^ e * smDep p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (powLeDep le_rfl e) (powLeDep le_rfl f)).trans depBound_13)

/-- 以 Z 为上界。 -/
theorem pSExpand {E b c : ℕ} (h : S ≤ smDep p dep K ω y) (h' : S' ≤ smDep p dep K ω y)
    (h'' : S'' ≤ smDep p dep K ω y)
    (z₁ : S ^ E * smDep p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * smDep p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * smDep p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * smDep p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (psIdl K dep)}, T ≤ smDep p dep K ω y → T * smDep p dep K ω x ≤
      smDep p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans depBound_13
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (powBoundAux_246 (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((iteratedPreimage _ _).trans z₃))
  refine (mul_le_mul' (powBoundAux_246 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((iteratedPreimage _ _).trans z₁) ((iteratedPreimage _ _).trans z₂)
end TotalTop

section CompletionCond
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n}

theorem nullEq (j : ℕ) : null p _ n k r τ γ U (j + 1) =
    null p _ n k r τ γ U j ⊔ submodSubfield_8 p n k r τ γ U j := rfl
theorem infLeLeftNullLe (j : ℕ) : submodSubfield_8 p n k r τ γ U j ≤ smDep p _ _ 1 k := inf_le_left.trans inf_le_left
theorem nullBound_3 (j : ℕ) : null p _ n k r τ γ U j ≤ smDep p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [nullEq]; exact sup_le ih (infLeLeftNullLe j)

/-- 以 Z 为上界。 -/
theorem nullLeZ (m : ℕ → ℕ) {Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n)}
    (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submodSubfield_8 p n k r τ γ U j ^ m j *
      smDep p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * smDep p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [nullEq]
    refine (mul_le_mul' (powBoundAux_246 (nullBound_3 i) (infLeLeftNullLe i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (powLeDep le_rfl _) le_rfl).trans depBound_13)).trans
          (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (depBound_3 (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl
          (((mul_le_mul' (powLeDep le_rfl _) le_rfl).trans depBound_13).trans
        (depBound_3 ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end CompletionCond

section depAux_151
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
theorem supEq_3 {Q : psIdl (ResGeo.PFC p) fun _ : ι => n} {x : ℝ} :
    supId (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (subgroupAux_11 ι κ φ n s) _ 1 x ↔ Q ∈ smDep p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = subgroupAux_11 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => depIffSupp.2 fun a ha => ?_, fun hQ => SigDep.renameSmDep h (ω := 1) hQ⟩
  have inj : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : sgA ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n v).1.2 =
        (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := depIffSupp.1 hQ (Finsupp.mapDomain (elimInrSubgroup n) a) (by
    rw [supId, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SigDep.finsupp5 h 1 a).symm.trans_le this
theorem memFilterMemUnivLe {i j : Fin s} (h : j ≤ i) (l : sgA ι κ φ s) : valLtOne2 (subgroupAux_10 κ j) l ≤
    valLtOne2 (subgroupAux_10 κ i) l := by
  have sub : l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ j → l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ i := by
    simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]
end depAux_151

end ContainsSpecialLinearNumField
end Arithmetic.ConstTuple
end
end

/- P.M79082 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open ContainsSpecialLinearNumField

namespace PlaceA
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def bottomA (l : L) (h : 0 < dep l) : inrE dep := ⟨(l, 0), h⟩

theorem aevalEqEqBottom (l : L) (h : 0 < dep l) : (aevalId p dep K l).coeff 0 = X (bottomA l h) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dite_eq_left h

theorem depMembership_13 {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (bottomA l h) ^ p ^ m) ^ j : psIdl K dep) ∈ smDep2 p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := SigDep.depDep2 (p := p) (K := K) (ω := ω) (bottomA l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * natBd p (bottomA l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact powDep2 (e ▸ h1) j

theorem powMemSubmodDep [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : Pt p L K} {Q : psIdl K dep}
    (h : algIndepEqZero dep K y Q ∈ smDep3 p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : psIdl K dep) : R * Q ^ a * R' ∈ smDep4 dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine mulDep5 hω ?_ _
  rw [smDep4, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact SigDep.qDep2 (powDep5 h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

end PlaceA
open PlaceA

end Arithmetic.ConstTuple
end
end

/- P.M05968 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
open ContainsSpecialLinearNumField

theorem ContainsSpecialLinearNumField.tensorProductMemAdjoin {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) :
        ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

end Arithmetic.ConstTuple
end
end

/- P.M20063 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)

class CardAbs where
  sz : ℕ → ℕ
  facBd : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  normLePow : ℕ → ℕ → ℕ → ℕ
  powBoundAux_92 : ∀ d n M, normLePow d n M ≤ arTuple2 d n M

variable [CardAbs]

abbrev CardZModCond (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (CardAbs.sz k)) × (Fin s → Fin (k * k * CardAbs.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def resultantIffRoots (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s)
def traceEnd_2 {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (resultantIffRoots ι n s k + 1)) (m : ι) :
    Fin (trEnd ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (CardAbs.powBoundAux_92 _ _ _))

section subgroupElim_2
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure toAffPt2 : Prop where
  le : s ≤ k
  pos : 0 < intermediateFieldAux_2 k s
  count : arTuple k s s / CardAbs.sz k < (intermediateFieldAux_2 k s / 2) ^ Fintype.card (inrE (subgroupAux_11 ι κ φ n s))
  theta : 3 ≤ intermediateFieldAux_2 k s * CardAbs.sz k
  normLePow : resultantIffRoots ι n s k < CardAbs.sz k
  log : (k + 1 : ℝ) * Real.log ((gBA (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
      eCImpl k / k * CardAbs.sz k
  unifEqRoot : (k + 2) ^ s * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4) ≤ CardAbs.sz k

variable {ι κ φ s k}
def maxSubgroup (x : CardZModCond ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (CardAbs.sz k : ℝ≥0)
def subgroupAux_14 (x : CardZModCond ι φ s k) : sgA ι κ φ s → ℝ≥0
  | .inl l => maxSubgroup x l
  | .inr (.inr (.inr (.inl (_, l)))) => maxSubgroup x l
  | _ => 1
def subEvalEq (x : CardZModCond ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (CardAbs.sz k : ℝ)

variable (κ)
open Classical in
def singleLe (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  .sm45 (.atom (.t (.inr (.inr (i, fun _ => 0))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s)))
    ((Finset.univ : Finset (ι → Fin (resultantIffRoots ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, traceEnd_2 g))) (subgroupAux_10 κ i) (2 * intermediateFieldAux_2 k s)))

open Classical in
def subgroupAux_25 (x : CardZModCond ι φ s k) (i : Fin s) : sgA ι κ φ s → ℝ≥0 :=
  fun l => if l ∈ subgroupAux_10 κ i then subgroupAux_14 x l else 0

open Classical in
def subgroupElim_4 (x : CardZModCond ι φ s k) (i : Fin s) (Pre : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    SmRules (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)) where
  z := .inr (.inl i)
  T := subgroupAux_10 κ i
  θ := intermediateFieldAux_2 k s
  ω := subgroupAux_25 κ x i
  γ := intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := maxIntermediateField k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ singleLe κ n i ⊓ natAddZeta κ n }

def subgroupElim_3 (x : CardZModCond ι φ s k) : ℕ → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))
  | 0 => natAddZeta κ n
  | j + 1 => if h : j < s then subgroupElim_3 x j ⊓ (subgroupElim_4 κ n x ⟨j, h⟩ (subgroupElim_3 x j)).K (.inl ()) else subgroupElim_3 x j

def sgElim (x : CardZModCond ι φ s k) (i : Fin s) : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))) :=
  (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def subgroupElim_2 (x : CardZModCond ι φ s k) : FinRules where
  ι := sgA ι κ φ s
  V := elim6 ι s (trEnd ι n s k)
  fin := inferInstance
  dec := decAux_2 ι κ φ s
  k := CardAbs.sz k
  n := n
  dep := subgroupAux_11 ι κ φ n s
  τ := subgroupAux_14 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)
end subgroupElim_2

end Arithmetic.ConstTuple.RuleSystem
end
end

/- P.M61888 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
open Arithmetic.E

variable [CardAbs]

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def MaxSubgroupCond (x : CardZModCond ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eCImpl k / k ≤ maxSubgroup x l ∧ (maxSubgroup x l : ℝ) ≤ τ l + eCImpl k / k + 3 / CardAbs.sz k) ∧
  (∀ i : Fin s, γ i + 2 * eCImpl k ≤ subEvalEq x i)

open Classical in
def HeightGap (x : CardZModCond ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) + mvPolyBound k s (i + 1) * eCImpl k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) ≤ mvPolyBound k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def CardSubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffPt2 ι κ φ n s k →
  k < CardAbs.sz k ∧ ∀ x : CardZModCond ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArBd

def CardCond_14 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (natIdealEq_2 : ℕ → φ → ℝ),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdealEq_2 j f ∧ natIdealEq_2 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * natIdealEq_2 j f) →
    ∃ x : CardZModCond ι φ s k, MaxSubgroupCond x g τ γ ∧ HeightGap x (fun i f => natIdealEq_2 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (CardAbs.sz k : ℝ) ≤ natIdealEq_2 i f)

def CardPrimeCond_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCond ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    MaxSubgroupCond x g τ γ → (CardAbs.sz k : ℝ) ≤ N →
        ∀ (i : Fin s) (m : ℕ) (P : Fin m → psIdl (ResGeo.PFC p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvPolyBound k s (i + 1) * N → (∀ a, P a ∈ smDep p _ _ 1 k ⊓ smDep p _ _ τ (γ i)) →
    ∀ R : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ n s),
        R ∈ smDep p _ _ (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
      (∏ a, supId (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        smDep6 p (subgroupAux_11 ι κ φ n s) (ResGeo.PFC p) (fun l => (subgroupAux_25 κ x i l : ℝ))
                (intermediateFieldAux_14 k s (i + 1) (subEvalEq x i) * N)

def SubgroupElimCond : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : CardZModCond ι φ s k), 1 ≤ k →
  ∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1

end Arithmetic.ConstTuple.RuleSystem
end
end

/- P.M04787 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.RuleSystem
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)

variable [CardAbs]

namespace LengthFilterLeOfFnEqMapTheory

theorem addEq_123 {α : Type} (a b : sm6 α) : saMvP2 (a ⊓ b) = saMvP2 a + saMvP2 b := rfl
theorem atomEqOne {α : Type} (a : α) : saMvP2 (sm6.atom a) = 1 := rfl
theorem forAllDataIff {α : Type} (q : α → Prop) (a b : sm6 α) : (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q := Iff.rfl

theorem sumEq_49 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sumEq_49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega

theorem forAllD {α : Type} {q : α → Prop} (x₀ : sm6 α) (h₀ : x₀.ForAllA q) :
    ∀ l : List (sm6 α), (∀ w ∈ l, w.ForAllA q) → (sm6.sm45 x₀ l).ForAllA q
  | [], _ => by simpa [sm6.sm45] using h₀
  | a :: l, h => by
    have ih := forAllD x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, sm6.ForAllA]
    exact ⟨h a (by simp), ih⟩

theorem addBound_107 {ι V : Type} (o : V) (r : SmRules ι V) (c : ℕ) (h : ∀ f ∈ r.pl, saMvP2 f.P ≤ c) :
    saMvP2 (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (MatAct ι V), (∀ f ∈ L, saMvP2 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ sm6.atom (IhCases.t o {f.ϖ} (f.g + r.θ))).map saMvP2).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, addEq_123, atomEqOne]
      nlinarith
  unfold SmRules.K
  rw [sumEq_49, atomEqOne]
  exact Nat.add_le_add_left (key r.pl h) 1

theorem forAllData_4 {ι V : Type} (o : V) (r : SmRules ι V) (q : IhCases ι V → Prop) (hc : q (IhCases.c r.ω r.γ))
    (hplAux : ∀ f ∈ r.pl, f.P.ForAllA q ∧ q (IhCases.t o {f.ϖ} (f.g + r.θ))) : (r.K o).ForAllA q := by
  unfold SmRules.K
  refine forAllD (q := q) (sm6.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (forAllDataIff q _ _).2 ⟨(hplAux f hf).1, (hplAux f hf).2⟩

section valEqZero23
variable {k s : ℕ}

private theorem valuePos_28 (hk : 1 ≤ k) : 0 < eCImpl k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCImpl; positivity

theorem oneBound_79 (hk : 1 ≤ k) : eCImpl k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCImpl
  rw [div_le_one (by positivity)]
  nlinarith

private theorem valueNonneg_52 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ mvPolyBound k s j := by
  have he := valuePos_28 hk
  unfold mvPolyBound mvPolyGt
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

theorem oneBound_84 (hk : 1 ≤ k) (j : ℕ) : mvPolyBound k s j ≤ 1 := by
  have he0 := valuePos_28 hk
  have he1 := oneBound_79 hk
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold mvPolyBound mvPolyGt
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ eCImpl k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem valueNonneg_66 (hk : 1 ≤ k) : 0 ≤ intermediateFieldAux_2 k s := by
  unfold intermediateFieldAux_2
  exact div_nonneg (mul_nonneg (valueNonneg_52 hk 1) (valuePos_28 hk).le) (by positivity)

theorem oneBound_35 (hk : 1 ≤ k) : intermediateFieldAux_2 k s ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold intermediateFieldAux_2
  rw [div_le_one (by positivity)]
  have := mul_le_mul (oneBound_84 (s := s) hk 1) (oneBound_79 hk) (valuePos_28 hk).le zero_le_one
  nlinarith

theorem valueNonneg_93 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ intermediateFieldIoc k s j :=
  mul_nonneg (by positivity) (valueNonneg_66 hk)

theorem addBound_123 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : intermediateFieldIoc k s j ≤ 1 + 2 * k := by
  unfold intermediateFieldIoc
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := valueNonneg_66 (s := s) hk
  have h3 := oneBound_35 (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - intermediateFieldAux_2 k s)]

theorem kBound_2 (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : maxIntermediateField k s j G ≤ k := by
  unfold maxIntermediateField maxAux_7
  have hc := oneBound_84 (s := s) hk j
  have hc' := valueNonneg_52 (s := s) hk (j - 1)
  have hθ := valueNonneg_66 (s := s) hk
  have hG0Aux : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hEBd2 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg hG0Aux (by linarith : (0 : ℝ) ≤ 2 * mvPolyBound k s (j - 1) + 4 * intermediateFieldAux_2 k s),
    mul_le_mul_of_nonneg_left hc hG0Aux]

theorem valueNonneg_98 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ intermediateFieldAux_14 k s j γ' := by
  unfold intermediateFieldAux_14
  have := mul_nonneg (valueNonneg_52 (s := s) hk j) hγ
  have := valueNonneg_93 (s := s) hk j
  have := valueNonneg_66 (s := s) hk
  linarith

theorem powBoundAux_207 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    intermediateFieldAux_14 k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold intermediateFieldAux_14
  have := mul_le_mul (oneBound_84 (s := s) hk j) hγ' hγ zero_le_one
  have := addBound_123 hk hs j
  have := oneBound_35 (s := s) hk
  linarith

theorem addBound_69 (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith

end valEqZero23

section encodeBd
variable {ι V : Type}
theorem atomForAllData (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (IhCases.t z T θ : IhCases ι V).SrLam R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
theorem iffIffSubalgebra (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (IhCases.c ω γ : IhCases ι V).SrLam R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
theorem subalgebraAux_56 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (IhCases.c ω γ : IhCases ι V).saA A := trivial
end encodeBd

section subgroupElim_2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def elimAux_51 (ι : Type) (s B : ℕ) : Set (elim6 ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}

def FamSym (ι κ φ : Type) (s B k : ℕ) (a : IhCases (sgA ι κ φ s) (elim6 ι s B)) : Prop :=
  a.SrLam (CardAbs.sz k) ∧ a.saA (elimAux_51 ι s B)

theorem inlMemElim (B : ℕ) : (Sum.inl () : elim6 ι s B) ∈ elimAux_51 ι s B := by simp [elimAux_51]
theorem inrMemElim (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : elim6 ι s B) ∈ elimAux_51 ι s B := by simp [elimAux_51]

theorem inrMembership_2 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
theorem inrMembership_3 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : sgA ι κ φ s) ∈ subgroupAux_29 κ := by
  simp [subgroupAux_29]

theorem subBound_18 (hR : 3 ≤ CardAbs.sz k) (x : CardZModCond ι φ s k) (l : ι) :
    2 / (CardAbs.sz k : ℝ) ≤ (maxSubgroup x l : ℝ) ∧ (maxSubgroup x l : ℝ) ≤ 1 - 1 / (CardAbs.sz k : ℝ) := by
  have hvAux : (x.1 l : ℕ) < CardAbs.sz k := (x.1 l).isLt
  have hm2Aux : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ CardAbs.sz k := by
    have : max 2 (x.1 l : ℕ) ≤ CardAbs.sz k - 1 := max_le (by omega) (by omega)
    omega
  have e : (maxSubgroup x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (CardAbs.sz k : ℝ) := by
    rw [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by omega)
  have hMaxEq_6 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hm2Aux
  have hMLeR_2 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ CardAbs.sz k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hMaxEq_6 hR0Aux.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hR0Aux]
  exact hMLeR_2

theorem oneEq_65 (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : (∃ l', subgroupAux_14 x l = maxSubgroup x l') ∨ subgroupAux_14 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

theorem oneEqSubBoundLe (hR : 3 ≤ CardAbs.sz k) (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) :
    2 / (CardAbs.sz k : ℝ) ≤ (subgroupAux_14 x l : ℝ) ∧ (subgroupAux_14 x l : ℝ) ≤ 1 := by
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by omega)
  have hR3 : (3 : ℝ) ≤ CardAbs.sz k := by exact_mod_cast hR
  rcases oneEq_65 x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := subBound_18 hR x l'
    have hp : 0 ≤ 1 / (CardAbs.sz k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hR0Aux]; linarith, le_rfl⟩

private theorem subgroupLeOneLocal04787 (hR : 3 ≤ CardAbs.sz k) (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : subgroupAux_14 x l ≤ 1 := by
  have := (oneEqSubBoundLe hR x l).2
  exact_mod_cast this

theorem powNonneg_4 (hk : 1 ≤ k) (x : CardZModCond ι φ s k) (i : Fin s) : 0 ≤ subEvalEq x i ∧ subEvalEq x i ≤ (k : ℝ) ^ 2 := by
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
  have hvAux : (x.2.1 i : ℕ) ≤ k * k * CardAbs.sz k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hVrEqExp : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * CardAbs.sz k := by
    rw [sq]; exact_mod_cast hvAux
  unfold subEvalEq
  exact ⟨by positivity, by rw [div_le_iff₀ hR0Aux]; exact hVrEqExp⟩

theorem elimEqCard_3 (i : Fin s) :
    saMvP2 (singleLe κ n i : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) = 1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))),
      (∀ b, saMvP2 (f b) = 1) → ((L.map f).map saMvP2).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold singleLe
  rw [sumEq_49, atomEqOne, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem inrEq_6 (x : CardZModCond ι φ s k) (i : Fin s) (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    {f : MatAct (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))} (hf : f ∈ (subgroupElim_4 κ n x i P).pl) :
    f.P = P ⊓ singleLe κ n i ⊓ natAddZeta κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = maxIntermediateField k s j (x.2.2.1 i f') := by
  simp only [subgroupElim_4, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

theorem kBound_3 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) (i : Fin s)
    (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) : (subgroupElim_4 κ n x i P).pl.length ≤ k := by
  simp only [subgroupElim_4, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

theorem inlLeCard_2 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) (i : Fin s)
    (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    saMvP2 ((subgroupElim_4 κ n x i P).K (.inl ())) ≤ 1 + k * (saMvP2 P + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := addBound_107 (Sum.inl ()) (subgroupElim_4 κ n x i P) (saMvP2 P + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(inrEq_6 x i P hf).1, addEq_123, addEq_123, elimEqCard_3]; exact le_rfl)
  have hl := kBound_3 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem subgroupElimEq (x : CardZModCond ι φ s k) (j : ℕ) : subgroupElim_3 κ n x (j + 1) =
    if h : j < s then subgroupElim_3 κ n x j ⊓ sgElim κ n x ⟨j, h⟩ else subgroupElim_3 κ n x j := rfl

/-- 分情况证明有限类型的基数的比较关系。 -/
theorem cardBound_103 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) : ∀ j : ℕ,
    saMvP2 (subgroupElim_3 κ n x j) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := cardBound_103 hφ x j
    rw [subgroupElimEq]
    split_ifs with h
    · rw [addEq_123]
      have hK : saMvP2 (sgElim κ n x ⟨j, h⟩) ≤
          1 + k * (saMvP2 (subgroupElim_3 κ n x j) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 2) :=
        inlLeCard_2 hφ x ⟨j, h⟩ (subgroupElim_3 κ n x j)
      calc saMvP2 (subgroupElim_3 κ n x j) + saMvP2 (sgElim κ n x ⟨j, h⟩) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (saMvP2 (subgroupElim_3 κ n x j) + (1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 3) := addBound_69 _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (resultantIffRoots ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

theorem rangeEq_54 (x : CardZModCond ι φ s k) : ∀ j : ℕ, saMvP2 (subgroupElim_3 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, subgroupElimEq]
    split_ifs with h
    · rw [addEq_123, rangeEq_54 x j]; omega
    · rw [rangeEq_54 x j]; omega

theorem cardLePow (hL : toAffPt2 ι κ φ n s k) (hφ : Fintype.card φ ≤ k)
    (x : CardZModCond ι φ s k) : ((List.finRange s).map fun i => saMvP2 (sgElim κ n x i)).sum ≤ CardAbs.sz k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, saMvP2 (sgElim κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := rangeEq_54 (κ := κ) (n := n) x s
  have h3 := cardBound_103 (κ := κ) (n := n) hφ x s
  have hB := hL.unifEqRoot
  omega

section valLtOne
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ CardAbs.sz k) (hR3 : 3 ≤ CardAbs.sz k)
include hk hR

theorem elimTraceEnd_8 : (natAddZeta κ n : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) :=
  ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_3⟩, valueNonneg_66 hk, by nlinarith [oneBound_35 (s := s) hk]⟩, inlMemElim _⟩

theorem elimTraceEnd_7 (i : Fin s) :
    (singleLe κ n i : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  unfold singleLe
  refine forAllD (q := FamSym ι κ φ s (trEnd ι n s k) k) _ ?_ _ ?_
  · exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩

include hs hR3 in
/-- 分情况证明关于subgroupElim_4的断言。 -/
theorem inlForAllData (x : CardZModCond ι φ s k) (i : Fin s) (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    (hP : P.ForAllA (FamSym ι κ φ s (trEnd ι n s k) k)) :
    ((subgroupElim_4 κ n x i P).K (.inl ())).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  have hg := powNonneg_4 hk x i
  apply forAllData_4
  · refine ⟨(iffIffSubalgebra _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, subalgebraAux_56 _ _ _⟩
    · show subgroupAux_25 κ x i l ≤ 1
      unfold subgroupAux_25
      split_ifs
      exacts [subgroupLeOneLocal04787 hR3 x l, zero_le_one]
    · show 1 / 2 ≤ subgroupAux_25 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold subgroupAux_25
      rw [ite_eq_left (inrMembership_2 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact valueNonneg_98 hk _ hg.1
    · exact (powBoundAux_207 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := inrEq_6 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, elimTraceEnd_7 hk hR i⟩, elimTraceEnd_8 hk hR⟩
    · have hG := kBound_2 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inlMemElim _⟩
      · show 0 ≤ f.g + intermediateFieldAux_2 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + intermediateFieldAux_2 k s ≤ _
        rw [hgf]
        nlinarith

include hs hR3 in
theorem forAllDataTraceEnd (x : CardZModCond ι φ s k) : ∀ j : ℕ, (subgroupElim_3 κ n x j).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k)
  | 0 => elimTraceEnd_8 hk hR
  | j + 1 => by
    rw [subgroupElimEq]
    split_ifs with h
    · exact (forAllDataIff _ _ _).2 ⟨forAllDataTraceEnd x j, inlForAllData hk hs hR hR3 x ⟨j, h⟩ _ (forAllDataTraceEnd x j)⟩
    · exact forAllDataTraceEnd x j
end valLtOne

end subgroupElim_2

end LengthFilterLeOfFnEqMapTheory

/-- 用多项式估计证明条件 CardSubgroupElimCond。 -/
theorem factorialBoundMulLeMul : CardSubgroupElimCond := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL
  have hs := hL.le
  have hk : 1 ≤ k := by omega
  have hE : (4 * k ^ 2 + 2 * k + 1) * k ≤ CardAbs.sz k := by
    have := CardAbs.facBd k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hR : k ^ 2 + 2 * k + 2 ≤ CardAbs.sz k := by nlinarith
  have hR3 : 3 ≤ CardAbs.sz k := by nlinarith
  have sqrtCard_3 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ CardAbs.sz k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ CardAbs.sz k by omega), (show 0 < CardAbs.sz k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (sgA ι κ φ s) ≤ CardAbs.sz k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < subgroupAux_11 ι κ φ n s l ∧ subgroupAux_11 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((CardAbs.sz k : ℕ) : ℝ) ≤ (subgroupAux_14 x l : ℝ) ∧ (subgroupAux_14 x l : ℝ) ≤ 2 - 1 / ((CardAbs.sz k : ℕ) : ℝ)
    have h := LengthFilterLeOfFnEqMapTheory.oneEqSubBoundLe hR3 x l
    have hR0Aux : (1 : ℝ) ≤ CardAbs.sz k := by exact_mod_cast (show 1 ≤ CardAbs.sz k by omega)
    have : 1 / ((CardAbs.sz k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR0Aux
    exact ⟨h.1, by linarith [h.2]⟩
  · exact LengthFilterLeOfFnEqMapTheory.inlMemElim _
  · show (((List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).map
      fun r => saMvP2 (r.K (Sum.inl ()))).sum ≤ CardAbs.sz k
    rw [List.map_map]
    exact LengthFilterLeOfFnEqMapTheory.cardLePow hL hφ x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, LengthFilterLeOfFnEqMapTheory.inlForAllData hk hs sqrtCard_3 hR3 x i _ (LengthFilterLeOfFnEqMapTheory.forAllDataTraceEnd hk hs sqrtCard_3 hR3 x i), ?_⟩
    · show IhCases.SrLam (CardAbs.sz k) (IhCases.t (Sum.inr (Sum.inl i) : elim6 ι s (trEnd ι n s k)) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s))
      exact (LengthFilterLeOfFnEqMapTheory.atomForAllData _ _ _ _).2 ⟨⟨_, LengthFilterLeOfFnEqMapTheory.inrMembership_2 i⟩, LengthFilterLeOfFnEqMapTheory.valueNonneg_66 hk,
        by nlinarith [LengthFilterLeOfFnEqMapTheory.oneBound_35 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := LengthFilterLeOfFnEqMapTheory.inrEq_6 x i _ hf
      refine ⟨?_, ?_⟩
      · show subgroupAux_11 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

end Arithmetic.ConstTuple.RuleSystem
end
end

/- P.M34217 -/
section
open scoped NNReal
namespace Arithmetic.ConstTuple.RuleSystem
open Arithmetic.E

variable [CardAbs]

theorem constantSizeCUnfold : SubgroupElimCond := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ CardAbs.sz k := by have := CardAbs.facBd k; omega
  have hM : ∀ m : ι, maxSubgroup x m ≤ 1 := fun m => by
    unfold maxSubgroup
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show subgroupAux_14 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

end Arithmetic.ConstTuple.RuleSystem
end

/- P.M44421 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem nullEq_2 (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) :
    null p (ResGeo.PFC p) n k r τ γ U (j + 1) =
        null p (ResGeo.PFC p) n k r τ γ U j ⊔ submodSubfield_8 p n k r τ γ U j :=
  rfl

/-- 分情况证明与子域有关的存在性结论。 -/
theorem nullNeSubfield (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (w : Pt p ι (ResGeo.PFC p)) :
    ∀ (j : ℕ) (F : psIdl (ResGeo.PFC p) fun _ : ι => n), F ∈ null p (ResGeo.PFC p) n k r τ γ U j →
      ev (ResGeo.PFC p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submodSubfield_8 p n k r τ γ U i, ev (ResGeo.PFC p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNeA => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNeA (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNeA => by
    rw [nullEq_2] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0Aux : ev (ResGeo.PFC p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (ResGeo.PFC p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNeA (by rw [map_add, h, hb0Aux, add_zero])
      obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0Aux⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0Aux⟩

end chain

section constants
private theorem valueNonneg_52 (k s j : ℕ) : 0 ≤ mvPolyBound k s j := by
  unfold mvPolyBound mvPolyGt eCImpl
  split_ifs
  · exact le_rfl
  · positivity

theorem valueNonneg_99 (k : ℕ) : 0 ≤ eCImpl k := by
  unfold eCImpl; positivity

theorem intermediateFieldBound_3 {k s : ℕ} (hθ : 0 < intermediateFieldAux_2 k s) (j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc k s j := by
  unfold intermediateFieldIoc
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem intermediateFieldBound_2 (k s j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc_2 k s j := by
  unfold intermediateFieldIoc_2
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => valueNonneg_52 k s i))
  unfold mvPolyGt; positivity

theorem unfoldDivLeDivOfNonnegRightLe {k s i j : ℕ} (hij : i ≤ j) : arTuple k s i ≤ arTuple k s j := by
  unfold arTuple
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (valueNonneg_52 k s 1) (valueNonneg_99 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * eCImpl k) :=
      div_nonneg (sq_nonneg _) (by have := valueNonneg_99 k; positivity)
  linarith

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem univMemFilter (hs : 0 < s) : subgroupAux_10 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) =
    Finset.univ := by
  ext l
  simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | castGt | matrixMvPoly | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := matrixMvPoly.1.isLt; simp only; omega)
  · trivial

/-- 以 (4 * k ^ 2 + 2 * k + 1) * k 为上界。 -/
theorem cardLePow_7 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤
        (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : inrE (subgroupAux_11 ι κ φ n s) ≃ Σ l, Fin (subgroupAux_11 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, subgroupAux_11, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem finrankPos_2 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : psIdl (ResGeo.PFC p) dep) ∈ smDep5 p dep (ResGeo.PFC p) N := by
    rw [depIffSupp4]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [idlEqP] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem rMemSubmodDep {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : psIdl K dep}
    (hR : R ∈ smDep6 p dep K 1 (θ * N)) :
    R ∈ smDep p dep K (valLtOne2 T) (μ * N) ∧ R ∈ smDep p dep K 1 (μ * N) := by
  have hMulEqMulLeMulOfNonnegRight_4 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [depIffSupp]
    intro a ha
    have h1 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a :=
      suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith [(depIffSupp4.1 hR) a ha]
  · rw [depIffSupp]
    intro a ha
    linarith [(depIffSupp4.1 hR) a ha]
end count

end Arithmetic.ConstTuple
end
end

/- P.M60053 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

/-- 用反证法证明维数的比较关系。 -/
theorem finrankLeDep {b : Submodule K (DualCarrier p dep K N)} {F : psIdl K dep} {z : Pt p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ smDep6 p dep K 1 θ, F * Q ∈ mvPolyIffAeval p dep K N b) :
    (Module.finrank K (smDep6 p dep K 1 θ) : ℝ) ≤
        relativeFinrank (natEqPoly p dep K N (smDep4 dep K z (valLtOne2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : valLtOne2 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [valLtOne2]
  have := finrankBound_25 (a := natEqPoly p dep K N (smDep4 dep K z (valLtOne2 Finset.univ) θ)) (b := b)
    (M := (smDep6 p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [depEq_12, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : algIndepEqZero dep K z Q ∈ smDep7 p dep K 1 θ := qMemDep_7 hF h2
      have h4 := depMem16 (fun _ => zero_le_one) z hQ
      have h5 : algIndepEqZero dep K z Q = 0 := by
        by_contra h6Aux
        obtain ⟨a, ha⟩ := support_nonempty.2 h6Aux
        exact lt_asymm (depIffSupp5.1 h3 a ha) (depIffSupp4.1 h4 a ha)
      have h7 := trdeg2 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, depEqHom] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [relativeFinrank, le_sub_iff_add_le]
  exact_mod_cast this
end

end Arithmetic.ConstTuple
end
end

/- P.M06141 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)

section dep152
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → WittVectorSubfieldCarrier p)

def submodDep_16 : IhCases ι V → Submodule (ResGeo.PFC p) (smDep5 p dep (ResGeo.PFC p) N)
  | .t z T θ => (smDep4 dep _ (y z) (valLtOne2 T) (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  | .c ω γ => (smDep6 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype

def submodDep_8 : sm6 (IhCases ι V) → Submodule (ResGeo.PFC p) (smDep5 p dep (ResGeo.PFC p) N)
  | .atom a => submodDep_16 p dep N y a
  | .sup x x' => submodDep_8 x ⊓ submodDep_8 x'
  | .inf x x' => submodDep_8 x ⊔ submodDep_8 x'

def finrankSubmodDep (x x' : sm6 (IhCases ι V)) : ℝ :=
  ((Module.finrank (ResGeo.PFC p) (submodDep_8 p dep N y x') : ℝ) -
    Module.finrank (ResGeo.PFC p) (submodDep_8 p dep N y x ⊓ submodDep_8 p dep N y x' : Submodule _ _)) /
    Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)

def DepSubmodDepCond (w : sm6 (IhCases ι V)) (Q : psIdl (ResGeo.PFC p) dep) : Prop :=
  ∃ h : Q ∈ smDep5 p dep (ResGeo.PFC p) N, (⟨Q, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ submodDep_8 p dep N y w
end dep152

def evalWittVector (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) :
    Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def elimTraceEnd_2 (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → WittVectorSubfieldCarrier p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : WittVectorSubfieldCarrier p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : WittVectorSubfieldCarrier p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : WittVectorSubfieldCarrier p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : WittVectorSubfieldCarrier p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def valuesAux (n : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (v : elim6 ι s (trEnd ι n s k)) : sgA ι κ Unit s → WittVectorSubfieldCarrier p :=
  Pt.valBd3 (fun l => n - subgroupAux_11 ι κ Unit n s l) (elimTraceEnd_2 (s := s) (k := k) n z ρ pl v)
end values

section othersAux
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def elimTraceEnd (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
/-- 用elim6定义 elimTraceEnd_3。 -/
def elimTraceEnd_3 (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : elim6 ι s (trEnd ι n s k) → sgA ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end othersAux

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)

def PrimeDepCond_7 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (x x' x'' : sm6 (IhCases ι V)),
  x.eval (submodSubfield_13 p dep N y) = (submodDep_8 p dep N y x).dualAnnihilator ∧
  evalSubmodSubfield p dep N y x x' = finrankSubmodDep p dep N y x x' ∧
  0 ≤ evalSubmodSubfield p dep N y x x' ∧ evalSubmodSubfield p dep N y x x' ≤ 1 ∧
  (submodDep_8 p dep N y x' ≤ submodDep_8 p dep N y x → evalSubmodSubfield p dep N y x x' = 0) ∧
  evalSubmodSubfield p dep N y x x'' ≤ evalSubmodSubfield p dep N y x x' + evalSubmodSubfield p dep N y x' x'' ∧
  evalSubmodSubfield p dep N y x (x' ⊓ x'') ≤ evalSubmodSubfield p dep N y x x' + evalSubmodSubfield p dep N y x x'' ∧
  evalSubmodSubfield p dep N y (x ⊔ x') x'' ≤ evalSubmodSubfield p dep N y x x'' + evalSubmodSubfield p dep N y x' x''

def PrimeDepCond_12 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (v : V) (θ : ℝ) (x' : sm6 (IhCases ι V)) (F : psIdl (ResGeo.PFC p) dep),
  ev (ResGeo.PFC p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ smDep6 p dep (ResGeo.PFC p) 1 (θ * N), ∃ h : F * G ∈ smDep5 p dep (ResGeo.PFC p) N,
      (⟨F * G, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ submodDep_8 p dep N y x') →
  (Module.finrank (ResGeo.PFC p) (smDep6 p dep (ResGeo.PFC p) 1 (θ * N)) : ℝ) /
      Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) ≤
    evalSubmodSubfield p dep N y (.atom (.t v Finset.univ θ)) x'

def PrimeDepCond_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ)
    (y y' : ι → WittVectorSubfieldCarrier p) (T T' : Finset ι) (θ : ℝ),
        (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  smDep4 dep (ResGeo.PFC p) y (valLtOne2 T) θ ≤ smDep4 dep (ResGeo.PFC p) y' (valLtOne2 T') θ

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)

/-- 规定维特向量所需满足的全称条件。 -/
def PrimeMvPolyCond_14 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → supId (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl j))) ∈
      smDep p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1 k) ∧
  ∀ B : ProjH (fun _ : κ => n), supId (κ := κ) (φ := Unit) (s := s) p n
      (ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) ∈
    smDep p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1 (k * idlEqP p 1 B)

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)

/-- 规定维特向量所需满足的全称条件。 -/
def PrimeDepCond_8 (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVectorSubfieldCarrier p))
        (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : psIdl (ResGeo.PFC p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ →
          Q ∈ smDep p dep (ResGeo.PFC p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ smDep4 dep (ResGeo.PFC p)
          (Pt.valBd3 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : WittVectorSubfieldCarrier p)) (Ξ l))
              (valLtOne2 T) (θ' + θ)) →
      ∀ z : Fin d → WittVectorSubfieldCarrier p,
        Q ∈ smDep4 dep (ResGeo.PFC p) (Pt.valBd3 (fun l => n - dep l) fun l => eval z (Ξ l))
            (valLtOne2 T) θ'

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)
open modularCard

def NumFieldMvPolyCond_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) →
        TotalDegreeCoeffCond k Q J ρ →
  varLocalHeight (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

/-- 规定维特向量所需满足的全称条件。 -/
def NumFieldPrimeCond_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVectorSubfieldCarrier p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → WittVectorSubfieldCarrier p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : WittVectorSubfieldCarrier p) ^ elimTraceEnd_3 (s := s) (k := k) n e pl v l *
      valuesAux (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := ResGeo.PFC p)))^[n - subgroupAux_11 ι κ Unit n s l]
        (σ (elimTraceEnd (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)

namespace PrimeDepCond_7

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrankEq_37 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrankBound_78 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem valueNonneg_219 (A B : Submodule K W) : 0 ≤ relativeFinrank A B := by
  have := finrankBound_78 (le_sup_right : B ≤ A ⊔ B)
  unfold APF.PPM.relativeFinrank; linarith

theorem finrankBound_84 (A B : Submodule K W) : relativeFinrank A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold APF.PPM.relativeFinrank; linarith

omit [FiniteDimensional K W] in
theorem valueEqZero_276 {A B : Submodule K W} (h : A ≤ B) : relativeFinrank A B = 0 := by
  unfold APF.PPM.relativeFinrank; rw [sup_eq_right.2 h, sub_self]

theorem addBound_333 (A B C : Submodule K W) : relativeFinrank A C ≤ relativeFinrank A B + relativeFinrank B C := by
  have h1 := finrankEq_37 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrankBound_78 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrankBound_78 (le_inf le_sup_right le_sup_left)
  unfold APF.PPM.relativeFinrank; linarith

theorem addBound_271 (A B C : Submodule K W) : relativeFinrank A (B ⊓ C) ≤ relativeFinrank A B + relativeFinrank A C := by
  have h1 := finrankEq_37 (A ⊔ B) (A ⊔ C)
  have h2 := finrankEq_37 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrankBound_78 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrankBound_78 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold APF.PPM.relativeFinrank; linarith

theorem addBound_399 (A A' C : Submodule K W) : relativeFinrank (A ⊔ A') C ≤ relativeFinrank A C + relativeFinrank A' C := by
  have h1 := finrankEq_37 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrankBound_78 (sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrankBound_78 (le_inf le_sup_right le_sup_right)
  unfold APF.PPM.relativeFinrank; linarith

theorem dualAnnihilatorEqFinrank (A A' : Submodule K W) :
    relativeFinrank A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have e1' : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have e2' : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold APF.PPM.relativeFinrank
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem addBound_434 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem oneBound_174 {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem evalEqSubmodDep {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (x : sm6 (IhCases ι V)) :
    x.eval (submodSubfield_13 p dep N y) = (submodDep_8 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submodSubfield_13 p dep N y) ⊔ x'.eval (submodSubfield_13 p dep N y) =
      (submodDep_8 p dep N y x ⊓ submodDep_8 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submodSubfield_13 p dep N y) ⊓ x'.eval (submodSubfield_13 p dep N y) =
      (submodDep_8 p dep N y x ⊔ submodDep_8 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end PrimeDepCond_7

open PrimeDepCond_7 in
/-- 改写后证明条件 PrimeDepCond_7。 -/
theorem depX : PrimeDepCond_7 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) :=
      Nat.cast_nonneg _
  have he : ∀ w : sm6 (IhCases ι V), w.eval (submodSubfield_13 p dep N y) =
      (submodDep_8 p dep N y w).dualAnnihilator :=
    evalEqSubmodDep p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold evalSubmodSubfield finrankSubmodDep; rw [he, he, dualAnnihilatorEqFinrank]
  · exact div_nonneg (valueNonneg_219 _ _) hd
  · exact oneBound_174 (finrankBound_84 _ _) hd
  · intro h
    unfold evalSubmodSubfield
    rw [he, he, valueEqZero_276 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold evalSubmodSubfield; exact addBound_434 (addBound_333 _ _ _) hd
  · unfold evalSubmodSubfield
    exact addBound_434 (by
      show relativeFinrank _ (x'.eval (submodSubfield_13 p dep N y) ⊓ x''.eval (submodSubfield_13 p dep N y)) ≤ _
      exact addBound_271 _ _ _) hd
  · unfold evalSubmodSubfield
    exact addBound_434 (by
      show relativeFinrank (x.eval (submodSubfield_13 p dep N y) ⊔ x'.eval (submodSubfield_13 p dep N y)) _ ≤ _
      exact addBound_399 _ _ _) hd

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial NumberField ConstTuple
open APF.PPM (sm6 relativeFinrank)

namespace PrimeDepCond_12
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → WittVectorSubfieldCarrier p}

omit [Fintype ι] in
theorem evalLeSubmodDep (x : sm6 (IhCases ι V)) :
    x.eval (submodSubfield_13 p dep N y) ≤ (submodDep_8 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (submodSubfield_13 p dep N y) ⊔ x'.eval (submodSubfield_13 p dep N y) ≤
      (submodDep_8 p dep N y x ⊓ submodDep_8 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (submodSubfield_13 p dep N y) ⊓ x'.eval (submodSubfield_13 p dep N y) ≤
      (submodDep_8 p dep N y x ⊔ submodDep_8 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem submodDepLeDep (x : sm6 (IhCases ι V)) :
    (submodDep_8 p dep N y x).map (smDep5 p dep (ResGeo.PFC p) N).subtype ≤
      mvPolyIffAeval p dep (ResGeo.PFC p) N (x.eval (submodSubfield_13 p dep N y)) := by
  have h := depIff.1 (evalLeSubmodDep (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (submodDep_8 p dep N y x).dualAnnihilator =
      natEqPoly p dep (ResGeo.PFC p) N ((submodDep_8 p dep N y x).map
              (smDep5 p dep (ResGeo.PFC p) N).subtype) := by
    rw [natEqPoly, Submodule.comap_map_eq_of_injective (smDep5 p dep (ResGeo.PFC p) N).injective_subtype]
  rw [e, depEq_12]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem submodEqDep_2 (v : V) (θ : ℝ) :
    (sm6.atom (IhCases.t v Finset.univ θ) : sm6 (IhCases ι V)).eval (submodSubfield_13 p dep N y) =
      natEqPoly p dep (ResGeo.PFC p) N (smDep4 dep (ResGeo.PFC p) (y v) (valLtOne2 Finset.univ) (θ * N)) :=
  rfl

end PrimeDepCond_12

open PrimeDepCond_12 in
theorem depSubfield_2 : PrimeDepCond_12 := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ smDep6 p dep (ResGeo.PFC p) 1 (θ * N),
      F * Q ∈ mvPolyIffAeval p dep (ResGeo.PFC p) N (x'.eval (submodSubfield_13 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (smDep5 p dep (ResGeo.PFC p) N).subtype) hA
    exact submodDepLeDep x' hm
  have key := finrankLeDep (N := N) (b := x'.eval (submodSubfield_13 p dep N y)) (θ := θ * N) hF hb
  rw [← submodEqDep_2 (N := N) (y := y) v θ] at key
  rw [evalSubmodSubfield]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion

end

end
end

/- P.M37100 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF APF.PPM.WCP MvPolynomial ConstTuple
open APF.PPM (sm6)

namespace CardPrimeCond_8

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem addEq_111 (ω₁ ω₂ : ι → ℝ) (a : ProjH dep) :
    idlEqP p (fun l => ω₁ l + ω₂ l) a = idlEqP p ω₁ a + idlEqP p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
  | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem finsuppEq_12 [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : ProjH dep) :
    idlEqP p (valLtOne2 T) a = (Finsupp.weight (dep3 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := finsuppEqPow (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

omit [Fact p.Prime] in
theorem depMemFinsupp {S : Type} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : inrE dep → ℤ) (z : Pt p ι S)
    (hz : ∀ v : inrE dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : ProjH dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WVD.MulSubgroups.mvPEqMap2 Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem pMembership_6 {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WVD.mvP14 K fun v => -(w v : ℤ)).F 0 := WVD.mvPIffSupp.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp; positivity
end gen

section weights
variable {σ : Type}

theorem finsupp16 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem finsuppEq_36 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WVD.finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end weights

section subst
variable {p : ℕ} [Fact p.Prime] {S R σ : Type} [CommRing S] [CommRing R] {Φ : WVD.MulSubgroups S} {m : ℕ}

theorem mvPolyEval_10 (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WVD.AnalyticAtH Φ 0 m (f a))
    {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WVD.AnalyticAtH Φ γ m (u i))
    {P : MvPolynomial σ R} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) :
        WVD.AnalyticAtH Φ (e₀ * γ) m (eval₂ f u P) := by
  rw [eval₂_eq]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  have hprodA : ∀ t : Finset σ, WVD.AnalyticAtH Φ (((∑ i ∈ t, a i : ℕ) : ℤ) * γ) m (∏ i ∈ t, u i ^ a i) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using WVD.AnalyticAtH.ackMem
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  refine ((hf _).mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

/-- 用归纳法证明关于差的断言。 -/
theorem mvPolySubmod (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WVD.AnalyticAtH Φ 0 m (f a))
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, WVD.AnalyticAtH Φ 0 m (c i))
    (hu : ∀ i, WVD.AnalyticAtH Φ γ m (u i - c i)) (P : MvPolynomial σ R) :
    WVD.AnalyticAtH Φ γ m (eval₂ f u P - eval₂ f c P) := by
  have hu0 : ∀ i, WVD.AnalyticAtH Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using WVD.AnalyticAtH.aevalIff
  | add P Q hP hQ =>
    have e : eval₂ f u (P + Q) - eval₂ f c (P + Q) =
        (eval₂ f u P - eval₂ f c P) + (eval₂ f u Q - eval₂ f c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ f u (P * X i) - eval₂ f c (P * X i) =
        (eval₂ f u P - eval₂ f c P) * u i + eval₂ f c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    have hcP : WVD.AnalyticAtH Φ 0 m (eval₂ f c P) := by
      simpa using mvPolyEval_10 hm f hf le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).ofeqA (add_zero γ)).add ((hcP.mul (hu i)).ofeqA (zero_add γ))
end subst

section pointsFin
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def depAux_58 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

omit [Fintype ι] [Fintype κ] in
variable {p} in
theorem addBound_32 (hn : 0 < n) (l : sgA ι κ Unit s) : subgroupAux_11 ι κ Unit n s l ≤ n := by
  unfold subgroupAux_11; split <;> omega

variable (s) in
def subfieldSubgroup_2 (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) :
    Pt p (Bool × κ) (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) :=
  fun toAffPt =>
  if toAffPt.1 then eval₂ (WittVector.map C) (fun m =>
      aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ toAffPt.2) -
      aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))
  else aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl toAffPt.2))

theorem depSubfield {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n)
    (m : ℕ) :
    WVD.AnalyticAtH (dep4 p dep (ResGeo.PFC p) n Finset.univ) 1 m (aevalId p dep (ResGeo.PFC p) l) := by
  have h := depMem3 (p := p) (K := ResGeo.PFC p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem depSubfield_6 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (m : ℕ) (a : WittVectorSubfieldCarrier p) :
    WVD.AnalyticAtH (dep4 p dep (ResGeo.PFC p) n Finset.univ) 0 m
      (WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) dep) a) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _

/-- 分情况证明关于WVD.AnalyticAtH的断言。 -/
theorem depSubgroup {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (toAffPt : Bool × κ) (m : ℕ) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n Finset.univ) (k : ℤ) m
        (subfieldSubgroup_2 s p ρ toAffPt) := by
  have hm : Monotone (dep4 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n Finset.univ).F :=
      WVD.monotoneMvP _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (depSubfield (τ := sgA ι κ Unit s) (dep := subgroupAux_11 ι κ Unit n s) p
      (.inr (.inl toAffPt.2)) rfl m).mono hm hk'
  unfold subfieldSubgroup_2
  split_ifs
  · have hr := mvPolyEval_10 hm _ (depSubfield_6 p m) zero_le_one
      (fun l => depSubfield (τ := sgA ι κ Unit s) (dep := subgroupAux_11 ι κ Unit n s) p (.inl l) rfl m)
          (hρ toAffPt.2)
    rw [sub_eq_add_neg]
    exact (hr.ofeqA (by ring)).add hy.exAlgClos
  · exact hy
end pointsFin

section split
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def univFilter_23 : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = false
variable (κ) in
def univFilter_24 : Finset (Bool × κ) := Finset.univ.filter fun toAffPt => toAffPt.1 = true

theorem aevalEqEqElimInr_4 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = X (⟨(l, j), hj⟩ : inrE dep) := by
  simp only [aevalId, WittVector.coeff_mk]; exact dite_eq_left hj

theorem aevalEqEqZero_8 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (aevalId p dep (ResGeo.PFC p) l).coeff j = 0 := by
  simp only [aevalId, WittVector.coeff_mk]; exact dite_eq_right hj

theorem subfieldGtDep {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n)
    (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE dep => -(dep3 p n Finset.univ v : ℤ)) (-1) m
      (aevalId p dep (ResGeo.PFC p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [aevalEqEqElimInr_4 p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(dep3 p n Finset.univ (⟨(l, j), hj⟩ : inrE dep) : ℤ) := by
      simp [dep3, hl]
    rw [hw]; exact WVD.mvPMem2 _ _
  · rw [aevalEqEqZero_8 p l hj]; exact zero_mem _

/-- 改写后证明系数的归属条件。 -/
theorem subfieldSubgroupMemSubfield (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (v : inrE (depAux_58 κ n)) :
    (subfieldSubgroup_2 s p ρ v.1.1).coeff v.1.2 ∈
      (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (subgroupAux_11 ι κ Unit n s) =>
        -(dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ)).F
            (-(dep3 p n (univFilter_23 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < subgroupAux_11 ι κ Unit n s (.inr (.inl c)) := hj
    have hc : (subfieldSubgroup_2 s p ρ (false, c)).coeff j =
        X (⟨(.inr (.inl c), j), hj'⟩ : inrE (subgroupAux_11 ι κ Unit n s)) :=
      aevalEqEqElimInr_4 p (dep := subgroupAux_11 ι κ Unit n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ univFilter_23 κ := by simp [univFilter_23]
    have h2 : (.inr (.inl c) : sgA ι κ Unit s) ∈ subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ := by
      simp [subgroupAux_29]
    have hw : (dep3 p n (univFilter_23 κ) (⟨((false, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ) =
        dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)
                (⟨(.inr (.inl c), j), hj'⟩ : inrE (subgroupAux_11 ι κ Unit n s)) := by
      simp only [dep3]; rw [ite_eq_left h1, ite_eq_left h2]; rfl
    rw [hc, hw]; exact WVD.mvPMem2 _ _
  · have hw : (dep3 p n (univFilter_23 κ) (⟨((true, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ) = 0 := by
      simp [dep3, univFilter_23]
    rw [hw]; exact pMembership_6 _ _

theorem monotoneDep_2 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) : Monotone (dep10 dep (ResGeo.PFC p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WVD.monotoneMvP _ h (AddSubgroup.mem_comap.1 hP))

theorem pMemDep_5 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) (P : psIdl (ResGeo.PFC p) dep) :
        P ∈ (dep10 dep (ResGeo.PFC p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (pMembership_6 _ _)

theorem depSubfield_10 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : Pt p τ (ResGeo.PFC p)) (m : ℕ) (w : WittVector p (psIdl (ResGeo.PFC p) dep)) :
    WVD.AnalyticAtH (dep10 dep (ResGeo.PFC p) n T y) 0 m w := fun j _ => by
  rw [zero_mul]; exact pMemDep_5 p T y _

omit [Fintype κ] [DecidableEq κ] in
variable {p} in
theorem valuesAux_4 {k : ℕ} (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (v : elim6 ι s (trEnd ι n s k)) (l : sgA ι κ Unit s) (hl : subgroupAux_11 ι κ Unit n s l = n) :
    valuesAux (s := s) (k := k) n z ρ pl v l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl v l := by
  simp only [valuesAux, Pt.valBd3, hl, Nat.sub_self, Function.iterate_zero, id]

variable {p} in
/-- 借助整数运算证明系数的归属条件。 -/
theorem subfieldSubgroupMemDep {k : ℕ} (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (i : Fin s) (g : ι → Fin (trEnd ι n s k + 1)) (v : inrE (depAux_58 κ n)) :
    (subfieldSubgroup_2 s p ρ v.1.1).coeff v.1.2 ∈
      (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := Unit) κ i)
        (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))).F
        (-(dep3 p n (univFilter_24 κ) v : ℤ)) := by
  set y := valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) with hy
  have hmI := monotoneDep_2 p (n := n) (dep := subgroupAux_11 ι κ Unit n s) (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (dep3 p n (univFilter_24 κ) (⟨((false, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ) = 0 := by
      simp [dep3, univFilter_24]
    rw [hw]; exact pMemDep_5 p _ _ _
  · have hn : 0 < n := by have : j < n := hj; omega
    have hU : ∀ l : sgA ι κ Unit s, l ∈ subgroupAux_10 (ι := ι) (φ := Unit) κ i → subgroupAux_11 ι κ Unit n s l = n →
        WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y)
            (-1) (n - 1)
          (aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) l -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y l) :=
                fun l hl hd => by
      have h := depMem9 (p := p) (K := ResGeo.PFC p) (dep := subgroupAux_11 ι κ Unit n s) (n := n)
        (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have h3 : eval₂ (WittVector.map C)
        (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y
            (.inl m)) (ρ c) =
        Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y
            (.inr (.inl c)) := by
      simp only [Pt.map, hy, valuesAux_4 z ρ pl _ (.inl _) rfl,
        valuesAux_4 z ρ pl _ (.inr (.inl c)) rfl, elimTraceEnd_2, MvPolynomial.eval, coe_eval₂Hom]
      rw [hom_eval₂, RingHom.comp_id]
    have hsub := mvPolySubmod hmI (WittVector.map C) (fun _ => depSubfield_10 p _ y _ _)
        (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y
          (.inl m))
      (u := fun m => aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m))
      (fun m => depSubfield_10 p _ y _ _)
      (fun m => hU (.inl m) (by simp [subgroupAux_10]) rfl) (ρ c)
    have hE : WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n
        (subgroupAux_10 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
        (subfieldSubgroup_2 s p ρ (true, c)) := by
      have e : subfieldSubgroup_2 s p ρ (true, c) =
          (eval₂ (WittVector.map C) (fun m =>
              aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
            eval₂ (WittVector.map C)
              (fun m => Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y
                  (.inl m)) (ρ c)) +
          -(aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c)) -
            Pt.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) y
                (.inr (.inl c))) := by
        show eval₂ (WittVector.map C) (fun m =>
            aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
          aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [subgroupAux_10]) rfl).exAlgClos
    have hw : (-(dep3 p n (univFilter_24 κ) (⟨((true, c), j), hj⟩ : inrE (depAux_58 κ n)) : ℤ)) =
        -1 * (p : ℤ) ^ j := by
      simp [dep3, univFilter_24, depAux_58]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section depAux_154
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def subfieldAux_53 : Pt p κ (psIdl (ResGeo.PFC p) (depAux_58 κ n)) := fun c =>
  aevalId p (depAux_58 κ n) (ResGeo.PFC p) (false, c) + aevalId p (depAux_58 κ n) (ResGeo.PFC p) (true, c)

/-- 由双向不等式得到Finsupp.weight的等式。 -/
theorem finsuppEq_37 (B : ProjH (fun _ : κ => n)) (a : ProjH (depAux_58 κ n))
    (ha : a ∈ (ev (ResGeo.PFC p) (fun _ : κ => n) (subfieldAux_53 κ n p) (monomial B 1)).support) :
    Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (dep3 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : inrE (depAux_58 κ n) → ℤ) (c : ResGeo.PFC p),
      algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (depAux_58 κ n)) c ∈
          (WVD.mvP14 (ResGeo.PFC p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c
  apply le_antisymm
  · have hV : ∀ c m, WVD.AnalyticAtH (dep4 p (depAux_58 κ n) (ResGeo.PFC p) n Finset.univ) 1 m
        (subfieldAux_53 κ n p c) :=
      fun c m => (depSubfield p (τ := Bool × κ) (dep := depAux_58 κ n) (false, c) rfl m).add
        (depSubfield p (τ := Bool × κ) (dep := depAux_58 κ n) (true, c) rfl m)
    have h := depMemFinsupp (dep4 p (depAux_58 κ n) (ResGeo.PFC p) n Finset.univ) (hK _)
      (fun v : inrE (fun _ : κ => n) => (dep3 p n Finset.univ v : ℤ)) (subfieldAux_53 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (dep3 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [WVD.finsupp2, WVD.finsupp2] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WVD.AnalyticAtH (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (depAux_58 κ n) =>
        -(dep3 p n Finset.univ v : ℤ)) (-1) m (subfieldAux_53 κ n p c) :=
      fun c m => (subfieldGtDep p (τ := Bool × κ) (dep := depAux_58 κ n) (false, c) rfl m).add
        (subfieldGtDep p (τ := Bool × κ) (dep := depAux_58 κ n) (true, c) rfl m)
    have h := depMemFinsupp (WVD.mvP14 (ResGeo.PFC p) fun v : inrE (depAux_58 κ n) =>
        -(dep3 p n Finset.univ v : ℤ))
      (hK _) (fun v : inrE (fun _ : κ => n) => -(dep3 p n Finset.univ v : ℤ)) (subfieldAux_53 κ n p)
          (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(dep3 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [dep3]
        rw [e]; exact h1) B
    have h2 := WVD.mvPIffSupp.1 h a ha
    rw [finsupp16, finsupp16] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- 分情况证明维特向量的等式。 -/
theorem subfieldEqSupEq (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (B : ProjH (fun _ : κ => n)) :
    ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 s p ρ)
        (ev (ResGeo.PFC p) (fun _ : κ => n) (subfieldAux_53 κ n p) (monomial B 1)) =
      supId (κ := κ) (φ := Unit) (s := s) p n
              (ev (ResGeo.PFC p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : psIdl (ResGeo.PFC p) (depAux_58 κ n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) :=
    (ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) :
      psIdl (ResGeo.PFC p) (depAux_58 κ n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s))
  let ε : psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s) :=
    (supId (ι := ι) (κ := κ) (φ := Unit) (s := s) p n :
      psIdl (ResGeo.PFC p) (fun _ : ι => n) →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s))
  have hb : ∀ b : Bool, WittVector.truncate n
      (WittVector.map σ (aevalId p (depAux_58 κ n) (ResGeo.PFC p) (b, c))) =
      WittVector.truncate n (subfieldSubgroup_2 s p ρ (b, c)) := fun b =>
    wittVecE2 (p := p) (K := ResGeo.PFC p) (dep := depAux_58 κ n)
        (subfieldSubgroup_2 (n := n) s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (aevalId p (fun _ : ι => n) (ResGeo.PFC p) m) =
      aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [aevalEqEqElimInr_4 p (dep := fun _ : ι => n) m hjm,
        aevalEqEqElimInr_4 p (dep := subgroupAux_11 ι κ Unit n s) (.inl m)
            (show j < subgroupAux_11 ι κ Unit n s (.inl m) from hjm)]
      show rename (elimInrSubgroup (κ := κ) (φ := Unit) (s := s) n)
        (X (⟨(m, j), hjm⟩ : inrE (fun _ : ι => n)) : psIdl (ResGeo.PFC p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [aevalEqEqZero_8 p (dep := fun _ : ι => n) m hjm,
        aevalEqEqZero_8 p (dep := subgroupAux_11 ι κ Unit n s) (.inl m)
            (show ¬ j < subgroupAux_11 ι κ Unit n s (.inl m) from hjm), map_zero]
  have hC : (WittVector.map (p := p) ε).comp
        (WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι => n))) =
      WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) := by
    refine RingHom.ext fun w => WittVector.ext fun j => ?_
    simp only [RingHom.comp_apply, WittVector.map_coeff]
    exact MvPolynomial.algHom_C (supId (ι := ι) (κ := κ) (φ := Unit) (s := s) p n) _
  have htrAux : WittVector.truncate n (WittVector.map σ (subfieldAux_53 κ n p c)) =
      WittVector.truncate n (WittVector.map ε (evalWittVector p n ρ c)) := by
    rw [evalWittVector, hom_eval₂, hC, funext hε, subfieldAux_53, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c)) +
      (eval₂ (WittVector.map C) (fun m =>
          aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inl m)) (ρ c) -
        aevalId p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) htrAux
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      WittVector.map_coeff] at h
  exact h
end depAux_154

section mono
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

/-- 逐点验证积的归属条件。 -/
theorem subfieldSubfieldSubgroup (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : ProjH (depAux_58 κ n)) :
    ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1) ∈
      smDep p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) 1
              (k * idlEqP p (valLtOne2 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) (dep := depAux_58 κ n)
    (dep4 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (depAux_58 κ n) => (k : ℤ) * (dep3 p n Finset.univ v : ℤ)) (subfieldSubgroup_2 (n := n) s p ρ)
        (fun v => by
      have h1 := (depSubgroup (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (dep3 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by
        simp [dep3, depAux_58]
      rw [e]; exact h1) a
  rw [finsuppEq_36] at h
  refine depIffSupp.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [WVD.finsupp2] at h2
  have h3 : (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ Unit s))) b : ℝ) ≤
      k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : idlEqP p (1 : sgA ι κ Unit s → ℝ) b =
      idlEqP p (valLtOne2 (Finset.univ : Finset (sgA ι κ Unit s))) b := by
    congr 1; funext l; simp [valLtOne2]
  rw [e1, finsuppEq_12 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (n := n) (addBound_32 hn) Finset.univ b,
    finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ Unit s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (Finset.univ : Finset (sgA ι κ Unit s))) b : ℝ) *
            ((p : ℝ) / (p : ℝ) ^ n) := by
          ring
    _ ≤ k * (Finsupp.weight (dep3 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) *
        ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

/-- 逐步推得ev的归属条件。 -/
theorem subfieldSubfieldSubgroup_2 (hn : 0 < n) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (a : ProjH (depAux_58 κ n)) :
    ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1) ∈
      smDep3 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (valLtOne2 (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ))
        (idlEqP p (valLtOne2 (univFilter_23 κ)) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) (dep := depAux_58 κ n)
    (WVD.mvP14 (ResGeo.PFC p) fun w : inrE (subgroupAux_11 ι κ Unit n s) =>
      -(dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WVD.mvPMem _ c)
    (fun v : inrE (depAux_58 κ n) => -(dep3 p n (univFilter_23 κ) v : ℤ)) (subfieldSubgroup_2 (n := n) s p ρ)
        (subfieldSubgroupMemSubfield p ρ) a
  rw [finsupp16] at h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h b hb
  rw [finsupp16] at h2
  have h3 : (Finsupp.weight (dep3 p n (univFilter_23 κ)) a : ℝ) ≤
      (Finsupp.weight (dep3 p n (subgroupAux_29 (ι := ι) (φ := Unit) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppEq_12 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (n := n) (addBound_32 hn) _ b,
    finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (univFilter_23 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (univFilter_23 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
/-- 逐步推得algIndepEqZero的归属条件。 -/
theorem subgroupSubfield_2 (hn : 0 < n) {k : ℕ} (z : ι → WittVectorSubfieldCarrier p)
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (pl : ℕ → ι) (i : Fin s) (g : ι → Fin (trEnd ι n s k + 1)) (a : ProjH (depAux_58 κ n)) :
    algIndepEqZero (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
             (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))
             (ev (ResGeo.PFC p) (depAux_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) (monomial a 1)) ∈
      smDep3 p (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) (valLtOne2 (subgroupAux_10 (ι := ι) (φ := Unit) κ i))
        (idlEqP p (valLtOne2 (univFilter_24 κ)) a) := by
  have h := depMemFinsupp (K := ResGeo.PFC p) (dep := depAux_58 κ n)
    (dep10 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p) n (subgroupAux_10 (ι := ι) (φ := Unit) κ i)
      (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))))
    (fun c => pMemDep_5 p _ _ _) (fun v : inrE (depAux_58 κ n) => -(dep3 p n (univFilter_24 κ) v : ℤ))
    (subfieldSubgroup_2 (n := n) s p ρ) (subfieldSubgroupMemDep z ρ pl i g) a
  rw [finsupp16] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine depIffSupp3.2 fun b hb => ?_
  have h2 := WVD.mvPIffSupp.1 h' b hb
  rw [finsupp16] at h2
  have h3 : (Finsupp.weight (dep3 p n (univFilter_24 κ)) a : ℝ) ≤
      (Finsupp.weight (dep3 p n (subgroupAux_10 (ι := ι) (φ := Unit) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [finsuppEq_12 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (n := n) (addBound_32 hn) _ b,
    finsuppEq_12 (p := p) (dep := depAux_58 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (dep3 p n (univFilter_24 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (dep3 p n (univFilter_24 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main

theorem qMemSubmodDep_7 {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime]
    (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → WittVectorSubfieldCarrier p) (x₀ : sm6 (IhCases τ V)) (l : List (sm6 (IhCases τ V)))
    {q : smDep5 p dep (ResGeo.PFC p) N} (h₀ : q ∈ submodDep_8 p dep N y x₀)
    (h : ∀ x ∈ l, q ∈ submodDep_8 p dep N y x) :
    q ∈ submodDep_8 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ submodDep_8 p dep N y x ⊓ submodDep_8 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' =>
        h x' (List.mem_cons_of_mem _ hx')⟩

theorem mulEqSupp2 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main

end CardPrimeCond_8

end Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
end
end

/- P.M71588 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial

abbrev ArithCarrier (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev ArithCarrier_3 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def evalIff5 : ArithCarrier ι φ s := Sum.inr (Sum.inl ())
def inrA (j : Fin s) (f : φ) (a : Fin 4) : ArithCarrier ι φ s := Sum.inr (Sum.inr ((j, f), a))

def mvPolySupport (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def mvPolySupport_3 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def trEqMul (k : ℕ) : ℕ := 1000 * k ^ 8
def mvPolySupport_2 (k : ℕ) : ℕ := 4 * k
def zilberHeights (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(mvPolySupport n k : ℝ) * τ l⌉₊
def supportSup (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (ArithCarrier ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι φ s)
      (E - Finsupp.weight w a))
    (U.coeff a)
def subgroupAux_14 (n k : ℕ) : ℝ := (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) / mvPolySupport_2 k
def inlSubgroup (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : ArithCarrier ι φ s → ℝ
  | Sum.inl l => zilberHeights n k τ l * subgroupAux_14 n k
  | Sum.inr (Sum.inl _) => subgroupAux_14 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (mvPolySupport_2 k : ℝ)), supportSup (zilberHeights n k τ) (u j f) * subgroupAux_14 n k,
      (1 / 4 + mvPolySupport_3 k) / mvPolySupport_2 k, (1 / (mvPolySupport n k : ℝ) + 2 * mvPolySupport_3 k) / mvPolySupport_2 k] : Fin 4 → ℝ) a
def inrAevalIff_2 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / mvPolySupport_2 k
def inrAevalIff (s : ℕ) (j : ℕ) (f : φ) : ArithCarrier ι φ s := if h : j < s then inrA ⟨j, h⟩ f 0 else evalIff5

def logMvPoly (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((mvPolySupport n k : ℝ) * Real.log q)⌉₊
/-- 用ArithCarrier_3定义 mvPolyAux_53。 -/
def mvPolyAux_53 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ArithCarrier_3 κ φ s → MvPolynomial (ArithCarrier ι φ s) ℤ
  | Sum.inl i => hom (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (zilberHeights n k τ) (supportSup (zilberHeights n k τ) (u j f)) (u j f) - X (inrA j f 0) * X
                             (inrA j f 1),
      X (inrA j f 2) * X evalIff5 + X (inrA j f 3) * X (inrA j f 0) - 1] : Fin 2 → MvPolynomial (ArithCarrier ι φ s) ℤ) a
end

end Arithmetic.E.ConstStmt

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial

def CardCond_43 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (ArithCarrier ι φ s) ≤ trEqMul k ∧ Fintype.card (ArithCarrier_3 κ φ s) ≤ trEqMul k ∧ Fintype.card φ ≤ trEqMul k ∧ n ≤
      trEqMul k ∧ s ≤ trEqMul k ∧
    k < trEqMul k ∧ 1 ≤ k

end Arithmetic.E.ConstStmt

end

end

namespace Arithmetic.E.ConstStmt

theorem cardCond : CardCond_43 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have pointsAux_14 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [trEqMul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

end Arithmetic.E.ConstStmt

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial

namespace CardMvPolyCond_3

theorem powEq_111 (n k : ℕ) : (mvPolySupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [mvPolySupport]

theorem powLeRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : zilberHeights n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold zilberHeights
  rw [Nat.ceil_le, powEq_111]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

end CardMvPolyCond_3

end Arithmetic.E.ConstStmt

end

end
end

/- P.M02278 -/
section
namespace Arithmetic.ConstTuple

theorem valueEqZero_848 (M : ℕ) : arTuple4 0 M = 0 := rfl

theorem addEqPow_48 (l M : ℕ) : arTuple4 (l + 1) M = 2 * M + arTuple4 l (8 * (2 * M + 1) ^ 2) := rfl

theorem powLePowLeftLe : ∀ (l M M' : ℕ), M ≤ M' → arTuple4 l M ≤ arTuple4 l M'
  | 0, M, M', _ => by simp [valueEqZero_848]
  | l + 1, M, M', h => by
    rw [addEqPow_48, addEqPow_48]
    have h1 : 8 * (2 * M + 1) ^ 2 ≤ 8 * (2 * M' + 1) ^ 2 := by
      have : 2 * M + 1 ≤ 2 * M' + 1 := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have h2 := powLePowLeftLe l _ _ h1
    omega

theorem addBound_555 (l M : ℕ) : arTuple4 l M ≤ arTuple4 (l + 1) M := by
  rw [addEqPow_48]
  have h1 : M ≤ 8 * (2 * M + 1) ^ 2 := by nlinarith
  have h2 := powLePowLeftLe l _ _ h1
  omega

theorem reflLeRflLe (M l l' : ℕ) (h : l ≤ l') : arTuple4 l M ≤ arTuple4 l' M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (addBound_555 _ M)

theorem powBoundAux_1756 (a b : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + b ≤ (a + b) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := powBoundAux_1756 a b (k + 1) (by omega)
    have e1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have e2 : (a + b) ^ (k + 2) = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
    have h3 : (a ^ (k + 1) + b) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
      Nat.mul_le_mul_right _ ih
    have h4 : b ≤ b * b := Nat.le_mul_self b
    rw [e1, e2]
    nlinarith [Nat.zero_le (a ^ (k + 1) * b), Nat.zero_le (b * a)]

theorem powBoundAux_1366 (M : ℕ) : 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M ≤ (8 * M + 8) ^ 3 := by
  nlinarith [Nat.zero_le (M * M * M), Nat.zero_le (M * M), Nat.zero_le M]

theorem powBoundAux_1659 : ∀ (l M : ℕ), arTuple4 l M ≤ (8 * M + 8) ^ (3 ^ l)
  | 0, M => by simp [valueEqZero_848]
  | l + 1, M => by
    rw [addEqPow_48]
    set X := 8 * (2 * M + 1) ^ 2 with hX
    have ih := powBoundAux_1659 l X
    have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (8 * X + 8) ^ (3 ^ l) + 2 * M ≤ (8 * X + 8 + 2 * M) ^ (3 ^ l) :=
      powBoundAux_1756 _ _ _ hk
    have h2 : (8 * X + 8 + 2 * M) ^ (3 ^ l) ≤ ((8 * M + 8) ^ 3) ^ (3 ^ l) :=
      Nat.pow_le_pow_left (by rw [hX]; exact powBoundAux_1366 M) _
    have h3 : ((8 * M + 8) ^ 3) ^ (3 ^ l) = (8 * M + 8) ^ (3 ^ (l + 1)) := by
      rw [← pow_mul, pow_succ 3 l, Nat.mul_comm (3 ^ l) 3]
    omega

theorem powBoundLeTrans : MatrixIntermediateFieldCond_3 := by
  refine ⟨fun l l' M M' hl hM => ?_, powBoundAux_1659⟩
  exact le_trans (powLePowLeftLe l M M' hM) (reflLeRflLe M' l l' hl)

end Arithmetic.ConstTuple
end

/- P.M34170 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple

theorem intermediateFieldEqPow (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldAux_2 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have hk0Aux : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; field_simp
  unfold intermediateFieldAux_2 mvPolyBound mvPolyGt
  rw [ite_eq_right one_ne_zero, hr, div_pow, one_pow]
  unfold eCImpl
  push_cast
  field_simp
  ring

theorem powBoundAux_163 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem powEq_58 (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldAux_7 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold intermediateFieldAux_7
  rw [intermediateFieldEqPow k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

/-- 分情况证明 intermediateFieldIoc_2 k s 0 < 1。 -/
theorem oneStrictBound_12 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : intermediateFieldIoc_2 k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Aux : (0 : ℝ) < k := by linarith
  have hq : 0 < mvPolyGt k := by unfold mvPolyGt; positivity
  have hreImpl : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; field_simp
  have hr0 : 0 ≤ eCImpl k / (k : ℝ) ^ 2 := by rw [hreImpl]; positivity
  have hPowLeT_2 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [hreImpl, div_le_one (by positivity)]; linarith
  have hMulNonneg : (k : ℝ) * (eCImpl k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [hreImpl, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htermA : ∀ i ∈ Finset.Ioc 0 s,
      mvPolyBound k s i ≤ 1 / (4 * mvPolyGt k) * (eCImpl k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold mvPolyBound
    rw [ite_eq_right (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [ite_eq_right h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i ≤ 1 / (4 * mvPolyGt k) * (k * (eCImpl k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum htermA).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
        Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have intermediateFieldAdjoin_53 : intermediateFieldAux_2 k s ≤ 1 / 2 := by
    rw [intermediateFieldEqPow k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast powBoundAux_163 k s hk
  have hqs : mvPolyGt k * ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i ≤ (k * (eCImpl k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ mvPolyGt k * (1 / (4 * mvPolyGt k) * (k * (eCImpl k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold intermediateFieldIoc_2
  linarith

theorem intermediateFieldPos_2 (k s : ℕ) (hk : 1 ≤ k) : 0 < intermediateFieldAux_2 k s := by
  have hX2 := powBoundAux_163 k s hk
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [intermediateFieldEqPow k s hk]
  exact one_div_pos.mpr hXPos

end Arithmetic.ConstTuple
end
end

/- P.M09725 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Module
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)

abbrev ArithAllDegreesFormCarrier (r : ℕ) : Type := Fin 10 ⊕ Fin (r ^ 2 + 1)

def mvPolyAux_33 {R : Type} [CommRing R] (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) :
    Fin 5 → MvPolynomial (ArithAllDegreesFormCarrier r) R :=
  ![C (s₀ ^ r) * rename ![.inl 0, .inl 1] G - X (.inl 2) ^ r * X (.inl 3),
    C n₀ * rename ![.inl 0, .inl 1] G - (∏ j, X (.inr j) ^ ex r j) * X (.inl 6),
    X (.inl 4) * X (.inl 2) + X (.inl 5) * X (.inl 7) - C s₀,
    X (.inl 7) - X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1),
    X (.inl 8) * X (.inl 0) + X (.inl 9) * X (.inl 1) - C M]

def mvPolyAux_46 {R : Type} [CommRing R] (j : ℕ) (G : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C (j : R) * X 1, X 1] G

structure NumFieldMvPolyRelInlData {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (h N A o : ℝ)
    (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvPolyAux_33 r K G s₀ n₀ M i) = 0
  lead : eval ![0, 1] G ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  castNonnegDivNonneg : r * varLocalHeight s₀ ≤ o ∧ varLocalHeight n₀ ≤ o ∧ varLocalHeight M ≤ o ∧ ∀ i, varLocalHeight (G.coeff i) ≤ o
  range : 0 ≤ A ∧ A ≤ q * h + o
  point : varLocalHeight (z (.inl 0)) ≤ h + o ∧ varLocalHeight (z (.inl 1)) ≤ h + o ∧ h - o ≤ logNorm (z (.inl 0))
  unit : r * varLocalHeight (z (.inl 2)) ≤ q * h - A + o ∧ varLocalHeight (z (.inl 3)) ≤ A + o
  mvP4 : K * (h - o) + ((1 - 2 / r) * A - N - o) ≤ logNorm (z (.inl 7))
  all : ∀ l, varLocalHeight (z l) ≤ (K + q + 1) * (h + o)

def logFinrank_7 (q r : ℕ) (F : Type) [Field F] [NumberField F] (H : ℝ) : ℝ :=
  100 * ((q : ℝ) + r) ^ 5 * (H + (1 + Real.log (finrank ℚ F) + logRootDiscr F))

def NumFieldMvPolyCond_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
      (a b : 𝓞 F), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ H → (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
        eval ![a, b] G ≠ 0 →
    logFinrank_7 q r F H ≤ AbcStatement.ht ((a : F) / b) →
    ∃ (j : ℕ) (A : ℝ) (z : ArithAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
      NumFieldMvPolyRelInlData q r K (mvPolyAux_46 j G) (AbcStatement.ht ((a : F) / b)) (heightOneSpectrumIntVal_2 q G a b) A
          (logFinrank_7 q r F H) z s₀ n₀ M

end Arithmetic.AllDegreesForm
end
end
