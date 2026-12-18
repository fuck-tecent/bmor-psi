import Mathlib
import Conjectures.ArxivProblems.MagicStateRank.EuclideanPrice
import Conjectures.ArxivProblems.MagicStateRank.StabilizerCore

/-!
# Controlled-SWAP Witness Lower Bound

Places two unit equilateral triangles `(ptA, ptB, ptC)` and `(ptA', ptB', ptC)`
sharing `ptC = (0, 0)` symmetrically in the Euclidean plane, contracts two copies
of the controlled-SWAP witness `PsiTensor k` at `ptC` to obtain `I + X ⊗ SWAP`,
and uses sharp subadditivity (`sharp_add_le`) at `k = 32` to prove that at least
one of the two triangles has spectral log-price at least `259 / 4 = 64 + 3/4`
(strictly exceeding the tripartite stabilizer upper bound `(4 * 32 + 1) / 2 = 258 / 4`
by `1 / 4`).
-/

noncomputable section

namespace MagicStateRank

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped BigOperators

/-! ## Planar five-point configuration -/

def ptC  : Plane := WithLp.toLp 2 ![0, 0]
def ptA  : Plane := WithLp.toLp 2 ![-Real.sqrt 3 / 2, 1 / 2]
def ptB  : Plane := WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2]
def ptA' : Plane := WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2]
def ptB' : Plane := WithLp.toLp 2 ![Real.sqrt 3 / 2, 1 / 2]

lemma plane_dist_eq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁] : Plane) (WithLp.toLp 2 ![x₂, y₂]) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma dist_ptA_ptB : dist ptA ptB = 1 := by
  rw [ptA, ptB, plane_dist_eq]
  norm_num

lemma dist_ptB_ptC : dist ptB ptC = 1 := by
  rw [ptB, ptC, plane_dist_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : (-Real.sqrt 3 / 2 - 0) ^ 2 + (-1 / 2 - 0) ^ 2 = 1 := by nlinarith
  rw [hval, Real.sqrt_one]

lemma dist_ptC_ptA : dist ptC ptA = 1 := by
  rw [ptC, ptA, plane_dist_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : (0 - -Real.sqrt 3 / 2) ^ 2 + (0 - 1 / 2) ^ 2 = 1 := by nlinarith
  rw [hval, Real.sqrt_one]

lemma dist_ptA'_ptB' : dist ptA' ptB' = 1 := by
  rw [ptA', ptB', plane_dist_eq]
  norm_num

lemma dist_ptB'_ptC : dist ptB' ptC = 1 := by
  rw [ptB', ptC, plane_dist_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : (Real.sqrt 3 / 2 - 0) ^ 2 + (1 / 2 - 0) ^ 2 = 1 := by nlinarith
  rw [hval, Real.sqrt_one]

lemma dist_ptC_ptA' : dist ptC ptA' = 1 := by
  rw [ptC, ptA', plane_dist_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : (0 - Real.sqrt 3 / 2) ^ 2 + (0 - -1 / 2) ^ 2 = 1 := by nlinarith
  rw [hval, Real.sqrt_one]

lemma dist_ptA_ptA' : dist ptA ptA' = 2 := by
  rw [ptA, ptA', plane_dist_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : (-Real.sqrt 3 / 2 - Real.sqrt 3 / 2) ^ 2 + (1 / 2 - -1 / 2) ^ 2 = 4 := by nlinarith
  rw [hval]
  norm_num

lemma dist_ptB_ptB' : dist ptB ptB' = 2 := by
  rw [ptB, ptB', plane_dist_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : (-Real.sqrt 3 / 2 - Real.sqrt 3 / 2) ^ 2 + (-1 / 2 - 1 / 2) ^ 2 = 4 := by nlinarith
  rw [hval]
  norm_num

lemma dist_ptA_ptB' : dist ptA ptB' = Real.sqrt 3 := by
  rw [ptA, ptB', plane_dist_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : (-Real.sqrt 3 / 2 - Real.sqrt 3 / 2) ^ 2 + (1 / 2 - 1 / 2) ^ 2 = 3 := by nlinarith
  rw [hval]

lemma dist_ptB_ptA' : dist ptB ptA' = Real.sqrt 3 := by
  rw [ptB, ptA', plane_dist_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : (-Real.sqrt 3 / 2 - Real.sqrt 3 / 2) ^ 2 + (-1 / 2 - -1 / 2) ^ 2 = 3 := by nlinarith
  rw [hval]

/-! ## Layouts for `PsiTensor` and its four-party contraction -/

/-- Site assignment for `PsiIdx k`: `A = A₀ ⊕ A₁`, `B = B`, `C = C₁ ⊕ C₂`. -/
def psiSite (A B C : Plane) {k : ℕ} : PsiIdx k → Plane
  | Sum.inl _ => A
  | Sum.inr (Sum.inl _) => B
  | Sum.inr (Sum.inr _) => C

/-- Layout placing `PsiIdx k → ZMod 2` at planar sites `(A, B, C)`. -/
def psiLayout (A B C : Plane) (k : ℕ) : Layout Plane (PsiIdx k → ZMod 2) :=
  Layout.pi (fun i => Layout.atom (psiSite A B C i) (ZMod 2))

lemma psiLayout_supp (A B C : Plane) (k : ℕ) :
    (psiLayout A B C k).supp ⊆ Set.range ![A, B, C] := by
  refine (Layout.supp_pi _).trans (Set.iUnion_subset fun i => ?_)
  refine (Layout.supp_atom (psiSite A B C i) (ZMod 2)).trans (Set.singleton_subset_iff.mpr ?_)
  rcases i with a | (b | c)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- Index type for the `(A₀, A₁, B)` registers of one witness copy. -/
abbrev ABIdx (k : ℕ) := (Unit ⊕ Fin k) ⊕ Fin k

/-- Four-party configuration space after contracting two copies of `PsiTensor k` at `ptC`. -/
abbrev QuadState (k : ℕ) := (ABIdx k → ZMod 2) × (ABIdx k → ZMod 2)

def abSite (A B : Plane) {k : ℕ} : ABIdx k → Plane
  | Sum.inl _ => A
  | Sum.inr _ => B

def abLayout (A B : Plane) (k : ℕ) : Layout Plane (ABIdx k → ZMod 2) :=
  Layout.pi (fun i => Layout.atom (abSite A B i) (ZMod 2))

def quadLayout (k : ℕ) : Layout Plane (QuadState k) :=
  (abLayout ptA ptB k).prod (abLayout ptA' ptB' k)

lemma quadLayout_supp (k : ℕ) :
    (quadLayout k).supp ⊆ Set.range ![ptA, ptB, ptA', ptB'] := by
  refine (Layout.supp_prod _ _).trans (Set.union_subset ?_ ?_)
  · refine (Layout.supp_pi _).trans (Set.iUnion_subset fun i => ?_)
    refine (Layout.supp_atom (abSite ptA ptB i) (ZMod 2)).trans (Set.singleton_subset_iff.mpr ?_)
    rcases i with a | b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · refine (Layout.supp_pi _).trans (Set.iUnion_subset fun i => ?_)
    refine (Layout.supp_atom (abSite ptA' ptB' i) (ZMod 2)).trans (Set.singleton_subset_iff.mpr ?_)
    rcases i with a | b
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- Assemble a `PsiIdx k` assignment from an `ABIdx k` assignment and a `C`-register assignment. -/
def joinABC {k : ℕ} (x : ABIdx k → ZMod 2) (c : Fin k ⊕ Fin k → ZMod 2) : PsiIdx k → ZMod 2
  | Sum.inl a => x (Sum.inl a)
  | Sum.inr (Sum.inl b) => x (Sum.inr b)
  | Sum.inr (Sum.inr w) => c w

/-- Contraction of `PsiTensor k (ptA, ptB, ptC)` with `PsiTensor k (ptA', ptB', ptC)` at `ptC`. -/
def rhoTensor (k : ℕ) : QuadState k → ℂ := fun p =>
  ∑ c : Fin k ⊕ Fin k → ZMod 2,
    PsiTensor k (joinABC p.1 c) * PsiTensor k (joinABC p.2 c)

/-- Identity wire tensor on `QuadState k`: `1` iff `x = x'`. -/
def idTensor (k : ℕ) : QuadState k → ℂ := fun p =>
  if p.1 = p.2 then 1 else 0

/-- Bit-flipped SWAP wire tensor on `QuadState k`: `1` iff `a0 ≠ a0'`, `a1 = b'`, `b = a1'`. -/
def swapTensor (k : ℕ) : QuadState k → ℂ := fun p =>
  if p.1 (Sum.inl (Sum.inl ())) ≠ p.2 (Sum.inl (Sum.inl ())) ∧
     (∀ j : Fin k, p.1 (Sum.inl (Sum.inr j)) = p.2 (Sum.inr j)) ∧
     (∀ j : Fin k, p.1 (Sum.inr j) = p.2 (Sum.inl (Sum.inr j)))
  then 1 else 0

/-- Unique `C`-register value forced by `(A, B)` in the support of `PsiTensor k`. -/
def cOfAB {k : ℕ} (x : ABIdx k → ZMod 2) : Fin k ⊕ Fin k → ZMod 2
  | Sum.inl j =>
      x (Sum.inl (Sum.inr j)) + x (Sum.inl (Sum.inl ())) * (x (Sum.inl (Sum.inr j)) + x (Sum.inr j))
  | Sum.inr j =>
      x (Sum.inr j) + x (Sum.inl (Sum.inl ())) * (x (Sum.inl (Sum.inr j)) + x (Sum.inr j))

lemma psiTensor_joinABC_iff {k : ℕ} (x : ABIdx k → ZMod 2) (c : Fin k ⊕ Fin k → ZMod 2) :
    (∀ j : Fin k,
      psiA1 (joinABC x c) j = psiC1 (joinABC x c) j +
        psiA0 (joinABC x c) * (psiC1 (joinABC x c) j + psiC2 (joinABC x c) j) ∧
      psiB (joinABC x c) j = psiC2 (joinABC x c) j +
        psiA0 (joinABC x c) * (psiC1 (joinABC x c) j + psiC2 (joinABC x c) j)) ↔
    c = cOfAB x := by
  simp only [psiA0, psiA1, psiB, psiC1, psiC2, joinABC]
  constructor
  · intro h
    funext w
    rcases w with j | j
    · obtain ⟨h1, h2⟩ := h j
      simp only [cOfAB]
      rcases zmod2_eq_zero_or_one (x (Sum.inl (Sum.inl ()))) with ha | ha <;>
        rw [ha] at h1 h2 ⊢
      · simpa using h1.symm
      · simp only [one_mul] at h1 h2 ⊢
        have h1' : x (Sum.inl (Sum.inr j)) = c (Sum.inr j) := by
          rw [h1, ← add_assoc, zmod2_add_self, zero_add]
        have h2' : x (Sum.inr j) = c (Sum.inl j) := by
          rw [h2, add_comm (c (Sum.inl j)), ← add_assoc, zmod2_add_self, zero_add]
        rw [h1', h2', ← add_assoc, zmod2_add_self, zero_add]
    · obtain ⟨h1, h2⟩ := h j
      simp only [cOfAB]
      rcases zmod2_eq_zero_or_one (x (Sum.inl (Sum.inl ()))) with ha | ha <;>
        rw [ha] at h1 h2 ⊢
      · simpa using h2.symm
      · simp only [one_mul] at h1 h2 ⊢
        have h1' : x (Sum.inl (Sum.inr j)) = c (Sum.inr j) := by
          rw [h1, ← add_assoc, zmod2_add_self, zero_add]
        have h2' : x (Sum.inr j) = c (Sum.inl j) := by
          rw [h2, add_comm (c (Sum.inl j)), ← add_assoc, zmod2_add_self, zero_add]
        rw [h1', h2', add_comm (c (Sum.inr j)), ← add_assoc, zmod2_add_self, zero_add]
  · intro hc j
    rw [hc]
    simp only [cOfAB]
    rcases zmod2_eq_zero_or_one (x (Sum.inl (Sum.inl ()))) with ha | ha <;> rw [ha]
    · simp
    · simp only [one_mul]
      have h1 : x (Sum.inl (Sum.inr j)) + (x (Sum.inl (Sum.inr j)) + x (Sum.inr j)) =
          x (Sum.inr j) := by rw [← add_assoc, zmod2_add_self, zero_add]
      have h2 : x (Sum.inr j) + (x (Sum.inl (Sum.inr j)) + x (Sum.inr j)) =
          x (Sum.inl (Sum.inr j)) := by
        rw [add_comm (x (Sum.inl (Sum.inr j))), ← add_assoc, zmod2_add_self, zero_add]
      rw [h1, h2]
      constructor
      · rw [← add_assoc, zmod2_add_self, zero_add]
      · rw [add_comm (x (Sum.inr j)), ← add_assoc, zmod2_add_self, zero_add]

lemma rhoTensor_eq_id_add_swap (k : ℕ) :
    rhoTensor k = idTensor k + swapTensor k := by
  funext ⟨x, x'⟩
  have hrho : rhoTensor k (x, x') = if cOfAB x = cOfAB x' then 1 else 0 := by
    simp only [rhoTensor, PsiTensor]
    rw [Finset.sum_eq_single (cOfAB x)]
    · have h1 := (psiTensor_joinABC_iff x (cOfAB x)).mpr rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), one_mul]
      by_cases hcc : cOfAB x = cOfAB x'
      · have h2 := (psiTensor_joinABC_iff x' (cOfAB x)).mpr hcc
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true hcc)]
      · have h2 : ¬ (∀ j, psiA1 (joinABC x' (cOfAB x)) j = psiC1 (joinABC x' (cOfAB x)) j +
            psiA0 (joinABC x' (cOfAB x)) * (psiC1 (joinABC x' (cOfAB x)) j + psiC2 (joinABC x' (cOfAB x)) j) ∧
            psiB (joinABC x' (cOfAB x)) j = psiC2 (joinABC x' (cOfAB x)) j +
            psiA0 (joinABC x' (cOfAB x)) * (psiC1 (joinABC x' (cOfAB x)) j + psiC2 (joinABC x' (cOfAB x)) j)) :=
          fun h => hcc ((psiTensor_joinABC_iff x' (cOfAB x)).mp h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false hcc)]
    · intro c _ hc
      have h1 : ¬ (∀ j, psiA1 (joinABC x c) j = psiC1 (joinABC x c) j +
          psiA0 (joinABC x c) * (psiC1 (joinABC x c) j + psiC2 (joinABC x c) j) ∧
          psiB (joinABC x c) j = psiC2 (joinABC x c) j +
          psiA0 (joinABC x c) * (psiC1 (joinABC x c) j + psiC2 (joinABC x c) j)) :=
        fun h => hc ((psiTensor_joinABC_iff x c).mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hrho]
  simp only [Pi.add_apply, idTensor, swapTensor]
  by_cases ha : x (Sum.inl (Sum.inl ())) = x' (Sum.inl (Sum.inl ()))
  · have hnswap : ¬ (x (Sum.inl (Sum.inl ())) ≠ x' (Sum.inl (Sum.inl ())) ∧
        (∀ j, x (Sum.inl (Sum.inr j)) = x' (Sum.inr j)) ∧
        (∀ j, x (Sum.inr j) = x' (Sum.inl (Sum.inr j)))) := fun h => h.1 ha
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnswap), add_zero]
    have hiff : cOfAB x = cOfAB x' ↔ x = x' := by
      constructor
      · intro h
        funext i
        rcases i with (⟨⟩ | j) | j
        · exact ha
        · have hl := congrFun h (Sum.inl j)
          have hr := congrFun h (Sum.inr j)
          simp only [cOfAB] at hl hr
          rcases zmod2_eq_zero_or_one (x (Sum.inl (Sum.inl ()))) with h0 | h1
          · rw [h0, ← ha, h0] at hl; simpa using hl
          · rw [h1, ← ha, h1] at hr
            simp only [one_mul] at hr
            have ha1 : x (Sum.inr j) + (x (Sum.inl (Sum.inr j)) + x (Sum.inr j)) =
                x (Sum.inl (Sum.inr j)) := by
              rw [add_comm (x (Sum.inl (Sum.inr j))), ← add_assoc, zmod2_add_self, zero_add]
            have ha2 : x' (Sum.inr j) + (x' (Sum.inl (Sum.inr j)) + x' (Sum.inr j)) =
                x' (Sum.inl (Sum.inr j)) := by
              rw [add_comm (x' (Sum.inl (Sum.inr j))), ← add_assoc, zmod2_add_self, zero_add]
            rw [ha1, ha2] at hr
            exact hr
        · have hl := congrFun h (Sum.inl j)
          have hr := congrFun h (Sum.inr j)
          simp only [cOfAB] at hl hr
          rcases zmod2_eq_zero_or_one (x (Sum.inl (Sum.inl ()))) with h0 | h1
          · rw [h0, ← ha, h0] at hr; simpa using hr
          · rw [h1, ← ha, h1] at hl
            simp only [one_mul] at hl
            have hb1 : x (Sum.inl (Sum.inr j)) + (x (Sum.inl (Sum.inr j)) + x (Sum.inr j)) =
                x (Sum.inr j) := by rw [← add_assoc, zmod2_add_self, zero_add]
            have hb2 : x' (Sum.inl (Sum.inr j)) + (x' (Sum.inl (Sum.inr j)) + x' (Sum.inr j)) =
                x' (Sum.inr j) := by rw [← add_assoc, zmod2_add_self, zero_add]
            rw [hb1, hb2] at hl
            exact hl
      · intro h; rw [h]
    simp only [hiff]
  · have hnid : x ≠ x' := fun h => ha (congrFun h (Sum.inl (Sum.inl ())))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnid), zero_add]
    have hiff : cOfAB x = cOfAB x' ↔
        (x (Sum.inl (Sum.inl ())) ≠ x' (Sum.inl (Sum.inl ())) ∧
          (∀ j, x (Sum.inl (Sum.inr j)) = x' (Sum.inr j)) ∧
          (∀ j, x (Sum.inr j) = x' (Sum.inl (Sum.inr j)))) := by
      rcases zmod2_eq_zero_or_one (x (Sum.inl (Sum.inl ()))) with h0 | h1 <;>
        rcases zmod2_eq_zero_or_one (x' (Sum.inl (Sum.inl ()))) with h0' | h1'
      · exact (ha (h0.trans h0'.symm)).elim
      · constructor
        · intro h
          refine ⟨ha, fun j => ?_, fun j => ?_⟩
          · have hl := congrFun h (Sum.inl j)
            simp only [cOfAB, h0, h1', zero_mul, add_zero, one_mul] at hl
            rw [← add_assoc, zmod2_add_self, zero_add] at hl
            exact hl
          · have hr := congrFun h (Sum.inr j)
            simp only [cOfAB, h0, h1', zero_mul, add_zero, one_mul] at hr
            rw [add_comm (x' (Sum.inl (Sum.inr j))), ← add_assoc, zmod2_add_self, zero_add] at hr
            exact hr
        · rintro ⟨_, hA, hB⟩
          funext w
          rcases w with j | j
          · simp only [cOfAB, h0, h1', zero_mul, add_zero, one_mul]
            rw [← add_assoc, zmod2_add_self, zero_add, hA j]
          · simp only [cOfAB, h0, h1', zero_mul, add_zero, one_mul]
            rw [add_comm (x' (Sum.inl (Sum.inr j))), ← add_assoc, zmod2_add_self, zero_add, hB j]
      · constructor
        · intro h
          refine ⟨ha, fun j => ?_, fun j => ?_⟩
          · have hr := congrFun h (Sum.inr j)
            simp only [cOfAB, h1, h0', zero_mul, add_zero, one_mul] at hr
            rw [add_comm (x (Sum.inl (Sum.inr j))), ← add_assoc, zmod2_add_self, zero_add] at hr
            exact hr
          · have hl := congrFun h (Sum.inl j)
            simp only [cOfAB, h1, h0', zero_mul, add_zero, one_mul] at hl
            rw [← add_assoc, zmod2_add_self, zero_add] at hl
            exact hl
        · rintro ⟨_, hA, hB⟩
          funext w
          rcases w with j | j
          · simp only [cOfAB, h1, h0', zero_mul, add_zero, one_mul]
            rw [← add_assoc, zmod2_add_self, zero_add, hB j]
          · simp only [cOfAB, h1, h0', zero_mul, add_zero, one_mul]
            rw [add_comm (x (Sum.inl (Sum.inr j))), ← add_assoc, zmod2_add_self, zero_add, hA j]
      · exact (ha (h1.trans h1'.symm)).elim
    simp only [hiff]

/-- Contraction at `ptC` is a valid tensor restriction from `Psi_k(A,B,C) ⊗ Psi_k(A',B',C)` to `rhoTensor k`. -/
lemma res_psi_mul_to_rho (k : ℕ) :
    ((psiLayout ptA ptB ptC k).prod (psiLayout ptA' ptB' ptC k)).Res
      (tmul (PsiTensor k) (PsiTensor k)) (quadLayout k) (rhoTensor k) := by
  rw [Layout.res_iff]
  let L := ((psiLayout ptA ptB ptC k).prod (psiLayout ptA' ptB' ptC k)).prod (quadLayout k)
  let fA : ((PsiIdx k → ZMod 2) × (PsiIdx k → ZMod 2)) × QuadState k → ℂ :=
    fun p => if ∀ u, p.1.1 (Sum.inl u) = p.2.1 (Sum.inl u) then 1 else 0
  let fB : ((PsiIdx k → ZMod 2) × (PsiIdx k → ZMod 2)) × QuadState k → ℂ :=
    fun p => if ∀ j, p.1.1 (Sum.inr (Sum.inl j)) = p.2.1 (Sum.inr j) then 1 else 0
  let fA' : ((PsiIdx k → ZMod 2) × (PsiIdx k → ZMod 2)) × QuadState k → ℂ :=
    fun p => if ∀ u, p.1.2 (Sum.inl u) = p.2.2 (Sum.inl u) then 1 else 0
  let fB' : ((PsiIdx k → ZMod 2) × (PsiIdx k → ZMod 2)) × QuadState k → ℂ :=
    fun p => if ∀ j, p.1.2 (Sum.inr (Sum.inl j)) = p.2.2 (Sum.inr j) then 1 else 0
  let fC : ((PsiIdx k → ZMod 2) × (PsiIdx k → ZMod 2)) × QuadState k → ℂ :=
    fun p => if ∀ w, p.1.1 (Sum.inr (Sum.inr w)) = p.1.2 (Sum.inr (Sum.inr w)) then 1 else 0
  refine ⟨fun p => fA p * fB p * fA' p * fB' p * fC p, ?_, ?_⟩
  · have hA : L.At ptA fA := by
      intro p₁ p₂ hrel
      simp only [fA]
      have h1 : ∀ u, p₁.1.1 (Sum.inl u) = p₂.1.1 (Sum.inl u) := fun u =>
        hrel.1.1 (Sum.inl u) rfl
      have h2 : ∀ u, p₁.2.1 (Sum.inl u) = p₂.2.1 (Sum.inl u) := fun u =>
        hrel.2.1 (Sum.inl u) rfl
      simp only [h1, h2]
    have hB : L.At ptB fB := by
      intro p₁ p₂ hrel
      simp only [fB]
      have h1 : ∀ j, p₁.1.1 (Sum.inr (Sum.inl j)) = p₂.1.1 (Sum.inr (Sum.inl j)) := fun j =>
        hrel.1.1 (Sum.inr (Sum.inl j)) rfl
      have h2 : ∀ j, p₁.2.1 (Sum.inr j) = p₂.2.1 (Sum.inr j) := fun j =>
        hrel.2.1 (Sum.inr j) rfl
      simp only [h1, h2]
    have hA' : L.At ptA' fA' := by
      intro p₁ p₂ hrel
      simp only [fA']
      have h1 : ∀ u, p₁.1.2 (Sum.inl u) = p₂.1.2 (Sum.inl u) := fun u =>
        hrel.1.2 (Sum.inl u) rfl
      have h2 : ∀ u, p₁.2.2 (Sum.inl u) = p₂.2.2 (Sum.inl u) := fun u =>
        hrel.2.2 (Sum.inl u) rfl
      simp only [h1, h2]
    have hB' : L.At ptB' fB' := by
      intro p₁ p₂ hrel
      simp only [fB']
      have h1 : ∀ j, p₁.1.2 (Sum.inr (Sum.inl j)) = p₂.1.2 (Sum.inr (Sum.inl j)) := fun j =>
        hrel.1.2 (Sum.inr (Sum.inl j)) rfl
      have h2 : ∀ j, p₁.2.2 (Sum.inr j) = p₂.2.2 (Sum.inr j) := fun j =>
        hrel.2.2 (Sum.inr j) rfl
      simp only [h1, h2]
    have hC : L.At ptC fC := by
      intro p₁ p₂ hrel
      simp only [fC]
      have h1 : ∀ w, p₁.1.1 (Sum.inr (Sum.inr w)) = p₂.1.1 (Sum.inr (Sum.inr w)) := fun w =>
        hrel.1.1 (Sum.inr (Sum.inr w)) rfl
      have h2 : ∀ w, p₁.1.2 (Sum.inr (Sum.inr w)) = p₂.1.2 (Sum.inr (Sum.inr w)) := fun w =>
        hrel.1.2 (Sum.inr (Sum.inr w)) rfl
      simp only [h1, h2]
    exact (((hA.pure.mul hB.pure).mul hA'.pure).mul hB'.pure).mul hC.pure
  · intro ⟨x, x'⟩
    let S : Finset ((PsiIdx k → ZMod 2) × (PsiIdx k → ZMod 2)) :=
      Finset.univ.image (fun c : Fin k ⊕ Fin k → ZMod 2 => (joinABC x c, joinABC x' c))
    have hsub : (∑ z : (PsiIdx k → ZMod 2) × (PsiIdx k → ZMod 2),
          tmul (PsiTensor k) (PsiTensor k) z *
            (fA (z, (x, x')) * fB (z, (x, x')) * fA' (z, (x, x')) * fB' (z, (x, x')) * fC (z, (x, x')))) =
        ∑ z ∈ S,
          tmul (PsiTensor k) (PsiTensor k) z *
            (fA (z, (x, x')) * fB (z, (x, x')) * fA' (z, (x, x')) * fB' (z, (x, x')) * fC (z, (x, x'))) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ⟨z₁, z₂⟩ _ hz => ?_
      have hnot : ¬ ((∀ u, z₁ (Sum.inl u) = x (Sum.inl u)) ∧
          (∀ j, z₁ (Sum.inr (Sum.inl j)) = x (Sum.inr j)) ∧
          (∀ u, z₂ (Sum.inl u) = x' (Sum.inl u)) ∧
          (∀ j, z₂ (Sum.inr (Sum.inl j)) = x' (Sum.inr j)) ∧
          (∀ w, z₁ (Sum.inr (Sum.inr w)) = z₂ (Sum.inr (Sum.inr w)))) := by
        rintro ⟨h1, h2, h3, h4, h5⟩
        apply hz
        refine Finset.mem_image.mpr ⟨fun w => z₁ (Sum.inr (Sum.inr w)), Finset.mem_univ _, ?_⟩
        ext i
        · rcases i with u | (j | w)
          · exact (h1 u).symm
          · exact (h2 j).symm
          · rfl
        · rcases i with u | (j | w)
          · exact (h3 u).symm
          · exact (h4 j).symm
          · exact h5 w
      by_cases h1 : ∀ u, z₁ (Sum.inl u) = x (Sum.inl u)
      · by_cases h2 : ∀ j, z₁ (Sum.inr (Sum.inl j)) = x (Sum.inr j)
        · by_cases h3 : ∀ u, z₂ (Sum.inl u) = x' (Sum.inl u)
          · by_cases h4 : ∀ j, z₂ (Sum.inr (Sum.inl j)) = x' (Sum.inr j)
            · have h5 : ¬ ∀ w, z₁ (Sum.inr (Sum.inr w)) = z₂ (Sum.inr (Sum.inr w)) :=
                fun h5 => hnot ⟨h1, h2, h3, h4, h5⟩
              simp only [fC]; rw [ite_eq_right_of_eq_false _ _ (eq_false h5)]; ring
            · simp only [fB']; rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]; ring
          · simp only [fA']; rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]; ring
        · simp only [fB]; rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]; ring
      · simp only [fA]; rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]; ring
    rw [hsub, Finset.sum_image]
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp [tmul, fA, fB, fA', fB', fC, joinABC]
    · intro c₁ _ c₂ _ heq
      have h1 := congrArg Prod.fst heq
      funext w
      have := congrFun h1 (Sum.inr (Sum.inr w))
      simpa [joinABC] using this

/-! ## Exact log-prices of `idTensor` and `swapTensor` -/

lemma bits_zmod2 : bits (ZMod 2) = 1 := by
  simp [bits, Nat.card_eq_fintype_card, ZMod.card]

lemma bits_fin_zmod2 (k : ℕ) : bits (Fin k → ZMod 2) = (k : ℝ) := by
  simp only [bits, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

lemma price_idTensor (q : Price ℂ Plane) (hq : q.d = dist) (k : ℕ) :
    q (Raw.of (quadLayout k) (idTensor k)).obj = 4 * (k : ℝ) + 2 := by
  let e : QuadState k ≃
      (ZMod 2 × ZMod 2) × ((Fin k → ZMod 2) × (Fin k → ZMod 2)) × ((Fin k → ZMod 2) × (Fin k → ZMod 2)) :=
    { toFun := fun p =>
        ((p.1 (Sum.inl (Sum.inl ())), p.2 (Sum.inl (Sum.inl ()))),
         (fun j => p.1 (Sum.inl (Sum.inr j)), fun j => p.2 (Sum.inl (Sum.inr j))),
         (fun j => p.1 (Sum.inr j), fun j => p.2 (Sum.inr j)))
      invFun := fun r =>
        (fun i => match i with
          | Sum.inl (Sum.inl ()) => r.1.1
          | Sum.inl (Sum.inr j) => r.2.1.1 j
          | Sum.inr j => r.2.2.1 j,
         fun i => match i with
          | Sum.inl (Sum.inl ()) => r.1.2
          | Sum.inl (Sum.inr j) => r.2.1.2 j
          | Sum.inr j => r.2.2.2 j)
      left_inv := fun ⟨x, x'⟩ => by
        ext i <;> rcases i with (⟨⟩ | j) | j <;> rfl
      right_inv := fun ⟨⟨a, a'⟩, ⟨u, u'⟩, ⟨v, v'⟩⟩ => rfl }
  let Lrhs := (Layout.wire ptA ptA' (ZMod 2)).prod
    ((Layout.wire ptA ptA' (Fin k → ZMod 2)).prod (Layout.wire ptB ptB' (Fin k → ZMod 2)))
  let Urhs := tmul (wire (ZMod 2) ℂ) (tmul (wire (Fin k → ZMod 2) ℂ) (wire (Fin k → ZMod 2) ℂ))
  have hobj : (Raw.of (quadLayout k) (idTensor k)).obj = (Raw.of Lrhs Urhs).obj := by
    refine raw_obj_equiv e ?_ ?_
    · intro s ⟨x, x'⟩ ⟨y, y'⟩
      simp only [quadLayout, abLayout, Lrhs, Layout.wire, Layout.rel_prod, Layout.rel_pi,
        Layout.rel_atom, e, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun hs => h1 (Sum.inl (Sum.inl ())) hs, fun hs => h2 (Sum.inl (Sum.inl ())) hs⟩,
          ⟨fun hs => funext fun j => h1 (Sum.inl (Sum.inr j)) hs,
           fun hs => funext fun j => h2 (Sum.inl (Sum.inr j)) hs⟩,
          ⟨fun hs => funext fun j => h1 (Sum.inr j) hs,
           fun hs => funext fun j => h2 (Sum.inr j) hs⟩⟩
      · rintro ⟨⟨hA0, hA0'⟩, ⟨hA1, hA1'⟩, ⟨hB, hB'⟩⟩
        constructor <;> intro i hs
        · rcases i with (⟨⟩ | j) | j
          · exact hA0 hs
          · exact congrFun (hA1 hs) j
          · exact congrFun (hB hs) j
        · rcases i with (⟨⟩ | j) | j
          · exact hA0' hs
          · exact congrFun (hA1' hs) j
          · exact congrFun (hB' hs) j
    · intro ⟨x, x'⟩
      simp only [idTensor, Urhs, tmul, wire, e, Equiv.coe_fn_mk]
      by_cases h : x = x'
      · subst h; simp
      · have hnot : ¬ (x (Sum.inl (Sum.inl ())) = x' (Sum.inl (Sum.inl ())) ∧
            (fun j => x (Sum.inl (Sum.inr j))) = (fun j => x' (Sum.inl (Sum.inr j))) ∧
            (fun j => x (Sum.inr j)) = (fun j => x' (Sum.inr j))) := by
          rintro ⟨h0, h1, h2⟩
          apply h
          funext i
          rcases i with (⟨⟩ | j) | j
          · exact h0
          · exact congrFun h1 j
          · exact congrFun h2 j
        simp only [h, ↓reduceIte]
        by_cases h0 : x (Sum.inl (Sum.inl ())) = x' (Sum.inl (Sum.inl ()))
        · by_cases h1 : (fun j => x (Sum.inl (Sum.inr j))) = (fun j => x' (Sum.inl (Sum.inr j)))
          · have h2 : (fun j => x (Sum.inr j)) ≠ (fun j => x' (Sum.inr j)) :=
              fun h2 => hnot ⟨h0, h1, h2⟩
            simp [h2]
          · simp [h1]
        · simp [h0]
  have hmul : (Raw.of Lrhs Urhs).obj =
      (Raw.edge ℂ ptA ptA' (ZMod 2)).obj *
      ((Raw.edge ℂ ptA ptA' (Fin k → ZMod 2)).obj *
       (Raw.edge ℂ ptB ptB' (Fin k → ZMod 2)).obj) := rfl
  rw [hobj, hmul,
    q.mul (Raw.edge_ne ℂ ptA ptA' (ZMod 2))
      (mul_ne_zero (Raw.edge_ne ℂ ptA ptA' (Fin k → ZMod 2)) (Raw.edge_ne ℂ ptB ptB' (Fin k → ZMod 2))),
    q.mul (Raw.edge_ne ℂ ptA ptA' (Fin k → ZMod 2)) (Raw.edge_ne ℂ ptB ptB' (Fin k → ZMod 2)),
    q.edge, q.edge, q.edge, hq,
    dist_ptA_ptA', dist_ptB_ptB', bits_zmod2, bits_fin_zmod2]
  ring

lemma price_swapTensor (q : Price ℂ Plane) (hq : q.d = dist) (k : ℕ) :
    q (Raw.of (quadLayout k) (swapTensor k)).obj = 2 + 2 * (k : ℝ) * Real.sqrt 3 := by
  let e : QuadState k ≃
      (ZMod 2 × ZMod 2) × ((Fin k → ZMod 2) × (Fin k → ZMod 2)) × ((Fin k → ZMod 2) × (Fin k → ZMod 2)) :=
    { toFun := fun p =>
        ((p.1 (Sum.inl (Sum.inl ())), p.2 (Sum.inl (Sum.inl ())) + 1),
         (fun j => p.1 (Sum.inl (Sum.inr j)), fun j => p.2 (Sum.inr j)),
         (fun j => p.1 (Sum.inr j), fun j => p.2 (Sum.inl (Sum.inr j))))
      invFun := fun r =>
        (fun i => match i with
          | Sum.inl (Sum.inl ()) => r.1.1
          | Sum.inl (Sum.inr j) => r.2.1.1 j
          | Sum.inr j => r.2.2.1 j,
         fun i => match i with
          | Sum.inl (Sum.inl ()) => r.1.2 + 1
          | Sum.inl (Sum.inr j) => r.2.2.2 j
          | Sum.inr j => r.2.1.2 j)
      left_inv := fun ⟨x, x'⟩ => by
        ext i
        · rcases i with (⟨⟩ | j) | j <;> rfl
        · rcases i with (⟨⟩ | j) | j
          · simp [add_assoc, zmod2_add_self]
          · rfl
          · rfl
      right_inv := fun ⟨⟨a, a'⟩, ⟨u, u'⟩, ⟨v, v'⟩⟩ => by
        ext
        · rfl
        · simp [add_assoc, zmod2_add_self]
        · rfl
        · rfl
        · rfl
        · rfl }
  let Lrhs := (Layout.wire ptA ptA' (ZMod 2)).prod
    ((Layout.wire ptA ptB' (Fin k → ZMod 2)).prod (Layout.wire ptB ptA' (Fin k → ZMod 2)))
  let Urhs := tmul (wire (ZMod 2) ℂ) (tmul (wire (Fin k → ZMod 2) ℂ) (wire (Fin k → ZMod 2) ℂ))
  have hobj : (Raw.of (quadLayout k) (swapTensor k)).obj = (Raw.of Lrhs Urhs).obj := by
    refine raw_obj_equiv e ?_ ?_
    · intro s ⟨x, x'⟩ ⟨y, y'⟩
      simp only [quadLayout, abLayout, Lrhs, Layout.wire, Layout.rel_prod, Layout.rel_pi,
        Layout.rel_atom, e, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun hs => h1 (Sum.inl (Sum.inl ())) hs,
            fun hs => congrArg (· + 1) (h2 (Sum.inl (Sum.inl ())) hs)⟩,
          ⟨fun hs => funext fun j => h1 (Sum.inl (Sum.inr j)) hs,
           fun hs => funext fun j => h2 (Sum.inr j) hs⟩,
          ⟨fun hs => funext fun j => h1 (Sum.inr j) hs,
           fun hs => funext fun j => h2 (Sum.inl (Sum.inr j)) hs⟩⟩
      · rintro ⟨⟨hA0, hA0'⟩, ⟨hA1, hB'⟩, ⟨hB, hA1'⟩⟩
        constructor <;> intro i hs
        · rcases i with (⟨⟩ | j) | j
          · exact hA0 hs
          · exact congrFun (hA1 hs) j
          · exact congrFun (hB hs) j
        · rcases i with (⟨⟩ | j) | j
          · have h' := congrArg (· + 1) (hA0' hs)
            simpa [add_assoc, zmod2_add_self] using h'
          · exact congrFun (hA1' hs) j
          · exact congrFun (hB' hs) j
    · intro ⟨x, x'⟩
      simp only [swapTensor, Urhs, tmul, wire, e, Equiv.coe_fn_mk]
      have hne_iff : (x (Sum.inl (Sum.inl ())) ≠ x' (Sum.inl (Sum.inl ()))) ↔
          (x (Sum.inl (Sum.inl ())) = x' (Sum.inl (Sum.inl ())) + 1) := by
        rcases zmod2_eq_zero_or_one (x (Sum.inl (Sum.inl ()))) with hx | hx <;>
          rcases zmod2_eq_zero_or_one (x' (Sum.inl (Sum.inl ()))) with hx' | hx' <;>
          rw [hx, hx'] <;> decide
      by_cases h0 : x (Sum.inl (Sum.inl ())) = x' (Sum.inl (Sum.inl ())) + 1
      · have h0' : x (Sum.inl (Sum.inl ())) ≠ x' (Sum.inl (Sum.inl ())) := hne_iff.mpr h0
        by_cases h1 : (fun j => x (Sum.inl (Sum.inr j))) = (fun j => x' (Sum.inr j))
        · by_cases h2 : (fun j => x (Sum.inr j)) = (fun j => x' (Sum.inl (Sum.inr j)))
          · have hcond : x (Sum.inl (Sum.inl ())) ≠ x' (Sum.inl (Sum.inl ())) ∧
                (∀ j, x (Sum.inl (Sum.inr j)) = x' (Sum.inr j)) ∧
                (∀ j, x (Sum.inr j) = x' (Sum.inl (Sum.inr j))) :=
              ⟨h0', fun j => congrFun h1 j, fun j => congrFun h2 j⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
            simp [h0, h1, h2]
          · have hcond : ¬ (x (Sum.inl (Sum.inl ())) ≠ x' (Sum.inl (Sum.inl ())) ∧
                (∀ j, x (Sum.inl (Sum.inr j)) = x' (Sum.inr j)) ∧
                (∀ j, x (Sum.inr j) = x' (Sum.inl (Sum.inr j)))) :=
              fun hc => h2 (funext hc.2.2)
            rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
            simp [h2]
        · have hcond : ¬ (x (Sum.inl (Sum.inl ())) ≠ x' (Sum.inl (Sum.inl ())) ∧
              (∀ j, x (Sum.inl (Sum.inr j)) = x' (Sum.inr j)) ∧
              (∀ j, x (Sum.inr j) = x' (Sum.inl (Sum.inr j)))) :=
            fun hc => h1 (funext hc.2.1)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          simp [h1]
      · have h0' : ¬ (x (Sum.inl (Sum.inl ())) ≠ x' (Sum.inl (Sum.inl ()))) :=
          fun hne => h0 (hne_iff.mp hne)
        have hcond : ¬ (x (Sum.inl (Sum.inl ())) ≠ x' (Sum.inl (Sum.inl ())) ∧
            (∀ j, x (Sum.inl (Sum.inr j)) = x' (Sum.inr j)) ∧
            (∀ j, x (Sum.inr j) = x' (Sum.inl (Sum.inr j)))) :=
          fun hc => h0' hc.1
        rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        simp [h0]
  have hmul : (Raw.of Lrhs Urhs).obj =
      (Raw.edge ℂ ptA ptA' (ZMod 2)).obj *
      ((Raw.edge ℂ ptA ptB' (Fin k → ZMod 2)).obj *
       (Raw.edge ℂ ptB ptA' (Fin k → ZMod 2)).obj) := rfl
  rw [hobj, hmul,
    q.mul (Raw.edge_ne ℂ ptA ptA' (ZMod 2))
      (mul_ne_zero (Raw.edge_ne ℂ ptA ptB' (Fin k → ZMod 2)) (Raw.edge_ne ℂ ptB ptA' (Fin k → ZMod 2))),
    q.mul (Raw.edge_ne ℂ ptA ptB' (Fin k → ZMod 2)) (Raw.edge_ne ℂ ptB ptA' (Fin k → ZMod 2)),
    q.edge, q.edge, q.edge, hq,
    dist_ptA_ptA', dist_ptA_ptB', dist_ptB_ptA', bits_zmod2, bits_fin_zmod2]
  ring

/-! ## Quantitative witness lower bound at `k = 32` -/

/-- For any planar Euclidean log-price `q` with `q.d = dist`, at least one of the two
unit equilateral triangles `(ptA, ptB, ptC)` or `(ptA', ptB', ptC)` gives
`q(PsiTensor 32) ≥ 259 / 4`. -/
theorem exists_triangle_psi32_price_ge (q : Price ℂ Plane) (hq : q.d = dist) :
    ∃ (A B C : Plane),
      dist A B = 1 ∧ dist B C = 1 ∧ dist C A = 1 ∧
      (259 : ℝ) / 4 ≤ q (Raw.of (psiLayout A B C 32) (PsiTensor 32)).obj := by
  let g : Fin 4 → Plane := ![ptA, ptB, ptA', ptB']
  set W : ℝ := q.width g
  have hW_ge : (2 : ℝ) ≤ W := by
    have hd := q.d_width g 0 2
    simpa [W, g, hq, dist_ptA_ptA'] using hd
  have hW_pos : 0 < W := by linarith
  have hW_le : W ≤ 4 := by
    have hs := q.width_star g ptC
    have hsum : (∑ i : Fin 4, q.d ptC (g i)) = 4 := by
      simp only [Fin.sum_univ_four, g, hq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [dist_ptC_ptA, dist_comm ptC ptB, dist_ptB_ptC, dist_ptC_ptA',
        dist_comm ptC ptB', dist_ptB'_ptC]
      norm_num
    simpa [W, hsum] using hs
  have hid_eq : idTensor 32 = rhoTensor 32 + (-swapTensor 32) := by
    rw [rhoTensor_eq_id_add_swap 32]
    funext p
    simp
  have hsharp := sharp_add_le q (quadLayout 32) (rhoTensor 32) (-swapTensor 32) g
    (quadLayout_supp 32) hW_pos
  rw [← hid_eq] at hsharp
  have hid_ne : (Raw.of (quadLayout 32) (idTensor 32)).obj ≠ 0 := by
    rw [Raw.obj_ne]
    intro h0
    have := congrFun h0 (0, 0)
    simp [idTensor] at this
  have hswap_ne : (Raw.of (quadLayout 32) (-swapTensor 32)).obj ≠ 0 := by
    rw [Raw.obj_ne]
    intro h0
    let x0 : ABIdx 32 → ZMod 2 := fun _ => 0
    let x1 : ABIdx 32 → ZMod 2 := fun i => match i with
      | Sum.inl (Sum.inl ()) => 1
      | Sum.inl (Sum.inr _) => 0
      | Sum.inr _ => 0
    have hval := congrFun h0 (x0, x1)
    have hcond : x0 (Sum.inl (Sum.inl ())) ≠ x1 (Sum.inl (Sum.inl ())) ∧
        (∀ j, x0 (Sum.inl (Sum.inr j)) = x1 (Sum.inr j)) ∧
        (∀ j, x0 (Sum.inr j) = x1 (Sum.inl (Sum.inr j))) := by
      refine ⟨by decide, fun _ => rfl, fun _ => rfl⟩
    simp only [Pi.neg_apply, Pi.zero_apply, swapTensor] at hval
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hval
    norm_num at hval
  have hρ_id : (q.ρ (Raw.of (quadLayout 32) (idTensor 32)).obj) ^ W⁻¹ =
      (2 : ℝ) ^ ((130 : ℝ) / W) := by
    rw [q.ρ_of hid_ne, price_idTensor q hq 32, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    norm_num
    ring
  have hρ_swap : (q.ρ (Raw.of (quadLayout 32) (-swapTensor 32)).obj) ^ W⁻¹ =
      (2 : ℝ) ^ ((2 + 64 * Real.sqrt 3) / W) := by
    rw [q.ρ_of hswap_ne, price_neg_eq, price_swapTensor q hq 32,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    norm_num
    ring
  rw [hρ_id, hρ_swap] at hsharp
  have hsqrt3 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7 / 4)]
    norm_num
  have hexp_le : (2 + 64 * Real.sqrt 3) / W ≤ 130 / W - 4 := by
    have hnum : 2 + 64 * Real.sqrt 3 ≤ 114 := by linarith
    have h1 : (2 + 64 * Real.sqrt 3) / W ≤ 114 / W :=
      div_le_div_of_nonneg_right hnum hW_pos.le
    have h2 : (4 : ℝ) ≤ 16 / W := by
      rw [le_div_iff₀ hW_pos]
      linarith
    linarith [show 130 / W - 114 / W = 16 / W by ring]
  have hpow_swap : (2 : ℝ) ^ ((2 + 64 * Real.sqrt 3) / W) ≤
      (1 / 16 : ℝ) * (2 : ℝ) ^ ((130 : ℝ) / W) := by
    calc
      (2 : ℝ) ^ ((2 + 64 * Real.sqrt 3) / W)
          ≤ (2 : ℝ) ^ ((130 : ℝ) / W - 4) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = (2 : ℝ) ^ ((130 : ℝ) / W) * (2 : ℝ) ^ (-4 : ℝ) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (1 / 16 : ℝ) * (2 : ℝ) ^ ((130 : ℝ) / W) := by
            have h2m4 : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
              rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
                Real.rpow_natCast]
              norm_num
            rw [h2m4, mul_comm]
  have hρ_rho_ge : (15 / 16 : ℝ) * (2 : ℝ) ^ ((130 : ℝ) / W) ≤
      (q.ρ (Raw.of (quadLayout 32) (rhoTensor 32)).obj) ^ W⁻¹ := by
    linarith
  have hrho_ne : (Raw.of (quadLayout 32) (rhoTensor 32)).obj ≠ 0 := by
    intro h0
    rw [h0, q.ρ_zero, Real.zero_rpow (inv_ne_zero hW_pos.ne')] at hρ_rho_ge
    have hpos : (0 : ℝ) < (15 / 16 : ℝ) * (2 : ℝ) ^ ((130 : ℝ) / W) := by positivity
    linarith
  have hρ_rho : (q.ρ (Raw.of (quadLayout 32) (rhoTensor 32)).obj) ^ W⁻¹ =
      (2 : ℝ) ^ (q (Raw.of (quadLayout 32) (rhoTensor 32)).obj / W) := by
    rw [q.ρ_of hrho_ne, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
  rw [hρ_rho] at hρ_rho_ge
  have h15_16 : (2 : ℝ) ^ (-1 / 8 : ℝ) ≤ 15 / 16 := by
    have h8 : ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ (8 : ℕ) ≤ (15 / 16 : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (-1 / 8 : ℝ) * (8 : ℕ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
      norm_num
    by_contra hlt
    push Not at hlt
    have hpow_lt : (15 / 16 : ℝ) ^ (8 : ℕ) < ((2 : ℝ) ^ (-1 / 8 : ℝ)) ^ (8 : ℕ) :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hpow_rho : (2 : ℝ) ^ ((130 : ℝ) / W - 1 / 8) ≤
      (2 : ℝ) ^ (q (Raw.of (quadLayout 32) (rhoTensor 32)).obj / W) := by
    calc
      (2 : ℝ) ^ ((130 : ℝ) / W - 1 / 8)
          = (2 : ℝ) ^ (-1 / 8 : ℝ) * (2 : ℝ) ^ ((130 : ℝ) / W) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, mul_comm]
      _ ≤ (15 / 16 : ℝ) * (2 : ℝ) ^ ((130 : ℝ) / W) :=
            mul_le_mul_of_nonneg_right h15_16 (by positivity)
      _ ≤ (2 : ℝ) ^ (q (Raw.of (quadLayout 32) (rhoTensor 32)).obj / W) := hρ_rho_ge
  have hexp_rho : (130 : ℝ) / W - 1 / 8 ≤
      q (Raw.of (quadLayout 32) (rhoTensor 32)).obj / W := by
    by_contra hlt
    push Not at hlt
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
    linarith
  have hq_rho : (259 : ℝ) / 2 ≤ q (Raw.of (quadLayout 32) (rhoTensor 32)).obj := by
    have hmulW : ((130 : ℝ) / W - 1 / 8) * W ≤
        (q (Raw.of (quadLayout 32) (rhoTensor 32)).obj / W) * W :=
      mul_le_mul_of_nonneg_right hexp_rho hW_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hW_pos.ne', div_mul_cancel₀ _ hW_pos.ne'] at hmulW
    linarith
  have hsum_psi : q (Raw.of (quadLayout 32) (rhoTensor 32)).obj ≤
      q (Raw.of (psiLayout ptA ptB ptC 32) (PsiTensor 32)).obj +
      q (Raw.of (psiLayout ptA' ptB' ptC 32) (PsiTensor 32)).obj := by
    have hres := price_res q (res_psi_mul_to_rho 32)
    rw [← raw_mul_obj] at hres
    exact hres.trans (q.mul_le _ _)
  by_cases hcase : (259 : ℝ) / 4 ≤ q (Raw.of (psiLayout ptA ptB ptC 32) (PsiTensor 32)).obj
  · exact ⟨ptA, ptB, ptC, dist_ptA_ptB, dist_ptB_ptC, dist_ptC_ptA, hcase⟩
  · refine ⟨ptA', ptB', ptC, dist_ptA'_ptB', dist_ptB'_ptC, dist_ptC_ptA', ?_⟩
    linarith

end MagicStateRank

end
