import Conjectures.Oeis.A179967.Core

noncomputable section

namespace A179967HalfGraphBulk

open A179967Paths

/-!
# 7-7-7 Half-Graph Partition and Bulk Transfer Bijection for OEIS A179967

For `n ≥ 6`, let `m = n - 6`, so `2 * n + 9 = 21 + 2 * m`. We partition `Vertex n = Fin (2*n + 9)`
into five disjoint blocks:
- `U_L`: `v.val < 7` (7 vertices)
- `U_bulk`: `7 ≤ v.val ∧ v.val ≤ n` (`m` vertices: `u_t = 7 + t`)
- `C_7`: `n + 1 ≤ v.val ∧ v.val ≤ n + 7` (7 vertices)
- `V_bulk`: `n + 8 ≤ v.val ∧ v.val ≤ 2 * n + 1` (`m` vertices: `v_t = n + 8 + t`)
- `V_R`: `2 * n + 2 ≤ v.val` (7 vertices)
-/

/-! ## Part A: Exact Graph Edge Classification -/

theorem edge_iff_lt (n : ℕ) (u v : Vertex n) :
    Edge n u v ↔ u.val + n < v.val ∨ v.val + n < u.val := by
  unfold Edge
  constructor
  · intro h
    rcases le_total (u.val : ℤ) (v.val : ℤ) with huv | hvu
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr huv)] at h
      omega
    · right
      rw [abs_of_nonneg (sub_nonneg.mpr hvu)] at h
      omega
  · intro h
    rcases h with h1 | h2
    · have hle : (u.val : ℤ) ≤ (v.val : ℤ) := by omega
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      omega
    · have hle : (v.val : ℤ) ≤ (u.val : ℤ) := by omega
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      omega

theorem edge_irrefl (n : ℕ) (u : Vertex n) : ¬ Edge n u u := by
  rw [edge_iff_lt]
  omega

noncomputable def isUL {n : ℕ} (v : Vertex n) : Prop := v.val < 7
noncomputable def isUbulk (n : ℕ) (v : Vertex n) : Prop := 7 ≤ v.val ∧ v.val ≤ n
noncomputable def isC7 (n : ℕ) (v : Vertex n) : Prop := n + 1 ≤ v.val ∧ v.val ≤ n + 7
noncomputable def isVbulk (n : ℕ) (v : Vertex n) : Prop := n + 8 ≤ v.val ∧ v.val ≤ 2 * n + 1
noncomputable def isVR (n : ℕ) (v : Vertex n) : Prop := 2 * n + 2 ≤ v.val

noncomputable def isU (n : ℕ) (v : Vertex n) : Prop := v.val ≤ n
noncomputable def isV (n : ℕ) (v : Vertex n) : Prop := n + 8 ≤ v.val

theorem isU_iff (n : ℕ) (hn : 6 ≤ n) (v : Vertex n) :
    isU n v ↔ isUL v ∨ isUbulk n v := by
  unfold isU isUL isUbulk
  omega

theorem isV_iff (n : ℕ) (hn : 6 ≤ n) (v : Vertex n) :
    isV n v ↔ isVbulk n v ∨ isVR n v := by
  unfold isV isVbulk isVR
  omega

theorem partition_exhaustive (n : ℕ) (_hn : 6 ≤ n) (v : Vertex n) :
    isUL v ∨ isUbulk n v ∨ isC7 n v ∨ isVbulk n v ∨ isVR n v := by
  unfold isUL isUbulk isC7 isVbulk isVR
  omega

/-- 1. `U = U_L ∪ U_bulk` is an independent set under `Edge n`. -/
theorem edge_U_indep (n : ℕ) {u v : Vertex n} (hu : isU n u) (hv : isU n v) :
    ¬ Edge n u v := by
  rw [edge_iff_lt]
  unfold isU at hu hv
  omega

/-- 2. `V = V_bulk ∪ V_R` is an independent set under `Edge n`. -/
theorem edge_V_indep (n : ℕ) {u v : Vertex n} (hu : isV n u) (hv : isV n v) :
    ¬ Edge n u v := by
  rw [edge_iff_lt]
  unfold isV at hu hv
  have h1 := u.isLt
  have h2 := v.isLt
  omega

/-- 3. `C_7` is an independent set under `Edge n` for `n ≥ 6`. -/
theorem edge_C7_indep (n : ℕ) (hn : 6 ≤ n) {u v : Vertex n} (hu : isC7 n u) (hv : isC7 n v) :
    ¬ Edge n u v := by
  rw [edge_iff_lt]
  unfold isC7 at hu hv
  omega

/-- 4a. `C_7` has zero edges to `U_bulk`. -/
theorem edge_C7_Ubulk_false (n : ℕ) {c u : Vertex n} (hc : isC7 n c) (hu : isUbulk n u) :
    ¬ Edge n c u := by
  rw [edge_iff_lt]
  unfold isC7 at hc
  unfold isUbulk at hu
  omega

/-- 4b. `C_7` has zero edges to `V_bulk`. -/
theorem edge_C7_Vbulk_false (n : ℕ) {c v : Vertex n} (hc : isC7 n c) (hv : isVbulk n v) :
    ¬ Edge n c v := by
  rw [edge_iff_lt]
  unfold isC7 at hc
  unfold isVbulk at hv
  omega

/-- 4. `C_7` has zero edges to `U_bulk ∪ V_bulk`. -/
theorem edge_C7_bulk_false (n : ℕ) {c w : Vertex n} (hc : isC7 n c)
    (hw : isUbulk n w ∨ isVbulk n w) : ¬ Edge n c w := by
  rcases hw with hu | hv
  · exact edge_C7_Ubulk_false n hc hu
  · exact edge_C7_Vbulk_false n hc hv

/-- 5a. `C_7` edges to `U_L` are `n`-independent: `a ~ c_j ↔ a ≤ j`. -/
theorem edge_UL_C7_iff (n : ℕ) (hn : 6 ≤ n) (a j : ℕ) (ha : a < 7) (hj : j < 7) :
    Edge n ⟨a, by omega⟩ ⟨n + 1 + j, by omega⟩ ↔ a ≤ j := by
  rw [edge_iff_lt]
  simp only
  omega

/-- 5b. `C_7` edges to `V_R` are `n`-independent: `c_j ~ b ↔ j ≤ b`. -/
theorem edge_C7_VR_iff (n : ℕ) (hn : 6 ≤ n) (j b : ℕ) (hj : j < 7) (hb : b < 7) :
    Edge n ⟨n + 1 + j, by omega⟩ ⟨2 * n + 2 + b, by omega⟩ ↔ j ≤ b := by
  rw [edge_iff_lt]
  simp only
  omega

/-- 6a. `U_L × V` is complete bipartite under `Edge n`. -/
theorem edge_UL_V (n : ℕ) {u v : Vertex n} (hu : isUL u) (hv : isV n v) :
    Edge n u v := by
  rw [edge_iff_lt]
  unfold isUL at hu
  unfold isV at hv
  omega

/-- 6b. `U × V_R` is complete bipartite under `Edge n`. -/
theorem edge_U_VR (n : ℕ) {u v : Vertex n} (hu : isU n u) (hv : isVR n v) :
    Edge n u v := by
  rw [edge_iff_lt]
  unfold isU at hu
  unfold isVR at hv
  omega

/-- 7. `U_bulk × V_bulk` is the standard half-graph: `u_t ~ v_{t'} ↔ t ≤ t'`. -/
theorem edge_Ubulk_Vbulk_iff (n : ℕ) (hn : 6 ≤ n) (t t' : ℕ)
    (ht : t < n - 6) (ht' : t' < n - 6) :
    Edge n ⟨7 + t, by omega⟩ ⟨n + 8 + t', by omega⟩ ↔ t ≤ t' := by
  rw [edge_iff_lt]
  simp only
  omega

/-! ### Endpoint Types, `K_{U, V_R}` Edges, and `EdgeNoK` -/

inductive EndType
  | dead
  | u
  | v

instance : DecidableEq EndType := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

noncomputable def endType (n : ℕ) (x : Vertex n) : EndType :=
  if x.val ≤ n then .u
  else if 2 * n + 2 ≤ x.val then .v
  else .dead

theorem endType_eq_u_iff (n : ℕ) (x : Vertex n) :
    endType n x = .u ↔ isU n x := by
  unfold endType isU
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

theorem endType_eq_v_iff (n : ℕ) (x : Vertex n) :
    endType n x = .v ↔ isVR n x := by
  unfold endType isVR
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · intro h; omega
  · simp [h2]
  · simp [h2]

theorem endType_eq_dead_iff (n : ℕ) (x : Vertex n) :
    endType n x = .dead ↔ n + 1 ≤ x.val ∧ x.val ≤ 2 * n + 1 := by
  unfold endType
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · intro h; omega
  · constructor
    · intro h; cases h
    · intro h; omega
  · constructor
    · intro _; omega
    · intro _; rfl

noncomputable def KUVCompat (t h : EndType) : Prop :=
  (t = .u ∧ h = .v) ∨ (t = .v ∧ h = .u)

instance (t h : EndType) : Decidable (KUVCompat t h) := by
  unfold KUVCompat
  infer_instance

noncomputable def IsKUVEdge (n : ℕ) (x y : Vertex n) : Prop :=
  (isU n x ∧ isVR n y) ∨ (isVR n x ∧ isU n y)

instance (n : ℕ) (x y : Vertex n) : Decidable (IsKUVEdge n x y) := by
  unfold IsKUVEdge isU isVR
  infer_instance

theorem isKUVEdge_iff_compat (n : ℕ) (x y : Vertex n) :
    IsKUVEdge n x y ↔ KUVCompat (endType n x) (endType n y) := by
  unfold IsKUVEdge KUVCompat
  rw [endType_eq_u_iff, endType_eq_v_iff, endType_eq_u_iff, endType_eq_v_iff]

theorem isKUVEdge_imp_edge (n : ℕ) {x y : Vertex n} (h : IsKUVEdge n x y) :
    Edge n x y := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact edge_U_VR n hx hy
  · exact (edge_symm n x y).mpr (edge_U_VR n hy hx)

theorem isKUVEdge_symm (n : ℕ) (x y : Vertex n) :
    IsKUVEdge n x y ↔ IsKUVEdge n y x := by
  unfold IsKUVEdge
  tauto

noncomputable def EdgeNoK (n : ℕ) (x y : Vertex n) : Prop :=
  Edge n x y ∧ ¬ IsKUVEdge n x y

theorem edgeNoK_symm (n : ℕ) (x y : Vertex n) :
    EdgeNoK n x y ↔ EdgeNoK n y x := by
  unfold EdgeNoK
  rw [edge_symm, isKUVEdge_symm]

theorem edgeNoK_irrefl (n : ℕ) (x : Vertex n) : ¬ EdgeNoK n x x :=
  fun h => edge_irrefl n x h.1

/-- The smallest vertex of `V_R` (`2*n + 2`) has a unique neighbor (`n + 1`) in `EdgeNoK`. -/
noncomputable def vMin (n : ℕ) : Vertex n := ⟨2 * n + 2, by omega⟩

theorem endType_vMin (n : ℕ) : endType n (vMin n) = .v := by
  rw [endType_eq_v_iff]
  simp only [isVR, vMin]
  omega

theorem edgeNoK_vMin_unique (n : ℕ) (hn : 6 ≤ n) {x : Vertex n}
    (h : EdgeNoK n x (vMin n)) : x = ⟨n + 1, by omega⟩ := by
  rcases h with ⟨he, hnk⟩
  rw [edge_iff_lt] at he
  simp only [vMin] at he
  simp only [IsKUVEdge, isU, isVR, vMin] at hnk
  apply Fin.ext
  have hx := x.isLt
  simp only
  have hnotu : ¬ x.val ≤ n := fun hu => hnk (Or.inl ⟨hu, le_refl _⟩)
  omega

theorem edgeNoK_vMin_unique_right (n : ℕ) (hn : 6 ≤ n) {x : Vertex n}
    (h : EdgeNoK n (vMin n) x) : x = ⟨n + 1, by omega⟩ :=
  edgeNoK_vMin_unique n hn ((edgeNoK_symm n _ _).mp h)

/-! ### Stage Vertex Subsets `S_t` and Bulk Vertices `(u_t, v_t)` -/

noncomputable def stagePred (n t : ℕ) (v : Vertex n) : Prop :=
  v.val < 7 ∨ (7 ≤ v.val ∧ v.val < 7 + t) ∨
  (n + 1 ≤ v.val ∧ v.val ≤ n + 7) ∨
  (n + 8 ≤ v.val ∧ v.val < n + 8 + t) ∨
  2 * n + 2 ≤ v.val

instance (n t : ℕ) (v : Vertex n) : Decidable (stagePred n t v) := by
  unfold stagePred
  infer_instance

noncomputable def stageSet (n t : ℕ) : Finset (Vertex n) :=
  Finset.univ.filter (stagePred n t)

theorem mem_stageSet (n t : ℕ) (v : Vertex n) :
    v ∈ stageSet n t ↔ stagePred n t v := by
  simp [stageSet]

theorem vMin_mem_stageSet (n t : ℕ) : vMin n ∈ stageSet n t := by
  rw [mem_stageSet]
  simp only [stagePred, vMin]
  omega

theorem stageSet_full (n : ℕ) (hn : 6 ≤ n) :
    stageSet n (n - 6) = Finset.univ := by
  ext v
  simp only [mem_stageSet, Finset.mem_univ, iff_true]
  unfold stagePred
  omega

noncomputable def uBulk (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6) : Vertex n :=
  ⟨7 + t, by omega⟩

noncomputable def vBulk (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6) : Vertex n :=
  ⟨n + 8 + t, by omega⟩

theorem endType_uBulk (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6) :
    endType n (uBulk n hn t ht) = .u := by
  rw [endType_eq_u_iff]
  simp only [isU, uBulk]
  omega

theorem endType_vBulk (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6) :
    endType n (vBulk n hn t ht) = .dead := by
  rw [endType_eq_dead_iff]
  simp only [vBulk]
  omega

theorem uBulk_not_mem_stageSet (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6) :
    uBulk n hn t ht ∉ stageSet n t := by
  rw [mem_stageSet]
  simp only [stagePred, uBulk]
  omega

theorem vBulk_not_mem_insert_uBulk (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6) :
    vBulk n hn t ht ∉ insert (uBulk n hn t ht) (stageSet n t) := by
  simp only [Finset.mem_insert, mem_stageSet, not_or]
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [vBulk, uBulk] at hv
    omega
  · simp only [stagePred, vBulk]
    omega

theorem stageSet_succ (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6) :
    stageSet n (t + 1) = insert (vBulk n hn t ht) (insert (uBulk n hn t ht) (stageSet n t)) := by
  ext x
  simp only [mem_stageSet, Finset.mem_insert]
  unfold stagePred uBulk vBulk
  constructor
  · intro hx
    by_cases h1 : x.val = n + 8 + t
    · left; exact Fin.ext h1
    · right
      by_cases h2 : x.val = 7 + t
      · left; exact Fin.ext h2
      · right; omega
  · intro hx
    rcases hx with rfl | rfl | hx
    · simp only; omega
    · simp only; omega
    · omega

/-- `u_t` has zero `EdgeNoK` edges to `S_t`. -/
theorem edgeNoK_uBulk_stageSet_false (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6)
    {x : Vertex n} (hx : x ∈ stageSet n t) :
    ¬ EdgeNoK n x (uBulk n hn t ht) := by
  rw [mem_stageSet] at hx
  intro ⟨he, hnk⟩
  rw [edge_iff_lt] at he
  simp only [stagePred] at hx
  simp only [uBulk] at he
  simp only [IsKUVEdge, isU, isVR, uBulk] at hnk
  by_cases hvr : 2 * n + 2 ≤ x.val
  · exact hnk (Or.inr ⟨hvr, by omega⟩)
  · omega

theorem edgeNoK_uBulk_stageSet_false_right (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6)
    {x : Vertex n} (hx : x ∈ stageSet n t) :
    ¬ EdgeNoK n (uBulk n hn t ht) x :=
  fun h => edgeNoK_uBulk_stageSet_false n hn t ht hx ((edgeNoK_symm n _ _).mp h)

/-- Inside `S_t ∪ {u_t}`, `v_t` connects in `EdgeNoK` iff the other vertex has type `.u`. -/
theorem edgeNoK_vBulk_iff_endType_u (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6)
    {x : Vertex n} (hx : x ∈ insert (uBulk n hn t ht) (stageSet n t)) :
    EdgeNoK n x (vBulk n hn t ht) ↔ endType n x = .u := by
  rw [endType_eq_u_iff]
  simp only [Finset.mem_insert, mem_stageSet] at hx
  simp only [EdgeNoK, IsKUVEdge, isU, isVR, vBulk]
  rw [edge_iff_lt]
  simp only
  constructor
  · intro ⟨he, _⟩
    rcases hx with rfl | hx
    · simp only [uBulk]; omega
    · simp only [stagePred] at hx
      have hlt := x.isLt
      omega
  · intro hu
    refine ⟨?_, ?_⟩
    · rcases hx with rfl | hx
      · simp only [uBulk]; omega
      · simp only [stagePred] at hx; omega
    · rintro (⟨_, h1⟩ | ⟨h2, _⟩) <;> omega

theorem edgeNoK_vBulk_iff_endType_u_right (n : ℕ) (hn : 6 ≤ n) (t : ℕ) (ht : t < n - 6)
    {x : Vertex n} (hx : x ∈ insert (uBulk n hn t ht) (stageSet n t)) :
    EdgeNoK n (vBulk n hn t ht) x ↔ endType n x = .u := by
  rw [edgeNoK_symm]
  exact edgeNoK_vBulk_iff_endType_u n hn t ht hx

/-! ### The `n`-Independent 21-Vertex Graph `H_0 = U_L ∪ C_7 ∪ V_R` -/

noncomputable def h0EndType (x : Fin 21) : EndType :=
  if x.val < 7 then .u
  else if x.val < 14 then .dead
  else .v

theorem h0EndType_eq_u_iff (x : Fin 21) : h0EndType x = .u ↔ x.val < 7 := by
  unfold h0EndType
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨(fun h => by cases h), fun h => absurd h h1⟩
  · exact ⟨(fun h => by cases h), fun h => absurd h h1⟩

theorem h0EndType_eq_v_iff (x : Fin 21) : h0EndType x = .v ↔ 14 ≤ x.val := by
  unfold h0EndType
  split_ifs with h1 h2
  · exact ⟨(fun h => by cases h), fun h => by omega⟩
  · exact ⟨(fun h => by cases h), fun h => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

noncomputable def H0Edge (x y : Fin 21) : Prop :=
  (x.val < 7 ∧ 7 ≤ y.val ∧ y.val < 14 ∧ x.val + 7 ≤ y.val) ∨
  (y.val < 7 ∧ 7 ≤ x.val ∧ x.val < 14 ∧ y.val + 7 ≤ x.val) ∨
  (7 ≤ x.val ∧ x.val < 14 ∧ 14 ≤ y.val ∧ x.val + 7 ≤ y.val) ∨
  (7 ≤ y.val ∧ y.val < 14 ∧ 14 ≤ x.val ∧ y.val + 7 ≤ x.val)

noncomputable def embedH0 (n : ℕ) (hn : 6 ≤ n) (x : Fin 21) : Vertex n :=
  if x.val < 7 then ⟨x.val, by omega⟩
  else if x.val < 14 then ⟨n + 1 + (x.val - 7), by omega⟩
  else ⟨2 * n + 2 + (x.val - 14), by omega⟩

theorem embedH0_injective (n : ℕ) (hn : 6 ≤ n) : Function.Injective (embedH0 n hn) := by
  intro x y hxy
  have hval := congrArg Fin.val hxy
  unfold embedH0 at hval
  have hx := x.isLt
  have hy := y.isLt
  apply Fin.ext
  split_ifs at hval <;> simp only at hval <;> omega

theorem embedH0_mem_stageSet_zero (n : ℕ) (hn : 6 ≤ n) (x : Fin 21) :
    embedH0 n hn x ∈ stageSet n 0 := by
  rw [mem_stageSet]
  unfold stagePred embedH0
  have hx := x.isLt
  split_ifs <;> simp only <;> omega

theorem mem_stageSet_zero_iff_exists_embedH0 (n : ℕ) (hn : 6 ≤ n) (v : Vertex n) :
    v ∈ stageSet n 0 ↔ ∃ x : Fin 21, embedH0 n hn x = v := by
  constructor
  · intro hv
    rw [mem_stageSet] at hv
    unfold stagePred at hv
    have hlt := v.isLt
    by_cases h1 : v.val < 7
    · refine ⟨⟨v.val, by omega⟩, ?_⟩
      apply Fin.ext; unfold embedH0; simp [h1]
    · by_cases h2 : n + 1 ≤ v.val ∧ v.val ≤ n + 7
      · refine ⟨⟨v.val - (n + 1) + 7, by omega⟩, ?_⟩
        apply Fin.ext
        unfold embedH0
        split_ifs <;> simp only at * <;> omega
      · refine ⟨⟨v.val - (2 * n + 2) + 14, by omega⟩, ?_⟩
        apply Fin.ext
        unfold embedH0
        split_ifs <;> simp only at * <;> omega
  · rintro ⟨x, rfl⟩
    exact embedH0_mem_stageSet_zero n hn x

theorem endType_embedH0 (n : ℕ) (hn : 6 ≤ n) (x : Fin 21) :
    endType n (embedH0 n hn x) = h0EndType x := by
  unfold endType embedH0 h0EndType
  have hx := x.isLt
  split_ifs <;> simp only at * <;> omega

theorem edgeNoK_embedH0_iff (n : ℕ) (hn : 6 ≤ n) (x y : Fin 21) :
    EdgeNoK n (embedH0 n hn x) (embedH0 n hn y) ↔ H0Edge x y := by
  unfold EdgeNoK IsKUVEdge isU isVR H0Edge
  rw [edge_iff_lt]
  unfold embedH0
  have hx := x.isLt
  have hy := y.isLt
  split_ifs <;> simp only <;> omega

/-! ## Part B: Directed Linear Forests, Signatures, and `State8` -/

structure State8 where
  uu : ℕ
  uv : ℕ
  vu : ℕ
  vv : ℕ
  su : ℕ
  ut : ℕ
  sv : ℕ
  vt : ℕ

theorem State8.ext {s₁ s₂ : State8}
    (h1 : s₁.uu = s₂.uu) (h2 : s₁.uv = s₂.uv) (h3 : s₁.vu = s₂.vu) (h4 : s₁.vv = s₂.vv)
    (h5 : s₁.su = s₂.su) (h6 : s₁.ut = s₂.ut) (h7 : s₁.sv = s₂.sv) (h8 : s₁.vt = s₂.vt) :
    s₁ = s₂ := by
  cases s₁; cases s₂; simp_all

instance : DecidableEq State8 := fun a b =>
  decidable_of_iff
    (a.uu = b.uu ∧ a.uv = b.uv ∧ a.vu = b.vu ∧ a.vv = b.vv ∧
     a.su = b.su ∧ a.ut = b.ut ∧ a.sv = b.sv ∧ a.vt = b.vt)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => State8.ext h1 h2 h3 h4 h5 h6 h7 h8,
     fun h => by subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

noncomputable def BoundedState (s : State8) : Prop :=
  s.uu + s.uv + s.vu ≤ 7 ∧
  s.uv + s.vu + s.vv + s.sv + s.vt ≤ 7 ∧
  s.su + s.sv ≤ 1 ∧
  s.ut + s.vt ≤ 1

lemma exists_stateBox :
    ∃ S : Finset State8, ∀ s : State8,
      s ∈ S ↔
        s.uu ≤ 7 ∧ s.uv ≤ 7 ∧ s.vu ≤ 7 ∧ s.vv ≤ 7 ∧
        s.su ≤ 1 ∧ s.ut ≤ 1 ∧ s.sv ≤ 1 ∧ s.vt ≤ 1 := by
  refine ⟨(Finset.range 8).biUnion fun uu =>
    (Finset.range 8).biUnion fun uv =>
    (Finset.range 8).biUnion fun vu =>
    (Finset.range 8).biUnion fun vv =>
    (Finset.range 2).biUnion fun su =>
    (Finset.range 2).biUnion fun ut =>
    (Finset.range 2).biUnion fun sv =>
    (Finset.range 2).image fun vt =>
      ⟨uu, uv, vu, vv, su, ut, sv, vt⟩, ?_⟩
  intro s
  rcases s with ⟨uu, uv, vu, vv, su, ut, sv, vt⟩
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a1, h1, a2, h2, a3, h3, a4, h4, a5, h5, a6, h6, a7, h7, a8, h8, heq⟩
    cases heq
    omega
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨uu, by omega, uv, by omega, vu, by omega, vv, by omega,
      su, by omega, ut, by omega, sv, by omega, vt, by omega, rfl⟩

noncomputable def stateBox : Finset State8 := Classical.choose exists_stateBox

theorem mem_stateBox (s : State8) :
    s ∈ stateBox ↔
      s.uu ≤ 7 ∧ s.uv ≤ 7 ∧ s.vu ≤ 7 ∧ s.vv ≤ 7 ∧
      s.su ≤ 1 ∧ s.ut ≤ 1 ∧ s.sv ≤ 1 ∧ s.vt ≤ 1 :=
  Classical.choose_spec exists_stateBox s

theorem BoundedState.mem_stateBox {s : State8} (h : BoundedState s) : s ∈ stateBox := by
  rw [A179967HalfGraphBulk.mem_stateBox]
  rcases h with ⟨h1, h2, h3, h4⟩
  omega

noncomputable def pathHeadType {V : Type*} (ty : V → EndType) : List V → EndType
  | [] => .dead
  | x :: _ => ty x

noncomputable def pathTailType {V : Type*} (ty : V → EndType) (p : List V) : EndType :=
  match p.getLast? with
  | none => .dead
  | some x => ty x

@[simp]
theorem pathHeadType_cons {V : Type*} (ty : V → EndType) (x : V) (xs : List V) :
    pathHeadType ty (x :: xs) = ty x := rfl

theorem pathHeadType_append_of_ne_nil {V : Type*} (ty : V → EndType) {p q : List V}
    (hp : p ≠ []) : pathHeadType ty (p ++ q) = pathHeadType ty p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons x xs => rfl

@[simp]
theorem pathTailType_singleton {V : Type*} (ty : V → EndType) (x : V) :
    pathTailType ty [x] = ty x := rfl

theorem pathTailType_cons_of_ne_nil {V : Type*} (ty : V → EndType) (x : V) {xs : List V}
    (hxs : xs ≠ []) : pathTailType ty (x :: xs) = pathTailType ty xs := by
  unfold pathTailType
  rw [List.getLast?_cons_of_ne_nil hxs]

theorem pathTailType_append_of_ne_nil {V : Type*} (ty : V → EndType) (p : List V) {q : List V}
    (hq : q ≠ []) : pathTailType ty (p ++ q) = pathTailType ty q := by
  unfold pathTailType
  rw [List.getLast?_append_of_ne_nil p hq]

theorem pathHeadType_eq_head {V : Type*} (ty : V → EndType) {p : List V} (hp : p ≠ []) :
    pathHeadType ty p = ty (p.head hp) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons x xs => rfl

theorem pathTailType_eq_getLast {V : Type*} (ty : V → EndType) {p : List V} (hp : p ≠ []) :
    pathTailType ty p = ty (p.getLast hp) := by
  unfold pathTailType
  rw [List.getLast?_eq_some_getLast hp]

theorem pathHeadType_map {V W : Type*} (tyV : V → EndType) (tyW : W → EndType)
    (f : V → W) (hf : ∀ x, tyW (f x) = tyV x) (p : List V) :
    pathHeadType tyW (p.map f) = pathHeadType tyV p := by
  cases p with
  | nil => rfl
  | cons x xs => simp [hf]

theorem pathTailType_map {V W : Type*} (tyV : V → EndType) (tyW : W → EndType)
    (f : V → W) (hf : ∀ x, tyW (f x) = tyV x) (p : List V) :
    pathTailType tyW (p.map f) = pathTailType tyV p := by
  unfold pathTailType
  rw [List.getLast?_map]
  cases p.getLast? with
  | none => rfl
  | some x => simp [hf]

noncomputable def pathsOfType {V : Type*} (ty : V → EndType) (paths : Finset (List V))
    (a b : EndType) : Finset (List V) :=
  paths.filter (fun p => pathHeadType ty p = a ∧ pathTailType ty p = b)

noncomputable def forestSig {V : Type*} (ty : V → EndType) (paths : Finset (List V)) : State8 where
  uu := (pathsOfType ty paths .u .u).card
  uv := (pathsOfType ty paths .u .v).card
  vu := (pathsOfType ty paths .v .u).card
  vv := (pathsOfType ty paths .v .v).card
  su := (pathsOfType ty paths .dead .u).card
  ut := (pathsOfType ty paths .u .dead).card
  sv := (pathsOfType ty paths .dead .v).card
  vt := (pathsOfType ty paths .v .dead).card

/-- A valid directed linear forest on a finite vertex subset `S` using edge relation `E`
and endpoint classifier `ty`. -/
structure ValidForest {V : Type*} [DecidableEq V]
    (E : V → V → Prop) (ty : V → EndType) (S : Finset V) where
  paths : Finset (List V)
  nonempty : ∀ p ∈ paths, p ≠ []
  nodup : ∀ p ∈ paths, p.Nodup
  chain : ∀ p ∈ paths, p.IsChain E
  disjoint : ∀ p ∈ paths, ∀ q ∈ paths, p ≠ q → List.Disjoint p q
  cover : ∀ v : V, (∃ p ∈ paths, v ∈ p) ↔ v ∈ S
  no_dead_dead : ∀ p ∈ paths, ¬ (pathHeadType ty p = .dead ∧ pathTailType ty p = .dead)
  dead_head_le_one : (paths.filter (fun p => pathHeadType ty p = .dead)).card ≤ 1
  dead_tail_le_one : (paths.filter (fun p => pathTailType ty p = .dead)).card ≤ 1

theorem ValidForest.ext {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    {F₁ F₂ : ValidForest E ty S} (h : F₁.paths = F₂.paths) : F₁ = F₂ := by
  cases F₁; cases F₂; simp_all

noncomputable def ValidForest.sig {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) : State8 :=
  forestSig ty F.paths

theorem ValidForest.mem_S_of_mem_path {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) {p : List V} (hp : p ∈ F.paths) {v : V} (hv : v ∈ p) :
    v ∈ S :=
  (F.cover v).mp ⟨p, hp, hv⟩

theorem ValidForest.eq_of_mem_mem {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) {p q : List V} (hp : p ∈ F.paths) (hq : q ∈ F.paths)
    {v : V} (hvp : v ∈ p) (hvq : v ∈ q) : p = q := by
  by_contra hne
  exact F.disjoint p hp q hq hne hvp hvq

theorem ValidForest.dead_head_eq_su_add_sv {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) :
    (F.paths.filter (fun p => pathHeadType ty p = .dead)).card = F.sig.su + F.sig.sv := by
  have hsub : F.paths.filter (fun p => pathHeadType ty p = .dead) =
      pathsOfType ty F.paths .dead .u ∪ pathsOfType ty F.paths .dead .v := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, pathsOfType]
    constructor
    · intro ⟨hp, hh⟩
      cases ht : pathTailType ty p
      · exfalso; exact F.no_dead_dead p hp ⟨hh, ht⟩
      · left; exact ⟨hp, hh, rfl⟩
      · right; exact ⟨hp, hh, rfl⟩
    · rintro (⟨hp, hh, _⟩ | ⟨hp, hh, _⟩) <;> exact ⟨hp, hh⟩
  rw [hsub, Finset.card_union_of_disjoint]
  · rfl
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [pathsOfType, Finset.mem_filter] at hp1 hp2
    have h := hp1.2.2.symm.trans hp2.2.2
    cases h

theorem ValidForest.dead_tail_eq_ut_add_vt {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) :
    (F.paths.filter (fun p => pathTailType ty p = .dead)).card = F.sig.ut + F.sig.vt := by
  have hsub : F.paths.filter (fun p => pathTailType ty p = .dead) =
      pathsOfType ty F.paths .u .dead ∪ pathsOfType ty F.paths .v .dead := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, pathsOfType]
    constructor
    · intro ⟨hp, ht⟩
      cases hh : pathHeadType ty p
      · exfalso; exact F.no_dead_dead p hp ⟨hh, ht⟩
      · left; exact ⟨hp, rfl, ht⟩
      · right; exact ⟨hp, rfl, ht⟩
    · rintro (⟨hp, _, ht⟩ | ⟨hp, _, ht⟩) <;> exact ⟨hp, ht⟩
  rw [hsub, Finset.card_union_of_disjoint]
  · rfl
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [pathsOfType, Finset.mem_filter] at hp1 hp2
    have h := hp1.2.1.symm.trans hp2.2.1
    cases h

theorem ValidForest.su_add_sv_le_one {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) : F.sig.su + F.sig.sv ≤ 1 := by
  rw [← F.dead_head_eq_su_add_sv]
  exact F.dead_head_le_one

theorem ValidForest.ut_add_vt_le_one {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) : F.sig.ut + F.sig.vt ≤ 1 := by
  rw [← F.dead_tail_eq_ut_add_vt]
  exact F.dead_tail_le_one

/-- `ValidForest E ty S` is finite whenever `V` is finite. -/
noncomputable instance instFintypeValidForest {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) (ty : V → EndType) (S : Finset V) :
    Fintype (ValidForest E ty S) := by
  classical
  let allPaths : Finset (List V) :=
    (Finset.range (Fintype.card V + 1)).biUnion fun k =>
      (Fintype.piFinset fun (_ : Fin k) => (Finset.univ : Finset V)).image List.ofFn
  refine Fintype.ofInjective
    (fun (F : ValidForest E ty S) =>
      (⟨F.paths, by
        rw [Finset.mem_powerset]
        intro p hp
        simp only [allPaths, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Fintype.mem_piFinset, Finset.mem_univ]
        refine ⟨p.length, Nat.lt_succ_of_le (F.nodup p hp).length_le_card, fun i => p.get i,
          fun _ => trivial, List.ofFn_get p⟩⟩ : { A : Finset (List V) // A ∈ allPaths.powerset })) ?_
  intro F₁ F₂ h
  exact ValidForest.ext (congrArg Subtype.val h)

/-! ### Graph Isomorphism Transport and `H_0` Invariance -/

theorem isChain_map_iff {V W : Type*} {EV : V → V → Prop} {EW : W → W → Prop}
    (e : V → W) (hE : ∀ u v, EW (e u) (e v) ↔ EV u v) :
    ∀ p : List V, (p.map e).IsChain EW ↔ p.IsChain EV
  | [] => by simp
  | [_] => by simp
  | x :: y :: rest => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons, List.isChain_cons_cons,
      ← List.map_cons, hE, isChain_map_iff e hE (y :: rest)]

/-- Transport a `ValidForest` across an edge- and type-preserving injection onto `SW`. -/
noncomputable def validForestMapEquiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    {EV : V → V → Prop} {EW : W → W → Prop}
    {tyV : V → EndType} {tyW : W → EndType}
    {SV : Finset V} {SW : Finset W}
    (e : V → W) (hinj : Function.Injective e)
    (himg : ∀ w, w ∈ SW ↔ ∃ v ∈ SV, e v = w)
    (hE : ∀ u v, EW (e u) (e v) ↔ EV u v)
    (hty : ∀ v, tyW (e v) = tyV v) :
    ValidForest EV tyV SV ≃ ValidForest EW tyW SW := by
  classical
  have hmap_inj : Function.Injective (List.map e) := List.map_injective_iff.mpr hinj
  have hinv_ex : ∀ w : W, w ∈ SW → ∃ v : V, v ∈ SV ∧ e v = w := fun w hw => (himg w).mp hw
  let toF : ValidForest EV tyV SV → ValidForest EW tyW SW := fun F =>
    { paths := F.paths.image (List.map e)
      nonempty := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact mt List.map_eq_nil_iff.mp (F.nonempty p hp)
      nodup := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact (F.nodup p hp).map hinj
      chain := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact (isChain_map_iff e hE p).mpr (F.chain p hp)
      disjoint := by
        intro q₁ hq₁ q₂ hq₂ hne w hw₁ hw₂
        rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
        rcases List.mem_map.mp hw₁ with ⟨v₁, hv₁, rfl⟩
        rcases List.mem_map.mp hw₂ with ⟨v₂, hv₂, heq⟩
        have hvv : v₂ = v₁ := hinj heq
        subst hvv
        exact F.disjoint p₁ hp₁ p₂ hp₂ (fun h => hne (congrArg (List.map e) h)) hv₁ hv₂
      cover := by
        intro w
        rw [himg w]
        constructor
        · rintro ⟨q, hq, hw⟩
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          rcases List.mem_map.mp hw with ⟨v, hv, rfl⟩
          exact ⟨v, (F.cover v).mp ⟨p, hp, hv⟩, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          rcases (F.cover v).mpr hv with ⟨p, hp, hvp⟩
          exact ⟨p.map e, Finset.mem_image_of_mem _ hp, List.mem_map_of_mem hvp⟩
      no_dead_dead := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rw [pathHeadType_map tyV tyW e hty, pathTailType_map tyV tyW e hty]
        exact F.no_dead_dead p hp
      dead_head_le_one := by
        have hflt : (F.paths.image (List.map e)).filter (fun q => pathHeadType tyW q = .dead) =
            (F.paths.filter (fun p => pathHeadType tyV p = .dead)).image (List.map e) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨p, hp, rfl⟩, hh⟩
            rw [pathHeadType_map tyV tyW e hty] at hh
            exact ⟨p, ⟨hp, hh⟩, rfl⟩
          · rintro ⟨p, ⟨hp, hh⟩, rfl⟩
            exact ⟨⟨p, hp, rfl⟩, by rw [pathHeadType_map tyV tyW e hty]; exact hh⟩
        rw [hflt, Finset.card_image_of_injective _ hmap_inj]
        exact F.dead_head_le_one
      dead_tail_le_one := by
        have hflt : (F.paths.image (List.map e)).filter (fun q => pathTailType tyW q = .dead) =
            (F.paths.filter (fun p => pathTailType tyV p = .dead)).image (List.map e) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨p, hp, rfl⟩, ht⟩
            rw [pathTailType_map tyV tyW e hty] at ht
            exact ⟨p, ⟨hp, ht⟩, rfl⟩
          · rintro ⟨p, ⟨hp, ht⟩, rfl⟩
            exact ⟨⟨p, hp, rfl⟩, by rw [pathTailType_map tyV tyW e hty]; exact ht⟩
        rw [hflt, Finset.card_image_of_injective _ hmap_inj]
        exact F.dead_tail_le_one }
  -- Construct inverse by pulling back each list elementwise along `e`
  have hpre : ∀ q : List W, (∀ w ∈ q, w ∈ SW) → ∃ p : List V, p.map e = q ∧ ∀ v ∈ p, v ∈ SV := by
    intro q
    induction q with
    | nil => intro _; exact ⟨[], rfl, by simp⟩
    | cons w ws ih =>
      intro hmem
      rcases hinv_ex w (hmem w List.mem_cons_self) with ⟨v, hvS, hve⟩
      rcases ih (fun x hx => hmem x (List.mem_cons_of_mem w hx)) with ⟨ps, hps, hpsS⟩
      refine ⟨v :: ps, by simp [hve, hps], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxp
      · exact hvS
      · exact hpsS x hxp
  have htoF_inj : Function.Injective toF := by
    intro F₁ F₂ h
    apply ValidForest.ext
    have hp : F₁.paths.image (List.map e) = F₂.paths.image (List.map e) := congrArg ValidForest.paths h
    ext p
    constructor
    · intro h1
      have hm : p.map e ∈ F₂.paths.image (List.map e) := hp ▸ Finset.mem_image_of_mem _ h1
      rcases Finset.mem_image.mp hm with ⟨p', hp', heq⟩
      exact hmap_inj heq ▸ hp'
    · intro h2
      have hm : p.map e ∈ F₁.paths.image (List.map e) := hp.symm ▸ Finset.mem_image_of_mem _ h2
      rcases Finset.mem_image.mp hm with ⟨p', hp', heq⟩
      exact hmap_inj heq ▸ hp'
  have htoF_surj : Function.Surjective toF := by
    intro G
    let pull : List W → List V := fun q =>
      if h : ∀ w ∈ q, w ∈ SW then Classical.choose (hpre q h) else []
    have hpull_map : ∀ q ∈ G.paths, (pull q).map e = q := by
      intro q hq
      have hsub : ∀ w ∈ q, w ∈ SW := fun w hw => G.mem_S_of_mem_path hq hw
      have hdef : pull q = Classical.choose (hpre q hsub) := by
        simp only [pull]; split_ifs; rfl
      rw [hdef]
      exact (Classical.choose_spec (hpre q hsub)).1
    have hpull_mem : ∀ q ∈ G.paths, ∀ v ∈ pull q, v ∈ SV := by
      intro q hq
      have hsub : ∀ w ∈ q, w ∈ SW := fun w hw => G.mem_S_of_mem_path hq hw
      have hdef : pull q = Classical.choose (hpre q hsub) := by
        simp only [pull]; split_ifs; rfl
      rw [hdef]
      exact (Classical.choose_spec (hpre q hsub)).2
    have hpull_eq : ∀ q₁ ∈ G.paths, ∀ q₂ ∈ G.paths, pull q₁ = pull q₂ → q₁ = q₂ := by
      intro q₁ h1 q₂ h2 heq
      rw [← hpull_map q₁ h1, ← hpull_map q₂ h2, heq]
    let F : ValidForest EV tyV SV :=
      { paths := G.paths.image pull
        nonempty := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          intro hnil
          have hqnil : q = [] := by rw [← hpull_map q hq, hnil]; rfl
          exact G.nonempty q hq hqnil
        nodup := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          have hnd : ((pull q).map e).Nodup := by rw [hpull_map q hq]; exact G.nodup q hq
          exact List.Nodup.of_map e hnd
        chain := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          rw [← isChain_map_iff e hE, hpull_map q hq]
          exact G.chain q hq
        disjoint := by
          intro p₁ hp₁ p₂ hp₂ hne v hv₁ hv₂
          rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, rfl⟩
          have hqne : q₁ ≠ q₂ := fun h => hne (congrArg pull h)
          have hw₁ : e v ∈ q₁ := by rw [← hpull_map q₁ hq₁]; exact List.mem_map_of_mem hv₁
          have hw₂ : e v ∈ q₂ := by rw [← hpull_map q₂ hq₂]; exact List.mem_map_of_mem hv₂
          exact G.disjoint q₁ hq₁ q₂ hq₂ hqne hw₁ hw₂
        cover := by
          intro v
          constructor
          · rintro ⟨p, hp, hv⟩
            rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            exact hpull_mem q hq v hv
          · intro hvS
            have hwS : e v ∈ SW := (himg (e v)).mpr ⟨v, hvS, rfl⟩
            rcases (G.cover (e v)).mpr hwS with ⟨q, hq, hwq⟩
            rw [← hpull_map q hq] at hwq
            rcases List.mem_map.mp hwq with ⟨v', hv', heq⟩
            have hvv : v' = v := hinj heq
            subst hvv
            exact ⟨pull q, Finset.mem_image_of_mem _ hq, hv'⟩
        no_dead_dead := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          have hh := pathHeadType_map tyV tyW e hty (pull q)
          have ht := pathTailType_map tyV tyW e hty (pull q)
          rw [hpull_map q hq] at hh ht
          rw [← hh, ← ht]
          exact G.no_dead_dead q hq
        dead_head_le_one := by
          have hsub : ((G.paths.image pull).filter (fun p => pathHeadType tyV p = .dead)).image
              (List.map e) = G.paths.filter (fun q => pathHeadType tyW q = .dead) := by
            ext q
            simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨p, ⟨⟨q', hq', rfl⟩, hh⟩, rfl⟩
              rw [hpull_map q' hq']
              refine ⟨hq', ?_⟩
              have hhm := pathHeadType_map tyV tyW e hty (pull q')
              rw [hpull_map q' hq'] at hhm
              rw [hhm]; exact hh
            · rintro ⟨hq, hh⟩
              refine ⟨pull q, ⟨⟨q, hq, rfl⟩, ?_⟩, hpull_map q hq⟩
              have hhm := pathHeadType_map tyV tyW e hty (pull q)
              rw [hpull_map q hq] at hhm
              rw [← hhm]; exact hh
          rw [← Finset.card_image_of_injective _ hmap_inj, hsub]
          exact G.dead_head_le_one
        dead_tail_le_one := by
          have hsub : ((G.paths.image pull).filter (fun p => pathTailType tyV p = .dead)).image
              (List.map e) = G.paths.filter (fun q => pathTailType tyW q = .dead) := by
            ext q
            simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨p, ⟨⟨q', hq', rfl⟩, ht⟩, rfl⟩
              rw [hpull_map q' hq']
              refine ⟨hq', ?_⟩
              have htm := pathTailType_map tyV tyW e hty (pull q')
              rw [hpull_map q' hq'] at htm
              rw [htm]; exact ht
            · rintro ⟨hq, ht⟩
              refine ⟨pull q, ⟨⟨q, hq, rfl⟩, ?_⟩, hpull_map q hq⟩
              have htm := pathTailType_map tyV tyW e hty (pull q)
              rw [hpull_map q hq] at htm
              rw [← htm]; exact ht
          rw [← Finset.card_image_of_injective _ hmap_inj, hsub]
          exact G.dead_tail_le_one }
    refine ⟨F, ValidForest.ext ?_⟩
    show (G.paths.image pull).image (List.map e) = G.paths
    ext q
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, ⟨q', hq', rfl⟩, rfl⟩
      rw [hpull_map q' hq']
      exact hq'
    · intro hq
      exact ⟨pull q, ⟨q, hq, rfl⟩, hpull_map q hq⟩
  exact Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩

theorem validForestMapEquiv_sig {V W : Type*} [DecidableEq V] [DecidableEq W]
    {EV : V → V → Prop} {EW : W → W → Prop}
    {tyV : V → EndType} {tyW : W → EndType}
    {SV : Finset V} {SW : Finset W}
    (e : V → W) (hinj : Function.Injective e)
    (himg : ∀ w, w ∈ SW ↔ ∃ v ∈ SV, e v = w)
    (hE : ∀ u v, EW (e u) (e v) ↔ EV u v)
    (hty : ∀ v, tyW (e v) = tyV v)
    (F : ValidForest EV tyV SV) :
    (validForestMapEquiv e hinj himg hE hty F).sig = F.sig := by
  have hmap_inj : Function.Injective (List.map e) := List.map_injective_iff.mpr hinj
  have hcard : ∀ a b : EndType,
      (pathsOfType tyW (validForestMapEquiv e hinj himg hE hty F).paths a b).card =
      (pathsOfType tyV F.paths a b).card := by
    intro a b
    have hpaths : (validForestMapEquiv e hinj himg hE hty F).paths = F.paths.image (List.map e) := rfl
    rw [hpaths]
    have hflt : pathsOfType tyW (F.paths.image (List.map e)) a b =
        (pathsOfType tyV F.paths a b).image (List.map e) := by
      ext q
      simp only [pathsOfType, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hh, ht⟩
        rw [pathHeadType_map tyV tyW e hty] at hh
        rw [pathTailType_map tyV tyW e hty] at ht
        exact ⟨p, ⟨hp, hh, ht⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hh, ht⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩,
          by rw [pathHeadType_map tyV tyW e hty]; exact hh,
          by rw [pathTailType_map tyV tyW e hty]; exact ht⟩
    rw [hflt, Finset.card_image_of_injective _ hmap_inj]
  apply State8.ext <;> exact hcard _ _

abbrev ValidH0Forest := ValidForest H0Edge h0EndType (Finset.univ : Finset (Fin 21))
abbrev ValidStepForest (n t : ℕ) := ValidForest (EdgeNoK n) (endType n) (stageSet n t)

noncomputable def countH0 (s : State8) : ℕ :=
  Fintype.card { F : ValidH0Forest // F.sig = s }

noncomputable def countStep (n t : ℕ) (s : State8) : ℕ :=
  Fintype.card { F : ValidStepForest n t // F.sig = s }

/-- The `t = 0` forest count on `S_0 = U_L ∪ C_7 ∪ V_R` is independent of `n ≥ 6`
and equals `countH0`. -/
theorem countStep_zero_eq_countH0 (n : ℕ) (hn : 6 ≤ n) (s : State8) :
    countStep n 0 s = countH0 s := by
  unfold countStep countH0
  let e : ValidH0Forest ≃ ValidStepForest n 0 :=
    validForestMapEquiv (SV := (Finset.univ : Finset (Fin 21))) (SW := stageSet n 0)
      (embedH0 n hn) (embedH0_injective n hn)
      (fun w => by
        simpa using mem_stageSet_zero_iff_exists_embedH0 n hn w)
      (edgeNoK_embedH0_iff n hn) (endType_embedH0 n hn)
  symm
  refine Fintype.card_congr ?_
  refine Equiv.subtypeEquiv e ?_
  intro F
  simp only [e, validForestMapEquiv_sig]

theorem validH0Forest_bounded (F : ValidH0Forest) : BoundedState F.sig := by
  refine ⟨?_, ?_, F.su_add_sv_le_one, F.ut_add_vt_le_one⟩
  · -- uu + uv + vu ≤ 7 via injection into U_L = {x : Fin 21 | x.val < 7}
    let A := pathsOfType h0EndType F.paths .u .u ∪
             pathsOfType h0EndType F.paths .u .v ∪
             pathsOfType h0EndType F.paths .v .u
    let UL : Finset (Fin 21) := Finset.univ.filter (fun x : Fin 21 => x.val < 7)
    have hUL_card : UL.card = 7 := by decide
    have hA_card : A.card = F.sig.uu + F.sig.uv + F.sig.vu := by
      have hd1 : Disjoint (pathsOfType h0EndType F.paths .u .u)
          (pathsOfType h0EndType F.paths .u .v) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [pathsOfType, Finset.mem_filter] at h1 h2
        have h := h1.2.2.symm.trans h2.2.2; cases h
      have hd2 : Disjoint (pathsOfType h0EndType F.paths .u .u ∪
          pathsOfType h0EndType F.paths .u .v) (pathsOfType h0EndType F.paths .v .u) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_union, pathsOfType, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1 <;> (have h := h1.2.1.symm.trans h2.2.1; cases h)
      show A.card = _
      simp only [A]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
      rfl
    rw [← hA_card, ← hUL_card]
    let pick : List (Fin 21) → Fin 21 := fun p =>
      if h : p ≠ [] then
        if pathHeadType h0EndType p = .u then p.head h else p.getLast h
      else ⟨0, by omega⟩
    have hA_mem : ∀ p ∈ A, p ∈ F.paths ∧
        ((pathHeadType h0EndType p = .u) ∨ (pathTailType h0EndType p = .u)) := by
      intro p hp
      simp only [A, Finset.mem_union, pathsOfType, Finset.mem_filter] at hp
      rcases hp with (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | ⟨h1, _, h3⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inr h3⟩
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      rcases hA_mem p hp with ⟨hpF, hor⟩
      have hne := F.nonempty p hpF
      simp only [UL, Finset.mem_filter, Finset.mem_univ, true_and, pick]
      split_ifs with hh
      · rw [← h0EndType_eq_u_iff, ← pathHeadType_eq_head h0EndType hne]
        exact hh
      · rw [← h0EndType_eq_u_iff, ← pathTailType_eq_getLast h0EndType hne]
        exact hor.resolve_left hh
    · intro p hp q hq heq
      rw [Finset.mem_coe] at hp hq
      have hpF := (hA_mem p hp).1
      have hqF := (hA_mem q hq).1
      have hmem : ∀ r ∈ F.paths, pick r ∈ r := by
        intro r hr
        have hne := F.nonempty r hr
        simp only [pick]
        split_ifs
        · exact List.head_mem hne
        · exact List.getLast_mem hne
      have h1 := hmem p hpF
      have h2 := hmem q hqF
      rw [heq] at h1
      exact F.eq_of_mem_mem hpF hqF h1 h2
  · -- uv + vu + vv + sv + vt ≤ 7 via injection into V_R = {x : Fin 21 | 14 ≤ x.val}
    let B := pathsOfType h0EndType F.paths .u .v ∪
             pathsOfType h0EndType F.paths .v .u ∪
             pathsOfType h0EndType F.paths .v .v ∪
             pathsOfType h0EndType F.paths .dead .v ∪
             pathsOfType h0EndType F.paths .v .dead
    let VR : Finset (Fin 21) := Finset.univ.filter (fun x : Fin 21 => 14 ≤ x.val)
    have hVR_card : VR.card = 7 := by decide
    have hdisj : ∀ a₁ b₁ a₂ b₂ : EndType, (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
        Disjoint (pathsOfType h0EndType F.paths a₁ b₁) (pathsOfType h0EndType F.paths a₂ b₂) := by
      intro a₁ b₁ a₂ b₂ hne
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [pathsOfType, Finset.mem_filter] at h1 h2
      rcases hne with ha | hb
      · exact ha (h1.2.1.symm.trans h2.2.1)
      · exact hb (h1.2.2.symm.trans h2.2.2)
    have hB_card : B.card = F.sig.uv + F.sig.vu + F.sig.vv + F.sig.sv + F.sig.vt := by
      simp only [B]
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
          Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · rfl
      · exact hdisj .u .v .v .u (Or.inl (by intro h; cases h))
      · simp only [Finset.disjoint_union_left]
        exact ⟨hdisj .u .v .v .v (Or.inl (by intro h; cases h)),
               hdisj .v .u .v .v (Or.inr (by intro h; cases h))⟩
      · simp only [Finset.disjoint_union_left]
        exact ⟨⟨hdisj .u .v .dead .v (Or.inl (by intro h; cases h)),
                hdisj .v .u .dead .v (Or.inl (by intro h; cases h))⟩,
               hdisj .v .v .dead .v (Or.inl (by intro h; cases h))⟩
      · simp only [Finset.disjoint_union_left]
        exact ⟨⟨⟨hdisj .u .v .v .dead (Or.inl (by intro h; cases h)),
                 hdisj .v .u .v .dead (Or.inr (by intro h; cases h))⟩,
                hdisj .v .v .v .dead (Or.inr (by intro h; cases h))⟩,
               hdisj .dead .v .v .dead (Or.inl (by intro h; cases h))⟩
    rw [← hB_card, ← hVR_card]
    let pick : List (Fin 21) → Fin 21 := fun p =>
      if h : p ≠ [] then
        if pathHeadType h0EndType p = .v then p.head h else p.getLast h
      else ⟨14, by omega⟩
    have hB_mem : ∀ p ∈ B, p ∈ F.paths ∧
        ((pathHeadType h0EndType p = .v) ∨ (pathTailType h0EndType p = .v)) := by
      intro p hp
      simp only [B, Finset.mem_union, pathsOfType, Finset.mem_filter] at hp
      rcases hp with (((⟨h1, _, h3⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2, _⟩) | ⟨h1, _, h3⟩) | ⟨h1, h2, _⟩
      · exact ⟨h1, Or.inr h3⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inr h3⟩
      · exact ⟨h1, Or.inl h2⟩
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      rcases hB_mem p hp with ⟨hpF, hor⟩
      have hne := F.nonempty p hpF
      simp only [VR, Finset.mem_filter, Finset.mem_univ, true_and, pick]
      split_ifs with hh
      · rw [← h0EndType_eq_v_iff, ← pathHeadType_eq_head h0EndType hne]
        exact hh
      · rw [← h0EndType_eq_v_iff, ← pathTailType_eq_getLast h0EndType hne]
        exact hor.resolve_left hh
    · intro p hp q hq heq
      rw [Finset.mem_coe] at hp hq
      have hpF := (hB_mem p hp).1
      have hqF := (hB_mem q hq).1
      have hmem : ∀ r ∈ F.paths, pick r ∈ r := by
        intro r hr
        have hne := F.nonempty r hr
        simp only [pick]
        split_ifs
        · exact List.head_mem hne
        · exact List.getLast_mem hne
      have h1 := hmem p hpF
      have h2 := hmem q hqF
      rw [heq] at h1
      exact F.eq_of_mem_mem hpF hqF h1 h2

theorem countH0_eq_zero_of_not_bounded {s : State8} (hs : ¬ BoundedState s) :
    countH0 s = 0 := by
  unfold countH0
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨F, hF⟩ => hs (hF ▸ validH0Forest_bounded F)⟩

/-! ## Bijection 1: Pure List Cutting & `HamiltonOrdering` ↔ `(ValidForest, ValidGluing)` -/

/-- Cut a list between every consecutive pair `(x, y)` where `P x y = true`. -/
noncomputable def cutList {α : Type*} (P : α → α → Bool) : List α → List (List α)
  | [] => []
  | [x] => [[x]]
  | x :: y :: rest =>
    match cutList P (y :: rest) with
    | [] => [[x]]
    | p :: ps =>
      if P x y then [x] :: p :: ps
      else (x :: p) :: ps

theorem cutList_cons_exists {α : Type*} (P : α → α → Bool) (x : α) (xs : List α) :
    ∃ (p : List α) (ps : List (List α)), cutList P (x :: xs) = (x :: p) :: ps := by
  induction xs generalizing x with
  | nil => exact ⟨[], [], rfl⟩
  | cons y rest ih =>
    rcases ih y with ⟨q, qs, hq⟩
    simp only [cutList, hq]
    cases h : P x y
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨y :: q, qs, rfl⟩
    · simp only [↓reduceIte]; exact ⟨[], (y :: q) :: qs, rfl⟩

theorem cutList_flatten {α : Type*} (P : α → α → Bool) (L : List α) :
    (cutList P L).flatten = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y rest =>
      rcases cutList_cons_exists P y rest with ⟨q, qs, hq⟩
      rw [hq] at ih
      simp only [cutList, hq]
      cases h : P x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [List.flatten] using ih
      · simp only [↓reduceIte]
        simpa [List.flatten] using ih

theorem cutList_mem_ne_nil {α : Type*} (P : α → α → Bool) (L : List α) :
    ∀ p ∈ cutList P L, p ≠ [] := by
  induction L with
  | nil => simp [cutList]
  | cons x xs ih =>
    cases xs with
    | nil => simp [cutList]
    | cons y rest =>
      rcases cutList_cons_exists P y rest with ⟨q, qs, hq⟩
      rw [hq] at ih
      simp only [cutList, hq]
      cases h : P x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.cons_ne_nil _ _
        · exact ih p (List.mem_cons_of_mem _ hp')
      · simp only [↓reduceIte]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact List.cons_ne_nil _ _
        · exact ih p hp'

theorem cutList_isChain_internal {α : Type*} (P : α → α → Bool) {R : α → α → Prop}
    {L : List α} (hR : L.IsChain R) :
    ∀ p ∈ cutList P L, p.IsChain (fun a b => R a b ∧ P a b = false) := by
  induction L with
  | nil => simp [cutList]
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro p hp
      simp only [cutList, List.mem_singleton] at hp
      subst hp
      simp
    | cons y rest =>
      rw [List.isChain_cons_cons] at hR
      rcases hR with ⟨hxy, hrest⟩
      have ih' := ih hrest
      rcases cutList_cons_exists P y rest with ⟨q, qs, hq⟩
      rw [hq] at ih'
      simp only [cutList, hq]
      cases h : P x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [List.isChain_cons_cons]
          exact ⟨⟨hxy, h⟩, ih' (y :: q) List.mem_cons_self⟩
        · exact ih' p (List.mem_cons_of_mem _ hp')
      · simp only [↓reduceIte]
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · simp
        · exact ih' p hp'

theorem cutList_isChain_boundary {α : Type*} (P : α → α → Bool) (L : List α) :
    (cutList P L).IsChain
      (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), P (p.getLast hp) (q.head hq) = true) := by
  induction L with
  | nil => simp [cutList]
  | cons x xs ih =>
    cases xs with
    | nil => simp [cutList]
    | cons y rest =>
      rcases cutList_cons_exists P y rest with ⟨q, qs, hq⟩
      rw [hq] at ih
      simp only [cutList, hq]
      cases h : P x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases qs with
        | nil => simp
        | cons r rs =>
          rw [List.isChain_cons_cons] at ih ⊢
          rcases ih with ⟨⟨hp1, hp2, hp⟩, htail⟩
          refine ⟨⟨List.cons_ne_nil _ _, hp2, ?_⟩, htail⟩
          have hlast : (x :: y :: q).getLast (List.cons_ne_nil _ _) =
              (y :: q).getLast (List.cons_ne_nil _ _) :=
            List.getLast_cons (List.cons_ne_nil _ _)
          simpa [hlast] using hp
      · simp only [↓reduceIte, List.isChain_cons_cons]
        exact ⟨⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, by simpa using h⟩, ih⟩

theorem cutList_flatten_eq {α : Type*} (P : α → α → Bool) (parts : List (List α))
    (hne : ∀ p ∈ parts, p ≠ [])
    (hint : ∀ p ∈ parts, p.IsChain (fun a b => P a b = false))
    (hbnd : parts.IsChain
      (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), P (p.getLast hp) (q.head hq) = true)) :
    cutList P parts.flatten = parts := by
  induction parts with
  | nil => rfl
  | cons p ps ih_ps =>
    have hp_ne : p ≠ [] := hne p List.mem_cons_self
    cases p with
    | nil => exact absurd rfl hp_ne
    | cons x xs =>
      have hint_p : (x :: xs).IsChain (fun a b => P a b = false) := hint _ List.mem_cons_self
      have hps_ne : ∀ r ∈ ps, r ≠ [] := fun r hr => hne r (List.mem_cons_of_mem _ hr)
      have hps_int : ∀ r ∈ ps, r.IsChain (fun a b => P a b = false) :=
        fun r hr => hint r (List.mem_cons_of_mem _ hr)
      have hps_bnd : ps.IsChain
          (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), P (p.getLast hp) (q.head hq) = true) := by
        cases ps with
        | nil => simp
        | cons q qs => exact (List.isChain_cons_cons.mp hbnd).2
      have ih_tail : cutList P ps.flatten = ps := ih_ps hps_ne hps_int hps_bnd
      clear hne hint hp_ne ih_ps hps_int hps_bnd
      induction xs generalizing x with
      | nil =>
        cases ps with
        | nil => rfl
        | cons q qs =>
          have hq_ne : q ≠ [] := hps_ne q List.mem_cons_self
          cases q with
          | nil => exact absurd rfl hq_ne
          | cons y ys =>
            have hPxy : P x y = true := by
              rcases (List.isChain_cons_cons.mp hbnd).1 with ⟨_, _, h⟩
              simpa using h
            have hflat : ([x] :: (y :: ys) :: qs).flatten = x :: y :: (ys ++ qs.flatten) := by
              simp [List.flatten]
            rw [hflat]
            have hcut_tail : cutList P (y :: (ys ++ qs.flatten)) = (y :: ys) :: qs := by
              simpa [List.flatten] using ih_tail
            simp only [cutList, hcut_tail, hPxy, ↓reduceIte]
      | cons y ys ih_xs =>
        rw [List.isChain_cons_cons] at hint_p
        rcases hint_p with ⟨hPxy, hy_int⟩
        have hbnd_y : ((y :: ys) :: ps).IsChain
            (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), P (p.getLast hp) (q.head hq) = true) := by
          cases ps with
          | nil => simp
          | cons q qs =>
            rw [List.isChain_cons_cons] at hbnd ⊢
            rcases hbnd with ⟨⟨hp1, hp2, h⟩, htail⟩
            refine ⟨⟨List.cons_ne_nil _ _, hp2, ?_⟩, htail⟩
            have hlast : (x :: y :: ys).getLast (List.cons_ne_nil _ _) =
                (y :: ys).getLast (List.cons_ne_nil _ _) :=
              List.getLast_cons (List.cons_ne_nil _ _)
            simpa [hlast] using h
        have hstep := ih_xs y hbnd_y hy_int
        have hflat : ((x :: y :: ys) :: ps).flatten = x :: y :: (ys ++ ps.flatten) := by
          simp [List.flatten]
        rw [hflat]
        have hcut_y : cutList P (y :: (ys ++ ps.flatten)) = (y :: ys) :: ps := by
          simpa [List.flatten] using hstep
        simp only [cutList, hcut_y, hPxy, Bool.false_eq_true, ↓reduceIte]

theorem flatten_isChain {α : Type*} {R : α → α → Prop} (parts : List (List α))
    (hne : ∀ p ∈ parts, p ≠ [])
    (hint : ∀ p ∈ parts, p.IsChain R)
    (hbnd : parts.IsChain
      (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), R (p.getLast hp) (q.head hq))) :
    parts.flatten.IsChain R := by
  induction parts with
  | nil => simp
  | cons p ps ih_ps =>
    have hp_ne : p ≠ [] := hne p List.mem_cons_self
    cases p with
    | nil => exact absurd rfl hp_ne
    | cons x xs =>
      have hint_p : (x :: xs).IsChain R := hint _ List.mem_cons_self
      have hps_ne : ∀ r ∈ ps, r ≠ [] := fun r hr => hne r (List.mem_cons_of_mem _ hr)
      have hps_int : ∀ r ∈ ps, r.IsChain R := fun r hr => hint r (List.mem_cons_of_mem _ hr)
      have hps_bnd : ps.IsChain
          (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), R (p.getLast hp) (q.head hq)) := by
        cases ps with
        | nil => simp
        | cons q qs => exact (List.isChain_cons_cons.mp hbnd).2
      have ih_tail : ps.flatten.IsChain R := ih_ps hps_ne hps_int hps_bnd
      clear hne hint hp_ne ih_ps hps_int hps_bnd
      induction xs generalizing x with
      | nil =>
        cases ps with
        | nil => simp
        | cons q qs =>
          have hq_ne : q ≠ [] := hps_ne q List.mem_cons_self
          cases q with
          | nil => exact absurd rfl hq_ne
          | cons y ys =>
            have hRxy : R x y := by
              rcases (List.isChain_cons_cons.mp hbnd).1 with ⟨_, _, h⟩
              simpa using h
            simpa [List.flatten, List.isChain_cons_cons] using ⟨hRxy, ih_tail⟩
      | cons y ys ih_xs =>
        rw [List.isChain_cons_cons] at hint_p
        rcases hint_p with ⟨hRxy, hy_int⟩
        have hbnd_y : ((y :: ys) :: ps).IsChain
            (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), R (p.getLast hp) (q.head hq)) := by
          cases ps with
          | nil => simp
          | cons q qs =>
            rw [List.isChain_cons_cons] at hbnd ⊢
            rcases hbnd with ⟨⟨hp1, hp2, h⟩, htail⟩
            refine ⟨⟨List.cons_ne_nil _ _, hp2, ?_⟩, htail⟩
            have hlast : (x :: y :: ys).getLast (List.cons_ne_nil _ _) =
                (y :: ys).getLast (List.cons_ne_nil _ _) :=
              List.getLast_cons (List.cons_ne_nil _ _)
            simpa [hlast] using h
        have hstep := ih_xs y hbnd_y hy_int
        simpa [List.flatten, List.isChain_cons_cons] using ⟨hRxy, hstep⟩

/-! ### `HamiltonOrdering` ↔ `HamiltonList` ↔ `(ValidForest, ValidGluing)` -/

noncomputable def HamiltonList (n : ℕ) :=
  { L : List (Vertex n) // L.Nodup ∧ (∀ v : Vertex n, v ∈ L) ∧ L.IsChain (Edge n) }

noncomputable instance (n : ℕ) : Fintype (HamiltonList n) := by
  classical
  let allLists : Finset (List (Vertex n)) :=
    (Fintype.piFinset fun (_ : Vertex n) => (Finset.univ : Finset (Vertex n))).image List.ofFn
  refine Fintype.ofInjective
    (fun (L : HamiltonList n) =>
      (⟨L.val, by
        have hlen : L.val.length = 2 * n + 9 := by
          have hfin : L.val.toFinset = Finset.univ := by
            ext v; simp [L.property.2.1 v]
          have hcard := List.toFinset_card_of_nodup L.property.1
          rw [hfin, Finset.card_univ, Fintype.card_fin] at hcard
          exact hcard.symm
        simp only [allLists, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ]
        refine ⟨fun i => L.val.get (i.cast hlen.symm), fun _ => trivial, ?_⟩
        apply List.ext_getElem
        · simp only [List.length_ofFn, hlen]
        · intro i h1 h2
          simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]⟩ :
        { l : List (Vertex n) // l ∈ allLists })) ?_
  intro a b h
  exact Subtype.ext (Subtype.mk.inj h)

theorem hamiltonList_length {n : ℕ} (L : HamiltonList n) : L.val.length = 2 * n + 9 := by
  have hfin : L.val.toFinset = Finset.univ := by
    ext v; simp [L.property.2.1 v]
  have hcard := List.toFinset_card_of_nodup L.property.1
  rw [hfin, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

noncomputable def hamiltonOrderingEquivList (n : ℕ) : HamiltonOrdering n ≃ HamiltonList n where
  toFun p := ⟨vertices p, vertices_nodup p, vertices_complete p, vertices_isChain p⟩
  invFun L :=
    let hlen := hamiltonList_length L
    let f : Vertex n → Vertex n := fun i => L.val.get (i.cast hlen.symm)
    have hinj : Function.Injective f := by
      intro i j hij
      have hcast : i.cast hlen.symm = j.cast hlen.symm :=
        (List.nodup_iff_injective_get.mp L.property.1) hij
      have hval : (i.cast hlen.symm).val = (j.cast hlen.symm).val := congrArg Fin.val hcast
      exact Fin.ext hval
    have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
    have hadj : AdjacentOrdering n f := by
      intro k
      have hk : k.val + 1 < L.val.length := by have := k.isLt; omega
      have hch := List.isChain_iff_getElem.mp L.property.2.2 k.val hk
      exact (edge_symm n _ _).mpr hch
    ⟨f, hbij, hadj⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    simp only [vertices, List.get_eq_getElem, List.getElem_ofFn]
    congr 1
  right_inv L := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp only [vertices, List.length_ofFn, hamiltonList_length L]
    · intro i h1 h2
      simp only [vertices, List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]

/-- A valid `K_{U, V_R}` gluing of a full `EdgeNoK`-forest `F` on `Vertex n`. -/
noncomputable def ValidGluing (n : ℕ) (F : ValidForest (EdgeNoK n) (endType n) Finset.univ) :=
  { parts : List (List (Vertex n)) //
    parts.Nodup ∧
    (∀ p, p ∈ parts ↔ p ∈ F.paths) ∧
    parts.IsChain
      (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), IsKUVEdge n (p.getLast hp) (q.head hq)) }

noncomputable instance (n : ℕ) (F : ValidForest (EdgeNoK n) (endType n) Finset.univ) :
    Fintype (ValidGluing n F) := by
  classical
  let allOrderings : Finset (List (List (Vertex n))) :=
    (Fintype.piFinset fun (_ : Fin F.paths.card) => F.paths).image List.ofFn
  refine Fintype.ofInjective
    (fun (g : ValidGluing n F) =>
      (⟨g.val, by
        have hlen : g.val.length = F.paths.card := by
          have hfin : g.val.toFinset = F.paths := by
            ext p; simp [g.property.2.1 p]
          have hcard := List.toFinset_card_of_nodup g.property.1
          rw [hfin] at hcard
          exact hcard.symm
        simp only [allOrderings, Finset.mem_image, Fintype.mem_piFinset]
        refine ⟨fun i => g.val.get (i.cast hlen.symm), fun i => (g.property.2.1 _).mp (List.get_mem _ _), ?_⟩
        apply List.ext_getElem
        · simp only [List.length_ofFn, hlen]
        · intro i h1 h2
          simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]⟩ :
        { l : List (List (Vertex n)) // l ∈ allOrderings })) ?_
  intro a b h
  exact Subtype.ext (Subtype.mk.inj h)

theorem edgeNoK_vMin_endpoint (n : ℕ) (hn : 6 ≤ n) {p : List (Vertex n)}
    (hnd : p.Nodup) (hch : p.IsChain (EdgeNoK n)) (hmem : vMin n ∈ p) :
    ∃ (hp : p ≠ []), p.head hp = vMin n ∨ p.getLast hp = vMin n := by
  have hp : p ≠ [] := List.ne_nil_of_mem hmem
  refine ⟨hp, ?_⟩
  rcases List.getElem_of_mem hmem with ⟨j, hj, hget⟩
  by_cases hj0 : j = 0
  · left
    rw [List.head_eq_getElem_zero]
    simpa [hj0] using hget
  · by_cases hjl : j + 1 = p.length
    · right
      rw [List.getLast_eq_getElem]
      have hsub : p.length - 1 = j := by omega
      simpa [hsub] using hget
    · exfalso
      have hprev : EdgeNoK n p[j - 1] p[j] := by
        have h := List.isChain_iff_getElem.mp hch (j - 1) (by omega)
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using h
      have hnext : EdgeNoK n p[j] p[j + 1] := List.isChain_iff_getElem.mp hch j (by omega)
      rw [hget] at hprev hnext
      have heq1 := edgeNoK_vMin_unique n hn hprev
      have heq2 := edgeNoK_vMin_unique_right n hn hnext
      have heq : p.get ⟨j - 1, by omega⟩ = p.get ⟨j + 1, by omega⟩ := by
        simpa [List.get_eq_getElem] using heq1.trans heq2.symm
      have hidx := (List.nodup_iff_injective_get.mp hnd) heq
      have hval := congrArg Fin.val hidx
      simp only at hval
      omega

theorem sigma_validGluing_ext {n : ℕ}
    {x y : Σ F : ValidForest (EdgeNoK n) (endType n) Finset.univ, ValidGluing n F}
    (h1 : x.1.paths = y.1.paths) (h2 : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨F₁, g₁⟩
  rcases y with ⟨F₂, g₂⟩
  cases ValidForest.ext h1
  congr 1
  exact Subtype.ext h2

/-- Bijection 1: `HamiltonList n ≃ Σ F, ValidGluing n F` for all `n ≥ 6`. -/
noncomputable def hamiltonListEquivForestGluing (n : ℕ) (hn : 6 ≤ n) :
    HamiltonList n ≃
      Σ F : ValidForest (EdgeNoK n) (endType n) Finset.univ, ValidGluing n F where
  toFun L :=
    let P : Vertex n → Vertex n → Bool := fun u v => decide (IsKUVEdge n u v)
    let parts := cutList P L.val
    have hflat : parts.flatten = L.val := cutList_flatten P L.val
    have hne : ∀ p ∈ parts, p ≠ [] := cutList_mem_ne_nil P L.val
    have hnd_all := List.nodup_flatten.mp (hflat ▸ L.property.1)
    have hparts_nd : parts.Nodup := by
      refine List.Pairwise.imp_of_mem ?_ hnd_all.2
      intro p q hp _ hdisj heq
      subst heq
      rcases List.exists_mem_of_ne_nil p (hne p hp) with ⟨x, hx⟩
      exact hdisj hx hx
    have hint : ∀ p ∈ parts, p.IsChain (EdgeNoK n) := by
      intro p hp
      have h := cutList_isChain_internal P L.property.2.2 p hp
      exact h.imp (fun {a b} ⟨he, hf⟩ => ⟨he, by simpa [P] using hf⟩)
    have hbnd : parts.IsChain
        (fun p q => ∃ (hp : p ≠ []) (hq : q ≠ []), IsKUVEdge n (p.getLast hp) (q.head hq)) := by
      have h := cutList_isChain_boundary P L.val
      exact h.imp (fun {p q} ⟨hp, hq, ht⟩ => ⟨hp, hq, by simpa [P] using ht⟩)
    have hdisj_sym : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → List.Disjoint p q := by
      intro p hp q hq hne_pq
      rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hq with ⟨j, hj, rfl⟩
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact List.pairwise_iff_getElem.mp hnd_all.2 i j hi hj hlt
      · subst heq; exact absurd rfl hne_pq
      · exact (List.pairwise_iff_getElem.mp hnd_all.2 j i hj hi hgt).symm
    have hhead_nondead : ∀ i (hi : i < parts.length), 0 < i →
        pathHeadType (endType n) parts[i] ≠ .dead := by
      intro i hi hpos
      have h := List.isChain_iff_getElem.mp hbnd (i - 1) (by omega)
      simp only [Nat.sub_add_cancel hpos] at h
      rcases h with ⟨_, hq, hkuv⟩
      rw [isKUVEdge_iff_compat] at hkuv
      rw [pathHeadType_eq_head (endType n) hq]
      rcases hkuv with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (rw [h2]; intro hc; cases hc)
    have htail_nondead : ∀ i (hi : i < parts.length), i + 1 < parts.length →
        pathTailType (endType n) parts[i] ≠ .dead := by
      intro i hi hlt
      have h := List.isChain_iff_getElem.mp hbnd i hlt
      rcases h with ⟨hp, _, hkuv⟩
      rw [isKUVEdge_iff_compat] at hkuv
      rw [pathTailType_eq_getLast (endType n) hp]
      rcases hkuv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [h1]; intro hc; cases hc)
    let F : ValidForest (EdgeNoK n) (endType n) Finset.univ :=
      { paths := parts.toFinset
        nonempty := fun p hp => hne p (List.mem_toFinset.mp hp)
        nodup := fun p hp => hnd_all.1 p (List.mem_toFinset.mp hp)
        chain := fun p hp => hint p (List.mem_toFinset.mp hp)
        disjoint := fun p hp q hq hne_pq =>
          hdisj_sym p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq) hne_pq
        cover := by
          intro v
          simp only [Finset.mem_univ, iff_true]
          have hv : v ∈ parts.flatten := hflat ▸ L.property.2.1 v
          rcases List.mem_flatten.mp hv with ⟨p, hp, hvp⟩
          exact ⟨p, List.mem_toFinset.mpr hp, hvp⟩
        no_dead_dead := by
          intro p hp ⟨hh, ht⟩
          have hp' := List.mem_toFinset.mp hp
          rcases List.getElem_of_mem hp' with ⟨i, hi, rfl⟩
          by_cases hi0 : 0 < i
          · exact hhead_nondead i hi hi0 hh
          · by_cases hil : i + 1 < parts.length
            · exact htail_nondead i hi hil ht
            · have hi0' : i = 0 := by omega
              subst hi0'
              have hlen1 : parts.length = 1 := by omega
              have hparts_eq : parts = [parts[0]] := by
                apply List.ext_getElem
                · simp [hlen1]
                · intro k hk1 hk2
                  have hk0 : k = 0 := by omega
                  subst hk0; rfl
              have hflat_eq : parts[0] = L.val := by
                have h := hflat
                rw [hparts_eq] at h
                simpa using h
              have hvmin : vMin n ∈ parts[0] := hflat_eq ▸ L.property.2.1 (vMin n)
              rcases edgeNoK_vMin_endpoint n hn (hnd_all.1 _ hp')
                  (hint _ hp') hvmin with ⟨hne0, hhead | hlast⟩
              · rw [pathHeadType_eq_head (endType n) hne0, hhead, endType_vMin] at hh
                cases hh
              · rw [pathTailType_eq_getLast (endType n) hne0, hlast, endType_vMin] at ht
                cases ht
        dead_head_le_one := by
          rw [Finset.card_le_one]
          intro p hp q hq
          simp only [Finset.mem_filter, List.mem_toFinset] at hp hq
          rcases List.getElem_of_mem hp.1 with ⟨i, hi, rfl⟩
          rcases List.getElem_of_mem hq.1 with ⟨j, hj, rfl⟩
          have hi0 : i = 0 := by
            by_contra h
            exact hhead_nondead i hi (Nat.pos_of_ne_zero h) hp.2
          have hj0 : j = 0 := by
            by_contra h
            exact hhead_nondead j hj (Nat.pos_of_ne_zero h) hq.2
          subst hi0; subst hj0; rfl
        dead_tail_le_one := by
          rw [Finset.card_le_one]
          intro p hp q hq
          simp only [Finset.mem_filter, List.mem_toFinset] at hp hq
          rcases List.getElem_of_mem hp.1 with ⟨i, hi, rfl⟩
          rcases List.getElem_of_mem hq.1 with ⟨j, hj, rfl⟩
          have hil : i + 1 = parts.length := by
            by_contra h
            exact htail_nondead i hi (by omega) hp.2
          have hjl : j + 1 = parts.length := by
            by_contra h
            exact htail_nondead j hj (by omega) hq.2
          have hij : i = j := by omega
          subst hij; rfl }
    ⟨F, ⟨parts, hparts_nd, fun p => List.mem_toFinset.symm, hbnd⟩⟩
  invFun := fun ⟨F, g⟩ =>
    let parts := g.val
    have hmem_F : ∀ p ∈ parts, p ∈ F.paths := fun p hp => (g.property.2.1 p).mp hp
    have hnd_flat : parts.flatten.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨fun p hp => F.nodup p (hmem_F p hp), ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt
      have hne : parts[i] ≠ parts[j] := fun heq => by
        have hget : parts.get ⟨i, hi⟩ = parts.get ⟨j, hj⟩ := by
          simpa [List.get_eq_getElem] using heq
        have hfin := (List.nodup_iff_injective_get.mp g.property.1) hget
        have hval := congrArg Fin.val hfin
        simp only at hval
        omega
      exact F.disjoint _ (hmem_F _ (List.getElem_mem hi)) _ (hmem_F _ (List.getElem_mem hj)) hne
    have hcov : ∀ v : Vertex n, v ∈ parts.flatten := by
      intro v
      rcases (F.cover v).mpr (Finset.mem_univ v) with ⟨p, hp, hvp⟩
      exact List.mem_flatten.mpr ⟨p, (g.property.2.1 p).mpr hp, hvp⟩
    have hch : parts.flatten.IsChain (Edge n) := by
      refine flatten_isChain parts
        (fun p hp => F.nonempty p (hmem_F p hp))
        (fun p hp => (F.chain p (hmem_F p hp)).imp (fun {a b} h => h.1))
        (g.property.2.2.imp (fun {p q} ⟨hp, hq, h⟩ => ⟨hp, hq, isKUVEdge_imp_edge n h⟩))
    ⟨parts.flatten, hnd_flat, hcov, hch⟩
  left_inv L := by
    apply Subtype.ext
    exact cutList_flatten (fun u v => decide (IsKUVEdge n u v)) L.val
  right_inv := fun ⟨F, g⟩ => by
    let P : Vertex n → Vertex n → Bool := fun u v => decide (IsKUVEdge n u v)
    have hmem_F : ∀ p ∈ g.val, p ∈ F.paths := fun p hp => (g.property.2.1 p).mp hp
    have hcut : cutList P g.val.flatten = g.val := by
      refine cutList_flatten_eq P g.val
        (fun p hp => F.nonempty p (hmem_F p hp))
        (fun p hp => (F.chain p (hmem_F p hp)).imp (fun {a b} h => by simp [P, h.2]))
        (g.property.2.2.imp (fun {p q} ⟨hp, hq, h⟩ => ⟨hp, hq, by simp [P, h]⟩))
    have hF : (cutList P g.val.flatten).toFinset = F.paths := by
      rw [hcut]
      ext p; simp [g.property.2.1 p]
    exact sigma_validGluing_ext hF hcut

/-- Bijection 1 combined with `hamiltonOrderingEquivList`. -/
noncomputable def hamiltonOrderingEquivForestGluing (n : ℕ) (hn : 6 ≤ n) :
    HamiltonOrdering n ≃
      Σ F : ValidForest (EdgeNoK n) (endType n) Finset.univ, ValidGluing n F :=
  (hamiltonOrderingEquivList n).trans (hamiltonListEquivForestGluing n hn)

/-! ### Abstract Component Ordering Equivalence (for `EulerClosure.lean` Compatibility) -/

/-- Abstract valid linear ordering of labeled components `ht : ι → EndType × EndType`
using `KUVCompat` between consecutive `(tail i, head j)`. -/
noncomputable def ValidCompOrdering {ι : Type*} (ht : ι → EndType × EndType) :=
  { L : List ι // L.Nodup ∧ (∀ i, i ∈ L) ∧ L.IsChain (fun i j => KUVCompat (ht i).2 (ht j).1) }

/-- Permutation formulation of `ValidCompOrdering` on `Fin k`. -/
noncomputable def ValidCompPerm {k : ℕ} (ht : Fin k → EndType × EndType) :=
  { σ : Equiv.Perm (Fin k) //
    ∀ j : ℕ, (hj : j + 1 < k) → KUVCompat (ht (σ ⟨j, by omega⟩)).2 (ht (σ ⟨j + 1, hj⟩)).1 }

noncomputable instance {ι : Type*} [Fintype ι] [DecidableEq ι] (ht : ι → EndType × EndType) :
    Fintype (ValidCompOrdering ht) := by
  classical
  let allLists : Finset (List ι) :=
    (Fintype.piFinset fun (_ : Fin (Fintype.card ι)) => (Finset.univ : Finset ι)).image List.ofFn
  refine Fintype.ofInjective
    (fun (L : ValidCompOrdering ht) =>
      (⟨L.val, by
        have hlen : L.val.length = Fintype.card ι := by
          have hfin : L.val.toFinset = Finset.univ := by ext x; simp [L.property.2.1 x]
          rw [← Finset.card_univ, ← hfin, List.toFinset_card_of_nodup L.property.1]
        simp only [allLists, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ]
        refine ⟨fun i => L.val.get (i.cast hlen.symm), fun _ => trivial, ?_⟩
        apply List.ext_getElem
        · simp only [List.length_ofFn, hlen]
        · intro i h1 h2
          simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]⟩ :
        { l : List ι // l ∈ allLists })) ?_
  intro a b h
  exact Subtype.ext (Subtype.mk.inj h)

noncomputable instance {k : ℕ} (ht : Fin k → EndType × EndType) :
    Fintype (ValidCompPerm ht) := by
  classical
  unfold ValidCompPerm
  infer_instance

noncomputable def validCompOrderingEquivPerm {k : ℕ} (ht : Fin k → EndType × EndType) :
    ValidCompOrdering ht ≃ ValidCompPerm ht where
  toFun L :=
    have hlen : L.val.length = k := by
      have hfin : L.val.toFinset = Finset.univ := by ext x; simp [L.property.2.1 x]
      have hc := List.toFinset_card_of_nodup L.property.1
      rw [hfin, Finset.card_univ, Fintype.card_fin] at hc
      exact hc.symm
    let f : Fin k → Fin k := fun i => L.val.get (i.cast hlen.symm)
    have hinj : Function.Injective f := by
      intro i j hij
      have hcast : i.cast hlen.symm = j.cast hlen.symm :=
        (List.nodup_iff_injective_get.mp L.property.1) hij
      have hval : (i.cast hlen.symm).val = (j.cast hlen.symm).val := congrArg Fin.val hcast
      exact Fin.ext hval
    let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    ⟨σ, fun j hj => by
      have h := List.isChain_iff_getElem.mp L.property.2.2 j (by omega)
      exact h⟩
  invFun σ :=
    ⟨List.ofFn σ.val, List.nodup_ofFn.mpr σ.val.injective,
      fun i => List.mem_ofFn.mpr (σ.val.surjective i),
      List.isChain_ofFn.mpr (fun i hi => σ.property i hi)⟩
  left_inv L := by
    apply Subtype.ext
    have hlen : L.val.length = k := by
      have hfin : L.val.toFinset = Finset.univ := by ext x; simp [L.property.2.1 x]
      have hc := List.toFinset_card_of_nodup L.property.1
      rw [hfin, Finset.card_univ, Fintype.card_fin] at hc
      exact hc.symm
    apply List.ext_getElem
    · simp only [List.length_ofFn, hlen]
    · intro i h1 h2
      simp only [List.getElem_ofFn, Equiv.ofBijective_apply, List.get_eq_getElem, Fin.val_cast]
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp only [Equiv.ofBijective_apply, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast, Fin.eta]

noncomputable def forestHT {V : Type*} [DecidableEq V] {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) : F.paths → EndType × EndType :=
  fun p => (pathHeadType ty p.val, pathTailType ty p.val)

theorem list_map_pmap_subtype {α : Type*} {p : α → Prop} (L : List α)
    (h : ∀ x ∈ L, p x) : (L.pmap Subtype.mk h).map Subtype.val = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.pmap, List.map_cons]
    congr 1
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- `ValidGluing n F` is equivalent to `ValidCompOrdering (forestHT F)`. -/
noncomputable def validGluingEquivCompOrdering (n : ℕ)
    (F : ValidForest (EdgeNoK n) (endType n) Finset.univ) :
    ValidGluing n F ≃ ValidCompOrdering (forestHT F) where
  toFun g :=
    let L : List F.paths := g.val.pmap Subtype.mk (fun p hp => (g.property.2.1 p).mp hp)
    have hmap : L.map Subtype.val = g.val := list_map_pmap_subtype _ _
    have hnd : L.Nodup := List.Nodup.of_map Subtype.val (hmap.symm ▸ g.property.1)
    have hmem : ∀ i : F.paths, i ∈ L := by
      intro i
      have h : i.val ∈ g.val := (g.property.2.1 i.val).mpr i.property
      rw [← hmap] at h
      rcases List.mem_map.mp h with ⟨j, hj, hij⟩
      exact Subtype.ext hij ▸ hj
    have hch : L.IsChain (fun i j => KUVCompat (forestHT F i).2 (forestHT F j).1) := by
      rw [List.isChain_iff_getElem]
      intro idx hidx
      have hidx' : idx + 1 < g.val.length := by simpa [L] using hidx
      have hg := List.isChain_iff_getElem.mp g.property.2.2 idx hidx'
      rcases hg with ⟨hp, hq, hkuv⟩
      rw [isKUVEdge_iff_compat] at hkuv
      simp only [forestHT, L, List.getElem_pmap]
      rw [pathTailType_eq_getLast (endType n) hp, pathHeadType_eq_head (endType n) hq]
      exact hkuv
    ⟨L, hnd, hmem, hch⟩
  invFun L :=
    ⟨L.val.map Subtype.val, L.property.1.map Subtype.val_injective,
      fun p => by
        simp only [List.mem_map]
        constructor
        · rintro ⟨q, _, rfl⟩; exact q.property
        · intro hp; exact ⟨⟨p, hp⟩, L.property.2.1 ⟨p, hp⟩, rfl⟩,
      by
        rw [List.isChain_iff_getElem]
        intro idx hidx
        have hidx' : idx + 1 < L.val.length := by simpa using hidx
        have hl := List.isChain_iff_getElem.mp L.property.2.2 idx hidx'
        simp only [List.getElem_map]
        have hp := F.nonempty _ (L.val[idx]).property
        have hq := F.nonempty _ (L.val[idx + 1]).property
        refine ⟨hp, hq, ?_⟩
        rw [isKUVEdge_iff_compat, ← pathTailType_eq_getLast (endType n) hp,
            ← pathHeadType_eq_head (endType n) hq]
        exact hl⟩
  left_inv g := by
    apply Subtype.ext
    exact list_map_pmap_subtype _ _
  right_inv L := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      apply Subtype.ext
      simp

/-! ## Bijection 2: Bulk `(u_t, v_t)` Single-Step Transfer -/

/-! ### List Splitting and Chain Helpers -/

noncomputable def splitAtElem {V : Type*} [DecidableEq V] (v : V) : List V → List V × List V
  | [] => ([], [])
  | x :: xs =>
    if x = v then ([], xs)
    else
      let res := splitAtElem v xs
      (x :: res.1, res.2)

theorem splitAtElem_spec {V : Type*} [DecidableEq V] (v : V) :
    ∀ p : List V, v ∈ p → p = (splitAtElem v p).1 ++ v :: (splitAtElem v p).2
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [splitAtElem]
    by_cases hxv : x = v
    · subst hxv; simp
    · simp only [hxv, ↓reduceIte, List.cons_append]
      have hmem : v ∈ xs := by
        rcases List.mem_cons.mp h with rfl | hxs
        · exact absurd rfl hxv
        · exact hxs
      congr 1
      exact splitAtElem_spec v xs hmem

theorem splitAtElem_not_mem_left {V : Type*} [DecidableEq V] (v : V) :
    ∀ p : List V, v ∉ (splitAtElem v p).1
  | [] => by simp [splitAtElem]
  | x :: xs => by
    simp only [splitAtElem]
    by_cases hxv : x = v
    · simp [hxv]
    · simp only [hxv, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hxv, splitAtElem_not_mem_left v xs⟩

theorem splitAtElem_not_mem_right {V : Type*} [DecidableEq V] (v : V) {p : List V}
    (hnd : p.Nodup) (hmem : v ∈ p) : v ∉ (splitAtElem v p).2 := by
  have hsp := splitAtElem_spec v p hmem
  rw [hsp, List.nodup_append] at hnd
  exact (List.nodup_cons.mp hnd.2.1).1

theorem splitAtElem_append {V : Type*} [DecidableEq V] (v : V) :
    ∀ (pre suf : List V), v ∉ pre → splitAtElem v (pre ++ v :: suf) = (pre, suf)
  | [], suf, _ => by simp [splitAtElem]
  | x :: xs, suf, hnot => by
    have hxv : x ≠ v := fun h => hnot (h ▸ List.mem_cons_self)
    have hxs : v ∉ xs := fun h => hnot (List.mem_cons_of_mem x h)
    simp only [List.cons_append, splitAtElem, hxv, ↓reduceIte]
    rw [splitAtElem_append v xs suf hxs]

theorem isChain_append_cons_iff {V : Type*} {E : V → V → Prop} :
    ∀ (pre suf : List V) (v : V),
      (pre ++ v :: suf).IsChain E ↔
        pre.IsChain E ∧ suf.IsChain E ∧
        (∀ h : pre ≠ [], E (pre.getLast h) v) ∧
        (∀ h : suf ≠ [], E v (suf.head h))
  | [], suf, v => by
    cases suf with
    | nil => simp
    | cons y ys =>
      simp only [List.nil_append, List.isChain_cons_cons, List.isChain_nil, true_and,
        ne_eq, not_true_eq_false, IsEmpty.forall_iff, List.head_cons]
      tauto
  | [x], suf, v => by
    simp only [List.singleton_append, List.isChain_cons_cons, List.isChain_singleton, true_and,
      ne_eq, List.cons_ne_self, not_false_eq_true, List.getLast_singleton, forall_const]
    have h0 := isChain_append_cons_iff (E := E) [] suf v
    simp only [List.nil_append, List.isChain_nil, true_and, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff] at h0
    rw [h0]
    tauto
  | x :: y :: ys, suf, v => by
    have ih := isChain_append_cons_iff (E := E) (y :: ys) suf v
    have hlast : (x :: y :: ys).getLast (List.cons_ne_nil _ _) =
        (y :: ys).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil _ _)
    simp only [List.cons_append, List.isChain_cons_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro ⟨hxy, hy, hsuf, hpre, hsufh⟩
      refine ⟨⟨hxy, hy⟩, hsuf, ?_, hsufh⟩
      intro _
      rw [hlast]
      exact hpre (List.cons_ne_nil _ _)
    · rintro ⟨⟨hxy, hy⟩, hsuf, hpre, hsufh⟩
      refine ⟨hxy, hy, hsuf, ?_, hsufh⟩
      intro _
      rw [← hlast]
      exact hpre (List.cons_ne_nil _ _)

/-! ### `Finset.filter` Cardinality Updates -/

theorem card_filter_insert_of_not_mem {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α) (ha : a ∉ s) (P : α → Prop) [DecidablePred P] :
    ((insert a s).filter P).card = (s.filter P).card + if P a then 1 else 0 := by
  by_cases hP : P a
  · rw [Finset.filter_insert]
    simp only [hP, ↓reduceIte]
    rw [Finset.card_insert_of_notMem]
    simp [ha]
  · rw [Finset.filter_insert]
    simp only [hP, ↓reduceIte, Nat.add_zero]

theorem card_filter_erase_add {α : Type*} [DecidableEq α]
    (s : Finset α) (a : α) (ha : a ∈ s) (P : α → Prop) [DecidablePred P] :
    ((s.erase a).filter P).card + (if P a then 1 else 0) = (s.filter P).card := by
  have h := card_filter_insert_of_not_mem (s.erase a) a (Finset.notMem_erase a s) P
  rw [Finset.insert_erase ha] at h
  exact h.symm

theorem card_filter_replace_one {α : Type*} [DecidableEq α]
    (s : Finset α) {c p : α} (hc : c ∈ s) (hp : p ∉ s.erase c)
    (P : α → Prop) [DecidablePred P] :
    ((insert p (s.erase c)).filter P).card + (if P c then 1 else 0) =
      (s.filter P).card + (if P p then 1 else 0) := by
  rw [card_filter_insert_of_not_mem (s.erase c) p hp P]
  have he := card_filter_erase_add s c hc P
  omega

theorem card_filter_replace_two {α : Type*} [DecidableEq α]
    (s : Finset α) {c1 c2 p : α} (hc1 : c1 ∈ s) (hc2 : c2 ∈ s) (hne : c1 ≠ c2)
    (hp : p ∉ (s.erase c1).erase c2) (P : α → Prop) [DecidablePred P] :
    ((insert p ((s.erase c1).erase c2)).filter P).card +
        (if P c1 then 1 else 0) + (if P c2 then 1 else 0) =
      (s.filter P).card + (if P p then 1 else 0) := by
  rw [card_filter_insert_of_not_mem ((s.erase c1).erase c2) p hp P]
  have hc2' : c2 ∈ s.erase c1 := Finset.mem_erase.mpr ⟨hne.symm, hc2⟩
  have he2 := card_filter_erase_add (s.erase c1) c2 hc2' P
  have he1 := card_filter_erase_add s c1 hc1 P
  omega

/-! ### Step 2A: Inserting an Isolated `.u`-Vertex (`u_t`) -/

noncomputable def addU (s : State8) : State8 :=
  ⟨s.uu + 1, s.uv, s.vu, s.vv, s.su, s.ut, s.sv, s.vt⟩

theorem singleton_mem_of_isolated {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (u : V) (hE_left : ∀ x ∈ S, ¬ E x u) (hE_right : ∀ x ∈ S, ¬ E u x)
    (F' : ValidForest E ty (insert u S)) : [u] ∈ F'.paths := by
  rcases (F'.cover u).mpr (Finset.mem_insert_self u S) with ⟨p, hp, hup⟩
  set pre := (splitAtElem u p).1 with hpre_def
  set suf := (splitAtElem u p).2 with hsuf_def
  have hsp : p = pre ++ u :: suf := splitAtElem_spec u p hup
  have hnl : u ∉ pre := splitAtElem_not_mem_left u p
  have hnr : u ∉ suf := splitAtElem_not_mem_right u (F'.nodup p hp) hup
  have hch := F'.chain p hp
  rw [hsp, isChain_append_cons_iff] at hch
  have hpre_nil : pre = [] := by
    by_contra hne
    have hmem_p : pre.getLast hne ∈ p := by
      rw [hsp]; exact List.mem_append_left _ (List.getLast_mem hne)
    have hne_u : pre.getLast hne ≠ u := fun h => hnl (h ▸ List.getLast_mem hne)
    have hlast_mem : pre.getLast hne ∈ S :=
      (Finset.mem_insert.mp (F'.mem_S_of_mem_path hp hmem_p)).resolve_left hne_u
    exact hE_left _ hlast_mem (hch.2.2.1 hne)
  have hsuf_nil : suf = [] := by
    by_contra hne
    have hmem_p : suf.head hne ∈ p := by
      rw [hsp]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem hne))
    have hne_u : suf.head hne ≠ u := fun h => hnr (h ▸ List.head_mem hne)
    have hhead_mem : suf.head hne ∈ S :=
      (Finset.mem_insert.mp (F'.mem_S_of_mem_path hp hmem_p)).resolve_left hne_u
    exact hE_right _ hhead_mem (hch.2.2.2 hne)
  have hp_eq : p = [u] := by simpa [hpre_nil, hsuf_nil] using hsp
  exact hp_eq ▸ hp

/-- Adding a new `.u`-vertex `u ∉ S` with zero `E`-edges to `S` simply inserts `[u]`. -/
noncomputable def insertIsolatedEquiv {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (u : V) (hu : u ∉ S) (hty : ty u = .u)
    (hE_left : ∀ x ∈ S, ¬ E x u) (hE_right : ∀ x ∈ S, ¬ E u x) :
    ValidForest E ty S ≃ ValidForest E ty (insert u S) where
  toFun F :=
    have hu_not_in : ∀ p ∈ F.paths, u ∉ p := fun p hp hup => hu (F.mem_S_of_mem_path hp hup)
    have hnotmem : [u] ∉ F.paths := fun hm => hu_not_in [u] hm (List.mem_singleton_self u)
    { paths := insert [u] F.paths
      nonempty := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact List.cons_ne_nil _ _
        · exact F.nonempty p hp'
      nodup := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact List.nodup_singleton u
        · exact F.nodup p hp'
      chain := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · simp
        · exact F.chain p hp'
      disjoint := by
        intro p hp q hq hne x hxp hxq
        rcases Finset.mem_insert.mp hp with rfl | hp' <;>
          rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact hne rfl
        · rw [List.mem_singleton] at hxp; subst hxp; exact hu_not_in q hq' hxq
        · rw [List.mem_singleton] at hxq; subst hxq; exact hu_not_in p hp' hxp
        · exact F.disjoint p hp' q hq' hne hxp hxq
      cover := by
        intro v
        simp only [Finset.mem_insert]
        constructor
        · rintro ⟨p, rfl | hp', hvp⟩
          · left; exact List.mem_singleton.mp hvp
          · right; exact (F.cover v).mp ⟨p, hp', hvp⟩
        · rintro (hvu | hvS)
          · subst hvu; exact ⟨[v], Or.inl rfl, List.mem_singleton_self v⟩
          · rcases (F.cover v).mpr hvS with ⟨p, hp', hvp⟩
            exact ⟨p, Or.inr hp', hvp⟩
      no_dead_dead := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · simp [hty]
        · exact F.no_dead_dead p hp'
      dead_head_le_one := by
        rw [card_filter_insert_of_not_mem F.paths [u] hnotmem]
        simp only [pathHeadType_cons, hty, reduceCtorEq, ↓reduceIte, Nat.add_zero]
        exact F.dead_head_le_one
      dead_tail_le_one := by
        rw [card_filter_insert_of_not_mem F.paths [u] hnotmem]
        simp only [pathTailType_singleton, hty, reduceCtorEq, ↓reduceIte, Nat.add_zero]
        exact F.dead_tail_le_one }
  invFun F' :=
    have hu_singleton : [u] ∈ F'.paths := singleton_mem_of_isolated u hE_left hE_right F'
    { paths := F'.paths.erase [u]
      nonempty := fun p hp => F'.nonempty p (Finset.mem_of_mem_erase hp)
      nodup := fun p hp => F'.nodup p (Finset.mem_of_mem_erase hp)
      chain := fun p hp => F'.chain p (Finset.mem_of_mem_erase hp)
      disjoint := fun p hp q hq hne =>
        F'.disjoint p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hne
      cover := by
        intro v
        constructor
        · rintro ⟨p, hp, hvp⟩
          have hne_u : v ≠ u := by
            intro hvu
            subst hvu
            exact (Finset.mem_erase.mp hp).1
              (F'.eq_of_mem_mem (Finset.mem_of_mem_erase hp) hu_singleton hvp
                (List.mem_singleton_self v))
          exact (Finset.mem_insert.mp (F'.mem_S_of_mem_path (Finset.mem_of_mem_erase hp) hvp)).resolve_left hne_u
        · intro hvS
          have hne_u : v ≠ u := fun h => hu (h ▸ hvS)
          rcases (F'.cover v).mpr (Finset.mem_insert_of_mem hvS) with ⟨p, hp, hvp⟩
          have hp_ne : p ≠ [u] := fun h => hne_u (List.mem_singleton.mp (h ▸ hvp))
          exact ⟨p, Finset.mem_erase.mpr ⟨hp_ne, hp⟩, hvp⟩
      no_dead_dead := fun p hp => F'.no_dead_dead p (Finset.mem_of_mem_erase hp)
      dead_head_le_one := by
        have h := card_filter_erase_add F'.paths [u] hu_singleton (fun p => pathHeadType ty p = .dead)
        have hle := F'.dead_head_le_one
        omega
      dead_tail_le_one := by
        have h := card_filter_erase_add F'.paths [u] hu_singleton (fun p => pathTailType ty p = .dead)
        have hle := F'.dead_tail_le_one
        omega }
  left_inv F := by
    apply ValidForest.ext
    have hnotmem : [u] ∉ F.paths := fun hm => hu (F.mem_S_of_mem_path hm (List.mem_singleton_self u))
    exact Finset.erase_insert hnotmem
  right_inv F' := by
    apply ValidForest.ext
    exact Finset.insert_erase (singleton_mem_of_isolated u hE_left hE_right F')

theorem insertIsolatedEquiv_sig {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (u : V) (hu : u ∉ S) (hty : ty u = .u)
    (hE_left : ∀ x ∈ S, ¬ E x u) (hE_right : ∀ x ∈ S, ¬ E u x)
    (F : ValidForest E ty S) :
    (insertIsolatedEquiv u hu hty hE_left hE_right F).sig = addU F.sig := by
  have hnotmem : [u] ∉ F.paths := fun hm => hu (F.mem_S_of_mem_path hm (List.mem_singleton_self u))
  have hcard : ∀ a b : EndType,
      (pathsOfType ty (insert [u] F.paths) a b).card =
      (pathsOfType ty F.paths a b).card + if (.u = a ∧ .u = b) then 1 else 0 := by
    intro a b
    unfold pathsOfType
    rw [card_filter_insert_of_not_mem F.paths [u] hnotmem]
    simp [hty]
  apply State8.ext <;>
    (show (pathsOfType ty (insert [u] F.paths) _ _).card = _; rw [hcard]; simp [addU, ValidForest.sig, forestSig])

/-! ### Step 2B: Inserting a `.dead`-Vertex (`v_t`) Connecting Exactly to `.u`-Endpoints -/

noncomputable def appendChoices {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) : Finset (List V) :=
  if F.sig.ut + F.sig.vt = 0 then
    pathsOfType ty F.paths .u .u ∪ pathsOfType ty F.paths .v .u
  else ∅

noncomputable def prependChoices {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) : Finset (List V) :=
  if F.sig.su + F.sig.sv = 0 then
    pathsOfType ty F.paths .u .u ∪ pathsOfType ty F.paths .u .v
  else ∅

noncomputable def mergeChoices {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) : Finset (List V × List V) :=
  (pathsOfType ty F.paths .u .u).offDiag ∪
  (pathsOfType ty F.paths .u .u ×ˢ pathsOfType ty F.paths .u .v) ∪
  (pathsOfType ty F.paths .u .u ×ˢ pathsOfType ty F.paths .u .dead) ∪
  (pathsOfType ty F.paths .v .u ×ˢ pathsOfType ty F.paths .u .u) ∪
  (pathsOfType ty F.paths .dead .u ×ˢ pathsOfType ty F.paths .u .u) ∪
  (pathsOfType ty F.paths .v .u ×ˢ pathsOfType ty F.paths .u .v) ∪
  (pathsOfType ty F.paths .v .u ×ˢ pathsOfType ty F.paths .u .dead) ∪
  (pathsOfType ty F.paths .dead .u ×ˢ pathsOfType ty F.paths .u .v)

abbrev VChoice {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) :=
  { c // c ∈ appendChoices F } ⊕
  { c // c ∈ prependChoices F } ⊕
  { p // p ∈ mergeChoices F }

noncomputable def vChoiceRaw {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    {F : ValidForest E ty S} : VChoice F → List V ⊕ List V ⊕ (List V × List V)
  | Sum.inl c => Sum.inl c.val
  | Sum.inr (Sum.inl c) => Sum.inr (Sum.inl c.val)
  | Sum.inr (Sum.inr p) => Sum.inr (Sum.inr p.val)

theorem sigma_vChoice_ext {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    {x y : Σ F : ValidForest E ty S, VChoice F}
    (hF : x.1.paths = y.1.paths) (hch : vChoiceRaw x.2 = vChoiceRaw y.2) : x = y := by
  rcases x with ⟨F₁, c₁⟩
  rcases y with ⟨F₂, c₂⟩
  cases ValidForest.ext hF
  congr 1
  rcases c₁ with a | b | c <;> rcases c₂ with a' | b' | c' <;>
    simp only [vChoiceRaw, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hch
  · exact congrArg Sum.inl (Subtype.ext hch)
  · exact congrArg (fun z => Sum.inr (Sum.inl z)) (Subtype.ext hch)
  · exact congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext hch)

theorem mem_appendChoices {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) (c : List V) :
    c ∈ appendChoices F ↔
      F.sig.ut + F.sig.vt = 0 ∧ c ∈ F.paths ∧
      pathTailType ty c = .u ∧ pathHeadType ty c ≠ .dead := by
  unfold appendChoices
  by_cases h0 : F.sig.ut + F.sig.vt = 0
  · simp only [h0, ↓reduceIte, Finset.mem_union, pathsOfType, Finset.mem_filter, true_and]
    constructor
    · rintro (⟨hc, hh, ht⟩ | ⟨hc, hh, ht⟩) <;>
        exact ⟨hc, ht, by rw [hh]; intro h; cases h⟩
    · rintro ⟨hc, ht, hne⟩
      cases hh : pathHeadType ty c
      · exact absurd hh hne
      · left; exact ⟨hc, rfl, ht⟩
      · right; exact ⟨hc, rfl, ht⟩
  · simp only [h0, ↓reduceIte, Finset.notMem_empty, false_iff]
    rintro ⟨h, _⟩; exact False.elim h

theorem mem_prependChoices {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) (c : List V) :
    c ∈ prependChoices F ↔
      F.sig.su + F.sig.sv = 0 ∧ c ∈ F.paths ∧
      pathHeadType ty c = .u ∧ pathTailType ty c ≠ .dead := by
  unfold prependChoices
  by_cases h0 : F.sig.su + F.sig.sv = 0
  · simp only [h0, ↓reduceIte, Finset.mem_union, pathsOfType, Finset.mem_filter, true_and]
    constructor
    · rintro (⟨hc, hh, ht⟩ | ⟨hc, hh, ht⟩) <;>
        exact ⟨hc, hh, by rw [ht]; intro h; cases h⟩
    · rintro ⟨hc, hh, hne⟩
      cases ht : pathTailType ty c
      · exact absurd ht hne
      · left; exact ⟨hc, hh, rfl⟩
      · right; exact ⟨hc, hh, rfl⟩
  · simp only [h0, ↓reduceIte, Finset.notMem_empty, false_iff]
    rintro ⟨h, _⟩; exact False.elim h

theorem mem_mergeChoices {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (F : ValidForest E ty S) (c1 c2 : List V) :
    (c1, c2) ∈ mergeChoices F ↔
      c1 ∈ F.paths ∧ c2 ∈ F.paths ∧ c1 ≠ c2 ∧
      pathTailType ty c1 = .u ∧ pathHeadType ty c2 = .u ∧
      ¬ (pathHeadType ty c1 = .dead ∧ pathTailType ty c2 = .dead) := by
  unfold mergeChoices
  simp only [Finset.mem_union, Finset.mem_offDiag, Finset.mem_product, pathsOfType, Finset.mem_filter]
  constructor
  · intro h
    rcases h with (((((((⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩, hne⟩ |
      ⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩⟩) |
      ⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩⟩) |
      ⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩⟩) |
      ⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩⟩) |
      ⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩⟩) |
      ⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩⟩) |
      ⟨⟨hc1, hh1, ht1⟩, ⟨hc2, hh2, ht2⟩⟩)
    · exact ⟨hc1, hc2, hne, ht1, hh2, by rw [hh1]; rintro ⟨h, _⟩; cases h⟩
    · exact ⟨hc1, hc2, (fun heq => by subst heq; rw [ht1] at ht2; cases ht2), ht1, hh2,
        by rw [hh1]; rintro ⟨h, _⟩; cases h⟩
    · exact ⟨hc1, hc2, (fun heq => by subst heq; rw [ht1] at ht2; cases ht2), ht1, hh2,
        by rw [hh1]; rintro ⟨h, _⟩; cases h⟩
    · exact ⟨hc1, hc2, (fun heq => by subst heq; rw [hh1] at hh2; cases hh2), ht1, hh2,
        by rw [hh1]; rintro ⟨h, _⟩; cases h⟩
    · exact ⟨hc1, hc2, (fun heq => by subst heq; rw [hh1] at hh2; cases hh2), ht1, hh2,
        by rw [ht2]; rintro ⟨_, h⟩; cases h⟩
    · exact ⟨hc1, hc2, (fun heq => by subst heq; rw [hh1] at hh2; cases hh2), ht1, hh2,
        by rw [hh1]; rintro ⟨h, _⟩; cases h⟩
    · exact ⟨hc1, hc2, (fun heq => by subst heq; rw [hh1] at hh2; cases hh2), ht1, hh2,
        by rw [hh1]; rintro ⟨h, _⟩; cases h⟩
    · exact ⟨hc1, hc2, (fun heq => by subst heq; rw [hh1] at hh2; cases hh2), ht1, hh2,
        by rw [ht2]; rintro ⟨_, h⟩; cases h⟩
  · rintro ⟨hc1, hc2, hne, ht1, hh2, hndd⟩
    cases hh1 : pathHeadType ty c1 <;> cases ht2 : pathTailType ty c2
    · exact absurd ⟨hh1, ht2⟩ hndd
    · left; left; left; right; exact ⟨⟨hc1, rfl, ht1⟩, ⟨hc2, hh2, rfl⟩⟩
    · right; exact ⟨⟨hc1, rfl, ht1⟩, ⟨hc2, hh2, rfl⟩⟩
    · left; left; left; left; left; right; exact ⟨⟨hc1, rfl, ht1⟩, ⟨hc2, hh2, rfl⟩⟩
    · left; left; left; left; left; left; left; exact ⟨⟨hc1, rfl, ht1⟩, ⟨hc2, hh2, rfl⟩, hne⟩
    · left; left; left; left; left; left; right; exact ⟨⟨hc1, rfl, ht1⟩, ⟨hc2, hh2, rfl⟩⟩
    · left; right; exact ⟨⟨hc1, rfl, ht1⟩, ⟨hc2, hh2, rfl⟩⟩
    · left; left; left; left; right; exact ⟨⟨hc1, rfl, ht1⟩, ⟨hc2, hh2, rfl⟩⟩
    · left; left; right; exact ⟨⟨hc1, rfl, ht1⟩, ⟨hc2, hh2, rfl⟩⟩

/-- Apply a `VChoice` to insert `v` into `F`, producing a `ValidForest` on `insert v S`. -/
noncomputable def insertDeadApply {V : Type*} [DecidableEq V]
    {E : V → V → Prop} {ty : V → EndType} {S : Finset V}
    (v : V) (hv : v ∉ S) (hty : ty v = .dead)
    (hE_left : ∀ x ∈ S, E x v ↔ ty x = .u)
    (hE_right : ∀ x ∈ S, E v x ↔ ty x = .u)
    (F : ValidForest E ty S) (ch : VChoice F) :
    ValidForest E ty (insert v S) :=
  have hv_not_in : ∀ p ∈ F.paths, v ∉ p := fun p hp hvp => hv (F.mem_S_of_mem_path hp hvp)
  match ch with
  | Sum.inl ⟨c, hc⟩ =>
    let ⟨hdt0, hcF, htail, hhead⟩ := (mem_appendChoices F c).mp hc
    let p := c ++ [v]
    have hp_not_mem : p ∉ F.paths.erase c := fun hm =>
      hv_not_in p (Finset.mem_of_mem_erase hm) (List.mem_append_right c (List.mem_singleton_self v))
    have hc_ne : c ≠ [] := F.nonempty c hcF
    have hp_head : pathHeadType ty p = pathHeadType ty c := pathHeadType_append_of_ne_nil ty hc_ne
    have hp_tail : pathTailType ty p = .dead := by
      simpa [p, hty] using pathTailType_append_of_ne_nil ty c (List.cons_ne_nil v [])
    { paths := insert p (F.paths.erase c)
      nonempty := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact List.append_ne_nil_of_right_ne_nil c (List.cons_ne_nil v [])
        · exact F.nonempty q (Finset.mem_of_mem_erase hq')
      nodup := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · rw [List.nodup_append]
          refine ⟨F.nodup c hcF, List.nodup_singleton v, ?_⟩
          intro a ha b hb heq
          rw [List.mem_singleton] at hb
          subst hb; subst heq
          exact hv_not_in c hcF ha
        · exact F.nodup q (Finset.mem_of_mem_erase hq')
      chain := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · rw [isChain_append_cons_iff]
          refine ⟨F.chain c hcF, by simp, ?_, by simp⟩
          intro hne
          rw [hE_left _ (F.mem_S_of_mem_path hcF (List.getLast_mem hne)),
              ← pathTailType_eq_getLast ty hne]
          exact htail
        · exact F.chain q (Finset.mem_of_mem_erase hq')
      disjoint := by
        intro q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂
        rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
          rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
        · exact hne rfl
        · rcases Finset.mem_erase.mp hq₂' with ⟨hq₂_ne, hq₂F⟩
          rcases List.mem_append.mp hx₁ with hxc | hxv
          · exact F.disjoint c hcF q₂ hq₂F hq₂_ne.symm hxc hx₂
          · rw [List.mem_singleton] at hxv; subst hxv; exact hv_not_in q₂ hq₂F hx₂
        · rcases Finset.mem_erase.mp hq₁' with ⟨hq₁_ne, hq₁F⟩
          rcases List.mem_append.mp hx₂ with hxc | hxv
          · exact F.disjoint q₁ hq₁F c hcF hq₁_ne hx₁ hxc
          · rw [List.mem_singleton] at hxv; subst hxv; exact hv_not_in q₁ hq₁F hx₁
        · exact F.disjoint q₁ (Finset.mem_of_mem_erase hq₁') q₂ (Finset.mem_of_mem_erase hq₂') hne hx₁ hx₂
      cover := by
        intro x
        simp only [Finset.mem_insert]
        constructor
        · rintro ⟨q, rfl | hq', hxq⟩
          · rcases List.mem_append.mp hxq with hxc | hxv
            · right; exact F.mem_S_of_mem_path hcF hxc
            · left; exact List.mem_singleton.mp hxv
          · right; exact F.mem_S_of_mem_path (Finset.mem_of_mem_erase hq') hxq
        · rintro (hxv | hxS)
          · subst hxv; exact ⟨p, Or.inl rfl, List.mem_append_right c (List.mem_singleton_self x)⟩
          · rcases (F.cover x).mpr hxS with ⟨q, hqF, hxq⟩
            by_cases hqc : q = c
            · subst hqc; exact ⟨p, Or.inl rfl, List.mem_append_left [v] hxq⟩
            · exact ⟨q, Or.inr (Finset.mem_erase.mpr ⟨hqc, hqF⟩), hxq⟩
      no_dead_dead := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · rintro ⟨hh, _⟩; exact hhead (hp_head ▸ hh)
        · exact F.no_dead_dead q (Finset.mem_of_mem_erase hq')
      dead_head_le_one := by
        have h := card_filter_replace_one F.paths hcF hp_not_mem (fun q => pathHeadType ty q = .dead)
        rw [hp_head] at h
        have hle := F.dead_head_le_one
        omega
      dead_tail_le_one := by
        have h := card_filter_replace_one F.paths hcF hp_not_mem (fun q => pathTailType ty q = .dead)
        have hdt : (F.paths.filter (fun q => pathTailType ty q = .dead)).card = 0 := by
          rw [F.dead_tail_eq_ut_add_vt, hdt0]
        rw [hdt, hp_tail, htail] at h
        simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h
        omega }
  | Sum.inr (Sum.inl ⟨c, hc⟩) =>
    let ⟨hdh0, hcF, hhead, htail⟩ := (mem_prependChoices F c).mp hc
    let p := v :: c
    have hp_not_mem : p ∉ F.paths.erase c := fun hm =>
      hv_not_in p (Finset.mem_of_mem_erase hm) List.mem_cons_self
    have hc_ne : c ≠ [] := F.nonempty c hcF
    have hp_head : pathHeadType ty p = .dead := by simp [p, hty]
    have hp_tail : pathTailType ty p = pathTailType ty c := pathTailType_cons_of_ne_nil ty v hc_ne
    { paths := insert p (F.paths.erase c)
      nonempty := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact List.cons_ne_nil v c
        · exact F.nonempty q (Finset.mem_of_mem_erase hq')
      nodup := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact List.nodup_cons.mpr ⟨hv_not_in c hcF, F.nodup c hcF⟩
        · exact F.nodup q (Finset.mem_of_mem_erase hq')
      chain := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · have h := (isChain_append_cons_iff (E := E) [] c v).mpr
            ⟨by simp, F.chain c hcF, by simp, fun hne => by
              rw [hE_right _ (F.mem_S_of_mem_path hcF (List.head_mem hne)),
                  ← pathHeadType_eq_head ty hne]
              exact hhead⟩
          simpa [p] using h
        · exact F.chain q (Finset.mem_of_mem_erase hq')
      disjoint := by
        intro q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂
        rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
          rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
        · exact hne rfl
        · rcases Finset.mem_erase.mp hq₂' with ⟨hq₂_ne, hq₂F⟩
          rcases List.mem_cons.mp hx₁ with rfl | hxc
          · exact hv_not_in q₂ hq₂F hx₂
          · exact F.disjoint c hcF q₂ hq₂F hq₂_ne.symm hxc hx₂
        · rcases Finset.mem_erase.mp hq₁' with ⟨hq₁_ne, hq₁F⟩
          rcases List.mem_cons.mp hx₂ with rfl | hxc
          · exact hv_not_in q₁ hq₁F hx₁
          · exact F.disjoint q₁ hq₁F c hcF hq₁_ne hx₁ hxc
        · exact F.disjoint q₁ (Finset.mem_of_mem_erase hq₁') q₂ (Finset.mem_of_mem_erase hq₂') hne hx₁ hx₂
      cover := by
        intro x
        simp only [Finset.mem_insert]
        constructor
        · rintro ⟨q, rfl | hq', hxq⟩
          · rcases List.mem_cons.mp hxq with rfl | hxc
            · left; rfl
            · right; exact F.mem_S_of_mem_path hcF hxc
          · right; exact F.mem_S_of_mem_path (Finset.mem_of_mem_erase hq') hxq
        · rintro (rfl | hxS)
          · exact ⟨p, Or.inl rfl, List.mem_cons_self⟩
          · rcases (F.cover x).mpr hxS with ⟨q, hqF, hxq⟩
            by_cases hqc : q = c
            · subst hqc; exact ⟨p, Or.inl rfl, List.mem_cons_of_mem v hxq⟩
            · exact ⟨q, Or.inr (Finset.mem_erase.mpr ⟨hqc, hqF⟩), hxq⟩
      no_dead_dead := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · rintro ⟨_, ht⟩; exact htail (hp_tail ▸ ht)
        · exact F.no_dead_dead q (Finset.mem_of_mem_erase hq')
      dead_head_le_one := by
        have h := card_filter_replace_one F.paths hcF hp_not_mem (fun q => pathHeadType ty q = .dead)
        have hdh : (F.paths.filter (fun q => pathHeadType ty q = .dead)).card = 0 := by
          rw [F.dead_head_eq_su_add_sv, hdh0]
        rw [hdh, hp_head, hhead] at h
        simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h
        omega
      dead_tail_le_one := by
        have h := card_filter_replace_one F.paths hcF hp_not_mem (fun q => pathTailType ty q = .dead)
        rw [hp_tail] at h
        have hle := F.dead_tail_le_one
        omega }
  | Sum.inr (Sum.inr ⟨(c1, c2), hmem⟩) =>
    let ⟨hc1F, hc2F, hne12, ht1, hh2, hndd⟩ := (mem_mergeChoices F c1 c2).mp hmem
    let p := c1 ++ v :: c2
    have hp_not_mem : p ∉ (F.paths.erase c1).erase c2 := fun hm =>
      hv_not_in p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
        (List.mem_append_right c1 List.mem_cons_self)
    have hc1_ne : c1 ≠ [] := F.nonempty c1 hc1F
    have hc2_ne : c2 ≠ [] := F.nonempty c2 hc2F
    have hp_head : pathHeadType ty p = pathHeadType ty c1 := pathHeadType_append_of_ne_nil ty hc1_ne
    have hp_tail : pathTailType ty p = pathTailType ty c2 := by
      have h1 := pathTailType_append_of_ne_nil ty c1 (List.cons_ne_nil v c2)
      rw [pathTailType_cons_of_ne_nil ty v hc2_ne] at h1
      exact h1
    { paths := insert p ((F.paths.erase c1).erase c2)
      nonempty := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact List.append_ne_nil_of_right_ne_nil c1 (List.cons_ne_nil v c2)
        · exact F.nonempty q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq'))
      nodup := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · rw [List.nodup_append, List.nodup_cons]
          refine ⟨F.nodup c1 hc1F, ⟨hv_not_in c2 hc2F, F.nodup c2 hc2F⟩, ?_⟩
          intro a ha b hb heq
          subst heq
          rcases List.mem_cons.mp hb with rfl | ha2
          · exact hv_not_in c1 hc1F ha
          · exact F.disjoint c1 hc1F c2 hc2F hne12 ha ha2
        · exact F.nodup q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq'))
      chain := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · rw [isChain_append_cons_iff]
          refine ⟨F.chain c1 hc1F, F.chain c2 hc2F, ?_, ?_⟩
          · intro hne
            rw [hE_left _ (F.mem_S_of_mem_path hc1F (List.getLast_mem hne)),
                ← pathTailType_eq_getLast ty hne]
            exact ht1
          · intro hne
            rw [hE_right _ (F.mem_S_of_mem_path hc2F (List.head_mem hne)),
                ← pathHeadType_eq_head ty hne]
            exact hh2
        · exact F.chain q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq'))
      disjoint := by
        intro q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂
        rcases Finset.mem_insert.mp hq₁ with rfl | hq₁' <;>
          rcases Finset.mem_insert.mp hq₂ with rfl | hq₂'
        · exact hne rfl
        · rcases Finset.mem_erase.mp hq₂' with ⟨hq₂_ne2, hq₂''⟩
          rcases Finset.mem_erase.mp hq₂'' with ⟨hq₂_ne1, hq₂F⟩
          rcases List.mem_append.mp hx₁ with h1 | h2
          · exact F.disjoint c1 hc1F q₂ hq₂F hq₂_ne1.symm h1 hx₂
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact hv_not_in q₂ hq₂F hx₂
            · exact F.disjoint c2 hc2F q₂ hq₂F hq₂_ne2.symm h2' hx₂
        · rcases Finset.mem_erase.mp hq₁' with ⟨hq₁_ne2, hq₁''⟩
          rcases Finset.mem_erase.mp hq₁'' with ⟨hq₁_ne1, hq₁F⟩
          rcases List.mem_append.mp hx₂ with h1 | h2
          · exact F.disjoint q₁ hq₁F c1 hc1F hq₁_ne1 hx₁ h1
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact hv_not_in q₁ hq₁F hx₁
            · exact F.disjoint q₁ hq₁F c2 hc2F hq₁_ne2 hx₁ h2'
        · exact F.disjoint q₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq₁'))
            q₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq₂')) hne hx₁ hx₂
      cover := by
        intro x
        simp only [Finset.mem_insert]
        constructor
        · rintro ⟨q, rfl | hq', hxq⟩
          · rcases List.mem_append.mp hxq with h1 | h2
            · right; exact F.mem_S_of_mem_path hc1F h1
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · left; rfl
              · right; exact F.mem_S_of_mem_path hc2F h2'
          · right; exact F.mem_S_of_mem_path (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq')) hxq
        · rintro (rfl | hxS)
          · exact ⟨p, Or.inl rfl, List.mem_append_right c1 List.mem_cons_self⟩
          · rcases (F.cover x).mpr hxS with ⟨q, hqF, hxq⟩
            by_cases h1 : q = c1
            · subst h1; exact ⟨p, Or.inl rfl, List.mem_append_left (v :: c2) hxq⟩
            · by_cases h2 : q = c2
              · subst h2; exact ⟨p, Or.inl rfl, List.mem_append_right c1 (List.mem_cons_of_mem v hxq)⟩
              · exact ⟨q, Or.inr (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hqF⟩⟩), hxq⟩
      no_dead_dead := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · rw [hp_head, hp_tail]; exact hndd
        · exact F.no_dead_dead q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq'))
      dead_head_le_one := by
        have h := card_filter_replace_two F.paths hc1F hc2F hne12 hp_not_mem
          (fun q => pathHeadType ty q = .dead)
        rw [hp_head, hh2] at h
        simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h
        have hle := F.dead_head_le_one
        omega
      dead_tail_le_one := by
        have h := card_filter_replace_two F.paths hc1F hc2F hne12 hp_not_mem
          (fun q => pathTailType ty q = .dead)
        rw [hp_tail, ht1] at h
        simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero] at h
        have hle := F.dead_tail_le_one
        omega }

end A179967HalfGraphBulk
