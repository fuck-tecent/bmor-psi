import Conjectures.Oeis.A179967.Core

noncomputable section

namespace A179967EulerClosure

universe u

/-- Endpoint type of a directed path component after Stage 2. -/
inductive EndType : Type where
  | dead : EndType
  | U : EndType
  | V : EndType

instance : DecidableEq EndType := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

instance : Fintype EndType where
  elems := {.dead, .U, .V}
  complete := fun x => by cases x <;> simp

/-- The 8-count signature `(uu, uv, vu, vv, su, ut, sv, vt)` of non-`(dead, dead)` components. -/
structure State8 : Type where
  uu : ℕ
  uv : ℕ
  vu : ℕ
  vv : ℕ
  su : ℕ
  ut : ℕ
  sv : ℕ
  vt : ℕ

instance : DecidableEq State8 := fun a b => by
  cases a; cases b
  simp only [State8.mk.injEq]
  infer_instance

theorem State8.ext {s₁ s₂ : State8}
    (huu : s₁.uu = s₂.uu) (huv : s₁.uv = s₂.uv) (hvu : s₁.vu = s₂.vu) (hvv : s₁.vv = s₂.vv)
    (hsu : s₁.su = s₂.su) (hut : s₁.ut = s₂.ut) (hsv : s₁.sv = s₂.sv) (hvt : s₁.vt = s₂.vt) :
    s₁ = s₂ := by
  cases s₁; cases s₂
  simp only [State8.mk.injEq]
  exact ⟨huu, huv, hvu, hvv, hsu, hut, hsv, hvt⟩

/-- Total number of components accounted for in a `State8`. -/
noncomputable def State8.totalComps (s : State8) : ℕ :=
  s.uu + s.uv + s.vu + s.vv + s.su + s.ut + s.sv + s.vt

/-- A valid bipartite `K_{U, V}` transition between a component tail `t` and the next head `h`. -/
noncomputable def BipartiteStep (t h : EndType) : Prop :=
  (t = .U ∧ h = .V) ∨ (t = .V ∧ h = .U)

instance (t h : EndType) : Decidable (BipartiteStep t h) := by
  unfold BipartiteStep
  infer_instance

/-- Predicate for a valid `K_{U, V}` gluing of `k` components indexed by `Fin k`. -/
noncomputable def IsValidGluing {k : ℕ} (head tail : Fin k → EndType) (σ : Equiv.Perm (Fin k)) : Prop :=
  ∀ i : Fin (k - 1),
    BipartiteStep (tail (σ ⟨i.val, by omega⟩)) (head (σ ⟨i.val + 1, by omega⟩))

theorem isValidGluing_succ_iff {m : ℕ} (head tail : Fin (m + 1) → EndType)
    (σ : Equiv.Perm (Fin (m + 1))) :
    IsValidGluing head tail σ ↔
      ∀ i : Fin m, BipartiteStep (tail (σ i.castSucc)) (head (σ i.succ)) := by
  rfl

/-- The subtype of valid `K_{U, V}` gluings of `k` components indexed by `Fin k`. -/
noncomputable def ValidGluing {k : ℕ} (head tail : Fin k → EndType) : Type :=
  {σ : Equiv.Perm (Fin k) // IsValidGluing head tail σ}

noncomputable instance {k : ℕ} (head tail : Fin k → EndType) :
    Fintype (ValidGluing head tail) := by
  classical
  unfold ValidGluing
  infer_instance

/-- Predicate for a valid `K_{U, V}` gluing of components indexed by an arbitrary `Fintype α`. -/
noncomputable def IsValidGluingOf {α : Type u} [Fintype α] (head tail : α → EndType)
    (σ : Fin (Fintype.card α) ≃ α) : Prop :=
  ∀ i : Fin (Fintype.card α - 1),
    BipartiteStep (tail (σ ⟨i.val, by omega⟩)) (head (σ ⟨i.val + 1, by omega⟩))

/-- The subtype of valid `K_{U, V}` gluings over an arbitrary `Fintype α`. -/
noncomputable def ValidGluingOf {α : Type u} [Fintype α] (head tail : α → EndType) : Type u :=
  {σ : Fin (Fintype.card α) ≃ α // IsValidGluingOf head tail σ}

noncomputable instance {α : Type u} [Fintype α] (head tail : α → EndType) :
    Fintype (ValidGluingOf head tail) := by
  classical
  unfold ValidGluingOf
  infer_instance

/-- Count of components with given `(head, tail)` endpoint types. -/
noncomputable def countPair {α : Type u} [Fintype α] (head tail : α → EndType) (h t : EndType) : ℕ :=
  (Finset.univ.filter (fun c : α => head c = h ∧ tail c = t)).card

/-- The 8-count signature `State8` associated with `(head, tail)`. -/
noncomputable def sigOf {α : Type u} [Fintype α] (head tail : α → EndType) : State8 where
  uu := countPair head tail .U .U
  uv := countPair head tail .U .V
  vu := countPair head tail .V .U
  vv := countPair head tail .V .V
  su := countPair head tail .dead .U
  ut := countPair head tail .U .dead
  sv := countPair head tail .dead .V
  vt := countPair head tail .V .dead

/-! ### Rising Factorial and Closed-Form `closeKUV` -/

/-- Rising factorial `rf m r = ∏ i ∈ Finset.range r, (m + i)`. -/
noncomputable def rf (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (m + r) * rf m r

@[simp] theorem rf_zero_right (m : ℕ) : rf m 0 = 1 := rfl

theorem rf_succ_right (m r : ℕ) : rf m (r + 1) = (m + r) * rf m r := rfl

@[simp] theorem rf_zero_left (r : ℕ) : rf 0 (r + 1) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [rf_succ_right, ih, mul_zero]

theorem rf_succ_left (m r : ℕ) : rf m (r + 1) = m * rf (m + 1) r := by
  induction r with
  | zero => simp [rf]
  | succ r ih =>
    rw [rf_succ_right, ih, rf_succ_right]
    ring

theorem rf_eq_prod (m r : ℕ) : rf m r = ∏ i ∈ Finset.range r, (m + i) := by
  induction r with
  | zero => simp [rf]
  | succ r ih =>
    rw [rf_succ_right, Finset.prod_range_succ, ih]
    ring

theorem rf_add_mul_rf (a d : ℕ) :
    rf a (d + 1) + (d + 1) * rf (a + 1) d = rf (a + 1) (d + 1) := by
  rw [rf_succ_left, rf_succ_right]
  ring

/-- Core `K_{U, V}` Eulerian trail count when both start (`su + sv = 1`) and end (`ut + vt = 1`)
components are fixed.
- `s0 = false` means `su = 1` (start tail is `U`); `s0 = true` means `sv = 1` (start tail is `V`).
- `t0 = false` means `vt = 1` (end head is `V`); `t0 = true` means `ut = 1` (end head is `U`). -/
noncomputable def coreKUV (uu uv vu vv : ℕ) (s0 t0 : Bool) : ℕ :=
  match s0, t0 with
  | false, false =>
      if uu = vv then Nat.factorial uu * Nat.factorial vv * rf (uu + 1) vu * rf uu uv else 0
  | false, true =>
      if vv = uu + 1 then Nat.factorial uu * Nat.factorial vv * rf vv vu * rf vv uv else 0
  | true, false =>
      if uu = vv + 1 then Nat.factorial uu * Nat.factorial vv * rf uu vu * rf uu uv else 0
  | true, true =>
      if uu = vv then Nat.factorial uu * Nat.factorial vv * rf uu vu * rf (uu + 1) uv else 0

/-- Stage-3 count when the start component is already fixed (`su + sv = 1`) and `ut + vt ≤ 1`.
When `ut + vt = 0` and there is at least one free component, we sum over the choice of the last
component, whose `head` becomes `ut = 1` (for `uu, uv`) or `vt = 1` (for `vu, vv`). -/
noncomputable def closeWithStart (uu uv vu vv : ℕ) (s0 : Bool) (ut vt : ℕ) : ℕ :=
  if ut + vt = 0 then
    if uu + uv + vu + vv = 0 then 1
    else
      (if uu = 0 then 0 else uu * coreKUV (uu - 1) uv vu vv s0 true) +
      (if uv = 0 then 0 else uv * coreKUV uu (uv - 1) vu vv s0 true) +
      (if vu = 0 then 0 else vu * coreKUV uu uv (vu - 1) vv s0 false) +
      (if vv = 0 then 0 else vv * coreKUV uu uv vu (vv - 1) s0 false)
  else
    coreKUV uu uv vu vv s0 (decide (ut = 1))

/-- Exact `K_{U, V}` directed Eulerian closure formula for any valid `State8`.
When `su + sv = 0` and `totalComps ≥ 2`, we sum over the choice of the first component, whose
`tail` becomes `su = 1` (`s0 = false`, for `uu, vu`) or `sv = 1` (`s0 = true`, for `uv, vv`). -/
noncomputable def closeKUV (s : State8) : ℕ :=
  if s.totalComps = 0 then 0
  else if s.su + s.sv = 0 then
    if s.totalComps = 1 then 1
    else
      (if s.uu = 0 then 0 else s.uu * closeWithStart (s.uu - 1) s.uv s.vu s.vv false s.ut s.vt) +
      (if s.uv = 0 then 0 else s.uv * closeWithStart s.uu (s.uv - 1) s.vu s.vv true s.ut s.vt) +
      (if s.vu = 0 then 0 else s.vu * closeWithStart s.uu s.uv (s.vu - 1) s.vv false s.ut s.vt) +
      (if s.vv = 0 then 0 else s.vv * closeWithStart s.uu s.uv s.vu (s.vv - 1) true s.ut s.vt)
  else
    closeWithStart s.uu s.uv s.vu s.vv (decide (s.sv = 1)) s.ut s.vt

lemma mul_ite_zero (n x : ℕ) : (if n = 0 then 0 else n * x) = n * x := by
  split_ifs with h
  · simp [h]
  · rfl

theorem closeKUV_su_vt (uu uv vu vv : ℕ) :
    closeKUV ⟨uu, uv, vu, vv, 1, 0, 0, 1⟩ =
      if uu = vv then Nat.factorial uu * Nat.factorial vv * rf (uu + 1) vu * rf uu uv else 0 := by
  simp [closeKUV, State8.totalComps, closeWithStart, coreKUV]

theorem closeKUV_su_ut (uu uv vu vv : ℕ) :
    closeKUV ⟨uu, uv, vu, vv, 1, 1, 0, 0⟩ =
      if vv = uu + 1 then Nat.factorial uu * Nat.factorial vv * rf vv vu * rf vv uv else 0 := by
  simp [closeKUV, State8.totalComps, closeWithStart, coreKUV]

theorem closeKUV_sv_vt (uu uv vu vv : ℕ) :
    closeKUV ⟨uu, uv, vu, vv, 0, 0, 1, 1⟩ =
      if uu = vv + 1 then Nat.factorial uu * Nat.factorial vv * rf uu vu * rf uu uv else 0 := by
  simp [closeKUV, State8.totalComps, closeWithStart, coreKUV]

theorem closeKUV_sv_ut (uu uv vu vv : ℕ) :
    closeKUV ⟨uu, uv, vu, vv, 0, 1, 1, 0⟩ =
      if uu = vv then Nat.factorial uu * Nat.factorial vv * rf uu vu * rf (uu + 1) uv else 0 := by
  simp [closeKUV, State8.totalComps, closeWithStart, coreKUV]

/-! ### Algebraic Recurrence for `coreKUV` -/

theorem coreKUV_symm (uu uv vu vv : ℕ) (s0 t0 : Bool) :
    coreKUV uu uv vu vv (!s0) (!t0) = coreKUV vv vu uv uu s0 t0 := by
  cases s0 <;> cases t0 <;> simp only [coreKUV, Bool.not_false, Bool.not_true]
  · by_cases h : uu = vv
    · subst h; simp; ring
    · have h' : vv ≠ uu := fun e => h e.symm
      simp [h, h']
  · by_cases h : uu = vv + 1
    · simp [h]; ring
    · simp [h]
  · by_cases h : vv = uu + 1
    · simp [h]; ring
    · simp [h]
  · by_cases h : uu = vv
    · subst h; simp; ring
    · have h' : vv ≠ uu := fun e => h e.symm
      simp [h, h']

theorem coreKUV_step_false (uu uv vu vv : ℕ) (t0 : Bool) (hpos : 0 < uu + uv + vu + vv) :
    coreKUV uu uv vu vv false t0 =
      vu * coreKUV uu uv (vu - 1) vv false t0 +
      vv * coreKUV uu uv vu (vv - 1) true t0 := by
  cases t0
  · simp only [coreKUV]
    by_cases heq : uu = vv
    · subst heq
      cases uu with
      | zero =>
        simp only [Nat.zero_sub, Nat.zero_mul, add_zero, ↓reduceIte]
        cases vu with
        | zero =>
          cases uv with
          | zero => omega
          | succ uv => simp [rf_zero_left]
        | succ vu =>
          simp only [Nat.add_sub_cancel, Nat.factorial_zero, Nat.one_mul, Nat.mul_one,
            Nat.zero_add]
          rw [rf_succ_right]
          ring
      | succ a =>
        simp only [Nat.add_sub_cancel, ↓reduceIte]
        have hfac : (a + 1) * Nat.factorial a = Nat.factorial (a + 1) :=
          Nat.factorial_succ a |>.symm
        cases vu with
        | zero =>
          simp only [Nat.zero_mul, zero_add, rf_zero_right]
          calc
            Nat.factorial (a + 1) * Nat.factorial (a + 1) * 1 * rf (a + 1) uv
                = Nat.factorial (a + 1) * ((a + 1) * Nat.factorial a) * rf (a + 1) uv := by
                  rw [hfac, mul_one]
            _ = (a + 1) * (Nat.factorial (a + 1) * Nat.factorial a * 1 * rf (a + 1) uv) := by
                  ring
        | succ d =>
          simp only [Nat.add_sub_cancel]
          have hrf := rf_add_mul_rf (a + 1) d
          calc
            Nat.factorial (a + 1) * Nat.factorial (a + 1) * rf (a + 1 + 1) (d + 1) *
                rf (a + 1) uv
                = Nat.factorial (a + 1) * Nat.factorial (a + 1) *
                    (rf (a + 1) (d + 1) + (d + 1) * rf (a + 1 + 1) d) * rf (a + 1) uv := by
                  rw [hrf]
            _ = (d + 1) * (Nat.factorial (a + 1) * Nat.factorial (a + 1) *
                    rf (a + 1 + 1) d * rf (a + 1) uv) +
                Nat.factorial (a + 1) * ((a + 1) * Nat.factorial a) *
                    rf (a + 1) (d + 1) * rf (a + 1) uv := by
                  rw [hfac]; ring
            _ = (d + 1) * (Nat.factorial (a + 1) * Nat.factorial (a + 1) *
                    rf (a + 1 + 1) d * rf (a + 1) uv) +
                (a + 1) * (Nat.factorial (a + 1) * Nat.factorial a *
                    rf (a + 1) (d + 1) * rf (a + 1) uv) := by
                  ring
    · simp only [heq, ↓reduceIte, mul_zero, zero_add]
      cases vv with
      | zero => simp
      | succ b =>
        have hne : uu ≠ b + 1 := heq
        simp [hne]
  · simp only [coreKUV]
    by_cases heq : vv = uu + 1
    · subst heq
      simp only [Nat.add_sub_cancel, ↓reduceIte]
      have hfac : (uu + 1) * Nat.factorial uu = Nat.factorial (uu + 1) :=
        Nat.factorial_succ uu |>.symm
      cases vu with
      | zero =>
        simp only [Nat.zero_mul, zero_add, rf_zero_right]
        calc
          Nat.factorial uu * Nat.factorial (uu + 1) * 1 * rf (uu + 1) uv
              = Nat.factorial uu * ((uu + 1) * Nat.factorial uu) * rf (uu + 1) uv := by
                rw [hfac, mul_one]
          _ = (uu + 1) * (Nat.factorial uu * Nat.factorial uu * 1 * rf (uu + 1) uv) := by
                ring
      | succ d =>
        simp only [Nat.add_sub_cancel]
        have hrf := rf_add_mul_rf uu d
        calc
          Nat.factorial uu * Nat.factorial (uu + 1) * rf (uu + 1) (d + 1) * rf (uu + 1) uv
              = Nat.factorial uu * Nat.factorial (uu + 1) *
                  (rf uu (d + 1) + (d + 1) * rf (uu + 1) d) * rf (uu + 1) uv := by
                rw [hrf]
          _ = (d + 1) * (Nat.factorial uu * Nat.factorial (uu + 1) *
                  rf (uu + 1) d * rf (uu + 1) uv) +
              Nat.factorial uu * ((uu + 1) * Nat.factorial uu) *
                  rf uu (d + 1) * rf (uu + 1) uv := by
                rw [hfac]; ring
          _ = (d + 1) * (Nat.factorial uu * Nat.factorial (uu + 1) *
                  rf (uu + 1) d * rf (uu + 1) uv) +
              (uu + 1) * (Nat.factorial uu * Nat.factorial uu *
                  rf uu (d + 1) * rf (uu + 1) uv) := by
                ring
    · simp only [heq, ↓reduceIte, mul_zero, zero_add]
      cases vv with
      | zero => simp
      | succ b =>
        have hne : uu ≠ b := by omega
        simp [hne]

theorem coreKUV_step_true (uu uv vu vv : ℕ) (t0 : Bool) (hpos : 0 < uu + uv + vu + vv) :
    coreKUV uu uv vu vv true t0 =
      uv * coreKUV uu (uv - 1) vu vv true t0 +
      uu * coreKUV (uu - 1) uv vu vv false t0 := by
  have h := coreKUV_step_false vv vu uv uu (!t0) (by omega)
  have h0 : coreKUV uu uv vu vv true t0 = coreKUV vv vu uv uu false (!t0) := by
    simpa using coreKUV_symm uu uv vu vv false (!t0)
  have h1 : coreKUV uu (uv - 1) vu vv true t0 = coreKUV vv vu (uv - 1) uu false (!t0) := by
    simpa using coreKUV_symm uu (uv - 1) vu vv false (!t0)
  have h2 : coreKUV (uu - 1) uv vu vv false t0 = coreKUV vv vu uv (uu - 1) true (!t0) := by
    simpa using coreKUV_symm (uu - 1) uv vu vv true (!t0)
  rw [h0, h1, h2]
  exact h

/-! ### List Representation of Valid Gluings -/

/-- List representation of valid `K_{U, V}` gluings over an arbitrary `Fintype α`. -/
noncomputable def GluingList {α : Type u} [Fintype α] (head tail : α → EndType) : Type u :=
  {l : List α //
    l.Nodup ∧ (∀ x : α, x ∈ l) ∧ l.IsChain (fun a b => BipartiteStep (tail a) (head b))}

lemma gluingList_length {α : Type u} [Fintype α] [DecidableEq α]
    {head tail : α → EndType} (l : GluingList head tail) :
    l.val.length = Fintype.card α := by
  have hfin : l.val.toFinset = Finset.univ := by
    ext x
    simp [l.property.2.1 x]
  rw [← List.toFinset_card_of_nodup l.property.1, hfin, Finset.card_univ]

/-- Equivalence between `ValidGluingOf` (bijections `Fin (card α) ≃ α`) and `GluingList`. -/
noncomputable def validGluingOfEquivGluingList {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType) :
    ValidGluingOf head tail ≃ GluingList head tail where
  toFun σ :=
    ⟨List.ofFn σ.val,
      List.nodup_ofFn.mpr σ.val.injective,
      fun x => List.mem_ofFn.mpr ⟨σ.val.symm x, σ.val.apply_symm_apply x⟩,
      by
        rw [List.isChain_ofFn]
        intro i hi
        exact σ.property ⟨i, by omega⟩⟩
  invFun l :=
    let hl : l.val.length = Fintype.card α := gluingList_length l
    let f : Fin (Fintype.card α) → α := fun i => l.val[i.val]'(by omega)
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have := (List.Nodup.getElem_inj_iff l.property.1).mp hij
        exact Fin.ext this
      · intro x
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (l.property.2.1 x)
        exact ⟨⟨i, by omega⟩, rfl⟩
    ⟨Equiv.ofBijective f hbij, by
      intro i
      have hc := List.isChain_iff_getElem.mp l.property.2.2
      exact hc i.val (by omega)⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp
  right_inv l := by
    apply Subtype.ext
    apply List.ext_getElem
    · simp [gluingList_length l]
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      rfl

/-- Equivalence between `ValidGluing` (permutations of `Fin k`) and `ValidGluingOf`. -/
noncomputable def validGluingEquivValidGluingOf {k : ℕ} (head tail : Fin k → EndType) :
    ValidGluing head tail ≃ ValidGluingOf head tail where
  toFun σ :=
    ⟨(Fin.castOrderIso (Fintype.card_fin k)).toEquiv.trans σ.val, by
      intro i
      have hcard := Fintype.card_fin k
      exact σ.property ⟨i.val, by omega⟩⟩
  invFun σ :=
    ⟨(Fin.castOrderIso (Fintype.card_fin k).symm).toEquiv.trans σ.val, by
      intro i
      have hcard := Fintype.card_fin k
      exact σ.property ⟨i.val, by omega⟩⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    simp

noncomputable instance {α : Type u} [Fintype α] [DecidableEq α] (head tail : α → EndType) :
    Fintype (GluingList head tail) :=
  Fintype.ofEquiv (ValidGluingOf head tail) (validGluingOfEquivGluingList head tail)

/-! ### Chain Properties for `dead` Endpoints -/

lemma isChain_exists_pred {α : Type u} {R : α → α → Prop} :
    ∀ {a : α} {t : List α}, (a :: t).IsChain R → ∀ {x : α}, x ∈ t → ∃ p : α, R p x
  | _, [], _, _, hx => by cases hx
  | a, b :: t, hc, x, hx => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨a, hc.1⟩
    · exact isChain_exists_pred hc.2 hx'

lemma isChain_bipartite_head_dead {α : Type u} {head tail : α → EndType}
    {l : List α} (hc : l.IsChain (fun a b => BipartiteStep (tail a) (head b)))
    {x : α} (hx : x ∈ l) (hdead : head x = .dead) :
    l.head? = some x := by
  cases l with
  | nil => cases hx
  | cons a t =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · rfl
    · obtain ⟨p, hp⟩ := isChain_exists_pred hc hxt
      unfold BipartiteStep at hp
      rw [hdead] at hp
      rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

lemma isChain_bipartite_tail_dead {α : Type u} {head tail : α → EndType} :
    ∀ {l : List α}, l.IsChain (fun a b => BipartiteStep (tail a) (head b)) →
      ∀ {x : α}, x ∈ l → tail x = .dead → l.getLast? = some x
  | [], _, _, hx, _ => by cases hx
  | [a], _, x, hx, _ => by
    simp only [List.mem_singleton] at hx
    subst hx
    rfl
  | a :: b :: t, hc, x, hx, hdead => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hx with rfl | hxt
    · unfold BipartiteStep at hc
      rw [hdead] at hc
      rcases hc.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · exact isChain_bipartite_tail_dead hc.2 hxt hdead

lemma isChain_congr_head_first {α : Type u} {head head' tail : α → EndType} :
    ∀ {a : α} {t : List α},
      (∀ y : α, y ∈ t → head' y = head y) →
      ((a :: t).IsChain (fun x y => BipartiteStep (tail x) (head y)) ↔
       (a :: t).IsChain (fun x y => BipartiteStep (tail x) (head' y)))
  | _, [], _ => by simp
  | a, b :: t, hcongr => by
    simp only [List.isChain_cons_cons]
    have hb : head' b = head b := hcongr b (by simp)
    have ht : ∀ y : α, y ∈ t → head' y = head y := fun y hy => hcongr y (by simp [hy])
    rw [hb, isChain_congr_head_first ht]

lemma isChain_congr_tail_last {α : Type u} {head tail tail' : α → EndType} :
    ∀ {l : List α} {z : α},
      l.Nodup →
      l.getLast? = some z →
      (∀ x : α, x ≠ z → tail' x = tail x) →
      (l.IsChain (fun x y => BipartiteStep (tail x) (head y)) ↔
       l.IsChain (fun x y => BipartiteStep (tail' x) (head y)))
  | [], _, _, _, _ => by simp
  | [_], _, _, _, _ => by simp
  | a :: b :: t, z, hnd, hlast, hcongr => by
    simp only [List.isChain_cons_cons]
    have hnd' := List.nodup_cons.mp hnd
    have hlast' : (b :: t).getLast? = some z := hlast
    have hzmem : z ∈ b :: t := List.mem_of_getLast? hlast'
    have haz : a ≠ z := fun h => hnd'.1 (h ▸ hzmem)
    rw [hcongr a haz, isChain_congr_tail_last hnd'.2 hlast' hcongr]

/-! ### Counting Lemmas for `countPair` and `sigOf` -/

lemma totalComps_eq_card {α : Type u} [Fintype α]
    (head tail : α → EndType)
    (hnd : ∀ c : α, ¬(head c = .dead ∧ tail c = .dead)) :
    (sigOf head tail).totalComps = Fintype.card α := by
  let f : α → EndType × EndType := fun c => (head c, tail c)
  have hsum :
      ∑ p ∈ (Finset.univ : Finset (EndType × EndType)),
        (Finset.univ.filter (fun c : α => f c = p)).card = Fintype.card α := by
    simpa [Finset.card_univ] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ f
  have hpair : ∀ h t : EndType,
      (Finset.univ.filter (fun c : α => f c = (h, t))).card = countPair head tail h t := by
    intro h t
    unfold countPair f
    congr 1
  have hdd : countPair head tail .dead .dead = 0 := by
    unfold countPair
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _
    exact hnd c
  have huniv :
      (Finset.univ : Finset (EndType × EndType)) =
        {(.dead, .dead), (.dead, .U), (.dead, .V),
         (.U, .dead), (.U, .U), (.U, .V),
         (.V, .dead), (.V, .U), (.V, .V)} := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp
  rw [huniv] at hsum
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, reduceCtorEq, and_false, false_and, or_self, not_false_eq_true, hpair, hdd]
    at hsum
  dsimp only [State8.totalComps, sigOf]
  omega

lemma countPair_update_head {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType) (c : α) (h1 : EndType) (hne : head c ≠ h1) (h t : EndType) :
    countPair (Function.update head c h1) tail h t =
      if h = head c ∧ t = tail c then countPair head tail h t - 1
      else if h = h1 ∧ t = tail c then countPair head tail h t + 1
      else countPair head tail h t := by
  unfold countPair
  set s := Finset.univ.filter (fun x : α => head x = h ∧ tail x = t)
  set s' := Finset.univ.filter (fun x : α => Function.update head c h1 x = h ∧ tail x = t)
  split_ifs with hcase1 hcase2
  · rcases hcase1 with ⟨rfl, rfl⟩
    have hc : c ∈ s := by simp [s]
    have hEq : s' = s.erase c := by
      ext x
      by_cases hxc : x = c
      · subst hxc; simp [s', hne.symm]
      · simp [s, s', hxc]
    rw [hEq, Finset.card_erase_of_mem hc]
  · rcases hcase2 with ⟨rfl, rfl⟩
    have hc : c ∉ s := by simp [s, hne]
    have hEq : s' = insert c s := by
      ext x
      by_cases hxc : x = c
      · subst hxc; simp [s']
      · simp [s, s', hxc]
    rw [hEq, Finset.card_insert_of_notMem hc]
  · have hEq : s' = s := by
      ext x
      by_cases hxc : x = c
      · subst hxc
        simp only [s, s', Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
        constructor
        · intro ⟨hh, ht⟩; exact absurd ⟨hh.symm, ht.symm⟩ hcase2
        · intro ⟨hh, ht⟩; exact absurd ⟨hh.symm, ht.symm⟩ hcase1
      · simp [s, s', hxc]
    rw [hEq]

lemma countPair_update_tail {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType) (c : α) (t1 : EndType) (hne : tail c ≠ t1) (h t : EndType) :
    countPair head (Function.update tail c t1) h t =
      if h = head c ∧ t = tail c then countPair head tail h t - 1
      else if h = head c ∧ t = t1 then countPair head tail h t + 1
      else countPair head tail h t := by
  unfold countPair
  set s := Finset.univ.filter (fun x : α => head x = h ∧ tail x = t)
  set s' := Finset.univ.filter (fun x : α => head x = h ∧ Function.update tail c t1 x = t)
  split_ifs with hcase1 hcase2
  · rcases hcase1 with ⟨rfl, rfl⟩
    have hc : c ∈ s := by simp [s]
    have hEq : s' = s.erase c := by
      ext x
      by_cases hxc : x = c
      · subst hxc; simp [s', hne.symm]
      · simp [s, s', hxc]
    rw [hEq, Finset.card_erase_of_mem hc]
  · rcases hcase2 with ⟨rfl, rfl⟩
    have hc : c ∉ s := by simp [s, hne]
    have hEq : s' = insert c s := by
      ext x
      by_cases hxc : x = c
      · subst hxc; simp [s']
      · simp [s, s', hxc]
    rw [hEq, Finset.card_insert_of_notMem hc]
  · have hEq : s' = s := by
      ext x
      by_cases hxc : x = c
      · subst hxc
        simp only [s, s', Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
        constructor
        · intro ⟨hh, ht⟩; exact absurd ⟨hh.symm, ht.symm⟩ hcase2
        · intro ⟨hh, ht⟩; exact absurd ⟨hh.symm, ht.symm⟩ hcase1
      · simp [s, s', hxc]
    rw [hEq]

lemma countPair_subtype_ne {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType) (s : α) (h t : EndType) :
    countPair (fun x : {x : α // x ≠ s} => head x.val)
              (fun x : {x : α // x ≠ s} => tail x.val) h t =
      if h = head s ∧ t = tail s then countPair head tail h t - 1
      else countPair head tail h t := by
  unfold countPair
  set A := Finset.univ.filter (fun x : α => head x = h ∧ tail x = t)
  set B := Finset.univ.filter (fun x : {x : α // x ≠ s} => head x.val = h ∧ tail x.val = t)
  have hmap : B.card = (A.erase s).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [A, x.property, hx]
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨⟨y, hy.1⟩, by simp [B, hy.2], rfl⟩
  rw [hmap]
  split_ifs with hcase
  · rcases hcase with ⟨rfl, rfl⟩
    exact Finset.card_erase_of_mem (by simp [A])
  · have hs : s ∉ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      intro ⟨hh, ht⟩
      exact hcase ⟨hh.symm, ht.symm⟩
    rw [Finset.erase_eq_of_notMem hs]

lemma countPair_pos_of_mem {α : Type u} [Fintype α]
    (head tail : α → EndType) (c : α) :
    0 < countPair head tail (head c) (tail c) := by
  unfold countPair
  exact Finset.card_pos.mpr ⟨c, by simp⟩

lemma exists_unique_of_su_add_sv_eq_one {α : Type u} [Fintype α]
    (head tail : α → EndType)
    (hnd : ∀ c : α, ¬(head c = .dead ∧ tail c = .dead))
    (h1 : (sigOf head tail).su + (sigOf head tail).sv = 1) :
    ∃! s : α, head s = .dead := by
  classical
  set S := Finset.univ.filter (fun c : α => head c = .dead)
  set SU := Finset.univ.filter (fun c : α => head c = .dead ∧ tail c = .U)
  set SV := Finset.univ.filter (fun c : α => head c = .dead ∧ tail c = .V)
  have hdisj : Disjoint SU SV := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [SU, SV, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    rw [hc1.2] at hc2
    cases hc2.2
  have hunion : S = SU ∪ SV := by
    ext c
    simp only [S, SU, SV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hh
      cases ht : tail c
      · exact absurd ⟨hh, ht⟩ (hnd c)
      · exact Or.inl ⟨hh, rfl⟩
      · exact Or.inr ⟨hh, rfl⟩
    · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
  have hcard : S.card = 1 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    exact h1
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard
  refine ⟨s, ?_, ?_⟩
  · have : s ∈ S := by rw [hs]; simp
    exact (Finset.mem_filter.mp this).2
  · intro x hx
    have : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hs, Finset.mem_singleton] at this
    exact this

lemma exists_unique_of_ut_add_vt_eq_one {α : Type u} [Fintype α]
    (head tail : α → EndType)
    (hnd : ∀ c : α, ¬(head c = .dead ∧ tail c = .dead))
    (h1 : (sigOf head tail).ut + (sigOf head tail).vt = 1) :
    ∃! e : α, tail e = .dead := by
  classical
  set E := Finset.univ.filter (fun c : α => tail c = .dead)
  set UT := Finset.univ.filter (fun c : α => head c = .U ∧ tail c = .dead)
  set VT := Finset.univ.filter (fun c : α => head c = .V ∧ tail c = .dead)
  have hdisj : Disjoint UT VT := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [UT, VT, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    rw [hc1.1] at hc2
    cases hc2.1
  have hunion : E = UT ∪ VT := by
    ext c
    simp only [E, UT, VT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ht
      cases hh : head c
      · exact absurd ⟨hh, ht⟩ (hnd c)
      · exact Or.inl ⟨rfl, ht⟩
      · exact Or.inr ⟨rfl, ht⟩
    · rintro (⟨_, ht⟩ | ⟨_, ht⟩) <;> exact ht
  have hcard : E.card = 1 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    exact h1
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  refine ⟨e, ?_, ?_⟩
  · have : e ∈ E := by rw [he]; simp
    exact (Finset.mem_filter.mp this).2
  · intro x hx
    have : x ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rw [he, Finset.mem_singleton] at this
    exact this

lemma head_ne_dead_of_su_add_sv_eq_zero {α : Type u} [Fintype α]
    (head tail : α → EndType)
    (hnd : ∀ c : α, ¬(head c = .dead ∧ tail c = .dead))
    (h0 : (sigOf head tail).su + (sigOf head tail).sv = 0) :
    ∀ c : α, head c ≠ .dead := by
  intro c hc
  cases ht : tail c
  · exact hnd c ⟨hc, ht⟩
  · have hpos : 0 < (sigOf head tail).su := by
      have := countPair_pos_of_mem head tail c
      simpa [sigOf, hc, ht] using this
    omega
  · have hpos : 0 < (sigOf head tail).sv := by
      have := countPair_pos_of_mem head tail c
      simpa [sigOf, hc, ht] using this
    omega

lemma tail_ne_dead_of_ut_add_vt_eq_zero {α : Type u} [Fintype α]
    (head tail : α → EndType)
    (hnd : ∀ c : α, ¬(head c = .dead ∧ tail c = .dead))
    (h0 : (sigOf head tail).ut + (sigOf head tail).vt = 0) :
    ∀ c : α, tail c ≠ .dead := by
  intro c hc
  cases hh : head c
  · exact hnd c ⟨hh, hc⟩
  · have hpos : 0 < (sigOf head tail).ut := by
      have := countPair_pos_of_mem head tail c
      simpa [sigOf, hh, hc] using this
    omega
  · have hpos : 0 < (sigOf head tail).vt := by
      have := countPair_pos_of_mem head tail c
      simpa [sigOf, hh, hc] using this
    omega

lemma sum_subtype_by_head_fixed {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType) (h0 : EndType) (P : α → Prop) [DecidablePred P]
    (vU vV : ℕ) (hP : ∀ c : α, P c ↔ head c = h0 ∧ tail c ≠ .dead) :
    ∑ c : {c : α // P c}, (if tail c.val = .U then vU else vV) =
      countPair head tail h0 .U * vU + countPair head tail h0 .V * vV := by
  have hsub :
      ∑ c : {c : α // P c}, (if tail c.val = .U then vU else vV) =
        ∑ c ∈ Finset.univ.filter P, (if tail c = .U then vU else vV) := by
    rw [Finset.sum_subtype (Finset.univ.filter P)]
    intro c
    simp
  rw [hsub]
  set A := Finset.univ.filter (fun c : α => head c = h0 ∧ tail c = .U)
  set B := Finset.univ.filter (fun c : α => head c = h0 ∧ tail c = .V)
  have hEq : Finset.univ.filter P = A ∪ B := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B, hP]
    cases ht : tail c <;> simp
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2
    cases h2.2
  rw [hEq, Finset.sum_union hdisj]
  have hA : ∑ c ∈ A, (if tail c = .U then vU else vV) = A.card * vU := by
    calc ∑ c ∈ A, (if tail c = .U then vU else vV)
        = ∑ _c ∈ A, vU := Finset.sum_congr rfl (fun c hc => by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            simp [hc.2])
      _ = A.card * vU := by simp
  have hB : ∑ c ∈ B, (if tail c = .U then vU else vV) = B.card * vV := by
    calc ∑ c ∈ B, (if tail c = .U then vU else vV)
        = ∑ _c ∈ B, vV := Finset.sum_congr rfl (fun c hc => by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            simp [hc.2])
      _ = B.card * vV := by simp
  rw [hA, hB]
  rfl

lemma sum_subtype_by_pair {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType) (P : α → Prop) [DecidablePred P]
    (f : EndType → EndType → ℕ)
    (hP : ∀ c : α, P c ↔ head c ≠ .dead ∧ tail c ≠ .dead) :
    ∑ c : {c : α // P c}, f (head c.val) (tail c.val) =
      (sigOf head tail).uu * f .U .U +
      (sigOf head tail).uv * f .U .V +
      (sigOf head tail).vu * f .V .U +
      (sigOf head tail).vv * f .V .V := by
  have h1 :
      ∑ c : {c : α // P c}, f (head c.val) (tail c.val) =
        ∑ c ∈ Finset.univ.filter (fun c : α => head c ≠ .dead ∧ tail c ≠ .dead),
          f (head c) (tail c) := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun c : α => head c ≠ .dead ∧ tail c ≠ .dead))]
    intro c
    simp [hP]
  rw [h1]
  set UU := Finset.univ.filter (fun c : α => head c = .U ∧ tail c = .U)
  set UV := Finset.univ.filter (fun c : α => head c = .U ∧ tail c = .V)
  set VU := Finset.univ.filter (fun c : α => head c = .V ∧ tail c = .U)
  set VV := Finset.univ.filter (fun c : α => head c = .V ∧ tail c = .V)
  have hEq :
      Finset.univ.filter (fun c : α => head c ≠ .dead ∧ tail c ≠ .dead) =
        ((UU ∪ UV) ∪ VU) ∪ VV := by
    ext c
    cases hh : head c <;> cases ht : tail c <;> simp [UU, UV, VU, VV, hh, ht]
  have hd1 : Disjoint UU UV := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [UU, UV, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.2] at h2; cases h2.2
  have hd2 : Disjoint (UU ∪ UV) VU := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [UU, UV, VU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨hh, _⟩ | ⟨hh, _⟩ <;> (rw [hh] at h2; cases h2.1)
  have hd3 : Disjoint ((UU ∪ UV) ∪ VU) VV := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [UU, UV, VU, VV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at h1 h2
    rcases h1 with (⟨hh, _⟩ | ⟨hh, _⟩) | ⟨_, ht⟩
    · rw [hh] at h2; cases h2.1
    · rw [hh] at h2; cases h2.1
    · rw [ht] at h2; cases h2.2
  rw [hEq, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  have hUU : ∑ c ∈ UU, f (head c) (tail c) = UU.card * f .U .U := by
    calc ∑ c ∈ UU, f (head c) (tail c)
        = ∑ _c ∈ UU, f .U .U := Finset.sum_congr rfl (fun c hc => by
            simp only [UU, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rw [hc.1, hc.2])
      _ = UU.card * f .U .U := by simp
  have hUV : ∑ c ∈ UV, f (head c) (tail c) = UV.card * f .U .V := by
    calc ∑ c ∈ UV, f (head c) (tail c)
        = ∑ _c ∈ UV, f .U .V := Finset.sum_congr rfl (fun c hc => by
            simp only [UV, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rw [hc.1, hc.2])
      _ = UV.card * f .U .V := by simp
  have hVU : ∑ c ∈ VU, f (head c) (tail c) = VU.card * f .V .U := by
    calc ∑ c ∈ VU, f (head c) (tail c)
        = ∑ _c ∈ VU, f .V .U := Finset.sum_congr rfl (fun c hc => by
            simp only [VU, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rw [hc.1, hc.2])
      _ = VU.card * f .V .U := by simp
  have hVV : ∑ c ∈ VV, f (head c) (tail c) = VV.card * f .V .V := by
    calc ∑ c ∈ VV, f (head c) (tail c)
        = ∑ _c ∈ VV, f .V .V := Finset.sum_congr rfl (fun c hc => by
            simp only [VV, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rw [hc.1, hc.2])
      _ = VV.card * f .V .V := by simp
  rw [hUU, hUV, hVU, hVV]
  rfl

/-! ### Stage-3 Counting Theorems -/

/-- Unconditional `k = 1` case: any single component has exactly `1` valid gluing
(even if its head and tail are both `dead`). -/
theorem card_gluingList_one {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType) (hcard : Fintype.card α = 1) :
    Fintype.card (GluingList head tail) = 1 := by
  obtain ⟨x0, hx0⟩ := Fintype.card_eq_one_iff.mp hcard
  refine Fintype.card_eq_one_iff.mpr ?_
  refine ⟨⟨[x0], List.nodup_singleton x0, fun x => by rw [hx0 x]; simp, by simp⟩, ?_⟩
  intro ⟨l, hnd, hmem, hc⟩
  apply Subtype.ext
  have hlen : l.length = 1 := by
    simpa [hcard] using gluingList_length ⟨l, hnd, hmem, hc⟩
  cases l with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil =>
      simp only [List.cons.injEq, and_true]
      exact hx0 a
    | cons _ _ => simp at hlen

/-- Core induction: when `su + sv = 1` and `ut + vt = 1` (and no `(dead, dead)` component),
the number of valid gluings equals `coreKUV`. -/
theorem card_gluingList_core (n : ℕ) :
    ∀ {α : Type u} [Fintype α] [DecidableEq α] (head tail : α → EndType),
      (∀ c : α, ¬(head c = .dead ∧ tail c = .dead)) →
      (sigOf head tail).su + (sigOf head tail).sv = 1 →
      (sigOf head tail).ut + (sigOf head tail).vt = 1 →
      (sigOf head tail).uu + (sigOf head tail).uv +
        (sigOf head tail).vu + (sigOf head tail).vv = n →
      Fintype.card (GluingList head tail) =
        coreKUV (sigOf head tail).uu (sigOf head tail).uv
          (sigOf head tail).vu (sigOf head tail).vv
          (decide ((sigOf head tail).sv = 1))
          (decide ((sigOf head tail).ut = 1)) := by
  induction n with
  | zero =>
    intro α _ _ head tail hnd hstart hend hmid
    have huu : (sigOf head tail).uu = 0 := by omega
    have huv : (sigOf head tail).uv = 0 := by omega
    have hvu : (sigOf head tail).vu = 0 := by omega
    have hvv : (sigOf head tail).vv = 0 := by omega
    have hcard : Fintype.card α = 2 := by
      have ht := totalComps_eq_card head tail hnd
      unfold State8.totalComps at ht
      omega
    obtain ⟨s, hs_dead, _⟩ := exists_unique_of_su_add_sv_eq_one head tail hnd hstart
    obtain ⟨e, he_dead, _⟩ := exists_unique_of_ut_add_vt_eq_one head tail hnd hend
    have hse : s ≠ e := by
      intro h
      subst h
      exact hnd s ⟨hs_dead, he_dead⟩
    have hts_ne : tail s ≠ .dead := fun h => hnd s ⟨hs_dead, h⟩
    have hhe_ne : head e ≠ .dead := fun h => hnd e ⟨h, he_dead⟩
    have hmem2 : ∀ x : α, x = s ∨ x = e := by
      intro x
      have hpair : ({s, e} : Finset α).card = 2 := Finset.card_pair hse
      have huniv : ({s, e} : Finset α) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hpair, hcard])
      have hx : x ∈ ({s, e} : Finset α) := by rw [huniv]; exact Finset.mem_univ x
      simpa using hx
    have hcard_gluing :
        Fintype.card (GluingList head tail) = if BipartiteStep (tail s) (head e) then 1 else 0 := by
      split_ifs with hstep
      · refine Fintype.card_eq_one_iff.mpr ?_
        refine ⟨⟨[s, e], ?_, ?_, ?_⟩, ?_⟩
        · simp [hse]
        · intro x; rcases hmem2 x with rfl | rfl <;> simp
        · simp [hstep]
        · intro ⟨l, hnd_l, hmem_l, hc_l⟩
          apply Subtype.ext
          have hlen : l.length = 2 := by
            simpa [hcard] using gluingList_length ⟨l, hnd_l, hmem_l, hc_l⟩
          have hfirst := isChain_bipartite_head_dead hc_l (hmem_l s) hs_dead
          have hlast := isChain_bipartite_tail_dead hc_l (hmem_l e) he_dead
          rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
          · simp at hlen
          · simp at hlen
          · simp only [List.head?_cons, Option.some.injEq] at hfirst
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
            subst hfirst; subst hlast; rfl
          · simp at hlen
      · rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨l, hnd_l, hmem_l, hc_l⟩ => ?_⟩
        have hlen : l.length = 2 := by
          simpa [hcard] using gluingList_length ⟨l, hnd_l, hmem_l, hc_l⟩
        have hfirst := isChain_bipartite_head_dead hc_l (hmem_l s) hs_dead
        have hlast := isChain_bipartite_tail_dead hc_l (hmem_l e) he_dead
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
        · simp at hlen
        · simp at hlen
        · simp only [List.head?_cons, Option.some.injEq] at hfirst
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
          subst hfirst; subst hlast
          rw [List.isChain_cons_cons] at hc_l
          exact hstep hc_l.1
        · simp at hlen
    rw [hcard_gluing, huu, huv, hvu, hvv]
    have hsv_eq : (sigOf head tail).sv = if tail s = .V then 1 else 0 := by
      cases hts : tail s
      · exact absurd hts hts_ne
      · have hpos : 0 < (sigOf head tail).su := by
          simpa [sigOf, hs_dead, hts] using countPair_pos_of_mem head tail s
        simp; omega
      · have hpos : 0 < (sigOf head tail).sv := by
          simpa [sigOf, hs_dead, hts] using countPair_pos_of_mem head tail s
        simp; omega
    have hut_eq : (sigOf head tail).ut = if head e = .U then 1 else 0 := by
      cases hhe : head e
      · exact absurd hhe hhe_ne
      · have hpos : 0 < (sigOf head tail).ut := by
          simpa [sigOf, hhe, he_dead] using countPair_pos_of_mem head tail e
        simp; omega
      · have hpos : 0 < (sigOf head tail).vt := by
          simpa [sigOf, hhe, he_dead] using countPair_pos_of_mem head tail e
        simp; omega
    rw [hsv_eq, hut_eq]
    cases hts : tail s <;> cases hhe : head e
    · exact absurd hts hts_ne
    · exact absurd hts hts_ne
    · exact absurd hts hts_ne
    · exact absurd hhe hhe_ne
    · simp [BipartiteStep, coreKUV]
    · simp [BipartiteStep, coreKUV, rf]
    · exact absurd hhe hhe_ne
    · simp [BipartiteStep, coreKUV, rf]
    · simp [BipartiteStep, coreKUV]
  | succ n ih =>
    intro α _ _ head tail hnd hstart hend hmid
    have hcard : Fintype.card α = n + 3 := by
      have ht := totalComps_eq_card head tail hnd
      unfold State8.totalComps at ht
      omega
    obtain ⟨s, hs_dead, hs_uniq⟩ := exists_unique_of_su_add_sv_eq_one head tail hnd hstart
    obtain ⟨e, he_dead, _⟩ := exists_unique_of_ut_add_vt_eq_one head tail hnd hend
    have hts_ne : tail s ≠ .dead := fun h => hnd s ⟨hs_dead, h⟩
    have hsu_val : (sigOf head tail).su = if tail s = .U then 1 else 0 := by
      cases hts : tail s
      · exact absurd hts hts_ne
      · have hpos : 0 < (sigOf head tail).su := by
          simpa [sigOf, hs_dead, hts] using countPair_pos_of_mem head tail s
        simp; omega
      · have hpos : 0 < (sigOf head tail).sv := by
          simpa [sigOf, hs_dead, hts] using countPair_pos_of_mem head tail s
        simp; omega
    have hsv_val : (sigOf head tail).sv = if tail s = .V then 1 else 0 := by
      cases hts : tail s
      · exact absurd hts hts_ne
      · have hpos : 0 < (sigOf head tail).su := by
          simpa [sigOf, hs_dead, hts] using countPair_pos_of_mem head tail s
        simp; omega
      · have hpos : 0 < (sigOf head tail).sv := by
          simpa [sigOf, hs_dead, hts] using countPair_pos_of_mem head tail s
        simp; omega
    let β := {d : α // d ≠ s ∧ tail d ≠ .dead ∧ BipartiteStep (tail s) (head d)}
    let key : GluingList head tail → β := fun l =>
      let hlen : l.val.length = n + 3 := by
        simpa [hcard] using gluingList_length l
      let d : α := l.val[1]'(by omega)
      have hfirst : l.val.head? = some s :=
        isChain_bipartite_head_dead l.property.2.2 (l.property.2.1 s) hs_dead
      have h0 : l.val[0]'(by omega) = s := by
        have h := List.head?_eq_getElem? (l := l.val)
        rw [hfirst, List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h.symm
      have hds : d ≠ s := by
        intro heq
        have h01 : l.val[1]'(by omega) = l.val[0]'(by omega) := by
          rw [h0]; exact heq
        have := (List.Nodup.getElem_inj_iff l.property.1).mp h01
        omega
      have hstep : BipartiteStep (tail s) (head d) := by
        have hc := List.isChain_iff_getElem.mp l.property.2.2 0 (by omega)
        simpa [d, h0] using hc
      have htd : tail d ≠ .dead := by
        intro htd_dead
        have hdlast : l.val.getLast? = some d :=
          isChain_bipartite_tail_dead l.property.2.2 (List.getElem_mem (by omega)) htd_dead
        have hlast_idx : l.val[n + 2]'(by omega) = d := by
          have h := List.getLast?_eq_getElem? (l := l.val)
          rw [hdlast, hlen, show n + 3 - 1 = n + 2 by omega,
            List.getElem?_eq_getElem (by omega)] at h
          exact Option.some.inj h.symm
        have := (List.Nodup.getElem_inj_iff l.property.1).mp hlast_idx
        omega
      ⟨d, hds, htd, hstep⟩
    have hpart :
        Fintype.card (GluingList head tail) =
          ∑ b : β, Fintype.card {l : GluingList head tail // key l = b} := by
      calc Fintype.card (GluingList head tail)
          = Fintype.card (Σ b : β, {l : GluingList head tail // key l = b}) :=
              (Fintype.card_congr (Equiv.sigmaFiberEquiv key)).symm
        _ = ∑ b : β, Fintype.card {l : GluingList head tail // key l = b} :=
              Fintype.card_sigma
    let α' := {x : α // x ≠ s}
    have hcard' : Fintype.card α' = n + 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      omega
    have hts_cases : tail s = .U ∨ tail s = .V := by
      cases h : tail s with
      | dead => exact absurd h hts_ne
      | U => exact Or.inl rfl
      | V => exact Or.inr rfl
    have hfiber : ∀ b : β,
        Fintype.card {l : GluingList head tail // key l = b} =
          Fintype.card (GluingList
            (Function.update (fun x : α' => head x.val) ⟨b.val, b.property.1⟩ .dead)
            (fun x : α' => tail x.val)) := by
      intro b
      let d' : α' := ⟨b.val, b.property.1⟩
      let head' : α' → EndType := Function.update (fun x : α' => head x.val) d' .dead
      let tail' : α' → EndType := fun x : α' => tail x.val
      refine (Fintype.card_congr ?_).symm
      refine
        { toFun := fun l' =>
            have hhead'_d : head' d' = EndType.dead := by simp [head']
            have hfirst' : l'.val.head? = some d' :=
              isChain_bipartite_head_dead l'.property.2.2 (l'.property.2.1 d') hhead'_d
            let raw : List α := s :: l'.val.map Subtype.val
            have hraw_nd : raw.Nodup := by
              rw [List.nodup_cons]
              refine ⟨?_, l'.property.1.map Subtype.val_injective⟩
              intro hs_mem
              obtain ⟨x, _, hx⟩ := List.mem_map.mp hs_mem
              exact x.property hx
            have hraw_mem : ∀ x : α, x ∈ raw := by
              intro x
              by_cases hxs : x = s
              · subst hxs; simp [raw]
              · right
                exact List.mem_map.mpr ⟨⟨x, hxs⟩, l'.property.2.1 ⟨x, hxs⟩, rfl⟩
            have hraw_chain : raw.IsChain (fun x y => BipartiteStep (tail x) (head y)) := by
              cases hl' : l'.val with
              | nil => simp [hl'] at hfirst'
              | cons a t =>
                have had : a = d' := by simpa [hl'] using hfirst'
                subst had
                dsimp only [raw]
                rw [hl', List.map_cons, List.isChain_cons_cons]
                refine ⟨b.property.2.2, ?_⟩
                have hc' : (d' :: t).IsChain (fun x y => BipartiteStep (tail' x) (head' y)) := by
                  simpa [hl'] using l'.property.2.2
                have hnd_t : d' ∉ t := (List.nodup_cons.mp (hl' ▸ l'.property.1)).1
                have hcongr : ∀ y : α', y ∈ t → head' y = head y.val := fun y hy => by
                  have hyd : y ≠ d' := fun h => hnd_t (h ▸ hy)
                  simp [head', hyd]
                have hc'' :
                    (d' :: t).IsChain (fun x y => BipartiteStep (tail x.val) (head y.val)) :=
                  (isChain_congr_head_first hcongr).mpr hc'
                exact (List.isChain_map Subtype.val
                  (R := fun x y => BipartiteStep (tail x) (head y))).mpr hc''
            ⟨⟨raw, hraw_nd, hraw_mem, hraw_chain⟩, by
              apply Subtype.ext
              cases hl' : l'.val with
              | nil => simp [hl'] at hfirst'
              | cons a t =>
                have had : a = d' := by simpa [hl'] using hfirst'
                subst had
                simp [key, raw, hl', d']⟩
          invFun := fun ⟨l, hkey⟩ =>
            have hlen : l.val.length = n + 3 := by
              simpa [hcard] using gluingList_length l
            have hfirst : l.val.head? = some s :=
              isChain_bipartite_head_dead l.property.2.2 (l.property.2.1 s) hs_dead
            have hne_s : ∀ x : α, x ∈ l.val.tail → x ≠ s := by
              intro x hx hxs
              cases hl : l.val with
              | nil => simp [hl] at hlen
              | cons a t =>
                have has : a = s := by simpa [hl] using hfirst
                rw [hl, List.tail_cons] at hx
                have hs_not : s ∉ t := by
                  have := List.nodup_cons.mp (hl ▸ l.property.1)
                  simpa [has] using this.1
                exact hs_not (hxs ▸ hx)
            let l' : List α' := l.val.tail.attach.map (fun x => ⟨x.val, hne_s x.val x.property⟩)
            have hmap_l' : l'.map Subtype.val = l.val.tail := by
              simp [l']
            have hl'_nd : l'.Nodup := by
              have htail_nd : l.val.tail.Nodup := l.property.1.tail
              rw [← hmap_l'] at htail_nd
              exact List.Nodup.of_map Subtype.val htail_nd
            have hl'_mem : ∀ x : α', x ∈ l' := by
              intro x
              have hxmem : x.val ∈ l.val.tail := by
                cases hl : l.val with
                | nil => simp [hl] at hlen
                | cons a t =>
                  have has : a = s := by simpa [hl] using hfirst
                  have := l.property.2.1 x.val
                  rw [hl] at this
                  rcases List.mem_cons.mp this with hxa | hxt
                  · exact absurd (hxa.trans has) x.property
                  · simpa [hl] using hxt
              exact List.mem_map.mpr ⟨⟨x.val, hxmem⟩, List.mem_attach _ _, rfl⟩
            have hl'_chain : l'.IsChain (fun x y => BipartiteStep (tail' x) (head' y)) := by
              have htail_chain :
                  l.val.tail.IsChain (fun x y => BipartiteStep (tail x) (head y)) :=
                l.property.2.2.tail
              rw [← hmap_l'] at htail_chain
              have hc'' : l'.IsChain (fun x y => BipartiteStep (tail x.val) (head y.val)) :=
                (List.isChain_map Subtype.val
                  (R := fun x y => BipartiteStep (tail x) (head y))).mp htail_chain
              have htail_head : l.val.tail.head? = some b.val := by
                have hkb : l.val[1]'(by omega) = b.val := congrArg Subtype.val hkey
                cases hl : l.val with
                | nil => simp [hl] at hlen
                | cons a t =>
                  cases ht : t with
                  | nil => simp [hl, ht] at hlen
                  | cons c rest =>
                    simp only [hl, ht, List.getElem_cons_succ, List.getElem_cons_zero] at hkb
                    simp [hkb]
              cases hll' : l' with
              | nil =>
                have : l.val.tail = [] := by rw [← hmap_l', hll']; rfl
                rw [this] at htail_head
                cases htail_head
              | cons a t =>
                have had : a = d' := by
                  have hmh : (l'.map Subtype.val).head? = some a.val := by simp [hll']
                  rw [hmap_l', htail_head] at hmh
                  exact Subtype.ext (Option.some.inj hmh.symm)
                subst had
                rw [hll'] at hc'' hl'_nd
                have hnd_t : d' ∉ t := (List.nodup_cons.mp hl'_nd).1
                have hcongr : ∀ y : α', y ∈ t → head' y = head y.val := fun y hy => by
                  have hyd : y ≠ d' := fun h => hnd_t (h ▸ hy)
                  simp [head', hyd]
                exact (isChain_congr_head_first hcongr).mp hc''
            ⟨l', hl'_nd, hl'_mem, hl'_chain⟩
          left_inv := fun l' => by
            apply Subtype.ext
            apply List.map_injective_iff.mpr Subtype.val_injective
            simp
          right_inv := fun ⟨l, hkey⟩ => by
            apply Subtype.ext
            apply Subtype.ext
            have hlen : l.val.length = n + 3 := by
              simpa [hcard] using gluingList_length l
            have hfirst : l.val.head? = some s :=
              isChain_bipartite_head_dead l.property.2.2 (l.property.2.1 s) hs_dead
            cases hl : l.val with
            | nil => simp [hl] at hlen
            | cons a t =>
              have has : a = s := by simpa [hl] using hfirst
              simp [hl, has] }
    have heval : ∀ b : β,
        Fintype.card {l : GluingList head tail // key l = b} =
          if tail s = .U then
            if tail b.val = .U then
              coreKUV (sigOf head tail).uu (sigOf head tail).uv
                ((sigOf head tail).vu - 1) (sigOf head tail).vv
                false (decide ((sigOf head tail).ut = 1))
            else
              coreKUV (sigOf head tail).uu (sigOf head tail).uv
                (sigOf head tail).vu ((sigOf head tail).vv - 1)
                true (decide ((sigOf head tail).ut = 1))
          else
            if tail b.val = .U then
              coreKUV ((sigOf head tail).uu - 1) (sigOf head tail).uv
                (sigOf head tail).vu (sigOf head tail).vv
                false (decide ((sigOf head tail).ut = 1))
            else
              coreKUV (sigOf head tail).uu ((sigOf head tail).uv - 1)
                (sigOf head tail).vu (sigOf head tail).vv
                true (decide ((sigOf head tail).ut = 1)) := by
      intro b
      rw [hfiber b]
      let d' : α' := ⟨b.val, b.property.1⟩
      let head0 : α' → EndType := fun x => head x.val
      let tail' : α' → EndType := fun x => tail x.val
      let head' : α' → EndType := Function.update head0 d' .dead
      have hhd_ne : head b.val ≠ .dead := fun hh => b.property.1 (hs_uniq b.val hh)
      have htd_ne : tail b.val ≠ .dead := b.property.2.1
      have htb_cases : tail b.val = .U ∨ tail b.val = .V := by
        cases h : tail b.val with
        | dead => exact absurd h htd_ne
        | U => exact Or.inl rfl
        | V => exact Or.inr rfl
      have hnd' : ∀ x : α', ¬(head' x = .dead ∧ tail' x = .dead) := by
        intro x ⟨hhx, htx⟩
        by_cases hxd : x = d'
        · subst hxd; exact htd_ne htx
        · dsimp only [head'] at hhx
          rw [Function.update_of_ne hxd] at hhx
          exact hnd x.val ⟨hhx, htx⟩
      have hcp : ∀ h t : EndType,
          countPair head' tail' h t =
            if h = head b.val ∧ t = tail b.val then
              (if h = head s ∧ t = tail s then countPair head tail h t - 1
               else countPair head tail h t) - 1
            else if h = .dead ∧ t = tail b.val then
              (if h = head s ∧ t = tail s then countPair head tail h t - 1
               else countPair head tail h t) + 1
            else
              if h = head s ∧ t = tail s then countPair head tail h t - 1
              else countPair head tail h t := by
        intro h t
        rw [countPair_update_head head0 tail' d' EndType.dead hhd_ne h t]
        dsimp only [head0, tail', d']
        rw [countPair_subtype_ne head tail s h t]
      have hut' : (sigOf head' tail').ut = (sigOf head tail).ut := by
        simp only [sigOf, hcp, hs_dead, reduceCtorEq, false_and, ↓reduceIte]
        have hne : ¬(EndType.U = head b.val ∧ EndType.dead = tail b.val) :=
          fun h => htd_ne h.2.symm
        simp [hne]
      have hvt' : (sigOf head' tail').vt = (sigOf head tail).vt := by
        simp only [sigOf, hcp, hs_dead, reduceCtorEq, false_and, ↓reduceIte]
        have hne : ¬(EndType.V = head b.val ∧ EndType.dead = tail b.val) :=
          fun h => htd_ne h.2.symm
        simp [hne]
      have hend' : (sigOf head' tail').ut + (sigOf head' tail').vt = 1 := by
        rw [hut', hvt']; exact hend
      have hsu' : (sigOf head' tail').su = if tail b.val = .U then 1 else 0 := by
        have hne : ¬(EndType.dead = head b.val ∧ EndType.U = tail b.val) :=
          fun h => hhd_ne h.1.symm
        simp only [sigOf, hcp, hs_dead, hne, ↓reduceIte, true_and]
        rcases hts_cases with hts | hts <;> rcases htb_cases with htb | htb
        · have hsu1 : countPair head tail .dead .U = 1 := by
            simpa [sigOf, hts] using hsu_val
          simp [hts, htb, hsu1]
        · have hsu1 : countPair head tail .dead .U = 1 := by
            simpa [sigOf, hts] using hsu_val
          simp [hts, htb, hsu1]
        · have hsu0 : countPair head tail .dead .U = 0 := by
            simpa [sigOf, hts] using hsu_val
          simp [hts, htb, hsu0]
        · have hsu0 : countPair head tail .dead .U = 0 := by
            simpa [sigOf, hts] using hsu_val
          simp [hts, htb, hsu0]
      have hsv' : (sigOf head' tail').sv = if tail b.val = .V then 1 else 0 := by
        have hne : ¬(EndType.dead = head b.val ∧ EndType.V = tail b.val) :=
          fun h => hhd_ne h.1.symm
        simp only [sigOf, hcp, hs_dead, hne, ↓reduceIte, true_and]
        rcases hts_cases with hts | hts <;> rcases htb_cases with htb | htb
        · have hsv0 : countPair head tail .dead .V = 0 := by
            simpa [sigOf, hts] using hsv_val
          simp [hts, htb, hsv0]
        · have hsv0 : countPair head tail .dead .V = 0 := by
            simpa [sigOf, hts] using hsv_val
          simp [hts, htb, hsv0]
        · have hsv1 : countPair head tail .dead .V = 1 := by
            simpa [sigOf, hts] using hsv_val
          simp [hts, htb, hsv1]
        · have hsv1 : countPair head tail .dead .V = 1 := by
            simpa [sigOf, hts] using hsv_val
          simp [hts, htb, hsv1]
      have hstart' : (sigOf head' tail').su + (sigOf head' tail').sv = 1 := by
        rw [hsu', hsv']
        rcases htb_cases with htb | htb <;> simp [htb]
      have huu' : (sigOf head' tail').uu =
          if head b.val = .U ∧ tail b.val = .U then (sigOf head tail).uu - 1
          else (sigOf head tail).uu := by
        simp only [sigOf, hcp, hs_dead, reduceCtorEq, false_and, ↓reduceIte]
        by_cases h : head b.val = .U ∧ tail b.val = .U
        · simp [h.1, h.2]
        · have h' : ¬(EndType.U = head b.val ∧ EndType.U = tail b.val) :=
            fun hx => h ⟨hx.1.symm, hx.2.symm⟩
          simp [h, h']
      have huv' : (sigOf head' tail').uv =
          if head b.val = .U ∧ tail b.val = .V then (sigOf head tail).uv - 1
          else (sigOf head tail).uv := by
        simp only [sigOf, hcp, hs_dead, reduceCtorEq, false_and, ↓reduceIte]
        by_cases h : head b.val = .U ∧ tail b.val = .V
        · simp [h.1, h.2]
        · have h' : ¬(EndType.U = head b.val ∧ EndType.V = tail b.val) :=
            fun hx => h ⟨hx.1.symm, hx.2.symm⟩
          simp [h, h']
      have hvu' : (sigOf head' tail').vu =
          if head b.val = .V ∧ tail b.val = .U then (sigOf head tail).vu - 1
          else (sigOf head tail).vu := by
        simp only [sigOf, hcp, hs_dead, reduceCtorEq, false_and, ↓reduceIte]
        by_cases h : head b.val = .V ∧ tail b.val = .U
        · simp [h.1, h.2]
        · have h' : ¬(EndType.V = head b.val ∧ EndType.U = tail b.val) :=
            fun hx => h ⟨hx.1.symm, hx.2.symm⟩
          simp [h, h']
      have hvv' : (sigOf head' tail').vv =
          if head b.val = .V ∧ tail b.val = .V then (sigOf head tail).vv - 1
          else (sigOf head tail).vv := by
        simp only [sigOf, hcp, hs_dead, reduceCtorEq, false_and, ↓reduceIte]
        by_cases h : head b.val = .V ∧ tail b.val = .V
        · simp [h.1, h.2]
        · have h' : ¬(EndType.V = head b.val ∧ EndType.V = tail b.val) :=
            fun hx => h ⟨hx.1.symm, hx.2.symm⟩
          simp [h, h']
      have hmid' :
          (sigOf head' tail').uu + (sigOf head' tail').uv +
            (sigOf head' tail').vu + (sigOf head' tail').vv = n := by
        have ht' := totalComps_eq_card head' tail' hnd'
        unfold State8.totalComps at ht'
        omega
      rw [ih head' tail' hnd' hstart' hend' hmid', huu', huv', hvu', hvv', hsv', hut']
      have hstep := b.property.2.2
      unfold BipartiteStep at hstep
      rcases hstep with ⟨hts, hhb⟩ | ⟨hts, hhb⟩
      · rcases htb_cases with htb | htb <;> simp [hts, hhb, htb]
      · rcases htb_cases with htb | htb <;> simp [hts, hhb, htb]
    rw [hpart]
    simp_rw [heval]
    have hpos_mid : 0 < (sigOf head tail).uu + (sigOf head tail).uv +
        (sigOf head tail).vu + (sigOf head tail).vv := by omega
    rcases hts_cases with hts | hts
    · have hsv0 : decide ((sigOf head tail).sv = 1) = false := by
        rw [hsv_val, hts]; decide
      rw [hsv0, coreKUV_step_false _ _ _ _ _ hpos_mid]
      simp only [hts, ↓reduceIte]
      have hP : ∀ c : α,
          (c ≠ s ∧ tail c ≠ .dead ∧ BipartiteStep .U (head c)) ↔
          (head c = .V ∧ tail c ≠ .dead) := by
        intro c
        simp only [BipartiteStep, reduceCtorEq, false_and, or_false, true_and]
        constructor
        · intro ⟨_, ht, hh⟩; exact ⟨hh, ht⟩
        · intro ⟨hh, ht⟩
          refine ⟨fun hcs => ?_, ht, hh⟩
          subst hcs; rw [hs_dead] at hh; cases hh
      have hsum := sum_subtype_by_head_fixed head tail .V
        (fun c : α => c ≠ s ∧ tail c ≠ .dead ∧ BipartiteStep (tail s) (head c))
        (coreKUV (sigOf head tail).uu (sigOf head tail).uv
          ((sigOf head tail).vu - 1) (sigOf head tail).vv
          false (decide ((sigOf head tail).ut = 1)))
        (coreKUV (sigOf head tail).uu (sigOf head tail).uv
          (sigOf head tail).vu ((sigOf head tail).vv - 1)
          true (decide ((sigOf head tail).ut = 1)))
        (by simpa [hts] using hP)
      simpa [β, sigOf] using hsum
    · have hsv1 : decide ((sigOf head tail).sv = 1) = true := by
        rw [hsv_val, hts]; decide
      rw [hsv1, coreKUV_step_true _ _ _ _ _ hpos_mid]
      simp only [hts, reduceCtorEq, ↓reduceIte]
      have hP : ∀ c : α,
          (c ≠ s ∧ tail c ≠ .dead ∧ BipartiteStep .V (head c)) ↔
          (head c = .U ∧ tail c ≠ .dead) := by
        intro c
        simp only [BipartiteStep, reduceCtorEq, false_and, false_or, true_and]
        constructor
        · intro ⟨_, ht, hh⟩; exact ⟨hh, ht⟩
        · intro ⟨hh, ht⟩
          refine ⟨fun hcs => ?_, ht, hh⟩
          subst hcs; rw [hs_dead] at hh; cases hh
      have hsum := sum_subtype_by_head_fixed head tail .U
        (fun c : α => c ≠ s ∧ tail c ≠ .dead ∧ BipartiteStep (tail s) (head c))
        (coreKUV ((sigOf head tail).uu - 1) (sigOf head tail).uv
          (sigOf head tail).vu (sigOf head tail).vv
          false (decide ((sigOf head tail).ut = 1)))
        (coreKUV (sigOf head tail).uu ((sigOf head tail).uv - 1)
          (sigOf head tail).vu (sigOf head tail).vv
          true (decide ((sigOf head tail).ut = 1)))
        (by simpa [hts] using hP)
      rw [hsum]
      simp only [sigOf]
      ring

/-- Stage-3 count when `su + sv = 1` and `ut + vt ≤ 1` (and no `(dead, dead)` component). -/
theorem card_gluingList_withStart {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType)
    (hnd : ∀ c : α, ¬(head c = .dead ∧ tail c = .dead))
    (hstart : (sigOf head tail).su + (sigOf head tail).sv = 1)
    (hend : (sigOf head tail).ut + (sigOf head tail).vt ≤ 1) :
    Fintype.card (GluingList head tail) =
      closeWithStart (sigOf head tail).uu (sigOf head tail).uv
        (sigOf head tail).vu (sigOf head tail).vv
        (decide ((sigOf head tail).sv = 1))
        (sigOf head tail).ut (sigOf head tail).vt := by
  unfold closeWithStart
  by_cases hutvt : (sigOf head tail).ut + (sigOf head tail).vt = 0
  · simp only [hutvt, ↓reduceIte]
    by_cases hmid :
        (sigOf head tail).uu + (sigOf head tail).uv +
          (sigOf head tail).vu + (sigOf head tail).vv = 0
    · simp only [hmid, ↓reduceIte]
      have hcard : Fintype.card α = 1 := by
        have ht := totalComps_eq_card head tail hnd
        unfold State8.totalComps at ht
        omega
      exact card_gluingList_one head tail hcard
    · simp only [hmid, ↓reduceIte]
      have hcard_ge : 2 ≤ Fintype.card α := by
        have ht := totalComps_eq_card head tail hnd
        unfold State8.totalComps at ht
        omega
      have htail_ne : ∀ c : α, tail c ≠ .dead :=
        tail_ne_dead_of_ut_add_vt_eq_zero head tail hnd hutvt
      obtain ⟨s, hs_dead, _⟩ := exists_unique_of_su_add_sv_eq_one head tail hnd hstart
      let β := {c : α // head c ≠ .dead}
      let key : GluingList head tail → β := fun l =>
        have hlen : 2 ≤ l.val.length := by
          rw [gluingList_length l]; exact hcard_ge
        have hne : l.val ≠ [] := List.ne_nil_of_length_pos (by omega)
        let z : α := l.val.getLast hne
        have hz : head z ≠ .dead := by
          intro hz_dead
          have hfirst : l.val.head? = some z :=
            isChain_bipartite_head_dead l.property.2.2 (List.getLast_mem hne) hz_dead
          have h0 : l.val[0]'(by omega) = z := by
            have h := List.head?_eq_getElem? (l := l.val)
            rw [hfirst, List.getElem?_eq_getElem (by omega)] at h
            exact Option.some.inj h.symm
          have hlast_eq : l.val[l.val.length - 1]'(by omega) = z := by
            simp [z, List.getLast_eq_getElem]
          have := (List.Nodup.getElem_inj_iff l.property.1).mp (h0.trans hlast_eq.symm)
          omega
        ⟨z, hz⟩
      have hpart :
          Fintype.card (GluingList head tail) =
            ∑ b : β, Fintype.card {l : GluingList head tail // key l = b} := by
        calc Fintype.card (GluingList head tail)
            = Fintype.card (Σ b : β, {l : GluingList head tail // key l = b}) :=
                (Fintype.card_congr (Equiv.sigmaFiberEquiv key)).symm
          _ = ∑ b : β, Fintype.card {l : GluingList head tail // key l = b} :=
                Fintype.card_sigma
      have hfiber : ∀ b : β,
          Fintype.card {l : GluingList head tail // key l = b} =
            Fintype.card (GluingList head (Function.update tail b.val .dead)) := by
        intro b
        let tail' : α → EndType := Function.update tail b.val .dead
        refine (Fintype.card_congr ?_).symm
        refine
          { toFun := fun l =>
              have hlen : 2 ≤ l.val.length := by
                rw [gluingList_length l]; exact hcard_ge
              have hne : l.val ≠ [] := List.ne_nil_of_length_pos (by omega)
              have hlast : l.val.getLast? = some b.val :=
                isChain_bipartite_tail_dead l.property.2.2 (l.property.2.1 b.val)
                  (Function.update_self b.val EndType.dead tail)
              have hc : l.val.IsChain (fun x y => BipartiteStep (tail x) (head y)) :=
                (isChain_congr_tail_last l.property.1 hlast
                  (fun x hx => Function.update_of_ne hx EndType.dead tail)).mpr l.property.2.2
              ⟨⟨l.val, l.property.1, l.property.2.1, hc⟩, by
                apply Subtype.ext
                have hgl := List.getLast?_eq_some_getLast hne
                rw [hgl] at hlast
                exact Option.some.inj hlast⟩
            invFun := fun ⟨l, hkey⟩ =>
              have hlen : 2 ≤ l.val.length := by
                rw [gluingList_length l]; exact hcard_ge
              have hne : l.val ≠ [] := List.ne_nil_of_length_pos (by omega)
              have hlast : l.val.getLast? = some b.val := by
                have hgl := List.getLast?_eq_some_getLast hne
                have hkb : l.val.getLast hne = b.val := congrArg Subtype.val hkey
                rw [hgl, hkb]
              have hc' : l.val.IsChain (fun x y => BipartiteStep (tail' x) (head y)) :=
                (isChain_congr_tail_last l.property.1 hlast
                  (fun x hx => Function.update_of_ne hx EndType.dead tail)).mp l.property.2.2
              ⟨l.val, l.property.1, l.property.2.1, hc'⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      let f : EndType → EndType → ℕ := fun h t =>
        match h, t with
        | .U, .U => coreKUV ((sigOf head tail).uu - 1) (sigOf head tail).uv
            (sigOf head tail).vu (sigOf head tail).vv (decide ((sigOf head tail).sv = 1)) true
        | .U, .V => coreKUV (sigOf head tail).uu ((sigOf head tail).uv - 1)
            (sigOf head tail).vu (sigOf head tail).vv (decide ((sigOf head tail).sv = 1)) true
        | .V, .U => coreKUV (sigOf head tail).uu (sigOf head tail).uv
            ((sigOf head tail).vu - 1) (sigOf head tail).vv (decide ((sigOf head tail).sv = 1)) false
        | .V, .V => coreKUV (sigOf head tail).uu (sigOf head tail).uv
            (sigOf head tail).vu ((sigOf head tail).vv - 1) (decide ((sigOf head tail).sv = 1)) false
        | _, _ => 0
      have heval : ∀ b : β,
          Fintype.card {l : GluingList head tail // key l = b} = f (head b.val) (tail b.val) := by
        intro b
        rw [hfiber b]
        let tail' : α → EndType := Function.update tail b.val .dead
        have hhb_ne : head b.val ≠ .dead := b.property
        have htb_ne : tail b.val ≠ .dead := htail_ne b.val
        have hnd' : ∀ x : α, ¬(head x = .dead ∧ tail' x = .dead) := by
          intro x ⟨hhx, htx⟩
          by_cases hxb : x = b.val
          · subst hxb; exact hhb_ne hhx
          · dsimp only [tail'] at htx
            rw [Function.update_of_ne hxb] at htx
            exact hnd x ⟨hhx, htx⟩
        have hcp : ∀ h t : EndType,
            countPair head tail' h t =
              if h = head b.val ∧ t = tail b.val then countPair head tail h t - 1
              else if h = head b.val ∧ t = .dead then countPair head tail h t + 1
              else countPair head tail h t :=
          fun h t => countPair_update_tail head tail b.val EndType.dead htb_ne h t
        have hsu' : (sigOf head tail').su = (sigOf head tail).su := by
          simp only [sigOf, hcp, reduceCtorEq, and_false, ↓reduceIte]
          have hne : ¬(EndType.dead = head b.val ∧ EndType.U = tail b.val) :=
            fun h => hhb_ne h.1.symm
          simp [hne]
        have hsv' : (sigOf head tail').sv = (sigOf head tail).sv := by
          simp only [sigOf, hcp, reduceCtorEq, and_false, ↓reduceIte]
          have hne : ¬(EndType.dead = head b.val ∧ EndType.V = tail b.val) :=
            fun h => hhb_ne h.1.symm
          simp [hne]
        have hstart' : (sigOf head tail').su + (sigOf head tail').sv = 1 := by
          rw [hsu', hsv']; exact hstart
        have hut0 : (sigOf head tail).ut = 0 := by omega
        have hvt0 : (sigOf head tail).vt = 0 := by omega
        have hut' : (sigOf head tail').ut = if head b.val = .U then 1 else 0 := by
          have hne : ¬(EndType.U = head b.val ∧ EndType.dead = tail b.val) :=
            fun h => htb_ne h.2.symm
          simp only [sigOf, hcp, hne, ↓reduceIte, and_true]
          cases hhb : head b.val <;> simp_all [sigOf]
        have hvt' : (sigOf head tail').vt = if head b.val = .V then 1 else 0 := by
          have hne : ¬(EndType.V = head b.val ∧ EndType.dead = tail b.val) :=
            fun h => htb_ne h.2.symm
          simp only [sigOf, hcp, hne, ↓reduceIte, and_true]
          cases hhb : head b.val <;> simp_all [sigOf]
        have hend' : (sigOf head tail').ut + (sigOf head tail').vt = 1 := by
          rw [hut', hvt']
          cases hhb : head b.val
          · exact absurd hhb hhb_ne
          · simp
          · simp
        have hcore := card_gluingList_core
          ((sigOf head tail').uu + (sigOf head tail').uv +
            (sigOf head tail').vu + (sigOf head tail').vv)
          head tail' hnd' hstart' hend' rfl
        rw [hcore, hsv', hut']
        cases hhb : head b.val <;> cases htb : tail b.val
        · exact absurd hhb hhb_ne
        · exact absurd hhb hhb_ne
        · exact absurd hhb hhb_ne
        · exact absurd htb htb_ne
        · simp [f, sigOf, hcp, hhb, htb]
        · simp [f, sigOf, hcp, hhb, htb]
        · exact absurd htb htb_ne
        · simp [f, sigOf, hcp, hhb, htb]
        · simp [f, sigOf, hcp, hhb, htb]
      rw [hpart]
      simp_rw [heval]
      have hP : ∀ c : α, head c ≠ .dead ↔ head c ≠ .dead ∧ tail c ≠ .dead :=
        fun c => ⟨fun h => ⟨h, htail_ne c⟩, fun h => h.1⟩
      rw [sum_subtype_by_pair head tail (fun c => head c ≠ .dead) f hP]
      simp only [f, mul_ite_zero]
  · simp only [hutvt, ↓reduceIte]
    have hend1 : (sigOf head tail).ut + (sigOf head tail).vt = 1 := by omega
    exact card_gluingList_core
      ((sigOf head tail).uu + (sigOf head tail).uv +
        (sigOf head tail).vu + (sigOf head tail).vv)
      head tail hnd hstart hend1 rfl

/-- Full Stage-3 `K_{U, V}` Eulerian closure theorem in list form over any `Fintype α`. -/
theorem card_gluingList_eq_closeKUV {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType)
    (hpos : 0 < Fintype.card α)
    (hnd : ∀ c : α, ¬(head c = .dead ∧ tail c = .dead))
    (hstart : (sigOf head tail).su + (sigOf head tail).sv ≤ 1)
    (hend : (sigOf head tail).ut + (sigOf head tail).vt ≤ 1) :
    Fintype.card (GluingList head tail) = closeKUV (sigOf head tail) := by
  have htot : (sigOf head tail).totalComps = Fintype.card α := totalComps_eq_card head tail hnd
  have htot_ne : (sigOf head tail).totalComps ≠ 0 := by omega
  unfold closeKUV
  simp only [htot_ne, ↓reduceIte]
  by_cases hsusv : (sigOf head tail).su + (sigOf head tail).sv = 0
  · simp only [hsusv, ↓reduceIte]
    by_cases htot1 : (sigOf head tail).totalComps = 1
    · simp only [htot1, ↓reduceIte]
      exact card_gluingList_one head tail (by omega)
    · simp only [htot1, ↓reduceIte]
      have hcard_ge : 2 ≤ Fintype.card α := by omega
      have hhead_ne : ∀ c : α, head c ≠ .dead :=
        head_ne_dead_of_su_add_sv_eq_zero head tail hnd hsusv
      let β := {c : α // tail c ≠ .dead}
      let key : GluingList head tail → β := fun l =>
        have hlen : 2 ≤ l.val.length := by
          rw [gluingList_length l]; exact hcard_ge
        have hne : l.val ≠ [] := List.ne_nil_of_length_pos (by omega)
        let a : α := l.val.head hne
        have ha : tail a ≠ .dead := by
          intro ha_dead
          have hlast : l.val.getLast? = some a :=
            isChain_bipartite_tail_dead l.property.2.2 (List.head_mem hne) ha_dead
          have h0 : l.val[0]'(by omega) = a := by
            simp [a, List.head_eq_getElem]
          have hlast_idx : l.val[l.val.length - 1]'(by omega) = a := by
            have h := List.getLast?_eq_getElem? (l := l.val)
            rw [hlast, List.getElem?_eq_getElem (by omega)] at h
            exact Option.some.inj h.symm
          have := (List.Nodup.getElem_inj_iff l.property.1).mp (h0.trans hlast_idx.symm)
          omega
        ⟨a, ha⟩
      have hpart :
          Fintype.card (GluingList head tail) =
            ∑ b : β, Fintype.card {l : GluingList head tail // key l = b} := by
        calc Fintype.card (GluingList head tail)
            = Fintype.card (Σ b : β, {l : GluingList head tail // key l = b}) :=
                (Fintype.card_congr (Equiv.sigmaFiberEquiv key)).symm
          _ = ∑ b : β, Fintype.card {l : GluingList head tail // key l = b} :=
                Fintype.card_sigma
      have hfiber : ∀ b : β,
          Fintype.card {l : GluingList head tail // key l = b} =
            Fintype.card (GluingList (Function.update head b.val .dead) tail) := by
        intro b
        let head' : α → EndType := Function.update head b.val .dead
        refine (Fintype.card_congr ?_).symm
        refine
          { toFun := fun l =>
              have hlen : 2 ≤ l.val.length := by
                rw [gluingList_length l]; exact hcard_ge
              have hne : l.val ≠ [] := List.ne_nil_of_length_pos (by omega)
              have hfirst : l.val.head? = some b.val :=
                isChain_bipartite_head_dead l.property.2.2 (l.property.2.1 b.val)
                  (Function.update_self b.val EndType.dead head)
              have hc : l.val.IsChain (fun x y => BipartiteStep (tail x) (head y)) := by
                cases hl : l.val with
                | nil => exact absurd hl hne
                | cons a t =>
                  have hab : a = b.val := by simpa [hl] using hfirst
                  subst hab
                  have hnd_t : b.val ∉ t := (List.nodup_cons.mp (hl ▸ l.property.1)).1
                  have hcongr : ∀ y : α, y ∈ t → head' y = head y := fun y hy => by
                    have hyb : y ≠ b.val := fun h => hnd_t (h ▸ hy)
                    simp [head', hyb]
                  exact (isChain_congr_head_first hcongr).mpr (hl ▸ l.property.2.2)
              ⟨⟨l.val, l.property.1, l.property.2.1, hc⟩, by
                apply Subtype.ext
                have hhd := List.head?_eq_some_head hne
                rw [hhd] at hfirst
                exact Option.some.inj hfirst⟩
            invFun := fun ⟨l, hkey⟩ =>
              have hlen : 2 ≤ l.val.length := by
                rw [gluingList_length l]; exact hcard_ge
              have hne : l.val ≠ [] := List.ne_nil_of_length_pos (by omega)
              have hfirst : l.val.head? = some b.val := by
                have hhd := List.head?_eq_some_head hne
                have hkb : l.val.head hne = b.val := congrArg Subtype.val hkey
                rw [hhd, hkb]
              have hc' : l.val.IsChain (fun x y => BipartiteStep (tail x) (head' y)) := by
                cases hl : l.val with
                | nil => exact absurd hl hne
                | cons a t =>
                  have hab : a = b.val := by simpa [hl] using hfirst
                  subst hab
                  have hnd_t : b.val ∉ t := (List.nodup_cons.mp (hl ▸ l.property.1)).1
                  have hcongr : ∀ y : α, y ∈ t → head' y = head y := fun y hy => by
                    have hyb : y ≠ b.val := fun h => hnd_t (h ▸ hy)
                    simp [head', hyb]
                  exact (isChain_congr_head_first hcongr).mp (hl ▸ l.property.2.2)
              ⟨l.val, l.property.1, l.property.2.1, hc'⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      let f : EndType → EndType → ℕ := fun h t =>
        match h, t with
        | .U, .U => closeWithStart ((sigOf head tail).uu - 1) (sigOf head tail).uv
            (sigOf head tail).vu (sigOf head tail).vv false
            (sigOf head tail).ut (sigOf head tail).vt
        | .U, .V => closeWithStart (sigOf head tail).uu ((sigOf head tail).uv - 1)
            (sigOf head tail).vu (sigOf head tail).vv true
            (sigOf head tail).ut (sigOf head tail).vt
        | .V, .U => closeWithStart (sigOf head tail).uu (sigOf head tail).uv
            ((sigOf head tail).vu - 1) (sigOf head tail).vv false
            (sigOf head tail).ut (sigOf head tail).vt
        | .V, .V => closeWithStart (sigOf head tail).uu (sigOf head tail).uv
            (sigOf head tail).vu ((sigOf head tail).vv - 1) true
            (sigOf head tail).ut (sigOf head tail).vt
        | _, _ => 0
      have heval : ∀ b : β,
          Fintype.card {l : GluingList head tail // key l = b} = f (head b.val) (tail b.val) := by
        intro b
        rw [hfiber b]
        let head' : α → EndType := Function.update head b.val .dead
        have hhb_ne : head b.val ≠ .dead := hhead_ne b.val
        have htb_ne : tail b.val ≠ .dead := b.property
        have hnd' : ∀ x : α, ¬(head' x = .dead ∧ tail x = .dead) := by
          intro x ⟨hhx, htx⟩
          by_cases hxb : x = b.val
          · subst hxb; exact htb_ne htx
          · dsimp only [head'] at hhx
            rw [Function.update_of_ne hxb] at hhx
            exact hnd x ⟨hhx, htx⟩
        have hcp : ∀ h t : EndType,
            countPair head' tail h t =
              if h = head b.val ∧ t = tail b.val then countPair head tail h t - 1
              else if h = .dead ∧ t = tail b.val then countPair head tail h t + 1
              else countPair head tail h t :=
          fun h t => countPair_update_head head tail b.val EndType.dead hhb_ne h t
        have hut' : (sigOf head' tail).ut = (sigOf head tail).ut := by
          simp only [sigOf, hcp, reduceCtorEq, false_and, ↓reduceIte]
          have hne : ¬(EndType.U = head b.val ∧ EndType.dead = tail b.val) :=
            fun h => htb_ne h.2.symm
          simp [hne]
        have hvt' : (sigOf head' tail).vt = (sigOf head tail).vt := by
          simp only [sigOf, hcp, reduceCtorEq, false_and, ↓reduceIte]
          have hne : ¬(EndType.V = head b.val ∧ EndType.dead = tail b.val) :=
            fun h => htb_ne h.2.symm
          simp [hne]
        have hend' : (sigOf head' tail).ut + (sigOf head' tail).vt ≤ 1 := by
          rw [hut', hvt']; exact hend
        have hsu0 : (sigOf head tail).su = 0 := by omega
        have hsv0 : (sigOf head tail).sv = 0 := by omega
        have hsu' : (sigOf head' tail).su = if tail b.val = .U then 1 else 0 := by
          have hne : ¬(EndType.dead = head b.val ∧ EndType.U = tail b.val) :=
            fun h => hhb_ne h.1.symm
          simp only [sigOf, hcp, hne, ↓reduceIte, true_and]
          cases htb : tail b.val <;> simp_all [sigOf]
        have hsv' : (sigOf head' tail).sv = if tail b.val = .V then 1 else 0 := by
          have hne : ¬(EndType.dead = head b.val ∧ EndType.V = tail b.val) :=
            fun h => hhb_ne h.1.symm
          simp only [sigOf, hcp, hne, ↓reduceIte, true_and]
          cases htb : tail b.val <;> simp_all [sigOf]
        have hstart' : (sigOf head' tail).su + (sigOf head' tail).sv = 1 := by
          rw [hsu', hsv']
          cases htb : tail b.val
          · exact absurd htb htb_ne
          · simp
          · simp
        rw [card_gluingList_withStart head' tail hnd' hstart' hend', hsv', hut', hvt']
        cases hhb : head b.val <;> cases htb : tail b.val
        · exact absurd hhb hhb_ne
        · exact absurd hhb hhb_ne
        · exact absurd hhb hhb_ne
        · exact absurd htb htb_ne
        · simp [f, sigOf, hcp, hhb, htb]
        · simp [f, sigOf, hcp, hhb, htb]
        · exact absurd htb htb_ne
        · simp [f, sigOf, hcp, hhb, htb]
        · simp [f, sigOf, hcp, hhb, htb]
      rw [hpart]
      simp_rw [heval]
      have hP : ∀ c : α, tail c ≠ .dead ↔ head c ≠ .dead ∧ tail c ≠ .dead :=
        fun c => ⟨fun h => ⟨hhead_ne c, h⟩, fun h => h.2⟩
      rw [sum_subtype_by_pair head tail (fun c => tail c ≠ .dead) f hP]
      simp only [f, mul_ite_zero]
  · simp only [hsusv, ↓reduceIte]
    have hstart1 : (sigOf head tail).su + (sigOf head tail).sv = 1 := by omega
    exact card_gluingList_withStart head tail hnd hstart1 hend

/-! ### Main Public Theorems -/

/-- Unconditional `Fintype.card α = 1` case for `ValidGluingOf` (including `(dead, dead)`). -/
theorem card_validGluingOf_one {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType) (hcard : Fintype.card α = 1) :
    Fintype.card (ValidGluingOf head tail) = 1 := by
  rw [Fintype.card_congr (validGluingOfEquivGluingList head tail)]
  exact card_gluingList_one head tail hcard

/-- Main Stage-3 `K_{U, V}` directed Eulerian closure theorem over any `Fintype α`. -/
theorem card_validGluingOf_eq_closeKUV {α : Type u} [Fintype α] [DecidableEq α]
    (head tail : α → EndType)
    (hpos : 0 < Fintype.card α)
    (hnd : ∀ c : α, ¬(head c = .dead ∧ tail c = .dead))
    (hstart : (sigOf head tail).su + (sigOf head tail).sv ≤ 1)
    (hend : (sigOf head tail).ut + (sigOf head tail).vt ≤ 1) :
    Fintype.card (ValidGluingOf head tail) = closeKUV (sigOf head tail) := by
  rw [Fintype.card_congr (validGluingOfEquivGluingList head tail)]
  exact card_gluingList_eq_closeKUV head tail hpos hnd hstart hend

/-- Unconditional `k = 1` case for `ValidGluing` on `Fin 1` (including `(dead, dead)`). -/
theorem card_validGluing_one (head tail : Fin 1 → EndType) :
    Fintype.card (ValidGluing head tail) = 1 := by
  rw [Fintype.card_congr (validGluingEquivValidGluingOf head tail)]
  exact card_validGluingOf_one head tail (Fintype.card_fin 1)

/-- Main Stage-3 `K_{U, V}` directed Eulerian closure theorem on `Fin k`:
for any `k > 0` labeled components with no `(dead, dead)` component, `su + sv ≤ 1`,
and `ut + vt ≤ 1`, the number of valid bipartite gluings equals `closeKUV (sigOf head tail)`. -/
theorem card_validGluing_eq_closeKUV {k : ℕ} (head tail : Fin k → EndType)
    (hk : 0 < k)
    (hnd : ∀ c : Fin k, ¬(head c = .dead ∧ tail c = .dead))
    (hstart : (sigOf head tail).su + (sigOf head tail).sv ≤ 1)
    (hend : (sigOf head tail).ut + (sigOf head tail).vt ≤ 1) :
    Fintype.card (ValidGluing head tail) = closeKUV (sigOf head tail) := by
  rw [Fintype.card_congr (validGluingEquivValidGluingOf head tail)]
  exact card_validGluingOf_eq_closeKUV head tail (by simpa using hk) hnd hstart hend

/-- Combined form also covering a single `(dead, dead)` component when `k = 1`. -/
theorem card_validGluing_eq_closeKUV_or_one {k : ℕ} (head tail : Fin k → EndType)
    (hk : 0 < k)
    (hnd : k = 1 ∨ ∀ c : Fin k, ¬(head c = .dead ∧ tail c = .dead))
    (hstart : (sigOf head tail).su + (sigOf head tail).sv ≤ 1)
    (hend : (sigOf head tail).ut + (sigOf head tail).vt ≤ 1) :
    Fintype.card (ValidGluing head tail) = if k = 1 then 1 else closeKUV (sigOf head tail) := by
  split_ifs with h1
  · subst h1
    exact card_validGluing_one head tail
  · rcases hnd with rfl | hnd'
    · exact absurd rfl h1
    · exact card_validGluing_eq_closeKUV head tail hk hnd' hstart hend


end A179967EulerClosure
