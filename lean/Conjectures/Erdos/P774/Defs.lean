import Mathlib

namespace Conjectures.Erdos.P774

structure Params where
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1
  A : Finset ℕ
  hn : 0 < A.card

namespace Params

variable (P : Params)

noncomputable def m : ℕ := Nat.ceil (32 / P.δ)
noncomputable def b : ℕ := 2 ^ P.m
noncomputable def g : ℕ := 2 * P.m
noncomputable def r : ℕ := P.b ^ 4
def L : ℕ := Nat.log 2 P.A.card + 1

theorem le_delta_mul_m : 32 ≤ P.δ * (P.m : ℝ) := by
  rw [mul_comm, ← div_le_iff₀ P.hδ0]
  exact Nat.le_ceil _

theorem m_ge : 32 ≤ P.m := by
  have h : (32 : ℝ) ≤ P.m := P.le_delta_mul_m.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) P.hδ1)
  exact_mod_cast h

theorem b_ge_pow : 2 ^ 32 ≤ P.b := Nat.pow_le_pow_right (by decide) P.m_ge

theorem b_ge_eight : 8 ≤ P.b := le_trans (by decide : 8 ≤ 2 ^ 32) P.b_ge_pow

theorem b_ge_two : 2 ≤ P.b := le_trans (by decide : 2 ≤ 8) P.b_ge_eight

theorem b_pos : 0 < P.b := lt_of_lt_of_le (by decide : 0 < 2) P.b_ge_two

theorem r_ge_two : 2 ≤ P.r := by
  exact le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_left P.b_ge_two 4)

theorem r_pos : 0 < P.r := lt_of_lt_of_le (by decide : 0 < 2) P.r_ge_two

theorem g_pos : 0 < P.g := Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide : 0 < 32) P.m_ge)

theorem L_pos : 0 < P.L := Nat.succ_pos _

theorem card_lt_pow_L : P.A.card < 2 ^ P.L :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem pow_pred_L_le_card : 2 ^ (P.L - 1) ≤ P.A.card := by
  simp only [L, Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 P.hn.ne'

end Params

noncomputable section

open scoped Classical

abbrev Point (A : Finset ℕ) := { x : ℕ // x ∈ A }
abbrev Layer (P : Params) := Fin P.L
abbrev Bin (P : Params) := Fin (P.L + 1)
abbrev Trial (P : Params) := Fin (2 * P.r)
abbrev Label (P : Params) := Fin P.b
abbrev Color (P : Params) := Fin P.g × Trial P × Label P
abbrev Table (P : Params) := Layer P → Trial P → Point P.A → Label P

theorem pointCard (A : Finset ℕ) : Fintype.card (Point A) = A.card := Fintype.card_coe A

theorem colorCard (P : Params) : Fintype.card (Color P) = 4 * P.m * 2 ^ (5 * P.m) := by
  unfold Color Trial Label
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Params.g, Params.r, Params.b, show 5 * P.m = P.m * 4 + P.m by omega,
    pow_add, pow_mul]
  ring

def IsTernary {A : Finset ℕ} (f : Point A → ℤ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 0 ∨ f x = 1

def supp {A : Finset ℕ} (f : Point A → ℤ) : Finset (Point A) :=
  Finset.univ.filter fun x => f x ≠ 0

@[simp] theorem mem_supp {A : Finset ℕ} {f : Point A → ℤ} {x : Point A} :
    x ∈ supp f ↔ f x ≠ 0 := by simp [supp]

structure Row (P : Params) where
  layer : Layer P
  trial : Trial P
  label : Label P
  f : Point P.A → ℤ
  htern : IsTernary f
  hsupp : (supp f).Nonempty

variable {P : Params}

private def Row.code (row : Row P) : Layer P × Trial P × Label P × (Point P.A → Fin 3) :=
  (row.layer, row.trial, row.label, fun x => ⟨(row.f x + 1).toNat, by
    have := row.htern x
    omega⟩)

private theorem Row.code_injective : Function.Injective (Row.code (P := P)) := by
  rintro ⟨i, t, c, f, hf, hs⟩ ⟨j, u, d, k, hk, he⟩ h
  simp only [Row.code, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  have eq : f = k := by
    funext x
    have hv : (f x + 1).toNat = (k x + 1).toNat := congrArg Fin.val (congrFun h x)
    have := hf x
    have := hk x
    omega
  subst k
  rfl

instance : Fintype (Row P) := Fintype.ofInjective Row.code Row.code_injective

instance : LinearOrder (Row P) :=
  LinearOrder.lift' (Fintype.equivFin (Row P)) (Fintype.equivFin (Row P)).injective

def Jset (P : Params) (i : Layer P) : Finset (Layer P) :=
  Finset.univ.filter fun j => j ≠ i ∧ j.val % P.g = i.val % P.g

def ExtBound (i j : Layer P) (k norm : ℕ) : Prop :=
  if i.val ≤ j.val then norm ≤ 2 ^ (j.val - i.val) * k
  else 2 ^ (i.val - j.val) * norm ≤ k

def HasExtWitness (P : Params) (U : Bin P → Finset (Point P.A)) (i : Layer P)
    (f : Point P.A → ℤ) : Prop :=
  ∃ p : Layer P → Point P.A → ℤ,
    (∀ j ∈ Jset P i, (∀ y, p j y ≠ 0 → y ∈ U j.castSucc) ∧
      ExtBound i j (supp f).card (∑ y ∈ U j.castSucc, (p j y).natAbs)) ∧
    (∑ x ∈ supp f, f x * (x.val : ℤ)) +
      ∑ j ∈ Jset P i, ∑ y ∈ U j.castSucc, p j y * (y.val : ℤ) = 0

structure State (P : Params) where
  arr : Bin P → List (Point P.A)
  live : Layer P → Trial P → Finset (Point P.A)

def U (st : State P) (j : Bin P) : Finset (Point P.A) := (st.arr j).toFinset

def pop (st : State P) (i : Layer P) : Finset (Point P.A) := U st i.castSucc \ U st i.succ

def liveTrials (st : State P) (i : Layer P) (x : Point P.A) : Finset (Trial P) :=
  Finset.univ.filter fun t => x ∈ st.live i t

def isProtected (st : State P) (i : Layer P) (x : Point P.A) : Prop :=
  x ∈ pop st i ∧ (liveTrials st i x).card ≤ P.r

def protectedSet (st : State P) (i : Layer P) : Finset (Point P.A) :=
  (pop st i).filter fun x => (liveTrials st i x).card ≤ P.r

def initState (P : Params) : State P where
  arr j := if j.val = 0 then Finset.univ.sort (· ≤ ·) else []
  live i _ := if i.val = 0 then Finset.univ else ∅

def Eligible (P : Params) (C : Table P) (st : State P) (row : Row P) : Prop :=
  (∀ x ∈ supp row.f, x ∈ pop st row.layer ∧ x ∈ st.live row.layer row.trial ∧
    C row.layer row.trial x = row.label) ∧ HasExtWitness P (U st) row.layer row.f

def isTransferStep (P : Params) (st : State P) (row : Row P) : Prop :=
  (supp row.f).card ≤ P.b ^ 2 * (supp row.f ∩ protectedSet st row.layer).card

def moved (st : State P) (row : Row P) : Finset (Point P.A) :=
  if isTransferStep P st row then supp row.f ∩ protectedSet st row.layer else ∅

def incoming (st : State P) (row : Row P) (j : Bin P) : Finset (Point P.A) :=
  if row.layer.succ = j then moved st row else ∅

def cancelled (st : State P) (row : Row P) (i : Layer P) : Finset (Point P.A) :=
  if row.layer = i then supp row.f \ protectedSet st i else ∅

def applyRow (P : Params) (st : State P) (row : Row P) : State P where
  arr j := st.arr j ++ (incoming st row j).sort (· ≤ ·)
  live i t := ((st.live i t \ incoming st row i.succ) \
    (if t = row.trial then cancelled st row i else ∅)) ∪ incoming st row i.castSucc

def nextStep (P : Params) (C : Table P) (st : State P) : Option (Row P × State P) :=
  let rows := Finset.univ.filter (Eligible P C st)
  if h : rows.Nonempty then
    let row := rows.min' h
    some (row, applyRow P st row)
  else none

def maxSteps (P : Params) : ℕ := 2 * P.r * P.A.card * P.L

def runTrace (P : Params) (C : Table P) : ℕ → State P → List (Row P × State P) × State P
  | 0, st => ([], st)
  | n + 1, st =>
    match nextStep P C st with
    | none => ([], st)
    | some (row, after) =>
      let tail := runTrace P C n after
      ((row, st) :: tail.1, tail.2)

def finalTrace (P : Params) (C : Table P) := (runTrace P C (maxSteps P + 1) (initState P)).1

def finalState (P : Params) (C : Table P) := (runTrace P C (maxSteps P + 1) (initState P)).2

def potential (P : Params) (st : State P) : ℕ :=
  ∑ i : Layer P, ((Finset.univ \ U st i.castSucc).card * (2 * P.r) +
    ∑ t : Trial P, (st.live i t).card)

end

end Conjectures.Erdos.P774
