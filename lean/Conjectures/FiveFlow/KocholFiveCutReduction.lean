import Mathlib
import Conjectures.FiveFlow.BoundaryFlowSpan
import Conjectures.FiveFlow.ThreeAndFourCutReduction


namespace KocholFiveCutAux

open scoped BigOperators

abbrev K : Type := ZMod 5

def BI (n m : ℕ) (t h : Fin m → Fin n) (f : Fin m → K) (x : Fin n) : K :=
  ∑ e : Fin m, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))

def Full (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
  ∃ f : Fin m → K, (∀ v : Fin n, BI n m t h f v = (0 : K)) ∧ ∀ e : Fin m, f e ≠ (0 : K)

def Cut (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin m)).filter (fun e : Fin m => ¬ (t e ∈ S ↔ h e ∈ S))

def Closed (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
  ∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 1

def Deg (n m : ℕ) (t h : Fin m → Fin n) (v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => t e = v)).card +
  ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => h e = v)).card

def Cubic (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
  ∀ v : Fin n, Deg n m t h v = 3

def Circ2 (n m : ℕ) (t h : Fin m → Fin n) (g : Fin m → ZMod 2) : Prop :=
  ∀ v : Fin n, (∑ e : Fin m, ((if t e = v then g e else (0 : ZMod 2)) +
    (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)

def HasCycle (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Prop :=
  ∃ g : Fin m → ZMod 2, (∃ e : Fin m, g e ≠ (0 : ZMod 2)) ∧
    (∀ e : Fin m, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 n m t h g

def CycConn (n m : ℕ) (k : ℕ) (t h : Fin m → Fin n) : Prop :=
  ∀ S : Finset (Fin n), HasCycle n m t h S →
    HasCycle n m t h ((Finset.univ : Finset (Fin n)) \ S) → k ≤ (Cut n m t h S).card

def GirthGe (n m : ℕ) (k : ℕ) (t h : Fin m → Fin n) : Prop :=
  ∀ g : Fin m → ZMod 2, Circ2 n m t h g → (∃ e : Fin m, g e ≠ (0 : ZMod 2)) →
    k ≤ ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => g e ≠ (0 : ZMod 2))).card

def EdgesIn (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin m)).filter (fun e : Fin m => t e ∈ S ∧ h e ∈ S)

/-! ## Section 1: Elementary graph, degree, circulation, and cut lemmas -/

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

lemma circ2_of_even_deg {n m : ℕ} {t h : Fin m → Fin n} (A : Finset (Fin m))
    (hEven : ∀ v : Fin n, Even ((A.filter (fun e => t e = v)).card +
      (A.filter (fun e => h e = v)).card)) :
    Circ2 n m t h (fun e => if e ∈ A then 1 else 0) := by
  intro v
  have hsum : (∑ e : Fin m, ((if t e = v then (if e ∈ A then (1 : ZMod 2) else 0) else 0) +
      (if h e = v then (if e ∈ A then (1 : ZMod 2) else 0) else 0))) =
      (((A.filter (fun e => t e = v)).card + (A.filter (fun e => h e = v)).card : ℕ) : ZMod 2) := by
    rw [Finset.sum_add_distrib]
    push_cast
    congr 1
    · rw [Finset.card_filter, Nat.cast_sum]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun e he => ?_
        by_cases ht : t e = v <;> simp [he, ht]
      · intro e _ he
        simp [he]
    · rw [Finset.card_filter, Nat.cast_sum]
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun e he => ?_
        by_cases hh : h e = v <;> simp [he, hh]
      · intro e _ he
        simp [he]
  rw [hsum]
  rcases hEven v with ⟨k, hk⟩
  rw [hk]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  ring_nf
  simp [h2]

lemma girth_ge_of_even_deg {n m k : ℕ} {t h : Fin m → Fin n}
    (hG : GirthGe n m k t h) (A : Finset (Fin m)) (hA : A.Nonempty)
    (hEven : ∀ v : Fin n, Even ((A.filter (fun e => t e = v)).card +
      (A.filter (fun e => h e = v)).card)) :
    k ≤ A.card := by
  let g : Fin m → ZMod 2 := fun e => if e ∈ A then 1 else 0
  have hCirc : Circ2 n m t h g := circ2_of_even_deg A hEven
  obtain ⟨e₀, he₀⟩ := hA
  have hne : ∃ e, g e ≠ 0 := ⟨e₀, by simp [g, he₀]⟩
  have hle := hG g hCirc hne
  have hsupp : (Finset.univ.filter (fun e => g e ≠ 0)) = A := by
    ext e
    simp [g]
  rwa [hsupp] at hle

lemma no_loop_of_girth {n m k : ℕ} {t h : Fin m → Fin n}
    (hG : GirthGe n m k t h) (hk : 2 ≤ k) (e : Fin m) : t e ≠ h e := by
  intro heq
  have hle : k ≤ ({e} : Finset (Fin m)).card := by
    apply girth_ge_of_even_deg hG {e} (Finset.singleton_nonempty e)
    intro v
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_singleton, Finset.sum_singleton]
    by_cases hv : t e = v
    · have hh : h e = v := heq.symm.trans hv
      simp [hv, hh]
    · have hh : h e ≠ v := fun h' => hv (heq.trans h')
      simp [hv, hh]
  simp at hle
  omega

lemma no_parallel_of_girth {n m k : ℕ} {t h : Fin m → Fin n}
    (hG : GirthGe n m k t h) (hk : 3 ≤ k) {e₁ e₂ : Fin m} (hne : e₁ ≠ e₂) :
    ¬ ((t e₁ = t e₂ ∧ h e₁ = h e₂) ∨ (t e₁ = h e₂ ∧ h e₁ = t e₂)) := by
  intro hpar
  have hle : k ≤ ({e₁, e₂} : Finset (Fin m)).card := by
    apply girth_ge_of_even_deg hG {e₁, e₂} (by simp)
    intro v
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_pair hne, Finset.sum_pair hne]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact ⟨(if t e₁ = v then 1 else 0) + (if h e₁ = v then 1 else 0), by omega⟩
    · rw [← h1, ← h2]
      exact ⟨(if t e₁ = v then 1 else 0) + (if h e₁ = v then 1 else 0), by omega⟩
  have hc : ({e₁, e₂} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
  omega

def isEnd {n m : ℕ} (t h : Fin m → Fin n) (e : Fin m) (u v : Fin n) : Prop :=
  (t e = u ∧ h e = v) ∨ (t e = v ∧ h e = u)

lemma isEnd_symm {n m : ℕ} {t h : Fin m → Fin n} {e : Fin m} {u v : Fin n}
    (he : isEnd t h e u v) : isEnd t h e v u :=
  he.symm

lemma end_inc_count {n m : ℕ} {t h : Fin m → Fin n} {e : Fin m} {u v w : Fin n}
    (huv : u ≠ v) (he : isEnd t h e u v) :
    (if t e = w then 1 else 0) + (if h e = w then 1 else 0) =
      (if u = w then 1 else 0) + (if v = w then 1 else 0) := by
  rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · subst ht; subst hh; rfl
  · subst ht; subst hh; omega

lemma card_filter_add_eq_sum {n m : ℕ} {t h : Fin m → Fin n} (A : Finset (Fin m)) (w : Fin n) :
    (A.filter (fun e => t e = w)).card + (A.filter (fun e => h e = w)).card =
      ∑ e ∈ A, ((if t e = w then 1 else 0) + (if h e = w then 1 else 0)) := by
  rw [Finset.sum_add_distrib, Finset.card_filter, Finset.card_filter]

lemma no_triangle_of_girth5 {n m : ℕ} {t h : Fin m → Fin n} (hG : GirthGe n m 5 t h)
    {u v w : Fin n} {e₁ e₂ e₃ : Fin m}
    (he₁ : isEnd t h e₁ u v) (he₂ : isEnd t h e₂ v w) (he₃ : isEnd t h e₃ w u) : False := by
  have hnl := no_loop_of_girth hG (by omega)
  have huv : u ≠ v := by intro h; rcases he₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> exact hnl e₁ (by omega)
  have hvw : v ≠ w := by intro h; rcases he₂ with ⟨a, b⟩ | ⟨a, b⟩ <;> exact hnl e₂ (by omega)
  have hwu : w ≠ u := by intro h; rcases he₃ with ⟨a, b⟩ | ⟨a, b⟩ <;> exact hnl e₃ (by omega)
  have h12 : e₁ ≠ e₂ := by
    intro h; subst h
    rcases he₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he₂ with ⟨c, d⟩ | ⟨c, d⟩ <;> simp_all
  have h23 : e₂ ≠ e₃ := by
    intro h; subst h
    rcases he₂ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he₃ with ⟨c, d⟩ | ⟨c, d⟩ <;> simp_all
  have h13 : e₁ ≠ e₃ := by
    intro h; subst h
    rcases he₁ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases he₃ with ⟨c, d⟩ | ⟨c, d⟩ <;> simp_all
  have hle : 5 ≤ ({e₁, e₂, e₃} : Finset (Fin m)).card := by
    apply girth_ge_of_even_deg hG {e₁, e₂, e₃} (by simp)
    intro x
    rw [card_filter_add_eq_sum]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    rw [end_inc_count huv he₁, end_inc_count hvw he₂, end_inc_count hwu he₃]
    exact ⟨(if u = x then 1 else 0) + (if v = x then 1 else 0) + (if w = x then 1 else 0), by omega⟩
  have hc : ({e₁, e₂, e₃} : Finset (Fin m)).card ≤ 3 := by
    calc ({e₁, e₂, e₃} : Finset (Fin m)).card
        ≤ ({e₂, e₃} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
  omega

lemma no_four_cycle_of_girth5 {n m : ℕ} {t h : Fin m → Fin n} (hG : GirthGe n m 5 t h)
    {u v w x : Fin n} (huv : u ≠ v) (hvw : v ≠ w) (hwx : w ≠ x) (hxu : x ≠ u)
    (huw : u ≠ w) (hvx : v ≠ x)
    {e₁ e₂ e₃ e₄ : Fin m}
    (he₁ : isEnd t h e₁ u v) (he₂ : isEnd t h e₂ v w)
    (he₃ : isEnd t h e₃ w x) (he₄ : isEnd t h e₄ x u) : False := by
  have h12 : e₁ ≠ e₂ := by
    intro h; subst h; rcases he₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  have h13 : e₁ ≠ e₃ := by
    intro h; subst h; rcases he₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he₃ with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  have h14 : e₁ ≠ e₄ := by
    intro h; subst h; rcases he₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he₄ with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  have h23 : e₂ ≠ e₃ := by
    intro h; subst h; rcases he₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he₃ with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  have h24 : e₂ ≠ e₄ := by
    intro h; subst h; rcases he₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he₄ with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  have h34 : e₃ ≠ e₄ := by
    intro h; subst h; rcases he₃ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he₄ with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  have hle : 5 ≤ ({e₁, e₂, e₃, e₄} : Finset (Fin m)).card := by
    apply girth_ge_of_even_deg hG {e₁, e₂, e₃, e₄} (by simp)
    intro y
    rw [card_filter_add_eq_sum]
    rw [Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
    rw [end_inc_count huv he₁, end_inc_count hvw he₂, end_inc_count hwx he₃, end_inc_count hxu he₄]
    exact ⟨(if u = y then 1 else 0) + (if v = y then 1 else 0) +
      (if w = y then 1 else 0) + (if x = y then 1 else 0), by omega⟩
  have hc : ({e₁, e₂, e₃, e₄} : Finset (Fin m)).card ≤ 4 := by
    calc ({e₁, e₂, e₃, e₄} : Finset (Fin m)).card
        ≤ ({e₂, e₃, e₄} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({e₃, e₄} : Finset (Fin m)).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ (2 + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
  omega

lemma deg_eq_inc_card {n m : ℕ} {t h : Fin m → Fin n}
    (hnl : ∀ e, t e ≠ h e) (v : Fin n) :
    Deg n m t h v = (Finset.univ.filter (fun e : Fin m => t e = v ∨ h e = v)).card := by
  unfold Deg
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp
  · rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
    exact hnl e (he1.trans he2.symm)

lemma handshaking_subset {n m : ℕ} {t h : Fin m → Fin n} (S : Finset (Fin n)) :
    (∑ v ∈ S, Deg n m t h v) = 2 * (EdgesIn n m t h S).card + (Cut n m t h S).card := by
  have h1 : (∑ v ∈ S, Deg n m t h v) =
      ∑ e : Fin m, ((if t e ∈ S then (1 : ℕ) else 0) + (if h e ∈ S then (1 : ℕ) else 0)) := by
    simp only [Deg, Finset.card_filter, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    rw [Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun e _ => by simp [Finset.sum_ite_eq']
  rw [h1]
  have h2 : 2 * (EdgesIn n m t h S).card + (Cut n m t h S).card =
      ∑ e : Fin m, (2 * (if t e ∈ S ∧ h e ∈ S then 1 else 0) +
        (if ¬ (t e ∈ S ↔ h e ∈ S) then 1 else 0)) := by
    simp only [EdgesIn, Cut, Finset.card_filter, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h2]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> simp [ht, hh]

lemma cut_compl {n m : ℕ} {t h : Fin m → Fin n} (S : Finset (Fin n)) :
    Cut n m t h (Finset.univ \ S) = Cut n m t h S := by
  ext e
  simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  tauto

lemma circ2_supp_deg_even {n m : ℕ} {t h : Fin m → Fin n} (hnl : ∀ e, t e ≠ h e)
    {g : Fin m → ZMod 2} (hCirc : Circ2 n m t h g) (v : Fin n) :
    Even ((Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card) := by
  let A := Finset.univ.filter (fun e : Fin m => g e ≠ 0)
  have hcard : (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card =
      (A.filter (fun e => t e = v)).card + (A.filter (fun e => h e = v)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp [A, and_or_left]
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hnl e (h1.2.trans h2.2.symm)
  rw [hcard]
  have hmod : (((A.filter (fun e => t e = v)).card + (A.filter (fun e => h e = v)).card : ℕ) : ZMod 2) = 0 := by
    have hEq : (((A.filter (fun e => t e = v)).card + (A.filter (fun e => h e = v)).card : ℕ) : ZMod 2) =
        ∑ e : Fin m, ((if t e = v then g e else 0) + (if h e = v then g e else 0)) := by
      rw [Finset.sum_add_distrib]
      push_cast
      congr 1
      · rw [Finset.card_filter, Nat.cast_sum]
        rw [← Finset.sum_subset (Finset.subset_univ A)]
        · refine Finset.sum_congr rfl fun e he => ?_
          have hg : g e ≠ 0 := (Finset.mem_filter.mp he).2
          have hg1 : g e = 1 := zmod2_eq_one_of_ne_zero hg
          by_cases ht : t e = v <;> simp [hg1, ht]
        · intro e _ he
          have hg : g e = 0 := by
            by_contra hne; exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [hg]
      · rw [Finset.card_filter, Nat.cast_sum]
        rw [← Finset.sum_subset (Finset.subset_univ A)]
        · refine Finset.sum_congr rfl fun e he => ?_
          have hg : g e ≠ 0 := (Finset.mem_filter.mp he).2
          have hg1 : g e = 1 := zmod2_eq_one_of_ne_zero hg
          by_cases hh : h e = v <;> simp [hg1, hh]
        · intro e _ he
          have hg : g e = 0 := by
            by_contra hne; exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [hg]
    rw [hEq]
    exact hCirc v
  rw [ZMod.natCast_eq_zero_iff] at hmod
  exact even_iff_two_dvd.mpr hmod

lemma supp_deg_zero_or_two {n m : ℕ} {t h : Fin m → Fin n}
    (hCub : Cubic n m t h) (hnl : ∀ e, t e ≠ h e)
    {g : Fin m → ZMod 2} (hCirc : Circ2 n m t h g) (v : Fin n) :
    (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card = 0 ∨
    (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card = 2 := by
  have hle : (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card ≤ 3 := by
    rw [← hCub v, deg_eq_inc_card hnl v]
    refine Finset.card_le_card fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.2
  rcases circ2_supp_deg_even hnl hCirc v with ⟨k, hk⟩
  omega

lemma card_ge_five_of_hasCycle {n m : ℕ} {t h : Fin m → Fin n}
    (hCub : Cubic n m t h) (hG5 : GirthGe n m 5 t h)
    {S : Finset (Fin n)} (hCyc : HasCycle n m t h S) :
    5 ≤ S.card := by
  have hnl := no_loop_of_girth hG5 (by omega)
  obtain ⟨g, hne, hsuppS, hCirc⟩ := hCyc
  have hG := hG5 g hCirc hne
  let supp := Finset.univ.filter (fun e : Fin m => g e ≠ 0)
  have hsum : (∑ v ∈ S, (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card) =
      2 * supp.card := by
    have h1 : ∀ v ∈ S,
        (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card =
        ∑ e ∈ supp, ((if t e = v then 1 else 0) + (if h e = v then 1 else 0)) := by
      intro v _
      rw [← card_filter_add_eq_sum]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp [supp, and_or_left]
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hnl e (h1.2.trans h2.2.symm)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ e ∈ supp, (∑ v ∈ S, ((if t e = v then 1 else 0) + (if h e = v then 1 else 0))) = 2 := by
      intro e he
      have hge : g e ≠ 0 := (Finset.mem_filter.mp he).2
      obtain ⟨htS, hhS⟩ := hsuppS e hge
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq', htS, hhS]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : (∑ v ∈ S, (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card) ≤
      ∑ _v ∈ S, 2 := by
    refine Finset.sum_le_sum fun v _ => ?_
    rcases supp_deg_zero_or_two hCub hnl hCirc v with h0 | h2 <;> omega
  rw [hsum, Finset.sum_const, smul_eq_mul] at hle
  change 5 ≤ supp.card at hG
  omega

lemma cut_erase_card {n m : ℕ} {t h : Fin m → Fin n} (hnl : ∀ e, t e ≠ h e)
    (S : Finset (Fin n)) {v : Fin n} (hv : v ∈ S) :
    (Cut n m t h (S.erase v)).card +
      2 * ((Cut n m t h S).filter (fun e => t e = v ∨ h e = v)).card =
    (Cut n m t h S).card + Deg n m t h v := by
  rw [deg_eq_inc_card hnl v]
  simp only [Cut, Finset.card_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hne := hnl e
  by_cases htv : t e = v <;> by_cases hhv : h e = v
  · exact absurd (htv.trans hhv.symm) hne
  · subst htv
    by_cases hhS : h e ∈ S <;> simp [hv, hhv, hhS, hne.symm]
  · subst hhv
    by_cases htS : t e ∈ S <;> simp [hv, htv, htS, hne]
  · by_cases htS : t e ∈ S <;> by_cases hhS : h e ∈ S <;> simp [htv, hhv, htS, hhS]

lemma cut_five_matching {n m : ℕ} {t h : Fin m → Fin n}
    (hCub : Cubic n m t h)
    (hNo2 : ∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 2)
    (hCyc5 : CycConn n m 5 t h)
    (hG5 : GirthGe n m 5 t h)
    {S : Finset (Fin n)} (hCycS : HasCycle n m t h S)
    (hCycSc : HasCycle n m t h (Finset.univ \ S))
    (hCut5 : (Cut n m t h S).card = 5) :
    ∀ v : Fin n, ((Cut n m t h S).filter (fun e => t e = v ∨ h e = v)).card ≤ 1 := by
  have hnl := no_loop_of_girth hG5 (by omega)
  suffices hSide : ∀ (A : Finset (Fin n)), HasCycle n m t h A →
      HasCycle n m t h (Finset.univ \ A) → (Cut n m t h A).card = 5 →
      ∀ v ∈ A, ((Cut n m t h A).filter (fun e => t e = v ∨ h e = v)).card ≤ 1 by
    intro v
    by_cases hv : v ∈ S
    · exact hSide S hCycS hCycSc hCut5 v hv
    · have hv' : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      have hScS : Finset.univ \ (Finset.univ \ S) = S := by
        ext x; simp
      have hCut5' : (Cut n m t h (Finset.univ \ S)).card = 5 := by
        rw [cut_compl]; exact hCut5
      have h1 := hSide (Finset.univ \ S) hCycSc (by rwa [hScS]) hCut5' v hv'
      rwa [cut_compl] at h1
  intro A hCycA hCycAc hCutA v hv
  by_contra hgt
  push_neg at hgt
  set c := ((Cut n m t h A).filter (fun e => t e = v ∨ h e = v)).card
  have hc_le : c ≤ 3 := by
    rw [← hCub v, deg_eq_inc_card hnl v]
    refine Finset.card_le_card fun e he => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.2
  have hEq := cut_erase_card hnl A hv
  rw [hCutA, hCub v] at hEq
  have hc_cases : c = 2 ∨ c = 3 := by omega
  rcases hc_cases with hc2 | hc3
  · have hCut4 : (Cut n m t h (A.erase v)).card = 4 := by omega
    -- Show HasCycle (A.erase v): v has only 1 edge inside A, so no edge of g touches v!
    obtain ⟨g, hne, hsuppA, hCirc⟩ := hCycA
    have hCycA' : HasCycle n m t h (A.erase v) := by
      refine ⟨g, hne, ?_, hCirc⟩
      intro e hge
      obtain ⟨htA, hhA⟩ := hsuppA e hge
      have hnotv : t e ≠ v ∧ h e ≠ v := by
        by_contra htouch
        have hinc_pos : 1 ≤ (Finset.univ.filter (fun e' : Fin m => g e' ≠ 0 ∧ (t e' = v ∨ h e' = v))).card := by
          refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, ?_⟩⟩
          tauto
        have hinc_eq2 : (Finset.univ.filter (fun e' : Fin m => g e' ≠ 0 ∧ (t e' = v ∨ h e' = v))).card = 2 := by
          rcases supp_deg_zero_or_two hCub hnl hCirc v with h0 | h2
          · omega
          · exact h2
        -- Those 2 edges are disjoint from the 2 cut edges incident to v, contradicting Deg v = 3!
        let I1 := Finset.univ.filter (fun e' : Fin m => g e' ≠ 0 ∧ (t e' = v ∨ h e' = v))
        let I2 := (Cut n m t h A).filter (fun e' => t e' = v ∨ h e' = v)
        have hdisj : Disjoint I1 I2 := by
          rw [Finset.disjoint_left]
          intro e' h1 h2
          have hge' : g e' ≠ 0 := (Finset.mem_filter.mp h1).2.1
          have hcut' : ¬ (t e' ∈ A ↔ h e' ∈ A) := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          obtain ⟨ht', hh'⟩ := hsuppA e' hge'
          exact hcut' (iff_of_true ht' hh')
        have hsub : I1 ∪ I2 ⊆ Finset.univ.filter (fun e' : Fin m => t e' = v ∨ h e' = v) := by
          intro e' he'
          rcases Finset.mem_union.mp he' with h1 | h2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2.2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩
        have hcard_le := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, ← deg_eq_inc_card hnl v, hCub v] at hcard_le
        have hI1 : I1.card = 2 := hinc_eq2
        have hI2 : I2.card = 2 := hc2
        omega
      exact ⟨Finset.mem_erase.mpr ⟨hnotv.1, htA⟩, Finset.mem_erase.mpr ⟨hnotv.2, hhA⟩⟩
    have hCycAc' : HasCycle n m t h (Finset.univ \ (A.erase v)) := by
      obtain ⟨g, hne, hsuppAc, hCirc⟩ := hCycAc
      refine ⟨g, hne, ?_, hCirc⟩
      intro e hge
      obtain ⟨ht, hh⟩ := hsuppAc e hge
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, not_and] at ht hh ⊢
      exact ⟨fun _ => ht, fun _ => hh⟩
    have h5 := hCyc5 (A.erase v) hCycA' hCycAc'
    omega
  · have hCut2 : (Cut n m t h (A.erase v)).card = 2 := by omega
    exact hNo2 (A.erase v) hCut2

/-! ## Section 2: Eleven-dimensional ZMod 5 flow-space algebraic contradiction -/

def IsPart2 (P : Finset (Finset (Fin 5))) : Prop :=
  (∀ B ∈ P, 2 ≤ B.card) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  (∀ i : Fin 5, ∃ B ∈ P, i ∈ B)

def PartInd (P : Finset (Finset (Fin 5))) (a : Fin 5 → K) : ℤ :=
  if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)

def ValidBdry (a : Fin 5 → K) : Prop :=
  (∀ i : Fin 5, a i ≠ (0 : K)) ∧ (∑ i : Fin 5, a i) = (0 : K)

lemma part2_fin5_classify {P : Finset (Finset (Fin 5))} (hP : IsPart2 P) :
    P = {Finset.univ} ∨ ∃ p q : Fin 5, p < q ∧ P = {{p, q}, Finset.univ \ {p, q}} := by
  obtain ⟨hge2, hdisj, hcov⟩ := hP
  have hbiUnion : P.biUnion id = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact hcov i
  have hsum_card : ∑ B ∈ P, B.card = 5 := by
    have h1 : (P.biUnion id).card = ∑ B ∈ P, B.card :=
      Finset.card_biUnion fun B hB C hC hne => hdisj B hB C hC hne
    rw [hbiUnion, Finset.card_univ, Fintype.card_fin] at h1
    exact h1.symm
  have h2P : 2 * P.card ≤ 5 := by
    calc 2 * P.card = ∑ _B ∈ P, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ P, B.card := Finset.sum_le_sum fun B hB => hge2 B hB
      _ = 5 := hsum_card
  have hPne : P.Nonempty := by
    obtain ⟨B, hB, _⟩ := hcov 0
    exact ⟨B, hB⟩
  have hPcard : P.card = 1 ∨ P.card = 2 := by
    have hpos : 0 < P.card := Finset.card_pos.mpr hPne
    omega
  rcases hPcard with h1 | h2
  · left
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
    rw [hB] at hbiUnion ⊢
    rw [Finset.singleton_biUnion, id_eq] at hbiUnion
    rw [hbiUnion]
  · right
    obtain ⟨B, C, hBC, hPeq⟩ := Finset.card_eq_two.mp h2
    have hBmem : B ∈ P := by rw [hPeq]; simp
    have hCmem : C ∈ P := by rw [hPeq]; simp
    have hBge : 2 ≤ B.card := hge2 B hBmem
    have hCge : 2 ≤ C.card := hge2 C hCmem
    have hsum2 : B.card + C.card = 5 := by
      rw [hPeq, Finset.sum_pair hBC] at hsum_card
      exact hsum_card
    have hUnion : B ∪ C = Finset.univ := by
      rw [hPeq, Finset.biUnion_insert, Finset.singleton_biUnion, id_eq, id_eq] at hbiUnion
      exact hbiUnion
    have hDisjBC : Disjoint B C := hdisj B hBmem C hCmem hBC
    have h2or : (B.card = 2 ∧ C = Finset.univ \ B) ∨ (C.card = 2 ∧ B = Finset.univ \ C) := by
      have hCeq : C = Finset.univ \ B := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro hx hxB
          exact Finset.disjoint_left.mp hDisjBC hxB hx
        · intro hxB
          have hxU : x ∈ B ∪ C := hUnion.symm ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp hxU with h | h
          · exact absurd h hxB
          · exact h
      have hBeq : B = Finset.univ \ C := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro hx hxC
          exact Finset.disjoint_left.mp hDisjBC hx hxC
        · intro hxC
          have hxU : x ∈ B ∪ C := hUnion.symm ▸ Finset.mem_univ x
          rcases Finset.mem_union.mp hxU with h | h
          · exact h
          · exact absurd h hxC
      by_cases hB2 : B.card = 2
      · exact Or.inl ⟨hB2, hCeq⟩
      · exact Or.inr ⟨by omega, hBeq⟩
    rcases h2or with ⟨hB2, hCeq⟩ | ⟨hC2, hBeq⟩
    · obtain ⟨x, y, hxy, hBxy⟩ := Finset.card_eq_two.mp hB2
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · refine ⟨x, y, hlt, ?_⟩
        rw [hPeq, hCeq, hBxy]
      · refine ⟨y, x, hgt, ?_⟩
        rw [hPeq, hCeq, hBxy, Finset.pair_comm x y]
    · obtain ⟨x, y, hxy, hCxy⟩ := Finset.card_eq_two.mp hC2
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · refine ⟨x, y, hlt, ?_⟩
        rw [hPeq, hBeq, hCxy, Finset.pair_comm]
      · refine ⟨y, x, hgt, ?_⟩
        rw [hPeq, hBeq, hCxy, Finset.pair_comm (Finset.univ \ _) _, Finset.pair_comm x y]

lemma partInd_univ {a : Fin 5 → K} (hsum : (∑ i : Fin 5, a i) = 0) :
    PartInd ({Finset.univ} : Finset (Finset (Fin 5))) a = 1 := by
  unfold PartInd
  simp [hsum]

lemma partInd_pair {p q : Fin 5} (hpq : p ≠ q) {a : Fin 5 → K} (hsum : (∑ i : Fin 5, a i) = 0) :
    PartInd ({{p, q}, Finset.univ \ {p, q}} : Finset (Finset (Fin 5))) a =
      if a p + a q = 0 then 1 else 0 := by
  unfold PartInd
  have hcomp : (∑ i ∈ Finset.univ \ {p, q}, a i) = -(a p + a q) := by
    have hsplit : (∑ i ∈ ({p, q} : Finset (Fin 5)), a i) +
        (∑ i ∈ Finset.univ \ {p, q}, a i) = ∑ i : Fin 5, a i :=
      Finset.sum_add_sum_compl {p, q} a
    rw [Finset.sum_pair hpq, hsum] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  by_cases h0 : a p + a q = 0
  · rw [if_pos h0, if_pos]
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · rw [Finset.sum_pair hpq]; exact h0
    · rw [hcomp, h0, neg_zero]
  · rw [if_neg h0, if_neg]
    intro hall
    have h1 := hall {p, q} (by simp)
    rw [Finset.sum_pair hpq] at h1
    exact h0 h1

lemma span_collapse (c : Finset (Finset (Fin 5)) → ℤ)
    (hc : ∀ P, c P ≠ 0 → IsPart2 P) :
    ∃ (c₀ : ℤ) (w : Fin 5 → Fin 5 → ℤ),
      (∀ i, w i i = 0) ∧ (∀ i j, w i j = w j i) ∧
      ∀ a : Fin 5 → K, ValidBdry a →
        (∑ P : Finset (Finset (Fin 5)), c P * PartInd P a) =
          c₀ + ∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
            if a p + a q = 0 then w p q else 0 := by
  classical
  let c₀ : ℤ := c {Finset.univ}
  let w : Fin 5 → Fin 5 → ℤ := fun p q =>
    if p = q then 0 else c {{p, q}, Finset.univ \ {p, q}}
  refine ⟨c₀, w, fun i => by simp [w], fun i j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · simp [w, hij, Ne.symm hij, Finset.pair_comm]
  · intro a ⟨_, hsum⟩
    let pairs : Finset (Fin 5 × Fin 5) :=
      (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun pq => pq.1 < pq.2)
    let toPart : Fin 5 × Fin 5 → Finset (Finset (Fin 5)) :=
      fun pq => {{pq.1, pq.2}, Finset.univ \ {pq.1, pq.2}}
    have hInj : Set.InjOn toPart (pairs : Set (Fin 5 × Fin 5)) := by
      intro x hx y hy heq
      simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hmem : ({x.1, x.2} : Finset (Fin 5)) ∈ toPart y := by
        rw [← heq]; simp [toPart]
      simp only [toPart, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hcard2 : ({x.1, x.2} : Finset (Fin 5)).card = 2 := Finset.card_pair hx.ne
      rcases hmem with hpair | hcompl
      · have h1 : x.1 ∈ ({y.1, y.2} : Finset (Fin 5)) := by rw [← hpair]; simp
        have h2 : x.2 ∈ ({y.1, y.2} : Finset (Fin 5)) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
        simp only [Prod.mk.injEq] at hx hy h1 h2 ⊢
        omega
      · have hcard3 : (Finset.univ \ ({y.1, y.2} : Finset (Fin 5))).card = 3 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_pair hy.ne]
        rw [hcompl] at hcard2
        omega
    let S_part : Finset (Finset (Finset (Fin 5))) := insert {Finset.univ} (pairs.image toPart)
    have hnotmem : ({Finset.univ} : Finset (Finset (Fin 5))) ∉ pairs.image toPart := by
      intro hmem
      obtain ⟨pq, hpq, heq⟩ := Finset.mem_image.mp hmem
      have hcard1 : ({Finset.univ} : Finset (Finset (Fin 5))).card = 1 := Finset.card_singleton _
      rw [← heq] at hcard1
      have hpq_ne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2.ne
      have hne_blocks : ({pq.1, pq.2} : Finset (Fin 5)) ≠ Finset.univ \ {pq.1, pq.2} := by
        intro h
        have h2 : ({pq.1, pq.2} : Finset (Fin 5)).card = 2 := Finset.card_pair hpq_ne
        have h3 : (Finset.univ \ ({pq.1, pq.2} : Finset (Fin 5))).card = 3 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h2]
        rw [h] at h2
        omega
      rw [Finset.card_pair hne_blocks] at hcard1
      omega
    have hsub : ∑ P : Finset (Finset (Fin 5)), c P * PartInd P a =
        ∑ P ∈ S_part, c P * PartInd P a := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun P _ hPnot => ?_
      by_cases hcP : c P = 0
      · simp [hcP]
      · exfalso
        apply hPnot
        rcases part2_fin5_classify (hc P hcP) with rfl | ⟨p, q, hpq, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p, q),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩, rfl⟩)
    rw [hsub, Finset.sum_insert hnotmem, partInd_univ hsum, mul_one, Finset.sum_image hInj]
    congr 1
    have hsum_pairs : (∑ pq ∈ pairs, c (toPart pq) * PartInd (toPart pq) a) =
        ∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
          if a p + a q = 0 then w p q else 0 := by
      rw [show pairs = (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin 5 × Fin 5 => pq.1 < pq.2) by
        ext ⟨p, q⟩; simp [pairs]]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpq : p < q
      · rw [if_pos hpq, if_pos hpq]
        rw [partInd_pair hpq.ne hsum]
        simp only [w, hpq.ne, ↓reduceIte, toPart]
        split_ifs <;> ring
      · rw [if_neg hpq, if_neg hpq]
    exact hsum_pairs

lemma active_edge_intersects {a : Fin 5 → K} (ha : ValidBdry a)
    {u v p q : Fin 5} (huv : u ≠ v) (hpq : p ≠ q)
    (h1 : a u + a v = 0) (h2 : a p + a q = 0) :
    p = u ∨ p = v ∨ q = u ∨ q = v := by
  by_contra hnone
  push_neg at hnone
  obtain ⟨hpu, hpv, hqu, hqv⟩ := hnone
  have hS_card : ({u, v, p, q} : Finset (Fin 5)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, hpu.symm, hqu.symm]),
        Finset.card_insert_of_notMem (by simp [hpv.symm, hqv.symm]),
        Finset.card_pair hpq]
  have hC_card : (Finset.univ \ ({u, v, p, q} : Finset (Fin 5))).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS_card]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hC_card
  have hsum := ha.2
  rw [← Finset.sum_add_sum_compl ({u, v, p, q} : Finset (Fin 5)) a,
      Finset.compl_eq_univ_sdiff, hr, Finset.sum_singleton] at hsum
  rw [Finset.sum_insert (by simp [huv, hpu.symm, hqu.symm]),
      Finset.sum_insert (by simp [hpv.symm, hqv.symm]),
      Finset.sum_pair hpq] at hsum
  have hzero : a u + (a v + (a p + a q)) = 0 := by
    rw [h2, add_zero, h1]
  rw [hzero, zero_add] at hsum
  exact ha.1 r hsum

lemma eval_all_ones (c₀ : ℤ) (w : Fin 5 → Fin 5 → ℤ) :
    let a : Fin 5 → K := fun _ => (1 : K)
    ValidBdry a ∧
    c₀ + (∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
      if a p + a q = 0 then w p q else 0) = c₀ := by
  refine ⟨⟨fun _ => (by decide : (1 : K) ≠ 0), by decide⟩, ?_⟩
  have hzero : ∀ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
      (if (1 : K) + (1 : K) = 0 then w p q else 0) = 0 := by
    intro p
    refine Finset.sum_eq_zero fun q _ => ?_
    have h11 : (1 : K) + (1 : K) ≠ 0 := by decide
    simp [h11]
  simp [hzero]

def cherryVec (u x y : Fin 5) : Fin 5 → K :=
  fun i => if i = u then 1 else if i = x ∨ i = y then 4 else 3

lemma validBdry_cherryVec {u x y : Fin 5} (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    ValidBdry (cherryVec u x y) := by
  refine ⟨fun i => ?_, ?_⟩
  · dsimp [cherryVec]; split_ifs <;> decide
  · have hS : ({u, x, y} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hux, huy]), Finset.card_pair hxy]
    rw [← Finset.sum_add_sum_compl ({u, x, y} : Finset (Fin 5)) (cherryVec u x y),
        Finset.compl_eq_univ_sdiff]
    rw [Finset.sum_insert (by simp [hux, huy]), Finset.sum_pair hxy]
    have h1 : cherryVec u x y u = 1 := by simp [cherryVec]
    have h2 : cherryVec u x y x = 4 := by simp [cherryVec, hux.symm]
    have h3 : cherryVec u x y y = 4 := by simp [cherryVec, huy.symm]
    have hcomp : ∑ i ∈ Finset.univ \ ({u, x, y} : Finset (Fin 5)), cherryVec u x y i =
        (2 : ℕ) • (3 : K) := by
      have hcc : (Finset.univ \ ({u, x, y} : Finset (Fin 5))).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
      have hc2 : ∑ i ∈ Finset.univ \ ({u, x, y} : Finset (Fin 5)), cherryVec u x y i =
          ∑ _i ∈ Finset.univ \ ({u, x, y} : Finset (Fin 5)), (3 : K) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hi
        simp [cherryVec, hi.1, hi.2.1, hi.2.2]
      rw [hc2, Finset.sum_const, hcc]
    rw [h1, h2, h3, hcomp]
    decide

lemma eval_cherry (c₀ : ℤ) (w : Fin 5 → Fin 5 → ℤ) (hsym : ∀ i j, w i j = w j i)
    {u x y : Fin 5} (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    c₀ + (∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
      if cherryVec u x y p + cherryVec u x y q = 0 then w p q else 0) = c₀ + w u x + w u y := by
  let a := cherryVec u x y
  change c₀ + (∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
    if a p + a q = 0 then w p q else 0) = c₀ + w u x + w u y
  have hact : ∀ p q : Fin 5, p < q →
      (a p + a q = 0 ↔ (p = u ∧ q = x) ∨ (p = x ∧ q = u) ∨ (p = u ∧ q = y) ∨ (p = y ∧ q = u)) := by
    intro p q hpq
    have h14 : (1 : K) + 4 = 0 := by decide
    have h41 : (4 : K) + 1 = 0 := by decide
    have h13 : (1 : K) + 3 ≠ 0 := by decide
    have h31 : (3 : K) + 1 ≠ 0 := by decide
    have h44 : (4 : K) + 4 ≠ 0 := by decide
    have h43 : (4 : K) + 3 ≠ 0 := by decide
    have h34 : (3 : K) + 4 ≠ 0 := by decide
    have h33 : (3 : K) + 3 ≠ 0 := by decide
    have h11 : (1 : K) + 1 ≠ 0 := by decide
    dsimp [a, cherryVec]
    by_cases hpu : p = u <;> by_cases hpx : p = x <;> by_cases hpy : p = y <;>
    by_cases hqu : q = u <;> by_cases hqx : q = x <;> by_cases hqy : q = y <;>
    simp_all [hpq.ne, hpq.ne.symm]
  let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin 5 × Fin 5 => pq.1 < pq.2)
  have hrewrite : (∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
      if a p + a q = 0 then w p q else 0) =
      ∑ pq ∈ pairs, if a pq.1 + a pq.2 = 0 then w pq.1 pq.2 else 0 := by
    rw [show pairs = (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin 5 × Fin 5 => pq.1 < pq.2) from rfl]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
  rw [hrewrite]
  let e1 : Fin 5 × Fin 5 := if u < x then (u, x) else (x, u)
  let e2 : Fin 5 × Fin 5 := if u < y then (u, y) else (y, u)
  have he1_mem : e1 ∈ pairs := by
    dsimp [e1, pairs]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) hux.symm⟩
  have he2_mem : e2 ∈ pairs := by
    dsimp [e2, pairs]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) huy.symm⟩
  have he12 : e1 ≠ e2 := by
    dsimp [e1, e2]; split_ifs <;> simp [hux, huy, hxy, hux.symm, huy.symm, hxy.symm]
  have hsub : ∑ pq ∈ pairs, (if a pq.1 + a pq.2 = 0 then w pq.1 pq.2 else 0) =
      ∑ pq ∈ ({e1, e2} : Finset (Fin 5 × Fin 5)),
        (if a pq.1 + a pq.2 = 0 then w pq.1 pq.2 else 0) := by
    symm
    refine Finset.sum_subset (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption) ?_
    intro pq hpq hnot
    have hlt : pq.1 < pq.2 := (Finset.mem_filter.mp hpq).2
    rw [if_neg]
    intro h0
    have hor := (hact pq.1 pq.2 hlt).mp h0
    apply hnot
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases pq with ⟨p, q⟩
    simp only at hor hlt
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; simp [e1, hlt]
    · left; simp [e1, not_lt.mpr hlt.le]
    · right; simp [e2, hlt]
    · right; simp [e2, not_lt.mpr hlt.le]
  rw [hsub, Finset.sum_pair he12]
  have hw1 : (if a e1.1 + a e1.2 = 0 then w e1.1 e1.2 else 0) = w u x := by
    by_cases h : u < x
    · simp only [e1, h, ↓reduceIte]
      rw [if_pos ((hact u x h).mpr (Or.inl ⟨rfl, rfl⟩))]
    · simp only [e1, h, ↓reduceIte]
      rw [if_pos ((hact x u (lt_of_le_of_ne (not_lt.mp h) hux.symm)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
      exact hsym x u
  have hw2 : (if a e2.1 + a e2.2 = 0 then w e2.1 e2.2 else 0) = w u y := by
    by_cases h : u < y
    · simp only [e2, h, ↓reduceIte]
      rw [if_pos ((hact u y h).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))]
    · simp only [e2, h, ↓reduceIte]
      rw [if_pos ((hact y u (lt_of_le_of_ne (not_lt.mp h) huy.symm)).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))]
      exact hsym y u
  rw [hw1, hw2, add_assoc]

def star3Vec (u x y z : Fin 5) : Fin 5 → K :=
  fun i => if i = u then 1 else if i = x ∨ i = y ∨ i = z then 4 else 2

lemma validBdry_star3Vec {u x y z : Fin 5} (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ValidBdry (star3Vec u x y z) := by
  refine ⟨fun i => ?_, ?_⟩
  · dsimp [star3Vec]; split_ifs <;> decide
  · have hS : ({u, x, y, z} : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hux, huy, huz]),
          Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    rw [← Finset.sum_add_sum_compl ({u, x, y, z} : Finset (Fin 5)) (star3Vec u x y z),
        Finset.compl_eq_univ_sdiff]
    rw [Finset.sum_insert (by simp [hux, huy, huz]),
        Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
    have h1 : star3Vec u x y z u = 1 := by simp [star3Vec]
    have h2 : star3Vec u x y z x = 4 := by simp [star3Vec, hux.symm]
    have h3 : star3Vec u x y z y = 4 := by simp [star3Vec, huy.symm]
    have h4 : star3Vec u x y z z = 4 := by simp [star3Vec, huz.symm]
    have hcomp : ∑ i ∈ Finset.univ \ ({u, x, y, z} : Finset (Fin 5)), star3Vec u x y z i =
        (1 : ℕ) • (2 : K) := by
      have hcc : (Finset.univ \ ({u, x, y, z} : Finset (Fin 5))).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
      have hc1 : ∑ i ∈ Finset.univ \ ({u, x, y, z} : Finset (Fin 5)), star3Vec u x y z i =
          ∑ _i ∈ Finset.univ \ ({u, x, y, z} : Finset (Fin 5)), (2 : K) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hi
        simp [star3Vec, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
      rw [hc1, Finset.sum_const, hcc]
    rw [h1, h2, h3, h4, hcomp]
    decide

lemma eval_star3 (c₀ : ℤ) (w : Fin 5 → Fin 5 → ℤ) (hsym : ∀ i j, w i j = w j i)
    {u x y z : Fin 5} (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    c₀ + (∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
      if star3Vec u x y z p + star3Vec u x y z q = 0 then w p q else 0) =
      c₀ + w u x + w u y + w u z := by
  let a := star3Vec u x y z
  change c₀ + (∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
    if a p + a q = 0 then w p q else 0) = c₀ + w u x + w u y + w u z
  have hact : ∀ p q : Fin 5, p < q →
      (a p + a q = 0 ↔ (p = u ∧ q = x) ∨ (p = x ∧ q = u) ∨
        (p = u ∧ q = y) ∨ (p = y ∧ q = u) ∨ (p = u ∧ q = z) ∨ (p = z ∧ q = u)) := by
    intro p q hpq
    have h14 : (1 : K) + 4 = 0 := by decide
    have h41 : (4 : K) + 1 = 0 := by decide
    have h12 : (1 : K) + 2 ≠ 0 := by decide
    have h21 : (2 : K) + 1 ≠ 0 := by decide
    have h44 : (4 : K) + 4 ≠ 0 := by decide
    have h42 : (4 : K) + 2 ≠ 0 := by decide
    have h24 : (2 : K) + 4 ≠ 0 := by decide
    have h22 : (2 : K) + 2 ≠ 0 := by decide
    have h11 : (1 : K) + 1 ≠ 0 := by decide
    dsimp [a, star3Vec]
    by_cases hpu : p = u <;> by_cases hpx : p = x <;> by_cases hpy : p = y <;> by_cases hpz : p = z <;>
    by_cases hqu : q = u <;> by_cases hqx : q = x <;> by_cases hqy : q = y <;> by_cases hqz : q = z <;>
    simp_all [hpq.ne, hpq.ne.symm]
  let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin 5 × Fin 5 => pq.1 < pq.2)
  have hrewrite : (∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
      if a p + a q = 0 then w p q else 0) =
      ∑ pq ∈ pairs, if a pq.1 + a pq.2 = 0 then w pq.1 pq.2 else 0 := by
    rw [show pairs = (Finset.univ ×ˢ Finset.univ).filter (fun pq : Fin 5 × Fin 5 => pq.1 < pq.2) from rfl]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_filter]
  rw [hrewrite]
  let e1 : Fin 5 × Fin 5 := if u < x then (u, x) else (x, u)
  let e2 : Fin 5 × Fin 5 := if u < y then (u, y) else (y, u)
  let e3 : Fin 5 × Fin 5 := if u < z then (u, z) else (z, u)
  have he1_mem : e1 ∈ pairs := by
    dsimp [e1, pairs]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) hux.symm⟩
  have he2_mem : e2 ∈ pairs := by
    dsimp [e2, pairs]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) huy.symm⟩
  have he3_mem : e3 ∈ pairs := by
    dsimp [e3, pairs]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h) huz.symm⟩
  have he12 : e1 ≠ e2 := by
    dsimp [e1, e2]; split_ifs <;> simp [hux, huy, hxy, hux.symm, huy.symm, hxy.symm]
  have he13 : e1 ≠ e3 := by
    dsimp [e1, e3]; split_ifs <;> simp [hux, huz, hxz, hux.symm, huz.symm, hxz.symm]
  have he23 : e2 ≠ e3 := by
    dsimp [e2, e3]; split_ifs <;> simp [huy, huz, hyz, huy.symm, huz.symm, hyz.symm]
  have hsub : ∑ pq ∈ pairs, (if a pq.1 + a pq.2 = 0 then w pq.1 pq.2 else 0) =
      ∑ pq ∈ ({e1, e2, e3} : Finset (Fin 5 × Fin 5)),
        (if a pq.1 + a pq.2 = 0 then w pq.1 pq.2 else 0) := by
    symm
    refine Finset.sum_subset (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption) ?_
    intro pq hpq hnot
    have hlt : pq.1 < pq.2 := (Finset.mem_filter.mp hpq).2
    rw [if_neg]
    intro h0
    have hor := (hact pq.1 pq.2 hlt).mp h0
    apply hnot
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases pq with ⟨p, q⟩
    simp only at hor hlt
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; simp [e1, hlt]
    · left; simp [e1, not_lt.mpr hlt.le]
    · right; left; simp [e2, hlt]
    · right; left; simp [e2, not_lt.mpr hlt.le]
    · right; right; simp [e3, hlt]
    · right; right; simp [e3, not_lt.mpr hlt.le]
  rw [hsub, Finset.sum_insert (by simp [he12, he13]), Finset.sum_pair he23]
  have hw1 : (if a e1.1 + a e1.2 = 0 then w e1.1 e1.2 else 0) = w u x := by
    by_cases h : u < x
    · simp only [e1, h, ↓reduceIte]
      rw [if_pos ((hact u x h).mpr (Or.inl ⟨rfl, rfl⟩))]
    · simp only [e1, h, ↓reduceIte]
      rw [if_pos ((hact x u (lt_of_le_of_ne (not_lt.mp h) hux.symm)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
      exact hsym x u
  have hw2 : (if a e2.1 + a e2.2 = 0 then w e2.1 e2.2 else 0) = w u y := by
    by_cases h : u < y
    · simp only [e2, h, ↓reduceIte]
      rw [if_pos ((hact u y h).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))]
    · simp only [e2, h, ↓reduceIte]
      rw [if_pos ((hact y u (lt_of_le_of_ne (not_lt.mp h) huy.symm)).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))]
      exact hsym y u
  have hw3 : (if a e3.1 + a e3.2 = 0 then w e3.1 e3.2 else 0) = w u z := by
    by_cases h : u < z
    · simp only [e3, h, ↓reduceIte]
      rw [if_pos ((hact u z h).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))]
    · simp only [e3, h, ↓reduceIte]
      rw [if_pos ((hact z u (lt_of_le_of_ne (not_lt.mp h) huz.symm)).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))]
      exact hsym z u
  rw [hw1, hw2, hw3]
  ring

lemma fin5_other_three {u v : Fin 5} (huv : u ≠ v) :
    ∃ x y z : Fin 5, u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl huv
    | exact ⟨2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 1, 4, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

lemma five_cut_algebra_contra_wlog
    (w₁ w₂ : Fin 5 → Fin 5 → ℤ) (d₀ : ℤ)
    (hsym₁ : ∀ i j, w₁ i j = w₁ j i) (hsym₂ : ∀ i j, w₂ i j = w₂ j i)
    (N₁ N₂ : (Fin 5 → K) → ℕ)
    (hN₁ : ∀ a, ValidBdry a → (N₁ a : ℤ) =
      ∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q), if a p + a q = 0 then w₁ p q else 0)
    (hN₂ : ∀ a, ValidBdry a → (N₂ a : ℤ) =
      d₀ + ∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q), if a p + a q = 0 then w₂ p q else 0)
    (hDisj : ∀ a, ValidBdry a → N₁ a = 0 ∨ N₂ a = 0)
    (hCap₁ : ∀ p q : Fin 5, p ≠ q → ∃ a, ValidBdry a ∧ a p + a q = 0 ∧ 0 < N₁ a)
    (hCap₂ : ∀ p q : Fin 5, p ≠ q → ∃ a, ValidBdry a ∧ a p + a q = 0 ∧ 0 < N₂ a) :
    False := by
  have hzero₂_of_pos₁ : ∀ a, ValidBdry a → 0 < (N₁ a : ℤ) → (N₂ a : ℤ) = 0 := by
    intro a ha hpos
    rcases hDisj a ha with h1 | h2
    · omega
    · exact_mod_cast h2
  -- Helper: from w₁ u v < 0, prove d₀ = 0, w₂ u v = 0, and w₂ u t = 0 for all t ≠ u, v
  have hkill_star : ∀ {u v : Fin 5}, u ≠ v → w₁ u v < 0 →
      d₀ = 0 ∧ w₂ u v = 0 ∧ ∀ t : Fin 5, t ≠ u → t ≠ v → w₂ u t = 0 := by
    intro u v huv hneg
    obtain ⟨x, y, z, hux, huy, huz, hvx, hvy, hvz, hxy, hxz, hyz⟩ := fin5_other_three huv
    have hge_x : -w₁ u v ≤ w₁ u x := by
      have ha := validBdry_cherryVec huv hux hvx
      have h1 := hN₁ _ ha
      have he := eval_cherry 0 w₁ hsym₁ huv hux hvx
      simp only [zero_add] at he
      omega
    have hge_y : -w₁ u v ≤ w₁ u y := by
      have ha := validBdry_cherryVec huv huy hvy
      have h1 := hN₁ _ ha
      have he := eval_cherry 0 w₁ hsym₁ huv huy hvy
      simp only [zero_add] at he
      omega
    have hge_z : -w₁ u v ≤ w₁ u z := by
      have ha := validBdry_cherryVec huv huz hvz
      have h1 := hN₁ _ ha
      have he := eval_cherry 0 w₁ hsym₁ huv huz hvz
      simp only [zero_add] at he
      omega
    have hxy0 : d₀ + w₂ u x + w₂ u y = 0 := by
      have ha := validBdry_cherryVec hux huy hxy
      have he1 := eval_cherry 0 w₁ hsym₁ hux huy hxy; simp only [zero_add] at he1
      have he2 := eval_cherry d₀ w₂ hsym₂ hux huy hxy
      have h1 := hN₁ _ ha; have h2 := hN₂ _ ha
      have hz := hzero₂_of_pos₁ _ ha (by omega)
      omega
    have hxz0 : d₀ + w₂ u x + w₂ u z = 0 := by
      have ha := validBdry_cherryVec hux huz hxz
      have he1 := eval_cherry 0 w₁ hsym₁ hux huz hxz; simp only [zero_add] at he1
      have he2 := eval_cherry d₀ w₂ hsym₂ hux huz hxz
      have h1 := hN₁ _ ha; have h2 := hN₂ _ ha
      have hz := hzero₂_of_pos₁ _ ha (by omega)
      omega
    have hyz0 : d₀ + w₂ u y + w₂ u z = 0 := by
      have ha := validBdry_cherryVec huy huz hyz
      have he1 := eval_cherry 0 w₁ hsym₁ huy huz hyz; simp only [zero_add] at he1
      have he2 := eval_cherry d₀ w₂ hsym₂ huy huz hyz
      have h1 := hN₁ _ ha; have h2 := hN₂ _ ha
      have hz := hzero₂_of_pos₁ _ ha (by omega)
      omega
    have hxyz0 : d₀ + w₂ u x + w₂ u y + w₂ u z = 0 := by
      have ha := validBdry_star3Vec hux huy huz hxy hxz hyz
      have he1 := eval_star3 0 w₁ hsym₁ hux huy huz hxy hxz hyz; simp only [zero_add] at he1
      have he2 := eval_star3 d₀ w₂ hsym₂ hux huy huz hxy hxz hyz
      have h1 := hN₁ _ ha; have h2 := hN₂ _ ha
      have hz := hzero₂_of_pos₁ _ ha (by omega)
      omega
    have hvxy0 : d₀ + w₂ u v + w₂ u x + w₂ u y = 0 := by
      have ha := validBdry_star3Vec huv hux huy hvx hvy hxy
      have he1 := eval_star3 0 w₁ hsym₁ huv hux huy hvx hvy hxy; simp only [zero_add] at he1
      have he2 := eval_star3 d₀ w₂ hsym₂ huv hux huy hvx hvy hxy
      have h1 := hN₁ _ ha; have h2 := hN₂ _ ha
      have hz := hzero₂_of_pos₁ _ ha (by omega)
      omega
    have hd0 : d₀ = 0 := by omega
    have hwx0 : w₂ u x = 0 := by omega
    have hwy0 : w₂ u y = 0 := by omega
    have hwz0 : w₂ u z = 0 := by omega
    have hwv0 : w₂ u v = 0 := by omega
    refine ⟨hd0, hwv0, fun t htu htv => ?_⟩
    have ht_mem : t = x ∨ t = y ∨ t = z := by
      have h5 : ({u, v, x, y, z} : Finset (Fin 5)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [huv, hux, huy, huz]),
            Finset.card_insert_of_notMem (by simp [hvx, hvy, hvz]),
            Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_pair hyz, Fintype.card_fin]
      have hm : t ∈ ({u, v, x, y, z} : Finset (Fin 5)) := h5.symm ▸ Finset.mem_univ t
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      tauto
    rcases ht_mem with rfl | rfl | rfl <;> assumption
  -- Step A: All w₁ u v ≥ 0
  have hnonneg : ∀ u v : Fin 5, u ≠ v → 0 ≤ w₁ u v := by
    intro u v huv
    by_contra hlt
    push_neg at hlt
    obtain ⟨hd0, hwuv, hwu⟩ := hkill_star huv hlt
    obtain ⟨_, _, hwv⟩ := hkill_star huv.symm (by rwa [hsym₁])
    obtain ⟨a, ha, hapq, hpos⟩ := hCap₂ u v huv
    have h2 := hN₂ a ha
    have hsum0 : (∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
        if a p + a q = 0 then w₂ p q else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q hq => ?_
      have hlt_pq : p < q := (Finset.mem_filter.mp hq).2
      split_ifs with hact
      · rcases active_edge_intersects ha huv hlt_pq.ne hapq hact with rfl | rfl | rfl | rfl
        · by_cases hqv : q = v
          · subst hqv; exact hwuv
          · exact hwu q hlt_pq.ne.symm hqv
        · by_cases hqu : q = u
          · subst hqu; rw [hsym₂]; exact hwuv
          · exact hwv q hlt_pq.ne.symm hqu
        · by_cases hpv : p = v
          · subst hpv; rw [hsym₂]; exact hwuv
          · rw [hsym₂]; exact hwu p hlt_pq.ne hpv
        · by_cases hpu : p = u
          · subst hpu; exact hwuv
          · rw [hsym₂]; exact hwv p hlt_pq.ne hpu
      · rfl
    omega
  -- Step B: All w₁ u v = 0
  have hall0 : ∀ u v : Fin 5, u ≠ v → w₁ u v = 0 := by
    intro u v huv
    by_contra hne0
    have hpos_w : 0 < w₁ u v := lt_of_le_of_ne (hnonneg u v huv) (Ne.symm hne0)
    obtain ⟨a, ha, hapq, hpos₂⟩ := hCap₂ u v huv
    have h1 := hN₁ a ha
    have hge : w₁ u v ≤ (N₁ a : ℤ) := by
      rw [h1]
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · calc w₁ u v
            = (if a u + a v = 0 then w₁ u v else 0) := by rw [if_pos hapq]
          _ ≤ ∑ q ∈ Finset.univ.filter (fun q => u < q), if a u + a q = 0 then w₁ u q else 0 := by
              refine Finset.single_le_sum (f := fun q => if a u + a q = 0 then w₁ u q else 0) (fun q hq => ?_)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              split_ifs
              · exact hnonneg u q (Finset.mem_filter.mp hq).2.ne
              · exact le_rfl
          _ ≤ ∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
                if a p + a q = 0 then w₁ p q else 0 := by
              refine Finset.single_le_sum (f := fun p => ∑ q ∈ Finset.univ.filter (fun q => p < q),
                if a p + a q = 0 then w₁ p q else 0)
                (fun p _ => Finset.sum_nonneg fun q hq => ?_) (Finset.mem_univ u)
              split_ifs
              · exact hnonneg p q (Finset.mem_filter.mp hq).2.ne
              · exact le_rfl
      · have hapq' : a v + a u = 0 := by rw [add_comm]; exact hapq
        calc w₁ u v = w₁ v u := hsym₁ u v
          _ = (if a v + a u = 0 then w₁ v u else 0) := by rw [if_pos hapq']
          _ ≤ ∑ q ∈ Finset.univ.filter (fun q => v < q), if a v + a q = 0 then w₁ v q else 0 := by
              refine Finset.single_le_sum (f := fun q => if a v + a q = 0 then w₁ v q else 0) (fun q hq => ?_)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
              split_ifs
              · exact hnonneg v q (Finset.mem_filter.mp hq).2.ne
              · exact le_rfl
          _ ≤ ∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
                if a p + a q = 0 then w₁ p q else 0 := by
              refine Finset.single_le_sum (f := fun p => ∑ q ∈ Finset.univ.filter (fun q => p < q),
                if a p + a q = 0 then w₁ p q else 0)
                (fun p _ => Finset.sum_nonneg fun q hq => ?_) (Finset.mem_univ v)
              split_ifs
              · exact hnonneg p q (Finset.mem_filter.mp hq).2.ne
              · exact le_rfl
    have hz := hzero₂_of_pos₁ a ha (by omega)
    omega
  -- Step C: N₁ = 0 everywhere, contradicting hCap₁ 0 1
  obtain ⟨a, ha, _, hpos₁⟩ := hCap₁ 0 1 (by decide)
  have h1 := hN₁ a ha
  have hsum0 : (∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q),
      if a p + a q = 0 then w₁ p q else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q hq => ?_
    have hlt : p < q := (Finset.mem_filter.mp hq).2
    simp [hall0 p q hlt.ne]
  omega

lemma five_cut_algebra_contra
    (c₁ c₂ : Finset (Finset (Fin 5)) → ℤ)
    (hc₁ : ∀ P, c₁ P ≠ 0 → IsPart2 P) (hc₂ : ∀ P, c₂ P ≠ 0 → IsPart2 P)
    (N₁ N₂ : (Fin 5 → K) → ℕ)
    (hN₁ : ∀ a, ValidBdry a → (N₁ a : ℤ) = ∑ P : Finset (Finset (Fin 5)), c₁ P * PartInd P a)
    (hN₂ : ∀ a, ValidBdry a → (N₂ a : ℤ) = ∑ P : Finset (Finset (Fin 5)), c₂ P * PartInd P a)
    (hDisj : ∀ a, ValidBdry a → N₁ a = 0 ∨ N₂ a = 0)
    (hCap₁ : ∀ p q : Fin 5, p ≠ q → ∃ a, ValidBdry a ∧ a p + a q = 0 ∧ 0 < N₁ a)
    (hCap₂ : ∀ p q : Fin 5, p ≠ q → ∃ a, ValidBdry a ∧ a p + a q = 0 ∧ 0 < N₂ a) :
    False := by
  obtain ⟨c₀, w₁, _, hsym₁, hcol₁⟩ := span_collapse c₁ hc₁
  obtain ⟨d₀, w₂, _, hsym₂, hcol₂⟩ := span_collapse c₂ hc₂
  have hN₁' : ∀ a, ValidBdry a → (N₁ a : ℤ) =
      c₀ + ∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q), if a p + a q = 0 then w₁ p q else 0 :=
    fun a ha => (hN₁ a ha).trans (hcol₁ a ha)
  have hN₂' : ∀ a, ValidBdry a → (N₂ a : ℤ) =
      d₀ + ∑ p : Fin 5, ∑ q ∈ Finset.univ.filter (fun q => p < q), if a p + a q = 0 then w₂ p q else 0 :=
    fun a ha => (hN₂ a ha).trans (hcol₂ a ha)
  have h1 := eval_all_ones c₀ w₁
  have h2 := eval_all_ones d₀ w₂
  rcases hDisj (fun _ => (1 : K)) h1.1 with hz₁ | hz₂
  · have hc0 : c₀ = 0 := by
      have h := hN₁' (fun _ => 1) h1.1
      rw [h1.2, hz₁] at h
      exact_mod_cast h.symm
    exact five_cut_algebra_contra_wlog w₁ w₂ d₀ hsym₁ hsym₂ N₁ N₂
      (fun a ha => by rw [hN₁' a ha, hc0, zero_add]) hN₂' hDisj hCap₁ hCap₂
  · have hd0 : d₀ = 0 := by
      have h := hN₂' (fun _ => 1) h2.1
      rw [h2.2, hz₂] at h
      exact_mod_cast h.symm
    exact five_cut_algebra_contra_wlog w₂ w₁ c₀ hsym₂ hsym₁ N₂ N₁
      (fun a ha => by rw [hN₂' a ha, hd0, zero_add]) hN₁'
      (fun a ha => (hDisj a ha).symm) hCap₂ hCap₁

/-! ## Section 3: One-vertex cubic cap, gluing, and cyclic 6-connectivity -/

def BIgen {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (f : E → K) (x : V) : K :=
  ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))

open scoped Classical in
noncomputable def NpoleGen {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (att : Fin 5 → V) (a : Fin 5 → K) : ℕ :=
  ((Finset.univ : Finset (E → K)).filter (fun f : E → K =>
    (∀ e : E, f e ≠ (0 : K)) ∧
    ∀ v : V, BIgen t h f v + (∑ i : Fin 5, if att i = v then a i else (0 : K)) = (0 : K))).card

lemma card_filter_eq_of_iff {α : Type*} {F₁ F₂ : Fintype α}
    {p q : α → Prop} {d₁ : DecidablePred p} {d₂ : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    ((@Finset.univ α F₁).filter p).card = ((@Finset.univ α F₂).filter q).card := by
  rw [Subsingleton.elim F₁ F₂]
  congr 1; ext x; simp [h]

lemma sum_sub_ite_congr {E : Type} {F₁ F₂ : Fintype E}
    (P Q : E → Prop) {dP₁ dP₂ : ∀ e, Decidable (P e)}
    {dQ₁ dQ₂ : ∀ e, Decidable (Q e)} (f : E → K) :
    (∑ e ∈ @Finset.univ E F₁, ((@ite K (P e) (dP₁ e) (f e) 0) - (@ite K (Q e) (dQ₁ e) (f e) 0))) =
    (∑ e ∈ @Finset.univ E F₂, ((@ite K (P e) (dP₂ e) (f e) 0) - (@ite K (Q e) (dQ₂ e) (f e) 0))) := by
  rw [Subsingleton.elim F₁ F₂]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Subsingleton.elim (dP₁ e) (dP₂ e), Subsingleton.elim (dQ₁ e) (dQ₂ e)]

lemma sum_ite_congr {I : Type} [Fintype I]
    (P : I → Prop) {d₁ d₂ : ∀ i, Decidable (P i)} (a : I → K) :
    (∑ i : I, @ite K (P i) (d₁ i) (a i) 0) = (∑ i : I, @ite K (P i) (d₂ i) (a i) 0) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Subsingleton.elim (d₁ i) (d₂ i)]

lemma ite_dec_eq {α : Type*} {p : Prop} {d₁ d₂ : Decidable p} (a b : α) :
    @ite α p d₁ a b = @ite α p d₂ a b := by
  rw [Subsingleton.elim d₁ d₂]

lemma sum_univ_congr {α β : Type*} [AddCommMonoid β] {F₁ F₂ : Fintype α}
    {f g : α → β} (h : ∀ x, f x = g x) :
    ∑ x ∈ @Finset.univ α F₁, f x = ∑ x ∈ @Finset.univ α F₂, g x := by
  rw [Subsingleton.elim F₁ F₂]
  exact Finset.sum_congr rfl fun x _ => h x

lemma side_cap_pos {n m : ℕ} {t h : Fin m → Fin n}
    (hClosed : Closed n m t h) (hCub : Cubic n m t h)
    (hNo3 : ∀ S : Finset (Fin n), 2 ≤ S.card → 2 ≤ (Finset.univ \ S).card → (Cut n m t h S).card ≠ 3)
    (hnl : ∀ e, t e ≠ h e)
    (hMin : ∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
      n' < n → Closed n' m' t' h' → Cubic n' m' t' h' → Full n' m' t' h')
    (S : Finset (Fin n)) (hCompl5 : 5 ≤ (Finset.univ \ S).card)
    (eCut : Fin 5 ↪ Fin m)
    (heCut_range : ∀ e : Fin m, e ∈ Cut n m t h S ↔ ∃ i : Fin 5, eCut i = e)
    (att : Fin 5 → {v : Fin n // v ∈ S})
    (hatt_inj : Function.Injective att)
    (hatt_end : ∀ i : Fin 5, (t (eCut i) = (att i).1 ∧ h (eCut i) ∉ S) ∨
                             (h (eCut i) = (att i).1 ∧ t (eCut i) ∉ S)) :
    let V := {v : Fin n // v ∈ S}
    let E := {e : Fin m // t e ∈ S ∧ h e ∈ S}
    let tS : E → V := fun e => ⟨t e.1, e.2.1⟩
    let hS : E → V := fun e => ⟨h e.1, e.2.2⟩
    ∀ p q : Fin 5, p ≠ q →
      ∃ a : Fin 5 → K, ValidBdry a ∧ a p + a q = 0 ∧ 0 < NpoleGen tS hS att a := by
  intro V E tS hS p q hpq
  obtain ⟨r0, r1, r2, hpr0, hpr1, hpr2, hqr0, hqr1, hqr2, hr01, hr02, hr12⟩ := fin5_other_three hpq
  have hfin5_eq : ({p, q, r0, r1, r2} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr0, hpr1, hpr2]),
        Finset.card_insert_of_notMem (by simp [hqr0, hqr1, hqr2]),
        Finset.card_insert_of_notMem (by simp [hr01, hr02]),
        Finset.card_pair hr12, Fintype.card_fin]
  have hr_all : ∀ i : Fin 5, i = p ∨ i = q ∨ i = r0 ∨ i = r1 ∨ i = r2 := by
    intro i
    have hi : i ∈ ({p, q, r0, r1, r2} : Finset (Fin 5)) := hfin5_eq.symm ▸ Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact hi
  -- Build cap graph on Option V (vertices) and E ⊕ Fin 4 (edges)
  let V' := Option V
  let E' := E ⊕ Fin 4
  let t' : E' → V' := fun e =>
    match e with
    | Sum.inl e₀ => some (tS e₀)
    | Sum.inr j => if j = 0 then some (att p) else none
  let h' : E' → V' := fun e =>
    match e with
    | Sum.inl e₀ => some (hS e₀)
    | Sum.inr j =>
      if j = 0 then some (att q)
      else if j = 1 then some (att r0)
      else if j = 2 then some (att r1)
      else some (att r2)
  let eV : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
  let eE : E' ≃ Fin (Fintype.card E') := Fintype.equivFin E'
  let n' := Fintype.card V'
  let m' := Fintype.card E'
  let tFin : Fin m' → Fin n' := fun e => eV (t' (eE.symm e))
  let hFin : Fin m' → Fin n' := fun e => eV (h' (eE.symm e))
  -- 1. n' < n
  have hn'_lt : n' < n := by
    have hV' : n' = S.card + 1 := by
      dsimp [n', V', V]
      rw [Fintype.card_option, Fintype.card_coe]
    have hS_add : S.card + (Finset.univ \ S).card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    omega
  -- Helper: cut of T' in (n', m', tFin, hFin) equals cut of T' pulled back to V'
  have hcut_pull : ∀ (U : Finset (Fin n')),
      (Cut n' m' tFin hFin U).card =
      ((Finset.univ : Finset E').filter (fun e => ¬ (eV (t' e) ∈ U ↔ eV (h' e) ∈ U))).card := by
    intro U
    refine Finset.card_bij (fun e _ => eE.symm e) ?_ ?_ ?_
    · intro e he
      simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and, tFin, hFin] at he ⊢
      exact he
    · intro e1 _ e2 _ h; exact eE.symm.injective h
    · intro e he
      refine ⟨eE e, ?_, eE.symm_apply_apply e⟩
      simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and, tFin, hFin, eE.symm_apply_apply] at he ⊢
      exact he
  -- 2. Cubic n' m' tFin hFin
  have hCub' : Cubic n' m' tFin hFin := by
    intro vFin
    let v' : V' := eV.symm vFin
    have hvFin : vFin = eV v' := (eV.apply_symm_apply vFin).symm
    have hdeg_pull : Deg n' m' tFin hFin vFin =
        ((Finset.univ : Finset E').filter (fun e => t' e = v')).card +
        ((Finset.univ : Finset E').filter (fun e => h' e = v')).card := by
      unfold Deg
      congr 1
      · refine Finset.card_bij (fun e _ => eE.symm e) ?_ (fun _ _ _ _ h => eE.symm.injective h) ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, tFin, hvFin, EmbeddingLike.apply_eq_iff_eq] at he ⊢
          exact he
        · intro e he
          refine ⟨eE e, ?_, eE.symm_apply_apply e⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, tFin, hvFin, eE.symm_apply_apply,
            EmbeddingLike.apply_eq_iff_eq] at he ⊢
          exact he
      · refine Finset.card_bij (fun e _ => eE.symm e) ?_ (fun _ _ _ _ h => eE.symm.injective h) ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hFin, hvFin, EmbeddingLike.apply_eq_iff_eq] at he ⊢
          exact he
        · intro e he
          refine ⟨eE e, ?_, eE.symm_apply_apply e⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hFin, hvFin, eE.symm_apply_apply,
            EmbeddingLike.apply_eq_iff_eq] at he ⊢
          exact he
    rw [hdeg_pull]
    -- Split E' = E ⊕ Fin 4
    have hsplit_card : ∀ (P : E' → Prop) [DecidablePred P],
        ((Finset.univ : Finset E').filter P).card =
        ((Finset.univ : Finset E).filter (fun e => P (Sum.inl e))).card +
        ((Finset.univ : Finset (Fin 4)).filter (fun j => P (Sum.inr j))).card := by
      intro P _
      rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
    rw [hsplit_card, hsplit_card]
    cases v' with
    | none =>
      have h1 : ((Finset.univ : Finset E).filter (fun e => t' (Sum.inl e) = none)).card = 0 := by simp [t']
      have h2 : ((Finset.univ : Finset E).filter (fun e => h' (Sum.inl e) = none)).card = 0 := by simp [h']
      have h3 : ((Finset.univ : Finset (Fin 4)).filter (fun j => t' (Sum.inr j) = none)).card = 3 := by
        rw [Finset.card_filter, Fin.sum_univ_four]; simp [t']
      have h4 : ((Finset.univ : Finset (Fin 4)).filter (fun j => h' (Sum.inr j) = none)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; fin_cases j <;> simp [h']
      omega
    | some v =>
      -- Relate internal edges touching v to Deg v - (cut edges touching v)
      have hint_t : ((Finset.univ : Finset E).filter (fun e => t' (Sum.inl e) = some v)).card =
          ((EdgesIn n m t h S).filter (fun e => t e = v.1)).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro e he
          have he' : t e.1 = v.1 := by
            have h1 : t' (Sum.inl e) = some v := (Finset.mem_filter.mp he).2
            exact congrArg Subtype.val (Option.some.inj h1)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, he'⟩
        · intro e he
          simp only [EdgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact ⟨⟨e, he.1⟩, by simp [t', tS, Subtype.ext_iff, he.2], rfl⟩
      have hint_h : ((Finset.univ : Finset E).filter (fun e => h' (Sum.inl e) = some v)).card =
          ((EdgesIn n m t h S).filter (fun e => h e = v.1)).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro e he
          have he' : h e.1 = v.1 := by
            have h1 : h' (Sum.inl e) = some v := (Finset.mem_filter.mp he).2
            exact congrArg Subtype.val (Option.some.inj h1)
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, he'⟩
        · intro e he
          simp only [EdgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact ⟨⟨e, he.1⟩, by simp [h', hS, Subtype.ext_iff, he.2], rfl⟩
      have hdeg_split : ((EdgesIn n m t h S).filter (fun e => t e = v.1)).card +
          ((EdgesIn n m t h S).filter (fun e => h e = v.1)).card +
          ((Cut n m t h S).filter (fun e => t e = v.1 ∨ h e = v.1)).card = Deg n m t h v.1 := by
        rw [deg_eq_inc_card hnl v.1]
        have hdisj1 : Disjoint ((EdgesIn n m t h S).filter (fun e => t e = v.1))
            ((EdgesIn n m t h S).filter (fun e => h e = v.1)) := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact hnl e ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        rw [← Finset.card_union_of_disjoint hdisj1]
        have hunion1 : ((EdgesIn n m t h S).filter (fun e => t e = v.1)) ∪
            ((EdgesIn n m t h S).filter (fun e => h e = v.1)) =
            (EdgesIn n m t h S).filter (fun e => t e = v.1 ∨ h e = v.1) := by
          ext e; simp [and_or_left]
        rw [hunion1]
        have hdisj2 : Disjoint ((EdgesIn n m t h S).filter (fun e => t e = v.1 ∨ h e = v.1))
            ((Cut n m t h S).filter (fun e => t e = v.1 ∨ h e = v.1)) := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          have he1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          have he2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
          exact he2 (iff_of_true he1.1 he1.2)
        rw [← Finset.card_union_of_disjoint hdisj2]
        congr 1
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, EdgesIn, Cut, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro hv_inc
          have hvS : v.1 ∈ S := v.2
          rcases hv_inc with ht | hh
          · by_cases hhS : h e ∈ S
            · left; exact ⟨⟨ht ▸ hvS, hhS⟩, Or.inl ht⟩
            · right; exact ⟨by simp [ht ▸ hvS, hhS], Or.inl ht⟩
          · by_cases htS : t e ∈ S
            · left; exact ⟨⟨htS, hh ▸ hvS⟩, Or.inr hh⟩
            · right; exact ⟨by simp [htS, hh ▸ hvS], Or.inr hh⟩
      -- Count of new edges touching v equals count of cut edges touching v!
      have hcut_v : ((Cut n m t h S).filter (fun e => t e = v.1 ∨ h e = v.1)).card =
          if ∃ i : Fin 5, att i = v then 1 else 0 := by
        by_cases hex : ∃ i : Fin 5, att i = v
        · rw [if_pos hex]
          obtain ⟨i, hi⟩ := hex
          apply Finset.card_eq_one.mpr
          refine ⟨eCut i, ?_⟩
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨heCut, hinc⟩
            obtain ⟨j, rfl⟩ := (heCut_range e).mp heCut
            have hj : att j = v := by
              rcases hatt_end j with ⟨htj, hhj⟩ | ⟨hhj, htj⟩
              · rcases hinc with ht | hh
                · exact Subtype.ext (htj.symm.trans ht)
                · exact absurd (hh ▸ v.2) hhj
              · rcases hinc with ht | hh
                · exact absurd (ht ▸ v.2) htj
                · exact Subtype.ext (hhj.symm.trans hh)
            rw [hatt_inj (hj.trans hi.symm)]
          · rintro rfl
            refine ⟨(heCut_range (eCut i)).mpr ⟨i, rfl⟩, ?_⟩
            rcases hatt_end i with ⟨hti, _⟩ | ⟨hhi, _⟩
            · left; rw [hti, hi]
            · right; rw [hhi, hi]
        · rw [if_neg hex, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e heCut hinc
          obtain ⟨j, rfl⟩ := (heCut_range e).mp heCut
          apply hex
          refine ⟨j, ?_⟩
          rcases hatt_end j with ⟨htj, hhj⟩ | ⟨hhj, htj⟩
          · rcases hinc with ht | hh
            · exact Subtype.ext (htj.symm.trans ht)
            · exact absurd (hh ▸ v.2) hhj
          · rcases hinc with ht | hh
            · exact absurd (ht ▸ v.2) htj
            · exact Subtype.ext (hhj.symm.trans hh)
      have hnew_v : ((Finset.univ : Finset (Fin 4)).filter (fun j => t' (Sum.inr j) = some v)).card +
          ((Finset.univ : Finset (Fin 4)).filter (fun j => h' (Sum.inr j) = some v)).card =
          if ∃ i : Fin 5, att i = v then 1 else 0 := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_four]
        dsimp only [t', h']
        simp only [Fin.reduceEq, ↓reduceIte, Option.some.injEq, reduceCtorEq]
        by_cases hex : ∃ i : Fin 5, att i = v
        · rw [if_pos hex]
          obtain ⟨i, rfl⟩ := hex
          have hne : ∀ a b : Fin 5, a ≠ b → (some (att a) : Option V) ≠ some (att b) :=
            fun a b hab h => hab (hatt_inj (Option.some.inj h))
          rcases hr_all i with h | h | h | h | h <;> rw [h] <;>
            simp [hne _ _ hpq, hne _ _ hpq.symm, hne _ _ hpr0, hne _ _ hpr0.symm,
                  hne _ _ hpr1, hne _ _ hpr1.symm, hne _ _ hpr2, hne _ _ hpr2.symm,
                  hne _ _ hqr0, hne _ _ hqr0.symm, hne _ _ hqr1, hne _ _ hqr1.symm,
                  hne _ _ hqr2, hne _ _ hqr2.symm, hne _ _ hr01, hne _ _ hr01.symm,
                  hne _ _ hr02, hne _ _ hr02.symm, hne _ _ hr12, hne _ _ hr12.symm]
        · rw [if_neg hex]
          have hna : ∀ i : Fin 5, (some (att i) : Option V) ≠ some v :=
            fun i hi => hex ⟨i, Option.some.inj hi⟩
          simp [hna p, hna q, hna r0, hna r1, hna r2]
      have hcv := hCub v.1
      rw [hint_t, hint_h]
      omega
  -- 3. Closed n' m' tFin hFin
  have hClosed' : Closed n' m' tFin hFin := by
    intro U hU1
    -- WLOG eV none ∉ U (else replace U with Finset.univ \ U)
    suffices hNoNone : ∀ U₀ : Finset (Fin n'), eV none ∉ U₀ → (Cut n' m' tFin hFin U₀).card ≠ 1 by
      by_cases hnone : eV none ∈ U
      · apply hNoNone (Finset.univ \ U) (by simp [hnone])
        rw [cut_compl]; exact hU1
      · exact hNoNone U hnone hU1
    intro U₀ hnone hcard1
    let T : Finset (Fin n) := S.filter (fun v => ∃ hv : v ∈ S, eV (some ⟨v, hv⟩) ∈ U₀)
    have hTsub : T ⊆ S := Finset.filter_subset _ _
    have hmemT : ∀ v : V, v.1 ∈ T ↔ eV (some v) ∈ U₀ := by
      intro v
      simp only [T, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨v.2, v.2, h⟩⟩
    -- Compute (Cut_cap U₀).card by splitting E' = E ⊕ Fin 4
    rw [hcut_pull] at hcard1
    have hcap_split : ((Finset.univ : Finset E').filter (fun e => ¬ (eV (t' e) ∈ U₀ ↔ eV (h' e) ∈ U₀))).card =
        ((Finset.univ : Finset E).filter (fun e => ¬ ((tS e).1 ∈ T ↔ (hS e).1 ∈ T))).card +
        ((Finset.univ : Finset (Fin 4)).filter (fun j => ¬ (eV (t' (Sum.inr j)) ∈ U₀ ↔ eV (h' (Sum.inr j)) ∈ U₀))).card := by
      rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
      congr 1
      refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, t', h'] at he ⊢
        rwa [hmemT, hmemT]
      · intro e he
        exact ⟨e, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, t', h', hmemT] at he ⊢; exact he, rfl⟩
    -- Compute (Cut_G T).card by splitting Cut_G T into internal edges of E_S and outer edges in Cut_G S!
    have hG_split : (Cut n m t h T).card =
        ((Finset.univ : Finset E).filter (fun e => ¬ ((tS e).1 ∈ T ↔ (hS e).1 ∈ T))).card +
        ((Finset.univ : Finset (Fin 5)).filter (fun i => (att i).1 ∈ T)).card := by
      have hpart : Cut n m t h T =
          ((Cut n m t h T) ∩ EdgesIn n m t h S) ∪ ((Cut n m t h T) ∩ Cut n m t h S) := by
        ext e
        simp only [Finset.mem_union, Finset.mem_inter, Cut, EdgesIn, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hc
          by_cases htS : t e ∈ S <;> by_cases hhS : h e ∈ S
          · left; exact ⟨hc, htS, hhS⟩
          · right; exact ⟨hc, by simp [htS, hhS]⟩
          · right; exact ⟨hc, by simp [htS, hhS]⟩
          · exfalso
            have htT : t e ∉ T := fun h => htS (hTsub h)
            have hhT : h e ∉ T := fun h => hhS (hTsub h)
            exact hc (iff_of_false htT hhT)
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      have hdisj : Disjoint ((Cut n m t h T) ∩ EdgesIn n m t h S) ((Cut n m t h T) ∩ Cut n m t h S) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        have he1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        have he2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
        exact he2 (iff_of_true he1.1 he1.2)
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      congr 1
      · refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2⟩) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_inter, Cut, EdgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact he.1
        · intro e1 _ e2 _ heq; exact congrArg Subtype.val heq
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, tS, hS] at he
          refine ⟨e.1, ?_, rfl⟩
          simp only [Finset.mem_inter, Cut, EdgesIn, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he, e.2⟩
      · refine Finset.card_bij (fun e he => Classical.choose ((heCut_range e).mp (Finset.mem_inter.mp he).2)) ?_ ?_ ?_
        · intro e he
          have heCut : e ∈ Cut n m t h S := (Finset.mem_inter.mp he).2
          have heT : ¬ (t e ∈ T ↔ h e ∈ T) := (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).2
          let i := Classical.choose ((heCut_range e).mp heCut)
          have hi : eCut i = e := Classical.choose_spec ((heCut_range e).mp heCut)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hatt_end i with ⟨hti, hhi⟩ | ⟨hhi, hti⟩
          · rw [hi] at hti hhi
            have hhT : h e ∉ T := fun h => hhi (hTsub h)
            have htT : t e ∈ T := by by_contra hnt; exact heT (iff_of_false hnt hhT)
            rwa [← hti]
          · rw [hi] at hti hhi
            have htT : t e ∉ T := fun h => hti (hTsub h)
            have hhT : h e ∈ T := by by_contra hnh; exact heT (iff_of_false htT hnh)
            rwa [← hhi]
        · intro e1 h1 e2 h2 heq
          have hi1 := Classical.choose_spec ((heCut_range e1).mp (Finset.mem_inter.mp h1).2)
          have hi2 := Classical.choose_spec ((heCut_range e2).mp (Finset.mem_inter.mp h2).2)
          rw [← hi1, ← hi2, heq]
        · intro i hi
          have hiT : (att i).1 ∈ T := (Finset.mem_filter.mp hi).2
          refine ⟨eCut i, ?_, ?_⟩
          · refine Finset.mem_inter.mpr ⟨?_, (heCut_range (eCut i)).mpr ⟨i, rfl⟩⟩
            simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hatt_end i with ⟨hti, hhi⟩ | ⟨hhi, hti⟩
            · have hhT : h (eCut i) ∉ T := fun h => hhi (hTsub h)
              rw [hti]; simp [hiT, hhT]
            · have htT : t (eCut i) ∉ T := fun h => hti (hTsub h)
              rw [hhi]; simp [hiT, htT]
          · apply eCut.injective
            exact Classical.choose_spec ((heCut_range (eCut i)).mp ((heCut_range (eCut i)).mpr ⟨i, rfl⟩))
    -- Compare the 4 cap edges with the 5 cut edges!
    have h4_eq : ((Finset.univ : Finset (Fin 4)).filter
        (fun j => ¬ (eV (t' (Sum.inr j)) ∈ U₀ ↔ eV (h' (Sum.inr j)) ∈ U₀))).card =
        (if ¬ ((att p).1 ∈ T ↔ (att q).1 ∈ T) then 1 else 0) +
        (if (att r0).1 ∈ T then 1 else 0) +
        (if (att r1).1 ∈ T then 1 else 0) +
        (if (att r2).1 ∈ T then 1 else 0) := by
      rw [Finset.card_filter, Fin.sum_univ_four]
      dsimp only [t', h']
      simp only [Fin.reduceEq, ↓reduceIte, hnone, hmemT, false_iff, not_not]
    have h5_eq : ((Finset.univ : Finset (Fin 5)).filter (fun i => (att i).1 ∈ T)).card =
        (if (att p).1 ∈ T then 1 else 0) +
        (if (att q).1 ∈ T then 1 else 0) +
        (if (att r0).1 ∈ T then 1 else 0) +
        (if (att r1).1 ∈ T then 1 else 0) +
        (if (att r2).1 ∈ T then 1 else 0) := by
      rw [Finset.card_filter, ← hfin5_eq]
      rw [Finset.sum_insert (by simp [hpq, hpr0, hpr1, hpr2]),
          Finset.sum_insert (by simp [hqr0, hqr1, hqr2]),
          Finset.sum_insert (by simp [hr01, hr02]),
          Finset.sum_pair hr12]
      omega
    by_cases hpT : (att p).1 ∈ T <;> by_cases hqT : (att q).1 ∈ T
    · -- Both att p and att q in T: Cut_G T has card 3, |T| ≥ 2, |univ \ T| ≥ 5 ≥ 2!
      have hCut3 : (Cut n m t h T).card = 3 := by
        simp only [hpT, hqT, iff_self, not_true_eq_false, ↓reduceIte] at h4_eq h5_eq
        omega
      have hT2 : 2 ≤ T.card := by
        have hsub : ({(att p).1, (att q).1} : Finset (Fin n)) ⊆ T := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hne : (att p).1 ≠ (att q).1 := fun h => hpq (hatt_inj (Subtype.ext h))
        calc 2 = ({(att p).1, (att q).1} : Finset (Fin n)).card := (Finset.card_pair hne).symm
          _ ≤ T.card := Finset.card_le_card hsub
      have hTc2 : 2 ≤ (Finset.univ \ T).card := by
        have hsub : Finset.univ \ S ⊆ Finset.univ \ T := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hTsub
        have := Finset.card_le_card hsub
        omega
      exact hNo3 T hT2 hTc2 hCut3
    · have hCut1 : (Cut n m t h T).card = 1 := by
        simp only [hpT, hqT, iff_false, not_true_eq_false, not_false_eq_true, ↓reduceIte] at h4_eq h5_eq
        omega
      exact hClosed T hCut1
    · have hCut1 : (Cut n m t h T).card = 1 := by
        simp only [hpT, hqT, false_iff, not_false_eq_true, not_true_eq_false, ↓reduceIte] at h4_eq h5_eq
        omega
      exact hClosed T hCut1
    · have hCut1 : (Cut n m t h T).card = 1 := by
        simp only [hpT, hqT, iff_self, not_true_eq_false, ↓reduceIte] at h4_eq h5_eq
        omega
      exact hClosed T hCut1
  -- 4. Apply minimality hMin to get a nowhere-zero ZMod 5 flow fFin on the cap!
  obtain ⟨fFin, hBI_fin, hnz_fin⟩ := hMin n' m' tFin hFin hn'_lt hClosed' hCub'
  let f' : E' → K := fun e => fFin (eE e)
  have hnz' : ∀ e : E', f' e ≠ 0 := fun e => hnz_fin (eE e)
  have hBI' : ∀ v' : V', BIgen t' h' f' v' = 0 := by
    intro v'
    have hv := hBI_fin (eV v')
    unfold BI at hv
    unfold BIgen
    trans (∑ e : Fin m', ((if tFin e = eV v' then fFin e else (0 : K)) -
        (if hFin e = eV v' then fFin e else (0 : K))))
    · refine Fintype.sum_equiv eE _ _ fun e => ?_
      dsimp only [f', tFin, hFin]
      have h1 : (eV (t' (eE.symm (eE e))) = eV v') ↔ (t' e = v') := by
        rw [eE.symm_apply_apply]; exact EmbeddingLike.apply_eq_iff_eq eV
      have h2 : (eV (h' (eE.symm (eE e))) = eV v') ↔ (h' e = v') := by
        rw [eE.symm_apply_apply]; exact EmbeddingLike.apply_eq_iff_eq eV
      by_cases ht : t' e = v' <;> by_cases hh : h' e = v' <;>
        simp [ht, hh, h1, h2]
    · exact hv
  -- Extract boundary vector a : Fin 5 → K and internal flow fS : E → K!
  let a : Fin 5 → K := fun i =>
    if i = p then f' (Sum.inr 0)
    else if i = q then -f' (Sum.inr 0)
    else if i = r0 then -f' (Sum.inr 1)
    else if i = r1 then -f' (Sum.inr 2)
    else -f' (Sum.inr 3)
  have hap : a p = f' (Sum.inr 0) := by simp [a]
  have haq : a q = -f' (Sum.inr 0) := by simp [a, hpq.symm]
  have har0 : a r0 = -f' (Sum.inr 1) := by simp [a, hpr0.symm, hqr0.symm]
  have har1 : a r1 = -f' (Sum.inr 2) := by simp [a, hpr1.symm, hqr1.symm, hr01.symm]
  have har2 : a r2 = -f' (Sum.inr 3) := by simp [a, hpr2.symm, hqr2.symm, hr02.symm, hr12.symm]
  have ha_nz : ∀ i : Fin 5, a i ≠ 0 := by
    intro i
    rcases hr_all i with rfl | rfl | rfl | rfl | rfl
    · rw [hap]; exact hnz' _
    · rw [haq]; exact neg_ne_zero.mpr (hnz' _)
    · rw [har0]; exact neg_ne_zero.mpr (hnz' _)
    · rw [har1]; exact neg_ne_zero.mpr (hnz' _)
    · rw [har2]; exact neg_ne_zero.mpr (hnz' _)
  have ha_pq : a p + a q = 0 := by rw [hap, haq, add_neg_cancel]
  have hBI_none : f' (Sum.inr 1) + f' (Sum.inr 2) + f' (Sum.inr 3) = 0 := by
    have h0 := hBI' none
    unfold BIgen at h0
    rw [Fintype.sum_sum_type] at h0
    have hinl : ∑ e : E, ((if t' (Sum.inl e) = none then f' (Sum.inl e) else (0 : K)) -
        (if h' (Sum.inl e) = none then f' (Sum.inl e) else (0 : K))) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      dsimp only [t', h']
      simp only [reduceCtorEq, ↓reduceIte, sub_self]
    rw [hinl, zero_add, Fin.sum_univ_four] at h0
    dsimp only [t', h'] at h0
    simp only [Fin.reduceEq, ↓reduceIte, reduceCtorEq, sub_zero, sub_self, zero_add] at h0
    simpa [add_assoc] using h0
  have ha_sum : ∑ i : Fin 5, a i = 0 := by
    rw [← hfin5_eq, Finset.sum_insert (by simp [hpq, hpr0, hpr1, hpr2]),
        Finset.sum_insert (by simp [hqr0, hqr1, hqr2]),
        Finset.sum_insert (by simp [hr01, hr02]),
        Finset.sum_pair hr12, hap, haq, har0, har1, har2]
    have : f' (Sum.inr 0) + (-f' (Sum.inr 0) + (-f' (Sum.inr 1) + (-f' (Sum.inr 2) + -f' (Sum.inr 3)))) =
        -(f' (Sum.inr 1) + f' (Sum.inr 2) + f' (Sum.inr 3)) := by ring
    rw [this, hBI_none, neg_zero]
  refine ⟨a, ⟨ha_nz, ha_sum⟩, ha_pq, ?_⟩
  unfold NpoleGen
  refine Finset.card_pos.mpr ⟨fun e => f' (Sum.inl e), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun e => hnz' (Sum.inl e), fun v => ?_⟩
  have hv := hBI' (some v)
  unfold BIgen at hv ⊢
  rw [Fintype.sum_sum_type] at hv
  have hso : ∀ x y : V, ((some x : Option V) = some y) ↔ x = y := fun _ _ => ⟨Option.some.inj, congrArg some⟩
  have hinl : (∑ e : E, ((if t' (Sum.inl e) = some v then f' (Sum.inl e) else (0 : K)) -
      (if h' (Sum.inl e) = some v then f' (Sum.inl e) else (0 : K)))) =
      ∑ e : E, ((if tS e = v then f' (Sum.inl e) else (0 : K)) -
      (if hS e = v then f' (Sum.inl e) else (0 : K))) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [t', h']
    by_cases h1 : tS e = v <;> by_cases h2 : hS e = v <;> simp [hso, h1, h2]
  have hinr : (∑ j : Fin 4, ((if t' (Sum.inr j) = some v then f' (Sum.inr j) else (0 : K)) -
      (if h' (Sum.inr j) = some v then f' (Sum.inr j) else (0 : K)))) =
      ∑ i : Fin 5, if att i = v then a i else (0 : K) := by
    rw [Fin.sum_univ_four, ← hfin5_eq,
        Finset.sum_insert (by simp [hpq, hpr0, hpr1, hpr2]),
        Finset.sum_insert (by simp [hqr0, hqr1, hqr2]),
        Finset.sum_insert (by simp [hr01, hr02]),
        Finset.sum_pair hr12, hap, haq, har0, har1, har2]
    dsimp only [t', h']
    simp only [Fin.reduceEq, ↓reduceIte, hso, reduceCtorEq, zero_sub]
    by_cases h1 : att p = v <;> by_cases h2 : att q = v <;>
    by_cases h3 : att r0 = v <;> by_cases h4 : att r1 = v <;> by_cases h5 : att r2 = v <;>
    simp [hso, h1, h2, h3, h4, h5] <;> try ring
  rw [hinl, hinr] at hv
  exact hv

lemma glue_flows_contra {n m : ℕ} {t h : Fin m → Fin n}
    (hNotFull : ¬ Full n m t h)
    (S : Finset (Fin n))
    (eCut : Fin 5 ↪ Fin m)
    (heCut_range : ∀ e : Fin m, e ∈ Cut n m t h S ↔ ∃ i : Fin 5, eCut i = e)
    (u : Fin 5 → {v : Fin n // v ∈ S})
    (w : Fin 5 → {v : Fin n // v ∈ Finset.univ \ S})
    (huw : ∀ i : Fin 5, (t (eCut i) = (u i).1 ∧ h (eCut i) = (w i).1) ∨
                        (h (eCut i) = (u i).1 ∧ t (eCut i) = (w i).1)) :
    let V₁ := {v : Fin n // v ∈ S}
    let E₁ := {e : Fin m // t e ∈ S ∧ h e ∈ S}
    let t₁ : E₁ → V₁ := fun e => ⟨t e.1, e.2.1⟩
    let h₁ : E₁ → V₁ := fun e => ⟨h e.1, e.2.2⟩
    let V₂ := {v : Fin n // v ∈ Finset.univ \ S}
    let E₂ := {e : Fin m // t e ∈ Finset.univ \ S ∧ h e ∈ Finset.univ \ S}
    let t₂ : E₂ → V₂ := fun e => ⟨t e.1, e.2.1⟩
    let h₂ : E₂ → V₂ := fun e => ⟨h e.1, e.2.2⟩
    ∀ a : Fin 5 → K, ValidBdry a → NpoleGen t₁ h₁ u a = 0 ∨ NpoleGen t₂ h₂ w a = 0 := by
  intro V₁ E₁ t₁ h₁ V₂ E₂ t₂ h₂ a ha
  by_contra hboth
  push_neg at hboth
  obtain ⟨hpos1, hpos2⟩ := hboth
  obtain ⟨f₁, hf₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos1)
  obtain ⟨f₂_raw, hf₂_raw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos2)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂_raw
  let f₂ : E₂ → K := fun e => -f₂_raw e
  have hf₂ : (∀ e : E₂, f₂ e ≠ (0 : K)) ∧
      ∀ v : V₂, BIgen t₂ h₂ f₂ v + (∑ i : Fin 5, if w i = v then -a i else (0 : K)) = (0 : K) := by
    refine ⟨fun e => neg_ne_zero.mpr (hf₂_raw.1 e), fun v => ?_⟩
    have hBI : BIgen t₂ h₂ f₂ v = -BIgen t₂ h₂ f₂_raw v := by
      unfold BIgen
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [f₂]
      by_cases ht : t₂ e = v <;> by_cases hh : h₂ e = v <;> simp [ht, hh]
    have hAtt : (∑ i : Fin 5, if w i = v then -a i else (0 : K)) =
        -(∑ i : Fin 5, if w i = v then a i else (0 : K)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : w i = v <;> simp [h]
    rw [hBI, hAtt, ← neg_add]
    have hEq : BIgen t₂ h₂ f₂_raw v + (∑ i : Fin 5, if w i = v then a i else (0 : K)) = 0 :=
      (congrArg (BIgen t₂ h₂ f₂_raw v + ·) (sum_ite_congr (fun i => w i = v) a)).trans (hf₂_raw.2 v)
    rw [hEq, neg_zero]
  -- Define glued flow f : Fin m → K
  let f : Fin m → K := fun e =>
    if h1 : t e ∈ S ∧ h e ∈ S then f₁ ⟨e, h1⟩
    else if h2 : t e ∈ Finset.univ \ S ∧ h e ∈ Finset.univ \ S then f₂ ⟨e, h2⟩
    else
      if hc : e ∈ Cut n m t h S then
        let i := Classical.choose ((heCut_range e).mp hc)
        if t e = (u i).1 then a i else -a i
      else 1
  apply hNotFull
  refine ⟨f, ?_, ?_⟩
  · intro x
    -- Partition Fin m into E₁, E₂, Cut S
    have hE_part : (Finset.univ : Finset (Fin m)) =
        EdgesIn n m t h S ∪ EdgesIn n m t h (Finset.univ \ S) ∪ Cut n m t h S := by
      ext e
      simp only [Finset.mem_univ, Finset.mem_union, EdgesIn, Cut, Finset.mem_filter, true_and,
        Finset.mem_sdiff, true_iff]
      by_cases ht : t e ∈ S <;> by_cases hh : h e ∈ S <;> tauto
    have hd12 : Disjoint (EdgesIn n m t h S) (EdgesIn n m t h (Finset.univ \ S)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [EdgesIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at h1 h2
      exact h2.1 h1.1
    have hd12c : Disjoint (EdgesIn n m t h S ∪ EdgesIn n m t h (Finset.univ \ S)) (Cut n m t h S) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_union, EdgesIn, Cut, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff] at h1 h2
      rcases h1 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact h2 (iff_of_true ht hh)
      · exact h2 (iff_of_false ht hh)
    unfold BI
    rw [hE_part, Finset.sum_union hd12c, Finset.sum_union hd12]
    -- Helper for Cut S sum: reindex by eCut : Fin 5 ↪ Fin m
    have hCut_eq : Cut n m t h S = Finset.univ.map eCut := by
      ext e
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact heCut_range e
    have hf_cut : ∀ i : Fin 5, f (eCut i) = if t (eCut i) = (u i).1 then a i else -a i := by
      intro i
      have hmem : eCut i ∈ Cut n m t h S := (heCut_range (eCut i)).mpr ⟨i, rfl⟩
      have hnot1 : ¬ (t (eCut i) ∈ S ∧ h (eCut i) ∈ S) := by
        intro h1; exact (Finset.mem_filter.mp hmem).2 (iff_of_true h1.1 h1.2)
      have hnot2 : ¬ (t (eCut i) ∈ Finset.univ \ S ∧ h (eCut i) ∈ Finset.univ \ S) := by
        intro h2
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h2
        exact (Finset.mem_filter.mp hmem).2 (iff_of_false h2.1 h2.2)
      have hch : Classical.choose ((heCut_range (eCut i)).mp hmem) = i :=
        eCut.injective (Classical.choose_spec ((heCut_range (eCut i)).mp hmem))
      simp only [f, dif_neg hnot1, dif_neg hnot2, dif_pos hmem, hch]
    by_cases hx : x ∈ S
    · -- x ∈ S: E₂ sum is 0, E₁ sum is BIgen f₁ ⟨x, hx⟩, Cut sum is ∑ (if u i = ⟨x, hx⟩ then a i else 0)
      have hE2_zero : ∑ e ∈ EdgesIn n m t h (Finset.univ \ S),
          ((if t e = x then f e else 0) - (if h e = x then f e else 0)) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        simp only [EdgesIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at he
        have ht : t e ≠ x := fun h => he.1 (h ▸ hx)
        have hh : h e ≠ x := fun h => he.2 (h ▸ hx)
        simp [ht, hh]
      have hE1_eq : ∑ e ∈ EdgesIn n m t h S,
          ((if t e = x then f e else 0) - (if h e = x then f e else 0)) =
          BIgen t₁ h₁ f₁ ⟨x, hx⟩ := by
        unfold BIgen
        symm
        refine Finset.sum_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
        · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
        · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
        · intro e _
          have hfe : f e.1 = f₁ e := by dsimp only [f]; rw [dif_pos e.2]
          rw [hfe]
          have h1eq : (t₁ e = ⟨x, hx⟩) ↔ t e.1 = x := Subtype.ext_iff
          have h2eq : (h₁ e = ⟨x, hx⟩) ↔ h e.1 = x := Subtype.ext_iff
          by_cases ht : t e.1 = x <;> by_cases hh : h e.1 = x <;> simp [h1eq, h2eq, ht, hh]
      have hC_eq : ∑ e ∈ Cut n m t h S,
          ((if t e = x then f e else 0) - (if h e = x then f e else 0)) =
          ∑ i : Fin 5, if u i = ⟨x, hx⟩ then a i else (0 : K) := by
        rw [hCut_eq, Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hf_cut i]
        have hwx : (w i).1 ≠ x := fun h => (Finset.mem_sdiff.mp (w i).2).2 (h ▸ hx)
        rcases huw i with ⟨hti, hhi⟩ | ⟨hhi, hti⟩
        · rw [if_pos hti, hti, hhi, if_neg hwx, sub_zero]
          by_cases hux : (u i).1 = x <;> simp [Subtype.ext_iff, hux]
        · have hne : t (eCut i) ≠ (u i).1 := by
            rw [hti]; intro heq
            exact (Finset.mem_sdiff.mp (w i).2).2 (heq ▸ (u i).2)
          rw [if_neg hne, hti, hhi, if_neg hwx, zero_sub]
          by_cases hux : (u i).1 = x <;> simp [Subtype.ext_iff, hux]
      rw [hE1_eq, hE2_zero, add_zero, hC_eq]
      exact hf₁.2 ⟨x, hx⟩
    · -- x ∈ Finset.univ \ S
      have hx' : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      have hE1_zero : ∑ e ∈ EdgesIn n m t h S,
          ((if t e = x then f e else 0) - (if h e = x then f e else 0)) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        simp only [EdgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
        have ht : t e ≠ x := fun h => hx (h ▸ he.1)
        have hh : h e ≠ x := fun h => hx (h ▸ he.2)
        simp [ht, hh]
      have hE2_eq : ∑ e ∈ EdgesIn n m t h (Finset.univ \ S),
          ((if t e = x then f e else 0) - (if h e = x then f e else 0)) =
          BIgen t₂ h₂ f₂ ⟨x, hx'⟩ := by
        unfold BIgen
        symm
        refine Finset.sum_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
        · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
        · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
        · intro e _
          have hnot1 : ¬ (t e.1 ∈ S ∧ h e.1 ∈ S) := fun h1 =>
            (Finset.mem_sdiff.mp e.2.1).2 h1.1
          have hfe : f e.1 = f₂ e := by dsimp only [f]; rw [dif_neg hnot1, dif_pos e.2]
          rw [hfe]
          have h1eq : (t₂ e = ⟨x, hx'⟩) ↔ t e.1 = x := Subtype.ext_iff
          have h2eq : (h₂ e = ⟨x, hx'⟩) ↔ h e.1 = x := Subtype.ext_iff
          by_cases ht : t e.1 = x <;> by_cases hh : h e.1 = x <;> simp [h1eq, h2eq, ht, hh]
      have hC_eq : ∑ e ∈ Cut n m t h S,
          ((if t e = x then f e else 0) - (if h e = x then f e else 0)) =
          ∑ i : Fin 5, if w i = ⟨x, hx'⟩ then -a i else 0 := by
        rw [hCut_eq, Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hf_cut i]
        have hux : (u i).1 ≠ x := fun h => hx (h ▸ (u i).2)
        rcases huw i with ⟨hti, hhi⟩ | ⟨hhi, hti⟩
        · rw [if_pos hti, hti, hhi, if_neg hux, zero_sub]
          by_cases hwx : (w i).1 = x <;> simp [Subtype.ext_iff, hwx]
        · have hne : t (eCut i) ≠ (u i).1 := by
            rw [hti]; intro heq
            exact (Finset.mem_sdiff.mp (w i).2).2 (heq ▸ (u i).2)
          rw [if_neg hne, hti, hhi, if_neg hux, sub_zero]
          by_cases hwx : (w i).1 = x <;> simp [Subtype.ext_iff, hwx]
      rw [hE1_zero, zero_add, hE2_eq, hC_eq]
      exact hf₂.2 ⟨x, hx'⟩
  · intro e
    dsimp only [f]
    split_ifs with h1 h2 hc
    · exact hf₁.1 ⟨e, h1⟩
    · exact hf₂.1 ⟨e, h2⟩
    · exact ha.1 _
    · exact neg_ne_zero.mpr (ha.1 _)
    · decide

abbrev BFSStmt : Prop := by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (t h : E → V) (k : ℕ) (att : Fin k → V),
    let K : Type := ZMod 5
    let BI : (E → K) → V → K := fun f x =>
      ∑ e : E, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
    let Npole : (Fin k → K) → ℕ := fun a =>
      ((Finset.univ : Finset (E → K)).filter (fun f : E → K =>
        (∀ e : E, f e ≠ (0 : K)) ∧
        ∀ v : V, BI f v + (∑ i : Fin k, if att i = v then a i else (0 : K)) = (0 : K))).card
    let IsPart2 : Finset (Finset (Fin k)) → Prop := fun P =>
      (∀ B ∈ P, 2 ≤ B.card) ∧
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
      (∀ i : Fin k, ∃ B ∈ P, i ∈ B)
    let PartInd : Finset (Finset (Fin k)) → (Fin k → K) → ℤ := fun P a =>
      if (∀ B ∈ P, (∑ i ∈ B, a i) = (0 : K)) then (1 : ℤ) else (0 : ℤ)
    ∃ c : Finset (Finset (Fin k)) → ℤ,
      (∀ P : Finset (Finset (Fin k)), c P ≠ (0 : ℤ) → IsPart2 P) ∧
      ∀ a : Fin k → K, (∀ i : Fin k, a i ≠ (0 : K)) → (∑ i : Fin k, a i) = (0 : K) →
        (Npole a : ℤ) = ∑ P : Finset (Finset (Fin k)), c P * PartInd P a

lemma cycConn_six
    (hBFS : BFSStmt)
    {n m : ℕ} {t h : Fin m → Fin n}
    (hClosed : Closed n m t h) (hCub : Cubic n m t h) (hNotFull : ¬ Full n m t h)
    (hMin : ∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
      n' < n → Closed n' m' t' h' → Cubic n' m' t' h' → Full n' m' t' h')
    (hNo2 : ∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 2)
    (hNo3 : ∀ S : Finset (Fin n), 2 ≤ S.card → 2 ≤ (Finset.univ \ S).card → (Cut n m t h S).card ≠ 3)
    (hCyc5 : CycConn n m 5 t h)
    (hG5 : GirthGe n m 5 t h) :
    CycConn n m 6 t h := by
  intro S hCycS hCycSc
  by_contra hlt6
  have hge5 : 5 ≤ (Cut n m t h S).card := hCyc5 S hCycS hCycSc
  have hCut5 : (Cut n m t h S).card = 5 := by omega
  have hnl := no_loop_of_girth hG5 (by omega)
  have hS5 : 5 ≤ S.card := card_ge_five_of_hasCycle hCub hG5 hCycS
  have hSc5 : 5 ≤ (Finset.univ \ S).card := card_ge_five_of_hasCycle hCub hG5 hCycSc
  have hMatch := cut_five_matching hCub hNo2 hCyc5 hG5 hCycS hCycSc hCut5
  -- Index Cut S by Fin 5
  let eCutEquiv : {e : Fin m // e ∈ Cut n m t h S} ≃ Fin 5 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hCut5)
  let eCut : Fin 5 ↪ Fin m :=
    ⟨fun i => (eCutEquiv.symm i).1, fun i j hij => eCutEquiv.symm.injective (Subtype.ext hij)⟩
  have heCut_mem : ∀ i : Fin 5, eCut i ∈ Cut n m t h S := fun i => (eCutEquiv.symm i).2
  have heCut_range : ∀ e : Fin m, e ∈ Cut n m t h S ↔ ∃ i : Fin 5, eCut i = e := by
    intro e
    constructor
    · intro he; exact ⟨eCutEquiv ⟨e, he⟩, by show (eCutEquiv.symm (eCutEquiv ⟨e, he⟩)).1 = e; simp⟩
    · rintro ⟨i, rfl⟩; exact heCut_mem i
  let V₁ := {v : Fin n // v ∈ S}
  let V₂ := {v : Fin n // v ∈ Finset.univ \ S}
  let u : Fin 5 → V₁ := fun i =>
    if ht : t (eCut i) ∈ S then ⟨t (eCut i), ht⟩
    else ⟨h (eCut i), by
      have hc := (Finset.mem_filter.mp (heCut_mem i)).2
      by_contra hh; exact hc (iff_of_false ht hh)⟩
  let w : Fin 5 → V₂ := fun i =>
    if ht : t (eCut i) ∈ S then ⟨h (eCut i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      have hc := (Finset.mem_filter.mp (heCut_mem i)).2
      intro hh; exact hc (iff_of_true ht hh)⟩⟩
    else ⟨t (eCut i), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have huw : ∀ i : Fin 5, (t (eCut i) = (u i).1 ∧ h (eCut i) = (w i).1) ∨
      (h (eCut i) = (u i).1 ∧ t (eCut i) = (w i).1) := by
    intro i
    by_cases ht : t (eCut i) ∈ S
    · left; simp [u, w, ht]
    · right; simp [u, w, ht]
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hcard_ge2 : 2 ≤ ((Cut n m t h S).filter (fun e => t e = (u i).1 ∨ h e = (u i).1)).card := by
      have hsub : ({eCut i, eCut j} : Finset (Fin m)) ⊆
          (Cut n m t h S).filter (fun e => t e = (u i).1 ∨ h e = (u i).1) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · refine Finset.mem_filter.mpr ⟨heCut_mem i, ?_⟩
          rcases huw i with ⟨ht, _⟩ | ⟨hh, _⟩
          · exact Or.inl ht
          · exact Or.inr hh
        · refine Finset.mem_filter.mpr ⟨heCut_mem j, ?_⟩
          rcases huw j with ⟨ht, _⟩ | ⟨hh, _⟩
          · exact Or.inl (ht.trans (congrArg Subtype.val hij.symm))
          · exact Or.inr (hh.trans (congrArg Subtype.val hij.symm))
      calc 2 = ({eCut i, eCut j} : Finset (Fin m)).card := (Finset.card_pair (fun h => hne (eCut.injective h))).symm
        _ ≤ _ := Finset.card_le_card hsub
    have := hMatch (u i).1
    omega
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have hcard_ge2 : 2 ≤ ((Cut n m t h S).filter (fun e => t e = (w i).1 ∨ h e = (w i).1)).card := by
      have hsub : ({eCut i, eCut j} : Finset (Fin m)) ⊆
          (Cut n m t h S).filter (fun e => t e = (w i).1 ∨ h e = (w i).1) := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · refine Finset.mem_filter.mpr ⟨heCut_mem i, ?_⟩
          rcases huw i with ⟨_, hh⟩ | ⟨_, ht⟩
          · exact Or.inr hh
          · exact Or.inl ht
        · refine Finset.mem_filter.mpr ⟨heCut_mem j, ?_⟩
          rcases huw j with ⟨_, hh⟩ | ⟨_, ht⟩
          · exact Or.inr (hh.trans (congrArg Subtype.val hij.symm))
          · exact Or.inl (ht.trans (congrArg Subtype.val hij.symm))
      calc 2 = ({eCut i, eCut j} : Finset (Fin m)).card := (Finset.card_pair (fun h => hne (eCut.injective h))).symm
        _ ≤ _ := Finset.card_le_card hsub
    have := hMatch (w i).1
    omega
  let E₁ := {e : Fin m // t e ∈ S ∧ h e ∈ S}
  let t₁ : E₁ → V₁ := fun e => ⟨t e.1, e.2.1⟩
  let h₁ : E₁ → V₁ := fun e => ⟨h e.1, e.2.2⟩
  let E₂ := {e : Fin m // t e ∈ Finset.univ \ S ∧ h e ∈ Finset.univ \ S}
  let t₂ : E₂ → V₂ := fun e => ⟨t e.1, e.2.1⟩
  let h₂ : E₂ → V₂ := fun e => ⟨h e.1, e.2.2⟩
  obtain ⟨c₁, hc₁, hspan₁⟩ := hBFS V₁ E₁ t₁ h₁ 5 u
  obtain ⟨c₂, hc₂, hspan₂⟩ := hBFS V₂ E₂ t₂ h₂ 5 w
  have hCap₁ := side_cap_pos hClosed hCub hNo3 hnl hMin S hSc5 eCut heCut_range u hu_inj (fun i => by
    rcases huw i with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · left; exact ⟨ht, hh ▸ (Finset.mem_sdiff.mp (w i).2).2⟩
    · right; exact ⟨hh, ht ▸ (Finset.mem_sdiff.mp (w i).2).2⟩)
  have hSc_compl : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
  have hCap₂ := side_cap_pos hClosed hCub hNo3 hnl hMin (Finset.univ \ S) (by rwa [hSc_compl])
    eCut (fun e => by rw [cut_compl]; exact heCut_range e) w hw_inj (fun i => by
      rcases huw i with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · right; exact ⟨hh, by simp [ht, (u i).2]⟩
      · left; exact ⟨ht, by simp [hh, (u i).2]⟩)
  have hDisj := glue_flows_contra hNotFull S eCut heCut_range u w huw
  have hN1_eq : ∀ a, ValidBdry a → (NpoleGen t₁ h₁ u a : ℤ) =
      ∑ P : Finset (Finset (Fin 5)), c₁ P * PartInd P a := by
    intro a ha
    have hs := hspan₁ a ha.1 ha.2
    refine (congrArg (Nat.cast (R := ℤ)) ?_).trans (hs.trans ?_)
    · unfold NpoleGen BIgen
      refine card_filter_eq_of_iff (fun f => and_congr Iff.rfl (forall_congr' fun v => ?_))
      exact iff_of_eq (congrArg (· = (0 : K)) (congrArg₂ (· + ·)
        (sum_sub_ite_congr (fun e => t₁ e = v) (fun e => h₁ e = v) f)
        (sum_ite_congr (fun i => u i = v) a)))
    · exact sum_univ_congr fun P => congrArg (c₁ P * ·) (ite_dec_eq 1 0)
  have hN2_eq : ∀ a, ValidBdry a → (NpoleGen t₂ h₂ w a : ℤ) =
      ∑ P : Finset (Finset (Fin 5)), c₂ P * PartInd P a := by
    intro a ha
    have hs := hspan₂ a ha.1 ha.2
    refine (congrArg (Nat.cast (R := ℤ)) ?_).trans (hs.trans ?_)
    · unfold NpoleGen BIgen
      refine card_filter_eq_of_iff (fun f => and_congr Iff.rfl (forall_congr' fun v => ?_))
      exact iff_of_eq (congrArg (· = (0 : K)) (congrArg₂ (· + ·)
        (sum_sub_ite_congr (fun e => t₂ e = v) (fun e => h₂ e = v) f)
        (sum_ite_congr (fun i => w i = v) a)))
    · exact sum_univ_congr fun P => congrArg (c₂ P * ·) (ite_dec_eq 1 0)
  exact five_cut_algebra_contra c₁ c₂ hc₁ hc₂ (NpoleGen t₁ h₁ u) (NpoleGen t₂ h₂ w)
    hN1_eq hN2_eq hDisj hCap₁ hCap₂

/-! ## Section 4: Moore bound 10, forest edge bound, and Girth ≥ 6 -/

lemma other_end_exists {n m : ℕ} {t h : Fin m → Fin n} (hnl : ∀ e, t e ≠ h e)
    (v : Fin n) (e : Fin m) (hinc : t e = v ∨ h e = v) :
    ∃ w : Fin n, w ≠ v ∧ isEnd t h e v w := by
  rcases hinc with ht | hh
  · exact ⟨h e, fun heq => hnl e (ht.trans heq.symm), Or.inl ⟨ht, rfl⟩⟩
  · exact ⟨t e, fun heq => hnl e (heq.trans hh.symm), Or.inr ⟨rfl, hh⟩⟩

lemma adj_three_distinct {n m : ℕ} {t h : Fin m → Fin n}
    (hCub : Cubic n m t h) (hG5 : GirthGe n m 5 t h) (v : Fin n) :
    ∃ (w₁ w₂ w₃ : Fin n) (e₁ e₂ e₃ : Fin m),
      w₁ ≠ v ∧ w₂ ≠ v ∧ w₃ ≠ v ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧
      isEnd t h e₁ v w₁ ∧ isEnd t h e₂ v w₂ ∧ isEnd t h e₃ v w₃ := by
  have hnl := no_loop_of_girth hG5 (by omega)
  have hcard : (Finset.univ.filter (fun e : Fin m => t e = v ∨ h e = v)).card = 3 := by
    rw [← deg_eq_inc_card hnl v]; exact hCub v
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcard
  have hm1 : t e₁ = v ∨ h e₁ = v := by
    have hmem : e₁ ∈ Finset.univ.filter (fun e : Fin m => t e = v ∨ h e = v) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hm2 : t e₂ = v ∨ h e₂ = v := by
    have hmem : e₂ ∈ Finset.univ.filter (fun e : Fin m => t e = v ∨ h e = v) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hm3 : t e₃ = v ∨ h e₃ = v := by
    have hmem : e₃ ∈ Finset.univ.filter (fun e : Fin m => t e = v ∨ h e = v) := by rw [hset]; simp
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨w₁, hw1v, he1⟩ := other_end_exists hnl v e₁ hm1
  obtain ⟨w₂, hw2v, he2⟩ := other_end_exists hnl v e₂ hm2
  obtain ⟨w₃, hw3v, he3⟩ := other_end_exists hnl v e₃ hm3
  have hneq_end : ∀ {a b : Fin m} {x y : Fin n}, a ≠ b → isEnd t h a v x → isEnd t h b v y → x ≠ y := by
    intro a b x y hab ha hb hxy
    subst hxy
    apply no_parallel_of_girth hG5 (by omega) hab
    rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  exact ⟨w₁, w₂, w₃, e₁, e₂, e₃, hw1v, hw2v, hw3v,
    hneq_end h12 he1 he2, hneq_end h13 he1 he3, hneq_end h23 he2 he3, he1, he2, he3⟩

lemma other_two_neighbors {n m : ℕ} {t h : Fin m → Fin n}
    (hCub : Cubic n m t h) (hG5 : GirthGe n m 5 t h) {v u : Fin n} (huv : u ≠ v)
    {e₀ : Fin m} (he₀ : isEnd t h e₀ u v) :
    ∃ (a b : Fin n) (ea eb : Fin m),
      a ≠ v ∧ b ≠ v ∧ a ≠ u ∧ b ≠ u ∧ a ≠ b ∧
      isEnd t h ea v a ∧ isEnd t h eb v b := by
  obtain ⟨w₁, w₂, w₃, e₁, e₂, e₃, h1v, h2v, h3v, h12, h13, h23, he1, he2, he3⟩ :=
    adj_three_distinct hCub hG5 v
  have hnl := no_loop_of_girth hG5 (by omega)
  have hcard : (Finset.univ.filter (fun e : Fin m => t e = v ∨ h e = v)).card = 3 := by
    rw [← deg_eq_inc_card hnl v]; exact hCub v
  have h12e : e₁ ≠ e₂ := by intro h; subst h; rcases he1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he2 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  have h13e : e₁ ≠ e₃ := by intro h; subst h; rcases he1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he3 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  have h23e : e₂ ≠ e₃ := by intro h; subst h; rcases he2 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he3 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
  have hsub : ({e₁, e₂, e₃} : Finset (Fin m)) ⊆ Finset.univ.filter (fun e => t e = v ∨ h e = v) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases he with rfl | rfl | rfl
    · rcases he1 with ⟨a, _⟩ | ⟨_, a⟩; exact Or.inl a; exact Or.inr a
    · rcases he2 with ⟨a, _⟩ | ⟨_, a⟩; exact Or.inl a; exact Or.inr a
    · rcases he3 with ⟨a, _⟩ | ⟨_, a⟩; exact Or.inl a; exact Or.inr a
  have hset : ({e₁, e₂, e₃} : Finset (Fin m)) = Finset.univ.filter (fun e => t e = v ∨ h e = v) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard, Finset.card_insert_of_notMem (by simp [h12e, h13e]), Finset.card_pair h23e]
  have he0_mem : e₀ ∈ ({e₁, e₂, e₃} : Finset (Fin m)) := by
    rw [hset]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases he₀ with ⟨_, b⟩ | ⟨b, _⟩; exact Or.inr b; exact Or.inl b
  simp only [Finset.mem_insert, Finset.mem_singleton] at he0_mem
  rcases he0_mem with rfl | rfl | rfl
  · have hwu : w₁ = u := by rcases he₀ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he1 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    subst hwu
    exact ⟨w₂, w₃, e₂, e₃, h2v, h3v, h12.symm, h13.symm, h23, he2, he3⟩
  · have hwu : w₂ = u := by rcases he₀ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he2 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    subst hwu
    exact ⟨w₁, w₃, e₁, e₃, h1v, h3v, h12, h23.symm, h13, he1, he3⟩
  · have hwu : w₃ = u := by rcases he₀ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases he3 with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all
    subst hwu
    exact ⟨w₁, w₂, e₁, e₂, h1v, h2v, h13, h23, h12, he1, he2⟩

lemma moore_bound_ten {n m : ℕ} {t h : Fin m → Fin n}
    (hCub : Cubic n m t h) (hG5 : GirthGe n m 5 t h) (v₀ : Fin n) :
    10 ≤ n := by
  obtain ⟨v₁, v₂, v₃, e₁, e₂, e₃, h10, h20, h30, h12, h13, h23, he1, he2, he3⟩ :=
    adj_three_distinct hCub hG5 v₀
  obtain ⟨a₁, b₁, ea₁, eb₁, ha11, hb11, ha10, hb10, hab1, hea1, heb1⟩ :=
    other_two_neighbors hCub hG5 h10.symm he1
  obtain ⟨a₂, b₂, ea₂, eb₂, ha22, hb22, ha20, hb20, hab2, hea2, heb2⟩ :=
    other_two_neighbors hCub hG5 h20.symm he2
  obtain ⟨a₃, b₃, ea₃, eb₃, ha33, hb33, ha30, hb30, hab3, hea3, heb3⟩ :=
    other_two_neighbors hCub hG5 h30.symm he3
  -- No neighbor of vᵢ equals vⱼ (else triangle v₀ - vᵢ - vⱼ - v₀)
  have hno_tri : ∀ {vi vj w : Fin n} {ei ej ew : Fin m},
      isEnd t h ei v₀ vi → isEnd t h ej v₀ vj → isEnd t h ew vi w → w ≠ vj := by
    intro vi vj w ei ej ew hei hej hew hEq
    subst hEq
    exact no_triangle_of_girth5 hG5 hei hew (isEnd_symm hej)
  -- No neighbor of vᵢ equals neighbor of vⱼ for i ≠ j (else 4-cycle v₀ - vᵢ - w - vⱼ - v₀)
  have hno_sq : ∀ {vi vj w₁ w₂ : Fin n} {ei ej ew1 ew2 : Fin m},
      vi ≠ vj → vi ≠ v₀ → vj ≠ v₀ → w₁ ≠ v₀ → w₁ ≠ vi → w₁ ≠ vj →
      isEnd t h ei v₀ vi → isEnd t h ej v₀ vj → isEnd t h ew1 vi w₁ → isEnd t h ew2 vj w₂ →
      w₁ ≠ w₂ := by
    intro vi vj w₁ w₂ ei ej ew1 ew2 hvij hvi0 hvj0 hw10 hw1i hw1j hei hej hew1 hew2 hEq
    subst hEq
    exact no_four_cycle_of_girth5 hG5 hvi0.symm hw1i.symm hw1j hvj0 hw10.symm hvij
      hei hew1 (isEnd_symm hew2) (isEnd_symm hej)
  have ha12 : a₁ ≠ v₂ := hno_tri he1 he2 hea1
  have ha13 : a₁ ≠ v₃ := hno_tri he1 he3 hea1
  have hb12 : b₁ ≠ v₂ := hno_tri he1 he2 heb1
  have hb13 : b₁ ≠ v₃ := hno_tri he1 he3 heb1
  have ha21 : a₂ ≠ v₁ := hno_tri he2 he1 hea2
  have ha23 : a₂ ≠ v₃ := hno_tri he2 he3 hea2
  have hb21 : b₂ ≠ v₁ := hno_tri he2 he1 heb2
  have hb23 : b₂ ≠ v₃ := hno_tri he2 he3 heb2
  have ha31 : a₃ ≠ v₁ := hno_tri he3 he1 hea3
  have ha32 : a₃ ≠ v₂ := hno_tri he3 he2 hea3
  have hb31 : b₃ ≠ v₁ := hno_tri he3 he1 heb3
  have hb32 : b₃ ≠ v₂ := hno_tri he3 he2 heb3
  have ha1a2 : a₁ ≠ a₂ := hno_sq h12 h10 h20 ha10 ha11 ha12 he1 he2 hea1 hea2
  have ha1b2 : a₁ ≠ b₂ := hno_sq h12 h10 h20 ha10 ha11 ha12 he1 he2 hea1 heb2
  have ha1a3 : a₁ ≠ a₃ := hno_sq h13 h10 h30 ha10 ha11 ha13 he1 he3 hea1 hea3
  have ha1b3 : a₁ ≠ b₃ := hno_sq h13 h10 h30 ha10 ha11 ha13 he1 he3 hea1 heb3
  have hb1a2 : b₁ ≠ a₂ := hno_sq h12 h10 h20 hb10 hb11 hb12 he1 he2 heb1 hea2
  have hb1b2 : b₁ ≠ b₂ := hno_sq h12 h10 h20 hb10 hb11 hb12 he1 he2 heb1 heb2
  have hb1a3 : b₁ ≠ a₃ := hno_sq h13 h10 h30 hb10 hb11 hb13 he1 he3 heb1 hea3
  have hb1b3 : b₁ ≠ b₃ := hno_sq h13 h10 h30 hb10 hb11 hb13 he1 he3 heb1 heb3
  have ha2a3 : a₂ ≠ a₃ := hno_sq h23 h20 h30 ha20 ha22 ha23 he2 he3 hea2 hea3
  have ha2b3 : a₂ ≠ b₃ := hno_sq h23 h20 h30 ha20 ha22 ha23 he2 he3 hea2 heb3
  have hb2a3 : b₂ ≠ a₃ := hno_sq h23 h20 h30 hb20 hb22 hb23 he2 he3 heb2 hea3
  have hb2b3 : b₂ ≠ b₃ := hno_sq h23 h20 h30 hb20 hb22 hb23 he2 he3 heb2 heb3
  let S10 : Finset (Fin n) := {v₀, v₁, v₂, v₃, a₁, b₁, a₂, b₂, a₃, b₃}
  have hcard10 : S10.card = 10 := by
    dsimp [S10]
    rw [Finset.card_insert_of_notMem (by simp [h10.symm, h20.symm, h30.symm, ha10.symm, hb10.symm, ha20.symm, hb20.symm, ha30.symm, hb30.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h13, ha11.symm, hb11.symm, ha21.symm, hb21.symm, ha31.symm, hb31.symm]),
        Finset.card_insert_of_notMem (by simp [h23, ha12.symm, hb12.symm, ha22.symm, hb22.symm, ha32.symm, hb32.symm]),
        Finset.card_insert_of_notMem (by simp [ha13.symm, hb13.symm, ha23.symm, hb23.symm, ha33.symm, hb33.symm]),
        Finset.card_insert_of_notMem (by simp [hab1, ha1a2, ha1b2, ha1a3, ha1b3]),
        Finset.card_insert_of_notMem (by simp [hb1a2, hb1b2, hb1a3, hb1b3]),
        Finset.card_insert_of_notMem (by simp [hab2, ha2a3, ha2b3]),
        Finset.card_insert_of_notMem (by simp [hb2a3, hb2b3]),
        Finset.card_pair hab3]
  have hle : S10.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S10
  rw [hcard10, Fintype.card_fin] at hle
  exact hle

lemma forest_edges_le {n m : ℕ} {t h : Fin m → Fin n}
    {T : Finset (Fin n)} (hTne : T.Nonempty) (hNoCyc : ¬ HasCycle n m t h T) :
    (EdgesIn n m t h T).card + 1 ≤ T.card := by
  classical
  obtain ⟨v₀, hv₀⟩ := hTne
  let E_T := {e : Fin m // e ∈ EdgesIn n m t h T}
  let V_T := {v : Fin n // v ∈ T.erase v₀}
  -- Linear boundary map ∂ : (E_T → ZMod 2) → (V_T → ZMod 2)
  let bdry : (E_T → ZMod 2) → (V_T → ZMod 2) := fun g v =>
    ∑ e : E_T, ((if t e.1 = v.1 then g e else 0) + (if h e.1 = v.1 then g e else 0))
  have hinj : Function.Injective bdry := by
    intro g₁ g₂ hEq
    by_contra hne
    let d : Fin m → ZMod 2 := fun e =>
      if he : e ∈ EdgesIn n m t h T then g₁ ⟨e, he⟩ - g₂ ⟨e, he⟩ else 0
    have hd_ne : ∃ e : Fin m, d e ≠ 0 := by
      have : ∃ e : E_T, g₁ e ≠ g₂ e := by
        by_contra hall; push_neg at hall; exact hne (funext hall)
      obtain ⟨e, he⟩ := this
      refine ⟨e.1, ?_⟩
      simp only [d, dif_pos e.2]
      exact sub_ne_zero.mpr he
    have hd_supp : ∀ e : Fin m, d e ≠ 0 → t e ∈ T ∧ h e ∈ T := by
      intro e hde
      by_cases he : e ∈ EdgesIn n m t h T
      · exact (Finset.mem_filter.mp he).2
      · exfalso; exact hde (by simp [d, he])
    have hd_val : ∀ v : Fin n,
        (∑ e : Fin m, ((if t e = v then d e else 0) + (if h e = v then d e else 0))) =
        ∑ e : E_T, ((if t e.1 = v then g₁ e - g₂ e else 0) + (if h e.1 = v then g₁ e - g₂ e else 0)) := by
      intro v
      rw [← Finset.sum_subset (Finset.subset_univ (EdgesIn n m t h T))]
      · refine Finset.sum_bij (fun e he => ⟨e, he⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun e _ => ⟨e.1, e.2, rfl⟩) ?_
        intro e he; simp [d, he]
      · intro e _ hnot; simp [d, hnot]
    have hd_zero_erase : ∀ v ∈ T.erase v₀,
        (∑ e : Fin m, ((if t e = v then d e else 0) + (if h e = v then d e else 0))) = 0 := by
      intro v hv
      rw [hd_val v]
      have hvEq := congrFun hEq ⟨v, hv⟩
      dsimp only [bdry] at hvEq
      have hsub : (∑ e : E_T, ((if t e.1 = v then g₁ e - g₂ e else 0) +
          (if h e.1 = v then g₁ e - g₂ e else 0))) =
          (∑ e : E_T, ((if t e.1 = v then g₁ e else 0) + (if h e.1 = v then g₁ e else 0))) -
          (∑ e : E_T, ((if t e.1 = v then g₂ e else 0) + (if h e.1 = v then g₂ e else 0))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases ht : t e.1 = v <;> by_cases hh : h e.1 = v <;> simp [ht, hh] <;> ring
      rw [hsub, hvEq, sub_self]
    have hd_total : ∑ v ∈ T,
        (∑ e : Fin m, ((if t e = v then d e else 0) + (if h e = v then d e else 0))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases hde : d e = 0
      · simp [hde]
      · obtain ⟨ht, hh⟩ := hd_supp e hde
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq, ht, hh, ↓reduceIte]
        have h2 : d e + d e = (2 : ZMod 2) * d e := by ring
        rw [h2]
        have : (2 : ZMod 2) = 0 := rfl
        rw [this, zero_mul]
    have hd_v0 : (∑ e : Fin m, ((if t e = v₀ then d e else 0) + (if h e = v₀ then d e else 0))) = 0 := by
      rw [← Finset.add_sum_erase _ _ hv₀] at hd_total
      have hrest : ∑ v ∈ T.erase v₀,
          (∑ e : Fin m, ((if t e = v then d e else 0) + (if h e = v then d e else 0))) = 0 :=
        Finset.sum_eq_zero hd_zero_erase
      rw [hrest, add_zero] at hd_total
      exact hd_total
    have hd_circ : Circ2 n m t h d := by
      intro v
      by_cases hvT : v ∈ T
      · by_cases hv0 : v = v₀
        · subst hv0; exact hd_v0
        · exact hd_zero_erase v (Finset.mem_erase.mpr ⟨hv0, hvT⟩)
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hde : d e = 0
        · simp [hde]
        · obtain ⟨ht, hh⟩ := hd_supp e hde
          have h1 : t e ≠ v := fun h => hvT (h ▸ ht)
          have h2 : h e ≠ v := fun h => hvT (h ▸ hh)
          simp [h1, h2]
    exact hNoCyc ⟨d, hd_ne, hd_supp, hd_circ⟩
  have hcard := Fintype.card_le_of_injective bdry hinj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, E_T, V_T, Finset.card_erase_of_mem hv₀] at hcard
  have hle : (EdgesIn n m t h T).card ≤ T.card - 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  omega

lemma girthGe_six {n m : ℕ} {t h : Fin m → Fin n}
    (hClosed : Closed n m t h) (hCub : Cubic n m t h)
    (hNo2 : ∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 2)
    (hNo3 : ∀ S : Finset (Fin n), 2 ≤ S.card → 2 ≤ (Finset.univ \ S).card → (Cut n m t h S).card ≠ 3)
    (hG5 : GirthGe n m 5 t h)
    (hCyc6 : CycConn n m 6 t h) :
    GirthGe n m 6 t h := by
  classical
  intro g hCirc hne
  by_contra hlt6
  have hge5 := hG5 g hCirc hne
  let supp := Finset.univ.filter (fun e : Fin m => g e ≠ 0)
  have hsupp5 : supp.card = 5 := by change 5 ≤ supp.card at hge5; change ¬ 6 ≤ supp.card at hlt6; omega
  have hnl := no_loop_of_girth hG5 (by omega)
  obtain ⟨e₀, he₀⟩ := hne
  have hn10 : 10 ≤ n := moore_bound_ten hCub hG5 (t e₀)
  let S : Finset (Fin n) := Finset.univ.filter (fun v => ∃ e : Fin m, g e ≠ 0 ∧ (t e = v ∨ h e = v))
  have hdeg_in : ∀ v ∈ S, (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card = 2 := by
    intro v hv
    obtain ⟨e, hge, hinc⟩ := (Finset.mem_filter.mp hv).2
    have hpos : 1 ≤ (Finset.univ.filter (fun e' : Fin m => g e' ≠ 0 ∧ (t e' = v ∨ h e' = v))).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hinc⟩⟩
    rcases supp_deg_zero_or_two hCub hnl hCirc v with h0 | h2
    · omega
    · exact h2
  have hS5 : S.card = 5 := by
    have hsum : ∑ v ∈ S, (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card =
        2 * supp.card := by
      have h1 : ∀ v ∈ S, (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card =
          ∑ e ∈ supp, ((if t e = v then 1 else 0) + (if h e = v then 1 else 0)) := by
        intro v _
        rw [← card_filter_add_eq_sum, ← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp [supp, and_or_left]
        · rw [Finset.disjoint_left]; intro e h1 h2
          exact hnl e ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ e ∈ supp, (∑ v ∈ S, ((if t e = v then 1 else 0) + (if h e = v then 1 else 0))) = 2 := by
        intro e he
        have hge : g e ≠ 0 := (Finset.mem_filter.mp he).2
        have htS : t e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hge, Or.inl rfl⟩
        have hhS : h e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hge, Or.inr rfl⟩
        rw [Finset.sum_add_distrib]; simp [htS, hhS]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ v ∈ S, (Finset.univ.filter (fun e : Fin m => g e ≠ 0 ∧ (t e = v ∨ h e = v))).card =
        2 * S.card := by
      rw [Finset.sum_congr rfl hdeg_in, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hsupp_sub : supp ⊆ EdgesIn n m t h S := by
    intro e he
    have hge : g e ≠ 0 := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hge, Or.inl rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hge, Or.inr rfl⟩
  have hES_ge5 : 5 ≤ (EdgesIn n m t h S).card := by
    rw [← hsupp5]; exact Finset.card_le_card hsupp_sub
  have hHS := handshaking_subset (t := t) (h := h) S
  have hsumS : ∑ v ∈ S, Deg n m t h v = 15 := by
    rw [Finset.sum_congr rfl (fun v _ => hCub v), Finset.sum_const, smul_eq_mul, hS5]
  rw [hsumS] at hHS
  let T : Finset (Fin n) := Finset.univ \ S
  have hTcard : T.card = n - 5 := by
    dsimp [T]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS5]
  have hT5 : 5 ≤ T.card := by omega
  have hCut5 : (Cut n m t h S).card = 5 := by
    have hle5 : (Cut n m t h S).card ≤ 5 := by omega
    have hne0 : (Cut n m t h S).card ≠ 0 := by omega
    have hne1 : (Cut n m t h S).card ≠ 1 := hClosed S
    have hne2 : (Cut n m t h S).card ≠ 2 := hNo2 S
    have hT2 : 2 ≤ (Finset.univ \ S).card := by change 2 ≤ T.card; omega
    have hne3 : (Cut n m t h S).card ≠ 3 := hNo3 S (by omega) hT2
    have hne4 : (Cut n m t h S).card ≠ 4 := by omega
    omega
  have hCycS : HasCycle n m t h S := by
    refine ⟨g, ⟨e₀, he₀⟩, fun e hge => ?_, hCirc⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hge, Or.inl rfl⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, hge, Or.inr rfl⟩⟩
  have hNoCycT : ¬ HasCycle n m t h T := by
    intro hCycT
    have h6 := hCyc6 S hCycS hCycT
    omega
  have hET := forest_edges_le (Finset.card_pos.mp (by omega : 0 < T.card)) hNoCycT
  have hHT := handshaking_subset (t := t) (h := h) T
  have hsumT : ∑ v ∈ T, Deg n m t h v = 3 * T.card := by
    rw [Finset.sum_congr rfl (fun v _ => hCub v), Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsumT, cut_compl, hCut5] at hHT
  omega

abbrev TFC34Stmt : Prop :=
  ∀ (n m : ℕ) (t h : Fin m → Fin n),
    Closed n m t h → Cubic n m t h → ¬ Full n m t h →
    (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
      n' < n → Closed n' m' t' h' → Cubic n' m' t' h' → Full n' m' t' h') →
    (∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 2) ∧
    (∀ S : Finset (Fin n), 2 ≤ S.card → 2 ≤ ((Finset.univ : Finset (Fin n)) \ S).card →
      (Cut n m t h S).card ≠ 3) ∧
    CycConn n m 5 t h ∧ GirthGe n m 5 t h

theorem main (hBFS : BFSStmt) (h34 : TFC34Stmt) :
    ∀ (n m : ℕ) (t h : Fin m → Fin n),
      Closed n m t h → Cubic n m t h → ¬ Full n m t h →
      (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
        n' < n → Closed n' m' t' h' → Cubic n' m' t' h' → Full n' m' t' h') →
      CycConn n m 6 t h ∧ GirthGe n m 6 t h := by
  intro n m t h hClosed hCub hNotFull hMin
  obtain ⟨hNo2, hNo3, hCyc5, hG5⟩ := h34 n m t h hClosed hCub hNotFull hMin
  have hCyc6 := cycConn_six hBFS hClosed hCub hNotFull hMin hNo2 hNo3 hCyc5 hG5
  have hG6 := girthGe_six hClosed hCub hNo2 hNo3 hG5 hCyc6
  exact ⟨hCyc6, hG6⟩

end KocholFiveCutAux


theorem Conjectures.FiveFlow.KocholFiveCutReduction : (by
  classical
  let K : Type := ZMod 5
  let BI (n m : ℕ) (t h : Fin m → Fin n) (f : Fin m → K) (x : Fin n) : K :=
    ∑ e : Fin m, ((if t e = x then f e else (0 : K)) - (if h e = x then f e else (0 : K)))
  let Full (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∃ f : Fin m → K, (∀ v : Fin n, BI n m t h f v = (0 : K)) ∧ ∀ e : Fin m, f e ≠ (0 : K)
  let Cut (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter (fun e : Fin m => ¬ (t e ∈ S ↔ h e ∈ S))
  let Closed (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ S : Finset (Fin n), (Cut n m t h S).card ≠ 1
  let Deg (n m : ℕ) (t h : Fin m → Fin n) (v : Fin n) : ℕ :=
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => t e = v)).card +
    ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => h e = v)).card
  let Cubic (n m : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ v : Fin n, Deg n m t h v = 3
  let Circ2 (n m : ℕ) (t h : Fin m → Fin n) (g : Fin m → ZMod 2) : Prop :=
    ∀ v : Fin n, (∑ e : Fin m, ((if t e = v then g e else (0 : ZMod 2)) +
      (if h e = v then g e else (0 : ZMod 2)))) = (0 : ZMod 2)
  let HasCycle (n m : ℕ) (t h : Fin m → Fin n) (S : Finset (Fin n)) : Prop :=
    ∃ g : Fin m → ZMod 2, (∃ e : Fin m, g e ≠ (0 : ZMod 2)) ∧
      (∀ e : Fin m, g e ≠ (0 : ZMod 2) → t e ∈ S ∧ h e ∈ S) ∧ Circ2 n m t h g
  let CycConn (n m : ℕ) (k : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ S : Finset (Fin n), HasCycle n m t h S →
      HasCycle n m t h ((Finset.univ : Finset (Fin n)) \ S) → k ≤ (Cut n m t h S).card
  let GirthGe (n m : ℕ) (k : ℕ) (t h : Fin m → Fin n) : Prop :=
    ∀ g : Fin m → ZMod 2, Circ2 n m t h g → (∃ e : Fin m, g e ≠ (0 : ZMod 2)) →
      k ≤ ((Finset.univ : Finset (Fin m)).filter (fun e : Fin m => g e ≠ (0 : ZMod 2))).card
  exact ∀ (n m : ℕ) (t h : Fin m → Fin n),
    Closed n m t h → Cubic n m t h → ¬ Full n m t h →
    (∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
      n' < n → Closed n' m' t' h' → Cubic n' m' t' h' → Full n' m' t' h') →
    CycConn n m 6 t h ∧ GirthGe n m 6 t h) := by
  exact KocholFiveCutAux.main Conjectures.FiveFlow.BoundaryFlowSpan Conjectures.FiveFlow.ThreeAndFourCutReduction
