import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part033
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part037
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part047
import Conjectures.MathEncyclopedia.ToroidalFourConnected.Part048
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusTightStripPf
open Equiv Function


namespace GNW.CMap.TorusCoords.TightSetup

variable {D : Type*} [Fintype D] [DecidableEq D] {M : CMap D} {τ : M.TorusCoords}
  (T : τ.TightSetup)

 

private lemma strip_two (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma strip_ind_xor (p q : Prop) [Decidable p] [Decidable q] [Decidable (¬(p ↔ q))] :
    (if ¬(p ↔ q) then (1 : ZMod 2) else 0) = (if p then 1 else 0) + (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q
  · have h : ¬¬(p ↔ q) := fun h => h (iff_of_true hp hq)
    rw [if_neg h, if_pos hp, if_pos hq]
    exact (strip_two 1).symm
  · have h : ¬(p ↔ q) := fun h => hq (h.1 hp)
    rw [if_pos h, if_pos hp, if_neg hq, add_zero]
  · have h : ¬(p ↔ q) := fun h => hp (h.2 hq)
    rw [if_pos h, if_neg hp, if_pos hq, zero_add]
  · have h : ¬¬(p ↔ q) := fun h => h (iff_of_false hp hq)
    rw [if_neg h, if_neg hp, if_neg hq, add_zero]

private lemma strip_tele (f : ℕ → ZMod 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f j + f (j + 1)) = f 0 + f n := by
  induction n with
  | zero => rw [Finset.sum_range_zero]; exact (strip_two _).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    linear_combination strip_two (f n)

 
private lemma strip_card_odd (b : ℕ → Prop) (n : ℕ) (hb0 : b 0) (hbn : ¬ b n) (S : Finset ℕ)
    (hS : ∀ j, j ∈ S ↔ j < n ∧ ¬(b j ↔ b (j + 1))) : ((S.card : ℕ) : ZMod 2) = 1 := by
  classical
  have hSe : S = (Finset.range n).filter fun j => ¬(b j ↔ b (j + 1)) := by
    ext j; simp [hS]
  subst hSe
  rw [Finset.natCast_card_filter]
  calc ∑ j ∈ Finset.range n, (if ¬(b j ↔ b (j + 1)) then (1 : ZMod 2) else 0)
      = ∑ j ∈ Finset.range n, ((fun i => if b i then (1 : ZMod 2) else 0) j +
          (fun i => if b i then (1 : ZMod 2) else 0) (j + 1)) :=
        Finset.sum_congr rfl fun j _ => strip_ind_xor _ _
    _ = (fun i => if b i then (1 : ZMod 2) else 0) 0 +
          (fun i => if b i then (1 : ZMod 2) else 0) n := strip_tele _ n
    _ = 1 := by simp [hb0, hbn]

 

 
private lemma strip_face_even (Fc : M.Face) (K : ℤ × ℤ) (S : Finset D)
    (hS : ∀ e, e ∈ S ↔ M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e))) :
    ((S.card : ℕ) : ZMod 2) = 0 := by
  classical
  have hSe : S = Finset.univ.filter fun e =>
      M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e)) := by
    ext e; simp [hS]
  subst hSe
  rw [Finset.natCast_card_filter]
  have h1 : ∀ e : D, (if (M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e)))
      then (1 : ZMod 2) else 0) =
      (if M.face e = Fc then (if T.g (M.σ.symm e, K + T.G e) then (1 : ZMod 2) else 0) else 0) +
      (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    intro e
    by_cases hf : M.face e = Fc
    · rw [if_pos hf, if_pos hf]
      exact (if_congr (and_iff_right hf) rfl rfl).trans (strip_ind_xor _ _)
    · have h : ¬(M.face e = Fc ∧ ¬(T.g (M.σ.symm e, K + T.G e) ↔ T.g (e, K + T.G e))) :=
        fun h => hf h.1
      rw [if_neg h, if_neg hf, if_neg hf, add_zero]
  have h2 : ∀ e : D,
      (if M.face (M.φ e) = Fc then
        (if T.g (M.σ.symm (M.φ e), K + T.G (M.φ e)) then (1 : ZMod 2) else 0) else 0) =
      (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    intro e
    have hs : M.σ.symm (M.φ e) = M.α e := by
      rw [M.φ_apply, Equiv.symm_apply_apply]
    have hgα : T.g (M.σ.symm (M.φ e), K + T.G (M.φ e)) ↔ T.g (e, K + T.G e) := by
      rw [hs, T.hG, ← add_assoc]
      exact T.g_α (e, K + T.G e)
    rw [M.face_φ]
    by_cases hf : M.face e = Fc
    · rw [if_pos hf, if_pos hf]
      by_cases hg : T.g (e, K + T.G e)
      · rw [if_pos (hgα.2 hg), if_pos hg]
      · rw [if_neg (fun h => hg (hgα.1 h)), if_neg hg]
    · rw [if_neg hf, if_neg hf]
  have h3 : ∑ e, (if M.face e = Fc then
        (if T.g (M.σ.symm e, K + T.G e) then (1 : ZMod 2) else 0) else 0) =
      ∑ e, (if M.face e = Fc then (if T.g (e, K + T.G e) then (1 : ZMod 2) else 0) else 0) := by
    rw [← Equiv.sum_comp M.φ]
    exact Finset.sum_congr rfl fun e _ => h2 e
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib, h3]
  exact strip_two _

 

private lemma strip_vert_pow (j : ℕ) (d : D) : M.vert ((M.σ ^ j) d) = M.vert d := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Perm.mul_apply, M.vert_σ, ih]

private lemma strip_pow_succ (j : ℕ) (d : D) : (M.σ ^ (j + 1)) d = M.σ ((M.σ ^ j) d) := by
  rw [pow_succ', Perm.mul_apply]

 
private lemma strip_change_X {c : D} {w : ℤ × ℤ} (h : ¬(T.g (c, w) ↔ T.g (M.σ c, w))) :
    ∃ o₂ ∈ T.A, M.vert o₂ = M.vert c ∧ T.IsX o₂ w := by
  have hlo : T.lo (c, w) ≤ 0 := by
    by_contra hlo
    push_neg at hlo
    exact h ⟨fun _ => T.g_of_lo (by rw [T.lo_σ]; exact hlo), fun _ => T.g_of_lo hlo⟩
  have hhi : 0 < T.hi (c, w) := by
    by_contra hhi
    push_neg at hhi
    exact h ⟨fun h1 => absurd h1 (T.not_g_of_hi hhi),
      fun h1 => absurd h1 (T.not_g_of_hi (by rw [T.hi_σ]; exact hhi))⟩
  rcases hv : M.vOut T.A (M.vert c) with o₂ | u
  · obtain ⟨ho₂, hvo⟩ := vOut_spec hv
    refine ⟨o₂, ho₂, hvo, ho₂, ?_, ?_⟩
    · rw [T.lo_of_vert hvo]; exact hlo
    · rw [T.hi_of_vert hvo]; exact hhi
  · obtain ⟨rfl, -⟩ := vOut_eq_inr hv
    have hin : M.vIn T.A (M.vert c) = Sum.inr (M.vert c) := T.hA.vIn_eq_inr_iff_vOut.2 hv
    exfalso
    have hlh : T.lo (c, w) = T.hi (c, w) := by
      simp only [lo, hi, hin, hv]
      simp [nodeVolt]
    omega

 

 
private lemma strip_fiber {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1)
    (hneg : ¬ ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c'))
    {m L : ℕ} (hmL : m < L)
    (hinj : ∀ i j, i < L → j < L → (M.σ ^ i) o = (M.σ ^ j) o → i = j)
    (hsurj : ∀ c, M.vert c = M.vert o → ∃ j < L, (M.σ ^ j) o = c)
    (hH : ∀ j, j < L → ∀ z, T.H ((M.σ ^ j) o, z) = if j < m then T.lev o z + 1 else T.lev o z)
    (Cs : Finset ℕ)
    (hCs : ∀ j, j ∈ Cs ↔ j < m ∧ ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)))
    {j₀ : ℕ} (hj₀ : j₀ ∈ Cs) (Fib : Finset ℕ)
    (hFib : ∀ j, j ∈ Fib ↔ j ∈ Cs ∧ M.face ((M.σ ^ (j + 1)) o) = M.face ((M.σ ^ (j₀ + 1)) o) ∧
      z - T.G ((M.σ ^ (j + 1)) o) = z - T.G ((M.σ ^ (j₀ + 1)) o)) :
    ((Fib.card : ℕ) : ZMod 2) = 0 := by
  classical
  have hj₀m : j₀ < m := ((hCs j₀).1 hj₀).1
  have hHj₀ : T.H ((M.σ ^ j₀) o, z) = v + 1 := by
    rw [hH j₀ (by omega) z, if_pos hj₀m, hl]
  have hcard : Fib.card = (Finset.univ.filter fun e =>
      M.face e = M.face ((M.σ ^ (j₀ + 1)) o) ∧
        ¬(T.g (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) ↔
          T.g (e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e))).card := by
    refine Finset.card_bij (fun j _ => (M.σ ^ (j + 1)) o) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjC, hf, hG⟩ := (hFib j).1 hj
      obtain ⟨-, hch⟩ := (hCs j).1 hjC
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hf, ?_⟩
      have hK : z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G ((M.σ ^ (j + 1)) o) = z := by
        rw [← hG]; abel
      have hs : M.σ.symm ((M.σ ^ (j + 1)) o) = (M.σ ^ j) o := by
        rw [strip_pow_succ, Equiv.symm_apply_apply]
      rw [hK, hs]
      exact hch
    · intro a ha b hb hab
      have ha' := ((hCs a).1 ((hFib a).1 ha).1).1
      have hb' := ((hCs b).1 ((hFib b).1 hb).1).1
      have := hinj (a + 1) (b + 1) (by omega) (by omega) hab
      omega
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨-, hfe, hch⟩ := he
      have hσ : M.σ (M.σ.symm e) = e := Equiv.apply_symm_apply _ _
      have hch' : ¬(T.g (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) ↔
          T.g (M.σ (M.σ.symm e), z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) := by
        rw [hσ]; exact hch
      obtain ⟨o₂, ho₂, hvo₂, hxo₂⟩ := T.strip_change_X hch'
      
      have hHc : T.H (M.σ.symm e, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v + 1 := by
        rw [← hHj₀]
        apply T.H_face
        · rw [hσ, hfe, strip_pow_succ]
        · rw [hσ, ← strip_pow_succ]; abel
      obtain ⟨m₂, L₂, -, -, -, -, -, hsurj₂, hH₂⟩ := T.vertex_struct ho₂
      obtain ⟨i, hi, hie⟩ := hsurj₂ (M.σ.symm e) hvo₂.symm
      have hH2 := hH₂ i hi (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)
      rw [hie, hHc] at hH2
      have hlev : T.lev o₂ (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v ∨
          T.lev o₂ (z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e) = v + 1 := by
        split_ifs at hH2 <;> omega
      rcases hlev with hlv | hlv
      · 
        have heq := (T.existsUnique_X v).unique
          (y₁ := (o₂, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) (y₂ := (o, z)) ⟨hxo₂, hlv⟩ ⟨hx, hl⟩
        obtain ⟨ho, hw⟩ := Prod.mk.inj heq
        rw [hw] at hHc hch
        obtain ⟨j, hjL, hje⟩ := hsurj (M.σ.symm e) (by rw [← hvo₂, ho])
        have hjm : j < m := by
          by_contra hjm
          have h' := hH j hjL z
          rw [if_neg hjm, hje, hHc, hl] at h'
          omega
        have hje1 : (M.σ ^ (j + 1)) o = e := by rw [strip_pow_succ, hje, hσ]
        refine ⟨j, (hFib j).2 ⟨(hCs j).2 ⟨hjm, ?_⟩, ?_, ?_⟩, hje1⟩
        · rw [hje1, hje]; exact hch
        · rw [hje1]; exact hfe
        · rw [hje1]; linear_combination -hw
      · 
        have heq := (T.existsUnique_X (v + 1)).unique
          (y₁ := (o₂, z - T.G ((M.σ ^ (j₀ + 1)) o) + T.G e)) (y₂ := (o', z')) ⟨hxo₂, hlv⟩
          ⟨hx', hl'⟩
        obtain ⟨ho, hw⟩ := Prod.mk.inj heq
        exfalso
        apply hneg
        refine ⟨(M.σ ^ j₀) o, M.σ.symm e, strip_vert_pow _ _, hHj₀, ?_, ?_, ?_, ?_⟩
        · rw [← hvo₂, ho]
        · rw [← hw]; exact hHc
        · rw [hσ, hfe, strip_pow_succ]
        · rw [hσ, ← hw, ← strip_pow_succ]; abel
  rw [hcard]
  exact T.strip_face_even (M.face ((M.σ ^ (j₀ + 1)) o)) (z - T.G ((M.σ ^ (j₀ + 1)) o)) _
    fun e => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]

 

theorem exists_strip_pf {v : ℤ} {o o' : D} {z z' : ℤ × ℤ} (hx : T.IsX o z) (hl : T.lev o z = v)
    (hx' : T.IsX o' z') (hl' : T.lev o' z' = v + 1) :
    ∃ c c' : D, M.vert c = M.vert o ∧ T.H (c, z) = v + 1 ∧ M.vert c' = M.vert o' ∧
      T.H (c', z') = v + 1 ∧ M.face (M.σ c) = M.face (M.σ c') ∧
      z - T.G (M.σ c) = z' - T.G (M.σ c') := by
  classical
  by_contra hneg
  obtain ⟨m, L, -, hmL, -, hm, hinj, hsurj, hH⟩ := T.vertex_struct hx.1
  have hCs : ∀ j, j ∈ (Finset.range m).filter
      (fun j => ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z))) ↔
      j < m ∧ ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)) := by
    intro j
    simp only [Finset.mem_filter, Finset.mem_range]
  have hodd := strip_card_odd (fun j => T.g ((M.σ ^ j) o, z)) m
    (by show T.g ((M.σ ^ 0) o, z); simpa using T.g_out hx)
    (by show ¬ T.g ((M.σ ^ m) o, z); rw [hm]; exact T.not_g_in hx) _ hCs
  have heven : ((((Finset.range m).filter
      (fun j => ¬(T.g ((M.σ ^ j) o, z) ↔ T.g ((M.σ ^ (j + 1)) o, z)))).card : ℕ) : ZMod 2) = 0 := by
    rw [Finset.card_eq_sum_card_image
      (fun j => (M.face ((M.σ ^ (j + 1)) o), z - T.G ((M.σ ^ (j + 1)) o))), Nat.cast_sum]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hκ
    exact T.strip_fiber hx hl hx' hl' hneg hmL hinj hsurj hH _ hCs hj₀ _ fun j => by
      simp only [Finset.mem_filter, Prod.mk.injEq]
  rw [hodd] at heven
  exact absurd heven (by decide)

end GNW.CMap.TorusCoords.TightSetup
end Source_TorusTightStripPf

section Source_DiscExtendLocalSetup
open Classical

namespace GNW

namespace ExtData

variable {V : Type*} {m : ℕ} (E : ExtData V m)

 
noncomputable def lcU (σ σ' : ℕ) (R : Finset V) : Finset V := insert (E.qi σ) (insert (E.qi σ') R)

lemma mem_lcU {σ σ' : ℕ} {R : Finset V} {x : V} :
    x ∈ E.lcU σ σ' R ↔ x = E.qi σ ∨ x = E.qi σ' ∨ x ∈ R := by
  simp [lcU]

 
def LComp (R : Finset V) (T : List V) (u : V) : Set V :=
  {z | z ∈ R ∧ z ∉ T ∧ E.D.Γ.ReachIn {x | x ∈ R ∧ x ∉ T} u z}

 
noncomputable def LAtt (R A : Finset V) (T : List V) (u : V) : Finset V :=
  (T.toFinset ∪ A).filter fun p => ∃ z ∈ E.LComp R T u, E.D.Γ.adj z p

 
def LGood (R A : Finset V) (T : List V) : Prop :=
  ∀ u ∈ R, u ∉ T → (E.LAtt R A T u).card ≤ 3 ∧
    ((∃ z ∈ E.LComp R T u, z ∈ E.Q) → ((E.LAtt R A T u).filter (· ∈ T)).card ≤ 2)

 
def LSeg (R A : Finset V) (T : List V) (i : Fin (m + 2)) : Prop :=
  ∀ u ∈ R, u ∉ T → (∃ z ∈ E.LComp R T u, z ∈ E.D.seg i) → (E.LAtt R A T u).card ≤ 2

 
structure LocalSetup (σ σ' : ℕ) (R A : Finset V) : Prop where
  lt : σ < σ'
  lt_len : σ' < E.Q.length
  R_verts : ∀ x ∈ R, x ∈ E.D.Γ.verts
  ω_R : E.D.ω ∉ R
  R_Q : ∀ x ∈ R, x ∈ E.Q → ∃ j, σ < j ∧ j < σ' ∧ E.qi j = x
  Q_R : ∀ j, σ < j → j < σ' → E.qi j ∈ R
  ends_R : E.qi σ ∉ R ∧ E.qi σ' ∉ R
  A_disj : ∀ x ∈ A, x ∉ R ∧ x ∉ E.Q ∧ x ≠ E.D.ω
  A_card : A.card ≤ 2
  A_adj : ∀ r ∈ A, ∃ x ∈ R, E.D.Γ.adj x r
  closed : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ' ∨ y ∈ A
  conn : ∀ x ∈ R, E.D.Γ.ReachIn {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} x (E.qi σ')
  exposed : ∀ r ∈ A, ∃ l, E.D.Γ.IsPathFT l E.D.ω r ∧ ∀ x ∈ l, x ≠ r → x ∉ R ∧ x ∉ A ∧ x ∉ E.Q

variable {σ σ' : ℕ} {R : Finset V}

 
lemma lc_qi_mem (hQR : ∀ j, σ < j → j < σ' → E.qi j ∈ R) {j : ℕ} (h1 : σ ≤ j) (h2 : j ≤ σ') :
    E.qi j ∈ E.lcU σ σ' R := by
  rw [E.mem_lcU]
  rcases Nat.lt_or_ge σ j with h | h
  · rcases Nat.lt_or_ge j σ' with h' | h'
    · exact Or.inr (Or.inr (hQR j h h'))
    · exact Or.inr (Or.inl (by rw [show j = σ' by omega]))
  · exact Or.inl (by rw [show j = σ by omega])

lemma lc_prev_mem (hQR : ∀ j, σ < j → j < σ' → E.qi j ∈ R) {k : ℕ} (h1 : σ < k) (h2 : k ≤ σ') :
    E.prev k ∈ E.lcU σ σ' R := by
  have : E.prev k = E.qi (k - 1) := by unfold prev; rw [if_neg (by omega)]
  rw [this]; exact E.lc_qi_mem hQR (by omega) (by omega)

lemma lcU_verts (hRv : ∀ x ∈ R, x ∈ E.D.Γ.verts) (hσ' : σ' < E.Q.length) (hlt : σ < σ') :
    E.lcU σ σ' R ⊆ E.D.Γ.verts := by
  intro x hx
  rcases E.mem_lcU.1 hx with rfl | rfl | hx
  · exact E.qi_verts (by omega)
  · exact E.qi_verts hσ'
  · exact hRv x hx

variable (SD : E.D.Γ.SubData)

 

lemma lc_qwalk {lo : ℕ} (hσ' : σ' < E.Q.length) (hlo : lo ≤ σ')
    (hK : ∀ k, lo ≤ k → k ≤ σ' → SD.K (E.qi k) (E.prev k)) :
    ∀ i ≤ σ' - lo, (E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i =
      (E.qi (σ' - i), E.prev (σ' - i)) := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih (by omega)
    show (((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i).2,
      (E.D.Γ.restrict SD).rot ((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i).2
        ((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') i).1) = _
    rw [ih]
    dsimp only
    have hp : E.prev (σ' - i) = E.qi (σ' - (i + 1)) := by
      unfold prev; rw [if_neg (by omega)]; exact congrArg E.qi (by omega)
    have hn : E.nxt (σ' - (i + 1)) = E.qi (σ' - i) := by
      unfold nxt; rw [if_pos (by omega)]; exact congrArg E.qi (by omega)
    have hrot := E.rot_nxt (k := σ' - (i + 1)) (by omega)
    rw [hn] at hrot
    have hK1 : SD.K (E.qi (σ' - (i + 1))) ((E.D.Γ.rot (E.qi (σ' - (i + 1))))^[1] (E.qi (σ' - i))) := by
      rw [Function.iterate_one, hrot]; exact hK _ (by omega) (by omega)
    rw [hp, PGraph.restrict_rot, PGraph.subRot_eq_of E.D.Γ one_pos hK1 (fun k' h0 h1 => by omega),
      Function.iterate_one, hrot]

variable (hQR : ∀ j, σ < j → j < σ' → E.qi j ∈ R) (hlt : σ < σ') (hσ' : σ' < E.Q.length)
  (hKU : ∀ x y, x ∈ E.lcU σ σ' R → y ∈ E.lcU σ σ' R → E.D.Γ.adj x y → SD.K x y)
include hQR hlt hσ' hKU

 
lemma lcs_K_prev : ∀ k, σ + 1 ≤ k → k ≤ σ' → SD.K (E.qi k) (E.prev k) := by
  intro k h1 h2
  exact hKU _ _ (E.lc_qi_mem hQR (by omega) h2) (E.lc_prev_mem hQR (by omega) h2)
    (E.adj_prev (by omega))

lemma lc_faceSeq {i : ℕ} (hi : i ≤ σ' - σ) :
    (E.D.Γ.restrict SD).faceSeq (E.qi σ') (E.prev σ') i = E.qi (σ' - i) := by
  have hK := E.lcs_K_prev SD hQR hlt hσ' hKU
  rcases Nat.lt_or_ge i (σ' - σ) with h | h
  · have hw := E.lc_qwalk SD (lo := σ + 1) hσ' (by omega) hK i (by omega)
    unfold PGraph.faceSeq; rw [hw]
  · obtain ⟨j, hj⟩ : ∃ j, σ' - σ = j + 1 := ⟨σ' - σ - 1, by omega⟩
    have hi' : i = j + 1 := by omega
    subst hi'
    have hw := E.lc_qwalk SD (lo := σ + 1) hσ' (by omega) hK j (by omega)
    show ((E.D.Γ.restrict SD).dartSeq (E.qi σ') (E.prev σ') j).2 = _
    rw [hw]
    show E.prev (σ' - j) = _
    unfold prev; rw [if_neg (by omega)]; exact congrArg E.qi (by omega)

lemma lc_segInj : (E.D.Γ.restrict SD).SegInj (E.qi σ') (E.prev σ') 0 (σ' - σ) := by
  intro s t _ hs _ ht he
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU hs, E.lc_faceSeq SD hQR hlt hσ' hKU ht] at he
  have := E.qi_inj (by omega) (by omega) he
  omega

lemma lc_faceSeg_Q {z : V} (hz : z ∈ (E.D.Γ.restrict SD).faceSeg (E.qi σ') (E.prev σ') 0 (σ' - σ)) :
    z ∈ E.Q := by
  obtain ⟨t, -, ht, rfl⟩ := hz
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU ht]
  exact E.qi_mem (by omega)

 
lemma lc_mem_faceSeg {j : ℕ} (h1 : σ ≤ j) (h2 : j ≤ σ') :
    E.qi j ∈ (E.D.Γ.restrict SD).faceSeg (E.qi σ') (E.prev σ') 0 (σ' - σ) := by
  refine ⟨σ' - j, Nat.zero_le _, by omega, ?_⟩
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU (by omega), show σ' - (σ' - j) = j by omega]

lemma lc_onFace_qi {j : ℕ} (h1 : σ ≤ j) (h2 : j ≤ σ') :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') (E.qi j) := by
  refine ⟨σ' - j, ?_⟩
  rw [E.lc_faceSeq SD hQR hlt hσ' hKU (by omega), show σ' - (σ' - j) = j by omega]

lemma lc_adj0 : (E.D.Γ.restrict SD).adj (E.qi σ') (E.prev σ') :=
  E.lcs_K_prev SD hQR hlt hσ' hKU σ' (by omega) le_rfl

variable (hUW : ∀ x ∈ E.lcU σ σ' R, x ∈ SD.W)
include hUW

 
lemma lc_qseg_path :
    (E.D.Γ.restrict SD).IsPathFT (E.lcQs σ σ').reverse (E.qi σ') (E.qi σ) := by
  have hp := (E.lcQs_isPathFT (k1 := σ) (k2 := σ') hlt.le hσ').reverse
  have hmem : ∀ x ∈ (E.lcQs σ σ').reverse, x ∈ E.lcU σ σ' R := by
    intro x hx
    obtain ⟨j, h1, h2, rfl⟩ := (E.mem_lcQs hσ').1 (List.mem_reverse.1 hx)
    exact E.lc_qi_mem hQR h1 h2
  refine ⟨(E.D.Γ.restrict_isPath_iff SD).2 ⟨hp.1, fun x hx => hUW x (hmem x hx), ?_⟩,
    hp.2.1, hp.2.2⟩
  intro a b hab
  have ha := hmem a (hab.subset (by simp))
  have hb := hmem b (hab.subset (by simp))
  exact hKU a b ha hb (hp.1.adj_of_usesEdge (Or.inl hab))

lemma lc_reach_R
    (hconn : ∀ x ∈ R, E.D.Γ.ReachIn {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} x (E.qi σ'))
    {x : V} (hx : x ∈ R) : (E.D.Γ.restrict SD).ReachIn ↑SD.W x (E.qi σ') := by
  have hA : ∀ y, y ∈ {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} → y ∈ E.lcU σ σ' R := by
    intro y hy; rw [E.mem_lcU]; rcases hy with h | h | h <;> tauto
  exact Relation.ReflTransGen.mono (fun a b hab => ⟨hKU _ _ (hA _ hab.2.1) (hA _ hab.2.2) hab.1,
    hUW _ (hA _ hab.2.1), hUW _ (hA _ hab.2.2)⟩) _ _ (hconn x hx)

lemma lc_deg_R (hends : E.qi σ ∉ R ∧ E.qi σ' ∉ R)
    (hconn : ∀ x ∈ R, E.D.Γ.ReachIn {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} x (E.qi σ'))
    {x : V} (hx : x ∈ R) : ∃ w, SD.K x w := by
  have hA : ∀ y, y ∈ {y | y ∈ R ∨ y = E.qi σ ∨ y = E.qi σ'} → y ∈ E.lcU σ σ' R := by
    intro y hy; rw [E.mem_lcU]; rcases hy with h | h | h <;> tauto
  have hne : x ≠ E.qi σ' := fun h => hends.2 (h ▸ hx)
  rcases Relation.ReflTransGen.cases_head (hconn x hx) with h | ⟨c, hc, -⟩
  · exact absurd h hne
  · exact ⟨c, hKU _ _ (hA x hc.2.1) (hA c hc.2.2) hc.1⟩

 
lemma lc_merged_q0 : E.D.Γ.Merged SD (E.qi σ') (E.prev σ') (E.qi 0) E.D.ω := by
  have h := E.D.Γ.merged_dartSeq SD (E.qi σ') (E.prev σ') σ'
  rw [E.dartSeq_Q hσ' le_rfl] at h
  have hp : E.prev 0 = E.D.ω := by unfold prev; rw [if_pos rfl]
  simp only [Nat.sub_self] at h
  rwa [hp] at h

 
lemma lc_onFace_of_merged {x u : V} (hxW : x ∈ SD.W)
    (hreach : (E.D.Γ.restrict SD).ReachIn ↑SD.W x (E.qi σ')) (hdeg : ∃ w, SD.K x w)
    (hm : E.D.Γ.Merged SD (E.qi σ') (E.prev σ') u x) :
    (E.D.Γ.restrict SD).OnFace (E.qi σ') (E.prev σ') x :=
  E.D.Γ.merged_onFace SD (E.adj_prev hσ') (E.lcs_K_prev SD hQR hlt hσ' hKU σ' (by omega) le_rfl)
    PGraph.Merged.base hm hxW hdeg ((E.D.Γ.restrict SD).reachIn_symm hreach)

omit hQR hlt hσ' hKU hUW

 

variable {T : List V} {Sf : Finset V} {A : Finset V}

lemma lc_sdiff (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T) {u : V} (hu : u ∈ R)
    (huT : u ∉ T) : u ∈ (E.D.Γ.restrict SD).verts \ Sf := by
  rw [Finset.mem_sdiff]
  exact ⟨hRW u hu, fun h => huT (hRS u hu h)⟩

lemma lc_comp (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y) {u z : V} (hu : u ∈ R)
    (huT : u ∉ T) (hz : z ∈ E.LComp R T u) : z ∈ (E.D.Γ.restrict SD).comp Sf u := by
  obtain ⟨hzR, hzT, hr⟩ := hz
  rw [PGraph.mem_comp]
  refine ⟨E.lc_sdiff SD hRW hRS hzR hzT, ?_⟩
  exact Relation.ReflTransGen.mono (fun a b hab => ⟨hKR a hab.2.1.1 b hab.1 (hRW b hab.2.2.1),
    E.lc_sdiff SD hRW hRS hab.2.1.1 hab.2.1.2, E.lc_sdiff SD hRW hRS hab.2.2.1 hab.2.2.2⟩) _ _ hr

lemma lc_att (hRW : ∀ x ∈ R, x ∈ SD.W) (hRS : ∀ x ∈ R, x ∈ Sf → x ∈ T)
    (hKR : ∀ x ∈ R, ∀ y, E.D.Γ.adj x y → y ∈ SD.W → SD.K x y) {u p : V} (hu : u ∈ R)
    (huT : u ∉ T) (hp : p ∈ E.LAtt R A T u) (hpS : p ∈ Sf) (hpW : p ∈ SD.W) :
    p ∈ (E.D.Γ.restrict SD).att Sf u := by
  rw [PGraph.mem_att]
  obtain ⟨-, z, hz, hzp⟩ := Finset.mem_filter.1 hp
  exact ⟨hpS, z, E.lc_comp SD hRW hRS hKR hu huT hz, hKR z hz.1 p hzp hpW⟩

end ExtData

end GNW
end Source_DiscExtendLocalSetup

section Source_PlanarOzekiMainF
open Classical

namespace GNW

namespace PGraph

variable {V : Type*} (P : PGraph V)

 
theorem ozeki_I_twoConnected_F
    (hIH : ∀ Q : PGraph V, Q.verts.card < P.verts.card →
      OzekiIProp Q ∧ OzekiIIaProp Q ∧ OzekiIIbProp Q)
    (h2 : P.TwoConnected) {u0 v0 x y a b : V} (h0 : P.adj u0 v0) (hx : P.OnFace u0 v0 x)
    (hy : y ∈ P.verts) (hyf : P.OnFace u0 v0 y) (hxy : x ≠ y) (hab : P.DartOnFace u0 v0 a b)
    (hpath : ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b) :
    ∃ l, P.IsPathFT l x y ∧ UsesEdge l a b ∧ P.IsTutte l.toFinset ∧
      P.Controls l.toFinset {z | P.OnFace u0 v0 z} :=
  P.ozStep1_reduce (fun Q hQ _ X => X.ozeki_fin (fun Q' hQ' => hIH Q' (hQ ▸ hQ')))
    (fun Q h => (hIH Q h).1) h2 h0 hx hy hyf hxy hab hpath

end PGraph

end GNW
end Source_PlanarOzekiMainF
