import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

theorem Conjectures.MolsTen.S4ParatopyInvariance : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock4 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
  let Blk : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let ProfOf : (Label → ℕ) → (ℕ × ℕ × ℕ × ℕ) := fun t =>
    ((Finset.univ.filter (fun x : Label => t x = 1)).card,
     (Finset.univ.filter (fun x : Label => t x = 2)).card,
     (Finset.univ.filter (fun x : Label => t x = 3)).card,
     (Finset.univ.filter (fun x : Label => t x = 4)).card)
  let ext4 : Equiv.Perm (Fin 4) → Label → Label := fun π v =>
    if h : v.val < 4 then ⟨(π ⟨v.val, h⟩).val, Nat.lt_trans (π ⟨v.val, h⟩).isLt (by decide)⟩ else v
  let coord : Bool → Equiv.Perm Label → Equiv.Perm Label → Point → Point :=
    fun sw τB τC p => if sw then (τB p.2, τC p.1) else (τB p.1, τC p.2)
  let paratopy : Levels → Equiv.Perm Axis → (Axis → Equiv.Perm (Fin 4)) →
      Equiv.Perm Label → Equiv.Perm Label → Bool → Levels :=
    fun L σ π τB τC sw a p => ext4 (π a) (L (σ a) (coord sw τB τC p))
  exact (∀ (L : Levels) (σ : Equiv.Perm Axis) (π : Axis → Equiv.Perm (Fin 4))
      (τB τC : Equiv.Perm Label) (sw : Bool),
    IsArray L → HasBlock4 L → (Blk L).card = 16 →
    IsArray (paratopy L σ π τB τC sw) ∧
    HasBlock4 (paratopy L σ π τB τC sw) ∧
    (Blk (paratopy L σ π τB τC sw)).card = 16 ∧
    (if sw then ProfOf (tB (paratopy L σ π τB τC sw)) = ProfOf (tC L) ∧
        ProfOf (tC (paratopy L σ π τB τC sw)) = ProfOf (tB L)
     else ProfOf (tB (paratopy L σ π τB τC sw)) = ProfOf (tB L) ∧
        ProfOf (tC (paratopy L σ π τB τC sw)) = ProfOf (tC L)))) := by
  classical
  dsimp only
  intro L σ π τB τC sw hArray hBlock hCard
  let ext4 : Equiv.Perm (Fin 4) → Fin 10 → Fin 10 := fun ρ v =>
    if h : v.val < 4 then ⟨(ρ ⟨v.val, h⟩).val, Nat.lt_trans (ρ ⟨v.val, h⟩).isLt (by decide)⟩ else v
  let coord : Fin 10 × Fin 10 → Fin 10 × Fin 10 :=
    fun p => if sw then (τB p.2, τC p.1) else (τB p.1, τC p.2)
  let coordInv : Fin 10 × Fin 10 → Fin 10 × Fin 10 :=
    fun q => if sw then (τC.symm q.2, τB.symm q.1) else (τB.symm q.1, τC.symm q.2)
  let L' : Fin 3 → Fin 10 × Fin 10 → Fin 10 :=
    fun a p => ext4 (π a) (L (σ a) (coord p))
  have ext4_lt (ρ : Equiv.Perm (Fin 4)) (v : Fin 10) : (ext4 ρ v).val < 4 ↔ v.val < 4 := by
    dsimp only [ext4]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => (ρ ⟨v.val, h⟩).isLt⟩
    · exact ⟨fun hv => absurd hv h, fun hv => absurd hv h⟩
  have ext4_left_inv (ρ : Equiv.Perm (Fin 4)) (v : Fin 10) : ext4 ρ.symm (ext4 ρ v) = v := by
    dsimp only [ext4]
    by_cases h1 : v.val < 4
    · simp only [h1, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
    · simp only [h1, ↓reduceDIte]
  have ext4_bij (ρ : Equiv.Perm (Fin 4)) : Function.Bijective (ext4 ρ) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ext4 ρ.symm, ext4_left_inv ρ, ?_⟩
    intro v
    have h := ext4_left_inv ρ.symm v
    simpa using h
  have coord_left (p : Fin 10 × Fin 10) : coordInv (coord p) = p := by
    cases sw <;> simp [coord, coordInv]
  have coord_right (q : Fin 10 × Fin 10) : coord (coordInv q) = q := by
    cases sw <;> simp [coord, coordInv]
  have coord_bij : Function.Bijective coord :=
    Function.bijective_iff_has_inverse.mpr ⟨coordInv, coord_left, coord_right⟩
  have hArray' :
      (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L' a p))) ∧
      (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L' a p))) ∧
      (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L' a p, L' e p))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      cases sw
      · have hcomp : (fun p : Fin 10 × Fin 10 => (p.1, L' a p)) =
            (Prod.map τB.symm (ext4 (π a))) ∘ (fun q : Fin 10 × Fin 10 => (q.1, L (σ a) q)) ∘ coord := by
          funext p
          simp [L', coord, Prod.map]
        rw [hcomp]
        exact (Function.Bijective.prodMap τB.symm.bijective (ext4_bij (π a))).comp
          ((hArray.1 (σ a)).comp coord_bij)
      · have hcomp : (fun p : Fin 10 × Fin 10 => (p.1, L' a p)) =
            (Prod.map τC.symm (ext4 (π a))) ∘ (fun q : Fin 10 × Fin 10 => (q.2, L (σ a) q)) ∘ coord := by
          funext p
          simp [L', coord, Prod.map]
        rw [hcomp]
        exact (Function.Bijective.prodMap τC.symm.bijective (ext4_bij (π a))).comp
          ((hArray.2.1 (σ a)).comp coord_bij)
    · intro a
      cases sw
      · have hcomp : (fun p : Fin 10 × Fin 10 => (p.2, L' a p)) =
            (Prod.map τC.symm (ext4 (π a))) ∘ (fun q : Fin 10 × Fin 10 => (q.2, L (σ a) q)) ∘ coord := by
          funext p
          simp [L', coord, Prod.map]
        rw [hcomp]
        exact (Function.Bijective.prodMap τC.symm.bijective (ext4_bij (π a))).comp
          ((hArray.2.1 (σ a)).comp coord_bij)
      · have hcomp : (fun p : Fin 10 × Fin 10 => (p.2, L' a p)) =
            (Prod.map τB.symm (ext4 (π a))) ∘ (fun q : Fin 10 × Fin 10 => (q.1, L (σ a) q)) ∘ coord := by
          funext p
          simp [L', coord, Prod.map]
        rw [hcomp]
        exact (Function.Bijective.prodMap τB.symm.bijective (ext4_bij (π a))).comp
          ((hArray.1 (σ a)).comp coord_bij)
    · intro a e hne
      have hne' : σ a ≠ σ e := fun h => hne (σ.injective h)
      have hcomp : (fun p : Fin 10 × Fin 10 => (L' a p, L' e p)) =
          (Prod.map (ext4 (π a)) (ext4 (π e))) ∘ (fun q : Fin 10 × Fin 10 => (L (σ a) q, L (σ e) q)) ∘ coord := by
        funext p
        simp [L', Prod.map]
      rw [hcomp]
      exact (Function.Bijective.prodMap (ext4_bij (π a)) (ext4_bij (π e))).comp
        ((hArray.2.2 (σ a) (σ e) hne').comp coord_bij)
  have hBlockSym (q : Fin 10 × Fin 10) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ha : (L a q).val < 4) (hb : (L b q).val < 4) : (L c q).val < 4 := by
    have hq := hBlock q
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | exact hq.1 ⟨ha, hb⟩
      | exact hq.1 ⟨hb, ha⟩
      | exact hq.2.1 ⟨ha, hb⟩
      | exact hq.2.1 ⟨hb, ha⟩
      | exact hq.2.2 ⟨ha, hb⟩
      | exact hq.2.2 ⟨hb, ha⟩
  have hBlock' : ∀ p : Fin 10 × Fin 10,
      ((((L' 0 p).val < 4 ∧ (L' 1 p).val < 4) → (L' 2 p).val < 4) ∧
       (((L' 0 p).val < 4 ∧ (L' 2 p).val < 4) → (L' 1 p).val < 4) ∧
       (((L' 1 p).val < 4 ∧ (L' 2 p).val < 4) → (L' 0 p).val < 4)) := by
    intro p
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h0, h1⟩
      rw [ext4_lt] at h0 h1 ⊢
      exact hBlockSym (coord p) (σ 0) (σ 1) (σ 2)
        (fun h => (by decide : (0 : Fin 3) ≠ 1) (σ.injective h))
        (fun h => (by decide : (0 : Fin 3) ≠ 2) (σ.injective h))
        (fun h => (by decide : (1 : Fin 3) ≠ 2) (σ.injective h)) h0 h1
    · rintro ⟨h0, h2⟩
      rw [ext4_lt] at h0 h2 ⊢
      exact hBlockSym (coord p) (σ 0) (σ 2) (σ 1)
        (fun h => (by decide : (0 : Fin 3) ≠ 2) (σ.injective h))
        (fun h => (by decide : (0 : Fin 3) ≠ 1) (σ.injective h))
        (fun h => (by decide : (2 : Fin 3) ≠ 1) (σ.injective h)) h0 h2
    · rintro ⟨h1, h2⟩
      rw [ext4_lt] at h1 h2 ⊢
      exact hBlockSym (coord p) (σ 1) (σ 2) (σ 0)
        (fun h => (by decide : (1 : Fin 3) ≠ 2) (σ.injective h))
        (fun h => (by decide : (1 : Fin 3) ≠ 0) (σ.injective h))
        (fun h => (by decide : (2 : Fin 3) ≠ 0) (σ.injective h)) h1 h2
  let B := Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
    (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let B' := Finset.univ.filter (fun p : Fin 10 × Fin 10 =>
    (L' 0 p).val < 4 ∧ (L' 1 p).val < 4 ∧ (L' 2 p).val < 4)
  have hMemB' (p : Fin 10 × Fin 10) : p ∈ B' ↔ coord p ∈ B := by
    simp only [B', B, Finset.mem_filter, Finset.mem_univ, true_and]
    have hL'lt (a : Fin 3) : (L' a p).val < 4 ↔ (L (σ a) (coord p)).val < 4 := ext4_lt (π a) _
    rw [hL'lt 0, hL'lt 1, hL'lt 2]
    have hall : ∀ (f : Fin 3 → Prop), (f 0 ∧ f 1 ∧ f 2) ↔ ∀ a : Fin 3, f a := by
      intro f
      constructor
      · rintro ⟨h0, h1, h2⟩ a
        fin_cases a
        · exact h0
        · exact h1
        · exact h2
      · intro h
        exact ⟨h 0, h 1, h 2⟩
    rw [hall (fun a => (L (σ a) (coord p)).val < 4), hall (fun a => (L a (coord p)).val < 4)]
    constructor
    · intro h a
      have := h (σ.symm a)
      simpa using this
    · intro h a
      exact h (σ a)
  have hCard' : B'.card = 16 := by
    have heq : B'.card = B.card := by
      refine Finset.card_bij (fun p _ => coord p) ?_ ?_ ?_
      · intro p hp
        exact (hMemB' p).mp hp
      · intro p _ q _ h
        exact coord_bij.1 h
      · intro q hq
        refine ⟨coordInv q, ?_, coord_right q⟩
        exact (hMemB' (coordInv q)).mpr (by rw [coord_right]; exact hq)
    rw [heq]
    exact hCard
  have profPerm (t : Fin 10 → ℕ) (τ : Equiv.Perm (Fin 10)) (k : ℕ) :
      (Finset.univ.filter (fun x : Fin 10 => t (τ x) = k)).card =
      (Finset.univ.filter (fun x : Fin 10 => t x = k)).card := by
    refine Finset.card_bij (fun x _ => τ x) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact τ.injective h
    · intro y hy
      refine ⟨τ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      simpa using (Finset.mem_filter.mp hy).2
  have hProfEq :
      if sw then
        ((Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.1 = x)).card = 1)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.1 = x)).card = 2)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.1 = x)).card = 3)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.1 = x)).card = 4)).card) =
        ((Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.2 = x)).card = 1)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.2 = x)).card = 2)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.2 = x)).card = 3)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.2 = x)).card = 4)).card) ∧
        ((Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.2 = x)).card = 1)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.2 = x)).card = 2)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.2 = x)).card = 3)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.2 = x)).card = 4)).card) =
        ((Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.1 = x)).card = 1)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.1 = x)).card = 2)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.1 = x)).card = 3)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.1 = x)).card = 4)).card)
      else
        ((Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.1 = x)).card = 1)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.1 = x)).card = 2)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.1 = x)).card = 3)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.1 = x)).card = 4)).card) =
        ((Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.1 = x)).card = 1)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.1 = x)).card = 2)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.1 = x)).card = 3)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.1 = x)).card = 4)).card) ∧
        ((Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.2 = x)).card = 1)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.2 = x)).card = 2)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.2 = x)).card = 3)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B'.filter (fun p => p.2 = x)).card = 4)).card) =
        ((Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.2 = x)).card = 1)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.2 = x)).card = 2)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.2 = x)).card = 3)).card,
         (Finset.univ.filter (fun x : Fin 10 => (B.filter (fun p => p.2 = x)).card = 4)).card) := by
    cases sw
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have htB (x : Fin 10) : (B'.filter (fun p => p.1 = x)).card = (B.filter (fun q => q.1 = τB x)).card := by
        refine Finset.card_bij (fun p _ => coord p) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpB', hp1⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨(hMemB' p).mp hpB', by simp [coord, hp1]⟩
        · intro p _ q _ h
          exact coord_bij.1 h
        · intro q hq
          obtain ⟨hqB, hq1⟩ := Finset.mem_filter.mp hq
          refine ⟨coordInv q, Finset.mem_filter.mpr ⟨(hMemB' _).mpr (by rw [coord_right]; exact hqB), ?_⟩, coord_right q⟩
          simp [coordInv, hq1]
      have htC (x : Fin 10) : (B'.filter (fun p => p.2 = x)).card = (B.filter (fun q => q.2 = τC x)).card := by
        refine Finset.card_bij (fun p _ => coord p) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpB', hp2⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨(hMemB' p).mp hpB', by simp [coord, hp2]⟩
        · intro p _ q _ h
          exact coord_bij.1 h
        · intro q hq
          obtain ⟨hqB, hq2⟩ := Finset.mem_filter.mp hq
          refine ⟨coordInv q, Finset.mem_filter.mpr ⟨(hMemB' _).mpr (by rw [coord_right]; exact hqB), ?_⟩, coord_right q⟩
          simp [coordInv, hq2]
      simp only [htB, htC]
      let fB : Fin 10 → ℕ := fun x => (B.filter (fun p => p.1 = x)).card
      let fC : Fin 10 → ℕ := fun x => (B.filter (fun p => p.2 = x)).card
      refine ⟨?_, ?_⟩
      · simp only [Prod.mk.injEq]
        exact ⟨profPerm fB τB 1, profPerm fB τB 2, profPerm fB τB 3, profPerm fB τB 4⟩
      · simp only [Prod.mk.injEq]
        exact ⟨profPerm fC τC 1, profPerm fC τC 2, profPerm fC τC 3, profPerm fC τC 4⟩
    · simp only [↓reduceIte]
      have htB (x : Fin 10) : (B'.filter (fun p => p.1 = x)).card = (B.filter (fun q => q.2 = τC x)).card := by
        refine Finset.card_bij (fun p _ => coord p) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpB', hp1⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨(hMemB' p).mp hpB', by simp [coord, hp1]⟩
        · intro p _ q _ h
          exact coord_bij.1 h
        · intro q hq
          obtain ⟨hqB, hq2⟩ := Finset.mem_filter.mp hq
          refine ⟨coordInv q, Finset.mem_filter.mpr ⟨(hMemB' _).mpr (by rw [coord_right]; exact hqB), ?_⟩, coord_right q⟩
          simp [coordInv, hq2]
      have htC (x : Fin 10) : (B'.filter (fun p => p.2 = x)).card = (B.filter (fun q => q.1 = τB x)).card := by
        refine Finset.card_bij (fun p _ => coord p) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpB', hp2⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨(hMemB' p).mp hpB', by simp [coord, hp2]⟩
        · intro p _ q _ h
          exact coord_bij.1 h
        · intro q hq
          obtain ⟨hqB, hq1⟩ := Finset.mem_filter.mp hq
          refine ⟨coordInv q, Finset.mem_filter.mpr ⟨(hMemB' _).mpr (by rw [coord_right]; exact hqB), ?_⟩, coord_right q⟩
          simp [coordInv, hq1]
      simp only [htB, htC]
      let fB : Fin 10 → ℕ := fun x => (B.filter (fun p => p.1 = x)).card
      let fC : Fin 10 → ℕ := fun x => (B.filter (fun p => p.2 = x)).card
      refine ⟨?_, ?_⟩
      · simp only [Prod.mk.injEq]
        exact ⟨profPerm fC τC 1, profPerm fC τC 2, profPerm fC τC 3, profPerm fC τC 4⟩
      · simp only [Prod.mk.injEq]
        exact ⟨profPerm fB τB 1, profPerm fB τB 2, profPerm fB τB 3, profPerm fB τB 4⟩
  exact ⟨hArray', hBlock', hCard', hProfEq⟩
