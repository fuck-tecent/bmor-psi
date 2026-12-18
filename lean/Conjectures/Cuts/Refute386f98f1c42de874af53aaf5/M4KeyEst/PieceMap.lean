import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep

/-!
# Piece Splitting of Planar Dart Maps

Given a planar `DartMap` `M` with no isolated vertices and a cut set `C : Finset M.D` meeting
every vertex (`σ`-orbit), defines the split piece dart map `pieceMap M C hC` (whose vertices are
the cuts `C` and whose `σ`-cycles are the pieces between consecutive cuts) and proves that
`pieceMap M C hC` is planar using `M4PlanarSep.dartMap_euler_le`.
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section PermOrbits

/-- Orbit equivalence relation for a permutation `π` on a finite type. -/
def PermSameOrbit {α : Type} (π : Equiv.Perm α) (x y : α) : Prop :=
  ∃ k : ℕ, (π ^ k) x = y

lemma permSameOrbit_refl {α : Type} (π : Equiv.Perm α) (x : α) :
    PermSameOrbit π x x :=
  ⟨0, rfl⟩

lemma permSameOrbit_trans {α : Type} (π : Equiv.Perm α) {x y z : α}
    (h1 : PermSameOrbit π x y) (h2 : PermSameOrbit π y z) :
    PermSameOrbit π x z := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  exact ⟨k2 + k1, by rw [pow_add]; rfl⟩

lemma permSameOrbit_symm {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) {x y : α}
    (h : PermSameOrbit π x y) : PermSameOrbit π y x := by
  rcases h with ⟨k, rfl⟩
  have hord : 0 < orderOf π := orderOf_pos π
  let m := orderOf π
  let r := k % m
  have hr : r < m := Nat.mod_lt k hord
  refine ⟨m - r, ?_⟩
  have hpow : (π ^ (m - r)) ((π ^ k) x) = (π ^ (m - r + k)) x := by
    rw [← Equiv.Perm.mul_apply, ← pow_add]
  rw [hpow]
  have hdvd : m ∣ m - r + k := by
    have h1 : k = m * (k / m) + r := (Nat.div_add_mod k m).symm
    have hmul : m * (k / m + 1) = m * (k / m) + m := by ring
    have h2 : m - r + k = m * (k / m + 1) := by omega
    exact ⟨k / m + 1, h2⟩
  rcases hdvd with ⟨q, hq⟩
  rw [hq, pow_mul, pow_orderOf_eq_one, one_pow]
  rfl

lemma perm_inv_pow_eq {α : Type} (π : Equiv.Perm α) (k : ℕ) (x y : α)
    (h : (π ^ k) x = y) : (π⁻¹ ^ k) y = x := by
  rw [← h, ← Equiv.Perm.mul_apply, inv_pow, inv_mul_cancel]
  rfl

lemma perm_pow_inv_eq {α : Type} (π : Equiv.Perm α) (k : ℕ) (x y : α)
    (h : (π⁻¹ ^ k) x = y) : (π ^ k) y = x := by
  rw [← h, ← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel]
  rfl

lemma permSameOrbit_step_left {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) (x : α) :
    PermSameOrbit π x (π x) :=
  ⟨1, by simp⟩

lemma permSameOrbit_step_right {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) (x : α) :
    PermSameOrbit π (π x) x :=
  permSameOrbit_symm π (permSameOrbit_step_left π x)

lemma quot_permSameOrbit_eq_iff {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    (x y : α) :
    Quot.mk (PermSameOrbit π) x = Quot.mk (PermSameOrbit π) y ↔ PermSameOrbit π x y := by
  constructor
  · intro h
    have hg := Quot.eqvGen_exact h
    clear h
    induction hg with
    | rel _ _ hrel => exact hrel
    | refl _ => exact permSameOrbit_refl π _
    | symm _ _ _ ih => exact permSameOrbit_symm π ih
    | trans _ _ _ _ _ ih1 ih2 => exact permSameOrbit_trans π ih1 ih2
  · exact Quot.sound

/-- Number of orbits of a permutation `π` on a finite type. -/
noncomputable def numOrbits {α : Type} (π : Equiv.Perm α) : ℕ :=
  Nat.card (Quot (PermSameOrbit π))

/-- If `x` and `y` lie in the same orbit of `π` with `x ≠ y`, then they lie in different
    orbits of `swap x y * π`. -/
lemma not_permSameOrbit_swap_mul {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    {x y : α} (hne : x ≠ y) (hsame : PermSameOrbit π x y) :
    ¬ PermSameOrbit (Equiv.swap x y * π) x y := by
  classical
  let a := Nat.find hsame
  have ha_spec : (π ^ a) x = y := Nat.find_spec hsame
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at ha_spec
    exact hne ha_spec
  let S : Set α := { z | ∃ k < a, (π ^ k) x = z }
  have hnot_y : y ∉ S := by
    rintro ⟨k, hk, hkx⟩
    exact Nat.find_min hsame hk hkx
  have hnot_x_pos : ∀ k, 0 < k → k < a → (π ^ k) x ≠ x := by
    intro k hk0 hka hkx
    have hloop : ∀ q : ℕ, (π ^ (k * q)) x = x := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hkx]
    have ha_mod : (π ^ (a % k)) x = y := by
      have hdiv : a % k + k * (a / k) = a := by
        have := Nat.div_add_mod a k
        omega
      calc (π ^ (a % k)) x
          = (π ^ (a % k)) ((π ^ (k * (a / k))) x) := by rw [hloop]
        _ = (π ^ (a % k + k * (a / k))) x := by rw [← Equiv.Perm.mul_apply, ← pow_add]
        _ = (π ^ a) x := by rw [hdiv]
        _ = y := ha_spec
    exact Nat.find_min hsame (lt_trans (Nat.mod_lt a hk0) hka) ha_mod
  have hclosed : ∀ z ∈ S, (Equiv.swap x y * π) z ∈ S := by
    rintro z ⟨k, hk, rfl⟩
    by_cases hlast : k + 1 = a
    · have hpi : π ((π ^ k) x) = y := by
        calc π ((π ^ k) x) = (π ^ (k + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
          _ = (π ^ a) x := by rw [hlast]
          _ = y := ha_spec
      refine ⟨0, ha_pos, ?_⟩
      simp [Equiv.Perm.mul_apply, hpi]
    · have hlt : k + 1 < a := by omega
      have hpi : π ((π ^ k) x) = (π ^ (k + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
      have hnex : (π ^ (k + 1)) x ≠ x := hnot_x_pos (k + 1) (by omega) hlt
      have hney : (π ^ (k + 1)) x ≠ y := fun h => Nat.find_min hsame hlt h
      refine ⟨k + 1, hlt, ?_⟩
      simp [Equiv.Perm.mul_apply, hpi, Equiv.swap_apply_of_ne_of_ne hnex hney]
  have hmem_all : ∀ n : ℕ, ((Equiv.swap x y * π) ^ n) x ∈ S := by
    intro n
    induction n with
    | zero => exact ⟨0, ha_pos, rfl⟩
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hclosed _ ih
  rintro ⟨n, hn⟩
  exact hnot_y (hn ▸ hmem_all n)

/-- If `x` and `y` lie in different orbits of `π`, then multiplying by `swap x y` merges
    their two orbits into one and leaves all other orbits unchanged, dropping `numOrbits` by 1. -/
lemma numOrbits_swap_mul_of_not_same {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    {x y : α} (hnot : ¬ PermSameOrbit π x y) :
    numOrbits (Equiv.swap x y * π) + 1 = numOrbits π := by
  classical
  let π' := Equiv.swap x y * π
  have hsame' : PermSameOrbit π' x y := by
    have hex_ret : ∃ k : ℕ, 0 < k ∧ (π ^ k) x = x :=
      ⟨orderOf π, orderOf_pos π, by rw [pow_orderOf_eq_one]; rfl⟩
    let p := Nat.find hex_ret
    have hp_spec : 0 < p ∧ (π ^ p) x = x := Nat.find_spec hex_ret
    have hwalk : ∀ k < p, (π' ^ k) x = (π ^ k) x := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk' : k < p := by omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih hk']
        have hpi : π ((π ^ k) x) = (π ^ (k + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
        have hnex : (π ^ (k + 1)) x ≠ x := fun hx =>
          Nat.find_min hex_ret hk ⟨Nat.succ_pos k, hx⟩
        have hney : (π ^ (k + 1)) x ≠ y := fun hy => hnot ⟨k + 1, hy⟩
        simp [π', Equiv.Perm.mul_apply, hpi, Equiv.swap_apply_of_ne_of_ne hnex hney]
    have hstep : (π' ^ p) x = y := by
      have hp1 : p = (p - 1) + 1 := by omega
      rw [hp1, pow_succ', Equiv.Perm.mul_apply, hwalk (p - 1) (by omega)]
      have hpi : π ((π ^ (p - 1)) x) = x := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hp1]
        exact hp_spec.2
      simp [π', Equiv.Perm.mul_apply, hpi]
    exact ⟨p, hstep⟩
  have hsub_orbits : ∀ a b : α, PermSameOrbit π a b → PermSameOrbit π' a b := by
    intro a b hab
    rcases hab with ⟨k, rfl⟩
    induction k generalizing a with
    | zero => exact permSameOrbit_refl π' a
    | succ k ih =>
      have hstep : PermSameOrbit π' a (π a) := by
        by_cases h1 : π a = x
        · have hpa : π' a = y := by simp [π', Equiv.Perm.mul_apply, h1]
          rw [h1]
          exact permSameOrbit_trans π' ⟨1, by simpa using hpa⟩ (permSameOrbit_symm π' hsame')
        · by_cases h2 : π a = y
          · have hpa : π' a = x := by simp [π', Equiv.Perm.mul_apply, h2]
            rw [h2]
            exact permSameOrbit_trans π' ⟨1, by simpa using hpa⟩ hsame'
          · exact ⟨1, by simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]⟩
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact permSameOrbit_trans π' hstep (ih (π a))
  have horbit_iff : ∀ a b : α, PermSameOrbit π' a b ↔
      PermSameOrbit π a b ∨
      (PermSameOrbit π a x ∧ PermSameOrbit π b y) ∨
      (PermSameOrbit π a y ∧ PermSameOrbit π b x) := by
    intro a b
    constructor
    · rintro ⟨k, rfl⟩
      induction k with
      | zero => exact Or.inl (permSameOrbit_refl π a)
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        set z := (π' ^ k) a
        have hstep : PermSameOrbit π z (π' z) ∨
            (PermSameOrbit π z x ∧ PermSameOrbit π (π' z) y) ∨
            (PermSameOrbit π z y ∧ PermSameOrbit π (π' z) x) := by
          by_cases h1 : π z = x
          · have hz : PermSameOrbit π z x := h1 ▸ permSameOrbit_step_left π z
            have hpz : π' z = y := by simp [π', Equiv.Perm.mul_apply, h1]
            exact Or.inr (Or.inl ⟨hz, hpz ▸ permSameOrbit_refl π y⟩)
          · by_cases h2 : π z = y
            · have hz : PermSameOrbit π z y := h2 ▸ permSameOrbit_step_left π z
              have hpz : π' z = x := by simp [π', Equiv.Perm.mul_apply, h2]
              exact Or.inr (Or.inr ⟨hz, hpz ▸ permSameOrbit_refl π x⟩)
            · have hpz : π' z = π z := by
                simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
              exact Or.inl (hpz ▸ permSameOrbit_step_left π z)
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hstep with s | ⟨s1, s2⟩ | ⟨s1, s2⟩
        · exact Or.inl (permSameOrbit_trans π h s)
        · exact Or.inr (Or.inl ⟨permSameOrbit_trans π h s1, s2⟩)
        · exact Or.inr (Or.inr ⟨permSameOrbit_trans π h s1, s2⟩)
        · exact Or.inr (Or.inl ⟨h1, permSameOrbit_trans π (permSameOrbit_symm π s) h2⟩)
        · exact absurd (permSameOrbit_trans π (permSameOrbit_symm π s1) h2) hnot
        · exact Or.inl (permSameOrbit_trans π h1 (permSameOrbit_symm π s2))
        · exact Or.inr (Or.inr ⟨h1, permSameOrbit_trans π (permSameOrbit_symm π s) h2⟩)
        · exact Or.inl (permSameOrbit_trans π h1 (permSameOrbit_symm π s2))
        · exact absurd (permSameOrbit_trans π (permSameOrbit_symm π h2) s1) hnot
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hsub_orbits a b h
      · exact permSameOrbit_trans π' (hsub_orbits a x h1)
          (permSameOrbit_trans π' hsame' (permSameOrbit_symm π' (hsub_orbits b y h2)))
      · exact permSameOrbit_trans π' (hsub_orbits a y h1)
          (permSameOrbit_trans π' (permSameOrbit_symm π' hsame')
            (permSameOrbit_symm π' (hsub_orbits b x h2)))
  let qx : Quot (PermSameOrbit π) := Quot.mk _ x
  let qy : Quot (PermSameOrbit π) := Quot.mk _ y
  have hqxqy : qx ≠ qy := fun h => hnot ((quot_permSameOrbit_eq_iff π x y).mp h)
  let f : Quot (PermSameOrbit π) → Quot (PermSameOrbit π') :=
    Quot.lift (fun a => Quot.mk (PermSameOrbit π') a)
      (fun a b hab => Quot.sound (hsub_orbits a b hab))
  have hf_surj : Function.Surjective f := by
    intro q
    induction q using Quot.ind with
    | _ a => exact ⟨Quot.mk _ a, rfl⟩
  have hf_eq : ∀ q1 q2 : Quot (PermSameOrbit π), f q1 = f q2 ↔
      q1 = q2 ∨ (q1 = qx ∧ q2 = qy) ∨ (q1 = qy ∧ q2 = qx) := by
    intro q1 q2
    induction q1 using Quot.ind with
    | _ a =>
      induction q2 using Quot.ind with
      | _ b =>
        change Quot.mk (PermSameOrbit π') a = Quot.mk (PermSameOrbit π') b ↔ _
        rw [quot_permSameOrbit_eq_iff, horbit_iff]
        simp only [qx, qy, quot_permSameOrbit_eq_iff]
  let _ : Fintype (Quot (PermSameOrbit π)) := Fintype.ofFinite _
  let _ : Fintype (Quot (PermSameOrbit π')) := Fintype.ofFinite _
  rw [numOrbits, numOrbits, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hbij : (Finset.univ.erase qy).card = (Finset.univ : Finset (Quot (PermSameOrbit π'))).card := by
    refine Finset.card_bij (fun q _ => f q) ?_ ?_ ?_
    · intro q _; exact Finset.mem_univ _
    · intro q1 hq1 q2 hq2 hfeq
      have h1ne : q1 ≠ qy := (Finset.mem_erase.mp hq1).1
      have h2ne : q2 ≠ qy := (Finset.mem_erase.mp hq2).1
      rcases (hf_eq q1 q2).mp hfeq with h | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h
      · exact absurd h2 h2ne
      · exact absurd h1 h1ne
    · intro r _
      rcases hf_surj r with ⟨q, rfl⟩
      by_cases hq : q = qy
      · refine ⟨qx, Finset.mem_erase.mpr ⟨hqxqy, Finset.mem_univ _⟩, ?_⟩
        rw [hq]
        exact (hf_eq qx qy).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact ⟨q, Finset.mem_erase.mpr ⟨hq, Finset.mem_univ _⟩, rfl⟩
  rw [Finset.card_univ] at hbij
  have herase : (Finset.univ.erase qy).card + 1 = Fintype.card (Quot (PermSameOrbit π)) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ qy), Finset.card_univ]
    have hpos : 0 < Fintype.card (Quot (PermSameOrbit π)) := Fintype.card_pos_iff.mpr ⟨qy⟩
    omega
  change (Finset.univ.erase qy).card = Fintype.card (Quot (PermSameOrbit (Equiv.swap x y * π))) at hbij
  omega

/-- Transposition orbit-count dichotomy when `x` and `y` are in the same orbit. -/
lemma numOrbits_swap_mul_of_same {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    {x y : α} (hne : x ≠ y) (hsame : PermSameOrbit π x y) :
    numOrbits (Equiv.swap x y * π) = numOrbits π + 1 := by
  have hnot := not_permSameOrbit_swap_mul π hne hsame
  have h := numOrbits_swap_mul_of_not_same (Equiv.swap x y * π) hnot
  have heq : Equiv.swap x y * (Equiv.swap x y * π) = π := by
    simp [← mul_assoc]
  rw [heq] at h
  exact h.symm

end PermOrbits

section DartMapHelpers

lemma dartMap_src_σ_pow (M : DartMap) (k : ℕ) (d : M.D) :
    M.src ((M.σ ^ k) d) = M.src d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, M.src_σ, ih]

lemma dartMap_src_σ_inv (M : DartMap) (d : M.D) : M.src (M.σ⁻¹ d) = M.src d := by
  have := M.src_σ (M.σ⁻¹ d)
  simpa using this.symm

lemma dartMap_adj_symm (M : DartMap) {u v : M.V} (h : M.Adj u v) : M.Adj v u := by
  rcases h with ⟨d, h1, h2⟩
  exact ⟨M.α d, h2, by rw [M.α_invol]; exact h1⟩

lemma dartMap_sameComp_symm (M : DartMap) {u v : M.V} (h : M.SameComp u v) : M.SameComp v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (dartMap_adj_symm M hstep) ih

lemma quot_sameComp_eq_iff (M : DartMap) (u v : M.V) :
    Quot.mk M.SameComp u = Quot.mk M.SameComp v ↔ M.SameComp u v := by
  constructor
  · intro h
    have hg := Quot.eqvGen_exact h
    clear h
    induction hg with
    | rel _ _ hr => exact hr
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact dartMap_sameComp_symm M ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.ReflTransGen.trans ih1 ih2
  · exact Quot.sound

lemma dartMap_sameComp_of_sameFace (M : DartMap) {d₁ d₂ : M.D} (h : M.SameFace d₁ d₂) :
    M.SameComp (M.src d₁) (M.src d₂) := by
  rcases h with ⟨k, hk⟩
  induction k generalizing d₁ with
  | zero =>
    change d₁ = d₂ at hk
    rw [hk]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    have h1 : M.Adj (M.src d₁) (M.src (M.φ d₁)) :=
      ⟨M.σ⁻¹ d₁, dartMap_src_σ_inv M d₁, rfl⟩
    rw [pow_succ, Equiv.Perm.mul_apply] at hk
    exact Relation.ReflTransGen.head h1 (ih hk)

lemma dartMap_numIsolated_zero (M : DartMap) (hnoIso : ∀ v : M.V, ∃ d : M.D, M.src d = v) :
    M.numIsolated = 0 := by
  simp only [DartMap.numIsolated, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  push Not
  exact hnoIso v

/-- Isomorphic dart maps have the same planarity status. -/
lemma dartMap_isPlanar_of_iso (M₁ M₂ : DartMap)
    (eV : M₁.V ≃ M₂.V) (eD : M₁.D ≃ M₂.D)
    (hsrc : ∀ d, M₂.src (eD d) = eV (M₁.src d))
    (hα : ∀ d, M₂.α (eD d) = eD (M₁.α d))
    (hσ : ∀ d, M₂.σ (eD d) = eD (M₁.σ d)) :
    M₁.IsPlanar ↔ M₂.IsPlanar := by
  have hV : Fintype.card M₁.V = Fintype.card M₂.V := Fintype.card_congr eV
  have hE : M₁.numEdges = M₂.numEdges := by
    simp only [DartMap.numEdges, Fintype.card_congr eD]
  have hσ_inv : ∀ d, M₂.σ⁻¹ (eD d) = eD (M₁.σ⁻¹ d) := by
    intro d
    apply M₂.σ.injective
    have h1 : M₂.σ (M₂.σ⁻¹ (eD d)) = eD d := by simp
    have h2 : M₁.σ (M₁.σ⁻¹ d) = d := by simp
    rw [h1, hσ, h2]
  have hφ : ∀ d, M₂.φ (eD d) = eD (M₁.φ d) := by
    intro d
    simp only [DartMap.φ, Equiv.Perm.mul_apply, hσ_inv, hα]
  have hφ_pow : ∀ (k : ℕ) (d : M₁.D), (M₂.φ ^ k) (eD d) = eD ((M₁.φ ^ k) d) := by
    intro k d
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ, pow_succ', Equiv.Perm.mul_apply]
  have hFace : M₁.numDartFaces = M₂.numDartFaces := by
    simp only [DartMap.numDartFaces]
    apply Nat.card_congr
    refine Equiv.ofBijective
      (Quot.lift (fun d => Quot.mk M₂.SameFace (eD d)) (fun d₁ d₂ ⟨k, hk⟩ =>
        Quot.sound ⟨k, by rw [hφ_pow, hk]⟩)) ?_
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Quot.ind with
      | _ d₁ =>
        induction q₂ using Quot.ind with
        | _ d₂ =>
          change Quot.mk M₂.SameFace (eD d₁) = Quot.mk M₂.SameFace (eD d₂) at hq
          have h2 : M₂.SameFace (eD d₁) (eD d₂) :=
            (quot_permSameOrbit_eq_iff M₂.φ (eD d₁) (eD d₂)).mp hq
          rcases h2 with ⟨k, hk⟩
          rw [hφ_pow] at hk
          exact Quot.sound ⟨k, eD.injective hk⟩
    · intro q
      induction q using Quot.ind with
      | _ d => exact ⟨Quot.mk _ (eD.symm d), by simp⟩
  have hIso : M₁.numIsolated = M₂.numIsolated := by
    simp only [DartMap.numIsolated]
    refine Finset.card_bij (fun v _ => eV v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      intro d hd
      apply hv (eD.symm d)
      apply eV.injective
      rw [← hsrc, Equiv.apply_symm_apply]
      exact hd
    · intro v₁ _ v₂ _ h; exact eV.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨eV.symm w, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro d hd
      apply hw (eD d)
      rw [hsrc, hd, Equiv.apply_symm_apply]
  have hAdj : ∀ u v : M₁.V, M₁.Adj u v ↔ M₂.Adj (eV u) (eV v) := by
    intro u v
    constructor
    · rintro ⟨d, h1, h2⟩
      exact ⟨eD d, by rw [hsrc, h1], by rw [hα, hsrc, h2]⟩
    · rintro ⟨d, h1, h2⟩
      refine ⟨eD.symm d, ?_, ?_⟩
      · apply eV.injective; rw [← hsrc, Equiv.apply_symm_apply]; exact h1
      · apply eV.injective; rw [← hsrc, ← hα, Equiv.apply_symm_apply]; exact h2
  have hComp : ∀ u v : M₁.V, M₁.SameComp u v ↔ M₂.SameComp (eV u) (eV v) := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((hAdj _ _).mp hstep)
    · intro h
      have h' : ∀ x y : M₂.V, M₂.SameComp x y → M₁.SameComp (eV.symm x) (eV.symm y) := by
        intro x y hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          refine Relation.ReflTransGen.tail ih ((hAdj _ _).mpr ?_)
          simpa using hstep
      simpa using h' (eV u) (eV v) h
  have hNumComp : M₁.numComponents = M₂.numComponents := by
    simp only [DartMap.numComponents]
    apply Nat.card_congr
    refine Equiv.ofBijective
      (Quot.lift (fun v => Quot.mk M₂.SameComp (eV v)) (fun u v huv =>
        Quot.sound ((hComp u v).mp huv))) ?_
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Quot.ind with
      | _ u =>
        induction q₂ using Quot.ind with
        | _ v =>
          change Quot.mk M₂.SameComp (eV u) = Quot.mk M₂.SameComp (eV v) at hq
          exact Quot.sound ((hComp u v).mpr ((quot_sameComp_eq_iff M₂ (eV u) (eV v)).mp hq))
    · intro q
      induction q using Quot.ind with
      | _ w => exact ⟨Quot.mk _ (eV.symm w), by simp⟩
  simp only [DartMap.IsPlanar, DartMap.numFaces, hV, hE, hFace, hIso, hNumComp]

end DartMapHelpers

section SingleSplit

/-- Distance along `M.σ` from `c₁` to `c₂` on the same vertex. -/
noncomputable def splitDist (M : DartMap) (c₁ c₂ : M.D) (hsameV : M.src c₁ = M.src c₂) : ℕ := by
  classical
  exact Nat.find (M.σ_trans c₁ c₂ hsameV)

lemma splitDist_spec (M : DartMap) (c₁ c₂ : M.D) (hsameV : M.src c₁ = M.src c₂) :
    (M.σ ^ splitDist M c₁ c₂ hsameV) c₁ = c₂ := by
  classical
  exact Nat.find_spec (M.σ_trans c₁ c₂ hsameV)

lemma splitDist_min (M : DartMap) (c₁ c₂ : M.D) (hsameV : M.src c₁ = M.src c₂)
    {k : ℕ} (hk : k < splitDist M c₁ c₂ hsameV) :
    (M.σ ^ k) c₁ ≠ c₂ := by
  classical
  exact Nat.find_min (M.σ_trans c₁ c₂ hsameV) hk

lemma splitDist_pos (M : DartMap) (c₁ c₂ : M.D) (hne : c₁ ≠ c₂) (hsameV : M.src c₁ = M.src c₂) :
    0 < splitDist M c₁ c₂ hsameV := by
  by_contra h0
  have hm0 : splitDist M c₁ c₂ hsameV = 0 := by omega
  have hsp := splitDist_spec M c₁ c₂ hsameV
  rw [hm0] at hsp
  exact hne hsp

/-- Indicator of the first cycle `[c₁, ..., σ⁻¹ c₂]` in an elementary split. -/
noncomputable def splitInC1 (M : DartMap) (c₁ c₂ : M.D) (hsameV : M.src c₁ = M.src c₂)
    (d : M.D) : Bool := by
  classical
  exact decide (∃ k < splitDist M c₁ c₂ hsameV, (M.σ ^ k) c₁ = d)

lemma splitInC1_eq_true (M : DartMap) (c₁ c₂ : M.D) (hsameV : M.src c₁ = M.src c₂) (d : M.D) :
    splitInC1 M c₁ c₂ hsameV d = true ↔ ∃ k < splitDist M c₁ c₂ hsameV, (M.σ ^ k) c₁ = d := by
  classical
  simp [splitInC1]

/-- Transparent vertex-splitting dart map at `c₁ ≠ c₂` on the same `σ`-orbit. -/
noncomputable def splitOneMap (M : DartMap) (c₁ c₂ : M.D) (hne : c₁ ≠ c₂)
    (hsameV : M.src c₁ = M.src c₂) : DartMap where
  V := M.V ⊕ Unit
  finV := inferInstance
  decV := inferInstance
  D := M.D
  finD := M.finD
  decD := M.decD
  src := fun d => if splitInC1 M c₁ c₂ hsameV d then Sum.inr () else Sum.inl (M.src d)
  α := M.α
  σ := M.σ * Equiv.swap (M.σ⁻¹ c₁) (M.σ⁻¹ c₂)
  α_invol := M.α_invol
  α_ne_self := M.α_ne_self
  src_σ := by
    intro d
    set m := splitDist M c₁ c₂ hsameV
    set a := M.σ⁻¹ c₁
    set b := M.σ⁻¹ c₂
    set σ' := M.σ * Equiv.swap a b
    have hm_spec : (M.σ ^ m) c₁ = c₂ := splitDist_spec M c₁ c₂ hsameV
    have hm_pos : 0 < m := splitDist_pos M c₁ c₂ hne hsameV
    have hnot_c1_pos : ∀ k, 0 < k → k < m → (M.σ ^ k) c₁ ≠ c₁ := by
      intro k hk0 hkm hk1
      have hloop : ∀ q : ℕ, (M.σ ^ (k * q)) c₁ = c₁ := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hk1]
      have hdiv : m % k + k * (m / k) = m := by have := Nat.div_add_mod m k; omega
      have hmod : (M.σ ^ (m % k)) c₁ = c₂ := by
        calc (M.σ ^ (m % k)) c₁
            = (M.σ ^ (m % k)) ((M.σ ^ (k * (m / k))) c₁) := by rw [hloop]
          _ = (M.σ ^ (m % k + k * (m / k))) c₁ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (M.σ ^ m) c₁ := by rw [hdiv]
          _ = c₂ := hm_spec
      exact splitDist_min M c₁ c₂ hsameV (lt_trans (Nat.mod_lt m hk0) hkm) hmod
    have hb_eq : (M.σ ^ (m - 1)) c₁ = b := by
      apply M.σ.injective
      have hm1 : (m - 1) + 1 = m := by omega
      calc M.σ ((M.σ ^ (m - 1)) c₁)
          = (M.σ ^ ((m - 1) + 1)) c₁ := by rw [pow_succ', Equiv.Perm.mul_apply]
        _ = (M.σ ^ m) c₁ := by rw [hm1]
        _ = c₂ := hm_spec
        _ = M.σ b := by simp [b]
    have ha_not : ¬ (∃ k < m, (M.σ ^ k) c₁ = a) := by
      rintro ⟨k, hk, hka⟩
      have hk1 : (M.σ ^ (k + 1)) c₁ = c₁ := by
        rw [pow_succ', Equiv.Perm.mul_apply, hka]; simp [a]
      by_cases hlast : k + 1 = m
      · rw [hlast] at hk1; exact hne (hk1.symm.trans hm_spec)
      · exact hnot_c1_pos (k + 1) (by omega) (by omega) hk1
    have hσ'_close1 : σ' b = c₁ := by simp [σ', Equiv.Perm.mul_apply, a]
    have hσ'_close2 : σ' a = c₂ := by simp [σ', Equiv.Perm.mul_apply, b]
    have hmem_iff : (∃ k < m, (M.σ ^ k) c₁ = σ' d) ↔ (∃ k < m, (M.σ ^ k) c₁ = d) := by
      constructor
      · rintro ⟨k, hk, hkd⟩
        by_cases hk0 : k = 0
        · subst hk0
          have hdb : d = b := σ'.injective (hkd.symm.trans hσ'_close1.symm)
          exact ⟨m - 1, by omega, hb_eq.trans hdb.symm⟩
        · have hd_ne_a : d ≠ a := by
            intro hda; rw [hda, hσ'_close2] at hkd
            exact splitDist_min M c₁ c₂ hsameV hk hkd
          have hd_ne_b : d ≠ b := by
            intro hdb; rw [hdb, hσ'_close1] at hkd
            exact hnot_c1_pos k (by omega) hk hkd
          have hσd : M.σ d = (M.σ ^ k) c₁ := by
            rw [hkd]
            simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hd_ne_a hd_ne_b]
          refine ⟨k - 1, by omega, M.σ.injective ?_⟩
          have hk1 : (k - 1) + 1 = k := by omega
          rw [hσd, ← Equiv.Perm.mul_apply, ← pow_succ', hk1]
      · rintro ⟨k, hk, rfl⟩
        by_cases hlast : k + 1 = m
        · have hkb : (M.σ ^ k) c₁ = b := by
            have hk_eq : k = m - 1 := by omega
            rw [hk_eq]; exact hb_eq
          rw [hkb, hσ'_close1]
          exact ⟨0, hm_pos, rfl⟩
        · have hnea : (M.σ ^ k) c₁ ≠ a := fun h => ha_not ⟨k, hk, h⟩
          have hneb : (M.σ ^ k) c₁ ≠ b := by
            intro h
            have h1 : (M.σ ^ (k + 1)) c₁ = c₂ := by
              rw [pow_succ', Equiv.Perm.mul_apply, h]; simp [b]
            exact splitDist_min M c₁ c₂ hsameV (by omega) h1
          refine ⟨k + 1, by omega, ?_⟩
          simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb, pow_succ']
    have hbool : splitInC1 M c₁ c₂ hsameV (σ' d) = splitInC1 M c₁ c₂ hsameV d := by
      cases h1 : splitInC1 M c₁ c₂ hsameV (σ' d) <;> cases h2 : splitInC1 M c₁ c₂ hsameV d
      · rfl
      · exfalso
        have h2' := (splitInC1_eq_true M c₁ c₂ hsameV d).mp h2
        have h1' := (splitInC1_eq_true M c₁ c₂ hsameV (σ' d)).mpr (hmem_iff.mpr h2')
        rw [h1] at h1'; simp at h1'
      · exfalso
        have h1' := (splitInC1_eq_true M c₁ c₂ hsameV (σ' d)).mp h1
        have h2' := (splitInC1_eq_true M c₁ c₂ hsameV d).mpr (hmem_iff.mp h1')
        rw [h2] at h2'; simp at h2'
      · rfl
    change (if splitInC1 M c₁ c₂ hsameV (σ' d) then Sum.inr () else Sum.inl (M.src (σ' d))) =
      (if splitInC1 M c₁ c₂ hsameV d then Sum.inr () else Sum.inl (M.src d))
    rw [hbool]
    by_cases h : splitInC1 M c₁ c₂ hsameV d = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq]
      by_cases hda : d = a
      · rw [hda, hσ'_close2, hsameV.symm]
        exact (dartMap_src_σ_inv M c₁).symm
      · by_cases hdb : d = b
        · exfalso
          apply h
          rw [splitInC1_eq_true]
          exact ⟨m - 1, by omega, hb_eq.trans hdb.symm⟩
        · simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hda hdb, M.src_σ]
  σ_trans := by
    intro d₁ d₂ heq
    set m := splitDist M c₁ c₂ hsameV
    set a := M.σ⁻¹ c₁
    set b := M.σ⁻¹ c₂
    set σ' := M.σ * Equiv.swap a b
    have hm_spec : (M.σ ^ m) c₁ = c₂ := splitDist_spec M c₁ c₂ hsameV
    have hm_pos : 0 < m := splitDist_pos M c₁ c₂ hne hsameV
    have hnot_c1_pos : ∀ k, 0 < k → k < m → (M.σ ^ k) c₁ ≠ c₁ := by
      intro k hk0 hkm hk1
      have hloop : ∀ q : ℕ, (M.σ ^ (k * q)) c₁ = c₁ := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hk1]
      have hdiv : m % k + k * (m / k) = m := by have := Nat.div_add_mod m k; omega
      have hmod : (M.σ ^ (m % k)) c₁ = c₂ := by
        calc (M.σ ^ (m % k)) c₁
            = (M.σ ^ (m % k)) ((M.σ ^ (k * (m / k))) c₁) := by rw [hloop]
          _ = (M.σ ^ (m % k + k * (m / k))) c₁ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (M.σ ^ m) c₁ := by rw [hdiv]
          _ = c₂ := hm_spec
      exact splitDist_min M c₁ c₂ hsameV (lt_trans (Nat.mod_lt m hk0) hkm) hmod
    have ha_not : ¬ (∃ k < m, (M.σ ^ k) c₁ = a) := by
      rintro ⟨k, hk, hka⟩
      have hk1 : (M.σ ^ (k + 1)) c₁ = c₁ := by
        rw [pow_succ', Equiv.Perm.mul_apply, hka]; simp [a]
      by_cases hlast : k + 1 = m
      · rw [hlast] at hk1; exact hne (hk1.symm.trans hm_spec)
      · exact hnot_c1_pos (k + 1) (by omega) (by omega) hk1
    have hσ'_inC1 : ∀ k < m, (σ' ^ k) c₁ = (M.σ ^ k) c₁ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        have hnea : (M.σ ^ k) c₁ ≠ a := fun h => ha_not ⟨k, by omega, h⟩
        have hneb : (M.σ ^ k) c₁ ≠ b := by
          intro h
          have h1 : (M.σ ^ (k + 1)) c₁ = c₂ := by
            rw [pow_succ', Equiv.Perm.mul_apply, h]; simp [b]
          exact splitDist_min M c₁ c₂ hsameV hk h1
        simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb, pow_succ']
    by_cases h1 : splitInC1 M c₁ c₂ hsameV d₁ = true
    · have h2 : splitInC1 M c₁ c₂ hsameV d₂ = true := by
        by_contra h2f
        simp [h1, h2f] at heq
      rw [splitInC1_eq_true] at h1 h2
      rcases h1 with ⟨k1, hk1, rfl⟩
      rcases h2 with ⟨k2, hk2, rfl⟩
      have hs1 : PermSameOrbit σ' c₁ ((M.σ ^ k1) c₁) := ⟨k1, hσ'_inC1 k1 hk1⟩
      have hs2 : PermSameOrbit σ' c₁ ((M.σ ^ k2) c₁) := ⟨k2, hσ'_inC1 k2 hk2⟩
      exact permSameOrbit_trans σ' (permSameOrbit_symm σ' hs1) hs2
    · have h2 : splitInC1 M c₁ c₂ hsameV d₂ ≠ true := by
        intro h2t
        simp [h1, h2t] at heq
      have hsrcEq : M.src d₁ = M.src d₂ := by
        simp [h1, h2] at heq
        exact heq
      by_cases hv : M.src d₁ = M.src c₁
      · have hreach_c2 : ∀ d : M.D, M.src d = M.src c₁ → splitInC1 M c₁ c₂ hsameV d ≠ true →
            PermSameOrbit σ' c₂ d := by
          classical
          intro d hsd hnot
          have hex_d : ∃ r : ℕ, (M.σ ^ r) c₂ = d := M.σ_trans c₂ d (hsameV.symm.trans hsd.symm)
          let r := Nat.find hex_d
          have hr_spec : (M.σ ^ r) c₂ = d := Nat.find_spec hex_d
          have hwalk : ∀ j ≤ r, (σ' ^ j) c₂ = (M.σ ^ j) c₂ := by
            intro j hj
            induction j with
            | zero => rfl
            | succ j ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
              have hneb : (M.σ ^ j) c₂ ≠ b := by
                intro hjb
                have h1 : (M.σ ^ (j + 1)) c₂ = c₂ := by
                  rw [pow_succ', Equiv.Perm.mul_apply, hjb]; simp [b]
                have hadd : r - (j + 1) + (j + 1) = r := by omega
                have hshorter : (M.σ ^ (r - (j + 1))) c₂ = d := by
                  calc (M.σ ^ (r - (j + 1))) c₂
                      = (M.σ ^ (r - (j + 1))) ((M.σ ^ (j + 1)) c₂) := by rw [h1]
                    _ = (M.σ ^ (r - (j + 1) + (j + 1))) c₂ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
                    _ = (M.σ ^ r) c₂ := by rw [hadd]
                    _ = d := hr_spec
                exact Nat.find_min hex_d (show r - (j + 1) < r by omega) hshorter
              have hnea : (M.σ ^ j) c₂ ≠ a := by
                intro hja
                have hc1 : (M.σ ^ (j + 1)) c₂ = c₁ := by
                  rw [pow_succ', Equiv.Perm.mul_apply, hja]; simp [a]
                by_cases hrm : r - (j + 1) < m
                · apply hnot
                  rw [splitInC1_eq_true]
                  have hadd : r - (j + 1) + (j + 1) = r := by omega
                  refine ⟨r - (j + 1), hrm, ?_⟩
                  calc (M.σ ^ (r - (j + 1))) c₁
                      = (M.σ ^ (r - (j + 1))) ((M.σ ^ (j + 1)) c₂) := by rw [hc1]
                    _ = (M.σ ^ (r - (j + 1) + (j + 1))) c₂ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
                    _ = (M.σ ^ r) c₂ := by rw [hadd]
                    _ = d := hr_spec
                · have hadd : r - (j + 1) - m + m + (j + 1) = r := by omega
                  have hshorter : (M.σ ^ (r - (j + 1) - m)) c₂ = d := by
                    calc (M.σ ^ (r - (j + 1) - m)) c₂
                        = (M.σ ^ (r - (j + 1) - m)) ((M.σ ^ m) c₁) := by rw [hm_spec]
                      _ = (M.σ ^ (r - (j + 1) - m)) ((M.σ ^ m) ((M.σ ^ (j + 1)) c₂)) := by rw [hc1]
                      _ = (M.σ ^ (r - (j + 1) - m + m + (j + 1))) c₂ := by
                        rw [← Equiv.Perm.mul_apply, ← pow_add, ← Equiv.Perm.mul_apply, ← pow_add]
                      _ = (M.σ ^ r) c₂ := by rw [hadd]
                      _ = d := hr_spec
                  exact Nat.find_min hex_d (show r - (j + 1) - m < r by omega) hshorter
              simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb, pow_succ']
          exact ⟨r, (hwalk r le_rfl).trans hr_spec⟩
        have hs1 := hreach_c2 d₁ hv h1
        have hs2 := hreach_c2 d₂ (hsrcEq.symm.trans hv) h2
        exact permSameOrbit_trans σ' (permSameOrbit_symm σ' hs1) hs2
      · rcases M.σ_trans d₁ d₂ hsrcEq with ⟨k, rfl⟩
        clear heq h2 hsrcEq
        refine ⟨k, ?_⟩
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          have hsrc_k : M.src ((M.σ ^ k) d₁) = M.src d₁ := dartMap_src_σ_pow M k d₁
          have hnea : (M.σ ^ k) d₁ ≠ a := by
            intro h
            apply hv
            rw [← hsrc_k, h]
            exact dartMap_src_σ_inv M c₁
          have hneb : (M.σ ^ k) d₁ ≠ b := by
            intro h
            apply hv
            rw [← hsrc_k, h, dartMap_src_σ_inv M c₂, ← hsameV]
          simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb, pow_succ']

/-- Elementary single-vertex split preserves planarity (using `M4PlanarSep.dartMap_euler_le`). -/
lemma splitOneMap_isPlanar (M : DartMap) (hP : M.IsPlanar)
    (hnoIso : ∀ v : M.V, ∃ d : M.D, M.src d = v)
    (c₁ c₂ : M.D) (hne : c₁ ≠ c₂) (hsameV : M.src c₁ = M.src c₂) :
    (splitOneMap M c₁ c₂ hne hsameV).IsPlanar := by
  classical
  set M' := splitOneMap M c₁ c₂ hne hsameV
  set m := splitDist M c₁ c₂ hsameV
  have hm_pos : 0 < m := splitDist_pos M c₁ c₂ hne hsameV
  set a : M.D := M.σ⁻¹ c₁
  set b : M.D := M.σ⁻¹ c₂
  have hab_ne : a ≠ b := fun h => hne (by simpa [a, b] using congrArg M.σ h)
  have hαab_ne : M.α a ≠ M.α b := fun h => hab_ne (M.α.injective h)
  have hM'_V : Fintype.card M'.V = Fintype.card M.V + 1 := by
    change Fintype.card (M.V ⊕ Unit) = Fintype.card M.V + 1
    simp
  have hM'_E : M'.numEdges = M.numEdges := rfl
  have hsrc_c1 : M'.src c₁ = Sum.inr () := by
    have h : splitInC1 M c₁ c₂ hsameV c₁ = true :=
      (splitInC1_eq_true M c₁ c₂ hsameV c₁).mpr ⟨0, hm_pos, rfl⟩
    change (if splitInC1 M c₁ c₂ hsameV c₁ then Sum.inr () else Sum.inl (M.src c₁)) = Sum.inr ()
    rw [h]; rfl
  have hsrc_c2 : M'.src c₂ = Sum.inl (M.src c₁) := by
    have h : splitInC1 M c₁ c₂ hsameV c₂ = false := by
      cases hc : splitInC1 M c₁ c₂ hsameV c₂ with
      | false => rfl
      | true =>
        rcases (splitInC1_eq_true M c₁ c₂ hsameV c₂).mp hc with ⟨k, hk, hkc⟩
        exact absurd hkc (splitDist_min M c₁ c₂ hsameV hk)
    change (if splitInC1 M c₁ c₂ hsameV c₂ then Sum.inr () else Sum.inl (M.src c₂)) = Sum.inl (M.src c₁)
    rw [h, hsameV]; rfl
  have hM'_noIso : ∀ w : M'.V, ∃ d : M'.D, M'.src d = w := by
    intro w
    cases w with
    | inr u =>
      cases u
      exact ⟨c₁, hsrc_c1⟩
    | inl v =>
      by_cases hv : v = M.src c₁
      · subst hv; exact ⟨c₂, hsrc_c2⟩
      · rcases hnoIso v with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        have hnot : splitInC1 M c₁ c₂ hsameV d = false := by
          cases hc : splitInC1 M c₁ c₂ hsameV d with
          | false => rfl
          | true =>
            rcases (splitInC1_eq_true M c₁ c₂ hsameV d).mp hc with ⟨k, _, rfl⟩
            exact absurd (hd.symm.trans (dartMap_src_σ_pow M k c₁)) hv
        change (if splitInC1 M c₁ c₂ hsameV d then Sum.inr () else Sum.inl (M.src d)) = Sum.inl v
        rw [hnot, hd]; rfl
  have hM_iso0 : M.numIsolated = 0 := dartMap_numIsolated_zero M hnoIso
  have hM'_iso0 : M'.numIsolated = 0 := dartMap_numIsolated_zero M' hM'_noIso
  let φ' : Equiv.Perm M.D := M'.φ
  have hφ_eq : φ' = Equiv.swap (M.α a) (M.α b) * M.φ := by
    ext (d : M.D)
    change M.α ((M.σ * Equiv.swap a b)⁻¹ d) = (Equiv.swap (M.α a) (M.α b) * (M.α * M.σ⁻¹)) d
    rw [mul_inv_rev, Equiv.swap_inv]
    simp only [Equiv.Perm.mul_apply]
    by_cases h1 : M.σ⁻¹ d = a
    · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2 : M.σ⁻¹ d = b
      · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have h1' : M.α (M.σ⁻¹ d) ≠ M.α a := fun h => h1 (M.α.injective h)
        have h2' : M.α (M.σ⁻¹ d) ≠ M.α b := fun h => h2 (M.α.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
  have hF_eq : M'.numDartFaces = numOrbits φ' := rfl
  have hFM_eq : M.numDartFaces = numOrbits M.φ := rfl
  let v0 : M.V := M.src c₁
  let proj : M'.V → M.V := Sum.elim id (fun _ => v0)
  have hproj_src : ∀ d : M.D, proj (M'.src d) = M.src d := by
    intro d
    change proj (if splitInC1 M c₁ c₂ hsameV d then Sum.inr () else Sum.inl (M.src d)) = M.src d
    cases h : splitInC1 M c₁ c₂ hsameV d with
    | false => rfl
    | true =>
      rcases (splitInC1_eq_true M c₁ c₂ hsameV d).mp h with ⟨k, _, rfl⟩
      exact (dartMap_src_σ_pow M k c₁).symm
  have hproj_adj : ∀ u₁ u₂ : M'.V, M'.Adj u₁ u₂ → M.Adj (proj u₁) (proj u₂) := by
    rintro u₁ u₂ ⟨d, h1, h2⟩
    let d0 : M.D := d
    refine ⟨d0, ?_, ?_⟩
    · calc M.src d0 = proj (M'.src d0) := (hproj_src d0).symm
        _ = proj u₁ := congrArg proj h1
    · calc M.src (M.α d0) = proj (M'.src (M.α d0)) := (hproj_src (M.α d0)).symm
        _ = proj u₂ := congrArg proj h2
  have hproj_comp : ∀ u₁ u₂ : M'.V, M'.SameComp u₁ u₂ → M.SameComp (proj u₁) (proj u₂) := by
    intro u₁ u₂ h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hproj_adj _ _ hstep)
  have hlift_avoid : ∀ x y : M.V, M.Adj x y → x ≠ v0 → y ≠ v0 → M'.Adj (Sum.inl x) (Sum.inl y) := by
    rintro x y ⟨d, h1, h2⟩ hx hy
    refine ⟨d, ?_, ?_⟩
    · have hnd : proj (M'.src d) = x := (hproj_src d).trans h1
      cases hm' : M'.src d with
      | inr _ => simp [proj, hm'] at hnd; exact absurd hnd.symm hx
      | inl w => simp [proj, hm'] at hnd; rw [hnd]
    · have hnd : proj (M'.src (M.α d)) = y := (hproj_src (M.α d)).trans h2
      change M'.src (M.α d) = Sum.inl y
      cases hm' : M'.src (M.α d) with
      | inr _ => simp [proj, hm'] at hnd; exact absurd hnd.symm hy
      | inl w => simp [proj, hm'] at hnd; rw [hnd]
  have hreach_v0 : ∀ x : M.V, M.SameComp x v0 →
      M'.SameComp (Sum.inl x) (Sum.inl v0) ∨ M'.SameComp (Sum.inl x) (Sum.inr ()) := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @head u w hstep _ ih =>
      by_cases hu : u = v0
      · subst hu; exact Or.inl Relation.ReflTransGen.refl
      · by_cases hw : w = v0
        · subst hw
          rcases hstep with ⟨d, hd1, hd2⟩
          have hdsrc : M'.src d = Sum.inl u := by
            have hp := (hproj_src d).trans hd1
            cases hm' : M'.src d with
            | inr _ => simp [proj, hm'] at hp; exact absurd hp.symm hu
            | inl z => simp [proj, hm'] at hp; rw [hp]
          have hαsrc : M'.src (M.α d) = Sum.inl v0 ∨ M'.src (M.α d) = Sum.inr () := by
            have hp := (hproj_src (M.α d)).trans hd2
            cases hm' : M'.src (M.α d) with
            | inr u' => cases u'; exact Or.inr rfl
            | inl z => simp [proj, hm'] at hp; exact Or.inl (by rw [hp])
          rcases hαsrc with h | h
          · exact Or.inl (Relation.ReflTransGen.single ⟨d, hdsrc, h⟩)
          · exact Or.inr (Relation.ReflTransGen.single ⟨d, hdsrc, h⟩)
        · have hadj' := hlift_avoid u w hstep hu hw
          rcases ih with ih1 | ih2
          · exact Or.inl (Relation.ReflTransGen.head hadj' ih1)
          · exact Or.inr (Relation.ReflTransGen.head hadj' ih2)
  have hlift_not_v0 : ∀ x y : M.V, M.SameComp x y → ¬ M.SameComp x v0 →
      M'.SameComp (Sum.inl x) (Sum.inl y) := by
    intro x y hxy hnot
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail hprev hstep ih =>
      rename_i w z
      have hw : w ≠ v0 := fun h => hnot (h ▸ hprev)
      have hz : z ≠ v0 := fun h => hnot (h ▸ Relation.ReflTransGen.tail hprev hstep)
      exact Relation.ReflTransGen.tail ih (hlift_avoid w z hstep hw hz)
  let _ : Fintype (Quot M.SameComp) := Fintype.ofFinite _
  let _ : Fintype (Quot M'.SameComp) := Fintype.ofFinite _
  by_cases hCeq : M'.SameComp (Sum.inl v0) (Sum.inr ())
  · have hcomp_iff : ∀ u₁ u₂ : M'.V, M'.SameComp u₁ u₂ ↔ M.SameComp (proj u₁) (proj u₂) := by
      intro u₁ u₂
      constructor
      · exact hproj_comp u₁ u₂
      · intro h
        by_cases hv1 : M.SameComp (proj u₁) v0
        · have hv2 : M.SameComp (proj u₂) v0 :=
            Relation.ReflTransGen.trans (dartMap_sameComp_symm M h) hv1
          have hconn : ∀ u : M'.V, M.SameComp (proj u) v0 → M'.SameComp u (Sum.inl v0) := by
            intro u hu
            cases u with
            | inr u' => cases u'; exact dartMap_sameComp_symm M' hCeq
            | inl x =>
              rcases hreach_v0 x hu with h1 | h2
              · exact h1
              · exact Relation.ReflTransGen.trans h2 (dartMap_sameComp_symm M' hCeq)
          exact Relation.ReflTransGen.trans (hconn u₁ hv1) (dartMap_sameComp_symm M' (hconn u₂ hv2))
        · cases u₁ with
          | inr u' => cases u'; exact absurd Relation.ReflTransGen.refl hv1
          | inl x =>
            cases u₂ with
            | inr u' => cases u'; exact absurd h hv1
            | inl y => exact hlift_not_v0 x y h hv1
    have hnumC : M'.numComponents = M.numComponents := by
      simp only [DartMap.numComponents]
      apply Nat.card_congr
      refine Equiv.ofBijective
        (Quot.lift (fun u => Quot.mk M.SameComp (proj u))
          (fun u₁ u₂ hu => Quot.sound (hproj_comp u₁ u₂ hu))) ?_
      constructor
      · intro q₁ q₂ hq
        induction q₁ using Quot.ind with
        | _ u₁ =>
          induction q₂ using Quot.ind with
          | _ u₂ =>
            change Quot.mk M.SameComp (proj u₁) = Quot.mk M.SameComp (proj u₂) at hq
            exact Quot.sound ((hcomp_iff u₁ u₂).mpr ((quot_sameComp_eq_iff M _ _).mp hq))
      · intro q
        induction q using Quot.ind with
        | _ v => exact ⟨Quot.mk _ (Sum.inl v), rfl⟩
    have heul := M4PlanarSep.dartMap_euler_le M'
    have hF_choice : M'.numDartFaces + 1 = M.numDartFaces ∨ M'.numDartFaces = M.numDartFaces + 1 := by
      rw [hF_eq, hFM_eq, hφ_eq]
      by_cases hsf : PermSameOrbit M.φ (M.α a) (M.α b)
      · exact Or.inr (numOrbits_swap_mul_of_same M.φ hαab_ne hsf)
      · exact Or.inl (numOrbits_swap_mul_of_not_same M.φ hsf)
    simp only [DartMap.IsPlanar, DartMap.numFaces, hM_iso0, add_zero] at hP
    simp only [DartMap.IsPlanar, DartMap.numFaces, hM'_iso0, add_zero, hM'_V, hM'_E, hnumC] at heul ⊢
    omega
  · have hnumC : M'.numComponents = M.numComponents + 1 := by
      let v_inr : M'.V := Sum.inr ()
      let v_inl : M'.V := Sum.inl v0
      let q_inr : Quot M'.SameComp := Quot.mk _ v_inr
      let q_inl : Quot M'.SameComp := Quot.mk _ v_inl
      have hqne : q_inl ≠ q_inr := fun h => hCeq ((quot_sameComp_eq_iff M' v_inl v_inr).mp h)
      let f : Quot M'.SameComp → Quot M.SameComp :=
        Quot.lift (fun u => Quot.mk M.SameComp (proj u))
          (fun u₁ u₂ hu => Quot.sound (hproj_comp u₁ u₂ hu))
      have hf_eq : ∀ q₁ q₂ : Quot M'.SameComp, f q₁ = f q₂ ↔
          q₁ = q₂ ∨ (q₁ = q_inl ∧ q₂ = q_inr) ∨ (q₁ = q_inr ∧ q₂ = q_inl) := by
        intro q₁ q₂
        induction q₁ using Quot.ind with
        | _ u₁ =>
          induction q₂ using Quot.ind with
          | _ u₂ =>
            change Quot.mk M.SameComp (proj u₁) = Quot.mk M.SameComp (proj u₂) ↔
              Quot.mk M'.SameComp u₁ = Quot.mk M'.SameComp u₂ ∨
              (Quot.mk M'.SameComp u₁ = Quot.mk M'.SameComp v_inl ∧
                Quot.mk M'.SameComp u₂ = Quot.mk M'.SameComp v_inr) ∨
              (Quot.mk M'.SameComp u₁ = Quot.mk M'.SameComp v_inr ∧
                Quot.mk M'.SameComp u₂ = Quot.mk M'.SameComp v_inl)
            rw [quot_sameComp_eq_iff M, quot_sameComp_eq_iff M', quot_sameComp_eq_iff M',
              quot_sameComp_eq_iff M', quot_sameComp_eq_iff M', quot_sameComp_eq_iff M']
            constructor
            · intro h
              by_cases hv1 : M.SameComp (proj u₁) v0
              · have hv2 : M.SameComp (proj u₂) v0 :=
                  Relation.ReflTransGen.trans (dartMap_sameComp_symm M h) hv1
                have hclass : ∀ u : M'.V, M.SameComp (proj u) v0 →
                    M'.SameComp u (Sum.inl v0) ∨ M'.SameComp u (Sum.inr ()) := by
                  intro u hu
                  cases u with
                  | inr u' => cases u'; exact Or.inr Relation.ReflTransGen.refl
                  | inl x => exact hreach_v0 x hu
                rcases hclass u₁ hv1 with h1 | h1 <;> rcases hclass u₂ hv2 with h2 | h2
                · exact Or.inl (Relation.ReflTransGen.trans h1 (dartMap_sameComp_symm M' h2))
                · exact Or.inr (Or.inl ⟨h1, h2⟩)
                · exact Or.inr (Or.inr ⟨h1, h2⟩)
                · exact Or.inl (Relation.ReflTransGen.trans h1 (dartMap_sameComp_symm M' h2))
              · cases u₁ with
                | inr u' => cases u'; exact absurd Relation.ReflTransGen.refl hv1
                | inl x =>
                  cases u₂ with
                  | inr u' => cases u'; exact absurd h hv1
                  | inl y => exact Or.inl (hlift_not_v0 x y h hv1)
            · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact hproj_comp u₁ u₂ h
              · have hp1 : M.SameComp (proj u₁) v0 := hproj_comp _ _ h1
                have hp2 : M.SameComp (proj u₂) v0 := hproj_comp _ _ h2
                exact Relation.ReflTransGen.trans hp1 (dartMap_sameComp_symm M hp2)
              · have hp1 : M.SameComp (proj u₁) v0 := hproj_comp _ _ h1
                have hp2 : M.SameComp (proj u₂) v0 := hproj_comp _ _ h2
                exact Relation.ReflTransGen.trans hp1 (dartMap_sameComp_symm M hp2)
      rw [DartMap.numComponents, DartMap.numComponents,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hbij : (Finset.univ.erase q_inr).card = (Finset.univ : Finset (Quot M.SameComp)).card := by
        refine Finset.card_bij (fun q _ => f q) ?_ ?_ ?_
        · intro q _; exact Finset.mem_univ _
        · intro q₁ hq₁ q₂ hq₂ hfeq
          have h1ne : q₁ ≠ q_inr := (Finset.mem_erase.mp hq₁).1
          have h2ne : q₂ ≠ q_inr := (Finset.mem_erase.mp hq₂).1
          rcases (hf_eq q₁ q₂).mp hfeq with h | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h
          · exact absurd h2 h2ne
          · exact absurd h1 h1ne
        · intro r _
          induction r using Quot.ind with
          | _ v =>
            by_cases hqv : Quot.mk M'.SameComp (Sum.inl v) = q_inr
            · refine ⟨q_inl, Finset.mem_erase.mpr ⟨hqne, Finset.mem_univ _⟩, ?_⟩
              have hv : M'.SameComp (Sum.inl v) (Sum.inr ()) := (quot_sameComp_eq_iff M' _ _).mp hqv
              exact Quot.sound (dartMap_sameComp_symm M (hproj_comp _ _ hv))
            · exact ⟨Quot.mk _ (Sum.inl v), Finset.mem_erase.mpr ⟨hqv, Finset.mem_univ _⟩, rfl⟩
      rw [Finset.card_univ] at hbij
      have herase : (Finset.univ.erase q_inr).card + 1 = Fintype.card (Quot M'.SameComp) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ q_inr), Finset.card_univ]
        have hpos : 0 < Fintype.card (Quot M'.SameComp) := Fintype.card_pos_iff.mpr ⟨q_inr⟩
        omega
      omega
    have hsrc_a : M'.src a = Sum.inl v0 := by
      have ha_σ' : M'.σ a = c₂ := by
        change (M.σ * Equiv.swap a b) a = c₂
        simp [b]
      rw [← M'.src_σ a, ha_σ', hsrc_c2]
    have hsrc_b : M'.src b = Sum.inr () := by
      have hb_σ' : M'.σ b = c₁ := by
        change (M.σ * Equiv.swap a b) b = c₁
        simp [a]
      rw [← M'.src_σ b, hb_σ', hsrc_c1]
    have hcomp_αa : M'.SameComp (Sum.inl v0) (M'.src (M.α a)) :=
      Relation.ReflTransGen.single ⟨a, hsrc_a, rfl⟩
    have hcomp_αb : M'.SameComp (Sum.inr ()) (M'.src (M.α b)) :=
      Relation.ReflTransGen.single ⟨b, hsrc_b, rfl⟩
    have hnot_face' : ¬ PermSameOrbit M'.φ (M.α a) (M.α b) := by
      intro hsf
      have hsc : M'.SameComp (M'.src (M.α a)) (M'.src (M.α b)) :=
        dartMap_sameComp_of_sameFace M' hsf
      exact hCeq (Relation.ReflTransGen.trans hcomp_αa
        (Relation.ReflTransGen.trans hsc (dartMap_sameComp_symm M' hcomp_αb)))
    have hF_step : M'.numDartFaces = M.numDartFaces + 1 := by
      have h := numOrbits_swap_mul_of_not_same φ' hnot_face'
      have hback : Equiv.swap (M.α a) (M.α b) * φ' = M.φ := by
        rw [hφ_eq, ← mul_assoc]
        simp
      rw [hback] at h
      exact h.symm
    simp only [DartMap.IsPlanar, DartMap.numFaces, hM_iso0, add_zero] at hP
    simp only [DartMap.IsPlanar, DartMap.numFaces, hM'_iso0, add_zero, hM'_V, hM'_E, hnumC, hF_step]
    omega

end SingleSplit

section CutDecomposition

/-- Every dart reaches a cut in `C` after a positive number of `σ`-steps. -/
lemma exists_pos_pow_mem_cut (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (d : M.D) :
    ∃ k : ℕ, 0 < k ∧ (M.σ ^ k) d ∈ C := by
  rcases hC (M.src d) with ⟨c, hcC, hsrc⟩
  rcases M.σ_trans d c hsrc.symm with ⟨k, rfl⟩
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨orderOf M.σ, orderOf_pos M.σ, ?_⟩
    simpa [pow_orderOf_eq_one] using hcC
  · exact ⟨k, Nat.pos_of_ne_zero hk0, hcC⟩

/-- Every dart reaches a cut in `C` after some nonnegative number of `σ⁻¹`-steps. -/
lemma exists_inv_pow_mem_cut (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (d : M.D) :
    ∃ k : ℕ, (M.σ⁻¹ ^ k) d ∈ C := by
  rcases hC (M.src d) with ⟨c, hcC, hsrc⟩
  rcases M.σ_trans c d hsrc with ⟨k, hk⟩
  exact ⟨k, by rw [perm_inv_pow_eq M.σ k c d hk]; exact hcC⟩

/-- Number of darts in the piece starting at `c` before hitting the next cut in `C`. -/
noncomputable def cutLen (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (c : M.D) : ℕ := by
  classical
  exact Nat.find (exists_pos_pow_mem_cut M C hC c)

lemma cutLen_pos (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (c : M.D) :
    0 < cutLen M C hC c := by
  classical
  exact (Nat.find_spec (exists_pos_pow_mem_cut M C hC c)).1

lemma cutLen_mem (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (c : M.D) :
    (M.σ ^ cutLen M C hC c) c ∈ C := by
  classical
  exact (Nat.find_spec (exists_pos_pow_mem_cut M C hC c)).2

lemma cutLen_min (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (c : M.D) {t : ℕ}
    (ht0 : 0 < t) (ht : t < cutLen M C hC c) :
    (M.σ ^ t) c ∉ C := by
  classical
  intro hmem
  exact Nat.find_min (exists_pos_pow_mem_cut M C hC c) ht ⟨ht0, hmem⟩

lemma cutLen_le_of_pos_mem (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (c : M.D) {k : ℕ}
    (hk0 : 0 < k) (hmem : (M.σ ^ k) c ∈ C) :
    cutLen M C hC c ≤ k := by
  classical
  exact Nat.find_min' (exists_pos_pow_mem_cut M C hC c) ⟨hk0, hmem⟩

/-- Offset of dart `d` from the start of its piece in `C`. -/
noncomputable def cutOffset (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (d : M.D) : ℕ := by
  classical
  exact Nat.find (exists_inv_pow_mem_cut M C hC d)

/-- Start cut in `C` of the piece containing dart `d`. -/
noncomputable def cutStart (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (d : M.D) : { c : M.D // c ∈ C } := by
  classical
  exact ⟨(M.σ⁻¹ ^ cutOffset M C hC d) d, Nat.find_spec (exists_inv_pow_mem_cut M C hC d)⟩

lemma cutStart_pow_offset (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (d : M.D) :
    (M.σ ^ cutOffset M C hC d) (cutStart M C hC d).1 = d :=
  perm_pow_inv_eq M.σ (cutOffset M C hC d) d _ rfl

lemma cutOffset_lt_cutLen (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (d : M.D) :
    cutOffset M C hC d < cutLen M C hC (cutStart M C hC d).1 := by
  classical
  by_contra hge
  push Not at hge
  set k := cutOffset M C hC d
  set c := (cutStart M C hC d).1
  set r := cutLen M C hC c
  have hrpos : 0 < r := cutLen_pos M C hC c
  have hlt : k - r < k := by omega
  have hk : k = (k - r) + r := by omega
  have hmem : (M.σ⁻¹ ^ (k - r)) d ∈ C := by
    have heq : (M.σ⁻¹ ^ (k - r)) d = (M.σ ^ r) c := by
      have h1 : (M.σ ^ k) c = d := cutStart_pow_offset M C hC d
      have hpow : (M.σ ^ k) c = (M.σ ^ (k - r)) ((M.σ ^ r) c) := by
        conv_lhs => rw [hk]
        rw [pow_add, Equiv.Perm.mul_apply]
      calc (M.σ⁻¹ ^ (k - r)) d
          = (M.σ⁻¹ ^ (k - r)) ((M.σ ^ k) c) := by rw [h1]
        _ = (M.σ⁻¹ ^ (k - r)) ((M.σ ^ (k - r)) ((M.σ ^ r) c)) := by rw [hpow]
        _ = (M.σ ^ r) c := perm_inv_pow_eq M.σ (k - r) _ _ rfl
    rw [heq]
    exact cutLen_mem M C hC c
  exact Nat.find_min (exists_inv_pow_mem_cut M C hC d) hlt hmem

/-- Unique characterization of `(cutStart d, cutOffset d)`. -/
lemma cutStart_offset_unique (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v)
    {c : M.D} (hc : c ∈ C) {t : ℕ} (ht : t < cutLen M C hC c) :
    (cutStart M C hC ((M.σ ^ t) c)).1 = c ∧ cutOffset M C hC ((M.σ ^ t) c) = t := by
  classical
  set d := (M.σ ^ t) c
  have hle : cutOffset M C hC d ≤ t :=
    Nat.find_min' (exists_inv_pow_mem_cut M C hC d)
      (by rw [perm_inv_pow_eq M.σ t c d rfl]; exact hc)
  have heq_off : cutOffset M C hC d = t := by
    by_contra hne
    have hlt : cutOffset M C hC d < t := lt_of_le_of_ne hle hne
    set k := cutOffset M C hC d
    have ht_eq : t = k + (t - k) := by omega
    have hmem : (M.σ ^ (t - k)) c ∈ C := by
      have hpow : (M.σ ^ t) c = (M.σ ^ k) ((M.σ ^ (t - k)) c) := by
        conv_lhs => rw [ht_eq]
        rw [pow_add, Equiv.Perm.mul_apply]
      have h1 : (M.σ ^ (t - k)) c = (M.σ⁻¹ ^ k) d := by
        symm
        calc (M.σ⁻¹ ^ k) d
            = (M.σ⁻¹ ^ k) ((M.σ ^ t) c) := rfl
          _ = (M.σ⁻¹ ^ k) ((M.σ ^ k) ((M.σ ^ (t - k)) c)) := by rw [hpow]
          _ = (M.σ ^ (t - k)) c := perm_inv_pow_eq M.σ k _ _ rfl
      rw [h1]
      exact (cutStart M C hC d).2
    exact cutLen_min M C hC c (by omega) (by omega) hmem
  refine ⟨?_, heq_off⟩
  change (M.σ⁻¹ ^ cutOffset M C hC d) d = c
  rw [heq_off]
  exact perm_inv_pow_eq M.σ t c d rfl

lemma cutOffset_of_mem (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) {c : M.D} (hc : c ∈ C) :
    cutOffset M C hC c = 0 :=
  (cutStart_offset_unique M C hC hc (cutLen_pos M C hC c)).2

lemma cutStart_of_mem (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) {c : M.D} (hc : c ∈ C) :
    (cutStart M C hC c).1 = c :=
  (cutStart_offset_unique M C hC hc (cutLen_pos M C hC c)).1

lemma cutStart_σ_of_not_mem (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) {d : M.D} (hnot : M.σ d ∉ C) :
    cutStart M C hC (M.σ d) = cutStart M C hC d ∧
    cutOffset M C hC (M.σ d) = cutOffset M C hC d + 1 := by
  set c := (cutStart M C hC d).1
  set t := cutOffset M C hC d
  have ht : t < cutLen M C hC c := cutOffset_lt_cutLen M C hC d
  have htd : (M.σ ^ t) c = d := cutStart_pow_offset M C hC d
  have hlt1 : t + 1 < cutLen M C hC c := by
    by_contra hge
    have heq : t + 1 = cutLen M C hC c := by omega
    apply hnot
    have h1 : M.σ d = (M.σ ^ cutLen M C hC c) c := by
      rw [← htd, ← heq, pow_succ', Equiv.Perm.mul_apply]
    rw [h1]
    exact cutLen_mem M C hC c
  have hσd : M.σ d = (M.σ ^ (t + 1)) c := by
    rw [← htd, pow_succ', Equiv.Perm.mul_apply]
  have hu := cutStart_offset_unique M C hC (cutStart M C hC d).2 hlt1
  rw [← hσd] at hu
  exact ⟨Subtype.ext hu.1, hu.2⟩

lemma cutOffset_add_one_eq_cutLen_of_mem (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) {d : M.D} (hmem : M.σ d ∈ C) :
    cutOffset M C hC d + 1 = cutLen M C hC (cutStart M C hC d).1 := by
  set c := (cutStart M C hC d).1
  set t := cutOffset M C hC d
  have ht : t < cutLen M C hC c := cutOffset_lt_cutLen M C hC d
  have htd : (M.σ ^ t) c = d := cutStart_pow_offset M C hC d
  have h1 : (M.σ ^ (t + 1)) c ∈ C := by
    rw [pow_succ', Equiv.Perm.mul_apply, htd]
    exact hmem
  by_contra hne
  exact cutLen_min M C hC c (Nat.succ_pos t) (by omega) h1

/-- Piece permutation `σ_C`: follows `M.σ` within each piece and wraps back to `cutStart`. -/
noncomputable def cutPerm (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) : Equiv.Perm M.D where
  toFun d := if M.σ d ∈ C then (cutStart M C hC d).1 else M.σ d
  invFun d := if d ∈ C then (M.σ ^ (cutLen M C hC d - 1)) d else M.σ⁻¹ d
  left_inv d := by
    by_cases h : M.σ d ∈ C
    · simp only [h, ↓reduceIte, (cutStart M C hC d).2]
      have hlen := cutOffset_add_one_eq_cutLen_of_mem M C hC h
      have hsub : cutLen M C hC (cutStart M C hC d).1 - 1 = cutOffset M C hC d := by omega
      rw [hsub]
      exact cutStart_pow_offset M C hC d
    · simp [h]
  right_inv d := by
    by_cases h : d ∈ C
    · simp only [h, ↓reduceIte]
      have hpos := cutLen_pos M C hC d
      have h1 : cutLen M C hC d - 1 + 1 = cutLen M C hC d := by omega
      have hlast_σ : M.σ ((M.σ ^ (cutLen M C hC d - 1)) d) = (M.σ ^ cutLen M C hC d) d := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', h1]
      have hmem' : M.σ ((M.σ ^ (cutLen M C hC d - 1)) d) ∈ C := by
        rw [hlast_σ]
        exact cutLen_mem M C hC d
      simp only [hmem', ↓reduceIte]
      exact (cutStart_offset_unique M C hC h (by omega)).1
    · simp [h]

lemma cutStart_cutPerm (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) (d : M.D) :
    cutStart M C hC (cutPerm M C hC d) = cutStart M C hC d := by
  change cutStart M C hC (if M.σ d ∈ C then (cutStart M C hC d).1 else M.σ d) = _
  split_ifs with h
  · exact Subtype.ext (cutStart_of_mem M C hC (cutStart M C hC d).2)
  · exact (cutStart_σ_of_not_mem M C hC h).1

lemma cutPerm_pow_of_lt (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) {c : M.D} (_hc : c ∈ C)
    {t : ℕ} (ht : t < cutLen M C hC c) :
    ((cutPerm M C hC) ^ t) c = (M.σ ^ t) c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    have hnot : M.σ ((M.σ ^ t) c) ∉ C := by
      have h1 : M.σ ((M.σ ^ t) c) = (M.σ ^ (t + 1)) c := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [h1]
      exact cutLen_min M C hC c (Nat.succ_pos t) ht
    change (if M.σ ((M.σ ^ t) c) ∈ C then _ else M.σ ((M.σ ^ t) c)) = _
    simp [hnot, pow_succ', Equiv.Perm.mul_apply]

/-- The piece dart map obtained by cutting `M` at `C`. -/
noncomputable def pieceMap (M : DartMap) (C : Finset M.D)
    (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) : DartMap where
  V := { c : M.D // c ∈ C }
  finV := inferInstance
  decV := inferInstance
  D := M.D
  finD := M.finD
  decD := M.decD
  src := cutStart M C hC
  α := M.α
  σ := cutPerm M C hC
  α_invol := M.α_invol
  α_ne_self := M.α_ne_self
  src_σ := cutStart_cutPerm M C hC
  σ_trans := by
    intro d₁ d₂ heq
    set c := cutStart M C hC d₁
    have hs1 : PermSameOrbit (cutPerm M C hC) c.1 d₁ :=
      ⟨cutOffset M C hC d₁,
        (cutPerm_pow_of_lt M C hC c.2 (cutOffset_lt_cutLen M C hC d₁)).trans
          (cutStart_pow_offset M C hC d₁)⟩
    have hs2 : PermSameOrbit (cutPerm M C hC) c.1 d₂ :=
      ⟨cutOffset M C hC d₂, by
        have hlt := cutOffset_lt_cutLen M C hC d₂
        rw [← heq] at hlt
        calc ((cutPerm M C hC) ^ cutOffset M C hC d₂) c.1
            = (M.σ ^ cutOffset M C hC d₂) c.1 := cutPerm_pow_of_lt M C hC c.2 hlt
          _ = (M.σ ^ cutOffset M C hC d₂) (cutStart M C hC d₂).1 := by rw [heq]
          _ = d₂ := cutStart_pow_offset M C hC d₂⟩
    exact permSameOrbit_trans (cutPerm M C hC) (permSameOrbit_symm (cutPerm M C hC) hs1) hs2

/-- Splitting a planar dart map along any cut set `C` meeting every vertex yields a planar
    piece dart map. -/
theorem pieceMap_isPlanar (M : DartMap) (hP : M.IsPlanar)
    (hnoIso : ∀ v : M.V, ∃ d : M.D, M.src d = v)
    (C : Finset M.D) (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v) :
    (pieceMap M C hC).IsPlanar := by
  classical
  suffices hgen : ∀ (n : ℕ) (M : DartMap), M.IsPlanar →
      (∀ v : M.V, ∃ d : M.D, M.src d = v) →
      ∀ (C : Finset M.D) (hC : ∀ v : M.V, ∃ c ∈ C, M.src c = v),
        C.card - Fintype.card M.V = n → (pieceMap M C hC).IsPlanar by
    exact hgen (C.card - Fintype.card M.V) M hP hnoIso C hC rfl
  intro n
  induction n with
  | zero =>
    intro M hP hnoIso C hC hdiff
    have hcard_eq : C.card = Fintype.card M.V := by
      have hle' : Fintype.card M.V ≤ C.card := by
        have hsurj : Finset.univ ⊆ C.image M.src := by
          intro v _
          rcases hC v with ⟨c, hc, hsrc⟩
          exact Finset.mem_image.mpr ⟨c, hc, hsrc⟩
        calc Fintype.card M.V = (Finset.univ : Finset M.V).card := (Finset.card_univ).symm
          _ ≤ (C.image M.src).card := Finset.card_le_card hsurj
          _ ≤ C.card := Finset.card_image_le
      omega
    have hbij : Function.Bijective (fun x : { c : M.D // c ∈ C } => M.src x.1) := by
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨?_, ?_⟩
      · intro v
        rcases hC v with ⟨c, hc, hsrc⟩
        exact ⟨⟨c, hc⟩, hsrc⟩
      · simp [Fintype.card_coe, hcard_eq]
    have huniq : ∀ c₁ ∈ C, ∀ c₂ ∈ C, M.src c₁ = M.src c₂ → c₁ = c₂ :=
      fun c₁ hc₁ c₂ hc₂ h => congrArg Subtype.val (hbij.1 (a₁ := ⟨c₁, hc₁⟩) (a₂ := ⟨c₂, hc₂⟩) h)
    let eV : (pieceMap M C hC).V ≃ M.V := Equiv.ofBijective (fun x => M.src x.1) hbij
    refine (dartMap_isPlanar_of_iso (pieceMap M C hC) M eV (Equiv.refl M.D) ?_ ?_ ?_).mpr hP
    · intro (d : M.D)
      change M.src d = M.src (cutStart M C hC d).1
      have h1 := dartMap_src_σ_pow M (cutOffset M C hC d) (cutStart M C hC d).1
      rwa [cutStart_pow_offset M C hC d] at h1
    · intro _; rfl
    · intro (d : M.D)
      change M.σ d = if M.σ d ∈ C then (cutStart M C hC d).1 else M.σ d
      split_ifs with h
      · apply huniq _ h _ (cutStart M C hC d).2
        rw [M.src_σ]
        have h1 := dartMap_src_σ_pow M (cutOffset M C hC d) (cutStart M C hC d).1
        rwa [cutStart_pow_offset M C hC d] at h1
      · rfl
  | succ n ih =>
    intro M hP hnoIso C hC hdiff
    have hlt : Fintype.card M.V < C.card := by omega
    have hnot_inj : ¬ Set.InjOn M.src (C : Set M.D) := by
      intro hinj
      have h1 : (C.image M.src).card = C.card := Finset.card_image_of_injOn hinj
      have h2 : (C.image M.src).card ≤ Fintype.card M.V := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
      omega
    simp only [Set.InjOn, not_forall] at hnot_inj
    rcases hnot_inj with ⟨c₁, hc₁, c₂', hc₂', hsame', hne'⟩
    let r := cutLen M C hC c₁
    let c₂ := (M.σ ^ r) c₁
    have hc₂ : c₂ ∈ C := cutLen_mem M C hC c₁
    have hsameV : M.src c₁ = M.src c₂ := (dartMap_src_σ_pow M r c₁).symm
    have hne : c₁ ≠ c₂ := by
      intro heq
      rcases M.σ_trans c₁ c₂' hsame' with ⟨t, rfl⟩
      have hrpos : 0 < r := cutLen_pos M C hC c₁
      have hloop : ∀ q : ℕ, (M.σ ^ (r * q)) c₁ = c₁ := by
        intro q
        induction q with
        | zero => rfl
        | succ q ihq =>
          rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ihq]
          exact heq.symm
      have hdiv : t % r + r * (t / r) = t := by have := Nat.div_add_mod t r; omega
      have hmod : (M.σ ^ (t % r)) c₁ = (M.σ ^ t) c₁ := by
        calc (M.σ ^ (t % r)) c₁
            = (M.σ ^ (t % r)) ((M.σ ^ (r * (t / r))) c₁) := by rw [hloop]
          _ = (M.σ ^ (t % r + r * (t / r))) c₁ := by rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = (M.σ ^ t) c₁ := by rw [hdiv]
      have hrem_pos : 0 < t % r := by
        by_contra h0
        have h0' : t % r = 0 := by omega
        rw [h0'] at hmod
        exact hne' hmod
      exact cutLen_min M C hC c₁ hrem_pos (Nat.mod_lt t hrpos) (hmod.symm ▸ hc₂')
    set M' := splitOneMap M c₁ c₂ hne hsameV
    have hP' : M'.IsPlanar := splitOneMap_isPlanar M hP hnoIso c₁ c₂ hne hsameV
    have hdist_eq : splitDist M c₁ c₂ hsameV = r := by
      apply le_antisymm
      · classical
        exact Nat.find_min' (M.σ_trans c₁ c₂ hsameV) rfl
      · by_contra hlt'
        push Not at hlt'
        have hpos' := splitDist_pos M c₁ c₂ hne hsameV
        exact cutLen_min M C hC c₁ hpos' hlt' ((splitDist_spec M c₁ c₂ hsameV).symm ▸ hc₂)
    have hsrc_c1 : M'.src c₁ = Sum.inr () := by
      have h : splitInC1 M c₁ c₂ hsameV c₁ = true :=
        (splitInC1_eq_true M c₁ c₂ hsameV c₁).mpr ⟨0, splitDist_pos M c₁ c₂ hne hsameV, rfl⟩
      change (if splitInC1 M c₁ c₂ hsameV c₁ then Sum.inr () else Sum.inl (M.src c₁)) = Sum.inr ()
      rw [h]; rfl
    have hsrc_c2 : M'.src c₂ = Sum.inl (M.src c₁) := by
      have h : splitInC1 M c₁ c₂ hsameV c₂ = false := by
        cases hc : splitInC1 M c₁ c₂ hsameV c₂ with
        | false => rfl
        | true =>
          rcases (splitInC1_eq_true M c₁ c₂ hsameV c₂).mp hc with ⟨k, hk, hkc⟩
          exact absurd hkc (splitDist_min M c₁ c₂ hsameV hk)
      change (if splitInC1 M c₁ c₂ hsameV c₂ then Sum.inr () else Sum.inl (M.src c₂)) = Sum.inl (M.src c₁)
      rw [h, hsameV]; rfl
    have hC' : ∀ w : M'.V, ∃ c ∈ C, M'.src c = w := by
      intro w
      cases w with
      | inr u => cases u; exact ⟨c₁, hc₁, hsrc_c1⟩
      | inl v =>
        by_cases hv : v = M.src c₁
        · subst hv; exact ⟨c₂, hc₂, hsrc_c2⟩
        · rcases hC v with ⟨c, hc, hsrc⟩
          refine ⟨c, hc, ?_⟩
          have hnot : splitInC1 M c₁ c₂ hsameV c = false := by
            cases hcb : splitInC1 M c₁ c₂ hsameV c with
            | false => rfl
            | true =>
              rcases (splitInC1_eq_true M c₁ c₂ hsameV c).mp hcb with ⟨k, _, rfl⟩
              exact absurd (hsrc.symm.trans (dartMap_src_σ_pow M k c₁)) hv
          change (if splitInC1 M c₁ c₂ hsameV c then Sum.inr () else Sum.inl (M.src c)) = Sum.inl v
          rw [hnot, hsrc]; rfl
    have hnoIso' : ∀ w : M'.V, ∃ d : M'.D, M'.src d = w := fun w =>
      let ⟨c, _, hs⟩ := hC' w; ⟨c, hs⟩
    have hdiff' : C.card - Fintype.card M'.V = n := by
      have hcard' : Fintype.card M'.V = Fintype.card M.V + 1 := by
        change Fintype.card (M.V ⊕ Unit) = Fintype.card M.V + 1
        simp
      omega
    have hIH := ih M' hP' hnoIso' C hC' hdiff'
    set a : M.D := M.σ⁻¹ c₁
    set b : M.D := M.σ⁻¹ c₂
    let σ' : Equiv.Perm M.D := M'.σ
    have hM'_σ_not_mem : ∀ d : M.D, M.σ d ∉ C → σ' d = M.σ d := by
      intro d hnot
      have hnea : d ≠ a := fun h => hnot (by rw [h]; simpa [a] using hc₁)
      have hneb : d ≠ b := fun h => hnot (by rw [h]; simpa [b] using hc₂)
      change (M.σ * Equiv.swap a b) d = M.σ d
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb]
    have hM'_σ_mem_iff : ∀ d : M.D, σ' d ∈ C ↔ M.σ d ∈ C := by
      intro d
      change (M.σ * Equiv.swap a b) d ∈ C ↔ M.σ d ∈ C
      by_cases hda : d = a
      · rw [hda]
        have h1 : (M.σ * Equiv.swap a b) a = c₂ := by simp [Equiv.Perm.mul_apply, b]
        have h2 : M.σ a = c₁ := by simp [a]
        rw [h1, h2]
        exact ⟨fun _ => hc₁, fun _ => hc₂⟩
      · by_cases hdb : d = b
        · rw [hdb]
          have h1 : (M.σ * Equiv.swap a b) b = c₁ := by simp [Equiv.Perm.mul_apply, a]
          have h2 : M.σ b = c₂ := by simp [b]
          rw [h1, h2]
          exact ⟨fun _ => hc₂, fun _ => hc₁⟩
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hda hdb]
    have hpow_lt_gen : ∀ (c : M.D) (t : ℕ), t < cutLen M C hC c → (σ' ^ t) c = (M.σ ^ t) c := by
      intro c t ht
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [pow_succ', Equiv.Perm.mul_apply, iht (by omega)]
        have hnot : M.σ ((M.σ ^ t) c) ∉ C := by
          have h1 : M.σ ((M.σ ^ t) c) = (M.σ ^ (t + 1)) c := by rw [pow_succ', Equiv.Perm.mul_apply]
          rw [h1]
          exact cutLen_min M C hC c (Nat.succ_pos t) ht
        rw [hM'_σ_not_mem _ hnot, pow_succ', Equiv.Perm.mul_apply]
    have hcutLen_eq : ∀ c ∈ C, cutLen M' C hC' c = cutLen M C hC c := by
      intro c _
      apply le_antisymm
      · refine cutLen_le_of_pos_mem M' C hC' c (cutLen_pos M C hC c) ?_
        change (σ' ^ cutLen M C hC c) c ∈ C
        have hpos := cutLen_pos M C hC c
        have heq1 : cutLen M C hC c = (cutLen M C hC c - 1) + 1 := by omega
        rw [heq1, pow_succ', Equiv.Perm.mul_apply, hpow_lt_gen c _ (by omega), hM'_σ_mem_iff]
        have hback : M.σ ((M.σ ^ (cutLen M C hC c - 1)) c) = (M.σ ^ cutLen M C hC c) c := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', ← heq1]
        rw [hback]
        exact cutLen_mem M C hC c
      · by_contra hlt'
        push Not at hlt'
        have hpos' := cutLen_pos M' C hC' c
        have hmem' : (σ' ^ cutLen M' C hC' c) c ∈ C := cutLen_mem M' C hC' c
        rw [hpow_lt_gen c _ hlt'] at hmem'
        exact cutLen_min M C hC c hpos' hlt' hmem'
    have hcutStart_eq : ∀ d : M.D, cutStart M' C hC' d = cutStart M C hC d := by
      intro d
      set c := (cutStart M C hC d).1
      set t := cutOffset M C hC d
      have ht : t < cutLen M C hC c := cutOffset_lt_cutLen M C hC d
      have htd : (M'.σ ^ t) c = d := (hpow_lt_gen c t ht).trans (cutStart_pow_offset M C hC d)
      have ht' : t < cutLen M' C hC' c := by rw [hcutLen_eq c (cutStart M C hC d).2]; exact ht
      have hu := cutStart_offset_unique M' C hC' (cutStart M C hC d).2 ht'
      rw [htd] at hu
      exact Subtype.ext hu.1
    refine (dartMap_isPlanar_of_iso (pieceMap M C hC) (pieceMap M' C hC')
      (Equiv.refl _) (Equiv.refl _) ?_ ?_ ?_).mpr hIH
    · intro (d : M.D); exact hcutStart_eq d
    · intro _; rfl
    · intro (d : M.D)
      change cutPerm M' C hC' d = cutPerm M C hC d
      simp only [cutPerm, Equiv.coe_fn_mk]
      split_ifs with h1 h2 h3
      · exact congrArg Subtype.val (hcutStart_eq d)
      · exact absurd ((hM'_σ_mem_iff d).mp h1) h2
      · exact absurd ((hM'_σ_mem_iff d).mpr h3) h1
      · exact hM'_σ_not_mem d h3

end CutDecomposition

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4KeyEst
