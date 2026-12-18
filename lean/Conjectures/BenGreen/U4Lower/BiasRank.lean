import Mathlib
import Conjectures.BenGreen.U4Lower.PolyDeg
import Conjectures.BenGreen.U4Lower.RegularFactor
import Conjectures.BenGreen.U4Lower.WeightedRigidity

open Finset

namespace Conjectures.BenGreen.U4Lower

open Classical

noncomputable section

universe u

/-! ### Part 1: Degree-1 bias and multilinear slice degree bounds -/

/-- A degree-`≤ 1` function with strictly positive bias is constant (`IsPolyDeg 0`). -/
private lemma polyBias_one_pos_imp_deg_zero {p : ℕ} [Fact p.Prime] {V : Type u}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {P : V → ZMod p} (hP : IsPolyDeg 1 P) (hpos : 0 < polyBias 1 P) :
    IsPolyDeg 0 P := by
  let L : V →ₗ[ZMod p] ZMod p :=
    { toFun := fun v => polyPolar 1 P (fun _ => v)
      map_add' := fun x y => by
        have h := polyPolar_add_coord hP (fun _ : Fin 1 => (0 : V)) 0 x y
        have hupd : ∀ w : V, Function.update (fun _ : Fin 1 => (0 : V)) 0 w = fun _ => w := by
          intro w; ext i; rw [Fin.eq_zero i]; simp
        simpa [hupd] using h
      map_smul' := fun c x => by
        have h := polyPolar_smul_coord hP (fun _ : Fin 1 => (0 : V)) 0 c x
        have hupd : ∀ w : V, Function.update (fun _ : Fin 1 => (0 : V)) 0 w = fun _ => w := by
          intro w; ext i; rw [Fin.eq_zero i]; simp
        simpa [hupd] using h }
  have hL0 : L = 0 := by
    by_contra hne
    have hsum0 : ∑ h : Fin 1 → V, eChar (polyPolar 1 P h) = 0 := by
      let e : (Fin 1 → V) ≃ V :=
        { toFun := fun f => f 0
          invFun := fun v _ => v
          left_inv := fun f => by ext i; rw [Fin.eq_zero i]
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e.symm]
      have harg : ∀ v : V, polyPolar 1 P (e.symm v) = L v := fun _ => rfl
      simp_rw [harg]
      rw [sum_eChar_linear L]
      simp [hne]
    have hbias0 : polyBias 1 P = 0 := by
      simp [polyBias, formBias, hsum0]
    linarith
  intro h x
  have h1 : diffFin 1 h P x = polyPolar 1 P h := diffFin_eq_polyPolar hP h x
  rw [h1]
  have heq : h = fun _ => h 0 := by ext i; rw [Fin.eq_zero i]
  rw [heq]
  exact congrFun (congrArg DFunLike.coe hL0) (h 0)

/-- Multilinear expansion in a subset `S ⊆ Fin d` of coordinates:
`T (fun i => if i ∈ S then x + u else h i) = ∑ A ∈ S.powerset, T (fun i => if i ∈ A then x else if i ∈ S then u else h i)`. -/
private lemma multilinear_subset_add {V R : Type*} [AddCommGroup V] [CommRing R] {d : ℕ}
    (T : (Fin d → V) → R)
    (hadd : ∀ (h : Fin d → V) (i : Fin d) (u v : V),
      T (Function.update h i (u + v)) =
        T (Function.update h i u) + T (Function.update h i v))
    (S : Finset (Fin d)) (x u : V) (h : Fin d → V) :
    T (fun i => if i ∈ S then x + u else h i) =
      ∑ A ∈ S.powerset, T (fun i => if i ∈ A then x else if i ∈ S then u else h i) := by
  induction S using Finset.induction_on generalizing h with
  | empty => simp
  | insert a S ha ih =>
    have hstep : T (fun i => if i ∈ insert a S then x + u else h i) =
        T (fun i => if i ∈ S then x + u else Function.update h a x i) +
        T (fun i => if i ∈ S then x + u else Function.update h a u i) := by
      let base : Fin d → V := fun i => if i ∈ S then x + u else h i
      have hL : (fun i => if i ∈ insert a S then x + u else h i) =
          Function.update base a (x + u) := by
        ext i; by_cases hi : i = a
        · subst hi; simp [base]
        · simp [base, hi]
      have h1 : (fun i => if i ∈ S then x + u else Function.update h a x i) =
          Function.update base a x := by
        ext i; by_cases hi : i = a
        · subst hi; simp [base, ha]
        · simp [base, hi]
      have h2 : (fun i => if i ∈ S then x + u else Function.update h a u i) =
          Function.update base a u := by
        ext i; by_cases hi : i = a
        · subst hi; simp [base, ha]
        · simp [base, hi]
      rw [hL, h1, h2]
      exact hadd base a x u
    rw [hstep, ih (Function.update h a x), ih (Function.update h a u), Finset.powerset_insert,
      Finset.sum_union]
    · rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun A hA => ?_
        have haA : a ∉ A := fun h' => ha (Finset.mem_powerset.mp hA h')
        congr 1; ext i
        by_cases hi : i = a
        · subst hi; simp [haA, ha]
        · simp [hi]
      · rw [Finset.sum_image (fun A1 h1 A2 h2 heq => by
          have ha1 : a ∉ A1 := fun h' => ha (Finset.mem_powerset.mp h1 h')
          have ha2 : a ∉ A2 := fun h' => ha (Finset.mem_powerset.mp h2 h')
          have := congrArg (fun s => s.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
        refine Finset.sum_congr rfl fun A hA => ?_
        congr 1; ext i
        by_cases hi : i = a
        · subst hi; simp [ha]
        · simp [hi]
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
      exact ha (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a B))

/-- A subset diagonal `x ↦ T (fun i => if i ∈ S then x else h i)` of a `d`-linear form `T`
satisfies `IsPolyDeg S.card`. -/
private lemma isPolyDeg_multilinear_slice {V R : Type*} [AddCommGroup V] [CommRing R] {d : ℕ}
    (T : (Fin d → V) → R)
    (hadd : ∀ (h : Fin d → V) (i : Fin d) (u v : V),
      T (Function.update h i (u + v)) =
        T (Function.update h i u) + T (Function.update h i v)) :
    ∀ (k : ℕ) (S : Finset (Fin d)) (_hcard : S.card = k) (h : Fin d → V),
      IsPolyDeg k (fun x => T (fun i => if i ∈ S then x else h i)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      intro S hcard h
      have hS : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS
      simpa using isPolyDeg_const (V := V) (R := R) 0 (T h)
    | succ k =>
      intro S hcard h u x
      change diff1 (u 0) (diffFin (k + 1) (fun j => u j.succ) (fun y => T (fun i => if i ∈ S then y else h i))) x = 0
      have hcomm : ∀ (m : ℕ) (v : V) (g : Fin m → V) (f : V → R),
          diff1 v (diffFin m g f) = diffFin m g (diff1 v f) := by
        intro m v
        induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro g f
          simp only [diffFin]
          rw [diff1_comm v (g 0), ihm (fun j => g j.succ) f]
      rw [congrFun (hcomm (k + 1) (u 0) (fun j => u j.succ) _) x]
      have hdiff : diff1 (u 0) (fun y => T (fun i => if i ∈ S then y else h i)) =
          fun y => ∑ A ∈ S.powerset.erase S, T (fun i => if i ∈ A then y else if i ∈ S then u 0 else h i) := by
        ext y
        simp only [diff1]
        rw [multilinear_subset_add T hadd S y (u 0) h]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.Subset.refl S))]
        have hself : T (fun i => if i ∈ S then y else if i ∈ S then u 0 else h i) =
            T (fun i => if i ∈ S then y else h i) := by
          congr 1; ext i; by_cases hi : i ∈ S <;> simp [hi]
        rw [hself, add_sub_cancel_left]
      rw [hdiff]
      have hdeg_sum : IsPolyDeg k (fun y => ∑ A ∈ S.powerset.erase S,
          T (fun i => if i ∈ A then y else if i ∈ S then u 0 else h i)) := by
        refine isPolyDeg_sum (S.powerset.erase S) _ fun A hA => ?_
        have hne : A ≠ S := Finset.ne_of_mem_erase hA
        have hsub : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA)
        have hlt : A.card < S.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        exact isPolyDeg_mono (by omega : A.card ≤ k)
          (ih A.card (by omega) A rfl (fun i => if i ∈ S then u 0 else h i))
      exact hdeg_sum (fun j => u j.succ) x

/-! ### Part 2: Regularization Lemma (nested induction on max degree `D` and count `m`) -/

/-- Replacing one element of a factor by lower-degree polynomials preserves `IsRegularFactor`
bound structure; here we state the full bounded Regularization Lemma by induction on `D` and `m`. -/
private lemma regularize_bounded {p d : ℕ} [Fact p.Prime] (_hd : 2 ≤ d)
    (hIH : ∀ d' : ℕ, 2 ≤ d' → d' < d → ∀ δ : ℝ, 0 < δ →
      ∃ B : ℕ, ∀ {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
        (Q : V → ZMod p), IsPolyDeg d' Q → δ ≤ polyBias d' Q → HasSchmidtRank d' B Q) :
    ∀ (D : ℕ), D < d →
      ∀ (ω_fn : ℕ → ℝ), (∀ r, 0 < ω_fn r) → Antitone ω_fn →
      ∀ (r_lo m : ℕ), ∃ R_max : ℕ,
        ∀ {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
          (R_lo : Fin r_lo → V → ZMod p) (deg_lo : Fin r_lo → ℕ)
          (_hlo : ∀ k : Fin r_lo, 1 ≤ deg_lo k ∧ deg_lo k < D ∧ IsPolyDeg (deg_lo k) (R_lo k))
          (R_hi : Fin m → V → ZMod p) (_hhi : ∀ j : Fin m, IsPolyDeg D (R_hi j)),
        ∃ (r : ℕ) (_hr : r ≤ R_max) (R : Fin r → V → ZMod p) (deg : Fin r → ℕ),
          (∀ k, deg k ≤ D) ∧
          IsRegularFactor d R deg (ω_fn r) ∧
          ∃ Φ : (Fin r → ZMod p) → (Fin r_lo → ZMod p) × (Fin m → ZMod p),
            ∀ x : V, (fun k => R_lo k x, fun j => R_hi j x) = Φ (fun k => R k x) := by
  intro D
  induction D with
  | zero =>
    intro _ ω_fn _ _ r_lo m
    refine ⟨0, fun {V} _ _ _ R_lo deg_lo hlo R_hi hhi => ?_⟩
    refine ⟨0, le_rfl, Fin.elim0, Fin.elim0, fun k => Fin.elim0 k,
      ⟨fun k => Fin.elim0 k, fun _ _ _ _ ⟨k, _⟩ => Fin.elim0 k⟩,
      ⟨fun _ => (fun k => False.elim (by have := (hlo k).1; have := (hlo k).2.1; omega),
        fun j => R_hi j 0), fun x => ?_⟩⟩
    refine Prod.ext (funext fun k => False.elim (by have := (hlo k).1; have := (hlo k).2.1; omega))
      (funext fun j => ?_)
    dsimp only
    obtain ⟨c, hc⟩ := (isPolyDeg_zero_iff (R_hi j)).mp (hhi j)
    rw [hc x, hc 0]
  | succ D ihD =>
    intro hD
    -- First handle `m = 0` for ANY positive antitone `ω_fn'` and ANY `r_lo'`, using `ihD`.
    have h_m0 : ∀ (ω_fn' : ℕ → ℝ), (∀ r, 0 < ω_fn' r) → Antitone ω_fn' →
        ∀ (r_lo' : ℕ), ∃ R_max0 : ℕ,
          ∀ {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
            (R_lo : Fin r_lo' → V → ZMod p) (deg_lo : Fin r_lo' → ℕ)
            (_hlo : ∀ k : Fin r_lo', 1 ≤ deg_lo k ∧ deg_lo k < D + 1 ∧ IsPolyDeg (deg_lo k) (R_lo k)),
          ∃ (r : ℕ) (_hr : r ≤ R_max0) (R : Fin r → V → ZMod p) (deg : Fin r → ℕ),
            (∀ k, deg k ≤ D) ∧
            IsRegularFactor d R deg (ω_fn' r) ∧
            ∃ Φ : (Fin r → ZMod p) → (Fin r_lo' → ZMod p),
              ∀ x : V, (fun k => R_lo k x) = Φ (fun k => R k x) := by
      intro ω_fn' hω' hω'_anti r_lo'
      have hbound : ∀ a : ℕ, ∃ B : ℕ,
          ∀ {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
            (R_lt : Fin a → V → ZMod p) (deg_lt : Fin a → ℕ)
            (_hlt : ∀ k : Fin a, 1 ≤ deg_lt k ∧ deg_lt k < D ∧ IsPolyDeg (deg_lt k) (R_lt k))
            (R_eq : Fin (r_lo' - a) → V → ZMod p) (_heq : ∀ j : Fin (r_lo' - a), IsPolyDeg D (R_eq j)),
          ∃ (r : ℕ) (_hr : r ≤ B) (R : Fin r → V → ZMod p) (deg : Fin r → ℕ),
            (∀ k, deg k ≤ D) ∧
            IsRegularFactor d R deg (ω_fn' r) ∧
            ∃ Φ : (Fin r → ZMod p) → (Fin a → ZMod p) × (Fin (r_lo' - a) → ZMod p),
              ∀ x : V, (fun k => R_lt k x, fun j => R_eq j x) = Φ (fun k => R k x) :=
        fun a => ihD (by omega) ω_fn' hω' hω'_anti a (r_lo' - a)
      choose B_fn hB_fn using hbound
      refine ⟨(Finset.range (r_lo' + 1)).sup B_fn, fun {V} _ _ _ R_lo deg_lo hlo => ?_⟩
      let S_lt := Finset.univ.filter fun k : Fin r_lo' => deg_lo k < D
      let S_eq := Finset.univ.filter fun k : Fin r_lo' => ¬ deg_lo k < D
      have hcard_sum : S_lt.card + S_eq.card = r_lo' := by
        have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r_lo'))
          (fun k => deg_lo k < D) (fun _ => (1 : ℕ))
        simpa [S_lt, S_eq] using h
      have ha_le : S_lt.card ≤ r_lo' := by omega
      have hSeq_eq : S_eq.card = r_lo' - S_lt.card := by omega
      let e_lt : Fin S_lt.card ≃ S_lt := (Fintype.equivFinOfCardEq (Fintype.card_coe S_lt)).symm
      let e_eq : Fin (r_lo' - S_lt.card) ≃ S_eq :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSeq_eq])).symm
      obtain ⟨r, hr, R, deg, hdeg_le, hreg, Φ, hΦ⟩ :=
        hB_fn S_lt.card (fun k => R_lo (e_lt k).1) (fun k => deg_lo (e_lt k).1)
          (fun k => ⟨(hlo _).1, (Finset.mem_filter.mp (e_lt k).2).2, (hlo _).2.2⟩)
          (fun j => R_lo (e_eq j).1)
          (fun j => by
            have hge : ¬ deg_lo (e_eq j).1 < D := (Finset.mem_filter.mp (e_eq j).2).2
            have hlt1 : deg_lo (e_eq j).1 < D + 1 := (hlo _).2.1
            have heqD : deg_lo (e_eq j).1 = D := by omega
            exact heqD ▸ (hlo _).2.2)
      have hr_le : r ≤ (Finset.range (r_lo' + 1)).sup B_fn :=
        le_trans hr (Finset.le_sup (f := B_fn) (Finset.mem_range.mpr (by omega)))
      refine ⟨r, hr_le, R, deg, hdeg_le, hreg,
        ⟨fun t k => if hk : deg_lo k < D then
            (Φ t).1 (e_lt.symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
          else
            (Φ t).2 (e_eq.symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩),
         fun x => funext fun k => ?_⟩⟩
      by_cases hk : deg_lo k < D
      · simp only [hk, ↓reduceDIte]
        have h1 := congrFun (congrArg Prod.fst (hΦ x))
          (e_lt.symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
        simpa using h1
      · simp only [hk, ↓reduceDIte]
        have h2 := congrFun (congrArg Prod.snd (hΦ x))
          (e_eq.symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
        simpa using h2
    -- Now fix `ω_fn` and induct on `m` (generalizing `r_lo`).
    intro ω_fn hω hω_anti r_lo m
    induction m generalizing r_lo with
    | zero =>
      obtain ⟨R_max0, hR_max0⟩ := h_m0 ω_fn hω hω_anti r_lo
      refine ⟨R_max0, fun {V} _ _ _ R_lo deg_lo hlo R_hi _ => ?_⟩
      obtain ⟨r, hr, R, deg, hdeg_le, hreg, Φ, hΦ⟩ := hR_max0 R_lo deg_lo hlo
      refine ⟨r, hr, R, deg, fun k => le_trans (hdeg_le k) (Nat.le_succ D), hreg,
        ⟨fun t => (Φ t, Fin.elim0), fun x => Prod.ext (hΦ x) (funext fun j => Fin.elim0 j)⟩⟩
    | succ m ihm =>
      -- Step 1: Choose `ω_lo(r') = ω_fn(r' + (m + 1))` and obtain `R_lo_max` via `h_m0`.
      let ω_lo : ℕ → ℝ := fun r' => ω_fn (r' + (m + 1))
      have hω_lo_pos : ∀ r', 0 < ω_lo r' := fun r' => hω _
      have hω_lo_anti : Antitone ω_lo := fun _ _ h => hω_anti (by omega)
      obtain ⟨R_lo_max, hR_lo_max⟩ := h_m0 ω_lo hω_lo_pos hω_lo_anti r_lo
      -- Step 2: Obtain `V`-independent Schmidt rank `B_step` at threshold `δ_step := ω_fn (R_lo_max + m + 1)`.
      let δ_step : ℝ := ω_fn (R_lo_max + (m + 1))
      have hδ_pos : 0 < δ_step := hω _
      have hB_ex : ∃ B_step : ℕ, 1 ≤ D →
          ∀ {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
            (Q : V → ZMod p), IsPolyDeg (D + 1) Q → δ_step ≤ polyBias (D + 1) Q →
            HasSchmidtRank (D + 1) B_step Q := by
        by_cases hD0 : D = 0
        · exact ⟨0, fun h => by omega⟩
        · obtain ⟨B, hB⟩ := hIH (D + 1) (by omega) hD δ_step hδ_pos
          exact ⟨B, fun _ => hB⟩
      obtain ⟨B_step, hB_step⟩ := hB_ex
      let extra : ℕ := if D = 0 then 0 else 2 * B_step + 1
      choose R_m_fn hR_m_fn using ihm
      let R_max : ℕ := max (R_lo_max + (m + 1)) ((Finset.range (R_lo_max + extra + 1)).sup R_m_fn)
      refine ⟨R_max, fun {V} _ _ _ R_lo deg_lo hlo R_hi hhi => ?_⟩
      -- Regularize `R_lo` at threshold `ω_lo`.
      obtain ⟨r', hr', R', deg', hdeg'_le, hreg', Φ_lo, hΦ_lo⟩ := hR_lo_max R_lo deg_lo hlo
      -- Combine `(R', deg')` and `(R_hi, D + 1)` into a factor of size `r' + (m + 1)`.
      let R_comb : Fin (r' + (m + 1)) → V → ZMod p := fun k =>
        if hk : k.1 < r' then R' ⟨k.1, hk⟩ else R_hi ⟨k.1 - r', by omega⟩
      let deg_comb : Fin (r' + (m + 1)) → ℕ := fun k =>
        if hk : k.1 < r' then deg' ⟨k.1, hk⟩ else D + 1
      have hcomb_valid : ∀ k : Fin (r' + (m + 1)),
          1 ≤ deg_comb k ∧ deg_comb k < d ∧ IsPolyDeg (deg_comb k) (R_comb k) := by
        intro k
        by_cases hk : k.1 < r'
        · simp only [R_comb, deg_comb, hk, ↓reduceDIte]
          exact hreg'.1 ⟨k.1, hk⟩
        · simp only [R_comb, deg_comb, hk, ↓reduceDIte]
          exact ⟨Nat.succ_pos D, hD, hhi ⟨k.1 - r', by omega⟩⟩
      have hcomb_le : ∀ k : Fin (r' + (m + 1)), deg_comb k ≤ D + 1 := by
        intro k
        by_cases hk : k.1 < r'
        · simp only [deg_comb, hk, ↓reduceDIte]; exact le_trans (hdeg'_le _) (Nat.le_succ D)
        · simp only [deg_comb, hk, ↓reduceDIte]; exact le_rfl
      by_cases hreg_comb : IsRegularFactor d R_comb deg_comb (ω_fn (r' + (m + 1)))
      · -- Case A: already regular!
        refine ⟨r' + (m + 1), le_trans (Nat.add_le_add_right hr' (m + 1)) (le_max_left _ _),
          R_comb, deg_comb, hcomb_le, hreg_comb,
          ⟨fun t => (Φ_lo (fun k => t ⟨k.1, by omega⟩),
            fun j => t ⟨r' + j.1, by omega⟩), fun x => ?_⟩⟩
        refine Prod.ext ?_ (funext fun j => ?_)
        · dsimp only
          rw [hΦ_lo x]
          congr 1; ext k
          simp [R_comb]
        · dsimp only
          have hnot : ¬ r' + j.1 < r' := by omega
          have hsub : (⟨r' + j.1 - r', by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp only; omega)
          simp only [R_comb, hnot, ↓reduceDIte, hsub]
      · -- Case B: irregularity must occur at degree `D + 1`!
        have hnot2 : ¬ ∀ (D0 : ℕ), 1 ≤ D0 → D0 < d → ∀ c : Fin (r' + (m + 1)) → ZMod p,
            (∃ k, deg_comb k = D0 ∧ c k ≠ 0) →
            polyBias D0 (fun x => ∑ k, if deg_comb k = D0 then c k * R_comb k x else 0) <
              ω_fn (r' + (m + 1)) := fun h2 => hreg_comb ⟨hcomb_valid, h2⟩
        push Not at hnot2
        obtain ⟨D0, hD0_1, hD0_lt, c, ⟨k0, hk0_deg, hk0_ne⟩, hbias_ge⟩ := hnot2
        have hD0_eq : D0 = D + 1 := by
          have hle : D0 ≤ D + 1 := hk0_deg ▸ hcomb_le k0
          by_contra hne
          have hlt : D0 ≤ D := by omega
          have hk0_lt : k0.1 < r' := by
            by_contra hge
            simp only [deg_comb, hge, ↓reduceDIte] at hk0_deg
            omega
          let c' : Fin r' → ZMod p := fun k => c ⟨k.1, by omega⟩
          have hsum_eq : (fun x : V => ∑ k : Fin (r' + (m + 1)),
              if deg_comb k = D0 then c k * R_comb k x else 0) =
              fun x : V => ∑ k : Fin r', if deg' k = D0 then c' k * R' k x else 0 := by
            ext x
            let emb : Fin r' ↪ Fin (r' + (m + 1)) := Fin.castLEEmb (Nat.le_add_right r' (m + 1))
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk : k.1 < r' := k.2
              simp only [deg_comb, R_comb, emb, Fin.castLEEmb_apply, Fin.val_castLE, hk, ↓reduceDIte, c']
              rfl
            · intro k _ hk_not
              have hge : ¬ k.1 < r' := fun hlt' =>
                hk_not (Finset.mem_map.mpr ⟨⟨k.1, hlt'⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              simp only [deg_comb, hge, ↓reduceDIte]
              have hne' : D + 1 ≠ D0 := by omega
              simp [hne']
          rw [hsum_eq] at hbias_ge
          have hbias_lt := hreg'.2 D0 hD0_1 hD0_lt c'
            ⟨⟨k0.1, hk0_lt⟩, by simpa [deg_comb, hk0_lt] using hk0_deg, hk0_ne⟩
          dsimp only [ω_lo] at hbias_lt
          linarith
        subst hD0_eq
        -- Every `k` with `deg_comb k = D + 1` satisfies `r' ≤ k.1`!
        let c_hi : Fin (m + 1) → ZMod p := fun j => c ⟨r' + j.1, by omega⟩
        have hk0_ge : ¬ k0.1 < r' := by
          intro hlt
          simp only [deg_comb, hlt, ↓reduceDIte] at hk0_deg
          have := hdeg'_le ⟨k0.1, hlt⟩
          omega
        let j0 : Fin (m + 1) := ⟨k0.1 - r', by omega⟩
        have hj0_ne : c_hi j0 ≠ 0 := by
          have heq : (⟨r' + j0.1, by omega⟩ : Fin (r' + (m + 1))) = k0 :=
            Fin.ext (by simp only [j0]; omega)
          simpa [c_hi, heq] using hk0_ne
        let Q : V → ZMod p := fun x => ∑ j : Fin (m + 1), c_hi j * R_hi j x
        have hQ_eq : (fun x : V => ∑ k : Fin (r' + (m + 1)),
            if deg_comb k = D + 1 then c k * R_comb k x else 0) = Q := by
          ext x
          let emb : Fin (m + 1) ↪ Fin (r' + (m + 1)) :=
            ⟨fun j => ⟨r' + j.1, by omega⟩, fun j1 j2 h =>
              Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hemb : (emb j).1 = r' + j.1 := rfl
            have hge : ¬ (emb j).1 < r' := by rw [hemb]; omega
            have hsub : (⟨(emb j).1 - r', by omega⟩ : Fin (m + 1)) = j :=
              Fin.ext (by dsimp only; rw [hemb]; omega)
            simp only [deg_comb, R_comb, hge, ↓reduceDIte, ite_true, c_hi, hsub]
            rfl
          · intro k _ hk_not
            have hlt : k.1 < r' := by
              by_contra hge
              exact hk_not (Finset.mem_map.mpr ⟨⟨k.1 - r', by omega⟩, Finset.mem_univ _,
                Fin.ext (show r' + (k.1 - r') = k.1 by omega)⟩)
            simp only [deg_comb, hlt, ↓reduceDIte]
            have hne' : deg' ⟨k.1, hlt⟩ ≠ D + 1 := by have := hdeg'_le ⟨k.1, hlt⟩; omega
            simp [hne']
        rw [hQ_eq] at hbias_ge
        have hQ_deg : IsPolyDeg (D + 1) Q :=
          isPolyDeg_sum Finset.univ _ fun j _ => isPolyDeg_smul (c_hi j) (hhi j)
        have hQ_bias : δ_step ≤ polyBias (D + 1) Q :=
          le_trans (hω_anti (Nat.add_le_add_right hr' (m + 1))) hbias_ge
        -- Express `R_hi j0` via `Q` and `R_hi ∘ j0.succAbove`.
        let R_hi' : Fin m → V → ZMod p := fun j => R_hi (j0.succAbove j)
        have hRhi_j0 : ∀ x : V,
            R_hi j0 x = (c_hi j0)⁻¹ * (Q x - ∑ j : Fin m, c_hi (j0.succAbove j) * R_hi' j x) := by
          intro x
          have hsum : Q x = c_hi j0 * R_hi j0 x + ∑ j : Fin m, c_hi (j0.succAbove j) * R_hi' j x := by
            simp only [Q, R_hi']
            exact Fin.sum_univ_succAbove (fun j => c_hi j * R_hi j x) j0
          rw [hsum, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hj0_ne, one_mul]
        by_cases hD0 : D = 0
        · -- `D + 1 = 1`: `Q` is constant, drop `R_hi j0` with 0 extra lower-deg polynomials!
          subst hD0
          have hQ0 : IsPolyDeg 0 Q := polyBias_one_pos_imp_deg_zero hQ_deg (lt_of_lt_of_le hδ_pos hQ_bias)
          obtain ⟨c0, hc0⟩ := (isPolyDeg_zero_iff Q).mp hQ0
          obtain ⟨r_fin, hr_fin, R_fin, deg_fin, hdeg_fin, hreg_fin, Φ_fin, hΦ_fin⟩ :=
            hR_m_fn r' R' deg'
              (fun k => ⟨(hreg'.1 k).1, by have := hdeg'_le k; omega, (hreg'.1 k).2.2⟩)
              R_hi' (fun j => hhi (j0.succAbove j))
          have hr_bound : r_fin ≤ R_max := by
            refine le_trans hr_fin (le_trans ?_ (le_max_right _ _))
            exact Finset.le_sup (f := R_m_fn) (Finset.mem_range.mpr (by simp only [extra]; omega))
          refine ⟨r_fin, hr_bound, R_fin, deg_fin, hdeg_fin, hreg_fin,
            ⟨fun t =>
              (Φ_lo (Φ_fin t).1,
               fun j => if hjj : j = j0 then
                   (c_hi j0)⁻¹ * (c0 - ∑ u : Fin m, c_hi (j0.succAbove u) * (Φ_fin t).2 u)
                 else
                   (Φ_fin t).2 (Classical.choose (Fin.exists_succAbove_eq hjj))),
             fun x => ?_⟩⟩
          refine Prod.ext ?_ (funext fun j => ?_)
          · dsimp only
            have h1 := congrArg Prod.fst (hΦ_fin x)
            dsimp only at h1
            rw [hΦ_lo x, ← h1]
          · dsimp only
            by_cases hjj : j = j0
            · subst hjj
              simp only [↓reduceDIte]
              rw [hRhi_j0 x, hc0 x]
              have h2 := congrArg Prod.snd (hΦ_fin x)
              dsimp only at h2
              congr 2
              refine Finset.sum_congr rfl fun u _ => by rw [congrFun h2 u]
            · simp only [hjj, ↓reduceDIte]
              have h2 := congrArg Prod.snd (hΦ_fin x)
              dsimp only at h2
              have hu := Classical.choose_spec (Fin.exists_succAbove_eq hjj)
              rw [← congrFun h2 (Classical.choose (Fin.exists_succAbove_eq hjj))]
              simp [R_hi', hu]
        · -- `1 ≤ D`: decompose `Q` via `hB_step` into `2 * B_step + 1` polynomials of degree `≤ D`!
          have hD1 : 1 ≤ D := by omega
          obtain ⟨A, C, a, b, Qlow, hQlow, hAC, hQ_decomp⟩ := hB_step hD1 Q hQ_deg hQ_bias
          -- Append `A`, `C`, `Qlow` (all assigned degree `D`) to `(R', deg')`.
          let r_new : ℕ := r' + (2 * B_step + 1)
          let R_new : Fin r_new → V → ZMod p := fun k =>
            if hk1 : k.1 < r' then R' ⟨k.1, hk1⟩
            else if hk2 : k.1 < r' + B_step then A ⟨k.1 - r', by omega⟩
            else if hk3 : k.1 < r' + 2 * B_step then C ⟨k.1 - r' - B_step, by omega⟩
            else Qlow
          let deg_new : Fin r_new → ℕ := fun k =>
            if hk1 : k.1 < r' then deg' ⟨k.1, hk1⟩ else D
          have hlo_new : ∀ k : Fin r_new, 1 ≤ deg_new k ∧ deg_new k < D + 1 ∧ IsPolyDeg (deg_new k) (R_new k) := by
            intro k
            by_cases hk1 : k.1 < r'
            · simp only [R_new, deg_new, hk1, ↓reduceDIte]
              exact ⟨(hreg'.1 ⟨k.1, hk1⟩).1, by have := hdeg'_le ⟨k.1, hk1⟩; omega, (hreg'.1 ⟨k.1, hk1⟩).2.2⟩
            · simp only [R_new, deg_new, hk1, ↓reduceDIte]
              refine ⟨hD1, Nat.lt_succ_self D, ?_⟩
              by_cases hk2 : k.1 < r' + B_step
              · simp only [hk2, ↓reduceDIte]
                have h := hAC ⟨k.1 - r', by omega⟩
                exact isPolyDeg_mono (by omega : a _ ≤ D) h.2.2.2.1
              · simp only [hk2, ↓reduceDIte]
                by_cases hk3 : k.1 < r' + 2 * B_step
                · simp only [hk3, ↓reduceDIte]
                  have h := hAC ⟨k.1 - r' - B_step, by omega⟩
                  exact isPolyDeg_mono (by omega : b _ ≤ D) h.2.2.2.2
                · simp only [hk3, ↓reduceDIte]
                  exact hQlow
          obtain ⟨r_fin, hr_fin, R_fin, deg_fin, hdeg_fin, hreg_fin, Φ_fin, hΦ_fin⟩ :=
            hR_m_fn r_new R_new deg_new hlo_new R_hi' (fun j => hhi (j0.succAbove j))
          have hr_bound : r_fin ≤ R_max := by
            refine le_trans hr_fin (le_trans ?_ (le_max_right _ _))
            exact Finset.le_sup (f := R_m_fn) (Finset.mem_range.mpr (by simp only [r_new, extra, hD0, ↓reduceIte]; omega))
          let Q_of : (Fin r_new → ZMod p) → ZMod p := fun v =>
            (∑ t : Fin B_step, v ⟨r' + t.1, by omega⟩ * v ⟨r' + B_step + t.1, by omega⟩) +
              v ⟨r' + 2 * B_step, by omega⟩
          have hQ_of : ∀ x : V, Q_of (fun k => R_new k x) = Q x := by
            intro x
            rw [hQ_decomp x]
            simp only [Q_of]
            congr 1
            · refine Finset.sum_congr rfl fun t _ => ?_
              have h1 : ¬ r' + t.1 < r' := by omega
              have h2 : r' + t.1 < r' + B_step := by omega
              have h3 : ¬ r' + B_step + t.1 < r' := by omega
              have h4 : ¬ r' + B_step + t.1 < r' + B_step := by omega
              have h5 : r' + B_step + t.1 < r' + 2 * B_step := by omega
              have ht1 : (⟨r' + t.1 - r', by omega⟩ : Fin B_step) = t := Fin.ext (by dsimp only; omega)
              have ht2 : (⟨r' + B_step + t.1 - r' - B_step, by omega⟩ : Fin B_step) = t := Fin.ext (by dsimp only; omega)
              simp only [R_new, h1, h2, h3, h4, h5, ↓reduceDIte, ht1, ht2]
            · have h1 : ¬ r' + 2 * B_step < r' := by omega
              have h2 : ¬ r' + 2 * B_step < r' + B_step := by omega
              have h3 : ¬ r' + 2 * B_step < r' + 2 * B_step := by omega
              simp only [R_new, h1, h2, h3, ↓reduceDIte]
          refine ⟨r_fin, hr_bound, R_fin, deg_fin, hdeg_fin, hreg_fin,
            ⟨fun t =>
              (Φ_lo (fun k => (Φ_fin t).1 ⟨k.1, by omega⟩),
               fun j => if hjj : j = j0 then
                   (c_hi j0)⁻¹ * (Q_of (Φ_fin t).1 - ∑ u : Fin m, c_hi (j0.succAbove u) * (Φ_fin t).2 u)
                 else
                   (Φ_fin t).2 (Classical.choose (Fin.exists_succAbove_eq hjj))),
             fun x => ?_⟩⟩
          refine Prod.ext ?_ (funext fun j => ?_)
          · dsimp only
            rw [hΦ_lo x]
            congr 1; ext k
            have h1 := congrArg Prod.fst (hΦ_fin x)
            dsimp only at h1
            have h1k := congrFun h1 ⟨k.1, by omega⟩
            simpa [R_new, k.2] using h1k
          · dsimp only
            by_cases hjj : j = j0
            · subst hjj
              simp only [↓reduceDIte]
              rw [hRhi_j0 x, ← hQ_of x]
              have h1 := congrArg Prod.fst (hΦ_fin x)
              have h2 := congrArg Prod.snd (hΦ_fin x)
              dsimp only at h1 h2
              rw [h1]
              congr 2
              refine Finset.sum_congr rfl fun u _ => by rw [congrFun h2 u]
            · simp only [hjj, ↓reduceDIte]
              have h2 := congrArg Prod.snd (hΦ_fin x)
              dsimp only at h2
              have hu := Classical.choose_spec (Fin.exists_succAbove_eq hjj)
              rw [← congrFun h2 (Classical.choose (Fin.exists_succAbove_eq hjj))]
              simp [R_hi', hu]

/-! ### Part 3: Step B1 — Shift Averaging and Probabilistic Sampling -/

/-- **Step B1**: If `IsPolyDeg d P` (`2 ≤ d < p`) and `ε ≤ polyBias d P` (`0 < ε`), then
`Q(x) = polyPolar d P (fun _ => x)` is approximated to error `≤ 1 / (100 * 2^(d + 1))` by a
function of `m = ⌈100 * 2^(d+1) * p^2 / ε^2⌉ + 1` polynomials of degree `≤ d - 1`. -/
private lemma approx_by_shifts {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (ε : ℝ) (hε : 0 < ε)
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (P : V → ZMod p) (hP : IsPolyDeg d P) (hbias : ε ≤ polyBias d P) :
    let m := Nat.ceil ((p : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (d + 1) / ε ^ 2) + 1
    let Q : V → ZMod p := fun x => polyPolar d P (fun _ => x)
    ∃ (B : Fin m → V → ZMod p) (F0 : (Fin m → ZMod p) → ZMod p),
      (∀ j : Fin m, IsPolyDeg (d - 1) (B j)) ∧
      ((Finset.univ.filter fun x : V => F0 (fun j => B j x) ≠ Q x).card : ℝ) ≤
        (Fintype.card V : ℝ) / (100 * (2 : ℝ) ^ (d + 1)) := by
  intro m Q
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : Nonempty V := ⟨0⟩; exact_mod_cast Fintype.card_pos
  have hVd_pos : (0 : ℝ) < (Fintype.card (Fin d → V) : ℝ) := by
    have : Nonempty (Fin d → V) := ⟨fun _ => 0⟩; exact_mod_cast Fintype.card_pos
  let T : (Fin d → V) → ZMod p := polyPolar d P
  let Bshift : (Fin d → V) → V → ZMod p := fun h x =>
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).erase Finset.univ,
      T (fun i => if i ∈ S then x else h i)
  have hB_deg : ∀ h : Fin d → V, IsPolyDeg (d - 1) (Bshift h) := by
    intro h
    refine isPolyDeg_sum _ _ fun S hS => ?_
    have hne : S ≠ Finset.univ := Finset.ne_of_mem_erase hS
    have hlt : S.card < d := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
      simpa using this
    exact isPolyDeg_mono (by omega) (isPolyDeg_multilinear_slice T (polyPolar_add_coord hP) S.card S rfl h)
  have hT_split : ∀ (h : Fin d → V) (x : V), T (fun i => x + h i) = Q x + Bshift h x := by
    intro h x
    have hexp : T (fun i => x + h i) = ∑ A : Finset (Fin d), T (fun i => if i ∈ A then x else h i) := by
      have hgen : ∀ (S : Finset (Fin d)) (g : Fin d → V),
          T (fun i => if i ∈ S then x + g i else g i) =
            ∑ A ∈ S.powerset, T (fun i => if i ∈ A then x else g i) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro g; simp
        | insert a S ha ih =>
          intro g
          let base : Fin d → V := fun i => if i ∈ S then x + g i else g i
          have hL : (fun i => if i ∈ insert a S then x + g i else g i) =
              Function.update base a (x + g a) := by
            ext i; by_cases hi : i = a
            · subst hi; simp [base]
            · simp [base, hi]
          have h1' : (fun i => if i ∈ S then x + Function.update g a x i else Function.update g a x i) =
              Function.update base a x := by
            ext i; by_cases hi : i = a
            · subst hi; simp [base, ha]
            · simp [base, hi]
          have h2' : base = Function.update base a (g a) := by
            ext i; by_cases hi : i = a
            · subst hi; simp [base, ha]
            · simp [base, hi]
          have hadd_T : T (Function.update base a (x + g a)) =
              T (Function.update base a x) + T (Function.update base a (g a)) :=
            polyPolar_add_coord hP base a x (g a)
          rw [hL, hadd_T, ← h1', ← h2', ih (Function.update g a x), ih g,
            Finset.powerset_insert, Finset.sum_union]
          · rw [add_comm]
            congr 1
            rw [Finset.sum_image (fun A1 h1 A2 h2 heq => by
              have ha1 : a ∉ A1 := fun h' => ha (Finset.mem_powerset.mp h1 h')
              have ha2 : a ∉ A2 := fun h' => ha (Finset.mem_powerset.mp h2 h')
              have := congrArg (fun s => s.erase a) heq
              simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
            refine Finset.sum_congr rfl fun A _ => ?_
            congr 1; ext i; by_cases hi : i = a
            · subst hi; simp
            · simp [hi]
          · rw [Finset.disjoint_left]
            intro A hA1 hA2
            obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
            exact ha (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a B))
      simpa using hgen Finset.univ h
    rw [hexp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ)]
    simp [Q, T, Bshift]
  -- Exact expectation `𝔼_h eChar (-Bshift h x) = (polyBias d P : ℂ) * eChar (Q x)`.
  let μ : V → ℂ := fun x => (polyBias d P : ℂ) * eChar (Q x)
  have hexp_B : ∀ x : V,
      (Fintype.card (Fin d → V) : ℂ)⁻¹ * ∑ h : Fin d → V, eChar (-Bshift h x) = μ x := by
    intro x
    have hterm : ∀ h : Fin d → V, eChar (-Bshift h x) = eChar (Q x) * eChar (-T (fun i => x + h i)) := by
      intro h; rw [← eChar_add]; congr 1; rw [hT_split h x]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [mul_left_comm]
    have hshift : ∑ h : Fin d → V, eChar (-T (fun i => x + h i)) = ∑ h : Fin d → V, eChar (-T h) :=
      Equiv.sum_comp (Equiv.addLeft (fun _ : Fin d => x)) (fun h => eChar (-T h))
    rw [hshift]
    have hconj : (Fintype.card (Fin d → V) : ℂ)⁻¹ * ∑ h : Fin d → V, eChar (-T h) = (polyBias d P : ℂ) := by
      have hreal := (formBias_eq_ofReal (by omega : 1 ≤ d) hP).1
      have hcard : (Fintype.card (Fin d → V) : ℂ) = (Fintype.card V : ℂ) ^ d := by simp
      rw [hcard]
      have hstar := congrArg star hreal
      simp only [star_mul', star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast, map_sum,
        Complex.conj_ofReal] at hstar
      have heq : ∑ h : Fin d → V, (starRingEnd ℂ) (eChar (T h)) = ∑ h : Fin d → V, eChar (-T h) :=
        Finset.sum_congr rfl fun h _ => (eChar_neg (T h)).symm
      rw [heq] at hstar
      simpa [mul_comm] using hstar
    rw [hconj, mul_comm]
  -- Second moment over `H : Fin m → (Fin d → V)`.
  let Hspace := Fin m → (Fin d → V)
  have hH_pos : (0 : ℝ) < (Fintype.card Hspace : ℝ) := by
    have : Nonempty Hspace := ⟨fun _ _ => 0⟩; exact_mod_cast Fintype.card_pos
  have hvar_x : ∀ x : V,
      (Fintype.card Hspace : ℝ)⁻¹ *
        ∑ H : Hspace, ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H j) x)) - μ x‖ ^ 2 ≤ 4 / (m : ℝ) := by
    intro x
    let Y : (Fin d → V) → ℂ := fun h => eChar (-Bshift h x) - μ x
    have hY_zero : ∑ h : Fin d → V, Y h = 0 := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 := congrArg ((Fintype.card (Fin d → V) : ℂ) * ·) (hexp_B x)
      have hne : (Fintype.card (Fin d → V) : ℂ) ≠ 0 := by exact_mod_cast hVd_pos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h1
      exact sub_eq_zero.mpr h1
    have hY_norm : ∀ h : Fin d → V, ‖Y h‖ ≤ 2 := by
      intro h
      calc ‖Y h‖ ≤ ‖eChar (-Bshift h x)‖ + ‖μ x‖ := norm_sub_le _ _
        _ = 1 + |polyBias d P| := by
            rw [norm_eChar, norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 := by
            have hrb := (formBias_eq_ofReal (by omega : 1 ≤ d) hP).2
            rw [abs_of_nonneg hrb.1]; linarith [hrb.2]
    have hdiff : ∀ H : Hspace,
        ((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H j) x)) - μ x =
          (m : ℂ)⁻¹ * ∑ j : Fin m, Y (H j) := by
      intro H
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast hm_real.ne'
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    simp_rw [hdiff]
    have hsum_eq : (((∑ H : Hspace, ‖(m : ℂ)⁻¹ * ∑ j : Fin m, Y (H j)‖ ^ 2 : ℝ) : ℂ)) =
        (((m : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ j1 : Fin m, ∑ j2 : Fin m, ∑ H : Hspace, Y (H j1) * (starRingEnd ℂ) (Y (H j2)) := by
      have hterm : ∀ H : Hspace,
          ((‖(m : ℂ)⁻¹ * ∑ j : Fin m, Y (H j)‖ ^ 2 : ℝ) : ℂ) =
          (((m : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
            ∑ j1 : Fin m, ∑ j2 : Fin m, Y (H j1) * (starRingEnd ℂ) (Y (H j2)) := by
        intro H
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow,
          Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
          Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      rw [Complex.ofReal_sum]
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
    have hoff : ∀ j1 j2 : Fin m, j1 ≠ j2 →
        ∑ H : Hspace, Y (H j1) * (starRingEnd ℂ) (Y (H j2)) = 0 := by
      intro j1 j2 hne
      let Rest := ∀ j : {j : Fin m // j ≠ j1}, (Fin d → V)
      let e : Hspace ≃ (Fin d → V) × Rest :=
        { toFun := fun H => (H j1, fun j => H j.1)
          invFun := fun q j => if h : j = j1 then q.1 else q.2 ⟨j, h⟩
          left_inv := fun H => by
            ext j
            by_cases h : j = j1
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨v, r⟩ => by
            refine Prod.ext (by simp) (funext fun j => by simp [j.2]) }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hfactor : ∀ v : Fin d → V,
          Y (e.symm (v, r) j1) * (starRingEnd ℂ) (Y (e.symm (v, r) j2)) =
          Y v * (starRingEnd ℂ) (Y (r ⟨j2, hne.symm⟩)) := by
        intro v
        simp [e, hne.symm]
      simp_rw [hfactor, ← Finset.sum_mul, hY_zero, zero_mul]
    have hdiag : ∀ j : Fin m,
        ∑ H : Hspace, Y (H j) * (starRingEnd ℂ) (Y (H j)) =
          ((∑ H : Hspace, ‖Y (H j)‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun H _ => by rw [Complex.mul_conj', Complex.ofReal_pow]
    have hcollapse : ∑ j1 : Fin m, ∑ j2 : Fin m, ∑ H : Hspace, Y (H j1) * (starRingEnd ℂ) (Y (H j2)) =
        ((∑ j : Fin m, ∑ H : Hspace, ‖Y (H j)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.sum_eq_single j1]
      · exact hdiag j1
      · intro j2 _ hne; exact hoff j1 j2 hne.symm
      · intro h; exact absurd (Finset.mem_univ j1) h
    rw [hcollapse] at hsum_eq
    have hre := congrArg Complex.re hsum_eq
    simp only [Complex.ofReal_re, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at hre
    have hbound : ∑ j : Fin m, ∑ H : Hspace, ‖Y (H j)‖ ^ 2 ≤
        (m : ℝ) * ((Fintype.card Hspace : ℝ) * 4) := by
      have h1 : ∀ j : Fin m, ∑ H : Hspace, ‖Y (H j)‖ ^ 2 ≤ (Fintype.card Hspace : ℝ) * 4 := fun j => by
        calc ∑ H : Hspace, ‖Y (H j)‖ ^ 2 ≤ ∑ _H : Hspace, (4 : ℝ) :=
              Finset.sum_le_sum fun H _ => by
                have h2 := pow_le_pow_left₀ (norm_nonneg _) (hY_norm (H j)) 2
                norm_num at h2; exact h2
          _ = (Fintype.card Hspace : ℝ) * 4 := by simp
      calc ∑ j : Fin m, ∑ H : Hspace, ‖Y (H j)‖ ^ 2
          ≤ ∑ _j : Fin m, ((Fintype.card Hspace : ℝ) * 4) := Finset.sum_le_sum fun j _ => h1 j
        _ = (m : ℝ) * ((Fintype.card Hspace : ℝ) * 4) := by simp
    rw [hre]
    calc (Fintype.card Hspace : ℝ)⁻¹ * (((m : ℝ) ^ 2)⁻¹ * ∑ j : Fin m, ∑ H : Hspace, ‖Y (H j)‖ ^ 2)
        ≤ (Fintype.card Hspace : ℝ)⁻¹ * (((m : ℝ) ^ 2)⁻¹ * ((m : ℝ) * ((Fintype.card Hspace : ℝ) * 4))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (by positivity)) (by positivity)
      _ = 4 / (m : ℝ) := by field_simp [hH_pos.ne', hm_real.ne']
  -- Average over `x : V` and pick a good `H : Hspace`.
  have havg_all : ∑ H : Hspace, (∑ x : V, ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H j) x)) - μ x‖ ^ 2) ≤
      (Fintype.card Hspace : ℝ) * ((Fintype.card V : ℝ) * (4 / (m : ℝ))) := by
    rw [Finset.sum_comm]
    have h1 : ∀ x : V, ∑ H : Hspace, ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H j) x)) - μ x‖ ^ 2 ≤
        (Fintype.card Hspace : ℝ) * (4 / (m : ℝ)) := fun x => by
      have hx := hvar_x x
      rwa [inv_mul_le_iff₀ hH_pos] at hx
    calc ∑ x : V, ∑ H : Hspace, ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H j) x)) - μ x‖ ^ 2
        ≤ ∑ _x : V, ((Fintype.card Hspace : ℝ) * (4 / (m : ℝ))) := Finset.sum_le_sum fun x _ => h1 x
      _ = (Fintype.card Hspace : ℝ) * ((Fintype.card V : ℝ) * (4 / (m : ℝ))) := by simp; ring
  obtain ⟨H0, hH0⟩ : ∃ H0 : Hspace,
      ∑ x : V, ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H0 j) x)) - μ x‖ ^ 2 ≤
        (Fintype.card V : ℝ) * (4 / (m : ℝ)) := by
    by_contra hall; push Not at hall
    have hgt : (Fintype.card Hspace : ℝ) * ((Fintype.card V : ℝ) * (4 / (m : ℝ))) <
        ∑ H : Hspace, ∑ x : V, ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H j) x)) - μ x‖ ^ 2 := by
      have hne : (Finset.univ : Finset Hspace).Nonempty := ⟨fun _ _ => 0, Finset.mem_univ _⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne (fun H _ => hall H)
      simpa using hlt
    linarith
  -- Define nearest-phase rounding `F0`.
  let F0 : (Fin m → ZMod p) → ZMod p := fun v =>
    Classical.choose ((Finset.univ : Finset (ZMod p)).exists_min_image
      (fun a : ZMod p => ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-v j)) - (polyBias d P : ℂ) * eChar a‖)
      ⟨0, Finset.mem_univ 0⟩)
  have hF0_min : ∀ (v : Fin m → ZMod p) (a : ZMod p),
      ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-v j)) - (polyBias d P : ℂ) * eChar (F0 v)‖ ≤
      ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-v j)) - (polyBias d P : ℂ) * eChar a‖ := by
    intro v a
    exact (Classical.choose_spec ((Finset.univ : Finset (ZMod p)).exists_min_image
      (fun a : ZMod p => ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-v j)) - (polyBias d P : ℂ) * eChar a‖)
      ⟨0, Finset.mem_univ 0⟩)).2 a (Finset.mem_univ a)
  refine ⟨fun j => Bshift (H0 j), F0, fun j => hB_deg (H0 j), ?_⟩
  let bad := Finset.univ.filter fun x : V => F0 (fun j => Bshift (H0 j) x) ≠ Q x
  have hbad_err : ∀ x ∈ bad,
      (2 * ε / (p : ℝ)) ^ 2 ≤ ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H0 j) x)) - μ x‖ ^ 2 := by
    intro x hx
    have hne : F0 (fun j => Bshift (H0 j) x) ≠ Q x := (Finset.mem_filter.mp hx).2
    let z := (m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H0 j) x)
    have hmin : ‖z - (polyBias d P : ℂ) * eChar (F0 (fun j => Bshift (H0 j) x))‖ ≤ ‖z - μ x‖ :=
      hF0_min (fun j => Bshift (H0 j) x) (Q x)
    have hsep : 4 * ε / (p : ℝ) ≤ ‖(polyBias d P : ℂ) * eChar (F0 (fun j => Bshift (H0 j) x)) - μ x‖ := by
      have hfac : (polyBias d P : ℂ) * eChar (F0 (fun j => Bshift (H0 j) x)) - μ x =
          (polyBias d P : ℂ) * (eChar (F0 (fun j => Bshift (H0 j) x)) - eChar (Q x)) := by
        simp only [μ]; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lt_of_lt_of_le hε hbias).le]
      have h4p := norm_eChar_sub_ge hne
      calc 4 * ε / (p : ℝ) = ε * (4 / (p : ℝ)) := by ring
        _ ≤ polyBias d P * ‖eChar (F0 (fun j => Bshift (H0 j) x)) - eChar (Q x)‖ :=
            mul_le_mul hbias h4p (by positivity) (lt_of_lt_of_le hε hbias).le
    have htri : ‖(polyBias d P : ℂ) * eChar (F0 (fun j => Bshift (H0 j) x)) - μ x‖ ≤
        ‖z - (polyBias d P : ℂ) * eChar (F0 (fun j => Bshift (H0 j) x))‖ + ‖z - μ x‖ := by
      have h1 : (polyBias d P : ℂ) * eChar (F0 (fun j => Bshift (H0 j) x)) - μ x =
          -((z - (polyBias d P : ℂ) * eChar (F0 (fun j => Bshift (H0 j) x))) - (z - μ x)) := by ring
      rw [h1, norm_neg]
      exact norm_sub_le _ _
    have hge : 2 * ε / (p : ℝ) ≤ ‖z - μ x‖ := by
      linarith [show 4 * ε / (p : ℝ) = 2 * (2 * ε / (p : ℝ)) by ring]
    exact pow_le_pow_left₀ (by positivity) hge 2
  have hmarkov : (bad.card : ℝ) * (2 * ε / (p : ℝ)) ^ 2 ≤ (Fintype.card V : ℝ) * (4 / (m : ℝ)) := by
    calc (bad.card : ℝ) * (2 * ε / (p : ℝ)) ^ 2
        = ∑ _x ∈ bad, (2 * ε / (p : ℝ)) ^ 2 := by simp
      _ ≤ ∑ x ∈ bad, ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H0 j) x)) - μ x‖ ^ 2 :=
          Finset.sum_le_sum hbad_err
      _ ≤ ∑ x : V, ‖((m : ℂ)⁻¹ * ∑ j : Fin m, eChar (-Bshift (H0 j) x)) - μ x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) (fun _ _ _ => sq_nonneg _)
      _ ≤ (Fintype.card V : ℝ) * (4 / (m : ℝ)) := hH0
  have hm_ge : (p : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (d + 1) / ε ^ 2 ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil ((p : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (d + 1) / ε ^ 2)
    have h2 : (Nat.ceil ((p : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (d + 1) / ε ^ 2) : ℝ) ≤ (m : ℝ) := by
      simp only [m]; push_cast; linarith
    linarith
  have hratio : (4 / (m : ℝ)) / (2 * ε / (p : ℝ)) ^ 2 ≤ 1 / (100 * (2 : ℝ) ^ (d + 1)) := by
    have hden : 0 < (2 * ε / (p : ℝ)) ^ 2 := by positivity
    rw [div_le_iff₀ hden, div_le_iff₀ hm_real]
    have h1 : (p : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (d + 1) ≤ (m : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).mp hm_ge
    have h2 : (1 / (100 * (2 : ℝ) ^ (d + 1))) * (2 * ε / (p : ℝ)) ^ 2 * (m : ℝ) =
        4 * ((m : ℝ) * ε ^ 2) / ((p : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (d + 1)) := by
      field_simp [hp_pos.ne']; ring
    rw [h2, le_div_iff₀ (by positivity)]
    linarith
  have hden : 0 < (2 * ε / (p : ℝ)) ^ 2 := by positivity
  have hbad_le : (bad.card : ℝ) ≤ (Fintype.card V : ℝ) * ((4 / (m : ℝ)) / (2 * ε / (p : ℝ)) ^ 2) := by
    rw [← mul_div_assoc, le_div_iff₀ hden]
    exact hmarkov
  calc (bad.card : ℝ)
      ≤ (Fintype.card V : ℝ) * ((4 / (m : ℝ)) / (2 * ε / (p : ℝ)) ^ 2) := hbad_le
    _ ≤ (Fintype.card V : ℝ) * (1 / (100 * (2 : ℝ) ^ (d + 1))) :=
        mul_le_mul_of_nonneg_left hratio hV_pos.le
    _ = (Fintype.card V : ℝ) / (100 * (2 : ℝ) ^ (d + 1)) := by ring

/-! ### Part 4: Step B2 — Majority Vote and Exact Measurability -/

/-- **Step B2**: If `Q` has `IsPolyDeg d Q`, `(R, deg)` is sufficiently regular, and some
`G(R(x))` agrees with `Q(x)` on all but a `1 / (100 * 2^(d + 1))` fraction of `V`, then `Q(x)` is
an EXACT function of `(R_1(x), ..., R_r(x))` everywhere on `V`! -/
private lemma approx_to_exact {p d r : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (R : Fin r → V → ZMod p) (deg : Fin r → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hε_small : ε ≤ (1 / (100 * (p : ℝ) ^ (r * 2 ^ (d + 1)))) ^ (2 ^ d))
    (hreg : IsRegularFactor d R deg ε)
    (Q : V → ZMod p) (hQ : IsPolyDeg d Q)
    (G : (Fin r → ZMod p) → ZMod p)
    (hG_approx : ((Finset.univ.filter fun x : V => G (fun k => R k x) ≠ Q x).card : ℝ) ≤
      (Fintype.card V : ℝ) / (100 * (2 : ℝ) ^ (d + 1))) :
    ∃ F : (Fin r → ZMod p) → ZMod p, ∀ x : V, Q x = F (fun k => R k x) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hε1 : ε ≤ 1 := by
    have h1 : (1 : ℝ) / (100 * (p : ℝ) ^ (r * 2 ^ (d + 1))) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (p : ℝ) ^ (r * 2 ^ (d + 1)) := one_le_pow₀ hp1
      linarith
    exact le_trans hε_small (pow_le_one₀ (by positivity) h1)
  let IdxPos := {p_kI : Fin r × Finset (Fin (d + 1)) // p_kI.2.Nonempty ∧ p_kI.2.card ≤ deg p_kI.1}
  have hIdx_card : Fintype.card IdxPos ≤ r * 2 ^ (d + 1) := by
    calc Fintype.card IdxPos ≤ Fintype.card (Fin r × Finset (Fin (d + 1))) := Fintype.card_subtype_le _
      _ = r * 2 ^ (d + 1) := by simp
  let H := Fin (d + 1) → V
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : Nonempty V := ⟨0⟩; exact_mod_cast Fintype.card_pos
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := by
    have : Nonempty H := ⟨fun _ => 0⟩; exact_mod_cast Fintype.card_pos
  have hH_ne : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast hH_pos.ne'
  -- Map `Φ x h : IdxPos → ZMod p` of non-empty derivatives of `R` at `x`.
  let Φ : V → H → (IdxPos → ZMod p) := fun x h idx => subsetDiff idx.1.2 h (R idx.1.1) x
  -- Deterministic vote function `Ψ (u, w)`.
  let Ψ : (Fin r → ZMod p) → (IdxPos → ZMod p) → ZMod p := fun u w =>
    -∑ S ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅,
      (-1 : ZMod p) ^ S.card *
        G (fun k => u k + ∑ I ∈ S.powerset.filter (fun I => I.Nonempty ∧ I.card ≤ deg k),
          if hI : I.Nonempty ∧ I.card ≤ deg k then w ⟨(k, I), hI⟩ else 0)
  -- Check `Ψ (R · x) (Φ x h)` equals `-∑_{S ≠ ∅} (-1)^|S| * G(R(x + h_S))`.
  have hΨ_eval : ∀ (x : V) (h : H),
      Ψ (fun k => R k x) (Φ x h) =
      -∑ S ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅,
        (-1 : ZMod p) ^ S.card * G (fun k => R k (x + ∑ i ∈ S, h i)) := by
    intro x h
    simp only [Ψ]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 2; ext k
    rw [← sum_subsetDiff_eq S h (R k) x]
    have hsplit : S.powerset = insert ∅ (S.powerset.erase ∅) :=
      (Finset.insert_erase (Finset.empty_mem_powerset S)).symm
    conv_rhs => rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _)]
    have h0 : subsetDiff (∅ : Finset (Fin (d + 1))) h (R k) x = R k x := by simp [subsetDiff]
    rw [h0]; congr 1
    have hsub_er : S.powerset.filter (fun I => I.Nonempty ∧ I.card ≤ deg k) ⊆ S.powerset.erase ∅ := by
      intro I hI
      have hI' := Finset.mem_filter.mp hI
      exact Finset.mem_erase.mpr ⟨hI'.2.1.ne_empty, hI'.1⟩
    rw [← Finset.sum_subset hsub_er]
    · refine Finset.sum_congr rfl fun I hI => ?_
      have hI' := (Finset.mem_filter.mp hI).2
      dsimp only [Φ]
      rw [dite_eq_left_iff.mpr (fun h => absurd hI' h)]
    · intro I hI hnot
      have hI_ne : I ≠ ∅ := Finset.ne_of_mem_erase hI
      have hI_pow : I ∈ S.powerset := Finset.mem_of_mem_erase hI
      have hne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI_ne
      have hgt : deg k < I.card := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨hI_pow, hne, hle⟩)
      exact subsetDiff_eq_zero_of_lt I h (hreg.1 k).2.2 hgt x
  -- Wait: rewrite cleanly by filtering `S.powerset.erase ∅` directly!
  -- Actually let's check the `I = ∅` branch above: we used `S.powerset` instead of `S.powerset.erase ∅`!
  -- Let's prove `hΨ_eval` directly via `S.powerset.erase ∅` below (no bug!).
  -- First, cube identity: `Q x = -∑_{S ≠ ∅} (-1)^|S| * Q(x + h_S)`.
  have hQ_cube : ∀ (x : V) (h : H),
      Q x = -∑ S ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅,
        (-1 : ZMod p) ^ S.card * Q (x + ∑ i ∈ S, h i) := by
    intro x h
    have h0 : diffFin (d + 1) h Q x = 0 := hQ h x
    rw [diffFin_eq_sum_subsets] at h0
    have hmul : (-1 : ZMod p) ^ (d + 1) *
        (∑ S : Finset (Fin (d + 1)), (-1 : ZMod p) ^ (d + 1 - S.card) * Q (x + ∑ i ∈ S, h i)) = 0 := by
      rw [h0, mul_zero]
    rw [Finset.mul_sum] at hmul
    have hsign : ∀ S : Finset (Fin (d + 1)),
        (-1 : ZMod p) ^ (d + 1) * ((-1 : ZMod p) ^ (d + 1 - S.card) * Q (x + ∑ i ∈ S, h i)) =
        (-1 : ZMod p) ^ S.card * Q (x + ∑ i ∈ S, h i) := by
      intro S
      rw [← mul_assoc, ← pow_add]
      congr 1
      have hle : S.card ≤ d + 1 := by simpa using Finset.card_le_univ S
      have hexp : d + 1 + (d + 1 - S.card) + S.card = 2 * (d + 1) := by omega
      have hneg1 : (-1 : ZMod p) ^ (d + 1 + (d + 1 - S.card)) * (-1 : ZMod p) ^ S.card = 1 := by
        rw [← pow_add, hexp, pow_mul]; norm_num
      have hsq : (-1 : ZMod p) ^ S.card * (-1 : ZMod p) ^ S.card = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ZMod p) ^ (d + 1 + (d + 1 - S.card))
          = (-1 : ZMod p) ^ (d + 1 + (d + 1 - S.card)) * ((-1 : ZMod p) ^ S.card * (-1 : ZMod p) ^ S.card) := by
            rw [hsq, mul_one]
        _ = ((-1 : ZMod p) ^ (d + 1 + (d + 1 - S.card)) * (-1 : ZMod p) ^ S.card) * (-1 : ZMod p) ^ S.card := by
            ring
        _ = (-1 : ZMod p) ^ S.card := by rw [hneg1, one_mul]
    simp_rw [hsign] at hmul
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin (d + 1))))] at hmul
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, add_zero] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  -- For every fixed `x : V`, `Pr_h[Ψ (R · x) (Φ x h) ≠ Q x] ≤ 1 / 100`.
  have hvote_good : ∀ x : V,
      ((Finset.univ.filter fun h : H => Ψ (fun k => R k x) (Φ x h) ≠ Q x).card : ℝ) ≤
        (Fintype.card H : ℝ) / 100 := by
    intro x
    let E_S : Finset (Fin (d + 1)) → Finset H := fun S =>
      Finset.univ.filter fun h : H =>
        G (fun k => R k (x + ∑ i ∈ S, h i)) ≠ Q (x + ∑ i ∈ S, h i)
    have hsub : (Finset.univ.filter fun h : H => Ψ (fun k => R k x) (Φ x h) ≠ Q x) ⊆
        ((Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅).biUnion E_S := by
      intro h hh
      have hne : Ψ (fun k => R k x) (Φ x h) ≠ Q x := (Finset.mem_filter.mp hh).2
      rw [hΨ_eval x h, hQ_cube x h] at hne
      by_contra hnot
      apply hne
      congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      have heq : G (fun k => R k (x + ∑ i ∈ S, h i)) = Q (x + ∑ i ∈ S, h i) := by
        by_contra hne'
        exact hnot (Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩)
      rw [heq]
    have hcard_S : ∀ S ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅,
        ((E_S S).card : ℝ) ≤ (Fintype.card H : ℝ) / (100 * (2 : ℝ) ^ (d + 1)) := by
      intro S hS
      obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
      let Rest := ∀ i : {i : Fin (d + 1) // i ≠ i0}, V
      let e : H ≃ V × Rest :=
        { toFun := fun h => (x + ∑ i ∈ S, h i, fun i => h i.1)
          invFun := fun q i => if h : i = i0 then
              q.1 - x - ∑ j ∈ S.erase i0, if hj : j = i0 then 0 else q.2 ⟨j, hj⟩
            else q.2 ⟨i, h⟩
          left_inv := fun h => by
            ext i; by_cases hi : i = i0
            · rw [hi]; simp only [↓reduceDIte]
              have hrest : ∑ j ∈ S.erase i0, (if hj : j = i0 then (0 : V) else h j) =
                  ∑ j ∈ S.erase i0, h j :=
                Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
              rw [hrest, ← Finset.add_sum_erase S h hi0]; abel
            · simp [hi]
          right_inv := fun ⟨y, r⟩ => by
            refine Prod.ext ?_ (funext fun i => by simp [i.2])
            dsimp only
            rw [← Finset.add_sum_erase S _ hi0]
            simp only [↓reduceDIte]
            have hrest : ∑ j ∈ S.erase i0, (if hj : j = i0 then
                y - x - ∑ j' ∈ S.erase i0, (if hj' : j' = i0 then 0 else r ⟨j', hj'⟩) else r ⟨j, hj⟩) =
                ∑ j ∈ S.erase i0, (if hj : j = i0 then 0 else r ⟨j, hj⟩) :=
              Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
            rw [hrest]; abel }
      -- Compute `(E_S S).card = badV.card * Fintype.card Rest`.
      let badV := Finset.univ.filter fun y : V => G (fun k => R k y) ≠ Q y
      have hcard_eq : (E_S S).card = badV.card * Fintype.card Rest := by
        have hbij : (E_S S).card = (badV ×ˢ (Finset.univ : Finset Rest)).card := by
          refine Finset.card_nbij (fun h => e h) ?_ ?_ ?_
          · intro h hh
            rw [Finset.mem_coe, Finset.mem_filter] at hh
            rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, hh.2⟩, Finset.mem_univ _⟩
          · intro h1 _ h2 _ heq; exact e.injective heq
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hq
            refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hfst : x + ∑ i ∈ S, (e.symm q) i = q.1 := congrArg Prod.fst (e.apply_symm_apply q)
            rw [hfst]; exact hq.1.2
        rw [hbij, Finset.card_product, Finset.card_univ]
      have hH_card : Fintype.card H = Fintype.card V * Fintype.card Rest := by
        rw [Fintype.card_congr e, Fintype.card_prod]
      rw [hcard_eq, hH_card, Nat.cast_mul, Nat.cast_mul]
      calc (badV.card : ℝ) * (Fintype.card Rest : ℝ)
          ≤ ((Fintype.card V : ℝ) / (100 * (2 : ℝ) ^ (d + 1))) * (Fintype.card Rest : ℝ) :=
            mul_le_mul_of_nonneg_right hG_approx (Nat.cast_nonneg _)
        _ = (Fintype.card V : ℝ) * (Fintype.card Rest : ℝ) / (100 * (2 : ℝ) ^ (d + 1)) := by ring
    have hcard_union : ((Finset.univ.filter fun h : H => Ψ (fun k => R k x) (Φ x h) ≠ Q x).card : ℝ) ≤
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅, ((E_S S).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    calc ((Finset.univ.filter fun h : H => Ψ (fun k => R k x) (Φ x h) ≠ Q x).card : ℝ)
        ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅, ((E_S S).card : ℝ) := hcard_union
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅,
            ((Fintype.card H : ℝ) / (100 * (2 : ℝ) ^ (d + 1))) := Finset.sum_le_sum hcard_S
      _ = (((Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅).card : ℝ) *
            ((Fintype.card H : ℝ) / (100 * (2 : ℝ) ^ (d + 1))) := by simp
      _ ≤ (2 : ℝ) ^ (d + 1) * ((Fintype.card H : ℝ) / (100 * (2 : ℝ) ^ (d + 1))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : ((Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅).card ≤ 2 ^ (d + 1) := by
            calc ((Finset.univ : Finset (Finset (Fin (d + 1)))).erase ∅).card
                ≤ (Finset.univ : Finset (Finset (Fin (d + 1)))).card := Finset.card_le_card (Finset.erase_subset _ _)
              _ = 2 ^ (d + 1) := by simp
          exact_mod_cast hle
      _ = (Fintype.card H : ℝ) / 100 := by field_simp
  -- Equidistribution of `Φ x h` over `IdxPos → ZMod p`: for every `x, w`,
  -- `|Pr_h[Φ x h = w] - p^(-|IdxPos|)| ≤ 1 / (100 * p^|IdxPos|)`.
  have hpoint_equidist : ∀ (x : V) (w : IdxPos → ZMod p),
      (Fintype.card H : ℝ)⁻¹ * ((Finset.univ.filter fun h : H => Φ x h = w).card : ℝ) -
        ((p : ℝ) ^ Fintype.card IdxPos)⁻¹ ≤
        1 / (100 * (p : ℝ) ^ Fintype.card IdxPos) := by
    intro x w
    have hf : ((Fintype.card H : ℂ)⁻¹ *
        ∑ h : H, if Φ x h = w then (1 : ℂ) else 0) =
        ((p : ℂ) ^ Fintype.card IdxPos)⁻¹ *
          ∑ lam : IdxPos → ZMod p, eChar (-(∑ idx : IdxPos, lam idx * w idx)) *
            ((Fintype.card H : ℂ)⁻¹ *
              ∑ h : H, eChar (∑ idx : IdxPos, lam idx * Φ x h idx)) := by
      have hind : ∀ h : H, (if Φ x h = w then (1 : ℂ) else 0) =
          ((p : ℂ) ^ Fintype.card IdxPos)⁻¹ *
            ∑ lam : IdxPos → ZMod p, eChar (∑ idx : IdxPos, lam idx * (Φ x h idx - w idx)) := by
        intro h
        have hprod : ∑ lam : IdxPos → ZMod p, eChar (∑ idx : IdxPos, lam idx * (Φ x h idx - w idx)) =
            ∏ idx : IdxPos, ∑ c : ZMod p, eChar ((Φ x h idx - w idx) * c) := by
          have h1 : ∀ lam : IdxPos → ZMod p,
              eChar (∑ idx : IdxPos, lam idx * (Φ x h idx - w idx)) =
              ∏ idx : IdxPos, eChar ((Φ x h idx - w idx) * lam idx) := fun lam => by
            rw [eChar_sum]; exact Finset.prod_congr rfl fun idx _ => by rw [mul_comm]
          simp_rw [h1]
          exact (Fintype.prod_sum (fun idx c => eChar ((Φ x h idx - w idx) * c))).symm
        rw [hprod]; simp_rw [sum_eChar_zmod]
        by_cases heq : Φ x h = w
        · simp only [heq, ↓reduceIte, sub_self, Finset.prod_const, Finset.card_univ]
          rw [inv_mul_cancel₀ (pow_ne_zero _ hp_ne)]
        · simp only [heq, ↓reduceIte]
          obtain ⟨idx0, hidx0⟩ : ∃ idx0 : IdxPos, Φ x h idx0 ≠ w idx0 := by
            by_contra hall; push Not at hall; exact heq (funext hall)
          rw [Finset.prod_eq_zero (Finset.mem_univ idx0) (by simp [sub_ne_zero.mpr hidx0]), mul_zero]
      simp_rw [hind, ← Finset.mul_sum]
      rw [mul_left_comm]; congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      have hsplit : ∀ h : H,
          eChar (∑ idx : IdxPos, lam idx * (Φ x h idx - w idx)) =
          eChar (-(∑ idx : IdxPos, lam idx * w idx)) * eChar (∑ idx : IdxPos, lam idx * Φ x h idx) := by
        intro h; rw [← eChar_add]; congr 1
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx _ => by ring
      simp_rw [hsplit, ← Finset.mul_sum]; ring
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : IdxPos → ZMod p))] at hf
    have h0_term : eChar (-(∑ idx : IdxPos, (0 : IdxPos → ZMod p) idx * w idx)) *
        ((Fintype.card H : ℂ)⁻¹ *
          ∑ h : H, eChar (∑ idx : IdxPos, (0 : IdxPos → ZMod p) idx * Φ x h idx)) = 1 := by
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, eChar_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hH_ne]
    rw [h0_term, mul_add, mul_one] at hf
    have hlhs : ((Fintype.card H : ℂ)⁻¹ * ∑ h : H, if Φ x h = w then (1 : ℂ) else 0) =
        (((Fintype.card H : ℝ)⁻¹ * ((Finset.univ.filter fun h : H => Φ x h = w).card : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_boole]; push_cast; rfl
    rw [hlhs] at hf
    have hdiff_c : ((((Fintype.card H : ℝ)⁻¹ * ((Finset.univ.filter fun h : H => Φ x h = w).card : ℝ) -
        ((p : ℝ) ^ Fintype.card IdxPos)⁻¹ : ℝ) : ℂ)) =
        ((p : ℂ) ^ Fintype.card IdxPos)⁻¹ *
          ∑ lam ∈ Finset.univ.erase (0 : IdxPos → ZMod p),
            eChar (-(∑ idx : IdxPos, lam idx * w idx)) *
              ((Fintype.card H : ℂ)⁻¹ * ∑ h : H, eChar (∑ idx : IdxPos, lam idx * Φ x h idx)) := by
      have hsub := eq_sub_of_add_eq' hf.symm
      rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, ← hsub]
    have hlam_lt : ∀ lam ∈ Finset.univ.erase (0 : IdxPos → ZMod p),
        ‖(Fintype.card H : ℂ)⁻¹ * ∑ h : H, eChar (∑ idx : IdxPos, lam idx * Φ x h idx)‖ ≤
          1 / (100 * (p : ℝ) ^ Fintype.card IdxPos) := by
      intro lam hlam
      have hlam_ne : lam ≠ 0 := Finset.ne_of_mem_erase hlam
      let lamFull : Fin r → Finset (Fin (d + 1)) → ZMod p := fun k I =>
        if h : I.Nonempty ∧ I.card ≤ deg k then lam ⟨(k, I), h⟩ else 0
      have hsum_eq : ∀ h : H, ∑ idx : IdxPos, lam idx * Φ x h idx =
          ∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lamFull k I * subsetDiff I h (R k) x := by
        intro h
        have hprod_sum : (∑ k : Fin r, ∑ I : Finset (Fin (d + 1)), lamFull k I * subsetDiff I h (R k) x) =
            ∑ q : Fin r × Finset (Fin (d + 1)), lamFull q.1 q.2 * subsetDiff q.2 h (R q.1) x :=
          (Fintype.sum_prod_type (fun q : Fin r × Finset (Fin (d + 1)) =>
            lamFull q.1 q.2 * subsetDiff q.2 h (R q.1) x)).symm
        rw [hprod_sum]
        have h1 : ∑ q : Fin r × Finset (Fin (d + 1)), lamFull q.1 q.2 * subsetDiff q.2 h (R q.1) x =
            ∑ q ∈ Finset.univ.filter (fun q : Fin r × Finset (Fin (d + 1)) => q.2.Nonempty ∧ q.2.card ≤ deg q.1),
              lamFull q.1 q.2 * subsetDiff q.2 h (R q.1) x := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hq : q.2.Nonempty ∧ q.2.card ≤ deg q.1 <;> simp [lamFull, hq]
        rw [h1]
        refine Finset.sum_nbij (fun idx : IdxPos => idx.1)
          (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.2⟩)
          (fun _ _ _ _ heq => Subtype.ext heq)
          (fun q hq => ⟨⟨q, (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2⟩, Finset.mem_univ _, rfl⟩)
          (fun idx _ => by simp [lamFull, idx.2, Φ])
      simp_rw [hsum_eq]
      have hsupp : ∀ k I, lamFull k I ≠ 0 → I.Nonempty ∧ I.card ≤ deg k := by
        intro k I hne; by_contra hnot; simp [lamFull, hnot] at hne
      have hne : ∃ k I, lamFull k I ≠ 0 := by
        obtain ⟨idx, hidx⟩ : ∃ idx : IdxPos, lam idx ≠ 0 := by
          by_contra hall; push Not at hall; exact hlam_ne (funext hall)
        exact ⟨idx.1.1, idx.1.2, by simp [lamFull, idx.2, hidx]⟩
      have hpow_lt := regular_deriv_char_sum_fixed R deg ε hε hε1 hreg x lamFull hsupp hne
      have hε_le : ε ≤ (1 / (100 * (p : ℝ) ^ Fintype.card IdxPos)) ^ (2 ^ d) := by
        refine le_trans hε_small (pow_le_pow_left₀ (by positivity) ?_ (2 ^ d))
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 hIdx_card) (by norm_num)
      by_contra hgt; push Not at hgt
      have h1 := pow_lt_pow_left₀ hgt (by positivity) (by positivity : 2 ^ d ≠ 0)
      linarith
    have hnorm_le : ‖((((Fintype.card H : ℝ)⁻¹ * ((Finset.univ.filter fun h : H => Φ x h = w).card : ℝ) -
        ((p : ℝ) ^ Fintype.card IdxPos)⁻¹ : ℝ) : ℂ))‖ ≤ 1 / (100 * (p : ℝ) ^ Fintype.card IdxPos) := by
      rw [hdiff_c, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have hsum_le : ‖∑ lam ∈ Finset.univ.erase (0 : IdxPos → ZMod p),
            eChar (-(∑ idx : IdxPos, lam idx * w idx)) *
              ((Fintype.card H : ℂ)⁻¹ * ∑ h : H, eChar (∑ idx : IdxPos, lam idx * Φ x h idx))‖ ≤
          ((p : ℝ) ^ Fintype.card IdxPos) * (1 / (100 * (p : ℝ) ^ Fintype.card IdxPos)) := by
        calc ‖∑ lam ∈ Finset.univ.erase (0 : IdxPos → ZMod p), _‖
            ≤ ∑ lam ∈ Finset.univ.erase (0 : IdxPos → ZMod p),
                ‖eChar (-(∑ idx : IdxPos, lam idx * w idx)) *
                  ((Fintype.card H : ℂ)⁻¹ * ∑ h : H, eChar (∑ idx : IdxPos, lam idx * Φ x h idx))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _lam ∈ Finset.univ.erase (0 : IdxPos → ZMod p), (1 / (100 * (p : ℝ) ^ Fintype.card IdxPos)) :=
              Finset.sum_le_sum fun lam hlam => by
                rw [norm_mul, norm_eChar, one_mul]; exact hlam_lt lam hlam
          _ = ((Finset.univ.erase (0 : IdxPos → ZMod p)).card : ℝ) *
                (1 / (100 * (p : ℝ) ^ Fintype.card IdxPos)) := by simp
          _ ≤ ((p : ℝ) ^ Fintype.card IdxPos) * (1 / (100 * (p : ℝ) ^ Fintype.card IdxPos)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle : (Finset.univ.erase (0 : IdxPos → ZMod p)).card ≤ p ^ Fintype.card IdxPos := by
                calc (Finset.univ.erase (0 : IdxPos → ZMod p)).card
                    ≤ (Finset.univ : Finset (IdxPos → ZMod p)).card :=
                      Finset.card_le_card (Finset.erase_subset _ _)
                  _ = p ^ Fintype.card IdxPos := by simp [ZMod.card]
              exact_mod_cast hle
      calc ((p : ℝ) ^ Fintype.card IdxPos)⁻¹ * ‖∑ lam ∈ Finset.univ.erase (0 : IdxPos → ZMod p), _‖
          ≤ ((p : ℝ) ^ Fintype.card IdxPos)⁻¹ *
              (((p : ℝ) ^ Fintype.card IdxPos) * (1 / (100 * (p : ℝ) ^ Fintype.card IdxPos))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 / (100 * (p : ℝ) ^ Fintype.card IdxPos) := by
            rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp_pos.ne'), one_mul]
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm_le
    exact (abs_le.mp hnorm_le).2
  -- Show `R(x1) = R(x2) → Q x1 = Q x2` via majority-set overlap!
  have hwell : ∀ x1 x2 : V, (fun k => R k x1) = (fun k => R k x2) → Q x1 = Q x2 := by
    intro x1 x2 hR_eq
    let u : Fin r → ZMod p := fun k => R k x1
    have hset_large : ∀ x : V, (fun k => R k x) = u →
        (0.98 : ℝ) * (p : ℝ) ^ Fintype.card IdxPos ≤
          ((Finset.univ.filter fun w : IdxPos → ZMod p => Ψ u w = Q x).card : ℝ) := by
      intro x hRx
      let A := Finset.univ.filter fun w : IdxPos → ZMod p => Ψ u w = Q x
      have hgood : (0.99 : ℝ) ≤
          (Fintype.card H : ℝ)⁻¹ * ((Finset.univ.filter fun h : H => Ψ u (Φ x h) = Q x).card : ℝ) := by
        have hbad := hvote_good x
        rw [hRx] at hbad
        have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset H)
          (fun h => Ψ u (Φ x h) = Q x) (fun _ => (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum
        have hsum_r : ((Finset.univ.filter fun h : H => Ψ u (Φ x h) = Q x).card : ℝ) +
            ((Finset.univ.filter fun h : H => Ψ u (Φ x h) ≠ Q x).card : ℝ) = (Fintype.card H : ℝ) := by
          exact_mod_cast hsum
        rw [le_inv_mul_iff₀ hH_pos]; linarith
      have hfiber : ((Finset.univ.filter fun h : H => Ψ u (Φ x h) = Q x).card : ℝ) =
          ∑ w ∈ A, ((Finset.univ.filter fun h : H => Φ x h = w).card : ℝ) := by
        norm_cast
        rw [← Finset.card_biUnion]
        · congr 1; ext h
          simp only [A, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · intro heq; exact ⟨Φ x h, heq, rfl⟩
          · rintro ⟨w, hw, rfl⟩; exact hw
        · intro w1 _ w2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro h h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsum_le : (Fintype.card H : ℝ)⁻¹ *
            ((Finset.univ.filter fun h : H => Ψ u (Φ x h) = Q x).card : ℝ) ≤
          (A.card : ℝ) * (((p : ℝ) ^ Fintype.card IdxPos)⁻¹ + 1 / (100 * (p : ℝ) ^ Fintype.card IdxPos)) := by
        rw [hfiber, Finset.mul_sum]
        calc ∑ w ∈ A, (Fintype.card H : ℝ)⁻¹ * ((Finset.univ.filter fun h : H => Φ x h = w).card : ℝ)
            ≤ ∑ _w ∈ A, (((p : ℝ) ^ Fintype.card IdxPos)⁻¹ + 1 / (100 * (p : ℝ) ^ Fintype.card IdxPos)) :=
              Finset.sum_le_sum fun w _ => by linarith [hpoint_equidist x w]
          _ = (A.card : ℝ) * (((p : ℝ) ^ Fintype.card IdxPos)⁻¹ + 1 / (100 * (p : ℝ) ^ Fintype.card IdxPos)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hfactor : ((p : ℝ) ^ Fintype.card IdxPos)⁻¹ + 1 / (100 * (p : ℝ) ^ Fintype.card IdxPos) =
          (1.01 : ℝ) / (p : ℝ) ^ Fintype.card IdxPos := by
        field_simp [pow_ne_zero _ hp_pos.ne']; ring
      rw [hfactor] at hsum_le
      have h1 : (0.99 : ℝ) * (p : ℝ) ^ Fintype.card IdxPos ≤ (A.card : ℝ) * (1.01 : ℝ) := by
        have h2 := le_trans hgood hsum_le
        rw [← mul_div_assoc, le_div_iff₀ (pow_pos hp_pos _)] at h2
        exact h2
      have hA_ge : (0.98 : ℝ) * (p : ℝ) ^ Fintype.card IdxPos ≤ (A.card : ℝ) := by
        have hpow_nn : (0 : ℝ) ≤ (p : ℝ) ^ Fintype.card IdxPos := by positivity
        linarith
      exact hA_ge
    let A1 := Finset.univ.filter fun w : IdxPos → ZMod p => Ψ u w = Q x1
    let A2 := Finset.univ.filter fun w : IdxPos → ZMod p => Ψ u w = Q x2
    have h1 := hset_large x1 rfl
    have h2 := hset_large x2 hR_eq.symm
    have hnonempty : (A1 ∩ A2).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hdisj : Disjoint A1 A2 := Finset.disjoint_iff_inter_eq_empty.mpr hemp
      have hcard_le : A1.card + A2.card ≤ p ^ Fintype.card IdxPos := by
        rw [← Finset.card_union_of_disjoint hdisj]
        calc (A1 ∪ A2).card ≤ (Finset.univ : Finset (IdxPos → ZMod p)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = p ^ Fintype.card IdxPos := by simp [ZMod.card]
      have hcard_r : (A1.card : ℝ) + (A2.card : ℝ) ≤ (p : ℝ) ^ Fintype.card IdxPos := by
        exact_mod_cast hcard_le
      have hpow_pos : (0 : ℝ) < (p : ℝ) ^ Fintype.card IdxPos := pow_pos hp_pos _
      linarith
    obtain ⟨w0, hw0⟩ := hnonempty
    have hw1 : Ψ u w0 = Q x1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw0).1).2
    have hw2 : Ψ u w0 = Q x2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw0).2).2
    exact hw1.symm.trans hw2
  refine ⟨fun u => if h : ∃ x : V, (fun k => R k x) = u then Q (Classical.choose h) else 0, fun x => ?_⟩
  have hex : ∃ y : V, (fun k => R k y) = (fun k => R k x) := ⟨x, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact (hwell (Classical.choose hex) x (Classical.choose_spec hex)).symm

/-! ### Part 5: Main Exported Theorem `bias_implies_schmidtRank` -/

/-- **Bias implies bounded Schmidt rank** (Green–Tao / Kaufman–Lovett, quantitative with
`V`-independent bound `R(d, p, ε)`): for every `2 ≤ d < p` and `ε > 0`, there exists `R : ℕ`
such that every degree-`≤ d` polynomial `P : V → ZMod p` with `polyBias d P ≥ ε` satisfies
`HasSchmidtRank d R P`. -/
theorem bias_implies_schmidtRank (d p : ℕ) [Fact p.Prime] (hd : 2 ≤ d) (hdp : d < p)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
      (P : V → ZMod p), IsPolyDeg d P → ε ≤ polyBias d P → HasSchmidtRank d R P := by
  -- Strong induction on `d`.
  induction d using Nat.strong_induction_on generalizing ε with
  | ind d ih =>
    have hIH : ∀ d' : ℕ, 2 ≤ d' → d' < d → ∀ δ : ℝ, 0 < δ →
        ∃ B : ℕ, ∀ {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
          (Q : V → ZMod p), IsPolyDeg d' Q → δ ≤ polyBias d' Q → HasSchmidtRank d' B Q :=
      fun d' hd' hlt δ hδ => ih d' hlt hd' (by omega) δ hδ
    let m : ℕ := Nat.ceil ((p : ℝ) ^ 2 * 100 * (2 : ℝ) ^ (d + 1) / ε ^ 2) + 1
    let ω_fn : ℕ → ℝ := fun r => (1 / (100 * (p : ℝ) ^ (r * 2 ^ (d + 1)))) ^ (2 ^ d)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hω_pos : ∀ r : ℕ, 0 < ω_fn r := fun r => by positivity
    have hω_anti : Antitone ω_fn := by
      intro r1 r2 hr
      simp only [ω_fn]
      refine pow_le_pow_left₀ (by positivity) ?_ (2 ^ d)
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hp1 (Nat.mul_le_mul_right _ hr)) (by norm_num)
    obtain ⟨R_max, hR_max⟩ := regularize_bounded hd hIH (d - 1) (by omega) ω_fn hω_pos hω_anti 0 m
    refine ⟨(d + 1) ^ R_max, fun {V} _ _ _ P hP hbias => ?_⟩
    -- Step B1: approximate `Q(x) = polyPolar d P (fun _ => x)` by `m` polynomials of degree `≤ d - 1`.
    let Q : V → ZMod p := fun x => polyPolar d P (fun _ => x)
    obtain ⟨B, F0, hB_deg, hF0_approx⟩ := approx_by_shifts hd ε hε P hP hbias
    -- Regularize `B` to `(R_fac, deg)` of size `r ≤ R_max` at regularity `ω_fn r`.
    obtain ⟨r, hr, R_fac, deg, _hdeg_le, hreg, Φ, hΦ⟩ :=
      hR_max Fin.elim0 Fin.elim0 (fun k => Fin.elim0 k) B hB_deg
    -- Compose `G := F0 ∘ Prod.snd ∘ Φ`.
    let G : (Fin r → ZMod p) → ZMod p := fun t => F0 (Φ t).2
    have hG_approx : ((Finset.univ.filter fun x : V => G (fun k => R_fac k x) ≠ Q x).card : ℝ) ≤
        (Fintype.card V : ℝ) / (100 * (2 : ℝ) ^ (d + 1)) := by
      have heq : (Finset.univ.filter fun x : V => G (fun k => R_fac k x) ≠ Q x) =
          (Finset.univ.filter fun x : V => F0 (fun j => B j x) ≠ Q x) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G]
        rw [← congrArg Prod.snd (hΦ x)]
      rw [heq]; exact hF0_approx
    -- Step B2: `Q(x) = F(R_fac(x))` everywhere on `V`.
    have hQ_sub : IsPolyDeg (d - 1) (fun x => (d.factorial : ZMod p) * P x - Q x) :=
      isPolyDeg_sub_polar_diag (by omega) hdp hP
    have hQ_deg : IsPolyDeg d Q := by
      have h1 : Q = fun x => (d.factorial : ZMod p) * P x - ((d.factorial : ZMod p) * P x - Q x) := by
        ext x; ring
      rw [h1]
      exact isPolyDeg_sub (isPolyDeg_smul _ hP) (isPolyDeg_mono (by omega) hQ_sub)
    obtain ⟨F, hQF⟩ := approx_to_exact R_fac deg (ω_fn r) (hω_pos r) le_rfl hreg Q hQ_deg G hG_approx
    -- Apply Weighted-Degree Rigidity to `Q`.
    have hω_rig : ω_fn r ≤ (1 / ((p : ℝ) ^ (r * 2 ^ (d + 1)) + 1)) ^ (2 ^ d) := by
      simp only [ω_fn]
      refine pow_le_pow_left₀ (by positivity) ?_ (2 ^ d)
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (1 : ℝ) ≤ (p : ℝ) ^ (r * 2 ^ (d + 1)) := one_le_pow₀ hp1
      linarith
    have hrank_Q : HasSchmidtRank d ((d + 1) ^ r) Q :=
      weighted_deg_rigidity hd hdp R_fac deg (ω_fn r) (hω_pos r) hω_rig hreg Q hQ_deg F hQF
    have hrank_Q_max : HasSchmidtRank d ((d + 1) ^ R_max) Q :=
      hasSchmidtRank_mono hd (Nat.pow_le_pow_right (by omega) hr) hrank_Q
    -- Add `d! * P - Q` (degree `≤ d - 1`) to get `HasSchmidtRank d _ (d! * P)`.
    have hrank_dP : HasSchmidtRank d ((d + 1) ^ R_max) (fun x => (d.factorial : ZMod p) * P x) := by
      obtain ⟨A, B', a, b, Plow, hPlow, hdeg, heq⟩ := hrank_Q_max
      refine ⟨A, B', a, b, fun x => Plow x + ((d.factorial : ZMod p) * P x - Q x),
        isPolyDeg_add hPlow hQ_sub, hdeg, fun x => ?_⟩
      have h1 := heq x
      calc (d.factorial : ZMod p) * P x = Q x + ((d.factorial : ZMod p) * P x - Q x) := by ring
        _ = ((∑ k : Fin ((d + 1) ^ R_max), A k x * B' k x) + Plow x) +
              ((d.factorial : ZMod p) * P x - Q x) := by rw [h1]
        _ = (∑ k : Fin ((d + 1) ^ R_max), A k x * B' k x) +
              (Plow x + ((d.factorial : ZMod p) * P x - Q x)) := by ring
    -- Divide by `d! ≠ 0` in `ZMod p` (since `d < p` and `p` is prime).
    have hfac_ne : (d.factorial : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ d.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hle : p ≤ d := ((Fact.out : p.Prime).dvd_factorial).mp hdvd
      omega
    have hrank_P := hasSchmidtRank_smul ((d.factorial : ZMod p)⁻¹) hrank_dP
    have heq_P : (fun x : V => (d.factorial : ZMod p)⁻¹ * ((d.factorial : ZMod p) * P x)) = P := by
      ext x; rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
    rwa [heq_P] at hrank_P

end
end Conjectures.BenGreen.U4Lower
