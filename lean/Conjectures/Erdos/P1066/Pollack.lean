
import Conjectures.Erdos.P1066.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

section

/-!
# Pollack's `n / 4` Lower Bound for Penny Graphs (Zero-Topology Elementary Proof)

We prove that every finite penny graph on `n` vertices has an independent set of size at
least `⌈n / 4⌉` (so `g n ≥ (n + 3) / 4` and `(g n : ℝ) ≥ n / 4`), completely `sorri`-free
and without invoking the Four Color Theorem or planar-graph topology:

The lexicographically minimal point `v = (x₀, y₀)` in `X` has all unit neighbors at
polar angles `θ(u) = arcsin(u.y - v.y) ∈ (-π/2, π/2]`. Any two distinct neighbors satisfy
`|θ(u₁) - θ(u₂)| ≥ π/3`, so by pigeonhole on `(-π/2, π/2]` at most `3` neighbors fit.
Strong induction deleting `{v} ∪ N(v)` (≤ 4 vertices) yields `4 * α(G(X)) ≥ |X|`.
-/

open SimpleGraph

namespace Erdos1066

/-- Squared Euclidean distance in `Plane := EuclideanSpace ℝ (Fin 2)`. -/
lemma plane_dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Auxiliary lemma: `cos(π / 3) = 1 / 2` implies any two points on the unit right semicircle
`(-π/2, π/2]` at distance `≥ 1` have angle separation `≥ π / 3`. -/
private lemma angle_sep_ge_pi_div_three {θ₁ θ₂ : ℝ}
    (h1lo : -(Real.pi / 2) < θ₁) (h1hi : θ₁ ≤ Real.pi / 2)
    (h2lo : -(Real.pi / 2) < θ₂) (h2hi : θ₂ ≤ Real.pi / 2)
    (hdist : 1 ≤ (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) :
    Real.pi / 3 ≤ |θ₁ - θ₂| := by
  have hcos_eq :
      (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
        2 - 2 * Real.cos (θ₁ - θ₂) := by
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    rw [Real.cos_sub]
    nlinarith
  have hcos_le : Real.cos |θ₁ - θ₂| ≤ Real.cos (Real.pi / 3) := by
    rw [Real.cos_abs, Real.cos_pi_div_three]
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs_mem : |θ₁ - θ₂| ∈ Set.Icc 0 Real.pi := by
    constructor
    · exact abs_nonneg _
    · rw [abs_le]
      constructor <;> linarith
  have hpi3_mem : Real.pi / 3 ∈ Set.Icc 0 Real.pi := by
    constructor <;> linarith
  by_contra hlt
  push Not at hlt
  have hgt := Real.strictAntiOn_cos habs_mem hpi3_mem hlt
  linarith

/-- Lexicographic order on `Plane`: `(x 0 < y 0) ∨ (x 0 = y 0 ∧ x 1 ≤ y 1)`. -/
private def planeLexLE (x y : Plane) : Prop :=
  x 0 < y 0 ∨ (x 0 = y 0 ∧ x 1 ≤ y 1)

private lemma exists_lex_min (X : Finset Plane) (hX : X.Nonempty) :
    ∃ v ∈ X, ∀ u ∈ X, planeLexLE v u := by
  induction X using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hX).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨v, hv, hmin⟩ := ih hs
      by_cases hav : planeLexLE a v
      · refine ⟨a, Finset.mem_insert_self a s, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact Or.inr ⟨rfl, le_rfl⟩
        · have hvu := hmin u hus
          rcases hav with h1 | ⟨h1, h2⟩
          · rcases hvu with h3 | ⟨h3, _⟩
            · exact Or.inl (lt_trans h1 h3)
            · exact Or.inl (h3 ▸ h1)
          · rcases hvu with h3 | ⟨h3, h4⟩
            · exact Or.inl (h1 ▸ h3)
            · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩
      · refine ⟨v, Finset.mem_insert_of_mem hv, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hus
        · simp only [planeLexLE, not_or, not_lt, not_and_or, not_le] at hav
          rcases lt_or_eq_of_le hav.1 with hlt | heq
          · exact Or.inl hlt
          · rcases hav.2 with hne | hlt
            · exact (hne heq.symm).elim
            · exact Or.inr ⟨heq, le_of_lt hlt⟩
        · exact hmin u hus
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun u hu => by
        rw [Finset.mem_singleton.mp hu]; exact Or.inr ⟨rfl, le_rfl⟩⟩

/-- Every nonempty finite penny set in `ℝ²` has a vertex of unit-distance degree at most `3`. -/
theorem exists_unit_deg_le_three (X : Finset Plane) (hX : X.Nonempty)
    (hP : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)) :
    ∃ v ∈ X, (X.filter (fun u => dist v u = 1)).card ≤ 3 := by
  classical
  obtain ⟨v, hv, hmin⟩ := exists_lex_min X hX
  refine ⟨v, hv, ?_⟩
  set N := X.filter (fun u => dist v u = 1)
  let θ : Plane → ℝ := fun u => Real.arcsin (u 1 - v 1)
  have hθ_props : ∀ u ∈ N,
      -(Real.pi / 2) < θ u ∧ θ u ≤ Real.pi / 2 ∧
      u 0 - v 0 = Real.cos (θ u) ∧ u 1 - v 1 = Real.sin (θ u) := by
    intro u hu
    have huX : u ∈ X := (Finset.mem_filter.mp hu).1
    have hdu : dist v u = 1 := (Finset.mem_filter.mp hu).2
    have hsq : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 = 1 := by
      have h := plane_dist_sq v u
      rw [hdu] at h
      linarith
    have hlex := hmin u huX
    have hdx_nonneg : 0 ≤ u 0 - v 0 := by
      rcases hlex with hlt | ⟨heq, _⟩ <;> linarith
    have hdy_le : u 1 - v 1 ≤ 1 := by nlinarith
    have hdy_gt : -1 < u 1 - v 1 := by
      have hge : -1 ≤ u 1 - v 1 := by nlinarith
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact hlt
      · exfalso
        have hdx0 : u 0 - v 0 = 0 := by nlinarith
        rcases hlex with hlt | ⟨_, hyle⟩
        · linarith
        · linarith
    have hcos : u 0 - v 0 = Real.cos (θ u) := by
      dsimp only [θ]
      rw [Real.cos_arcsin]
      have h1 : 1 - (u 1 - v 1) ^ 2 = (u 0 - v 0) ^ 2 := by linarith
      rw [h1, Real.sqrt_sq hdx_nonneg]
    have hsin : u 1 - v 1 = Real.sin (θ u) := by
      dsimp only [θ]
      rw [Real.sin_arcsin (le_of_lt hdy_gt) hdy_le]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr hdy_gt, Real.arcsin_le_pi_div_two _, hcos, hsin⟩
  have hsep : ∀ u₁ ∈ N, ∀ u₂ ∈ N, u₁ ≠ u₂ → Real.pi / 3 ≤ |θ u₁ - θ u₂| := by
    intro u₁ hu₁ u₂ hu₂ hne
    obtain ⟨h1lo, h1hi, h1c, h1s⟩ := hθ_props u₁ hu₁
    obtain ⟨h2lo, h2hi, h2c, h2s⟩ := hθ_props u₂ hu₂
    have hdist : 1 ≤ dist u₁ u₂ :=
      hP (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₂).1 hne
    have hsq : 1 ≤ (u₁ 0 - u₂ 0) ^ 2 + (u₁ 1 - u₂ 1) ^ 2 := by
      have h := plane_dist_sq u₁ u₂
      nlinarith
    have hcs : 1 ≤ (Real.cos (θ u₁) - Real.cos (θ u₂)) ^ 2 +
        (Real.sin (θ u₁) - Real.sin (θ u₂)) ^ 2 := by
      have hx : Real.cos (θ u₁) - Real.cos (θ u₂) = u₁ 0 - u₂ 0 := by linarith
      have hy : Real.sin (θ u₁) - Real.sin (θ u₂) = u₁ 1 - u₂ 1 := by linarith
      rw [hx, hy]
      exact hsq
    exact angle_sep_ge_pi_div_three h1lo h1hi h2lo h2hi hcs
  have hinj : Set.InjOn θ (N : Set Plane) := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have h := hsep u₁ hu₁ u₂ hu₂ hne
    rw [heq, sub_self, abs_zero] at h
    linarith [Real.pi_pos]
  set S : Finset ℝ := N.image θ
  have hScard : S.card = N.card := Finset.card_image_of_injOn hinj
  by_contra hgt
  push Not at hgt
  have h4 : 4 ≤ S.card := by omega
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let a0 := e ⟨0, by omega⟩
  let a1 := e ⟨1, by omega⟩
  let a2 := e ⟨2, by omega⟩
  let a3 := e ⟨3, by omega⟩
  have hmem : ∀ i : Fin S.card, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
  have hgap : ∀ (i j : Fin S.card), i < j → Real.pi / 3 ≤ e j - e i := by
    intro i j hij
    have hlt : e i < e j := e.strictMono hij
    obtain ⟨u₁, hu₁, he₁⟩ := Finset.mem_image.mp (hmem i)
    obtain ⟨u₂, hu₂, he₂⟩ := Finset.mem_image.mp (hmem j)
    have hne : u₁ ≠ u₂ := by
      intro heq; subst heq; linarith
    have h := hsep u₁ hu₁ u₂ hu₂ hne
    rw [he₁, he₂, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at h
    exact h
  have h01 : Real.pi / 3 ≤ a1 - a0 := hgap ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  have h12 : Real.pi / 3 ≤ a2 - a1 := hgap ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  have h23 : Real.pi / 3 ≤ a3 - a2 := hgap ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨u₀, hu₀, he₀⟩ := Finset.mem_image.mp (hmem ⟨0, by omega⟩)
  obtain ⟨u₃, hu₃, he₃⟩ := Finset.mem_image.mp (hmem ⟨3, by omega⟩)
  have ha0 : -(Real.pi / 2) < a0 := by
    change -(Real.pi / 2) < e ⟨0, by omega⟩
    rw [← he₀]
    exact (hθ_props u₀ hu₀).1
  have ha3 : a3 ≤ Real.pi / 2 := by
    change e ⟨3, by omega⟩ ≤ Real.pi / 2
    rw [← he₃]
    exact (hθ_props u₃ hu₃).2.1
  linarith

/-- Every finite penny set `X` has an independent subset `I ⊆ X` with `X.card ≤ 4 * I.card`. -/
theorem exists_indepSet_four_mul_ge (X : Finset Plane)
    (hP : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y)) :
    ∃ I : Finset Plane, I ⊆ X ∧ (I : Set Plane).Pairwise (fun x y => dist x y ≠ 1) ∧
      X.card ≤ 4 * I.card := by
  classical
  induction hn : X.card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hne : X.Nonempty
    · obtain ⟨v, hv, hdeg⟩ := exists_unit_deg_le_three X hne hP
      set N := X.filter (fun u => dist v u = 1)
      set D := insert v N
      set X' := X \ D
      have hDsub : D ⊆ X := Finset.insert_subset hv (Finset.filter_subset _ X)
      have hDcard : D.card ≤ 4 := by
        calc D.card ≤ N.card + 1 := Finset.card_insert_le v N
          _ ≤ 4 := by omega
      have hX'lt : X'.card < n := by
        have h1 : X'.card + D.card = X.card := Finset.card_sdiff_add_card_eq_card hDsub
        have h2 : 1 ≤ D.card := Finset.card_pos.mpr ⟨v, Finset.mem_insert_self v N⟩
        omega
      have hP' : (X' : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) :=
        hP.mono (by intro x hx; exact (Finset.mem_sdiff.mp hx).1)
      obtain ⟨I', hI'sub, hI'indep, hI'card⟩ := ih X'.card hX'lt X' hP' rfl
      refine ⟨insert v I', ?_, ?_, ?_⟩
      · exact Finset.insert_subset hv (hI'sub.trans Finset.sdiff_subset)
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (hxy rfl).elim
          · have hyX' := hI'sub hy'
            intro heq
            have hyN : y ∈ N := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyX').1, heq⟩
            exact (Finset.mem_sdiff.mp hyX').2 (Finset.mem_insert_of_mem hyN)
        · rcases Finset.mem_insert.mp hy with rfl | hy'
          · have hxX' := hI'sub hx'
            intro heq
            rw [dist_comm] at heq
            have hxN : x ∈ N := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxX').1, heq⟩
            exact (Finset.mem_sdiff.mp hxX').2 (Finset.mem_insert_of_mem hxN)
          · exact hI'indep hx' hy' hxy
      · have hv_notin : v ∉ I' := fun h =>
          (Finset.mem_sdiff.mp (hI'sub h)).2 (Finset.mem_insert_self v N)
        rw [Finset.card_insert_of_notMem hv_notin]
        have h1 : X'.card + D.card = X.card := Finset.card_sdiff_add_card_eq_card hDsub
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp [← hn]⟩

/-- **Pollack's Theorem (Exact Integer Ceiling Form):** `⌈n / 4⌉ ≤ g n` for every `n : ℕ`. -/
theorem pollack_lower (n : ℕ) : (n + 3) / 4 ≤ g n := by
  classical
  have hmem : (n + 3) / 4 ∈ {m : ℕ | ∀ X : Finset Plane, X.card = n →
      (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
        m ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum} := by
    intro X hcard hP
    obtain ⟨I, hIsub, hIindep, hIcard⟩ := exists_indepSet_four_mul_ge X hP
    let t : Finset (X : Set Plane) := I.attach.map
      ⟨fun x => ⟨x.1, hIsub x.2⟩, fun a b h => by cases a; cases b; simp_all⟩
    have ht_card : t.card = I.card := by simp [t]
    have ht_indep : (UnitDistancePlaneGraph (X : Set Plane)).IsIndepSet (t : Set (X : Set Plane)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, t, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists] at ha hb
      obtain ⟨x, hxI, rfl⟩ := ha
      obtain ⟨y, hyI, rfl⟩ := hb
      have hxy : x ≠ y := fun h => hab (Subtype.ext h)
      exact hIindep hxI hyI hxy
    have hle : t.card ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum :=
      ht_indep.card_le_indepNum
    omega
  have hbdd : BddAbove {m : ℕ | ∀ X : Finset Plane, X.card = n →
      (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) →
        m ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum} := by
    refine ⟨n, fun m hm => ?_⟩
    -- Build an explicit n-point horizontal grid at spacing 1 (pairwise distance ≥ 1)
    let f : ℕ ↪ Plane := ⟨fun k => !₂[(k : ℝ), 0], fun a b h => by
      have h0 : (a : ℝ) = (b : ℝ) := by
        simpa using congrArg (fun p : Plane => p 0) h
      exact Nat.cast_injective h0⟩
    let X₀ : Finset Plane := (Finset.range n).map f
    have hX₀_card : X₀.card = n := by simp [X₀]
    have hX₀_pw : (X₀ : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, X₀, Finset.mem_map, Finset.mem_range] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, rfl⟩ := hy
      have hab : a ≠ b := fun h => hxy (by rw [h])
      have hsq : 1 ≤ dist (f a) (f b) ^ 2 := by
        rw [plane_dist_sq]
        have hsq' : (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
            nlinarith
          · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
            nlinarith
        have h0 : f a 0 = (a : ℝ) := rfl
        have h1 : f b 0 = (b : ℝ) := rfl
        have h2 : f a 1 = 0 := rfl
        have h3 : f b 1 = 0 := rfl
        rw [h0, h1, h2, h3]
        nlinarith
      nlinarith [dist_nonneg (x := f a) (y := f b)]
    have hmle := hm X₀ hX₀_card hX₀_pw
    have hindep_le : (UnitDistancePlaneGraph (X₀ : Set Plane)).indepNum ≤ n := by
      refine csSup_le ⟨0, ∅, by simp [SimpleGraph.isNIndepSet_iff]⟩ ?_
      rintro k ⟨s, hs⟩
      rw [← hs.2, ← hX₀_card]
      calc s.card ≤ Fintype.card (X₀ : Set Plane) := Finset.card_le_univ s
        _ = X₀.card := Fintype.card_coe X₀
    exact le_trans hmle hindep_le
  exact le_csSup hbdd hmem

/-- **Pollack's Theorem (Real Form, Matching DeepMind `FormalConjectures`):**
`(n : ℝ) / 4 ≤ (g n : ℝ)` for every `n : ℕ`. -/
theorem pollack_lower_real (n : ℕ) : (n : ℝ) / 4 ≤ (g n : ℝ) := by
  have h : n ≤ 4 * g n := by
    have h1 := pollack_lower n
    omega
  have hr : (n : ℝ) ≤ 4 * (g n : ℝ) := by exact_mod_cast h
  linarith

end Erdos1066
