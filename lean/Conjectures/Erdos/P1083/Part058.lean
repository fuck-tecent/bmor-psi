import Mathlib
import Conjectures.Erdos.P1083.Part052

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackC.Incidence
noncomputable section
open scoped BigOperators
open Classical
namespace DistinctDistances.TrackC
theorem aux608_generic_linear_map_for_pairs {d : ℕ} (U : Finset (E d))
    (P : Finset (E d × E d))
    (hU : ∀ u ∈ U, u ≠ 0)
    (hPfirst : ∀ p ∈ P, p.1 ∈ U)
    (hPind : ∀ p ∈ P, LinearIndependent ℝ ![p.1, p.2]) :
    ∃ A : E d →ₗ[ℝ] E 2,
      (∀ u ∈ U, A u ≠ 0) ∧
      (∀ p ∈ P, LinearIndependent ℝ ![A p.1, A p.2]) := by
  classical
  letI : Fintype {u : E d // u ∈ U} := Fintype.ofFinset U (by simp)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (M := E d)
    (fun u : {u : E d // u ∈ U} => u.1)
    (fun u => hU u.1 u.2)
  let w : {p : E d × E d // p ∈ P} → E d := fun p =>
    f p.1.1 • p.1.2 - f p.1.2 • p.1.1
  have hw (p : {p : E d × E d // p ∈ P}) : w p ≠ 0 := by
    by_contra hz
    have hfu : f p.1.1 ≠ 0 := hf ⟨p.1.1, hPfirst p.1 p.2⟩
    have hrel : (-f p.1.2) • p.1.1 + f p.1.1 • p.1.2 = 0 := by
      calc
        (-f p.1.2) • p.1.1 + f p.1.1 • p.1.2 =
            f p.1.1 • p.1.2 - f p.1.2 • p.1.1 := by module
        _ = w p := rfl
        _ = 0 := hz
    have hzero := (LinearIndependent.pair_iff.mp (hPind p.1 p.2))
      (-f p.1.2) (f p.1.1) hrel
    exact hfu hzero.2
  letI : Fintype {p : E d × E d // p ∈ P} := Fintype.ofFinset P (by simp)
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (M := E d) w hw
  let e0 : E 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : E 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let A : E d →ₗ[ℝ] E 2 := {
    toFun := fun x => WithLp.toLp 2 ![f x, g x]
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp
    map_smul' := by
      intro a x
      ext i
      fin_cases i <;> simp
  }
  have hA_apply (x : E d) : A x = f x • e0 + g x • e1 := by
    ext i
    fin_cases i <;> simp [A, e0, e1]
  have he01 : LinearIndependent ℝ ![e0, e1] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrArg (fun v : E 2 => v 0) hab
    have h1 := congrArg (fun v : E 2 => v 1) hab
    constructor
    · simpa [e0, e1] using h0
    · simpa [e0, e1] using h1
  have hdet (p : {p : E d × E d // p ∈ P}) :
      f p.1.1 * g p.1.2 ≠ g p.1.1 * f p.1.2 := by
    have hwg := hg p
    have hEval : g (w p) = f p.1.1 * g p.1.2 - f p.1.2 * g p.1.1 := by
      simp [w, map_sub, map_smul, mul_comm]
    have hne : f p.1.1 * g p.1.2 - f p.1.2 * g p.1.1 ≠ 0 := by
      simpa only [← hEval] using hwg
    intro heq
    apply hne
    rw [heq, mul_comm (f p.1.2) (g p.1.1)]
    exact sub_self _
  have hpair (p : {p : E d × E d // p ∈ P}) :
      LinearIndependent ℝ ![A p.1.1, A p.1.2] := by
    rw [hA_apply, hA_apply, LinearIndependent.pair_add_smul_add_smul_iff]
    exact ⟨he01, hdet p⟩
  refine ⟨A, ?_, ?_⟩
  · intro u hu hzero
    have hcoord : f u = 0 := by
      have h := congrArg (fun v : E 2 => v 0) hzero
      simpa [A] using h
    exact hf ⟨u, hu⟩ hcoord
  · intro p hp
    exact hpair ⟨p, hp⟩
theorem aux608_vsub_pair_independent_iff_not_collinear {d : ℕ} {x y z : E d} :
    LinearIndependent ℝ ![y - x, z - x] ↔
      ¬ Collinear ℝ ({x, y, z} : Set (E d)) := by
  let p : Fin 3 → E d := ![x, y, z]
  let f : Fin 2 → {i : Fin 3 // i ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Fin.succ_injective 2
      exact congrArg Subtype.val hij
    · intro i
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero i.2
      exact ⟨j, Subtype.ext hj⟩
  let e : Fin 2 ≃ {i : Fin 3 // i ≠ 0} := Equiv.ofBijective f hf
  have hfun :
      (fun i : Fin 2 => p (e i).1 -ᵥ p 0) = ![y - x, z - x] := by
    funext i
    fin_cases i <;> simp [p, e, f]
  calc
    LinearIndependent ℝ ![y - x, z - x] ↔
        LinearIndependent ℝ (fun i : {i : Fin 3 // i ≠ 0} => p i.1 -ᵥ p 0) :=
      linearIndependent_equiv' (e := e)
        (f := fun i : {i : Fin 3 // i ≠ 0} => p i.1 -ᵥ p 0)
        (g := ![y - x, z - x]) hfun
    _ ↔ AffineIndependent ℝ p :=
      (affineIndependent_iff_linearIndependent_vsub (k := ℝ) p 0).symm
    _ ↔ ¬ Collinear ℝ ({x, y, z} : Set (E d)) := by
      simpa [p] using (affineIndependent_iff_not_collinear_set (k := ℝ)
        (p₁ := x) (p₂ := y) (p₃ := z))
theorem aux608_collinear_of_mem_affineSubspace_finrank_one {x y z : E 2}
    (H : AffineSubspace ℝ (E 2)) (hH : Module.finrank ℝ H.direction = 1)
    (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) :
    Collinear ℝ ({x, y, z} : Set (E 2)) := by
  rw [collinear_iff_finrank_le_one]
  have hspan : vectorSpan ℝ ({x, y, z} : Set (E 2)) ≤ H.direction := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ
      (show x ∈ ({x, y, z} : Set (E 2)) by simp)]
    apply Submodule.span_le.2
    rintro v ⟨p, hp, rfl⟩
    have hp' : p = x ∨ p = y ∨ p = z := by simpa using hp
    rcases hp' with rfl | rfl | rfl
    · simp
    · exact AffineSubspace.vsub_mem_direction hy hx
    · exact AffineSubspace.vsub_mem_direction hz hx
  calc
    Module.finrank ℝ (vectorSpan ℝ ({x, y, z} : Set (E 2))) ≤
        Module.finrank ℝ H.direction := Submodule.finrank_mono hspan
    _ = 1 := hH
theorem finite_generic_projection (d : ℕ) (X : Finset (E d)) (L : Finset (Line d)) :
    ∃ A : E d →ₗ[ℝ] E 2,
      Set.InjOn A (X : Set (E d)) ∧
      (∀ l ∈ L, Module.finrank ℝ (l.1.map A.toAffineMap).direction = 1) ∧
      (∀ l ∈ L, ∀ l' ∈ L, l.1.map A.toAffineMap = l'.1.map A.toAffineMap → l = l') ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
        ¬ Collinear ℝ ({x, y, z} : Set (E d)) →
          ¬ Collinear ℝ ({A x, A y, A z} : Set (E 2))) := by
  classical
  let base (l : Line d) : E d := Classical.choose l.2.1
  have hbase (l : Line d) : base l ∈ l.1 := Classical.choose_spec l.2.1
  have hdirRankPos (l : Line d) : 0 < Module.finrank ℝ l.1.direction := by
    rw [l.2.2]
    omega
  let dirSubtype (l : Line d) : l.1.direction :=
    Classical.choose ((Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
      (M := l.1.direction)).mp (hdirRankPos l))
  let dir (l : Line d) : E d := dirSubtype l
  have hdirMem (l : Line d) : dir l ∈ l.1.direction := (dirSubtype l).property
  have hdirNe (l : Line d) : dir l ≠ 0 :=
    fun h => Classical.choose_spec ((Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
      (M := l.1.direction)).mp (hdirRankPos l)) (Subtype.ext h)
  have hpairEscape (p : {p : Line d × Line d // p ∈ L.offDiag}) :
      ∃ q : E d, q ∈ p.1.2.1 ∧ q ∉ p.1.1.1 := by
    have hp := Finset.mem_offDiag.mp p.2
    have hnotle : ¬ p.1.2.1 ≤ p.1.1.1 := by
      intro hle
      have hdle : p.1.2.1.direction ≤ p.1.1.1.direction :=
        AffineSubspace.direction_le hle
      have hd : p.1.2.1.direction = p.1.1.1.direction := by
        apply Submodule.eq_of_le_of_finrank_eq hdle
        rw [p.1.2.2.2, p.1.1.2.2]
      have heq : p.1.2.1 = p.1.1.1 :=
        AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hd p.1.2.2.1 hle
      exact hp.2.2 (Subtype.ext heq.symm)
    have hnotSub : ¬ (p.1.2.1 : Set (E d)) ⊆ p.1.1.1 := by
      intro hsub
      apply hnotle
      exact hsub
    exact Set.not_subset.mp hnotSub
  let pairWitness (p : {p : Line d × Line d // p ∈ L.offDiag}) : E d :=
    Classical.choose (hpairEscape p)
  have hpairWitness (p : {p : Line d × Line d // p ∈ L.offDiag}) :
      pairWitness p ∈ p.1.2.1 ∧ pairWitness p ∉ p.1.1.1 :=
    Classical.choose_spec (hpairEscape p)
  let endpoint (l : Line d) : E d := dir l +ᵥ base l
  let Z : Finset (E d) :=
    (((X ∪ L.image base) ∪ L.image endpoint) ∪ L.offDiag.attach.image pairWitness)
  have hXZ (x : E d) (hx : x ∈ X) : x ∈ Z := by
    simp [Z, hx]
  have hbaseZ (l : Line d) (hl : l ∈ L) : base l ∈ Z := by
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨l, hl, rfl⟩
  have hendZ (l : Line d) (hl : l ∈ L) : endpoint l ∈ Z := by
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨l, hl, rfl⟩
  have hpairWitnessZ (p : {p : Line d × Line d // p ∈ L.offDiag}) :
      pairWitness p ∈ Z := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨p, Finset.mem_attach L.offDiag p, rfl⟩
  let U : Finset (E d) := Z.offDiag.image (fun p => p.1 - p.2)
  let triples : Finset (E d × (E d × E d)) :=
    (Z ×ˢ (Z ×ˢ Z)).filter (fun p =>
      ¬ Collinear ℝ ({p.1, p.2.1, p.2.2} : Set (E d)))
  let P : Finset (E d × E d) := triples.image (fun p =>
    (p.2.1 - p.1, p.2.2 - p.1))
  have hU (u : E d) (hu : u ∈ U) : u ≠ 0 := by
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    exact sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2
  have hPfirst (p : E d × E d) (hp : p ∈ P) : p.1 ∈ U := by
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    have hncol := (Finset.mem_filter.mp ht).2
    have hpnts := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
    have hpnts' := Finset.mem_product.mp hpnts.2
    have hxy : t.1 ≠ t.2.1 := ne₁₂_of_not_collinear hncol
    apply Finset.mem_image.mpr
    refine ⟨(t.2.1, t.1), Finset.mem_offDiag.mpr ?_, rfl⟩
    exact ⟨hpnts'.1, hpnts.1, hxy.symm⟩
  have hPind (p : E d × E d) (hp : p ∈ P) :
    LinearIndependent ℝ ![p.1, p.2] := by
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    exact (aux608_vsub_pair_independent_iff_not_collinear (d := d) (x := t.1)
      (y := t.2.1) (z := t.2.2)).2 (Finset.mem_filter.mp ht).2
  obtain ⟨A, hUmap, hPmap⟩ := aux608_generic_linear_map_for_pairs U P hU hPfirst hPind
  have hAinjZ : Set.InjOn A (Z : Set (E d)) := by
    intro x hx y hy hxy
    by_contra hne
    have hdiff : x - y ∈ U := by
      apply Finset.mem_image.mpr
      exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
    exact hUmap (x - y) hdiff (by rw [map_sub, hxy, sub_self])
  have hpreserveZ : ∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z,
      ¬ Collinear ℝ ({x, y, z} : Set (E d)) →
        ¬ Collinear ℝ ({A x, A y, A z} : Set (E 2)) := by
    intro x hx y hy z hz hncol hcol
    have hp : (y - x, z - x) ∈ P := by
      apply Finset.mem_image.mpr
      refine ⟨(x, (y, z)), Finset.mem_filter.mpr ?_, rfl⟩
      exact ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩, hncol⟩
    have hLI := hPmap (y - x, z - x) hp
    have hLI' : LinearIndependent ℝ ![A y - A x, A z - A x] := by
      simpa only [map_sub] using hLI
    exact (aux608_vsub_pair_independent_iff_not_collinear (d := 2) (x := A x)
      (y := A y) (z := A z)).1 hLI' hcol
  have hLineRank (l : Line d) (hl : l ∈ L) :
      Module.finrank ℝ (l.1.map A.toAffineMap).direction = 1 := by
    have hdirMap : A (dir l) ∈ (l.1.map A.toAffineMap).direction := by
      rw [AffineSubspace.map_direction]
      exact ⟨dir l, hdirMem l, rfl⟩
    have hdirMapNe : A (dir l) ≠ 0 := by
      intro hzero
      have heq : A (endpoint l) = A (base l) := by
        simp [endpoint, map_add, hzero]
      have hpoint : endpoint l = base l := hAinjZ (hendZ l hl) (hbaseZ l hl) heq
      have hz := congrArg (fun x : E d => x - base l) hpoint
      exact hdirNe l (by simpa [endpoint] using hz)
    have hle : Module.finrank ℝ (l.1.map A.toAffineMap).direction ≤ 1 := by
      rw [AffineSubspace.map_direction]
      exact (Submodule.finrank_map_le A l.1.direction).trans_eq l.2.2
    have hpos : 0 < Module.finrank ℝ (l.1.map A.toAffineMap).direction :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
        (M := (l.1.map A.toAffineMap).direction)).2
        ⟨⟨A (dir l), hdirMap⟩, by simpa using hdirMapNe⟩
    omega
  have hLines : ∀ l ∈ L, ∀ l' ∈ L,
      l.1.map A.toAffineMap = l'.1.map A.toAffineMap → l = l' := by
    intro l hl l' hl' hmap
    by_contra hne
    have hp : (l, l') ∈ L.offDiag := Finset.mem_offDiag.mpr ⟨hl, hl', hne⟩
    let p : {p : Line d × Line d // p ∈ L.offDiag} := ⟨(l, l'), hp⟩
    let q := pairWitness p
    have hq := hpairWitness p
    have hbaseLine : base l ∈ l.1 := hbase l
    have hendLine : endpoint l ∈ l.1 := by
      exact AffineSubspace.vadd_mem_of_mem_direction (hdirMem l) hbaseLine
    have hqLine : q ∈ l'.1 := hq.1
    have hqNotLine : q ∉ l.1 := hq.2
    have hbaseNeEnd : base l ≠ endpoint l := by
      intro heq
      have hz := congrArg (fun x : E d => x - base l) heq
      exact hdirNe l (by simpa [endpoint] using hz.symm)
    have hnotcol : ¬ Collinear ℝ ({base l, endpoint l, q} : Set (E d)) := by
      intro hc
      have hqSpan := hc.mem_affineSpan_of_mem_of_ne
        (p₁ := base l) (p₂ := endpoint l) (p₃ := q)
        (by simp) (by simp) (by simp) hbaseNeEnd
      have hspanLe : line[ℝ, base l, endpoint l] ≤ l.1 :=
        affineSpan_pair_le_of_mem_of_mem hbaseLine hendLine
      exact hqNotLine (hspanLe hqSpan)
    have hnotcolImg := hpreserveZ (base l) (hbaseZ l hl) (endpoint l) (hendZ l hl)
      q (hpairWitnessZ p) hnotcol
    have hm₁ : A (base l) ∈ l.1.map A.toAffineMap :=
      AffineSubspace.mem_map_of_mem A.toAffineMap hbaseLine
    have hm₂ : A (endpoint l) ∈ l.1.map A.toAffineMap :=
      AffineSubspace.mem_map_of_mem A.toAffineMap hendLine
    have hm₃' : A q ∈ l'.1.map A.toAffineMap :=
      AffineSubspace.mem_map_of_mem A.toAffineMap hqLine
    have hm₃ : A q ∈ l.1.map A.toAffineMap := by rw [hmap]; exact hm₃'
    have hcolImg := aux608_collinear_of_mem_affineSubspace_finrank_one
      (l.1.map A.toAffineMap) (hLineRank l hl) hm₁ hm₂ hm₃
    exact hnotcolImg hcolImg
  refine ⟨A, ?_, hLineRank, hLines, ?_⟩
  · intro x hx y hy hxy
    exact hAinjZ (hXZ x hx) (hXZ y hy) hxy
  · intro x hx y hy z hz hncol
    exact hpreserveZ x (hXZ x hx) y (hXZ y hy) z (hXZ z hz) hncol
theorem two_point_incidence_bound : ∃ K : ℝ, 0 < K ∧
    ∀ (α β : Type) (A : Finset α) (B : Finset β) (edges : Finset (α × β)),
      (∀ ab ∈ edges, ab.1 ∈ A ∧ ab.2 ∈ B) →
      (∀ T : Finset α, T ⊆ A → T.card = 2 →
        (B.filter (fun b => ∀ a ∈ T, (a, b) ∈ edges)).card ≤ 1) →
      (edges.card : ℝ) ≤ K * ((A.card : ℝ) * Real.sqrt B.card + B.card) := by
  classical
  refine ⟨1, by norm_num, ?_⟩
  intro α β A B edges hedge hK
  let N : β → Finset α := fun b => A.filter (fun a => (a, b) ∈ edges)
  let d : β → ℕ := fun b => (N b).card
  have hsumEdges : edges.card = ∑ a ∈ A, (B.filter (fun b => (a, b) ∈ edges)).card := by
    have hmap : Set.MapsTo Prod.fst (edges : Set (α × β)) A := by
      intro ab hab
      exact (hedge ab hab).1
    have hfib (a : α) :
        (edges.filter (fun ab => ab.1 = a)).card =
          (B.filter (fun b => (a, b) ∈ edges)).card := by
      apply Finset.card_bij (fun ab _ => ab.2)
      · intro ab hab
        rcases ab with ⟨a', b⟩
        simp only [Finset.mem_filter, Prod.fst] at hab
        rcases hab with ⟨hab, ha⟩
        subst a'
        have hb := hedge (a, b) hab
        simp only [Finset.mem_filter, Prod.snd, Prod.fst]
        exact ⟨hb.2, hab⟩
      · intro ab hab ab' hab' heq
        rcases ab with ⟨a₁, b₁⟩
        rcases ab' with ⟨a₂, b₂⟩
        simp only [Finset.mem_filter, Prod.fst] at hab hab'
        rcases hab with ⟨_, ha₁⟩
        rcases hab' with ⟨_, ha₂⟩
        simp only [Prod.snd] at heq
        exact Prod.ext (ha₁.trans ha₂.symm) heq
      · intro b hb
        simp only [Finset.mem_filter, Prod.fst, Prod.snd] at hb
        rcases hb with ⟨hbB, hab⟩
        exact ⟨(a, b), by simp [hab], rfl⟩
    calc
      edges.card = ∑ a ∈ A, (edges.filter (fun ab => ab.1 = a)).card :=
        Finset.card_eq_sum_card_fiberwise hmap
      _ = _ := by simp_rw [hfib]
  have hdoubleEdges :
      (∑ a ∈ A, (B.filter (fun b => (a, b) ∈ edges)).card) =
        ∑ b ∈ B, (N b).card := by
    simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow, N] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := A) (t := B) (r := fun a b => (a, b) ∈ edges))
  have hsum : edges.card = ∑ b ∈ B, (d b) := by
    rw [hsumEdges, hdoubleEdges]
  have hpairFilter (b : β) :
      ((A.offDiag).filter (fun p => (p.1, b) ∈ edges ∧ (p.2, b) ∈ edges)).card =
        (N b).offDiag.card := by
    congr 1
    ext p
    simp [N, Finset.mem_offDiag, and_assoc, and_left_comm, and_comm]
  have hdoublePairs :
      (∑ b ∈ B,
        ((A.offDiag).filter (fun p => (p.1, b) ∈ edges ∧ (p.2, b) ∈ edges)).card) =
      ∑ p ∈ A.offDiag,
        (B.filter (fun b => (p.1, b) ∈ edges ∧ (p.2, b) ∈ edges)).card := by
    simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := B) (t := A.offDiag)
        (r := fun b p => (p.1, b) ∈ edges ∧ (p.2, b) ∈ edges))
  have hcommon (p : α × α) (hp : p ∈ A.offDiag) :
      (B.filter (fun b => (p.1, b) ∈ edges ∧ (p.2, b) ∈ edges)).card ≤ 1 := by
    have hp' := Finset.mem_offDiag.mp hp
    let T : Finset α := {p.1, p.2}
    have hT : T ⊆ A := by
      intro a ha
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hp'.1
      · exact hp'.2.1
    have hTc : T.card = 2 := by simp [T, hp'.2.2]
    have hbound := hK T hT hTc
    apply le_trans ?_ hbound
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    rcases hb with ⟨hbB, h₁, h₂⟩
    refine ⟨hbB, ?_⟩
    intro a ha
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact h₁
    · exact h₂
  have hpairNat :
      (∑ b ∈ B, (N b).offDiag.card) ≤ A.offDiag.card := by
    calc
      _ = ∑ b ∈ B,
          ((A.offDiag).filter (fun p => (p.1, b) ∈ edges ∧ (p.2, b) ∈ edges)).card := by
            apply Finset.sum_congr rfl
            intro b hb
            exact (hpairFilter b).symm
      _ = ∑ p ∈ A.offDiag,
          (B.filter (fun b => (p.1, b) ∈ edges ∧ (p.2, b) ∈ edges)).card := hdoublePairs
      _ ≤ ∑ _ ∈ A.offDiag, 1 := by
            apply Finset.sum_le_sum
            intro p hp
            exact hcommon p hp
      _ = A.offDiag.card := by simp
  have hsumReal : (edges.card : ℝ) = ∑ b ∈ B, (d b : ℝ) := by
    rw [hsum, Nat.cast_sum]
  have hpairReal :
      (∑ b ∈ B, ((d b : ℝ) ^ 2 - (d b : ℝ))) ≤
        (A.card : ℝ) ^ 2 - (A.card : ℝ) := by
    have hcast :
        (∑ b ∈ B, ((N b).offDiag.card : ℝ)) ≤ (A.offDiag.card : ℝ) := by
      exact_mod_cast hpairNat
    have hcastOff (S : Finset α) :
        (S.offDiag.card : ℝ) = (S.card : ℝ) ^ 2 - S.card := by
      have hle : S.card ≤ S.card * S.card := Nat.le_mul_self _
      rw [Finset.offDiag_card, Nat.cast_sub hle]
      simp [Nat.cast_mul, pow_two]
    calc
      _ = ∑ b ∈ B, ((N b).offDiag.card : ℝ) := by
        apply Finset.sum_congr rfl
        intro b hb
        simpa only [d] using (hcastOff (N b)).symm
      _ ≤ (A.offDiag.card : ℝ) := hcast
      _ = _ := hcastOff A
  have hm : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hn : 0 ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have hcs :
      (∑ b ∈ B, (d b : ℝ)) ^ 2 ≤
        (B.card : ℝ) * ∑ b ∈ B, (d b : ℝ) ^ 2 := by
    simpa using
      (Finset.sum_mul_sq_le_sq_mul_sq B (fun _ : β => (1 : ℝ)) (fun b => (d b : ℝ)))
  have hsumSq :
      (∑ b ∈ B, (d b : ℝ) ^ 2) ≤ (A.card : ℝ) ^ 2 + (edges.card : ℝ) := by
    calc
      _ = (∑ b ∈ B, ((d b : ℝ) ^ 2 - (d b : ℝ))) + ∑ b ∈ B, (d b : ℝ) := by
        rw [← Finset.sum_add_distrib]
        congr 1
        ext b
        ring
      _ ≤ ((A.card : ℝ) ^ 2 - (A.card : ℝ)) + (edges.card : ℝ) := by
        exact add_le_add hpairReal (by rw [hsumReal])
      _ ≤ (A.card : ℝ) ^ 2 + (edges.card : ℝ) := by nlinarith
  have he : 0 ≤ (edges.card : ℝ) := Nat.cast_nonneg _
  have hfinal : (edges.card : ℝ) ≤ (A.card : ℝ) * Real.sqrt B.card + B.card := by
    by_contra hnot
    have hgt : (A.card : ℝ) * Real.sqrt B.card + B.card < edges.card := lt_of_not_ge hnot
    let v : ℝ := (A.card : ℝ) * Real.sqrt B.card
    have hv : 0 ≤ v := mul_nonneg hm (Real.sqrt_nonneg _)
    have hroot : (Real.sqrt (B.card : ℝ)) ^ 2 = (B.card : ℝ) := Real.sq_sqrt hn
    have hcs' : (edges.card : ℝ) ^ 2 ≤
        (B.card : ℝ) * ((A.card : ℝ) ^ 2 + (edges.card : ℝ)) := by
      calc
        (edges.card : ℝ) ^ 2 = (∑ b ∈ B, (d b : ℝ)) ^ 2 := by rw [hsumReal]
        _ ≤ (B.card : ℝ) * ∑ b ∈ B, (d b : ℝ) ^ 2 := hcs
        _ ≤ (B.card : ℝ) * ((A.card : ℝ) ^ 2 + (edges.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsumSq hn
    have hprodUpper : (edges.card : ℝ) * ((edges.card : ℝ) - B.card) ≤
        (B.card : ℝ) * (A.card : ℝ) ^ 2 := by nlinarith [hcs']
    have hEgtV : v < (edges.card : ℝ) := by
      dsimp [v] at *
      linarith [hgt, hn]
    have hGap : v < (edges.card : ℝ) - B.card := by
      dsimp [v] at *
      linarith [hgt]
    have hvSq : v ^ 2 = (B.card : ℝ) * (A.card : ℝ) ^ 2 := by
      dsimp [v]
      rw [mul_pow, hroot]
      ring
    have hprodLower : v ^ 2 <
        (edges.card : ℝ) * ((edges.card : ℝ) - B.card) := by
      by_cases hv0 : v = 0
      · have hEpos : 0 < (edges.card : ℝ) := by linarith
        have hGapPos : 0 < (edges.card : ℝ) - B.card := by linarith
        rw [hv0]
        nlinarith [mul_pos hEpos hGapPos]
      · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
        have hepos : 0 < (edges.card : ℝ) := lt_trans hvpos hEgtV
        calc
          v ^ 2 = v * v := by ring
          _ < (edges.card : ℝ) * v := mul_lt_mul_of_pos_right hEgtV hvpos
          _ < (edges.card : ℝ) * ((edges.card : ℝ) - B.card) :=
            mul_lt_mul_of_pos_left hGap hepos
    nlinarith [hprodUpper, hprodLower, hvSq]
  simpa using hfinal
theorem line_relationMass (X : Finset (E 2)) (L : Finset (Line 2)) :
    relationMass X L (fun x l => x ∈ l.1) = (incidences X L:ℝ) := by
  rw [relationMass_sum_card]
  simp [incidences,lineMultiplicity]
theorem two_points_line_set_bound (U : Finset (E 2)) (hU : U.card = 2) :
    FiniteCardBound {l : Line 2 | (U:Set (E 2)) ⊆ l.1} 1 := by
  have hss : {l : Line 2 | (U:Set (E 2)) ⊆ l.1}.Subsingleton := by
    intro l hl l' hl'
    by_contra hne
    have hi := affine_lines_intersection_bound 2 l l' hne
    have hb := finset_card_le_ncard U _ hi.1 (fun x hx => ⟨hl hx,hl' hx⟩)
    have hr : (U.card:ℝ) ≤ 1 := (Nat.cast_le.mpr hb).trans hi.2
    rw [hU] at hr
    norm_num at hr
  exact ⟨hss.finite,by exact_mod_cast (Set.ncard_le_one hss.finite).mpr hss⟩
set_option maxHeartbeats 1000000 in
theorem line_cell_mass_bound : ∃ K : ℝ,0 < K ∧
    ∀ (X : Finset (E 2)) (L : Finset (Line 2)),
      relationMass X L (fun x l => x ∈ l.1) ≤ K*((X.card:ℝ)*Real.sqrt L.card+L.card) := by
  obtain ⟨K,hK,hbound⟩ := two_point_incidence_bound
  refine ⟨K,hK,?_⟩
  intro X L
  letI : DecidableEq (E 2 × Line 2) := Classical.decEq _
  let edges := relationEdges X L (fun x l => x ∈ l.1)
  rw [relationMass_edges]
  apply hbound (E 2) (Line 2) X L edges
  · intro ab hab
    exact Finset.mem_product.mp (Finset.mem_filter.mp hab).1
  · intro U hUX hU
    have hlines := two_points_line_set_bound U hU
    let B := L.filter (fun l => ∀ x ∈ U,(x,l) ∈ edges)
    have hsub : (B:Set (Line 2)) ⊆ {l : Line 2 | (U:Set (E 2)) ⊆ l.1} := by
      intro l hl x hx
      exact (Finset.mem_filter.mp ((Finset.mem_filter.mp hl).2 x hx)).2
    have hcard := finset_card_le_ncard B _ hlines.1 hsub
    have hreal : (B.card:ℝ) ≤ 1 := (Nat.cast_le.mpr hcard).trans hlines.2
    have hn : B.card ≤ 1 := Nat.cast_le.mp (by simpa using hreal : (B.card:ℝ) ≤ (1:ℕ))
    convert hn using 1
    congr 1
    ext l
    simp only [B,Finset.mem_filter]
theorem line_boundary_mass (f : Poly 2) (X : Finset (E 2)) (L : Finset (Line 2))
    (hL : ∀ l ∈ L,¬onPolynomial f l) :
    relationMass (pointsIn X (zeroSet f)) L (fun x l => x ∈ l.1) ≤
      (L.card:ℝ)*((f.totalDegree:ℝ)+1) := by
  rw [relationMass_pointsIn]
  calc
    _ ≤ ∑ _l ∈ L,((f.totalDegree:ℝ)+1) := by
      apply Finset.sum_le_sum
      intro l hl
      let S := pointsIn X (zeroSet f ∩ (l.1:Set (E 2)))
      have hS : ∀ x ∈ S,x ∈ l.1 ∧ evalR f x = 0 := by
        intro x hx
        have hxin := (mem_pointsIn X _ x).mp hx
        exact ⟨hxin.2.2,hxin.2.1⟩
      have hn : S.card ≤ f.totalDegree := by
        by_contra hnot
        exact hL l hl (polynomial_line_zeros 2 f l S hS (by omega))
      have hnr : (S.card:ℝ) ≤ f.totalDegree := Nat.cast_le.mpr hn
      change (S.card:ℝ) ≤ (f.totalDegree:ℝ)+1
      linarith
    _ = _ := by simp;ring
theorem line_partition_construct : ∃ K : ℝ, 0 < K ∧
    ∀ (X : Finset (E 2)) (C : Finset (Line 2)) (r : ℕ), 1 ≤ r →
      (incidences X C:ℝ) ≤ K*((X.card:ℝ)*Real.sqrt C.card/Real.sqrt r+
        (C.card:ℝ)*r+X.card+(r:ℝ)^2) := by
  obtain ⟨p,hp,hpart⟩ := ci_partition_dim 2 (by norm_num)
  obtain ⟨k,hk,hcell⟩ := line_cell_mass_bound
  let D := p+1
  let H := p*Real.sqrt D*Real.sqrt p
  let K := k*H+(k+1)*D+1+p^2
  have hD : 0 < D := by dsimp [D]; linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro X C r hr
  have hrone : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrpos : (0:ℝ) < r := by positivity
  obtain ⟨fs,cells,hf,hdeg,hcard,hcells,hdisj,hcover,hline⟩ := hpart X r hr
  let f := fs.prod
  let C₀ := C.filter (fun c => onPolynomial f c)
  let C₁ := C.filter (fun c => ¬ onPolynomial f c)
  let a : Set (E 2) → ℝ := fun R => (pointsIn X R).card
  let b : Set (E 2) → ℝ := fun R => (C₁.filter (fun c => (R ∩ (c.1:Set (E 2))).Nonempty)).card
  have hC₁ : ∀ c ∈ C₁, ¬ onPolynomial f c := fun c hc => (Finset.mem_filter.mp hc).2
  have hC₁card : (C₁.card:ℝ) ≤ C.card := by exact_mod_cast Finset.card_filter_le C (fun c => ¬onPolynomial f c)
  have hcross : (f.totalDegree:ℝ)+1 ≤ D*r := by dsimp [D]; dsimp [f]; nlinarith
  have hsum : (∑ R ∈ cells, b R) ≤ D*(C.card:ℝ)*r := by
    have hswap := relationMass_swap cells C₁ (fun R c => (R ∩ (c.1:Set (E 2))).Nonempty)
    rw [relationMass_sum_card, relationMass_sum_card] at hswap
    have hc : (∑ R ∈ cells, b R) ≤ (C₁.card:ℝ)*((f.totalDegree:ℝ)+1) := by
      rw [show (∑ R ∈ cells,b R) = ∑ c ∈ C₁, ((cells.filter (fun R => (R ∩ (c.1:Set (E 2))).Nonempty)).card:ℝ) from hswap]
      calc
        _ ≤ ∑ _c ∈ C₁, ((f.totalDegree:ℝ)+1) := by
          apply Finset.sum_le_sum
          intro c hc
          exact_mod_cast hline c (hC₁ c hc)
        _ = _ := by simp; ring
    calc
      _ ≤ (C₁.card:ℝ)*((f.totalDegree:ℝ)+1) := hc
      _ ≤ (C.card:ℝ)*(D*r) := mul_le_mul hC₁card hcross (by positivity) (by positivity)
      _ = _ := by ring
  have hweighted : (∑ R ∈ cells, a R*Real.sqrt (b R)) ≤
      H*(X.card:ℝ)*Real.sqrt C.card/Real.sqrt r :=
    partition_sqrt_sum cells a b p D X.card C.card r hp.le hD.le (by positivity) (by positivity) hrpos
      (fun R hR => ⟨Nat.cast_nonneg _,(hcells R hR).2.2⟩)
      (fun R _ => Nat.cast_nonneg _) hcard hsum
  have hcellSum : (∑ R ∈ cells, relationMass (pointsIn X R) C₁ (fun x c => x ∈ c.1)) ≤
      k*(H*(X.card:ℝ)*Real.sqrt C.card/Real.sqrt r+D*(C.card:ℝ)*r) := by
    calc
      _ ≤ ∑ R ∈ cells, k*(a R*Real.sqrt (b R)+b R) := by
        apply Finset.sum_le_sum
        intro R hR
        rw [relationMass_restrict_right (pointsIn X R) C₁ (fun x c => x ∈ c.1)
          (fun c => (R ∩ (c.1:Set (E 2))).Nonempty) (by
            intro x hx c hc hxc
            exact ⟨x,(Finset.mem_filter.mp hx).2,hxc⟩)]
        exact hcell _ _
      _ = k*((∑ R ∈ cells,a R*Real.sqrt (b R))+(∑ R ∈ cells,b R)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hweighted hsum) hk.le
  have houtside : relationMass (pointsIn X (zeroSet f)ᶜ) C₁ (fun x c => x ∈ c.1) ≤
      k*(H*(X.card:ℝ)*Real.sqrt C.card/Real.sqrt r+D*(C.card:ℝ)*r) := by
    apply (relationMass_cover _ _ _ cells (fun R => pointsIn X R) ?_).trans hcellSum
    intro x hx
    have hxX : x ∈ X := (mem_pointsIn X _ x).mp hx |>.1
    have hxoff : x ∈ (zeroSet f)ᶜ := (mem_pointsIn X _ x).mp hx |>.2
    rw [← hcover] at hxoff
    obtain ⟨R,hR,hxR⟩ := (by simpa using hxoff : ∃ R ∈ cells,x ∈ R)
    exact ⟨R,hR,Finset.mem_filter.mpr ⟨hxX,hxR⟩⟩
  have hboundary : relationMass (pointsIn X (zeroSet f)) C₁ (fun x c => x ∈ c.1) ≤ D*(C.card:ℝ)*r := by
    calc
      _ ≤ (C₁.card:ℝ)*((f.totalDegree:ℝ)+1) := line_boundary_mass f X C₁ hC₁
      _ ≤ (C.card:ℝ)*(D*r) := mul_le_mul hC₁card hcross (by positivity) (by positivity)
      _ = _ := by ring
  have hcontained : relationMass X C₀ (fun x c => x ∈ c.1) ≤ X.card+p^2*(r:ℝ)^2 := by
    have hc := planar_contained_line_incidence f hf X C₀ (fun c hc => (Finset.mem_filter.mp hc).2)
    have hd : (f.totalDegree:ℝ)^2 ≤ p^2*(r:ℝ)^2 := by
      have hd := hdeg
      change (f.totalDegree:ℝ) ≤ p*r at hd
      nlinarith [show (0:ℝ) ≤ (f.totalDegree:ℝ) from Nat.cast_nonneg _]
    linarith
  have htotal : (incidences X C:ℝ) ≤
      k*H*((X.card:ℝ)*Real.sqrt C.card/Real.sqrt r)+
      (k+1)*D*((C.card:ℝ)*r)+(X.card:ℝ)+p^2*(r:ℝ)^2 := by
    have hsplit := relationMass_split_right X C (fun x c => x ∈ c.1) (fun c => onPolynomial f c)
    have hsplitX := relationMass_split_left X C₁ (fun x c => x ∈ c.1) (fun x => x ∈ zeroSet f)
    rw [line_relationMass] at hsplit
    change (incidences X C:ℝ) = relationMass X C₀ (fun x c => x ∈ c.1)+relationMass X C₁ (fun x c => x ∈ c.1) at hsplit
    have hcomp : X.filter (fun x => x ∉ zeroSet f) = pointsIn X (zeroSet f)ᶜ := by
      ext x; simp [pointsIn]
    rw [hcomp] at hsplitX
    change relationMass X C₁ (fun x c => x ∈ c.1) = relationMass (pointsIn X (zeroSet f)) C₁ (fun x c => x ∈ c.1)+
      relationMass (pointsIn X (zeroSet f)ᶜ) C₁ (fun x c => x ∈ c.1) at hsplitX
    calc
      _ = relationMass X C₀ (fun x c => x ∈ c.1) +
          (relationMass (pointsIn X (zeroSet f)) C₁ (fun x c => x ∈ c.1) +
           relationMass (pointsIn X (zeroSet f)ᶜ) C₁ (fun x c => x ∈ c.1)) := by
        rw [hsplit,hsplitX]
      _ ≤ ((X.card:ℝ)+p^2*(r:ℝ)^2) +
          (D*(C.card:ℝ)*r+k*(H*(X.card:ℝ)*Real.sqrt C.card/Real.sqrt r+D*(C.card:ℝ)*r)) :=
        (add_le_add) hcontained (add_le_add hboundary houtside)
      _ = _ := by ring
  have hnonD : 0 ≤ (k+1)*D := by positivity
  have hnonH : 0 ≤ k*H := by positivity
  have hcoeff₁ : k*H ≤ K := by dsimp [K]; nlinarith [sq_nonneg p]
  have hcoeff₂ : (k+1)*D ≤ K := by dsimp [K]; nlinarith [sq_nonneg p]
  have hcoeff₃ : (1:ℝ) ≤ K := by dsimp [K]; nlinarith [sq_nonneg p]
  have hcoeff₄ : p^2 ≤ K := by dsimp [K]; linarith
  apply htotal.trans
  calc
    _ ≤ K*((X.card:ℝ)*Real.sqrt C.card/Real.sqrt r)+
        K*((C.card:ℝ)*r)+K*(X.card:ℝ)+K*(r:ℝ)^2 := by
          gcongr
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) hcoeff₃
    _ = _ := by ring
theorem line_partition_estimate : ∃ K : ℝ, 0 < K ∧
    ∀ (X : Finset (E 2)) (L : Finset (Line 2)) (r : ℕ), 1 ≤ r →
      (incidences X L : ℝ) ≤ K *
        ((X.card : ℝ) * Real.sqrt L.card / Real.sqrt r +
          (L.card : ℝ) * r + X.card + (r : ℝ) ^ 2) := by
  exact line_partition_construct
theorem ci_st_planar : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Finset (E 2)) (L : Finset (Line 2)),
      (incidences X L : ℝ) ≤ C *
        ((X.card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
          X.card + L.card) := by
  obtain ⟨K, hK, hpart⟩ := line_partition_estimate
  refine ⟨8 * K + 2, by positivity, ?_⟩
  intro X L
  by_cases hX : X.card = 0
  · have hXempty : X = ∅ := Finset.card_eq_zero.mp hX
    simp only [hXempty, incidences, Finset.sum_empty, Nat.cast_zero]
    positivity
  by_cases hL : L.card = 0
  · have hLempty : L = ∅ := Finset.card_eq_zero.mp hL
    simp only [hLempty, incidences, lineMultiplicity, Finset.filter_empty,
      Finset.card_empty, Finset.sum_const_zero, Nat.cast_zero]
    positivity
  apply line_partition_optimize K X.card L.card (incidences X L) hK
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hX)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL)
  · rw [← line_relationMass]
    exact line_pair_incidence_bound X L
  · exact hpart X L
noncomputable def aux608_incidenceEdges {d : ℕ} (X : Finset (E d)) (L : Finset (Line d)) :
    Finset (E d × Line d) :=
  (X ×ˢ L).filter (fun p => p.1 ∈ p.2.1)
theorem aux608_incidenceEdges_card {d : ℕ} (X : Finset (E d)) (L : Finset (Line d)) :
    (aux608_incidenceEdges X L).card = incidences X L := by
  classical
  let Q := aux608_incidenceEdges X L
  have hmap : Set.MapsTo Prod.fst (Q : Set (E d × Line d)) X := by
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hfib (x : E d) (hx : x ∈ X) :
      (Q.filter (fun p => p.1 = x)).card = (L.filter (fun l => x ∈ l.1)).card := by
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpQ, hpx⟩
      rcases Finset.mem_filter.mp hpQ with ⟨hpProd, hpInc⟩
      have hpL := (Finset.mem_product.mp hpProd).2
      simp only [Finset.mem_filter]
      exact ⟨hpL, by simpa [hpx] using hpInc⟩
    · intro p hp p' hp' heq
      rcases Finset.mem_filter.mp hp with ⟨_, hpx⟩
      rcases Finset.mem_filter.mp hp' with ⟨_, hpx'⟩
      exact Prod.ext (hpx.trans hpx'.symm) heq
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlL, hxl⟩
      refine ⟨(x, l), ?_, rfl⟩
      simp [Q, aux608_incidenceEdges, hx, hlL, hxl]
  change Q.card = incidences X L
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  unfold incidences lineMultiplicity
  apply Finset.sum_congr rfl
  intro x hx
  exact hfib x hx
theorem ci_st : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (X : Finset (E d)) (L : Finset (Line d)),
      (incidences X L : ℝ) ≤ C *
        ((X.card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
          X.card + L.card) := by
  classical
  obtain ⟨C, hCpos, hC⟩ := ci_st_planar
  refine ⟨C, hCpos, ?_⟩
  intro d X L
  obtain ⟨A, hA, hRank, hLines, hTriples⟩ := finite_generic_projection d X L
  let projectLine : {l : Line d // l ∈ L} → Line 2 := fun l =>
    ⟨l.1.1.map A.toAffineMap,
      ⟨by
        rcases l.1.2.1 with ⟨x, hx⟩
        exact ⟨A x, AffineSubspace.mem_map_of_mem A.toAffineMap hx⟩,
       hRank l.1 l.2⟩⟩
  have hprojectLineInj : Function.Injective projectLine := by
    intro l l' heq
    apply Subtype.ext
    apply hLines l.1 l.2 l'.1 l'.2
    exact congrArg Subtype.val heq
  let Xp := X.image A
  let Lp := L.attach.image projectLine
  have hXcard : Xp.card = X.card := by
    exact Finset.card_image_of_injOn hA
  have hLcard : Lp.card = L.card := by
    simp only [Lp, Finset.card_image_of_injective _ hprojectLineInj, Finset.card_attach]
  let Q := aux608_incidenceEdges X L
  let Qp := aux608_incidenceEdges Xp Lp
  have hQcard : Q.card = incidences X L := aux608_incidenceEdges_card X L
  have hQpcard : Qp.card = incidences Xp Lp := aux608_incidenceEdges_card Xp Lp
  have qmem (q : {p : E d × Line d // p ∈ Q}) :
      q.1.1 ∈ X ∧ q.1.2 ∈ L ∧ q.1.1 ∈ q.1.2.1 := by
    rcases Finset.mem_filter.mp q.2 with ⟨hprod, hinc⟩
    exact ⟨(Finset.mem_product.mp hprod).1, (Finset.mem_product.mp hprod).2, hinc⟩
  let mapEdge (q : {p : E d × Line d // p ∈ Q}) : E 2 × Line 2 :=
    (A q.1.1, projectLine ⟨q.1.2, (qmem q).2.1⟩)
  let Qimg := Q.attach.image mapEdge
  have hQimgSub : Qimg ⊆ Qp := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hq' := qmem q
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ?_, ?_⟩
    · exact ⟨Finset.mem_image.mpr ⟨q.1.1, hq'.1, rfl⟩,
        Finset.mem_image.mpr ⟨⟨q.1.2, hq'.2.1⟩,
          Finset.mem_attach L ⟨q.1.2, hq'.2.1⟩, rfl⟩⟩
    · exact AffineSubspace.mem_map_of_mem A.toAffineMap hq'.2.2
  have hmapEdgeInj : Function.Injective mapEdge := by
    intro q q' hqq'
    apply Subtype.ext
    apply Prod.ext
    · apply hA (qmem q).1 (qmem q').1
      exact congrArg Prod.fst hqq'
    · have hlines' :
          projectLine ⟨q.1.2, (qmem q).2.1⟩ =
            projectLine ⟨q'.1.2, (qmem q').2.1⟩ := congrArg Prod.snd hqq'
      have hsub : (⟨q.1.2, (qmem q).2.1⟩ : {l : Line d // l ∈ L}) =
          ⟨q'.1.2, (qmem q').2.1⟩ := hprojectLineInj hlines'
      exact congrArg Subtype.val hsub
  have hQimgCard : Qimg.card = Q.card := by
    change (Q.attach.image mapEdge).card = Q.card
    rw [Finset.card_image_of_injective _ hmapEdgeInj, Finset.card_attach]
  have hincNat : incidences X L ≤ incidences Xp Lp := by
    rw [← hQcard, ← hQpcard]
    calc
      Q.card = Qimg.card := hQimgCard.symm
      _ ≤ Qp.card := Finset.card_le_card hQimgSub
  have hplanar := hC Xp Lp
  calc
    (incidences X L : ℝ) ≤ (incidences Xp Lp : ℝ) := by exact_mod_cast hincNat
    _ ≤ C * ((Xp.card : ℝ) ^ ((2 : ℝ) / 3) * (Lp.card : ℝ) ^ ((2 : ℝ) / 3) +
          Xp.card + Lp.card) := hplanar
    _ = C * ((X.card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
          X.card + L.card) := by rw [hXcard, hLcard]
noncomputable def aux608_lineThrough {d : ℕ} (x y : E d) (hxy : x ≠ y) : Line d :=
  ⟨affineSpan ℝ ({x, y} : Set (E d)),
    ⟨⟨x, left_mem_affineSpan_pair ℝ x y⟩, by
      rw [direction_affineSpan, vectorSpan_pair_rev]
      apply finrank_span_singleton
      intro hv
      exact hxy.symm (vsub_eq_zero_iff_eq.mp hv)⟩⟩
theorem aux608_eq_of_two_mem_lines {d : ℕ} {l l' : Line d} {x y : E d}
    (hx : x ∈ l.1.1) (hx' : x ∈ l'.1.1)
    (hy : y ∈ l.1.1) (hy' : y ∈ l'.1.1) (hxy : x ≠ y) : l = l' := by
  have hv : y -ᵥ x ≠ 0 := by
    intro hz
    exact hxy.symm (vsub_eq_zero_iff_eq.mp hz)
  have hs : ℝ ∙ (y -ᵥ x) ≤ l.1.direction := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact AffineSubspace.vsub_mem_direction hy hx
  have hs' : ℝ ∙ (y -ᵥ x) ≤ l'.1.direction := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact AffineSubspace.vsub_mem_direction hy' hx'
  have hd : ℝ ∙ (y -ᵥ x) = l.1.direction := by
    apply Submodule.eq_of_le_of_finrank_eq hs
    rw [finrank_span_singleton hv, l.2.2]
  have hd' : ℝ ∙ (y -ᵥ x) = l'.1.direction := by
    apply Submodule.eq_of_le_of_finrank_eq hs'
    rw [finrank_span_singleton hv, l'.2.2]
  have hdir : l.1.direction = l'.1.direction := hd.symm.trans hd'
  have hflat : l.1 = l'.1 :=
    AffineSubspace.ext_of_direction_eq hdir ⟨x, hx, hx'⟩
  exact Subtype.ext hflat
theorem aux608_richPoints_pair_cover {d : ℕ} (L : Finset (Line d)) (k : ℕ)
    (hk : 2 ≤ k) :
    ∃ T : Finset (E d), richPoints L k ⊆ (T : Set (E d)) ∧ T.card ≤ L.card ^ 2 := by
  classical
  let witness : {p : Line d × Line d // p ∈ L.offDiag} → E d := fun p =>
    if h : ∃ z, z ∈ p.1.1.1 ∧ z ∈ p.1.2.1 then Classical.choose h else 0
  have hwitness (p : {p : Line d × Line d // p ∈ L.offDiag}) {z : E d}
      (hz₁ : z ∈ p.1.1.1) (hz₂ : z ∈ p.1.2.1) :
      witness p ∈ p.1.1.1 ∧ witness p ∈ p.1.2.1 := by
    dsimp [witness]
    split_ifs with h
    · exact Classical.choose_spec h
    · exact False.elim (h ⟨z, hz₁, hz₂⟩)
  let T := L.offDiag.attach.image witness
  have hTcard : T.card ≤ L.card ^ 2 := by
    dsimp [T]
    calc
      _ ≤ L.offDiag.attach.card := Finset.card_image_le
      _ = L.offDiag.card := Finset.card_attach
      _ ≤ L.card ^ 2 := by
        rw [Finset.offDiag_card]
        calc
          L.card * L.card - L.card ≤ L.card * L.card := Nat.sub_le _ _
          _ = L.card ^ 2 := by simp [pow_two]
  have hsub : richPoints L k ⊆ (T : Set (E d)) := by
    intro x hx
    have hx' : k ≤ (L.filter (fun l => x ∈ l.1)).card := by
      simpa [richPoints, lineMultiplicity] using hx
    have hcard : 2 ≤ (L.filter (fun l => x ∈ l.1)).card := hk.trans hx'
    obtain ⟨l₁, l₂, hl₁, hl₂, hne⟩ :=
      Finset.one_lt_card_iff.mp (show 1 < (L.filter (fun l => x ∈ l.1)).card by omega)
    rcases Finset.mem_filter.mp hl₁ with ⟨hl₁L, hx₁⟩
    rcases Finset.mem_filter.mp hl₂ with ⟨hl₂L, hx₂⟩
    have hp : (l₁, l₂) ∈ L.offDiag := by
      rw [Finset.mem_offDiag]
      exact ⟨hl₁L, hl₂L, hne⟩
    let p : {p : Line d × Line d // p ∈ L.offDiag} := ⟨(l₁, l₂), hp⟩
    have hw := hwitness p hx₁ hx₂
    have heq : x = witness p := by
      by_contra hnot
      have hxy : x ≠ witness p := hnot
      have hlines := aux608_eq_of_two_mem_lines hx₁ hx₂ hw.1 hw.2 hxy
      exact hne hlines
    rw [heq]
    change witness p ∈ L.offDiag.attach.image witness
    exact Finset.mem_image.mpr ⟨p, Finset.mem_attach _ p, rfl⟩
  exact ⟨T, hsub, hTcard⟩
theorem aux608_richLines_pair_cover {d : ℕ} (X : Finset (E d)) (k : ℕ)
    (hk : 2 ≤ k) :
    ∃ T : Finset (Line d), richLines X k ⊆ (T : Set (Line d)) ∧ T.card ≤ X.card ^ 2 := by
  classical
  let pairLine (p : {p : E d × E d // p ∈ X.offDiag}) : Line d :=
    aux608_lineThrough p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2
  let T := X.offDiag.attach.image pairLine
  have hTcard : T.card ≤ X.card ^ 2 := by
    dsimp [T]
    calc
      _ ≤ X.offDiag.attach.card := Finset.card_image_le
      _ = X.offDiag.card := Finset.card_attach
      _ ≤ X.card ^ 2 := by
        rw [Finset.offDiag_card]
        calc
          X.card * X.card - X.card ≤ X.card * X.card := Nat.sub_le _ _
          _ = X.card ^ 2 := by simp [pow_two]
  have hsub : richLines X k ⊆ (T : Set (Line d)) := by
    intro l hl
    have hl' : (k : ℝ) ≤ ((pointsOn X l).card : ℝ) := by
      simpa [richLines] using hl
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hcard : 2 ≤ (pointsOn X l).card := by
      exact_mod_cast (hk'.trans hl')
    obtain ⟨x, y, hxyX, hyyX, hxy⟩ :=
      Finset.one_lt_card_iff.mp (show 1 < (pointsOn X l).card by omega)
    rcases Finset.mem_filter.mp hxyX with ⟨hxX, hxl⟩
    rcases Finset.mem_filter.mp hyyX with ⟨hyX, hyl⟩
    have hp : (x, y) ∈ X.offDiag := by
      rw [Finset.mem_offDiag]
      exact ⟨hxX, hyX, hxy⟩
    let p : {p : E d × E d // p ∈ X.offDiag} := ⟨(x, y), hp⟩
    have hxPair : x ∈ (pairLine p).1 := by
      change x ∈ affineSpan ℝ ({x, y} : Set (E d))
      exact left_mem_affineSpan_pair ℝ x y
    have hyPair : y ∈ (pairLine p).1 := by
      change y ∈ affineSpan ℝ ({x, y} : Set (E d))
      exact right_mem_affineSpan_pair ℝ x y
    have hline : pairLine p = l :=
      aux608_eq_of_two_mem_lines hxPair hxl hyPair hyl hxy
    change l ∈ X.offDiag.attach.image pairLine
    rw [← hline]
    exact Finset.mem_image.mpr ⟨p, Finset.mem_attach _ p, rfl⟩
  exact ⟨T, hsub, hTcard⟩
theorem aux608_rich_real_bound {s n k C : ℝ} (hs : 0 ≤ s) (hn : 0 ≤ n)
    (hk : 2 ≤ k) (hC : 0 < C) (hpair : s ≤ n ^ 2)
    (hinc : k * s ≤ C *
      (s ^ ((2 : ℝ) / 3) * n ^ ((2 : ℝ) / 3) + s + n)) :
    s ≤ (72 * C ^ 3 + 4 * C + 1) * (n ^ 2 / k ^ 3 + n / k) := by
  let u : ℝ := s ^ ((1 : ℝ) / 3)
  let v : ℝ := n ^ ((1 : ℝ) / 3)
  let K : ℝ := 72 * C ^ 3 + 4 * C + 1
  have hu : 0 ≤ u := Real.rpow_nonneg hs _
  have hv : 0 ≤ v := Real.rpow_nonneg hn _
  have hu3 : u ^ 3 = s := by
    dsimp [u]
    rw [← Real.rpow_natCast (s ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hs]
    norm_num [Real.rpow_one]
  have hv3 : v ^ 3 = n := by
    dsimp [v]
    rw [← Real.rpow_natCast (n ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hn]
    norm_num [Real.rpow_one]
  have hs23 : s ^ ((2 : ℝ) / 3) = u ^ 2 := by
    dsimp [u]
    rw [show (2 : ℝ) / 3 = ((1 : ℝ) / 3) * 2 by norm_num,
      Real.rpow_mul hs]
    exact Real.rpow_natCast _ 2
  have hn23 : n ^ ((2 : ℝ) / 3) = v ^ 2 := by
    dsimp [v]
    rw [show (2 : ℝ) / 3 = ((1 : ℝ) / 3) * 2 by norm_num,
      Real.rpow_mul hn]
    exact Real.rpow_natCast _ 2
  have hinc' : k * u ^ 3 ≤ C * (u ^ 2 * v ^ 2 + u ^ 3 + v ^ 3) := by
    simpa only [← hu3, ← hv3, ← hs23, ← hn23] using hinc
  have hkpos : 0 < k := by linarith
  have hfirst : 0 ≤ n ^ 2 / k ^ 3 := div_nonneg (sq_nonneg n) (by positivity)
  have hsecond : 0 ≤ n / k := div_nonneg hn hkpos.le
  have hsum : 0 ≤ n ^ 2 / k ^ 3 + n / k := add_nonneg hfirst hsecond
  have hKsmall : (2 * C) ^ 3 ≤ K := by
    dsimp [K]
    nlinarith [pow_nonneg (le_of_lt hC) 3]
  have hKlinear : 4 * C ≤ K := by
    dsimp [K]
    nlinarith [pow_nonneg (le_of_lt hC) 3]
  have hKmain : 64 * C ^ 3 ≤ K := by
    dsimp [K]
    nlinarith [pow_nonneg (le_of_lt hC) 3]
  by_cases hlow : k < 2 * C
  · have hkpow : k ^ 3 ≤ (2 * C) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (le_of_lt hlow) 3
    have hratio : 1 ≤ (2 * C) ^ 3 / k ^ 3 :=
      (le_div_iff₀ (by positivity : 0 < k ^ 3)).2 (by simpa using hkpow)
    have hscaled : n ^ 2 ≤ (2 * C) ^ 3 * (n ^ 2 / k ^ 3) := by
      calc
        n ^ 2 = n ^ 2 * 1 := by ring
        _ ≤ n ^ 2 * ((2 * C) ^ 3 / k ^ 3) :=
          mul_le_mul_of_nonneg_left hratio (sq_nonneg n)
        _ = (2 * C) ^ 3 * (n ^ 2 / k ^ 3) := by
          field_simp [ne_of_gt hkpos]
          <;> ring
    have hsmall : n ^ 2 ≤ K * (n ^ 2 / k ^ 3 + n / k) := by
      calc
        n ^ 2 ≤ (2 * C) ^ 3 * (n ^ 2 / k ^ 3) := hscaled
        _ ≤ (2 * C) ^ 3 * (n ^ 2 / k ^ 3 + n / k) :=
          mul_le_mul_of_nonneg_left (by linarith [hsecond]) (by positivity)
        _ ≤ K * (n ^ 2 / k ^ 3 + n / k) := mul_le_mul_of_nonneg_right hKsmall hsum
    simpa [K] using hpair.trans hsmall
  · have hklarge : 2 * C ≤ k := le_of_not_gt hlow
    have hhigh : k / 2 * u ^ 3 ≤ C * (u ^ 2 * v ^ 2 + v ^ 3) := by
      have hcoef : 0 ≤ k / 2 - C := by linarith
      have hu3nonneg : 0 ≤ u ^ 3 := by positivity
      have hmul := mul_nonneg hcoef hu3nonneg
      nlinarith [hinc']
    by_cases hmain : C * (u ^ 2 * v ^ 2) ≤ k / 4 * u ^ 3
    · have hlinear : k / 4 * u ^ 3 ≤ C * v ^ 3 := by nlinarith [hhigh, hmain]
      have hu3bound : u ^ 3 ≤ (4 * C * v ^ 3) / k := by
        apply (le_div_iff₀ hkpos).2
        nlinarith [hlinear]
      have hlinearTarget : 4 * C * (n / k) ≤ K * (n ^ 2 / k ^ 3 + n / k) := by
        calc
          4 * C * (n / k) ≤ 4 * C * (n ^ 2 / k ^ 3 + n / k) :=
            mul_le_mul_of_nonneg_left (by linarith [hfirst]) (by positivity)
          _ ≤ K * (n ^ 2 / k ^ 3 + n / k) := mul_le_mul_of_nonneg_right hKlinear hsum
      calc
        s = u ^ 3 := hu3.symm
        _ ≤ (4 * C * v ^ 3) / k := hu3bound
        _ = 4 * C * (n / k) := by rw [hv3]; ring
        _ ≤ K * (n ^ 2 / k ^ 3 + n / k) := hlinearTarget
    · have hbig : k / 4 * u ^ 3 < C * (u ^ 2 * v ^ 2) := lt_of_not_ge hmain
      have huPos : 0 < u := by
        by_contra hnot
        have hu0 : u = 0 := le_antisymm (le_of_not_gt hnot) hu
        rw [hu0] at hbig
        norm_num at hbig
      have hmul : u ^ 2 * (k * u) < u ^ 2 * (4 * C * v ^ 2) := by
        nlinarith [hbig]
      have hcancel : k * u < 4 * C * v ^ 2 :=
        (mul_lt_mul_iff_of_pos_left (pow_pos huPos 2)).mp hmul
      have huBound : u < (4 * C * v ^ 2) / k :=
        (lt_div_iff₀ hkpos).2 (by simpa [mul_comm] using hcancel)
      have hcube : u ^ 3 ≤ ((4 * C * v ^ 2) / k) ^ 3 :=
        pow_le_pow_left₀ hu huBound.le 3
      have hv6 : v ^ 6 = n ^ 2 := by
        calc
          v ^ 6 = v ^ (3 * 2) := by norm_num
          _ = (v ^ 3) ^ 2 := by rw [pow_mul]
          _ = n ^ 2 := by rw [hv3]
      have hpower : ((4 * C * v ^ 2) / k) ^ 3 =
          64 * C ^ 3 * (n ^ 2 / k ^ 3) := by
        rw [div_pow]
        calc
          (4 * C * v ^ 2) ^ 3 / k ^ 3 = 64 * C ^ 3 * v ^ 6 / k ^ 3 := by ring
          _ = 64 * C ^ 3 * (n ^ 2 / k ^ 3) := by rw [hv6]; ring
      have hmainTarget : 64 * C ^ 3 * (n ^ 2 / k ^ 3) ≤
          K * (n ^ 2 / k ^ 3 + n / k) := by
        calc
          64 * C ^ 3 * (n ^ 2 / k ^ 3) ≤
              64 * C ^ 3 * (n ^ 2 / k ^ 3 + n / k) :=
            mul_le_mul_of_nonneg_left (by linarith [hsecond]) (by positivity)
          _ ≤ K * (n ^ 2 / k ^ 3 + n / k) := mul_le_mul_of_nonneg_right hKmain hsum
      calc
        s = u ^ 3 := hu3.symm
        _ ≤ ((4 * C * v ^ 2) / k) ^ 3 := hcube
        _ = 64 * C ^ 3 * (n ^ 2 / k ^ 3) := hpower
        _ ≤ K * (n ^ 2 / k ^ 3 + n / k) := hmainTarget
theorem ci_st_rich : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (X : Finset (E d)) (L : Finset (Line d)) (k : ℕ), 2 ≤ k →
      FiniteCardBound (richPoints L k)
        (C * ((L.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L.card : ℝ) / k)) ∧
      FiniteCardBound (richLines X k)
        (C * ((X.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (X.card : ℝ) / k)) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := ci_st
  refine ⟨72 * C₀ ^ 3 + 4 * C₀ + 1, by positivity, ?_⟩
  intro d X L k hk
  constructor
  · obtain ⟨T, hcover, hTcard⟩ := aux608_richPoints_pair_cover L k hk
    have hR : (richPoints L k).Finite := (Finset.finite_toSet T).subset hcover
    let R := hR.toFinset
    have hRcard : (richPoints L k).ncard = R.card := by
      simpa [R] using Set.ncard_eq_toFinset_card (richPoints L k) hR
    have hRsub : R ⊆ T := by
      intro x hx
      exact hcover (hR.mem_toFinset.mp hx)
    have hRpair : R.card ≤ L.card ^ 2 := (Finset.card_le_card hRsub).trans hTcard
    have hLowerNat : R.card * k ≤ incidences R L := by
      change R.card * k ≤ ∑ x ∈ R, lineMultiplicity L x
      calc
        R.card * k = ∑ x ∈ R, k := by simp
        _ ≤ ∑ x ∈ R, lineMultiplicity L x := by
          apply Finset.sum_le_sum
          intro x hx
          have hxR := hR.mem_toFinset.mp hx
          simpa [richPoints] using hxR
    have hLower : (R.card : ℝ) * (k : ℝ) ≤ (incidences R L : ℝ) := by
      exact_mod_cast hLowerNat
    have hpair : (R.card : ℝ) ≤ (L.card : ℝ) ^ 2 := by exact_mod_cast hRpair
    have hIncRaw := hLower.trans (hC₀ d R L)
    have hInc : (k : ℝ) * (R.card : ℝ) ≤ C₀ *
        ((R.card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
          R.card + L.card) := by
      simpa [mul_comm] using hIncRaw
    have hnum := aux608_rich_real_bound (s := (R.card : ℝ)) (n := (L.card : ℝ))
      (k := (k : ℝ)) (C := C₀) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hk) hC₀pos hpair hInc
    refine ⟨hR, ?_⟩
    rw [hRcard]
    exact hnum
  · obtain ⟨T, hcover, hTcard⟩ := aux608_richLines_pair_cover X k hk
    have hR : (richLines X k).Finite := (Finset.finite_toSet T).subset hcover
    let R := hR.toFinset
    have hRcard : (richLines X k).ncard = R.card := by
      simpa [R] using Set.ncard_eq_toFinset_card (richLines X k) hR
    have hRsub : R ⊆ T := by
      intro l hl
      exact hcover (hR.mem_toFinset.mp hl)
    have hRpair : R.card ≤ X.card ^ 2 := (Finset.card_le_card hRsub).trans hTcard
    have hcount : (∑ l ∈ R, (pointsOn X l).card) = incidences X R := by
      unfold incidences lineMultiplicity
      simp only [pointsOn]
      simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using
        (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := R) (t := X) (r := fun l x => x ∈ l.1))
    have hLowerNat : R.card * k ≤ incidences X R := by
      rw [← hcount]
      calc
        R.card * k = ∑ l ∈ R, k := by simp
        _ ≤ ∑ l ∈ R, (pointsOn X l).card := by
          apply Finset.sum_le_sum
          intro l hl
          have hlR := hR.mem_toFinset.mp hl
          have hl' : (k : ℝ) ≤ ((pointsOn X l).card : ℝ) := by
            simpa [richLines] using hlR
          exact_mod_cast hl'
    have hLower : (R.card : ℝ) * (k : ℝ) ≤ (incidences X R : ℝ) := by
      exact_mod_cast hLowerNat
    have hpair : (R.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by exact_mod_cast hRpair
    have hIncRaw := hLower.trans (hC₀ d X R)
    have hInc : (k : ℝ) * (R.card : ℝ) ≤ C₀ *
        ((R.card : ℝ) ^ ((2 : ℝ) / 3) * (X.card : ℝ) ^ ((2 : ℝ) / 3) +
          R.card + X.card) := by
      simpa [mul_comm, add_comm, add_left_comm, add_assoc] using hIncRaw
    have hnum := aux608_rich_real_bound (s := (R.card : ℝ)) (n := (X.card : ℝ))
      (k := (k : ℝ)) (C := C₀) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hk) hC₀pos hpair hInc
    refine ⟨hR, ?_⟩
    rw [hRcard]
    exact hnum
noncomputable def projectiveIncidences (d : ℕ)
    (X : Finset (PFlat ℝ (d + 1) 1)) (L : Finset (PFlat ℝ (d + 1) 2)) : ℕ :=
  ∑ x ∈ X, (L.filter (fun l => x.1 ≤ l.1)).card
noncomputable def aux608_projectiveCoordEquiv (d : ℕ) :
    (Fin (d + 1) → ℝ) ≃ₗ[ℝ] E (d + 1) :=
  (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm
noncomputable def aux608_projectiveEuclideanSubspace {d k : ℕ}
    (p : PFlat ℝ (d + 1) k) : Submodule ℝ (E (d + 1)) :=
  p.1.map (aux608_projectiveCoordEquiv d).toLinearMap
theorem aux608_projectiveEuclideanSubspace_finrank {d k : ℕ}
    (p : PFlat ℝ (d + 1) k) :
    Module.finrank ℝ (aux608_projectiveEuclideanSubspace p) = k := by
  change Module.finrank ℝ (p.1.map (aux608_projectiveCoordEquiv d).toLinearMap) = k
  rw [(aux608_projectiveCoordEquiv d).finrank_map_eq p.1, p.2]
theorem aux608_exists_independent_pair_in_submodule {V : Type*}
    [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V)
    (hW : Module.finrank ℝ W = 2) :
    ∃ q : V × V, q.1 ∈ W ∧ q.2 ∈ W ∧ LinearIndependent ℝ ![q.1, q.2] := by
  letI : Module.Finite ℝ W := Module.finite_of_finrank_eq_succ (by simpa using hW)
  let b := Module.finBasisOfFinrankEq ℝ W hW
  let u : V := b 0
  let v : V := b 1
  have hker : LinearMap.ker W.subtype = ⊥ := by
    ext x
    simp
  have hLI : LinearIndependent ℝ (fun i : Fin 2 => ((b i : W) : V)) :=
    b.linearIndependent.map' W.subtype hker
  have hLI' : LinearIndependent ℝ ![u, v] := by
    convert hLI using 1
    funext i
    fin_cases i <;> rfl
  exact ⟨(u, v), (b 0).property, (b 1).property, hLI'⟩
noncomputable def aux608_independentPairInSubmodule {V : Type*}
    [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V)
    (hW : Module.finrank ℝ W = 2) : V × V :=
  Classical.choose (aux608_exists_independent_pair_in_submodule W hW)
theorem aux608_independentPairInSubmodule_spec {V : Type*}
    [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V)
    (hW : Module.finrank ℝ W = 2) :
    (aux608_independentPairInSubmodule W hW).1 ∈ W ∧
      (aux608_independentPairInSubmodule W hW).2 ∈ W ∧
      LinearIndependent ℝ ![(aux608_independentPairInSubmodule W hW).1,
        (aux608_independentPairInSubmodule W hW).2] :=
  Classical.choose_spec (aux608_exists_independent_pair_in_submodule W hW)
noncomputable def aux608_nonzeroVectorInSubmodule {V : Type*}
    [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) [Module.Finite ℝ W]
    (hW : 0 < Module.finrank ℝ W) : V :=
  ((Classical.choose ((Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := W)).mp hW)
      : W) : V)
theorem aux608_nonzeroVectorInSubmodule_mem {V : Type*}
    [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) [Module.Finite ℝ W]
    (hW : 0 < Module.finrank ℝ W) : aux608_nonzeroVectorInSubmodule W hW ∈ W :=
  (Classical.choose ((Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := W)).mp hW)).property
theorem aux608_nonzeroVectorInSubmodule_ne {V : Type*}
    [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) [Module.Finite ℝ W]
    (hW : 0 < Module.finrank ℝ W) : aux608_nonzeroVectorInSubmodule W hW ≠ 0 := by
  intro hz
  exact (Classical.choose_spec
    ((Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := W)).mp hW))
    (Subtype.ext hz)
theorem aux608_exists_dual_nonzero_on_finset {V : Type*}
    [AddCommGroup V] [Module ℝ V] (S : Finset V)
    (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ f : V →ₗ[ℝ] ℝ, ∀ v ∈ S, f v ≠ 0 := by
  classical
  letI : Fintype {v : V // v ∈ S} := Fintype.ofFinset S (by simp)
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (M := V)
    (fun v : {v : V // v ∈ S} => v.1) (fun v => hS v.1 v.2)
  exact ⟨f, fun v hv => hf ⟨v, hv⟩⟩
theorem aux608_independent_pair_of_nonzero_smul {V : Type*}
    [AddCommGroup V] [Module ℝ V] {u v : V} (huv : LinearIndependent ℝ ![u, v])
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℝ ![a • u, b • v] := by
  rw [LinearIndependent.pair_smul_smul_iff (Ne.isUnit ha) (Ne.isUnit hb)]
  exact huv
theorem aux608_normalized_mem_affineSpan_pair {V : Type*}
    [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] ℝ) {u v z : V}
    (hu : f u ≠ 0) (hv : f v ≠ 0) (hz : f z ≠ 0)
    (hspan : ∃ a b : ℝ, a • u + b • v = z) :
    (f z)⁻¹ • z ∈ affineSpan ℝ
      ({(f u)⁻¹ • u, (f v)⁻¹ • v} : Set V) := by
  rcases hspan with ⟨a, b, hab⟩
  have hfz : f z = a * f u + b * f v := by
    rw [← hab]
    simp [smul_eq_mul]
  let t : ℝ := (b * f v) / f z
  have ht : 1 - t = (a * f u) / f z := by
    dsimp [t]
    field_simp [hz]
    rw [hfz]
    ring
  have hcoeff₁ : (1 - t) * (f u)⁻¹ = a * (f z)⁻¹ := by
    rw [ht]
    field_simp [hu, hz]
  have hcoeff₂ : t * (f v)⁻¹ = b * (f z)⁻¹ := by
    dsimp [t]
    field_simp [hv, hz]
  let q₀ := (f u)⁻¹ • u
  let q₁ := (f v)⁻¹ • v
  have hline : AffineMap.lineMap q₀ q₁ t = (f z)⁻¹ • z := by
    rw [AffineMap.lineMap_apply_module]
    calc
      (1 - t) • q₀ + t • q₁ =
          ((1 - t) * (f u)⁻¹) • u + (t * (f v)⁻¹) • v := by
            simp [q₀, q₁, smul_smul]
      _ = (a * (f z)⁻¹) • u + (b * (f z)⁻¹) • v := by rw [hcoeff₁, hcoeff₂]
      _ = (f z)⁻¹ • (a • u + b • v) := by
        rw [smul_add]
        congr 1 <;> rw [smul_smul] <;> ring
      _ = (f z)⁻¹ • z := by rw [hab]
  exact (mem_affineSpan_pair_iff_exists_lineMap_eq).2 ⟨t, hline⟩
noncomputable def aux608_projectiveIncidenceEdges {d : ℕ}
    (X : Finset (PFlat ℝ (d + 1) 1)) (L : Finset (PFlat ℝ (d + 1) 2)) :
    Finset (PFlat ℝ (d + 1) 1 × PFlat ℝ (d + 1) 2) :=
  (X ×ˢ L).filter (fun p => p.1.1 ≤ p.2.1)
theorem aux608_projectiveIncidenceEdges_card (d : ℕ)
    (X : Finset (PFlat ℝ (d + 1) 1)) (L : Finset (PFlat ℝ (d + 1) 2)) :
    (aux608_projectiveIncidenceEdges X L).card = projectiveIncidences d X L := by
  classical
  let Q := aux608_projectiveIncidenceEdges X L
  have hmap : Set.MapsTo Prod.fst (Q : Set
      (PFlat ℝ (d + 1) 1 × PFlat ℝ (d + 1) 2)) X := by
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hfib (x : PFlat ℝ (d + 1) 1) (hx : x ∈ X) :
      (Q.filter (fun p => p.1 = x)).card =
        (L.filter (fun l => x.1 ≤ l.1)).card := by
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      rcases p with ⟨x', l⟩
      rcases Finset.mem_filter.mp hp with ⟨hpQ, hpx⟩
      rcases Finset.mem_filter.mp hpQ with ⟨hpProd, hinc⟩
      have hl : l ∈ L := (Finset.mem_product.mp hpProd).2
      change x' = x at hpx
      subst x'
      simp only [Finset.mem_filter]
      exact ⟨hl, hinc⟩
    · intro p hp p' hp' heq
      rcases p with ⟨x₁, l₁⟩
      rcases p' with ⟨x₂, l₂⟩
      rcases Finset.mem_filter.mp hp with ⟨_, hx₁⟩
      rcases Finset.mem_filter.mp hp' with ⟨_, hx₂⟩
      simp only at heq
      exact Prod.ext (hx₁.trans hx₂.symm) heq
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlL, hinc⟩
      refine ⟨(x, l), ?_, rfl⟩
      simp [Q, aux608_projectiveIncidenceEdges, hx, hlL, hinc]
  calc
    Q.card = ∑ x ∈ X, (Q.filter (fun p => p.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = ∑ x ∈ X, (L.filter (fun l => x.1 ≤ l.1)).card := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hfib x hx
    _ = projectiveIncidences d X L := by rfl
theorem ci_st_projective : ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (X : Finset (PFlat ℝ (d + 1) 1))
      (L : Finset (PFlat ℝ (d + 1) 2)),
      (projectiveIncidences d X L : ℝ) ≤ C *
        ((X.card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
          X.card + L.card) := by
  classical
  obtain ⟨C, hCpos, hC⟩ := ci_st
  refine ⟨C, hCpos, ?_⟩
  intro d X L
  let pointRankPos (p : PFlat ℝ (d + 1) 1) :
      0 < Module.finrank ℝ (aux608_projectiveEuclideanSubspace p) := by
    rw [aux608_projectiveEuclideanSubspace_finrank]
    omega
  let pointRep (p : PFlat ℝ (d + 1) 1) : E (d + 1) :=
    aux608_nonzeroVectorInSubmodule (aux608_projectiveEuclideanSubspace p) (pointRankPos p)
  have hpointRepMem (p : PFlat ℝ (d + 1) 1) :
      pointRep p ∈ aux608_projectiveEuclideanSubspace p := by
    exact aux608_nonzeroVectorInSubmodule_mem _ _
  have hpointRepNe (p : PFlat ℝ (d + 1) 1) : pointRep p ≠ 0 := by
    exact aux608_nonzeroVectorInSubmodule_ne _ _
  let lineRank (l : PFlat ℝ (d + 1) 2) :
      Module.finrank ℝ (aux608_projectiveEuclideanSubspace l) = 2 := by
    rw [aux608_projectiveEuclideanSubspace_finrank]
  let linePair (l : PFlat ℝ (d + 1) 2) : E (d + 1) × E (d + 1) :=
    aux608_independentPairInSubmodule (aux608_projectiveEuclideanSubspace l) (lineRank l)
  let lineVec₀ (l : PFlat ℝ (d + 1) 2) : E (d + 1) := (linePair l).1
  let lineVec₁ (l : PFlat ℝ (d + 1) 2) : E (d + 1) := (linePair l).2
  have hlinePairSpec (l : PFlat ℝ (d + 1) 2) :
      lineVec₀ l ∈ aux608_projectiveEuclideanSubspace l ∧
        lineVec₁ l ∈ aux608_projectiveEuclideanSubspace l ∧
        LinearIndependent ℝ ![lineVec₀ l, lineVec₁ l] := by
    simpa [lineVec₀, lineVec₁, linePair] using
      aux608_independentPairInSubmodule_spec (aux608_projectiveEuclideanSubspace l) (lineRank l)
  have hlineVecLI (l : PFlat ℝ (d + 1) 2) :
      LinearIndependent ℝ ![lineVec₀ l, lineVec₁ l] := (hlinePairSpec l).2.2
  let U : Finset (E (d + 1)) :=
    X.attach.image (fun p => pointRep p.1) ∪
      (L.attach.image (fun l => lineVec₀ l.1) ∪ L.attach.image (fun l => lineVec₁ l.1))
  have hU : ∀ z ∈ U, z ≠ 0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hp | hl
    · rcases Finset.mem_image.mp hp with ⟨p, hp, rfl⟩
      exact hpointRepNe p.1
    · rcases Finset.mem_union.mp hl with hl₀ | hl₁
      · rcases Finset.mem_image.mp hl₀ with ⟨l, hl, rfl⟩
        simpa using (hlineVecLI l.1).ne_zero 0
      · rcases Finset.mem_image.mp hl₁ with ⟨l, hl, rfl⟩
        simpa using (hlineVecLI l.1).ne_zero 1
  obtain ⟨f, hf⟩ := aux608_exists_dual_nonzero_on_finset U hU
  have hUPoint (p : PFlat ℝ (d + 1) 1) (hp : p ∈ X) : pointRep p ∈ U := by
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
  have hULine₀ (l : PFlat ℝ (d + 1) 2) (hl : l ∈ L) : lineVec₀ l ∈ U := by
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_union.mpr
    left
    exact Finset.mem_image.mpr ⟨⟨l, hl⟩, Finset.mem_attach _ _, rfl⟩
  have hULine₁ (l : PFlat ℝ (d + 1) 2) (hl : l ∈ L) : lineVec₁ l ∈ U := by
    apply Finset.mem_union.mpr
    right
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨⟨l, hl⟩, Finset.mem_attach _ _, rfl⟩
  have hfPoint (p : PFlat ℝ (d + 1) 1) (hp : p ∈ X) : f (pointRep p) ≠ 0 :=
    hf _ (hUPoint p hp)
  have hfLine₀ (l : PFlat ℝ (d + 1) 2) (hl : l ∈ L) : f (lineVec₀ l) ≠ 0 :=
    hf _ (hULine₀ l hl)
  have hfLine₁ (l : PFlat ℝ (d + 1) 2) (hl : l ∈ L) : f (lineVec₁ l) ≠ 0 :=
    hf _ (hULine₁ l hl)
  let normalized (z : E (d + 1)) : E (d + 1) := (f z)⁻¹ • z
  let pointChart (p : {p : PFlat ℝ (d + 1) 1 // p ∈ X}) : E (d + 1) :=
    normalized (pointRep p.1)
  let lineChart₀ (l : {l : PFlat ℝ (d + 1) 2 // l ∈ L}) : E (d + 1) :=
    normalized (lineVec₀ l.1)
  let lineChart₁ (l : {l : PFlat ℝ (d + 1) 2 // l ∈ L}) : E (d + 1) :=
    normalized (lineVec₁ l.1)
  have hchartPairLI (l : {l : PFlat ℝ (d + 1) 2 // l ∈ L}) :
      LinearIndependent ℝ ![lineChart₀ l, lineChart₁ l] := by
    apply aux608_independent_pair_of_nonzero_smul (hlineVecLI l.1)
    · exact inv_ne_zero (hfLine₀ l.1 l.2)
    · exact inv_ne_zero (hfLine₁ l.1 l.2)
  have hchartPairNe (l : {l : PFlat ℝ (d + 1) 2 // l ∈ L}) :
      lineChart₀ l ≠ lineChart₁ l := by
    intro heq
    have hzero : (1 : ℝ) • lineChart₀ l + (-1 : ℝ) • lineChart₁ l = 0 := by
      simp [heq]
    have hcoeff := (LinearIndependent.pair_iff.mp (hchartPairLI l)) 1 (-1) hzero
    norm_num at hcoeff
  let lineChart (l : {l : PFlat ℝ (d + 1) 2 // l ∈ L}) : Line (d + 1) :=
    aux608_lineThrough (lineChart₀ l) (lineChart₁ l) (hchartPairNe l)
  have hpointChartNe (p : {p : PFlat ℝ (d + 1) 1 // p ∈ X}) : pointChart p ≠ 0 := by
    dsimp [pointChart, normalized]
    exact smul_ne_zero (inv_ne_zero (hfPoint p.1 p.2)) (hpointRepNe p.1)
  have hpointChartMem (p : {p : PFlat ℝ (d + 1) 1 // p ∈ X}) :
      pointChart p ∈ aux608_projectiveEuclideanSubspace p.1 := by
    change (f (pointRep p.1))⁻¹ • pointRep p.1 ∈ aux608_projectiveEuclideanSubspace p.1
    exact (aux608_projectiveEuclideanSubspace p.1).smul_mem _ (hpointRepMem p.1)
  have hpointChartSpan (p : {p : PFlat ℝ (d + 1) 1 // p ∈ X}) :
      ℝ ∙ pointChart p = aux608_projectiveEuclideanSubspace p.1 := by
    have hle : ℝ ∙ pointChart p ≤ aux608_projectiveEuclideanSubspace p.1 := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hpointChartMem p
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_singleton (hpointChartNe p), aux608_projectiveEuclideanSubspace_finrank]
  have hlineChartSpan (l : {l : PFlat ℝ (d + 1) 2 // l ∈ L}) :
      Submodule.span ℝ ({lineChart₀ l, lineChart₁ l} : Set (E (d + 1))) =
        aux608_projectiveEuclideanSubspace l.1 := by
    have hmem₀ : lineChart₀ l ∈ aux608_projectiveEuclideanSubspace l.1 := by
      change (f (lineVec₀ l.1))⁻¹ • lineVec₀ l.1 ∈ aux608_projectiveEuclideanSubspace l.1
      exact (aux608_projectiveEuclideanSubspace l.1).smul_mem _ (hlinePairSpec l.1).1
    have hmem₁ : lineChart₁ l ∈ aux608_projectiveEuclideanSubspace l.1 := by
      change (f (lineVec₁ l.1))⁻¹ • lineVec₁ l.1 ∈ aux608_projectiveEuclideanSubspace l.1
      exact (aux608_projectiveEuclideanSubspace l.1).smul_mem _ (hlinePairSpec l.1).2.1
    have hle : Submodule.span ℝ ({lineChart₀ l, lineChart₁ l} : Set (E (d + 1))) ≤
        aux608_projectiveEuclideanSubspace l.1 := by
      apply Submodule.span_le.2
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hmem₀
      · exact hmem₁
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [aux608_projectiveEuclideanSubspace_finrank,
      ← Matrix.range_cons_cons_empty (lineChart₀ l) (lineChart₁ l) ![]]
    simp [finrank_span_eq_card (hchartPairLI l)]
  have hlineChart_le_subspace (l : {l : PFlat ℝ (d + 1) 2 // l ∈ L}) :
      (lineChart l).1 ≤
        (aux608_projectiveEuclideanSubspace l.1 : AffineSubspace ℝ (E (d + 1))) := by
    change affineSpan ℝ ({lineChart₀ l, lineChart₁ l} : Set (E (d + 1)) ) ≤ _
    exact affineSpan_pair_le_of_mem_of_mem
      (by change lineChart₀ l ∈ aux608_projectiveEuclideanSubspace l.1; exact
        (aux608_projectiveEuclideanSubspace l.1).smul_mem _ (hlinePairSpec l.1).1)
      (by change lineChart₁ l ∈ aux608_projectiveEuclideanSubspace l.1; exact
        (aux608_projectiveEuclideanSubspace l.1).smul_mem _ (hlinePairSpec l.1).2.1)
  have hpointChart_injective : Function.Injective pointChart := by
    intro p p' heq
    apply Subtype.ext
    apply Subtype.ext
    have hspan : ℝ ∙ pointChart p = ℝ ∙ pointChart p' := congrArg (fun z => ℝ ∙ z) heq
    rw [hpointChartSpan p, hpointChartSpan p'] at hspan
    exact Submodule.map_injective_of_injective (aux608_projectiveCoordEquiv d).injective hspan
  have hlineChart_injective : Function.Injective lineChart := by
    intro l l' heq
    apply Subtype.ext
    apply Subtype.ext
    have hq₀ : lineChart₀ l ∈ (lineChart l').1 := by
      rw [← heq]
      change lineChart₀ l ∈ affineSpan ℝ
        ({lineChart₀ l, lineChart₁ l} : Set (E (d + 1)))
      exact left_mem_affineSpan_pair ℝ (lineChart₀ l) (lineChart₁ l)
    have hq₁ : lineChart₁ l ∈ (lineChart l').1 := by
      rw [← heq]
      change lineChart₁ l ∈ affineSpan ℝ
        ({lineChart₀ l, lineChart₁ l} : Set (E (d + 1)))
      exact right_mem_affineSpan_pair ℝ (lineChart₀ l) (lineChart₁ l)
    have hq₀' : lineChart₀ l ∈ aux608_projectiveEuclideanSubspace l'.1 := by
      exact hlineChart_le_subspace l' hq₀
    have hq₁' : lineChart₁ l ∈ aux608_projectiveEuclideanSubspace l'.1 := by
      exact hlineChart_le_subspace l' hq₁
    have hWle : aux608_projectiveEuclideanSubspace l.1 ≤ aux608_projectiveEuclideanSubspace l'.1 := by
      rw [← hlineChartSpan l]
      apply Submodule.span_le.2
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hq₀'
      · exact hq₁'
    have hW : aux608_projectiveEuclideanSubspace l.1 = aux608_projectiveEuclideanSubspace l'.1 := by
      apply Submodule.eq_of_le_of_finrank_eq hWle
      rw [aux608_projectiveEuclideanSubspace_finrank, aux608_projectiveEuclideanSubspace_finrank]
    exact Submodule.map_injective_of_injective (aux608_projectiveCoordEquiv d).injective hW
  have hchartIncidence (p : {p : PFlat ℝ (d + 1) 1 // p ∈ X})
      (l : {l : PFlat ℝ (d + 1) 2 // l ∈ L}) (hpl : p.1.1 ≤ l.1.1) :
      pointChart p ∈ (lineChart l).1 := by
    have hWle : aux608_projectiveEuclideanSubspace p.1 ≤ aux608_projectiveEuclideanSubspace l.1 :=
      Submodule.map_mono hpl
    have hpointInLine : pointChart p ∈ aux608_projectiveEuclideanSubspace l.1 :=
      hWle (hpointChartMem p)
    have hspan : pointChart p ∈
        Submodule.span ℝ ({lineChart₀ l, lineChart₁ l} : Set (E (d + 1))) := by
      rw [hlineChartSpan l]
      exact hpointInLine
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hspan
    have hfchart₀ : f (lineChart₀ l) = 1 := by
      dsimp [lineChart₀, normalized]
      simp [map_smul, smul_eq_mul, inv_mul_cancel₀ (hfLine₀ l.1 l.2)]
    have hfchart₁ : f (lineChart₁ l) = 1 := by
      dsimp [lineChart₁, normalized]
      simp [map_smul, smul_eq_mul, inv_mul_cancel₀ (hfLine₁ l.1 l.2)]
    have hfpoint : f (pointChart p) = 1 := by
      dsimp [pointChart, normalized]
      simp [map_smul, smul_eq_mul, inv_mul_cancel₀ (hfPoint p.1 p.2)]
    have hnormalized := aux608_normalized_mem_affineSpan_pair f
      (by rw [hfchart₀]; norm_num) (by rw [hfchart₁]; norm_num)
      (by rw [hfpoint]; norm_num) ⟨a, b, hab⟩
    change pointChart p ∈ affineSpan ℝ
      ({lineChart₀ l, lineChart₁ l} : Set (E (d + 1)))
    simpa [hfpoint, hfchart₀, hfchart₁] using hnormalized
  let Xp := X.attach.image pointChart
  let Lp := L.attach.image lineChart
  have hXcard : Xp.card = X.card := by
    dsimp [Xp]
    rw [Finset.card_image_of_injective _ hpointChart_injective, Finset.card_attach]
  have hLcard : Lp.card = L.card := by
    dsimp [Lp]
    rw [Finset.card_image_of_injective _ hlineChart_injective, Finset.card_attach]
  let Q := aux608_projectiveIncidenceEdges X L
  let Qp := aux608_incidenceEdges Xp Lp
  have qmem (q : {p : PFlat ℝ (d + 1) 1 × PFlat ℝ (d + 1) 2 // p ∈ Q}) :
      q.1.1 ∈ X ∧ q.1.2 ∈ L ∧ q.1.1.1 ≤ q.1.2.1 := by
    rcases Finset.mem_filter.mp q.2 with ⟨hprod, hinc⟩
    exact ⟨(Finset.mem_product.mp hprod).1, (Finset.mem_product.mp hprod).2, hinc⟩
  let mapEdge (q : {p : PFlat ℝ (d + 1) 1 × PFlat ℝ (d + 1) 2 // p ∈ Q}) :
      E (d + 1) × Line (d + 1) :=
    (pointChart ⟨q.1.1, (qmem q).1⟩, lineChart ⟨q.1.2, (qmem q).2.1⟩)
  have hmapEdgeInj : Function.Injective mapEdge := by
    intro q q' h
    apply Subtype.ext
    apply Prod.ext
    · have hp : pointChart ⟨q.1.1, (qmem q).1⟩ = pointChart ⟨q'.1.1, (qmem q').1⟩ :=
        congrArg Prod.fst h
      exact congrArg Subtype.val (hpointChart_injective hp)
    · have hl : lineChart ⟨q.1.2, (qmem q).2.1⟩ = lineChart ⟨q'.1.2, (qmem q').2.1⟩ :=
        congrArg Prod.snd h
      exact congrArg Subtype.val (hlineChart_injective hl)
  let Qimg := Q.attach.image mapEdge
  have hQimgSub : Qimg ⊆ Qp := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hq' := qmem q
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ?_, ?_⟩
    · exact ⟨Finset.mem_image.mpr
          ⟨⟨q.1.1, hq'.1⟩, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_image.mpr ⟨⟨q.1.2, hq'.2.1⟩, Finset.mem_attach _ _, rfl⟩⟩
    · exact hchartIncidence ⟨q.1.1, hq'.1⟩ ⟨q.1.2, hq'.2.1⟩ hq'.2.2
  have hQimgCard : Qimg.card = Q.card := by
    change (Q.attach.image mapEdge).card = Q.card
    rw [Finset.card_image_of_injective _ hmapEdgeInj, Finset.card_attach]
  have hQcard : Q.card = projectiveIncidences d X L := by
    simpa [Q] using aux608_projectiveIncidenceEdges_card d X L
  have hQpcard : Qp.card = incidences Xp Lp := aux608_incidenceEdges_card Xp Lp
  have hIncNat : projectiveIncidences d X L ≤ incidences Xp Lp := by
    rw [← hQcard, ← hQpcard]
    calc
      Q.card = Qimg.card := hQimgCard.symm
      _ ≤ Qp.card := Finset.card_le_card hQimgSub
  have hIncReal : (projectiveIncidences d X L : ℝ) ≤ (incidences Xp Lp : ℝ) := by
    exact_mod_cast hIncNat
  have hPlanar := hC (d + 1) Xp Lp
  calc
    (projectiveIncidences d X L : ℝ) ≤ (incidences Xp Lp : ℝ) := hIncReal
    _ ≤ C * ((Xp.card : ℝ) ^ ((2 : ℝ) / 3) * (Lp.card : ℝ) ^ ((2 : ℝ) / 3) +
          Xp.card + Lp.card) := hPlanar
    _ = C * ((X.card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
          X.card + L.card) := by rw [hXcard, hLcard]
noncomputable def aux608_projectivePointRepresentative {n : ℕ}
    (p : PFlat ℝ n 1) : Fin n → ℝ :=
  aux608_nonzeroVectorInSubmodule p.1 (by rw [p.2]; omega)
theorem aux608_projectivePointRepresentative_mem {n : ℕ}
    (p : PFlat ℝ n 1) : aux608_projectivePointRepresentative p ∈ p.1 :=
  aux608_nonzeroVectorInSubmodule_mem _ _
theorem aux608_projectivePointRepresentative_ne {n : ℕ}
    (p : PFlat ℝ n 1) : aux608_projectivePointRepresentative p ≠ 0 :=
  aux608_nonzeroVectorInSubmodule_ne _ _
theorem aux608_projectivePointRepresentative_span {n : ℕ}
    (p : PFlat ℝ n 1) : ℝ ∙ aux608_projectivePointRepresentative p = p.1 := by
  have hle : ℝ ∙ aux608_projectivePointRepresentative p ≤ p.1 := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact aux608_projectivePointRepresentative_mem p
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [finrank_span_singleton (aux608_projectivePointRepresentative_ne p), p.2]
theorem aux608_projectivePoint_eq_of_le {n : ℕ} {p q : PFlat ℝ n 1}
    (hpq : p.1 ≤ q.1) : p = q := by
  have hsub : p.1 = q.1 :=
    Submodule.eq_of_le_of_finrank_eq hpq (by rw [p.2, q.2])
  exact Subtype.ext hsub
theorem aux608_projective_points_independent {n : ℕ} {p q : PFlat ℝ n 1}
    (hpq : p ≠ q) :
    LinearIndependent ℝ ![aux608_projectivePointRepresentative p,
      aux608_projectivePointRepresentative q] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by
      by_contra hb
      have hne := smul_ne_zero hb (aux608_projectivePointRepresentative_ne q)
      have hzero : b • aux608_projectivePointRepresentative q = 0 := by simpa using hab
      exact hne hzero
    exact ⟨rfl, hb⟩
  · have hsum : a • aux608_projectivePointRepresentative p =
        -(b • aux608_projectivePointRepresentative q) := eq_neg_iff_add_eq_zero.mpr hab
    have hpInQ : aux608_projectivePointRepresentative p ∈ q.1 := by
      have hmem : a • aux608_projectivePointRepresentative p ∈ q.1 := by
        rw [hsum]
        exact q.1.neg_mem (q.1.smul_mem b (aux608_projectivePointRepresentative_mem q))
      have := q.1.smul_mem a⁻¹ hmem
      simpa [smul_smul, ha] using this
    have hle : p.1 ≤ q.1 := by
      rw [← aux608_projectivePointRepresentative_span p]
      rw [Submodule.span_singleton_le_iff_mem]
      exact hpInQ
    exact False.elim (hpq (aux608_projectivePoint_eq_of_le hle))
noncomputable def aux608_projectiveLineThroughPoints {n : ℕ}
    (p q : PFlat ℝ n 1) (hpq : p ≠ q) : PFlat ℝ n 2 := by
  let u := aux608_projectivePointRepresentative p
  let v := aux608_projectivePointRepresentative q
  have hLI : LinearIndependent ℝ ![u, v] := by
    simpa [u, v] using aux608_projective_points_independent hpq
  refine ⟨Submodule.span ℝ ({u, v} : Set (Fin n → ℝ)), ?_⟩
  rw [← Matrix.range_cons_cons_empty u v ![]]
  simp [finrank_span_eq_card hLI]
theorem aux608_projectiveLineThroughPoints_eq_of_contains {n : ℕ}
    (p q : PFlat ℝ n 1) (hpq : p ≠ q) (l : PFlat ℝ n 2)
    (hp : p.1 ≤ l.1) (hq : q.1 ≤ l.1) :
    aux608_projectiveLineThroughPoints p q hpq = l := by
  have hle : (aux608_projectiveLineThroughPoints p q hpq).1 ≤ l.1 := by
    apply Submodule.span_le.2
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hp (aux608_projectivePointRepresentative_mem p)
    · exact hq (aux608_projectivePointRepresentative_mem q)
  have heq : (aux608_projectiveLineThroughPoints p q hpq).1 = l.1 :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [(aux608_projectiveLineThroughPoints p q hpq).2, l.2])
  exact Subtype.ext heq
noncomputable def aux608_projectivePointOnLine {n : ℕ}
    (l : PFlat ℝ n 2) : PFlat ℝ n 1 :=
  ⟨ℝ ∙ aux608_nonzeroVectorInSubmodule l.1 (by rw [l.2]; omega),
    finrank_span_singleton (aux608_nonzeroVectorInSubmodule_ne l.1 (by rw [l.2]; omega))⟩
theorem aux608_projectivePoint_eq_of_two_lines {n : ℕ}
    {p q : PFlat ℝ n 1} {l l' : PFlat ℝ n 2}
    (hll' : l ≠ l') (hp : p.1 ≤ l.1) (hp' : p.1 ≤ l'.1)
    (hq : q.1 ≤ l.1) (hq' : q.1 ≤ l'.1) : p = q := by
  let W := l.1 ⊓ l'.1
  have hpW : p.1 ≤ W := le_inf hp hp'
  have hqW : q.1 ≤ W := le_inf hq hq'
  have hWle : W ≤ l.1 := inf_le_left
  have hWle' : W ≤ l'.1 := inf_le_right
  have hWrank : Module.finrank ℝ W = 1 := by
    have hpWrank : 1 ≤ Module.finrank ℝ W := by
      have h := Submodule.finrank_mono hpW
      rw [p.2] at h
      exact h
    have hWrankle : Module.finrank ℝ W ≤ 2 := by
      have h := Submodule.finrank_mono hWle
      rw [l.2] at h
      exact h
    by_contra hne
    have htwo : 2 ≤ Module.finrank ℝ W := by omega
    have hWl : W = l.1 :=
      Submodule.eq_of_le_of_finrank_eq hWle (by rw [l.2]; omega)
    have hWl' : W = l'.1 :=
      Submodule.eq_of_le_of_finrank_eq hWle' (by rw [l'.2]; omega)
    exact hll' (Subtype.ext (hWl.symm.trans hWl'))
  have hpEq : p.1 = W := Submodule.eq_of_le_of_finrank_eq hpW (by rw [p.2, hWrank])
  have hqEq : q.1 = W := Submodule.eq_of_le_of_finrank_eq hqW (by rw [q.2, hWrank])
  exact Subtype.ext (hpEq.trans hqEq.symm)
theorem aux608_projective_rich_points_pair_cover {d : ℕ}
    (L : Finset (PFlat ℝ (d + 1) 2)) (k : ℕ) (hk : 2 ≤ k) :
    ∃ T : Finset (PFlat ℝ (d + 1) 1),
      {x : PFlat ℝ (d + 1) 1 | k ≤ (L.filter (fun l => x.1 ≤ l.1)).card} ⊆
        (T : Set (PFlat ℝ (d + 1) 1)) ∧
        T.card ≤ L.card ^ 2 := by
  classical
  let witness (p : {p : PFlat ℝ (d + 1) 2 × PFlat ℝ (d + 1) 2 // p ∈ L.offDiag}) :=
    if h : ∃ x : PFlat ℝ (d + 1) 1, x.1 ≤ p.1.1.1 ∧ x.1 ≤ p.1.2.1 then
      Classical.choose h
    else aux608_projectivePointOnLine p.1.1
  let T := L.offDiag.attach.image witness
  have hTcard : T.card ≤ L.card ^ 2 := by
    dsimp [T]
    calc
      _ ≤ L.offDiag.attach.card := Finset.card_image_le
      _ = L.offDiag.card := Finset.card_attach
      _ ≤ L.card ^ 2 := by
        rw [Finset.offDiag_card]
        calc
          L.card * L.card - L.card ≤ L.card * L.card := Nat.sub_le _ _
          _ = L.card ^ 2 := by simp [pow_two]
  have hsub : {x : PFlat ℝ (d + 1) 1 | k ≤ (L.filter (fun l => x.1 ≤ l.1)).card} ⊆
      (T : Set (PFlat ℝ (d + 1) 1)) := by
    intro x hx
    have hcard : 2 ≤ (L.filter (fun l => x.1 ≤ l.1)).card := hk.trans hx
    obtain ⟨l₁, l₂, hl₁, hl₂, hne⟩ :=
      Finset.one_lt_card_iff.mp (show 1 < (L.filter (fun l => x.1 ≤ l.1)).card by omega)
    rcases Finset.mem_filter.mp hl₁ with ⟨hl₁L, hx₁⟩
    rcases Finset.mem_filter.mp hl₂ with ⟨hl₂L, hx₂⟩
    have hp : (l₁, l₂) ∈ L.offDiag := by
      rw [Finset.mem_offDiag]
      exact ⟨hl₁L, hl₂L, hne⟩
    let p : {p : PFlat ℝ (d + 1) 2 × PFlat ℝ (d + 1) 2 // p ∈ L.offDiag} := ⟨(l₁, l₂), hp⟩
    have heq : witness p = x := by
      have hshare : ∃ y : PFlat ℝ (d + 1) 1, y.1 ≤ l₁.1 ∧ y.1 ≤ l₂.1 :=
        ⟨x, hx₁, hx₂⟩
      dsimp [witness]
      rw [dif_pos hshare]
      exact aux608_projectivePoint_eq_of_two_lines hne
        (Classical.choose_spec hshare).1
        (Classical.choose_spec hshare).2 hx₁ hx₂
    rw [← heq]
    change witness p ∈ L.offDiag.attach.image witness
    exact Finset.mem_image.mpr ⟨p, Finset.mem_attach _ p, rfl⟩
  exact ⟨T, hsub, hTcard⟩
theorem aux608_projective_rich_lines_pair_cover {d : ℕ}
    (X : Finset (PFlat ℝ (d + 1) 1)) (k : ℕ) (hk : 2 ≤ k) :
    ∃ T : Finset (PFlat ℝ (d + 1) 2),
      {l : PFlat ℝ (d + 1) 2 | k ≤ (X.filter (fun x => x.1 ≤ l.1)).card} ⊆
        (T : Set (PFlat ℝ (d + 1) 2)) ∧
        T.card ≤ X.card ^ 2 := by
  classical
  let pairLine (p : {p : PFlat ℝ (d + 1) 1 × PFlat ℝ (d + 1) 1 // p ∈ X.offDiag}) :=
    aux608_projectiveLineThroughPoints p.1.1 p.1.2 (Finset.mem_offDiag.mp p.2).2.2
  let T := X.offDiag.attach.image pairLine
  have hTcard : T.card ≤ X.card ^ 2 := by
    dsimp [T]
    calc
      _ ≤ X.offDiag.attach.card := Finset.card_image_le
      _ = X.offDiag.card := Finset.card_attach
      _ ≤ X.card ^ 2 := by
        rw [Finset.offDiag_card]
        calc
          X.card * X.card - X.card ≤ X.card * X.card := Nat.sub_le _ _
          _ = X.card ^ 2 := by simp [pow_two]
  have hsub : {l : PFlat ℝ (d + 1) 2 | k ≤ (X.filter (fun x => x.1 ≤ l.1)).card} ⊆
      (T : Set (PFlat ℝ (d + 1) 2)) := by
    intro l hl
    have hcard : 2 ≤ (X.filter (fun x => x.1 ≤ l.1)).card := hk.trans hl
    obtain ⟨x, y, hx, hy, hne⟩ :=
      Finset.one_lt_card_iff.mp (show 1 < (X.filter (fun x => x.1 ≤ l.1)).card by omega)
    rcases Finset.mem_filter.mp hx with ⟨hxX, hxl⟩
    rcases Finset.mem_filter.mp hy with ⟨hyX, hyl⟩
    have hp : (x, y) ∈ X.offDiag := by
      rw [Finset.mem_offDiag]
      exact ⟨hxX, hyX, hne⟩
    let p : {p : PFlat ℝ (d + 1) 1 × PFlat ℝ (d + 1) 1 // p ∈ X.offDiag} := ⟨(x, y), hp⟩
    have hline : pairLine p = l :=
      aux608_projectiveLineThroughPoints_eq_of_contains x y hne l hxl hyl
    change l ∈ X.offDiag.attach.image pairLine
    rw [← hline]
    exact Finset.mem_image.mpr ⟨p, Finset.mem_attach _ p, rfl⟩
  exact ⟨T, hsub, hTcard⟩
theorem aux608_finsupp_exp_sum_le_one {m : Fin 3 →₀ ℕ}
    (hm : m.sum (fun _ e => e) ≤ 1) :
    m = 0 ∨ ∃ i : Fin 3, m = Finsupp.single i 1 := by
  classical
  have hsum : (∑ i : Fin 3, m i) ≤ 1 := by simpa [Finsupp.sum_fintype] using hm
  have hsupp : m.support.card ≤ 1 := by
    calc
      m.support.card = ∑ i ∈ m.support, 1 := by simp
      _ ≤ ∑ i ∈ m.support, m i := by
        apply Finset.sum_le_sum
        intro i hi
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      _ = m.sum (fun _ e => e) := by simp [Finsupp.sum]
      _ ≤ 1 := hm
  by_cases hne : m.support.Nonempty
  · have hcard : m.support.card = 1 := by
      have hpos := Finset.card_pos.mpr hne
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have hmi : m i = 1 := by
      have hiMem : i ∈ m.support := by rw [hi]; simp
      have hmi0 : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hiMem)
      have hmiLe : m i ≤ m.sum (fun _ e => e) := by
        simpa using Finsupp.single_le_sum (f := m) (g := fun _ e => e)
          (fun _ _ => Nat.zero_le _) i
      omega
    right
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst j
      simp [hmi]
    · have hjnot : j ∉ m.support := by rw [hi]; simp [hji]
      have hmj : m j = 0 := by
        by_contra hmj
        exact hjnot (Finsupp.mem_support_iff.mpr hmj)
      simp [hmj, hji]
  · left
    exact Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
theorem aux608_totalDegree_one_as_affine (p : Poly 3) (hp : p.totalDegree = 1) :
    p = MvPolynomial.C (p.coeff 0) +
      ∑ i : Fin 3, MvPolynomial.C (p.coeff (Finsupp.single i 1)) * MvPolynomial.X i := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm0 : m = 0
  · subst m
    simp
  · by_cases hms : ∃ i : Fin 3, m = Finsupp.single i 1
    · rcases hms with ⟨i, rfl⟩
      have hne0 : Finsupp.single i 1 ≠ (0 : Fin 3 →₀ ℕ) := by simp
      simp [Ne.symm hne0, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul,
        Finsupp.single_eq_single_iff]
    · have hdeg : 1 < ∑ i ∈ m.support, m i := by
        by_contra h
        have hmle : m.sum (fun _ e => e) ≤ 1 := by
          have h' : ∑ i ∈ m.support, m i ≤ 1 := by omega
          simpa [Finsupp.sum] using h'
        rcases aux608_finsupp_exp_sum_le_one hmle with hmzero | ⟨i, hi⟩
        · exact hm0 hmzero
        · exact hms ⟨i, hi⟩
      have hcoeff : p.coeff m = 0 := by
        apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        rw [hp]
        exact hdeg
      have hneSingle (i : Fin 3) : m ≠ Finsupp.single i 1 := by
        intro heq
        exact hms ⟨i, heq⟩
      have hneSingle' (i : Fin 3) : Finsupp.single i 1 ≠ m := (hneSingle i).symm
      have hzero0 : (0 : Fin 3 →₀ ℕ) ≠ m := fun h => hm0 h.symm
      simp [hzero0, hcoeff, hneSingle', MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul,
        Finsupp.single_eq_single_iff]
noncomputable def aux608_affineLinearPart (p : Poly 3) : E 3 →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin 3, p.coeff (Finsupp.single i 1) * x i
  map_add' := by
    intro x y
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' := by
    intro a x
    simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
theorem aux608_eval_totalDegree_one (p : Poly 3) (hp : p.totalDegree = 1) (x : E 3) :
    evalR p x = p.coeff 0 + aux608_affineLinearPart p x := by
  unfold evalR
  conv_lhs => rw [aux608_totalDegree_one_as_affine p hp]
  simp [aux608_affineLinearPart, MvPolynomial.eval_add, MvPolynomial.eval_sum,
    MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
theorem aux608_affineLinearPart_ne_zero (p : Poly 3) (hp : p.totalDegree = 1) :
    aux608_affineLinearPart p ≠ 0 := by
  intro hzero
  have hcoeff (i : Fin 3) : p.coeff (Finsupp.single i 1) = 0 := by
    let e : E 3 := WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have heval : aux608_affineLinearPart p e = p.coeff (Finsupp.single i 1) := by
      simp [aux608_affineLinearPart, e]
    have h := congrArg (fun F : E 3 →ₗ[ℝ] ℝ => F e) hzero
    simpa [heval] using h
  have hconst : p = MvPolynomial.C (p.coeff 0) := by
    rw [aux608_totalDegree_one_as_affine p hp]
    simp [hcoeff]
  rw [hconst] at hp
  simp at hp
theorem aux608_exists_plane_for_linear_polynomial (p : Poly 3) (hp : p.totalDegree = 1) :
    ∃ H : Plane 3, ∀ l : Line 3, onPolynomial p l → l.1 ≤ H.1 := by
  classical
  have hA : aux608_affineLinearPart p ≠ 0 := aux608_affineLinearPart_ne_zero p hp
  have hcoeff : ∃ i : Fin 3, p.coeff (Finsupp.single i 1) ≠ 0 := by
    by_contra h
    have hcoeffZero (i : Fin 3) : p.coeff (Finsupp.single i 1) = 0 := by
      by_contra hi
      exact h ⟨i, hi⟩
    apply hA
    ext x
    simp [aux608_affineLinearPart, hcoeffZero]
  obtain ⟨i, hi⟩ := hcoeff
  let A := aux608_affineLinearPart p
  let e : E 3 := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hAe : A e = p.coeff (Finsupp.single i 1) := by
    simp [A, aux608_affineLinearPart, e]
  have hsurj : Function.Surjective A := by
    intro y
    refine ⟨(y / p.coeff (Finsupp.single i 1)) • e, ?_⟩
    rw [map_smul, hAe, smul_eq_mul]
    field_simp [hi]
  let x₀ : E 3 := Classical.choose (hsurj (-p.coeff 0))
  have hx₀ : A x₀ = -p.coeff 0 := Classical.choose_spec (hsurj (-p.coeff 0))
  let H : AffineSubspace ℝ (E 3) := AffineSubspace.mk' x₀ A.ker
  have hdim : Module.finrank ℝ A.ker = 2 := by
    have h := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj] at h
    have hE : Module.finrank ℝ (E 3) = 3 := by simp [E]
    have htop : Module.finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by simp
    rw [htop, hE] at h
    omega
  let Hplane : Plane 3 := ⟨H, ⟨x₀, AffineSubspace.self_mem_mk' x₀ A.ker⟩, by
    rw [AffineSubspace.direction_mk']
    exact hdim⟩
  refine ⟨Hplane, ?_⟩
  intro l hl
  intro x hx
  change x ∈ AffineSubspace.mk' x₀ A.ker
  rw [AffineSubspace.mem_mk']
  have hevalZero : p.coeff 0 + A x = 0 := by
    rw [← aux608_eval_totalDegree_one p hp x]
    exact hl x hx
  have hAx : A x = A x₀ := by linarith [hx₀]
  have hdiff : A (x -ᵥ x₀) = A x - A x₀ := by simp [vsub_eq_sub]
  change A (x -ᵥ x₀) = 0
  rw [hdiff, hAx]
  simp
end TrackC
end DistinctDistances
end
