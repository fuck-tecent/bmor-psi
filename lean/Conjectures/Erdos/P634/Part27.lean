import Mathlib.NumberTheory.Niven
import Conjectures.Erdos.P634.Part22
import Conjectures.Erdos.P634.Part24
import Conjectures.Erdos.P634.Part25

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_27_01
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem Row4.lattice : ∀ (k : ℕ) (S : Finset ℝ), S.card = k → (∀ x ∈ S, 0 ≤ x) →
    (∀ x ∈ S, x ≤ (k : ℝ) - 1) → (∀ x ∈ S, ∀ y ∈ S, x < y → x + 1 ≤ y) →
    S = (Finset.range k).image (fun n : ℕ => (n : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro S hc _ _ _
    rw [Finset.card_eq_zero.mp hc]; rfl
  | succ k ih =>
    intro S hc h0 h1 hgap
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne with hmdef
    have hm : m ∈ S := S.max'_mem hne
    have hle : ∀ x ∈ S, x ≤ m := fun x hx => S.le_max' x hx
    set S' := S.erase m with hS'
    have hc' : S'.card = k := by rw [Finset.card_erase_of_mem hm, hc]; rfl
    have hlt : ∀ x ∈ S', x < m := fun x hx =>
      lt_of_le_of_ne (hle x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    have hm1 : m ≤ (k : ℝ) := by have := h1 m hm; push_cast at this; linarith
    have hS'eq := ih S' hc' (fun x hx => h0 x (Finset.mem_of_mem_erase hx))
      (fun x hx => by
        have := hgap x (Finset.mem_of_mem_erase hx) m hm (hlt x hx); linarith)
      (fun x hx y hy hxy => hgap x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
    have hmk : m = k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have := h0 m hm
        push_cast at hm1 ⊢
        linarith
      · have hmem : ((k - 1 : ℕ) : ℝ) ∈ S' := by
          rw [hS'eq]; exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
        have := hgap _ (Finset.mem_of_mem_erase hmem) m hm (hlt _ hmem)
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [hk1] at this
        linarith
    rw [← Finset.insert_erase hm, ← hS', hS'eq, hmk, Finset.range_add_one, Finset.image_insert]

theorem Row4.b_edge_ends (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c) (i : Fin N)
    (k : Fin 3) (hlen : D.eLen (i, k) = b) :
    (D.tile i).angleAt (k + 2) = Real.pi - 3 * α ∧
      (((D.tile i).angleAt k = 2 * α ∧ (D.tile i).angleAt (k + 1) = α) ∨
        ((D.tile i).angleAt k = α ∧ (D.tile i).angleAt (k + 1) = 2 * α)) := by
  obtain ⟨hab, hac, hbc⟩ := Row4.scalene D hα h
  have hopp : (D.tile i).oppLen (k + 2) = b := by
    rw [← hlen]; unfold Tri.oppLen Dissection.eLen
    rw [show k + 2 + 1 = k by fin_cases k <;> rfl, show k + 2 + 2 = k + 1 by fin_cases k <;> rfl]
  obtain ⟨σ', hσ'⟩ := (D.tiles_congruent i).exists_perm
  have hk2 : (D.tile i).angleAt (k + 2) = Real.pi - 3 * α := by
    obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
    rw [(hσ' (k + 2)).1]
    rw [(hσ' (k + 2)).2] at hopp
    obtain ⟨m, hm⟩ := σ.surjective (σ' (k + 2))
    rw [← hm] at hopp ⊢
    have h3 : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
    rcases h3 with rfl | rfl | rfl
    · rw [o0] at hopp; exact absurd hopp hab
    · exact h1
    · rw [o2] at hopp; exact absurd hopp.symm hbc
  have hne0 : k ≠ k + 2 := by fin_cases k <;> decide
  have hne1 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have hne01 : k ≠ k + 1 := by fin_cases k <;> decide
  have a0 := Row4.tile_angles_ne D hα h i hne0
  have a1 := Row4.tile_angles_ne D hα h i hne1
  have a01 := Row4.tile_angles_ne D hα h i hne01
  rw [hk2] at a0 a1
  refine ⟨hk2, ?_⟩
  rcases Row4.tile_angle_mem D h i k with e | e | e <;>
    rcases Row4.tile_angle_mem D h i (k + 1) with f | f | f
  · exact absurd (e.trans f.symm) a01
  · exact absurd f a1
  · exact Or.inr ⟨e, f⟩
  · exact absurd e a0
  · exact absurd e a0
  · exact absurd e a0
  · exact Or.inl ⟨e, f⟩
  · exact absurd f a1
  · exact absurd (e.trans f.symm) a01

theorem Row4.b_edge_unique (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c) (i : Fin N)
    {k k' : Fin 3} (hk : D.eLen (i, k) = b) (hk' : D.eLen (i, k') = b) : k = k' := by
  have e1 := (Row4.b_edge_ends D hα h i k hk).1
  have e2 := (Row4.b_edge_ends D hα h i k' hk').1
  by_contra hne
  have : k + 2 ≠ k' + 2 := fun e => hne (by simpa using e)
  exact Row4.tile_angles_ne D hα h i this (e1.trans e2.symm)

theorem Row4.sideEdges_subsingleton (D : CongruentDissection N) (j : Fin 3)
    {e₁ e₂ : Fin N × Fin 3} (h₁ : e₁ ∈ D.sideEdges j) (h₂ : e₂ ∈ D.sideEdges j) (hne : e₁ ≠ e₂) :
    (D.eSet e₁ ∩ D.eSet e₂).Subsingleton := by
  obtain ⟨g, c, hg, hle, hj, hj1, hj2⟩ := exists_supporting D.target j
  have hS : {x ∈ D.target.carrier | g x = c} = D.target.edge j :=
    target_contact_side D.target g c hle hj hj1 hj2
  have hon : ∀ e ∈ D.sideEdges j, ∀ y ∈ (D.tile e.1).edge e.2, g y = c := by
    intro e he y hy
    unfold Dissection.sideEdges at he
    have hy' : y ∈ {x ∈ D.target.carrier | g x = c} := by
      rw [hS]; exact (Finset.mem_filter.mp he).2 hy
    exact hy'.2
  have hleT : ∀ e : Fin N × Fin 3, ∀ y ∈ (D.tile e.1).carrier, g y ≤ c :=
    fun e y hy => hle y (tile_subset_target D.toDissection e.1 hy)
  exact D.toDissection.sameside_edges_subsingleton g c hg hne (hleT e₁) (hleT e₂)
    (hon e₁ h₁) (hon e₂ h₂)

theorem Row4.bk_leg (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c) {j : Fin 3}
    {P B : Plane} (hPB : P ≠ B) (hside : D.target.edge j = segment ℝ P B)
    (hlen : dist P B = dist (D.target.pts j) (D.target.pts (j + 1)))
    (hends : ∀ v, D.target.pts v ∈ segment ℝ P B → D.target.pts v = P ∨ D.target.pts v = B)
    (hPγ : ∀ i, (D.tile i).localAngle P ≠ 2 * α) (hBγ : ∀ i, (D.tile i).localAngle B ≠ 2 * α)
    {k : ℕ} (hk : 2 ≤ k) (hcard : ((D.sideEdges j).filter (fun e => D.eLen e = b)).card = k)
    (hall : ∀ e ∈ D.sideEdges j, D.eLen e = b) : False := by
  obtain ⟨hα0, hα3, ha, -, hb⟩ := Row4.model_sides D h
  have hπ := Real.pi_pos
  have hκ : 1 / 2 < Real.cos α := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le (by linarith) (by linarith)
  have hb0 : 0 < b := by rw [hb]; exact mul_pos (by nlinarith) ha
  have hfilt : (D.sideEdges j).filter (fun e => D.eLen e = b) = D.sideEdges j :=
    Finset.filter_true_of_mem hall
  have hEcard : (D.sideEdges j).card = k := by rw [← hfilt]; exact hcard
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hL : dist P B = k * b := by
    have hs := D.toDissection.side_len_sum j
    rw [Finset.sum_congr rfl (fun e he => hall e he), Finset.sum_const, hEcard, nsmul_eq_mul] at hs
    rw [hlen, ← hs]
  
  set f : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap P B with hfdef
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ ht
    simp only [hfdef, AffineMap.lineMap_apply] at ht
    have hv : B -ᵥ P ≠ 0 := vsub_ne_zero.mpr hPB.symm
    have h1 := vadd_right_cancel P ht
    have h2 : (t₁ - t₂) • (B -ᵥ P) = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv)
  have hseg : segment ℝ P B = f '' Set.Icc 0 1 := segment_eq_image_lineMap ℝ P B
  set θ := Function.invFunOn f (Set.Icc (0 : ℝ) 1) with hθdef
  have hθ : ∀ x ∈ segment ℝ P B, θ x ∈ Set.Icc (0 : ℝ) 1 ∧ f (θ x) = x := by
    intro x hx
    rw [hseg] at hx
    exact ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have hdist : ∀ t₁ t₂ : ℝ, dist (f t₁) (f t₂) = |t₁ - t₂| * (k * b) := by
    intro t₁ t₂
    rw [hfdef, dist_lineMap_lineMap, Real.dist_eq, hL]
  have hf0 : f 0 = P := by rw [hfdef, AffineMap.lineMap_apply_zero]
  have hf1 : f 1 = B := by rw [hfdef, AffineMap.lineMap_apply_one]
  have hsub : ∀ e ∈ D.sideEdges j, D.eSet e ⊆ segment ℝ P B := fun e he => by
    rw [← hside]; unfold Dissection.sideEdges at he; exact (Finset.mem_filter.mp he).2
  have hend : ∀ e ∈ D.sideEdges j, ∀ m : Fin 3, (m = e.2 ∨ m = e.2 + 1) →
      (D.tile e.1).pts m ∈ segment ℝ P B := by
    intro e he m hm
    apply hsub e he
    rcases hm with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  
  let t0 : Fin N × Fin 3 → ℝ := fun e => θ ((D.tile e.1).pts e.2)
  let t1 : Fin N × Fin 3 → ℝ := fun e => θ ((D.tile e.1).pts (e.2 + 1))
  let lo : Fin N × Fin 3 → ℝ := fun e => k * min (t0 e) (t1 e)
  have hunit : ∀ e ∈ D.sideEdges j, |t0 e - t1 e| * k = 1 := by
    intro e he
    have h1 := (hθ _ (hend e he e.2 (Or.inl rfl))).2
    have h2 := (hθ _ (hend e he (e.2 + 1) (Or.inr rfl))).2
    have hd := hdist (t0 e) (t1 e)
    rw [h1, h2] at hd
    have hl : dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = b := hall e he
    rw [hl] at hd
    have e2 : b * (|t0 e - t1 e| * k - 1) = 0 := by linear_combination -hd
    linarith [(mul_eq_zero.mp e2).resolve_left hb0.ne']
  have hlo0 : ∀ e ∈ D.sideEdges j, 0 ≤ lo e := by
    intro e he
    have := (hθ _ (hend e he e.2 (Or.inl rfl))).1.1
    have := (hθ _ (hend e he (e.2 + 1) (Or.inr rfl))).1.1
    exact mul_nonneg hkR.le (le_min (by assumption) (by assumption))
  have hmaxmin : ∀ e ∈ D.sideEdges j, k * max (t0 e) (t1 e) = lo e + 1 := by
    intro e he
    have hu := hunit e he
    have : max (t0 e) (t1 e) - min (t0 e) (t1 e) = |t0 e - t1 e| := by
      rw [max_sub_min_eq_abs, abs_sub_comm]
    show k * max (t0 e) (t1 e) = k * min (t0 e) (t1 e) + 1
    nlinarith
  have hlo1 : ∀ e ∈ D.sideEdges j, lo e ≤ (k : ℝ) - 1 := by
    intro e he
    have := hmaxmin e he
    have h1 := (hθ _ (hend e he e.2 (Or.inl rfl))).1.2
    have h2 := (hθ _ (hend e he (e.2 + 1) (Or.inr rfl))).1.2
    have : max (t0 e) (t1 e) ≤ 1 := max_le h1 h2
    nlinarith
  
  have hmem : ∀ e ∈ D.sideEdges j, ∀ t, lo e ≤ k * t → k * t ≤ lo e + 1 → f t ∈ D.eSet e := by
    intro e he t ht1 ht2
    have h1 := (hθ _ (hend e he e.2 (Or.inl rfl))).2
    have h2 := (hθ _ (hend e he (e.2 + 1) (Or.inr rfl))).2
    have hmm := hmaxmin e he
    have htseg : t ∈ segment ℝ (t0 e) (t1 e) := by
      rw [segment_eq_uIcc]
      constructor
      · show min (t0 e) (t1 e) ≤ t
        have : k * min (t0 e) (t1 e) ≤ k * t := ht1
        exact le_of_mul_le_mul_left this hkR
      · show t ≤ max (t0 e) (t1 e)
        have : k * t ≤ k * max (t0 e) (t1 e) := by rw [hmm]; exact ht2
        exact le_of_mul_le_mul_left this hkR
    have := Set.mem_image_of_mem f htseg
    rw [image_segment ℝ f (t0 e) (t1 e)] at this
    show f t ∈ segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
    rw [← h1, ← h2]; exact this
  
  have hgap : ∀ e ∈ D.sideEdges j, ∀ e' ∈ D.sideEdges j, e ≠ e' → lo e ≤ lo e' →
      lo e + 1 ≤ lo e' := by
    intro e he e' he' hne hle
    by_contra hcon
    push Not at hcon
    have hsing := Row4.sideEdges_subsingleton D j he he' hne
    have hz : ∀ z : ℝ, lo e' ≤ z → z ≤ lo e + 1 → f (z / k) ∈ D.eSet e ∩ D.eSet e' := by
      intro z hz1 hz2
      have hkz : k * (z / k) = z := by field_simp
      refine ⟨hmem e he _ (by rw [hkz]; linarith) (by rw [hkz]; linarith),
        hmem e' he' _ (by rw [hkz]; linarith) (by rw [hkz]; linarith)⟩
    have hA := hz (lo e') le_rfl hcon.le
    have hB := hz ((lo e' + lo e + 1) / 2) (by linarith) (by linarith)
    have h1 := hf_inj (hsing hA hB)
    have h2 : lo e' = (lo e' + lo e + 1) / 2 := by
      field_simp at h1; linarith
    linarith
  have hloinj : Set.InjOn lo (D.sideEdges j) := by
    intro e he e' he' hh
    by_contra hne
    have := hgap e he e' he' hne hh.le
    linarith
  
  have hS := Row4.lattice k ((D.sideEdges j).image lo)
    (by rw [Finset.card_image_of_injOn hloinj, hEcard])
    (fun x hx => by obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx; exact hlo0 e he)
    (fun x hx => by obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx; exact hlo1 e he)
    (fun x hx y hy hxy => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hy
      exact hgap e he e' he' (fun hh => by rw [hh] at hxy; exact lt_irrefl _ hxy) hxy.le)
  have hlonat : ∀ e ∈ D.sideEdges j, ∃ n : ℕ, n < k ∧ lo e = n := by
    intro e he
    have hm : lo e ∈ (D.sideEdges j).image lo := Finset.mem_image_of_mem lo he
    rw [hS] at hm
    obtain ⟨n, hn, hn'⟩ := Finset.mem_image.mp hm
    exact ⟨n, Finset.mem_range.mp hn, hn'.symm⟩
  
  let gpt : Fin N × Fin 3 → Plane := fun e =>
    if (D.tile e.1).angleAt e.2 = 2 * α then (D.tile e.1).pts e.2 else (D.tile e.1).pts (e.2 + 1)
  have hgγ : ∀ e ∈ D.sideEdges j, (D.tile e.1).localAngle (gpt e) = 2 * α ∧
      (k * θ (gpt e) = lo e ∨ k * θ (gpt e) = lo e + 1) ∧ gpt e ∈ segment ℝ P B := by
    intro e he
    obtain ⟨-, hends'⟩ := Row4.b_edge_ends D hα h e.1 e.2 (hall e he)
    have hmm := hmaxmin e he
    by_cases hc : (D.tile e.1).angleAt e.2 = 2 * α
    · have hg : gpt e = (D.tile e.1).pts e.2 := if_pos hc
      rw [hg]
      refine ⟨by rw [(D.tile e.1).localAngle_vertex]; exact hc, ?_, hend e he e.2 (Or.inl rfl)⟩
      rcases le_total (t0 e) (t1 e) with hle | hle
      · left; show (k : ℝ) * t0 e = k * min (t0 e) (t1 e); rw [min_eq_left hle]
      · right; show (k : ℝ) * t0 e = lo e + 1; rw [← hmm, max_eq_left hle]
    · have hg : gpt e = (D.tile e.1).pts (e.2 + 1) := if_neg hc
      have hc' : (D.tile e.1).angleAt (e.2 + 1) = 2 * α := by
        rcases hends' with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd h1 hc
        · exact h2
      rw [hg]
      refine ⟨by rw [(D.tile e.1).localAngle_vertex]; exact hc', ?_, hend e he (e.2 + 1) (Or.inr rfl)⟩
      rcases le_total (t0 e) (t1 e) with hle | hle
      · right; show (k : ℝ) * t1 e = lo e + 1; rw [← hmm, max_eq_right hle]
      · left; show (k : ℝ) * t1 e = k * min (t0 e) (t1 e); rw [min_eq_right hle]
  
  have hfig : ∀ Q ∈ segment ℝ P B, Q ≠ P → Q ≠ B → ∀ i i' : Fin N,
      (D.tile i).localAngle Q = 2 * α → (D.tile i').localAngle Q = 2 * α → i = i' := by
    intro Q hQ hQP hQB i i' hi hi'
    have hQf : Q ∈ frontier D.target.carrier :=
      Erdos634.SideWall.edge_subset_frontier D.target j (by rw [hside]; exact hQ)
    have hQv : Q ∉ Set.range D.target.pts := by
      rintro ⟨v, hv⟩
      rcases hends v (by rw [hv]; exact hQ) with h1 | h1
      · exact hQP (hv.symm.trans h1)
      · exact hQB (hv.symm.trans h1)
    have hc := Row4.count_eq D hα h hα0 hα3 Q
    rw [D.target.localAngle_frontier hQf hQv] at hc
    set P₁ := ({i | (D.tile i).localAngle Q = α} : Finset (Fin N)).card
    set Q₁ := ({i | (D.tile i).localAngle Q = Real.pi - 3 * α} : Finset (Fin N)).card
    set R₁ := ({i | (D.tile i).localAngle Q = 2 * α} : Finset (Fin N)).card with hR₁
    set S₁ := ({i | (D.tile i).localAngle Q = Real.pi} : Finset (Fin N)).card
    set T₁ := ({i | (D.tile i).localAngle Q = 2 * Real.pi} : Finset (Fin N)).card
    obtain ⟨h1, h2⟩ := Row4.fig_arith hα (P := P₁) (Q := Q₁) (R := R₁) (S := S₁) (T := T₁)
      (j := 1) (k := 0) (by push_cast; linear_combination -hc)
    have hR : R₁ ≤ 1 := by omega
    exact Finset.card_le_one.mp hR i (by simp [hi]) i' (by simp [hi'])
  
  have hpos : ∀ e ∈ D.sideEdges j, ∃ n : ℕ, 1 ≤ n ∧ n ≤ k - 1 ∧ (k : ℝ) * θ (gpt e) = n := by
    intro e he
    obtain ⟨hγ, hlo, hsg⟩ := hgγ e he
    obtain ⟨n, hn, hn'⟩ := hlonat e he
    have hθg := hθ (gpt e) hsg
    have hne0 : (k : ℝ) * θ (gpt e) ≠ 0 := by
      intro h0
      have ht0 : θ (gpt e) = 0 := (mul_eq_zero.mp h0).resolve_left hkR.ne'
      have hP' : gpt e = P := by rw [← hθg.2, ht0, hf0]
      exact hPγ e.1 (by rw [← hP']; exact hγ)
    have hnek : (k : ℝ) * θ (gpt e) ≠ k := by
      intro hk'
      have ht1 : θ (gpt e) = 1 := mul_left_cancel₀ hkR.ne' (hk'.trans (mul_one (k : ℝ)).symm)
      have hB' : gpt e = B := by rw [← hθg.2, ht1, hf1]
      exact hBγ e.1 (by rw [← hB']; exact hγ)
    rcases hlo with h' | h'
    · refine ⟨n, ?_, by omega, by rw [h', hn']⟩
      by_contra h0
      push Not at h0
      have hn0 : n = 0 := by omega
      exact hne0 (by rw [h', hn', hn0]; simp)
    · refine ⟨n + 1, by omega, ?_, by rw [h', hn']; push_cast; ring⟩
      by_contra hc
      push Not at hc
      have hnk : n + 1 = k := by omega
      exact hnek (by rw [h', hn']; exact_mod_cast hnk)
  choose! npos hnpos using hpos
  have hmaps : ∀ e ∈ D.sideEdges j, npos e ∈ Finset.Icc 1 (k - 1) := fun e he =>
    Finset.mem_Icc.mpr ⟨(hnpos e he).1, (hnpos e he).2.1⟩
  have hinj : Set.InjOn npos (D.sideEdges j) := by
    intro e he e' he' hh
    by_contra hne
    obtain ⟨hγ, -, hsg⟩ := hgγ e he
    obtain ⟨hγ', -, hsg'⟩ := hgγ e' he'
    have hθeq : θ (gpt e) = θ (gpt e') := by
      have h1 := (hnpos e he).2.2
      have h2 := (hnpos e' he').2.2
      have hh' : (npos e : ℝ) = npos e' := by rw [hh]
      exact mul_left_cancel₀ hkR.ne' (h1.trans (hh'.trans h2.symm))
    have hgeq : gpt e = gpt e' := by
      rw [← (hθ _ hsg).2, ← (hθ _ hsg').2, hθeq]
    have hQP : gpt e ≠ P := fun hq => hPγ e.1 (by rw [← hq]; exact hγ)
    have hQB : gpt e ≠ B := fun hq => hBγ e.1 (by rw [← hq]; exact hγ)
    have hti : e.1 = e'.1 := hfig (gpt e) hsg hQP hQB e.1 e'.1 hγ (by rw [hgeq]; exact hγ')
    have hk' : e.2 = e'.2 :=
      Row4.b_edge_unique D hα h e.1 (hall e he) (by rw [hti]; exact hall e' he')
    exact hne (Prod.ext hti hk')
  have hle := Finset.card_le_card_of_injOn npos (fun e he => hmaps e he) hinj
  rw [hEcard, Nat.card_Icc] at hle
  omega

theorem Row4.third_not_on_side (T : Tri) (j : Fin 3) :
    T.pts (j + 2) ∉ segment ℝ (T.pts j) (T.pts (j + 1)) := by
  intro hmem
  obtain ⟨g, c, -, hle, hj, hj1, hj2⟩ := exists_supporting T j
  have hS := target_contact_side T g c hle hj hj1 hj2
  rw [← hS] at hmem
  linarith [hmem.2]

theorem Row4.not_prime (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    (hA : D.target.angleAt 0 = α) (hC : D.target.angleAt 1 = α) : ¬ N.Prime := by
  intro hN
  obtain ⟨j, hj, k, hk2, -, hcard, hall⟩ := Row4.prime_reduced D hα h hA hC hN
  obtain ⟨hα0, hα3, -⟩ := Row4.model_sides D h
  have hB : D.target.angleAt 2 = Real.pi - 2 * α := by
    have := D.target.angleAt_sum; rw [hA, hC] at this; linarith
  obtain ⟨hBγ, -⟩ := Row4.corner_B D hα h hα0 hα3 hB
  have hne : ∀ i j : Fin 3, i ≠ j → D.target.pts i ≠ D.target.pts j := fun i j hij e =>
    hij (D.target.indep.injective e)
  rcases hj with rfl | rfl
  · 
    refine Row4.bk_leg D hα h (hne 1 2 (by decide)) rfl rfl ?_
      (fun i => (Row4.corner_A D hα h hα0 hα3 hC i).2) hBγ hk2 hcard hall
    intro v hv
    have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
    rcases h3 with rfl | rfl | rfl
    · exact absurd hv (Row4.third_not_on_side D.target 1)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · 
    have hsAB : D.target.edge 2 = segment ℝ (D.target.pts 0) (D.target.pts 2) := by
      show segment ℝ (D.target.pts 2) (D.target.pts (2 + 1)) = _
      rw [show (2 : Fin 3) + 1 = 0 from rfl, segment_symm]
    refine Row4.bk_leg D hα h (hne 0 2 (by decide)) hsAB (by rw [dist_comm]; rfl) ?_
      (fun i => (Row4.corner_A D hα h hα0 hα3 hA i).2) hBγ hk2 hcard hall
    intro v hv
    have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
    rcases h3 with rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [segment_symm] at hv
      exact absurd hv (Row4.third_not_on_side D.target 2)
    · exact Or.inr rfl

end Erdos634.Geometry
end PackMod_27_01

section PackMod_27_02
open scoped Classical

namespace Erdos634.Geometry

open Real Polynomial

def Row2.cheb {R : Type*} [CommRing R] (z : R) : ℕ → R
  | 0 => 2
  | 1 => z
  | (k + 2) => z * Row2.cheb z (k + 1) - Row2.cheb z k

theorem Row2.cheb_cos (θ : ℝ) : ∀ k : ℕ, Row2.cheb (2 * Real.cos θ) k = 2 * Real.cos (k * θ)
  | 0 => by simp [Row2.cheb]
  | 1 => by simp [Row2.cheb]
  | (k + 2) => by
      rw [Row2.cheb, Row2.cheb_cos θ (k + 1), Row2.cheb_cos θ k]
      have key : Real.cos (((k : ℝ) + 1) * θ + θ) + Real.cos (((k : ℝ) + 1) * θ - θ)
          = 2 * Real.cos (((k : ℝ) + 1) * θ) * Real.cos θ := by
        rw [Real.cos_add, Real.cos_sub]; ring
      have e1 : ((k : ℝ) + 1) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ := by push_cast; ring
      have e2 : ((k : ℝ) + 1) * θ - θ = (k : ℝ) * θ := by ring
      rw [e1, e2] at key
      push_cast at key ⊢
      linear_combination (-2 : ℝ) * key

theorem Row2.cheb_add_inv (t : ℝ) (ht : t ≠ 0) :
    ∀ k : ℕ, Row2.cheb (t + t⁻¹) k = t ^ k + t⁻¹ ^ k
  | 0 => by simp [Row2.cheb]; norm_num
  | 1 => by simp [Row2.cheb]
  | (k + 2) => by
      rw [Row2.cheb, Row2.cheb_add_inv t ht (k + 1), Row2.cheb_add_inv t ht k]
      have h : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
      linear_combination (t ^ k + t⁻¹ ^ k) * h

theorem Row2.cheb_conj {s : ℝ} {p : ℚ} (hs : s ^ 2 = p) (a b : ℚ) :
    ∀ k : ℕ, ∃ A B : ℚ, Row2.cheb ((a : ℝ) + b * s) k = A + B * s ∧
      Row2.cheb ((a : ℝ) - b * s) k = A - B * s
  | 0 => ⟨2, 0, by simp [Row2.cheb], by simp [Row2.cheb]⟩
  | 1 => ⟨a, b, by simp [Row2.cheb], by simp [Row2.cheb]⟩
  | (k + 2) => by
      obtain ⟨A1, B1, h1, h1'⟩ := Row2.cheb_conj hs a b (k + 1)
      obtain ⟨A0, B0, h0, h0'⟩ := Row2.cheb_conj hs a b k
      refine ⟨a * A1 + b * B1 * p - A0, a * B1 + b * A1 - B0, ?_, ?_⟩
      · rw [Row2.cheb, h1, h0]; push_cast; linear_combination ((b : ℝ) * B1) * hs
      · rw [Row2.cheb, h1', h0']; push_cast; linear_combination ((b : ℝ) * B1) * hs

theorem Row2.poly_conj {s : ℝ} {p : ℚ} (hs : s ^ 2 = p) (a b : ℚ) (P : ℤ[X]) :
    ∃ A B : ℚ, P.eval₂ (algebraMap ℤ ℝ) ((a : ℝ) + b * s) = A + B * s ∧
      P.eval₂ (algebraMap ℤ ℝ) ((a : ℝ) - b * s) = A - B * s := by
  induction P using Polynomial.induction_on with
  | C c => exact ⟨c, 0, by rw [Polynomial.eval₂_C]; simp, by rw [Polynomial.eval₂_C]; simp⟩
  | add P Q hP hQ =>
    obtain ⟨A1, B1, h1, h1'⟩ := hP
    obtain ⟨A2, B2, h2, h2'⟩ := hQ
    refine ⟨A1 + A2, B1 + B2, ?_, ?_⟩
    · rw [Polynomial.eval₂_add, h1, h2]; push_cast; ring
    · rw [Polynomial.eval₂_add, h1', h2']; push_cast; ring
  | monomial n c h =>
    obtain ⟨A, B, h1, h1'⟩ := h
    have hstep : ∀ z : ℝ, (C c * X ^ (n + 1)).eval₂ (algebraMap ℤ ℝ) z
        = (C c * X ^ n).eval₂ (algebraMap ℤ ℝ) z * z := by
      intro z; simp [Polynomial.eval₂_mul, pow_succ, mul_assoc]
    refine ⟨A * a + B * b * p, A * b + B * a, ?_, ?_⟩
    · rw [hstep, h1]; push_cast; linear_combination ((B : ℝ) * b) * hs
    · rw [hstep, h1']; push_cast; linear_combination ((B : ℝ) * b) * hs

theorem Row2.exists_add_inv {y : ℝ} (hy : 2 < |y|) : ∃ t : ℝ, t ≠ 0 ∧ 1 < |t| ∧ t + t⁻¹ = y := by
  have hd : 0 ≤ y ^ 2 - 4 := by
    have : 4 < y ^ 2 := by
      have h2 : (2 : ℝ) ^ 2 < |y| ^ 2 := by
        exact pow_lt_pow_left₀ hy (by norm_num) two_ne_zero
      rw [sq_abs] at h2; linarith
    linarith
  set r := √(y ^ 2 - 4) with hr
  have hr2 : r * r = y ^ 2 - 4 := Real.mul_self_sqrt hd
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rcases lt_abs.mp hy with h | h
  · 
    refine ⟨(y + r) / 2, by positivity, ?_, ?_⟩
    · rw [abs_of_pos (by positivity)]; linarith
    · have hinv : ((y + r) / 2)⁻¹ = (y - r) / 2 :=
        inv_eq_of_mul_eq_one_right (by linear_combination (-1 / 4 : ℝ) * hr2)
      rw [hinv]; ring
  · 
    have hneg : (y - r) / 2 < -1 := by linarith
    refine ⟨(y - r) / 2, by linarith, ?_, ?_⟩
    · rw [abs_of_neg (by linarith)]; linarith
    · have hne : (y - r) / 2 ≠ 0 := by linarith
      have hinv : ((y - r) / 2)⁻¹ = (y + r) / 2 :=
        inv_eq_of_mul_eq_one_right (by linear_combination (-1 / 4 : ℝ) * hr2)
      rw [hinv]; ring

theorem Row2.abs_le_two_of_cheb {y : ℝ} {n : ℕ} (hn : 0 < n) (h : Row2.cheb y n = 2) : |y| ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨t, ht0, ht1, rfl⟩ := Row2.exists_add_inv hc
  rw [Row2.cheb_add_inv t ht0 n, inv_pow] at h
  have hw0 : t ^ n ≠ 0 := pow_ne_zero n ht0
  have hw : t ^ n = 1 := by
    have h2 : (t ^ n - 1) ^ 2 = 0 := by
      have e : t ^ n * (t ^ n)⁻¹ = 1 := mul_inv_cancel₀ hw0
      linear_combination (t ^ n) * h - e
    have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h2
    linarith
  have habs : |t| ^ n = 1 := by rw [← abs_pow, hw, abs_one]
  have := one_lt_pow₀ ht1 hn.ne'
  linarith

theorem Row2.isIntegral_intCast (k : ℤ) : IsIntegral ℤ ((k : ℤ) : ℝ) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℝ k))

theorem Row2.lemmaQ {p : ℕ} (hp : p.Prime) (hp4 : (HMod.hMod (p) (4)) = 3) (hp7 : 7 ≤ p) {s : ℝ}
    (hs : s ^ 2 = p) {θ : ℝ} (hθ : ∃ r : ℚ, θ = r * π) (hθ0 : 0 < θ) (hθπ : θ < π)
    (hc : Row2.QMu s (Real.cos θ)) :
    θ = π / 3 ∨ θ = π / 2 ∨ θ = π * (2 / 3) := by
  obtain ⟨r, hr⟩ := hθ
  obtain ⟨q₁, q₂, hq⟩ := hc
  have hsq : s ^ 2 = ((p : ℚ) : ℝ) := by rw [hs]; push_cast; ring
  
  have hirr : ∀ q : ℚ, s ≠ q := by
    intro q hsq'
    have habs : √(p : ℝ) = |(q : ℝ)| := by
      rw [← hsq', ← hs, Real.sqrt_sq_eq_abs]
    exact hp.irrational_sqrt ⟨|q|, by rw [habs]; push_cast; rfl⟩
  
  set a : ℚ := 2 * q₁ with ha
  set b : ℚ := 2 * q₂ with hb
  set x : ℝ := 2 * Real.cos θ with hx
  have hxab : x = (a : ℝ) + b * s := by rw [hx, hq, ha, hb]; push_cast; ring
  set x' : ℝ := (a : ℝ) - b * s with hx'
  
  have hxint : IsIntegral ℤ x := by
    rw [hx, hr]; exact Real.isIntegral_two_mul_cos_rat_mul_pi r
  have hx'int : IsIntegral ℤ x' := by
    obtain ⟨P, hPm, hP⟩ := hxint
    obtain ⟨A, B, h1, h2⟩ := Row2.poly_conj hsq a b P
    rw [hxab, h1] at hP
    have hB : B = 0 := by
      by_contra hB0
      apply hirr (-A / B)
      have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB0
      push_cast; field_simp; linarith
    have hA : (A : ℝ) = 0 := by rw [hB] at hP; simpa using hP
    exact ⟨P, hPm, by rw [hx', h2, hA, hB]; simp⟩
  
  have hxle : |x| ≤ 2 := by
    rw [hx, abs_mul, abs_two]
    have := Real.abs_cos_le_one θ
    linarith
  set n : ℕ := 2 * r.den with hn
  have hnpos : 0 < n := by positivity
  have hchebx : Row2.cheb x n = 2 := by
    rw [hx, Row2.cheb_cos θ n, hr]
    have : ((n : ℕ) : ℝ) * ((r : ℝ) * π) = (r.num : ℝ) * (2 * π) := by
      rw [hn]; push_cast
      have hd : (r : ℝ) * r.den = r.num := by exact_mod_cast Rat.mul_den_eq_num r
      linear_combination (2 * π) * hd
    rw [this, Real.cos_int_mul_two_pi]; ring
  have hx'le : |x'| ≤ 2 := by
    obtain ⟨A, B, h1, h2⟩ := Row2.cheb_conj hsq a b n
    rw [← hxab, hchebx] at h1
    have hB : B = 0 := by
      by_contra hB0
      apply hirr ((2 - A) / B)
      have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB0
      push_cast; field_simp; linarith
    have hA : (A : ℝ) = 2 := by rw [hB] at h1; simpa using h1.symm
    refine Row2.abs_le_two_of_cheb hnpos ?_
    rw [hx', h2, hA, hB]; simp
  
  obtain ⟨U, hU⟩ := (hxint.add hx'int).exists_int_iff_exists_rat.mp
    ⟨2 * a, by rw [hxab, hx']; push_cast; ring⟩
  obtain ⟨W, hW⟩ := (hxint.mul hx'int).exists_int_iff_exists_rat.mp
    ⟨a * a - b * b * p, by rw [hxab, hx']; push_cast; rw [← hs]; ring⟩
  
  have hVZ : ((p : ℝ)) * ((2 * b : ℚ) : ℝ) ^ 2 = ((U ^ 2 - 4 * W : ℤ) : ℝ) := by
    have e1 : (U : ℝ) = 2 * a := by rw [hU, hxab, hx']; ring
    have e2 : (W : ℝ) = a * a - b * b * p := by
      rw [hW, hxab, hx', ← hs]; ring
    push_cast; rw [e1, e2]; ring
  
  have hpVint : IsIntegral ℤ (((p * (2 * b) : ℚ)) : ℝ) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    have : (((p * (2 * b) : ℚ)) : ℝ) ^ 2 = (((p : ℤ) * (U ^ 2 - 4 * W) : ℤ) : ℝ) := by
      push_cast at hVZ ⊢; rw [← hVZ]; ring
    rw [this]; exact Row2.isIntegral_intCast _
  obtain ⟨m, hm⟩ := hpVint.exists_int_iff_exists_rat.mp ⟨_, rfl⟩
  
  have hm2 : m ^ 2 = (p : ℤ) * (U ^ 2 - 4 * W) := by
    have : ((m ^ 2 : ℤ) : ℝ) = (((p : ℤ) * (U ^ 2 - 4 * W) : ℤ) : ℝ) := by
      push_cast at hVZ hm ⊢; rw [hm, ← hVZ]; ring
    exact_mod_cast this
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨m', hm'⟩ : (p : ℤ) ∣ m := hpZ.dvd_of_dvd_pow (n := 2) ⟨_, hm2⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hZ : U ^ 2 - 4 * W = (p : ℤ) * m' ^ 2 := by
    rw [hm'] at hm2
    have : (p : ℤ) * ((p : ℤ) * m' ^ 2) = (p : ℤ) * (U ^ 2 - 4 * W) := by rw [← hm2]; ring
    exact (mul_left_cancel₀ hp0 this).symm
  
  have hVm : ((2 * b : ℚ) : ℝ) = m' := by
    have hp0' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have : (p : ℝ) * ((2 * b : ℚ) : ℝ) = (p : ℝ) * m' := by
      have := hm.symm; rw [hm'] at this; push_cast at this ⊢; linarith
    exact mul_left_cancel₀ hp0' this
  
  have hbound : (p : ℝ) * (m' : ℝ) ^ 2 ≤ 16 := by
    have hdiff : x - x' = ((2 * b : ℚ) : ℝ) * s := by rw [hxab, hx']; push_cast; ring
    have h4 : |x - x'| ≤ 4 := by
      calc |x - x'| ≤ |x| + |x'| := abs_sub _ _
        _ ≤ 4 := by linarith
    rw [hdiff, hVm] at h4
    have h16 : ((m' : ℝ) * s) ^ 2 ≤ 16 := by
      have := sq_le_sq' (abs_le.mp h4).1 (abs_le.mp h4).2
      linarith
    rw [mul_pow, hs] at h16; linarith
  have hbound' : (p : ℤ) * m' ^ 2 ≤ 16 := by exact_mod_cast hbound
  have hm'0 : m' = 0 := by
    have hp7' : (7 : ℤ) ≤ p := by exact_mod_cast hp7
    have hsq1 : m' ^ 2 ≤ 2 := by nlinarith [sq_nonneg m']
    have hcases : m' ^ 2 = 0 ∨ m' ^ 2 = 1 := by
      have : m' ^ 2 < 2 ∨ m' ^ 2 = 2 := lt_or_eq_of_le hsq1
      rcases this with h | h
      · have := sq_nonneg m'; omega
      · exfalso
        
        have hm'le : |m'| ≤ 1 := by nlinarith [sq_abs m', abs_nonneg m']
        have : m' ^ 2 ≤ 1 := by nlinarith [sq_abs m', abs_nonneg m']
        omega
    rcases hcases with h | h
    · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
    · exfalso
      rw [h, mul_one] at hZ
      
      obtain ⟨k, hk | hk⟩ := Int.even_or_odd' U
      · have e : (p : ℤ) = 4 * (k ^ 2 - W) := by rw [← hZ, hk]; ring
        generalize k ^ 2 - W = T at e
        omega
      · have e : (p : ℤ) = 4 * (k ^ 2 + k - W) + 1 := by rw [← hZ, hk]; ring
        generalize k ^ 2 + k - W = T at e
        omega
  
  have hb0 : (b : ℝ) = 0 := by
    have := hVm; rw [hm'0] at this; push_cast at this; linarith
  have hcosq : ∃ q : ℚ, Real.cos θ = q := ⟨a / 2, by
    have : x = a := by rw [hxab, hb0]; ring
    rw [hx] at this; push_cast; linarith⟩
  have hmem := niven_angle_eq ⟨r, hr⟩ hcosq ⟨hθ0.le, hθπ.le⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h
  · exact absurd h hθ0.ne'
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd h hθπ.ne

end Erdos634.Geometry
end PackMod_27_02

section PackMod_27_03
namespace Erdos634.Row14Bridge

open Erdos634.Geometry Erdos634.Geometry.Dissection

variable {N : ℕ}

theorem row14_corner_2alpha_tile {α β γ : ℝ} (hγ : γ = 2 * α + β)
    (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (p q r s : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi = 2 * α) :
    p = 2 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  rw [hγ, ← hrel] at hsum
  have h' : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * α + β)
      = ((2 - 3 * (s : ℤ) : ℤ) : ℝ) * α + ((-2 * (s : ℤ) : ℤ) : ℝ) * β := by
    push_cast
    linarith [hsum]
  obtain ⟨h1, h2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r _ _ h'
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem row14_corner_alphabeta_tile {α β γ : ℝ} (hγ : γ = 2 * α + β)
    (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (p q r s : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi = α + β) :
    p = 1 ∧ q = 1 ∧ r = 0 ∧ s = 0 := by
  rw [hγ, ← hrel] at hsum
  have h' : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * α + β)
      = ((1 - 3 * (s : ℤ) : ℤ) : ℝ) * α + ((1 - 2 * (s : ℤ) : ℤ) : ℝ) * β := by
    push_cast
    linarith [hsum]
  obtain ⟨h1, h2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r _ _ h'
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem row14_corner_2alpha_counts {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (k : Fin 3)
    (hvals : ∀ i, (D.tile i).localAngle (D.target.pts k)
      ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ))
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = 2 * α) :
    ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card = 2 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card = 0 := by
  have h := Erdos634.TilePlacement.corner_multiplicities D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
    hγπ hγ0 hπ0 k hvals
  rw [hcorner] at h
  exact row14_corner_2alpha_tile hγdef hrel hirr _ _ _ _ h

theorem row14_corner_alphabeta_counts {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (k : Fin 3)
    (hvals : ∀ i, (D.tile i).localAngle (D.target.pts k)
      ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ))
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = α + β) :
    ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card = 0 := by
  have h := Erdos634.TilePlacement.corner_multiplicities D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
    hγπ hγ0 hπ0 k hvals
  rw [hcorner] at h
  exact row14_corner_alphabeta_tile hγdef hrel hirr _ _ _ _ h

theorem congruentDissection_row14_2alpha_counts (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = 2 * α) :
    ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card = 2 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card = 0 :=
  row14_corner_2alpha_counts D.toDissection α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0
    hγdef hrel hirr k
    (fun i => congruentDissection_localAngle_mem D α β γ hα' hβ' hγ' k i) hcorner

theorem congruentDissection_row14_alphabeta_counts (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = α + β) :
    ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card = 0 :=
  row14_corner_alphabeta_counts D.toDissection α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0
    hγdef hrel hirr k
    (fun i => congruentDissection_localAngle_mem D α β γ hα' hβ' hγ' k i) hcorner

end Erdos634.Row14Bridge
end PackMod_27_03

section PackMod_27_04
open Erdos634.Geometry Erdos634.SideWall Erdos634.Geometry.Dissection

theorem hthird_general {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (hne : g.linear ≠ 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) :
    ∀ p ∈ Erdos634.BaseChain.wallList D g c, g ((D.tile p.1).pts (p.2 + 2)) < c := by
  rintro ⟨i, k⟩ hp
  rw [Erdos634.BaseChain.mem_wallList] at hp
  obtain ⟨h0, h1⟩ := hp
  set T := D.tile i with hTdef
  simp only at h0 h1 ⊢
  have hle : g (T.pts (k + 2)) ≤ c := by
    apply hwall
    exact tile_subset_target D i (subset_convexHull ℝ _ (Set.mem_range_self (k+2)))
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    apply hne
    have hv1 : g.linear (T.pts (k+1) -ᵥ T.pts k) = 0 := by
      rw [AffineMap.linearMap_vsub]
      show g (T.pts (k+1)) - g (T.pts k) = 0
      rw [h0, h1]; ring
    have hv2 : g.linear (T.pts (k+2) -ᵥ T.pts k) = 0 := by
      rw [AffineMap.linearMap_vsub]
      show g (T.pts (k+2)) - g (T.pts k) = 0
      rw [h0, heq]; ring
    apply (T.basis.basisOf k).ext
    intro j
    rw [AffineBasis.basisOf_apply]
    have hbT : ∀ m : Fin 3, (T.basis : Fin 3 → Plane) m = T.pts m := fun m => rfl
    rcases j with ⟨j, hj⟩
    fin_cases k <;> fin_cases j <;> simp_all [hbT]

theorem wallFun_linear_ne_zero (T : Tri) (k : Fin 3) : (wallFun T k).linear ≠ 0 := by
  intro hz
  have h1 : (wallFun T k).linear (T.pts (k+2) -ᵥ T.pts k) = 0 := by rw [hz]; rfl
  rw [AffineMap.linearMap_vsub] at h1
  have hk : wallFun T k (T.pts k) = 0 :=
    wallFun_eq_zero T k (left_mem_segment ℝ (T.pts k) (T.pts (k+1)))
  have hk2 : wallFun T k (T.pts (k+2)) ≠ 0 := by
    show -(T.basis.coord (k+2)) (T.pts (k+2)) ≠ 0
    have hbT : (T.basis : Fin 3 → Plane) (k+2) = T.pts (k+2) := rfl
    rw [← hbT, AffineBasis.coord_apply_eq]
    norm_num
  rw [hk] at h1
  simp only [vsub_eq_sub, sub_zero] at h1
  exact hk2 h1
end PackMod_27_04

