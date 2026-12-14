import Conjectures.Goldbach.Ogp07CancellationBoth.PelusePETLinear
import Conjectures.Goldbach.Ogp07CancellationFull.VPPET

/- Adapted from meredith2328, 599c62b32, PelusePETAnalytic.lean.
   A common multiple replaces the common leading coefficient. -/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse.Varied

/-! ## Section 5: 1-Step PET Reduction (`vdc_poly_step`) and Full `PetPath` Fold (`peluse_pet_box`) -/

/-- The `z`-averaged polynomial correlation sum for a family `Q : Fin s → ZPoly d r` at parameter `h`. -/
noncomputable def polyAvg {d r s : ℕ} (M : ℕ) (Q : Fin s → ZPoly d r) (h : Fin r → ℤ)
    (g_base : ℤ → ℂ) (g : Fin s → ℤ → ℂ) : ℂ :=
  ∑' x : ℤ, g_base x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M,
    ∏ j : Fin s, g j (x + evalZ (Q j) z h))

private lemma vdcStepList_length_pos {d r s : ℕ} (hs : 1 ≤ s) (Q : Fin s → ZPoly d r) (m : Fin s) :
    1 ≤ (vdcStepList hs Q m).length := by
  simp [vdcStepList]

/-- 1-Step analytic PET reduction corresponding to `PetPath.step`:
    maps `Q : Fin s → ZPoly d r` to `Q' = (vdcStepList hD.hs Q m).get` with `g' 0` a PURE translate of `g 0`! -/
lemma vdc_poly_step {d r s N M H : ℕ} {c_top : ℤ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hH : 1 ≤ H) (hHM : H ≤ M)
    {Q : Fin s → ZPoly d r} (hD : DescendsFrom d c_top Q)
    (hdeg2 : 2 ≤ degZ (Q ⟨0, hD.hs⟩)) (m : Fin s) (h : Fin r → ℤ)
    {g_base : ℤ → ℂ} (hgb : SuppBounded N g_base)
    {g : Fin s → ℤ → ℂ} (hg : ∀ j : Fin s, SuppBounded N (g j)) :
    ∃ (g_base' : ℤ → ℤ → ℂ) (g' : ℤ → Fin (vdcStepList hD.hs Q m).length → ℤ → ℂ),
      (∀ a : ℤ, SuppBounded N (g_base' a)) ∧
      (∀ a : ℤ, ∀ i : Fin (vdcStepList hD.hs Q m).length, SuppBounded N (g' a i)) ∧
      (∀ a : ℤ, g' a ⟨0, vdcStepList_length_pos hD.hs Q m⟩ = fun x => g ⟨0, hD.hs⟩ (x + evalZ (Q ⟨0, hD.hs⟩) a h)) ∧
      ((N : ℝ)⁻¹ * ‖polyAvg M Q h g_base g‖) ^ 2 ≤
        2 * (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
          (N : ℝ)⁻¹ * ‖polyAvg M (fun i => (vdcStepList hD.hs Q m).get i)
            (Fin.snoc (α := fun _ => ℤ) h (h₁ - h₂))
            (g_base' (h₁ - h₂)) (g' (h₁ - h₂))‖) +
        2 * ((H : ℝ) / (M : ℝ)) := by
  let L := vdcStepList hD.hs Q m
  let Q' : Fin L.length → ZPoly d (r + 1) := fun i => L.get i
  have hs' : 1 ≤ L.length := vdcStepList_length_pos hD.hs Q m
  let q0 : ZPoly d (r + 1) := sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)
  have hQ'0 : Q' ⟨0, hs'⟩ = q0 := rfl
  have hnodup : L.Nodup := vdcStepList_nodup hD.hs Q m
  have hQ'_inj : Function.Injective Q' := by
    intro i₁ i₂ heq
    exact (List.Nodup.get_inj_iff hnodup).mp heq
  have hdist := sigmaZ_head_distinct hD hdeg2 m
  -- Build `g_base' a` and `g' a i` by grouping factors with identical polynomials in `L`!
  let g_base' : ℤ → ℤ → ℂ := fun a x =>
    star (g m x) *
      ∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = 0),
        g j (x + evalZ (Q j) a h)
  let g' : ℤ → Fin L.length → ℤ → ℂ := fun a i x =>
    if i.val = 0 then g ⟨0, hD.hs⟩ (x + evalZ (Q ⟨0, hD.hs⟩) a h)
    else
      (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = Q' i),
        g j (x + evalZ (Q j) a h)) *
      (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => embedZ (Q j) - embedZ (Q m) = Q' i),
        star (g j x))
  refine ⟨g_base', g', ?_, ?_, ?_, ?_⟩
  · -- `SuppBounded N (g_base' a)`
    intro a
    refine suppBounded_mul (suppBounded_star (hg m)) fun x => ?_
    exact norm_finset_prod_le_one _ _ fun j _ => (hg j).1 _
  · -- `SuppBounded N (g' a i)`
    intro a i
    by_cases hi0 : i.val = 0
    · have heq : g' a i = fun x => g ⟨0, hD.hs⟩ (x + evalZ (Q ⟨0, hD.hs⟩) a h) := by
        ext x; simp [g', hi0]
      rw [heq]; exact suppBounded_shift _ (hg ⟨0, hD.hs⟩)
    · have heq : g' a i = fun x =>
          (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = Q' i),
            g j (x + evalZ (Q j) a h)) *
          (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => embedZ (Q j) - embedZ (Q m) = Q' i),
            star (g j x)) := by
        ext x; simp [g', hi0]
      rw [heq]
      -- Since `Q' i ∈ L` and `i.val ≠ 0`, `Q' i` comes from either `sigmaZ (Q j) - embedZ (Q m)` or `embedZ (Q j) - embedZ (Q m)`!
      have hmem : Q' i ∈ L := List.get_mem L i
      have hne0 : Q' i ≠ q0 := fun h0 => hi0 (congrArg Fin.val (hQ'_inj (h0.trans hQ'0.symm)))
      dsimp only [L, vdcStepList] at hmem
      rw [List.mem_cons] at hmem
      have htail := hmem.resolve_left hne0
      rw [List.mem_dedup, List.mem_filter, List.mem_append, List.mem_map, List.mem_map] at htail
      rcases htail.1 with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
      · refine suppBounded_mul ?_ (fun x => norm_finset_prod_le_one _ _ fun k _ => by rw [norm_star]; exact (hg k).1 _)
        refine suppBounded_finset_prod _ _ (fun k _ x => (hg k).1 _) ?_
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, suppBounded_shift _ (hg j)⟩
      · have hcomm : (fun x : ℤ =>
            (∏ k ∈ (Finset.univ : Finset (Fin s)).filter (fun k => sigmaZ (Q k) - embedZ (Q m) = Q' i),
              g k (x + evalZ (Q k) a h)) *
            (∏ k ∈ (Finset.univ : Finset (Fin s)).filter (fun k => embedZ (Q k) - embedZ (Q m) = Q' i),
              star (g k x))) =
          (fun x : ℤ =>
            (∏ k ∈ (Finset.univ : Finset (Fin s)).filter (fun k => embedZ (Q k) - embedZ (Q m) = Q' i),
              star (g k x)) *
            (∏ k ∈ (Finset.univ : Finset (Fin s)).filter (fun k => sigmaZ (Q k) - embedZ (Q m) = Q' i),
              g k (x + evalZ (Q k) a h))) := by ext x; ring
        rw [hcomm]
        refine suppBounded_mul ?_ (fun x => norm_finset_prod_le_one _ _ fun k _ => (hg k).1 _)
        refine suppBounded_finset_prod _ _ (fun k _ x => by rw [norm_star]; exact (hg k).1 _) ?_
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, suppBounded_star (hg j)⟩
  · -- `g' a ⟨0, hs'⟩` is pure translate of `g 0`
    intro a; ext x; simp [g']
  · -- Analytic inequality via `vdc_sum_step_fwd`!
    have hF : ∀ z : ℤ, SuppBounded N (fun x => ∏ j : Fin s, g j (x + evalZ (Q j) z h)) := fun z =>
      suppBounded_finset_prod Finset.univ (fun j x => g j (x + evalZ (Q j) z h))
        (fun j _ x => (hg j).1 _) ⟨⟨0, hD.hs⟩, Finset.mem_univ _, suppBounded_shift _ (hg ⟨0, hD.hs⟩)⟩
    have hv := vdc_sum_step_fwd hN hM hH hHM hgb hF
    -- Show exact algebraic equality after shifting `x ↦ x - evalZ (Q m) z h`!
    have hmatch : ∀ a : ℤ,
        ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M,
          ∑' x : ℤ, (∏ j : Fin s, g j (x + evalZ (Q j) (z + a) h)) *
            star (∏ j : Fin s, g j (x + evalZ (Q j) z h))) =
        polyAvg M Q' (Fin.snoc (α := fun _ => ℤ) h a) (g_base' a) (g' a) := by
      intro a
      let ha : Fin (r + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) h a
      have hinner : ∀ z : ℤ,
          (∑' x : ℤ, (∏ j : Fin s, g j (x + evalZ (Q j) (z + a) h)) *
            star (∏ j : Fin s, g j (x + evalZ (Q j) z h))) =
          ∑' x : ℤ, g_base' a x * ∏ i : Fin L.length, g' a i (x + evalZ (Q' i) z ha) := by
        intro z
        have hpt : ∀ x : ℤ,
            (∏ j : Fin s, g j (x + evalZ (Q j) (z + a) h)) *
              star (∏ j : Fin s, g j (x + evalZ (Q j) z h)) =
            g_base' a (x + evalZ (Q m) z h) *
              ∏ i : Fin L.length, g' a i ((x + evalZ (Q m) z h) + evalZ (Q' i) z ha) := by
          intro x
          let y : ℤ := x + evalZ (Q m) z h
          have heval_sig : ∀ j : Fin s,
              x + evalZ (Q j) (z + a) h =
              y + evalZ (sigmaZ (Q j) - embedZ (Q m)) z ha + evalZ (Q j) a h := by
            intro j
            have h1 := evalZ_sigma (Q j) z h a
            have h2 := evalZ_embed (Q m) z h a
            have h3 : evalZ (sigmaZ (Q j) - embedZ (Q m)) z ha =
                evalZ (sigmaZ (Q j)) z ha - evalZ (embedZ (Q m)) z ha := by
              unfold evalZ evalMPoly
              simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
            dsimp only [y, ha] at h3 ⊢
            linarith
          have heval_emb : ∀ j : Fin s,
              x + evalZ (Q j) z h = y + evalZ (embedZ (Q j) - embedZ (Q m)) z ha := by
            intro j
            have h1 := evalZ_embed (Q j) z h a
            have h2 := evalZ_embed (Q m) z h a
            have h3 : evalZ (embedZ (Q j) - embedZ (Q m)) z ha =
                evalZ (embedZ (Q j)) z ha - evalZ (embedZ (Q m)) z ha := by
              unfold evalZ evalMPoly
              simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
            dsimp only [y, ha] at h3 ⊢
            linarith
          -- Partition `j : Fin s` for the shifted product by `p = sigmaZ (Q j) - embedZ (Q m)` (`0` vs `Q' i`)!
          have hprod_sig :
              ∏ j : Fin s, g j (x + evalZ (Q j) (z + a) h) =
              (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = 0),
                g j (y + evalZ (Q j) a h)) *
              g ⟨0, hD.hs⟩ (y + evalZ (Q' ⟨0, hs'⟩) z ha + evalZ (Q ⟨0, hD.hs⟩) a h) *
              ∏ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0),
                ∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = Q' i),
                  g j (y + evalZ (Q' i) z ha + evalZ (Q j) a h) := by
            have hsplit0 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin s))
              (fun j => sigmaZ (Q j) - embedZ (Q m) = 0)
              (fun j => g j (x + evalZ (Q j) (z + a) h))).symm
            rw [hsplit0]
            have hpart0 :
                ∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = 0),
                  g j (x + evalZ (Q j) (z + a) h) =
                ∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = 0),
                  g j (y + evalZ (Q j) a h) := by
              refine Finset.prod_congr rfl fun j hj => ?_
              have h0 : sigmaZ (Q j) - embedZ (Q m) = 0 := (Finset.mem_filter.mp hj).2
              rw [heval_sig j, h0]
              have hev0 : evalZ (0 : ZPoly d (r + 1)) z ha = 0 := by simp [evalZ, evalMPoly]
              rw [hev0, add_zero]
            rw [hpart0, mul_assoc]
            congr 1
            -- For `j` with `sigmaZ (Q j) - embedZ (Q m) ≠ 0`, map `j` into `Fin L.length` via `Q'`!
            have hmaps_sig : ∀ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => ¬ (sigmaZ (Q j) - embedZ (Q m) = 0)),
                ∃ i : Fin L.length, Q' i = sigmaZ (Q j) - embedZ (Q m) := by
              intro j hj
              have hne0 : sigmaZ (Q j) - embedZ (Q m) ≠ 0 := (Finset.mem_filter.mp hj).2
              have hmemL : sigmaZ (Q j) - embedZ (Q m) ∈ L := by
                dsimp only [L, vdcStepList]
                rw [List.mem_cons]
                by_cases hq : sigmaZ (Q j) - embedZ (Q m) = q0
                · exact Or.inl hq
                · refine Or.inr ?_
                  rw [List.mem_dedup, List.mem_filter]
                  refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩),
                    decide_eq_true ⟨hne0, hq⟩⟩
              obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmemL
              exact ⟨i, hi⟩
            choose idx_sig hidx_sig using hmaps_sig
            let S_nz := (Finset.univ : Finset (Fin s)).filter (fun j => ¬ (sigmaZ (Q j) - embedZ (Q m) = 0))
            have h0_mem : ⟨0, hD.hs⟩ ∈ S_nz := by
              simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and]
              intro h0
              have hdeg1 : degZ (sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m)) = 0 := by
                rw [h0]; exact (degZ_eq_zero_iff 0).mpr rfl
              have hlt : degZ (Q m) ≤ degZ (Q ⟨0, hD.hs⟩) := hD.max_deg m
              by_cases hm0 : m = ⟨0, hD.hs⟩
              · subst hm0
                have := (degZ_leadZ_sigmaZ_sub_embedZ hdeg2).1
                omega
              · have hne_q0 : sigmaZ (Q ⟨0, hD.hs⟩) - embedZ (Q m) ≠ 0 := fun hz =>
                  hdist.2 m ((sub_self (embedZ (Q m))).trans hz.symm)
                exact hne_q0 h0
            rw [← Finset.mul_prod_erase _ _ h0_mem]
            congr 1
            · rw [heval_sig ⟨0, hD.hs⟩, hQ'0]
            · -- Group `S_nz.erase 0` by `i ∈ filter (i.val ≠ 0)`!
              have hfib_map : ∀ j ∈ S_nz.erase ⟨0, hD.hs⟩,
                  ∃ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0),
                    sigmaZ (Q j) - embedZ (Q m) = Q' i := by
                intro j hj
                have hj_mem : j ∈ S_nz := (Finset.mem_erase.mp hj).2
                have hj_ne0 : j ≠ ⟨0, hD.hs⟩ := (Finset.mem_erase.mp hj).1
                refine ⟨idx_sig j hj_mem, ?_, (hidx_sig j hj_mem).symm⟩
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, fun hi0 => ?_⟩
                have hi_eq : idx_sig j hj_mem = ⟨0, hs'⟩ := Fin.ext hi0
                have hq_eq : sigmaZ (Q j) - embedZ (Q m) = q0 := by
                  rw [← hidx_sig j hj_mem, hi_eq, hQ'0]
                exact hdist.1 j hj_ne0 hq_eq
              let f_idx : Fin s → Fin L.length := fun j =>
                if hj : j ∈ S_nz then idx_sig j hj else ⟨0, hs'⟩
              have hf_maps : ∀ j ∈ S_nz.erase ⟨0, hD.hs⟩,
                  f_idx j ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0) := by
                intro j hj
                have hj_mem : j ∈ S_nz := (Finset.mem_erase.mp hj).2
                have hj_ne0 : j ≠ ⟨0, hD.hs⟩ := (Finset.mem_erase.mp hj).1
                simp only [f_idx, eq_true hj_mem, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
                intro hi0
                have hi_eq : idx_sig j hj_mem = ⟨0, hs'⟩ := Fin.ext hi0
                have hq_eq : sigmaZ (Q j) - embedZ (Q m) = q0 := by
                  rw [← hidx_sig j hj_mem, hi_eq, hQ'0]
                exact hdist.1 j hj_ne0 hq_eq
              rw [← Finset.prod_fiberwise_of_maps_to (g := f_idx) hf_maps]
              refine Finset.prod_congr rfl fun i hi => ?_
              have hi_ne0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
              have hQi_ne0 : Q' i ≠ 0 := by
                have hmemL : Q' i ∈ L := List.get_mem L i
                have hne_q0 : Q' i ≠ q0 := fun h0 => hi_ne0 (congrArg Fin.val (hQ'_inj (h0.trans hQ'0.symm)))
                dsimp only [L, vdcStepList] at hmemL
                rw [List.mem_cons] at hmemL
                have ht := hmemL.resolve_left hne_q0
                rw [List.mem_dedup, List.mem_filter] at ht
                exact (of_decide_eq_true ht.2).1
              have hfilt_eq :
                  (S_nz.erase ⟨0, hD.hs⟩).filter (fun j => f_idx j = i) =
                  (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = Q' i) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨⟨_, hj_mem⟩, hf_eq⟩
                  simp only [f_idx, eq_true hj_mem, ↓reduceDIte] at hf_eq
                  rw [← hf_eq, hidx_sig j hj_mem]
                · intro heq
                  have hj_mem : j ∈ S_nz := by
                    simp only [S_nz, Finset.mem_filter, Finset.mem_univ, true_and]
                    rw [heq]; exact hQi_ne0
                  have hj_ne0 : j ≠ ⟨0, hD.hs⟩ := by
                    intro h0; subst h0
                    exact hi_ne0 (congrArg Fin.val (hQ'_inj (heq.symm.trans hQ'0.symm)))
                  refine ⟨⟨hj_ne0, hj_mem⟩, ?_⟩
                  simp only [f_idx, eq_true hj_mem, ↓reduceDIte]
                  exact hQ'_inj ((hidx_sig j hj_mem).trans heq)
              rw [hfilt_eq]
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [heval_sig j, (Finset.mem_filter.mp hj).2]
          -- Partition `j : Fin s` for the unshifted product (`j = m` vs `i ≠ 0`)!
          have hprod_emb :
              star (∏ j : Fin s, g j (x + evalZ (Q j) z h)) =
              star (g m y) *
              ∏ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0),
                ∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => embedZ (Q j) - embedZ (Q m) = Q' i),
                  star (g j (y + evalZ (Q' i) z ha)) := by
            rw [star_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
            congr 1
            · have hmaps_emb : ∀ j ∈ Finset.univ.erase m,
                  ∃ i : Fin L.length, Q' i = embedZ (Q j) - embedZ (Q m) := by
                intro j hj
                have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
                have hne0 : embedZ (Q j) - embedZ (Q m) ≠ 0 :=
                  sub_ne_zero.mpr fun heq => hjm (hD.injective (embedZ_injective heq))
                have hneq0 : embedZ (Q j) - embedZ (Q m) ≠ q0 := hdist.2 j
                have hmemL : embedZ (Q j) - embedZ (Q m) ∈ L := by
                  dsimp only [L, vdcStepList]
                  rw [List.mem_cons]
                  refine Or.inr ?_
                  rw [List.mem_dedup, List.mem_filter]
                  exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩),
                    decide_eq_true ⟨hne0, hneq0⟩⟩
                obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmemL
                exact ⟨i, hi⟩
              choose idx_emb hidx_emb using hmaps_emb
              let f_emb : Fin s → Fin L.length := fun j =>
                if hj : j ∈ Finset.univ.erase m then idx_emb j hj else ⟨0, hs'⟩
              have hf_maps : ∀ j ∈ Finset.univ.erase m,
                  f_emb j ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0) := by
                intro j hj
                simp only [f_emb, eq_true hj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
                intro hi0
                have hi_eq : idx_emb j hj = ⟨0, hs'⟩ := Fin.ext hi0
                have hq_eq : embedZ (Q j) - embedZ (Q m) = q0 := by
                  rw [← hidx_emb j hj, hi_eq, hQ'0]
                exact hdist.2 j hq_eq
              rw [← Finset.prod_fiberwise_of_maps_to (g := f_emb) hf_maps]
              refine Finset.prod_congr rfl fun i hi => ?_
              have hi_ne0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
              have hQi_ne0 : Q' i ≠ 0 := by
                have hmemL : Q' i ∈ L := List.get_mem L i
                have hne_q0 : Q' i ≠ q0 := fun h0 => hi_ne0 (congrArg Fin.val (hQ'_inj (h0.trans hQ'0.symm)))
                dsimp only [L, vdcStepList] at hmemL
                rw [List.mem_cons] at hmemL
                have ht := hmemL.resolve_left hne_q0
                rw [List.mem_dedup, List.mem_filter] at ht
                exact (of_decide_eq_true ht.2).1
              have hfilt_eq :
                  (Finset.univ.erase m).filter (fun j => f_emb j = i) =
                  (Finset.univ : Finset (Fin s)).filter (fun j => embedZ (Q j) - embedZ (Q m) = Q' i) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
                constructor
                · rintro ⟨hjm, hf_eq⟩
                  have hj_mem : j ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ _⟩
                  simp only [f_emb, eq_true hj_mem, ↓reduceDIte] at hf_eq
                  rw [← hf_eq, hidx_emb j hj_mem]
                · intro heq
                  have hjm : j ≠ m := fun h => hQi_ne0 (by rw [← heq, h, sub_self])
                  have hj_mem : j ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hjm, Finset.mem_univ _⟩
                  refine ⟨hjm, ?_⟩
                  simp only [f_emb, eq_true hj_mem, ↓reduceDIte]
                  exact hQ'_inj ((hidx_emb j hj_mem).trans heq)
              rw [hfilt_eq]
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [heval_emb j, (Finset.mem_filter.mp hj).2]
          -- Combine `hprod_sig` and `hprod_emb` into `g_base' a y * ∏ i, g' a i (y + evalZ (Q' i) z ha)`!
          rw [hprod_sig, hprod_emb]
          have hsplit_L :
              ∏ i : Fin L.length, g' a i (y + evalZ (Q' i) z ha) =
              g ⟨0, hD.hs⟩ (y + evalZ (Q' ⟨0, hs'⟩) z ha + evalZ (Q ⟨0, hD.hs⟩) a h) *
              ∏ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0),
                ((∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => sigmaZ (Q j) - embedZ (Q m) = Q' i),
                    g j (y + evalZ (Q' i) z ha + evalZ (Q j) a h)) *
                 (∏ j ∈ (Finset.univ : Finset (Fin s)).filter (fun j => embedZ (Q j) - embedZ (Q m) = Q' i),
                    star (g j (y + evalZ (Q' i) z ha)))) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hs'⟩ : Fin L.length))]
            have herase : (Finset.univ : Finset (Fin L.length)).erase ⟨0, hs'⟩ =
                (Finset.univ : Finset (Fin L.length)).filter (fun i => i.val ≠ 0) := by
              ext i; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
              exact not_congr Fin.ext_iff
            rw [herase]
            refine congrArg (g ⟨0, hD.hs⟩ (y + evalZ (Q' ⟨0, hs'⟩) z ha + evalZ (Q ⟨0, hD.hs⟩) a h) * ·) ?_
            refine Finset.prod_congr rfl fun i hi => ?_
            have hi0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
            simp [g', hi0]
          rw [hsplit_L, Finset.prod_mul_distrib]
          dsimp only [g_base']
          ring
        simp_rw [hpt]
        exact Equiv.tsum_eq (Equiv.addRight (evalZ (Q m) z h))
          (fun y => g_base' a y * ∏ i : Fin L.length, g' a i (y + evalZ (Q' i) z ha))
      simp_rw [hinner]
      -- Swap `∑ z ∈ Icc 1 M` and `∑' x` using finite support of `g_base' a`!
      have hgb' : SuppBounded N (g_base' a) :=
        suppBounded_mul (suppBounded_star (hg m)) fun x =>
          norm_finset_prod_le_one _ _ fun j _ => (hg j).1 _
      rcases hgb' with ⟨_, B, _, hBsupp⟩
      unfold polyAvg
      rw [tsum_eq_sum (s := B) fun x hx => by rw [hBsupp x hx, zero_mul]]
      have hlhs : ∀ z ∈ Finset.Icc (1 : ℤ) M,
          (∑' x : ℤ, g_base' a x * ∏ i : Fin L.length, g' a i (x + evalZ (Q' i) z ha)) =
          ∑ x ∈ B, g_base' a x * ∏ i : Fin L.length, g' a i (x + evalZ (Q' i) z ha) := fun z _ =>
        tsum_eq_sum fun x hx => by rw [hBsupp x hx, zero_mul]
      rw [Finset.sum_congr rfl hlhs, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]; ring
    refine hv.trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ => ?_)
        (inv_nonneg.mpr (sq_nonneg _))) zero_le_two) le_rfl)
    rw [hmatch (h₁ - h₂)]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Explicit direction polynomials `c_k : MPoly d r'` extracted from a linear (`degZ = 1`) family `Q'`. -/
noncomputable def linearDirs {d r s : ℕ} (hs : 1 ≤ s) (Q : Fin s → ZPoly d r) : Fin s → MPoly d r :=
  fun j => if j.val = 0 then leadZ (Q ⟨0, hs⟩) else leadZ (Q ⟨0, hs⟩ - Q j)

/-- For a linear (`degZ = 1`) family `Q'`, every `evalZ (Q' j) z h = evalMPoly (leadZ (Q' j)) h * z`. -/
lemma evalZ_eq_leadZ_mul_of_degZ_eq_one {d r : ℕ} {q : ZPoly d r} (hdeg : degZ q = 1) (z : ℤ)
    (h : Fin r → ℤ) :
    evalZ q z h = evalMPoly (leadZ q) h * z := by
  have hd : 1 ≤ d := by have := degZ_le q; omega
  have h0 : (⟨0, hd⟩ : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  unfold evalZ
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp only [zero_add, pow_one, leadZ, hdeg, le_refl, ↓reduceDIte]
  · intro i _ hi
    have hgt : degZ q < i.val + 1 := by
      have : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      omega
    rw [coeff_eq_zero_of_gt_degZ q hgt]
    simp [evalMPoly]
  · intro hne; exact absurd h0 hne

/-- Every `linearDirs` entry of a linear descendant family is `IsPureMultilinearHomog (d! * c_top) (d - 1)`! -/
lemma linearDirs_isPure {d r s : ℕ} {c_top : ℤ} {Q : Fin s → ZPoly d r}
    (hD : DescendsFrom d c_top Q) (hlin : degZ (Q ⟨0, hD.hs⟩) = 1) (k : Fin s) :
    IsPureMultilinearHomog ((d.factorial : ℤ) * c_top) (d - 1) (linearDirs hD.hs Q k) := by
  unfold linearDirs
  by_cases hk0 : k.val = 0
  · simp only [eq_true hk0, ↓reduceIte]
    have h0 := hD.lead_zero
    rw [hlin, Nat.factorial_one, Nat.div_one] at h0
    exact h0
  · simp only [eq_false hk0, ↓reduceIte]
    have hkne : k ≠ ⟨0, hD.hs⟩ := fun h => hk0 (congrArg Fin.val h)
    have hdiff_ne : Q ⟨0, hD.hs⟩ - Q k ≠ 0 := sub_ne_zero.mpr fun h => hkne (hD.injective h.symm)
    have hdiff_pos : 1 ≤ degZ (Q ⟨0, hD.hs⟩ - Q k) := (degZ_pos_iff _).mpr hdiff_ne
    have hdiff_le : degZ (Q ⟨0, hD.hs⟩ - Q k) ≤ 1 :=
      (degZ_sub_le_max _ _).trans (max_le (by omega) ((hD.max_deg k).trans (by omega)))
    have hdiff_eq1 : degZ (Q ⟨0, hD.hs⟩ - Q k) = 1 := by omega
    have hj := hD.lead_diff k hkne
    rw [hdiff_eq1, Nat.factorial_one, Nat.div_one] at hj
    exact hj

private lemma PetPath.hs_start {d r r' s s' : ℕ} {c_top : ℤ}
    {Q : Fin s → ZPoly d r} {Q' : Fin s' → ZPoly d r'}
    (P : PetPath d c_top Q Q') (hs' : 1 ≤ s') : 1 ≤ s := by
  cases P with
  | nil _ => exact hs'
  | step hD _ _ _ _ => exact hD.hs

private lemma pet_step_combine {k : ℕ} {X Y ε₁ ε₂ A₁ B₁ Gsum : ℝ}
    (hY : 0 ≤ Y) (hε1 : 0 ≤ ε₁) (hε1_le : ε₁ ≤ 1) (hε2 : 0 ≤ ε₂)
    (hvdc : X ^ 2 ≤ 2 * Y + 2 * ε₁)
    (hYp : Y ^ (2 ^ k) ≤ A₁ * (3 * Gsum) + B₁ * (ε₁ + ε₂)) :
    (X ^ 2) ^ (2 ^ k) ≤ (4 : ℝ) ^ (2 ^ k) * 3 * A₁ * Gsum + (4 : ℝ) ^ (2 ^ k) * (B₁ + 1) * (ε₁ + ε₂) := by
  let p : ℕ := 2 ^ k
  have hp_pos : 1 ≤ p := Nat.one_le_pow _ _ (by norm_num)
  have h1 := pow_two_add_le k (mul_nonneg zero_le_two hY) (mul_nonneg zero_le_two hε1)
  have h4 : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by rw [← mul_pow]; norm_num
  have hε : ε₁ ^ p ≤ ε₁ := pow_le_of_le_one hε1 hε1_le (by omega)
  have hpow : (X ^ 2) ^ p ≤ (4 : ℝ) ^ p * (Y ^ p + ε₁) := by
    calc (X ^ 2) ^ p
        ≤ (2 * Y + 2 * ε₁) ^ p := pow_le_pow_left₀ (sq_nonneg _) hvdc p
      _ ≤ (2 : ℝ) ^ p * ((2 * Y) ^ p + (2 * ε₁) ^ p) := h1
      _ = (4 : ℝ) ^ p * (Y ^ p + ε₁ ^ p) := by rw [mul_pow, mul_pow, ← mul_add, ← mul_assoc, h4]
      _ ≤ (4 : ℝ) ^ p * (Y ^ p + ε₁) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hε) (by positivity)
  have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ p := by positivity
  have hstep : Y ^ p + ε₁ ≤ 3 * A₁ * Gsum + (B₁ + 1) * (ε₁ + ε₂) := by linarith
  calc (X ^ 2) ^ p ≤ (4 : ℝ) ^ p * (Y ^ p + ε₁) := hpow
    _ ≤ (4 : ℝ) ^ p * (3 * A₁ * Gsum + (B₁ + 1) * (ε₁ + ε₂)) := mul_le_mul_of_nonneg_left hstep h4nn
    _ = (4 : ℝ) ^ p * 3 * A₁ * Gsum + (4 : ℝ) ^ p * (B₁ + 1) * (ε₁ + ε₂) := by ring

/-- Fold a `PetPath` of length `len` into the uniform `[-H, H]^len`-averaged box norm bound! -/
lemma pet_path_box_bound {d r r' s s' : ℕ} {c_top : ℤ}
    {Q : Fin s → ZPoly d r} {Q' : Fin s' → ZPoly d r'}
    (P : PetPath d c_top Q Q')
    (hD' : DescendsFrom d c_top Q') (hlin' : degZ (Q' ⟨0, hD'.hs⟩) = 1) :
    ∃ (A B : ℝ), 1 ≤ A ∧ 1 ≤ B ∧
      ∀ (N M H L : ℕ) (_hN : 1 ≤ N) (_hM : 1 ≤ M) (_hH : 1 ≤ H) (_hHM : H ≤ M) (hL : 1 ≤ L) (_hLM : L ≤ M),
      ∀ (h : Fin r → ℤ) (g_base : ℤ → ℂ) (g : Fin s → ℤ → ℂ),
        SuppBounded N g_base → (∀ j : Fin s, SuppBounded N (g j)) →
        ((N : ℝ)⁻¹ * ‖polyAvg M Q h g_base g‖) ^ (2 ^ (P.len + s')) ≤
          A * ((((2 * H + 1 : ℕ) : ℝ) ^ P.len)⁻¹ *
            ∑ u ∈ Fintype.piFinset (fun _ : Fin P.len => Finset.Icc (-(H : ℤ)) H),
              (N : ℝ)⁻¹ * boxPowR (fun k : Fin s' =>
                (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
                  (evalMPoly (linearDirs hD'.hs Q' k)
                    (Fin.append h u ∘ Fin.cast P.r_eq)))
                (g ⟨0, P.hs_start hD'.hs⟩)) +
          B * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
  induction P with
  | @nil r s Q =>
    obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, (Nat.sub_add_cancel hD'.hs).symm⟩
    subst hm
    refine ⟨max 1 (linBoxC m), max 1 (linBoxD m), le_max_left _ _, le_max_left _ _, ?_⟩
    intro N M H L hN hM hH _ hL hLM h g_base g hgb hg
    have hdeg_all : ∀ j : Fin (m + 1), degZ (Q j) = 1 := fun j => by
      have h1 : 1 ≤ degZ (Q j) := (degZ_pos_iff _).mpr (hD'.nonzero j)
      have h2 : degZ (Q j) ≤ 1 := (hD'.max_deg j).trans hlin'.le
      omega
    let α : Fin (m + 1) → ℤ := fun j => evalMPoly (leadZ (Q j)) h
    have havg_eq : polyAvg M Q h g_base g =
        ∑' x : ℤ, g_base x * ((M : ℂ)⁻¹ * ∑ z ∈ Finset.Icc (1 : ℤ) M,
          ∏ j : Fin (m + 1), g j (x + α j * z)) := by
      unfold polyAvg
      refine tsum_congr fun x => ?_
      congr 2
      refine Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun j _ => ?_
      rw [evalZ_eq_leadZ_mul_of_degZ_eq_one (hdeg_all j) z h]
    have hlin_bound := linear_averages_box m hN hM hL hLM α hgb hg
    rw [← havg_eq] at hlin_bound
    have hlen0 : (PetPath.nil (c_top := c_top) Q).len = 0 := by simp [PetPath.len]
    let u0 : Fin (PetPath.nil (c_top := c_top) Q).len → ℤ := fun i => Fin.elim0 (Fin.cast hlen0 i)
    have hsum0 : ∑ u ∈ Fintype.piFinset (fun _ : Fin (PetPath.nil (c_top := c_top) Q).len => Finset.Icc (-(H : ℤ)) H),
        (N : ℝ)⁻¹ * boxPowR (fun k : Fin (m + 1) =>
          (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
            (evalMPoly (linearDirs hD'.hs Q k) (Fin.append h u ∘ Fin.cast (PetPath.nil (c_top := c_top) Q).r_eq)))
          (g ⟨0, (PetPath.nil (c_top := c_top) Q).hs_start hD'.hs⟩) =
        (N : ℝ)⁻¹ * boxPowR (fun k : Fin (m + 1) =>
          (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
            (evalMPoly (linearDirs hD'.hs Q k) (Fin.append h u0 ∘ Fin.cast (PetPath.nil (c_top := c_top) Q).r_eq)))
          (g ⟨0, (PetPath.nil (c_top := c_top) Q).hs_start hD'.hs⟩) := by
      refine Finset.sum_eq_single u0 (fun u _ hu => absurd (funext fun i => Fin.elim0 (Fin.cast hlen0 i)) hu) ?_
      intro hmem; exfalso; apply hmem
      rw [Fintype.mem_piFinset]; intro i; exact Fin.elim0 (Fin.cast hlen0 i)
    have hu0_app : Fin.append h u0 ∘ Fin.cast (PetPath.nil (c_top := c_top) Q).r_eq = h := by
      ext i
      have hidx : Fin.cast (PetPath.nil (c_top := c_top) Q).r_eq i = Fin.castAdd (PetPath.nil (c_top := c_top) Q).len i := by ext; rfl
      rw [Function.comp_apply, hidx, Fin.append_left]
    rw [hsum0, hu0_app]
    simp only [PetPath.len, zero_add, pow_zero, inv_one, one_mul]
    have hdir_eq : (fun k : Fin (m + 1) => evalMPoly (linearDirs hD'.hs Q k) h) =
        linBoxDir (Nat.succ_pos m) α := by
      ext k
      unfold linearDirs linBoxDir
      by_cases hk0 : k.val = 0
      · simp [hk0, α]
      · simp only [eq_false hk0, ↓reduceIte, α]
        have hkne : k ≠ ⟨0, hD'.hs⟩ := fun heq => hk0 (congrArg Fin.val heq)
        have hsub_eq1 : degZ (Q ⟨0, hD'.hs⟩ - Q k) = 1 := by
          have h1 : 1 ≤ degZ (Q ⟨0, hD'.hs⟩ - Q k) :=
            (degZ_pos_iff _).mpr (sub_ne_zero.mpr fun heq => hkne (hD'.injective heq.symm))
          have h2 : degZ (Q ⟨0, hD'.hs⟩ - Q k) ≤ 1 :=
            (degZ_sub_le_max _ _).trans (max_le hlin'.le ((hD'.max_deg k).trans hlin'.le))
          omega
        have hlead_sub : leadZ (Q ⟨0, hD'.hs⟩ - Q k) = leadZ (Q ⟨0, hD'.hs⟩) - leadZ (Q k) := by
          simp only [leadZ, hsub_eq1, hlin', hdeg_all k, le_refl, ↓reduceDIte, Pi.sub_apply]
        rw [hlead_sub]
        unfold evalMPoly
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hdir_pt : ∀ k : Fin (m + 1),
        evalMPoly (linearDirs hD'.hs Q k) h = linBoxDir (Nat.succ_pos m) α k :=
      fun k => congrFun hdir_eq k
    simp_rw [hdir_pt]
    have hbox_nn : 0 ≤ (N : ℝ)⁻¹ * boxPowR (fun k : Fin (m + 1) =>
        (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (linBoxDir (Nat.succ_pos m) α k)) (g 0) := by
      rcases hg 0 with ⟨_, B, _, hBsupp⟩
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (boxPow_real_nonneg (Nat.succ_pos m) _ hBsupp).2
    have hLM_nn : 0 ≤ (L : ℝ) / (M : ℝ) := by positivity
    have hHM_nn : 0 ≤ (H : ℝ) / (M : ℝ) := by positivity
    refine hlin_bound.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hbox_nn
    · calc linBoxD m * ((L : ℝ) / (M : ℝ))
          ≤ max 1 (linBoxD m) * ((L : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) hLM_nn
        _ ≤ max 1 (linBoxD m) * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_trans zero_le_one (le_max_left _ _))
  | @step r s r' s' Q Q' hD hdeg2 m hmax P_rest ih =>
    obtain ⟨A₁, B₁, hA1, hB1, hrest⟩ := ih hD' hlin'
    let p : ℕ := 2 ^ (P_rest.len + s')
    refine ⟨(4 : ℝ) ^ p * 3 * A₁, (4 : ℝ) ^ p * (B₁ + 1), ?_, ?_, ?_⟩
    · have : (1 : ℝ) ≤ (4 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      nlinarith
    · have : (1 : ℝ) ≤ (4 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      nlinarith
    · intro N M H L hN hM hH hHM hL hLM h g_base g hgb hg
      obtain ⟨g_base', g', hgb', hg', hg0', hvdc⟩ :=
        vdc_poly_step hN hM hH hHM hD hdeg2 m h hgb hg
      let Y : ℤ → ℝ := fun a =>
        (N : ℝ)⁻¹ * ‖polyAvg M (fun i => (vdcStepList hD.hs Q m).get i)
          (Fin.snoc (α := fun _ => ℤ) h a) (g_base' a) (g' a)‖
      have hY_nn : ∀ a, 0 ≤ Y a := fun _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg _)
      have hpow_eq : (PetPath.step hD hdeg2 m hmax P_rest).len + s' = 1 + (P_rest.len + s') := by
        simp [PetPath.len]; omega
      rw [hpow_eq, pow_add, pow_one, pow_mul]
      have havg_nn : 0 ≤ ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
          Y (h₁ - h₂) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hY_nn _)
      have hHM_nn : 0 ≤ (H : ℝ) / (M : ℝ) := by positivity
      have hHM_le1 : (H : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hHM
      have hjensen :
          (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, Y (h₁ - h₂)) ^ p ≤
          ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, Y (h₁ - h₂) ^ p := by
        let S := Finset.Icc (1 : ℤ) H ×ˢ Finset.Icc (1 : ℤ) H
        have hcardS : (S.card : ℝ) = (H : ℝ) ^ 2 := by
          have hHcard : (Finset.Icc (1 : ℤ) H).card = H := by rw [Int.card_Icc]; omega
          have : S.card = H * H := by simp [S, Finset.card_product, hHcard]
          rw [sq]; exact_mod_cast this
        have hprob : ∑ _q ∈ S, ((H : ℝ) ^ 2)⁻¹ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardS, mul_inv_cancel₀ (by positivity)]
        have hj := sum_mul_pow_le_of_prob S (fun _ => ((H : ℝ) ^ 2)⁻¹) (fun _ _ => by positivity)
          hprob (fun q => Y (q.1 - q.2)) (fun q _ => hY_nn _) p
        simpa [S, Finset.sum_product, ← Finset.mul_sum] using hj
      let G : ℤ → ℝ := fun a =>
        ((((2 * H + 1 : ℕ) : ℝ) ^ P_rest.len)⁻¹ *
          ∑ u ∈ Fintype.piFinset (fun _ : Fin P_rest.len => Finset.Icc (-(H : ℤ)) H),
            (N : ℝ)⁻¹ * boxPowR (fun k : Fin s' =>
              (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
                (evalMPoly (linearDirs hD'.hs Q' k)
                  (Fin.append (Fin.snoc (α := fun _ => ℤ) h a) u ∘ Fin.cast P_rest.r_eq)))
              (g ⟨0, hD.hs⟩))
      have hG_nn : ∀ a : ℤ, 0 ≤ G a := fun a => by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => ?_)
        rcases hg ⟨0, hD.hs⟩ with ⟨_, B, _, hBsupp⟩
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (boxPow_real_nonneg hD'.hs _ hBsupp).2
      have hY_ih : ∀ a : ℤ, Y a ^ p ≤ A₁ * G a + B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
        intro a
        have h1 := hrest N M H L hN hM hH hHM hL hLM
          (Fin.snoc (α := fun _ => ℤ) h a) (g_base' a) (g' a) (hgb' a) (hg' a)
        refine h1.trans (le_of_eq ?_)
        refine congrArg (· + B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ))) ?_
        refine congrArg (A₁ * ·) ?_
        refine congrArg ((((2 * H + 1 : ℕ) : ℝ) ^ P_rest.len)⁻¹ * ·) ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        refine congrArg ((N : ℝ)⁻¹ * ·) ?_
        have h0_eq : g' a ⟨0, P_rest.hs_start hD'.hs⟩ =
            fun x => g ⟨0, hD.hs⟩ (x + evalZ (Q ⟨0, hD.hs⟩) a h) := hg0' a
        rw [h0_eq, boxPowR_shift]
      have hcardH : (Finset.Icc (1 : ℤ) H).card = H := by rw [Int.card_Icc]; omega
      have hHne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have havg_ih :
          ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, Y (h₁ - h₂) ^ p ≤
          A₁ * (3 * (((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a)) +
          B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
        calc ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, Y (h₁ - h₂) ^ p
            ≤ ((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H,
                (A₁ * G (h₁ - h₂) + B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ => hY_ih (h₁ - h₂))
                (by positivity)
          _ = A₁ * (((H : ℝ) ^ 2)⁻¹ * ∑ h₁ ∈ Finset.Icc (1 : ℤ) H, ∑ h₂ ∈ Finset.Icc (1 : ℤ) H, G (h₁ - h₂)) +
              B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcardH, nsmul_eq_mul]
              field_simp
          _ ≤ A₁ * (3 * (((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a)) +
              B₁ * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
              exact add_le_add (mul_le_mul_of_nonneg_left (fejer_sum_le_three_unifSymm hH G hG_nn) (by linarith)) le_rfl
      have hr_step : r' = r + (P_rest.len + 1) := (PetPath.step hD hdeg2 m hmax P_rest).r_eq
      have hcons_sum :
          ((2 * H + 1 : ℕ) : ℝ)⁻¹ * ∑ a ∈ Finset.Icc (-(H : ℤ)) H, G a =
          ((((2 * H + 1 : ℕ) : ℝ) ^ (P_rest.len + 1))⁻¹ *
            ∑ v ∈ Fintype.piFinset (fun _ : Fin (P_rest.len + 1) => Finset.Icc (-(H : ℤ)) H),
              (N : ℝ)⁻¹ * boxPowR (fun k : Fin s' =>
                (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale
                  (evalMPoly (linearDirs hD'.hs Q' k)
                    (Fin.append h v ∘ Fin.cast hr_step)))
                (g ⟨0, hD.hs⟩)) := by
        let E : (Fin (P_rest.len + 1) → ℤ) ≃ ℤ × (Fin P_rest.len → ℤ) :=
          { toFun := fun v => (v 0, Fin.tail v)
            invFun := fun q => Fin.cons (α := fun _ => ℤ) q.1 q.2
            left_inv := fun v => Fin.cons_self_tail v
            right_inv := fun ⟨a, u⟩ => by ext <;> simp [Fin.tail_cons] }
        have hpi :
            Fintype.piFinset (fun _ : Fin (P_rest.len + 1) => Finset.Icc (-(H : ℤ)) H) =
            (Finset.Icc (-(H : ℤ)) H ×ˢ
              Fintype.piFinset (fun _ : Fin P_rest.len => Finset.Icc (-(H : ℤ)) H)).map E.symm.toEmbedding := by
          ext v
          simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
          constructor
          · intro hv; exact ⟨(v 0, Fin.tail v), ⟨hv 0, fun i => hv i.succ⟩, Fin.cons_self_tail v⟩
          · rintro ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩ i
            dsimp only [E, Equiv.coe_fn_symm_mk]
            cases i using Fin.cases with
            | zero => simpa using ha
            | succ j => simpa using hu j
        rw [hpi, Finset.sum_map, Finset.sum_product]
        have hpow_inv : (((2 * H + 1 : ℕ) : ℝ) ^ (P_rest.len + 1))⁻¹ =
            ((2 * H + 1 : ℕ) : ℝ)⁻¹ * (((2 * H + 1 : ℕ) : ℝ) ^ P_rest.len)⁻¹ := by
          rw [pow_succ, mul_inv]; ring
        rw [hpow_inv, mul_assoc]
        refine congrArg (((2 * H + 1 : ℕ) : ℝ)⁻¹ * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [G]
        refine congrArg ((((2 * H + 1 : ℕ) : ℝ) ^ P_rest.len)⁻¹ * ·) ?_
        refine Finset.sum_congr rfl fun u _ => ?_
        refine congrArg ((N : ℝ)⁻¹ * ·) ?_
        have hvec : Fin.append (Fin.snoc (α := fun _ => ℤ) h a) u ∘ Fin.cast P_rest.r_eq =
            Fin.append h (E.symm.toEmbedding (a, u)) ∘ Fin.cast hr_step := by
          ext i
          dsimp only [Function.comp_apply, Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
          have hr'eq : r' = r + 1 + P_rest.len := P_rest.r_eq
          by_cases hlt1 : i.val < r
          · have h1 : (Fin.cast P_rest.r_eq i) = Fin.castAdd P_rest.len (Fin.castSucc ⟨i.val, hlt1⟩) := by ext; rfl
            have h2 : (Fin.cast hr_step i) = Fin.castAdd (P_rest.len + 1) ⟨i.val, hlt1⟩ := by ext; rfl
            rw [h1, h2, Fin.append_left, Fin.append_left, Fin.snoc_castSucc]
          · by_cases heqr : i.val = r
            · have h1 : (Fin.cast P_rest.r_eq i) = Fin.castAdd P_rest.len (Fin.last r) := by ext; simp [heqr]
              have h2 : (Fin.cast hr_step i) = Fin.natAdd r (0 : Fin (P_rest.len + 1)) := by ext; simp [heqr]
              rw [h1, h2, Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.cons_zero]
            · have hgt : r < i.val := by omega
              let j : Fin P_rest.len := ⟨i.val - (r + 1), by omega⟩
              have h1 : (Fin.cast P_rest.r_eq i) = Fin.natAdd (r + 1) j := by ext; simp [j]; omega
              have h2 : (Fin.cast hr_step i) = Fin.natAdd r j.succ := by ext; simp [j]; omega
              rw [h1, h2, Fin.append_right, Fin.append_right, Fin.cons_succ]
        rw [hvec]
      rw [hcons_sum] at havg_ih
      exact pet_step_combine havg_nn hHM_nn hHM_le1 (by positivity) hvdc (hjensen.trans havg_ih)

/-- **Top-Level Quantitative PET Box-Norm Theorem (`peluse_pet_box`)**:
    For ANY 1D polynomial family `Q : Fin s → ZPoly d 0` descending from distinct-degree polynomials
    with unique top degree `d` and leading coefficient `c_top ≠ 0`, there exist `r, s'` (`1 ≤ s'`),
    pure multilinear homogeneous degree-`(d-1)` direction polynomials `c : Fin s' → MPoly d r`
    with EVERY nonzero coefficient dividing `d! * c_top`, and constants `A, B ≥ 1` such that
    for ALL `1 ≤ N`, `1 ≤ M`, `1 ≤ H ≤ M`, `1 ≤ L ≤ M` and `SuppBounded N` functions `g_base, g`:
    `((1/N) ‖polyAvg M Q Fin.elim0 g_base g‖) ^ (2 ^ (r + s')) ≤ A * E_{h ∈ [-H, H]^r} ((1/N) boxPowR (c_k(h) · [1, L]) (g 0)) + B * (H/M + L/M)`. -/
theorem peluse_pet_box {d s : ℕ} {c_top : ℤ}
    (Q : Fin s → ZPoly d 0) (hD : DescendsFrom d c_top Q) :
    ∃ (r s' : ℕ) (hs' : 1 ≤ s') (c : Fin s' → MPoly d r) (A B : ℝ),
      (2 ≤ s → 2 ≤ s') ∧
      1 ≤ A ∧ 1 ≤ B ∧
      (∀ k : Fin s', IsPureMultilinearHomog ((d.factorial : ℤ) * c_top) (d - 1) (c k)) ∧
      ∀ (N M H L : ℕ) (_hN : 1 ≤ N) (_hM : 1 ≤ M) (_hH : 1 ≤ H) (_hHM : H ≤ M) (hL : 1 ≤ L) (_hLM : L ≤ M),
      ∀ (g_base : ℤ → ℂ) (g : Fin s → ℤ → ℂ),
        SuppBounded N g_base → (∀ j : Fin s, SuppBounded N (g j)) →
        ((N : ℝ)⁻¹ * ‖polyAvg M Q Fin.elim0 g_base g‖) ^ (2 ^ (r + s')) ≤
          A * ((((2 * H + 1 : ℕ) : ℝ) ^ r)⁻¹ *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(H : ℤ)) H),
              (N : ℝ)⁻¹ * boxPowR (fun k : Fin s' =>
                (DirWeight.unifIcc 1 (L : ℤ) (by omega)).scale (evalMPoly (c k) h))
                (g ⟨0, hD.hs⟩)) +
          B * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ)) := by
  have hd_pos : 1 ≤ d := by
    have h1 := (degZ_pos_iff _).mpr (hD.nonzero ⟨0, hD.hs⟩)
    have h2 := degZ_le (Q ⟨0, hD.hs⟩)
    omega
  obtain ⟨r', s', Q', P, _, hD', hlin'⟩ :=
    pet_reduce_to_linear (d - 1) Q hD (by have := degZ_le (Q ⟨0, hD.hs⟩); omega)
  have hr_eq : r' = P.len := by
    have := P.r_eq
    omega
  obtain ⟨A, B, hA, hB, hbound⟩ := pet_path_box_bound P hD' hlin'
  refine ⟨r', s', hD'.hs, linearDirs hD'.hs Q', A, B, P.s_ge_two, hA, hB,
    fun k => linearDirs_isPure hD' hlin' k, ?_⟩
  intro N M H L hN hM hH hHM hL hLM g_base g hgb hg
  have hb := hbound N M H L hN hM hH hHM hL hLM Fin.elim0 g_base g hgb hg
  have hpow_r : P.len + s' = r' + s' := by omega
  rw [hpow_r] at hb
  refine hb.trans (le_of_eq ?_)
  refine congrArg (· + B * ((H : ℝ) / (M : ℝ) + (L : ℝ) / (M : ℝ))) ?_
  refine congrArg (A * ·) ?_
  refine congrArg₂ (· * ·) (congrArg (fun n : ℕ => (((2 * H + 1 : ℕ) : ℝ) ^ n)⁻¹) hr_eq.symm) ?_
  let Er : (Fin P.len → ℤ) ≃ (Fin r' → ℤ) :=
    { toFun := fun u => u ∘ Fin.cast hr_eq
      invFun := fun h => h ∘ Fin.cast hr_eq.symm
      left_inv := fun u => by ext i; simp
      right_inv := fun h => by ext i; simp }
  have hpi : Fintype.piFinset (fun _ : Fin r' => Finset.Icc (-(H : ℤ)) H) =
      (Fintype.piFinset (fun _ : Fin P.len => Finset.Icc (-(H : ℤ)) H)).map Er.toEmbedding := by
    ext h
    simp only [Fintype.mem_piFinset, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hh
      exact ⟨h ∘ Fin.cast hr_eq.symm, fun i => hh _, by ext i; simp [Er]⟩
    · rintro ⟨u, hu, rfl⟩ i
      exact hu _
  rw [hpi, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine congrArg ((N : ℝ)⁻¹ * ·) ?_
  have happ : Fin.append (Fin.elim0 : Fin 0 → ℤ) u ∘ Fin.cast P.r_eq = Er.toEmbedding u := by
    ext i
    have hidx : Fin.cast P.r_eq i = Fin.natAdd 0 (Fin.cast hr_eq i) := by ext; simp
    simp only [Function.comp_apply, Equiv.toEmbedding_apply, Er, hidx, Fin.append_right]
    rfl
  simp_rw [happ]

end Conjectures.Goldbach.Ogp07.Peluse.Varied
