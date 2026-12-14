import Conjectures.LonelyRunner.ShortRelationsLowerDensity.Part4

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.LonelyRunner.ShortRelationsLowerDensityProof

/-! ### Section 8: Zero-Phase Subtorus Induction and Main Theorem -/

lemma finrank_span_image_le_card {ι : Type*} {N : ℕ}
    (U : Finset ι) (f : ι → (Fin N → ℚ)) :
    Module.finrank ℚ (Submodule.span ℚ (f '' (U : Set ι))) ≤ U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Submodule.span_union,
      Finset.card_insert_of_notMem ha]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℚ ({f a} : Set (Fin N → ℚ))) (Submodule.span ℚ (f '' (s : Set ι)))
    have h1 : Module.finrank ℚ (Submodule.span ℚ ({f a} : Set (Fin N → ℚ))) ≤ 1 := by
      by_cases h0 : f a = 0
      · rw [h0, Submodule.span_zero_singleton]; simp
      · rw [finrank_span_singleton h0]
    omega

lemma zero_phase_subtorus_bound {ι : Type*} {N : ℕ} :
    ∀ (d : ℕ) (R : Finset ι) (r : ι → Fin N → ℤ),
      1 ≤ d →
      (∀ i ∈ R, r i ≠ 0) →
      Module.finrank ℚ
        (Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R : Set ι))) = d →
      R.card = d + 9 →
      (9 / 10 : ℝ) ^ (d - 1) * (9 / 400 : ℝ) ≤ goodProb R r (fun _ => 0) := by
  intro d
  induction d with
  | zero => intro _ _ h; omega
  | succ d ih =>
    intro R r _ hne hdim hcard
    by_cases hd0 : d = 0
    · subst hd0
      have hpow0 : (9 / 10 : ℝ) ^ (0 + 1 - 1) = 1 := by norm_num
      rw [hpow0, one_mul]
      exact ten_rows_dim1_subtorus R r hcard hne hdim
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      let f : ι → (Fin N → ℚ) := fun i j => (r i j : ℚ)
      set V : Submodule ℚ (Fin N → ℚ) := Submodule.span ℚ (f '' (R : Set ι))
      by_cases hhyp : ∃ H : Submodule ℚ (Fin N → ℚ),
          H ≤ V ∧ Module.finrank ℚ H = d ∧
          Submodule.span ℚ (f '' ((R.filter fun i => f i ∈ H) : Set ι)) = H ∧
          d + 1 ≤ (R.filter fun i => f i ∈ H).card
      · obtain ⟨H, hHV, hHdim, hHspan, hHcard⟩ := hhyp
        let R₀ : Finset ι := R.filter fun i => f i ∈ H
        let R₁ : Finset ι := R \ R₀
        have hR0sub : R₀ ⊆ R := Finset.filter_subset _ R
        have hU : R ⊆ R₀ ∪ R₁ := by
          intro i hi; by_cases h : i ∈ R₀
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
        have hcard_sum : R₀.card + R₁.card = R.card := by
          have := Finset.card_sdiff_add_card_eq_card hR0sub
          change R₁.card + R₀.card = R.card at this; omega
        have hR1_ne : R₁.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hR_eq : R₀ = R := Finset.Subset.antisymm hR0sub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          have hVleH : V ≤ H := by
            rw [Submodule.span_le]; rintro y ⟨i, hi, rfl⟩
            rw [← hR_eq] at hi; exact (Finset.mem_filter.mp hi).2
          have hle := Submodule.finrank_mono hVleH
          omega
        obtain ⟨i_out, hi_out⟩ := hR1_ne
        have hi_out_R : i_out ∈ R := (Finset.mem_sdiff.mp hi_out).1
        have hi_out_notH : f i_out ∉ H := fun h =>
          (Finset.mem_sdiff.mp hi_out).2 (Finset.mem_filter.mpr ⟨hi_out_R, h⟩)
        obtain ⟨w, hwH, hwOut⟩ := exists_dual_int_vec H hi_out_notH
        have hH_plus_eq_V : H ⊔ Submodule.span ℚ {f i_out} = V := by
          have hle : H ⊔ Submodule.span ℚ {f i_out} ≤ V :=
            sup_le hHV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨i_out, hi_out_R, rfl⟩)))
          have hlt : H < H ⊔ Submodule.span ℚ {f i_out} := by
            refine lt_of_le_of_ne le_sup_left ?_
            intro heq
            have : f i_out ∈ H := by
              rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
            exact hi_out_notH this
          have hdim_gt : d < Module.finrank ℚ ↥(H ⊔ Submodule.span ℚ {f i_out}) := by
            rw [← hHdim]; exact Submodule.finrank_lt_finrank_of_lt hlt
          have hdim_le : Module.finrank ℚ ↥(H ⊔ Submodule.span ℚ {f i_out}) ≤ d + 1 := by
            rw [← hdim]; exact Submodule.finrank_mono hle
          exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
        have h0 : ∀ i ∈ R₀, ∑ j : Fin N, r i j * w j = 0 := fun i hi => by
          have hq : ∑ j : Fin N, (r i j : ℚ) * (w j : ℚ) = 0 := hwH _ (Finset.mem_filter.mp hi).2
          exact_mod_cast hq
        have h1 : ∀ i ∈ R₁, ∑ j : Fin N, r i j * w j ≠ 0 := by
          intro i hi
          have hiR : i ∈ R := (Finset.mem_sdiff.mp hi).1
          have hinotH : f i ∉ H := fun h =>
            (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hiR, h⟩)
          have hmem : f i ∈ H ⊔ Submodule.span ℚ {f i_out} := by
            rw [hH_plus_eq_V]; exact Submodule.subset_span ⟨i, hiR, rfl⟩
          rcases Submodule.mem_sup.mp hmem with ⟨y, hyH, z, hzS, hyz⟩
          rcases Submodule.mem_span_singleton.mp hzS with ⟨q, rfl⟩
          have hq0 : q ≠ 0 := by
            intro hq; subst hq; rw [zero_smul, add_zero] at hyz; exact hinotH (hyz ▸ hyH)
          have hdotQ : ∑ j : Fin N, (r i j : ℚ) * (w j : ℚ) =
              q * ∑ j : Fin N, (r i_out j : ℚ) * (w j : ℚ) := by
            have hstep : ∀ j : Fin N, (r i j : ℚ) = y j + q * (r i_out j : ℚ) := fun j =>
              (congrFun hyz j).symm
            simp_rw [hstep, add_mul, Finset.sum_add_distrib, hwH y hyH, zero_add,
              mul_assoc, ← Finset.mul_sum]
          intro hzero
          have hzeroQ : ∑ j : Fin N, (r i j : ℚ) * (w j : ℚ) = 0 := by exact_mod_cast hzero
          rw [hdotQ] at hzeroQ
          exact (mul_eq_zero.mp hzeroQ).elim hq0 hwOut
        have hpeel := peel_step R R₀ R₁ r (fun _ => 0) w hU h0 h1
        have hd₀_eq : Module.finrank ℚ
            (Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (R₀ : Set ι))) = d := by
          change Module.finrank ℚ (Submodule.span ℚ (f '' (R₀ : Set ι))) = d
          rw [hHspan, hHdim]
        change d + 1 ≤ R₀.card at hHcard
        have hR1_le : R₁.card ≤ 9 := by omega
        have hR1_pos : 1 ≤ R₁.card := Finset.card_pos.mpr ⟨i_out, hi_out⟩
        by_cases hR1_1 : R₁.card = 1
        · have hR0_card : R₀.card = d + 9 := by omega
          have hih := ih R₀ r hd1 (fun i hi => hne i (hR0sub hi)) hd₀_eq hR0_card
          have hpow : (9 / 10 : ℝ) ^ (d + 1 - 1) = (9 / 10 : ℝ) * (9 / 10 : ℝ) ^ (d - 1) := by
            rw [show d + 1 - 1 = (d - 1) + 1 by omega, pow_succ]; ring
          rw [hR1_1, Nat.cast_one] at hpeel
          rw [hpow]
          have h19 : (1 - (1 : ℝ) / 10) = 9 / 10 := by norm_num
          rw [h19] at hpeel
          nlinarith [hih, hpeel]
        · have hR1_ge2 : 2 ≤ R₁.card := by omega
          have hR0_le : R₀.card ≤ d + 8 := by omega
          have hflag := arbitrary_phase_flag_bound d R₀ r (fun _ => 0) hd1
            (fun i hi => hne i (hR0sub hi)) hd₀_eq hR0_le
          have hfac_nn : 0 ≤ 1 - (R₁.card : ℝ) / 10 := by
            have : (R₁.card : ℝ) ≤ 9 := by exact_mod_cast hR1_le
            linarith
          have hcomb := mul_le_mul_of_nonneg_left hflag hfac_nn
          have hpow : (9 / 10 : ℝ) ^ (d + 1 - 1) = (9 / 10 : ℝ) ^ (d - 1) * (9 / 10 : ℝ) := by
            rw [show d + 1 - 1 = (d - 1) + 1 by omega, pow_succ]
          rw [hpow]
          have hprod_ge : (9 / 10 : ℝ) * (9 / 400 : ℝ) ≤
              (1 - (R₁.card : ℝ) / 10) * (((9 + (d : ℝ)) - (R₀.card : ℝ)) / 10) := by
            have hR1R : (2 : ℝ) ≤ (R₁.card : ℝ) ∧ (R₁.card : ℝ) ≤ 9 :=
              ⟨by exact_mod_cast hR1_ge2, by exact_mod_cast hR1_le⟩
            have hR0R : (R₀.card : ℝ) = (d : ℝ) + 10 - (R₁.card : ℝ) := by
              have : R₀.card + R₁.card = d + 1 + 9 := by omega
              have hcast : (R₀.card : ℝ) + (R₁.card : ℝ) = (d : ℝ) + 1 + 9 := by exact_mod_cast this
              linarith
            rw [hR0R]
            nlinarith
          have hpow_nn : 0 ≤ (9 / 10 : ℝ) ^ (d - 1) := by positivity
          calc (9 / 10 : ℝ) ^ (d - 1) * (9 / 10 : ℝ) * (9 / 400 : ℝ)
              = (9 / 10 : ℝ) ^ (d - 1) * ((9 / 10 : ℝ) * (9 / 400 : ℝ)) := by ring
            _ ≤ (9 / 10 : ℝ) ^ (d - 1) * ((1 - (R₁.card : ℝ) / 10) * (((9 + (d : ℝ)) - (R₀.card : ℝ)) / 10)) :=
                mul_le_mul_of_nonneg_left hprod_ge hpow_nn
            _ = (1 - (R₁.card : ℝ) / 10) * ((9 / 10 : ℝ) ^ (d - 1) * (((9 + (d : ℝ)) - (R₀.card : ℝ)) / 10)) := by ring
            _ ≤ (1 - (R₁.card : ℝ) / 10) * goodProb R₀ r (fun _ => 0) := hcomb
            _ ≤ goodProb R r (fun _ => 0) := hpeel
      · -- Case 2 (General Position): every spanned hyperplane of dim d contains at most d rows of R.
        have hextend : ∀ k : ℕ, ∀ U : Finset ι, U ⊆ R →
            Module.finrank ℚ (Submodule.span ℚ (f '' (U : Set ι))) + k = d →
            ∃ H : Submodule ℚ (Fin N → ℚ), H ≤ V ∧ Module.finrank ℚ H = d ∧
              Submodule.span ℚ (f '' (U : Set ι)) ≤ H ∧
              Submodule.span ℚ (f '' ((R.filter fun i => f i ∈ H) : Set ι)) = H := by
          intro k
          induction k with
          | zero =>
            intro U hUR hUdim
            refine ⟨Submodule.span ℚ (f '' (U : Set ι)),
              Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hUR)),
              by omega, le_rfl, ?_⟩
            apply le_antisymm
            · rw [Submodule.span_le]; rintro y ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
            · refine Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr ?_))
              intro i hi; exact Finset.mem_filter.mpr ⟨hUR hi, Submodule.subset_span ⟨i, hi, rfl⟩⟩
          | succ k ih_k =>
            intro U hUR hUdim
            set W : Submodule ℚ (Fin N → ℚ) := Submodule.span ℚ (f '' (U : Set ι))
            have hex_out : ∃ i₀ ∈ R, f i₀ ∉ W := by
              by_contra hall
              push Not at hall
              have hVleW : V ≤ W := by
                rw [Submodule.span_le]; rintro y ⟨i, hi, rfl⟩; exact hall i hi
              have := Submodule.finrank_mono hVleW
              omega
            obtain ⟨i₀, hi₀R, hi₀notW⟩ := hex_out
            have hf0 : f i₀ ≠ 0 := fun h0 => hi₀notW (h0 ▸ Submodule.zero_mem W)
            let U' : Finset ι := insert i₀ U
            have hU'R : U' ⊆ R := Finset.insert_subset_iff.mpr ⟨hi₀R, hUR⟩
            have hspanU' : Submodule.span ℚ (f '' (U' : Set ι)) =
                Submodule.span ℚ ({f i₀} : Set (Fin N → ℚ)) ⊔ W := by
              rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Submodule.span_union]
            have hinf : Submodule.span ℚ ({f i₀} : Set (Fin N → ℚ)) ⊓ W = ⊥ := by
              rw [Submodule.eq_bot_iff]; intro x ⟨hxL, hxW⟩
              rcases Submodule.mem_span_singleton.mp hxL with ⟨q, rfl⟩
              by_cases hq : q = 0
              · subst hq; simp
              · exfalso; apply hi₀notW
                have heq : f i₀ = q⁻¹ • (q • f i₀) := by rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
                rw [heq]; exact Submodule.smul_mem W q⁻¹ hxW
            have hdimU' : Module.finrank ℚ (Submodule.span ℚ (f '' (U' : Set ι))) =
                Module.finrank ℚ W + 1 := by
              rw [hspanU']
              have hsup := Submodule.finrank_sup_add_finrank_inf_eq
                (Submodule.span ℚ ({f i₀} : Set (Fin N → ℚ))) W
              rw [hinf, finrank_bot, finrank_span_singleton hf0] at hsup
              omega
            obtain ⟨H, hHV, hHdim, hU'H, hHspan⟩ := ih_k U' hU'R (by omega)
            exact ⟨H, hHV, hHdim, le_trans (by rw [hspanU']; exact le_sup_right) hU'H, hHspan⟩
        have hno_dep : ∀ T : Finset ι, T ⊆ R →
            Module.finrank ℚ (Submodule.span ℚ (f '' (T : Set ι))) ≤ d → T.card ≤ d := by
          intro T hTR hTdim
          obtain ⟨H, hHV, hHdim, hTH, hHspan⟩ := hextend (d - Module.finrank ℚ (Submodule.span ℚ (f '' (T : Set ι))))
            T hTR (by omega)
          have hcard_lt : (R.filter fun i => f i ∈ H).card < d + 1 := by
            by_contra hge; push Not at hge
            exact hhyp ⟨H, hHV, hHdim, hHspan, hge⟩
          have hTsub : T ⊆ R.filter fun i => f i ∈ H := fun i hi =>
            Finset.mem_filter.mpr ⟨hTR hi, hTH (Submodule.subset_span ⟨i, hi, rfl⟩)⟩
          have := Finset.card_le_card hTsub
          omega
        obtain ⟨idx0, hidxR0, hidxInd0, hidxSpan0⟩ := exists_fin_basis_subset R r
        let idx : Fin (d + 1) → ι := fun k => idx0 (Fin.cast hdim.symm k)
        have hidxR : ∀ k : Fin (d + 1), idx k ∈ R := fun k => hidxR0 _
        have hidxInd : LinearIndependent ℚ (fun k : Fin (d + 1) => f (idx k)) :=
          hidxInd0.comp (Fin.cast hdim.symm) (Fin.cast_injective _)
        have hidxSpan : Submodule.span ℚ (Set.range (fun k : Fin (d + 1) => f (idx k))) = V := by
          have hrange : Set.range (fun k : Fin (d + 1) => f (idx k)) =
              Set.range (fun k => f (idx0 k)) := by
            ext y; constructor
            · rintro ⟨k, rfl⟩; exact ⟨Fin.cast hdim.symm k, rfl⟩
            · rintro ⟨k, rfl⟩; exact ⟨Fin.cast hdim k, by simp [idx]⟩
          rw [hrange]; exact hidxSpan0
        have hidx_inj : Function.Injective idx := fun k₁ k₂ heq =>
          hidxInd.injective (by rw [heq])
        let kA : Fin (d + 1) := ⟨d - 1, by omega⟩
        let kB : Fin (d + 1) := ⟨d, by omega⟩
        have hkAB : kA ≠ kB := by intro h; have := congrArg Fin.val h; dsimp [kA, kB] at this; omega
        let S₀ : Finset ι := Finset.univ.image (fun k : Fin (d - 1) => idx ⟨k.val, by omega⟩)
        let S₁ : Finset ι := R \ S₀
        have hS0sub : S₀ ⊆ R := by
          intro i hi; rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩; exact hidxR _
        have hS0_card : S₀.card = d - 1 := by
          have hinj : Function.Injective (fun k : Fin (d - 1) => idx ⟨k.val, by omega⟩) := by
            intro k₁ k₂ heq
            have h1 := hidx_inj heq
            exact Fin.ext (by simpa using congrArg Fin.val h1)
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        have hS1_card : S₁.card = 11 := by
          have := Finset.card_sdiff_add_card_eq_card hS0sub
          change S₁.card + S₀.card = R.card at this
          omega
        let H₁ : Submodule ℚ (Fin N → ℚ) :=
          Submodule.span ℚ (Set.range fun k : {m : Fin (d + 1) // m ≠ kA} => f (idx k.1))
        let H₂ : Submodule ℚ (Fin N → ℚ) :=
          Submodule.span ℚ (Set.range fun k : {m : Fin (d + 1) // m ≠ kB} => f (idx k.1))
        have hnot_in_span_other : ∀ m₀ : Fin (d + 1),
            f (idx m₀) ∉ Submodule.span ℚ (Set.range fun k : {m : Fin (d + 1) // m ≠ m₀} => f (idx k.1)) := by
          intro m₀ hmem
          have hlin := Fintype.linearIndependent_iff.mp hidxInd
          rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem with ⟨c, hc⟩
          let g : Fin (d + 1) → ℚ := fun m => if hm : m = m₀ then -1 else c ⟨m, hm⟩
          have hsum : ∑ m : Fin (d + 1), g m • f (idx m) = 0 := by
            rw [← Finset.add_sum_erase Finset.univ (fun m => g m • f (idx m)) (Finset.mem_univ m₀)]
            have hm0 : g m₀ • f (idx m₀) = -f (idx m₀) := by simp [g]
            have hrest : ∑ m ∈ Finset.univ.erase m₀, g m • f (idx m) =
                ∑ k : {m : Fin (d + 1) // m ≠ m₀}, c k • f (idx k.1) := by
              refine Finset.sum_bij (fun m hm => ⟨m, (Finset.mem_erase.mp hm).1⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun a₁ _ a₂ _ h => by simpa using congrArg Subtype.val h)
                (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
                (fun m hm => by
                  have hne' : m ≠ m₀ := (Finset.mem_erase.mp hm).1
                  simp [g, hne'])
            have hc' : ∑ k : {m : Fin (d + 1) // m ≠ m₀}, c k • f (idx k.1) = f (idx m₀) := by
              simpa [Finsupp.sum_fintype] using hc
            rw [hm0, hrest, hc', neg_add_cancel]
          have := hlin g hsum m₀
          simp [g] at this
        obtain ⟨w₁, hw₁H, hw₁A⟩ := exists_dual_int_vec H₁ (hnot_in_span_other kA)
        obtain ⟨w₂, hw₂H, hw₂B⟩ := exists_dual_int_vec H₂ (hnot_in_span_other kB)
        have hS0_orth1 : ∀ i ∈ S₀, ∑ j : Fin N, r i j * w₁ j = 0 := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
          have hneA : (⟨k.val, by omega⟩ : Fin (d + 1)) ≠ kA := by
            intro h; have := congrArg Fin.val h; dsimp [kA] at this; omega
          have hmem : f (idx ⟨k.val, by omega⟩) ∈ H₁ :=
            Submodule.subset_span ⟨⟨⟨k.val, by omega⟩, hneA⟩, rfl⟩
          have hq : ∑ j : Fin N, (r (idx ⟨k.val, by omega⟩) j : ℚ) * (w₁ j : ℚ) = 0 := hw₁H _ hmem
          exact_mod_cast hq
        have hS0_orth2 : ∀ i ∈ S₀, ∑ j : Fin N, r i j * w₂ j = 0 := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
          have hneB : (⟨k.val, by omega⟩ : Fin (d + 1)) ≠ kB := by
            intro h; have := congrArg Fin.val h; dsimp [kB] at this; omega
          have hmem : f (idx ⟨k.val, by omega⟩) ∈ H₂ :=
            Submodule.subset_span ⟨⟨⟨k.val, by omega⟩, hneB⟩, rfl⟩
          have hq : ∑ j : Fin N, (r (idx ⟨k.val, by omega⟩) j : ℚ) * (w₂ j : ℚ) = 0 := hw₂H _ hmem
          exact_mod_cast hq
        let e11 : Fin 11 ≃ S₁ := (Fintype.equivFinOfCardEq (by simp [hS1_card])).symm
        let p : Fin 11 → Fin 2 → ℤ := fun a =>
          ![∑ j : Fin N, r (e11 a).1 j * w₁ j, ∑ j : Fin N, r (e11 a).1 j * w₂ j]
        have hp : ∀ a b : Fin 11, a ≠ b → p a 0 * p b 1 - p a 1 * p b 0 ≠ 0 := by
          intro a b hab hdet
          let i₁ : ι := (e11 a).1
          let i₂ : ι := (e11 b).1
          have hi₁S₁ : i₁ ∈ S₁ := (e11 a).2
          have hi₂S₁ : i₂ ∈ S₁ := (e11 b).2
          have hi₁R : i₁ ∈ R := (Finset.mem_sdiff.mp hi₁S₁).1
          have hi₂R : i₂ ∈ R := (Finset.mem_sdiff.mp hi₂S₁).1
          have hi₁not0 : i₁ ∉ S₀ := (Finset.mem_sdiff.mp hi₁S₁).2
          have hi₂not0 : i₂ ∉ S₀ := (Finset.mem_sdiff.mp hi₂S₁).2
          have hi12 : i₁ ≠ i₂ := fun h => hab (e11.injective (Subtype.ext h))
          have hdetQ : (p a 0 : ℚ) * (p b 1 : ℚ) - (p a 1 : ℚ) * (p b 0 : ℚ) = 0 := by
            exact_mod_cast hdet
          have hex_ab : ∃ (α β : ℚ), (α ≠ 0 ∨ β ≠ 0) ∧
              α * (p a 0 : ℚ) + β * (p b 0 : ℚ) = 0 ∧
              α * (p a 1 : ℚ) + β * (p b 1 : ℚ) = 0 := by
            by_cases ha0 : (p a 0 : ℚ) = 0
            · by_cases ha1 : (p a 1 : ℚ) = 0
              · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha0], by simp [ha1]⟩
              · refine ⟨-(p b 1 : ℚ), (p a 1 : ℚ), Or.inr ha1, ?_, by ring⟩
                linarith
            · refine ⟨-(p b 0 : ℚ), (p a 0 : ℚ), Or.inr ha0, by ring, ?_⟩
              linarith
          obtain ⟨α, β, hαβ, hdot1, hdot2⟩ := hex_ab
          let v : Fin N → ℚ := α • f i₁ + β • f i₂
          have hvV : v ∈ V := Submodule.add_mem V
            (Submodule.smul_mem V α (Submodule.subset_span ⟨i₁, hi₁R, rfl⟩))
            (Submodule.smul_mem V β (Submodule.subset_span ⟨i₂, hi₂R, rfl⟩))
          rw [← hidxSpan] at hvV
          rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hvV with ⟨c, hc⟩
          have hc' : ∑ k : Fin (d + 1), c k • f (idx k) = v := by
            simpa [Finsupp.sum_fintype] using hc
          have hv_dot1 : ∑ j : Fin N, v j * (w₁ j : ℚ) = 0 := by
            have h1 : ∀ j : Fin N, v j * (w₁ j : ℚ) =
                α * ((r i₁ j : ℚ) * (w₁ j : ℚ)) + β * ((r i₂ j : ℚ) * (w₁ j : ℚ)) := fun j => by
              simp [v, f]; ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hp1 : (p a 0 : ℚ) = ∑ j : Fin N, (r i₁ j : ℚ) * (w₁ j : ℚ) := by
              simp [p, i₁]
            have hp2 : (p b 0 : ℚ) = ∑ j : Fin N, (r i₂ j : ℚ) * (w₁ j : ℚ) := by
              simp [p, i₂]
            rw [← hp1, ← hp2]; exact hdot1
          have hv_dot2 : ∑ j : Fin N, v j * (w₂ j : ℚ) = 0 := by
            have h1 : ∀ j : Fin N, v j * (w₂ j : ℚ) =
                α * ((r i₁ j : ℚ) * (w₂ j : ℚ)) + β * ((r i₂ j : ℚ) * (w₂ j : ℚ)) := fun j => by
              simp [v, f]; ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hp1 : (p a 1 : ℚ) = ∑ j : Fin N, (r i₁ j : ℚ) * (w₂ j : ℚ) := by
              simp [p, i₁]
            have hp2 : (p b 1 : ℚ) = ∑ j : Fin N, (r i₂ j : ℚ) * (w₂ j : ℚ) := by
              simp [p, i₂]
            rw [← hp1, ← hp2]; exact hdot2
          have hcA : c kA = 0 := by
            have hsum_dot : ∑ j : Fin N, v j * (w₁ j : ℚ) =
                c kA * ∑ j : Fin N, f (idx kA) j * (w₁ j : ℚ) := by
              rw [← hc']
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              rw [Finset.sum_eq_single kA]
              · simp_rw [mul_assoc, ← Finset.mul_sum]
              · intro k _ hneA
                simp_rw [mul_assoc, ← Finset.mul_sum]
                have hmem : f (idx k) ∈ H₁ := Submodule.subset_span ⟨⟨k, hneA⟩, rfl⟩
                rw [hw₁H _ hmem, mul_zero]
              · intro h; exact absurd (Finset.mem_univ kA) h
            rw [hsum_dot] at hv_dot1
            exact (mul_eq_zero.mp hv_dot1).resolve_right hw₁A
          have hcB : c kB = 0 := by
            have hsum_dot : ∑ j : Fin N, v j * (w₂ j : ℚ) =
                c kB * ∑ j : Fin N, f (idx kB) j * (w₂ j : ℚ) := by
              rw [← hc']
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              rw [Finset.sum_eq_single kB]
              · simp_rw [mul_assoc, ← Finset.mul_sum]
              · intro k _ hneB
                simp_rw [mul_assoc, ← Finset.mul_sum]
                have hmem : f (idx k) ∈ H₂ := Submodule.subset_span ⟨⟨k, hneB⟩, rfl⟩
                rw [hw₂H _ hmem, mul_zero]
              · intro h; exact absurd (Finset.mem_univ kB) h
            rw [hsum_dot] at hv_dot2
            exact (mul_eq_zero.mp hv_dot2).resolve_right hw₂B
          have hv_in_S0 : v ∈ Submodule.span ℚ (f '' (S₀ : Set ι)) := by
            rw [← hc']
            refine Submodule.sum_mem _ fun k _ => ?_
            by_cases h1 : k = kA
            · subst h1; rw [hcA, zero_smul]; exact Submodule.zero_mem _
            · by_cases h2 : k = kB
              · subst h2; rw [hcB, zero_smul]; exact Submodule.zero_mem _
              · have hlt : k.val < d - 1 := by
                  have hklt := k.isLt
                  have h1' : k.val ≠ d - 1 := fun h => h1 (Fin.ext h)
                  have h2' : k.val ≠ d := fun h => h2 (Fin.ext h)
                  omega
                have hmemS0 : idx k ∈ S₀ :=
                  Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, rfl⟩
                exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx k, hmemS0, rfl⟩)
          let T : Finset ι := insert i₁ (insert i₂ S₀)
          have hTR : T ⊆ R := Finset.insert_subset_iff.mpr ⟨hi₁R, Finset.insert_subset_iff.mpr ⟨hi₂R, hS0sub⟩⟩
          have hTcard : T.card = d + 1 := by
            have hnot1 : i₁ ∉ insert i₂ S₀ := by
              simp [hi12, hi₁not0]
            rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hi₂not0, hS0_card]
            omega
          have hTdim : Module.finrank ℚ (Submodule.span ℚ (f '' (T : Set ι))) ≤ d := by
            rcases hαβ with hα | hβ
            · let U : Finset ι := insert i₂ S₀
              have hle : Submodule.span ℚ (f '' (T : Set ι)) ≤ Submodule.span ℚ (f '' (U : Set ι)) := by
                rw [Submodule.span_le]; rintro y ⟨i, hi, rfl⟩
                simp only [Finset.mem_coe, T, Finset.mem_insert] at hi
                rcases hi with rfl | hiU
                · have hfi₁ : f i₁ = α⁻¹ • v + (-(α⁻¹ * β)) • f i₂ := by
                    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
                    field_simp [hα]; ring
                  rw [hfi₁]
                  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
                  · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert i₂ S₀))) hv_in_S0
                  · exact Submodule.subset_span ⟨i₂, Finset.mem_insert_self i₂ S₀, rfl⟩
                · exact Submodule.subset_span ⟨i, Finset.mem_insert.mpr hiU, rfl⟩
              have h1 := Submodule.finrank_mono hle
              have h2 := finrank_span_image_le_card U f
              have hUcard : U.card = d := by rw [Finset.card_insert_of_notMem hi₂not0, hS0_card]; omega
              omega
            · let U : Finset ι := insert i₁ S₀
              have hle : Submodule.span ℚ (f '' (T : Set ι)) ≤ Submodule.span ℚ (f '' (U : Set ι)) := by
                rw [Submodule.span_le]; rintro y ⟨i, hi, rfl⟩
                simp only [Finset.mem_coe, T, Finset.mem_insert] at hi
                rcases hi with rfl | rfl | hiS0
                · exact Submodule.subset_span ⟨i₁, Finset.mem_insert_self i₁ S₀, rfl⟩
                · have hfi₂ : f i₂ = β⁻¹ • v + (-(β⁻¹ * α)) • f i₁ := by
                    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v]
                    field_simp [hβ]; ring
                  rw [hfi₂]
                  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
                  · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert i₁ S₀))) hv_in_S0
                  · exact Submodule.subset_span ⟨i₁, Finset.mem_insert_self i₁ S₀, rfl⟩
                · exact Submodule.subset_span ⟨i, Finset.mem_insert_of_mem hiS0, rfl⟩
              have h1 := Submodule.finrank_mono hle
              have h2 := finrank_span_image_le_card U f
              have hUcard : U.card = d := by rw [Finset.card_insert_of_notMem hi₁not0, hS0_card]; omega
              omega
          have := hno_dep T hTR hTdim
          omega
        -- 2D shift + Fubini reduction to eleven_rows_dim2_bound:
        let shift2 : Td 2 → Td N → Td N := fun s u j => u j + (w₁ j • s 0 + w₂ j • s 1)
        have hshift2 : ∀ s : Td 2, goodProb R r (fun _ => 0) =
            ∫ u : Td N, (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) (shift2 s u) := by
          intro s
          unfold goodProb
          exact (integral_add_right_eq_self (μ := (volume : Measure (Td N)))
            ((goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)))
            (fun j => w₁ j • s 0 + w₂ j • s 1)).symm
        have havg2 : goodProb R r (fun _ => 0) =
            ∫ s : Td 2, ∫ u : Td N, (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) (shift2 s u) := by
          have hconst : ∫ _ : Td 2, goodProb R r (fun _ => 0) = goodProb R r (fun _ => 0) := by simp
          rw [← hconst]
          exact integral_congr_ae (Filter.Eventually.of_forall hshift2)
        have hshift2_cont : Continuous (fun q : Td 2 × Td N => shift2 q.1 q.2) := by
          refine continuous_pi fun j => ?_
          change Continuous (fun q : Td 2 × Td N => q.2 j + (w₁ j • q.1 0 + w₂ j • q.1 1))
          fun_prop
        have hS_prod2 : MeasurableSet {q : Td 2 × Td N | shift2 q.1 q.2 ∈ goodEvent R r (fun _ => 0)} :=
          (measurableSet_goodEvent R r (fun _ => 0)).preimage hshift2_cont.measurable
        have hint_prod2 : Integrable (Function.uncurry fun (s : Td 2) (u : Td N) =>
            (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) (shift2 s u))
            ((volume : Measure (Td 2)).prod (volume : Measure (Td N))) := by
          have heq : (Function.uncurry fun (s : Td 2) (u : Td N) =>
              (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) (shift2 s u)) =
              ({q : Td 2 × Td N | shift2 q.1 q.2 ∈ goodEvent R r (fun _ => 0)}).indicator (fun _ => (1 : ℝ)) := by
            ext ⟨s, u⟩; by_cases h : shift2 s u ∈ goodEvent R r (fun _ => 0) <;> simp [h]
          rw [heq]
          exact (integrable_const (1 : ℝ)).indicator hS_prod2
        have hswap2 : goodProb R r (fun _ => 0) =
            ∫ u : Td N, ∫ s : Td 2, (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) (shift2 s u) := by
          rw [havg2, integral_integral_swap hint_prod2]
        have hdot_shift2 : ∀ (i : ι) (u : Td N) (s : Td 2),
            ∑ j : Fin N, r i j • (u j + (w₁ j • s 0 + w₂ j • s 1)) =
              (∑ j : Fin N, r i j • u j) +
                (∑ j : Fin N, r i j * w₁ j) • s 0 + (∑ j : Fin N, r i j * w₂ j) • s 1 := by
          intro i u s
          simp_rw [smul_add, Finset.sum_add_distrib, ← mul_zsmul]
          rw [Finset.sum_smul, Finset.sum_smul, add_assoc]
        have hinner2 : ∀ u : Td N,
            (9 / 400 : ℝ) * (goodEvent S₀ r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) u ≤
            ∫ s : Td 2, (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) (shift2 s u) := by
          intro u
          by_cases hu : u ∈ goodEvent S₀ r (fun _ => 0)
          · rw [Set.indicator_of_mem hu, mul_one]
            let b_u : Fin 11 → T1 := fun a => ∑ j : Fin N, r (e11 a).1 j • u j
            have h11 := eleven_rows_dim2_bound p hp b_u
            have hmono_s : ∀ s : Td 2,
                (goodEvent Finset.univ p b_u).indicator (fun _ => (1 : ℝ)) s ≤
                (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) (shift2 s u) := by
              intro s
              by_cases hs : s ∈ goodEvent Finset.univ p b_u
              · have hgood : shift2 s u ∈ goodEvent R r (fun _ => 0) := by
                  intro i hiR
                  change (∑ j : Fin N, r i j • (u j + (w₁ j • s 0 + w₂ j • s 1))) + 0 ∈ goodSetT
                  rw [add_zero, hdot_shift2]
                  by_cases hi0 : i ∈ S₀
                  · rw [hS0_orth1 i hi0, hS0_orth2 i hi0, zero_zsmul, zero_zsmul, add_zero, add_zero]
                    simpa [goodEvent] using hu i hi0
                  · have hiS₁ : i ∈ S₁ := Finset.mem_sdiff.mpr ⟨hiR, hi0⟩
                    let a : Fin 11 := e11.symm ⟨i, hiS₁⟩
                    have ha_eq : (e11 a).1 = i := by simp [a]
                    have hsa := hs a (Finset.mem_univ a)
                    have hrew : (∑ k : Fin 2, p a k • s k) + b_u a =
                        (∑ j : Fin N, r i j • u j) +
                          (∑ j : Fin N, r i j * w₁ j) • s 0 + (∑ j : Fin N, r i j * w₂ j) • s 1 := by
                      rw [Fin.sum_univ_two]
                      simp only [p, b_u, ha_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
                      abel
                    rw [← hrew]; exact hsa
                rw [Set.indicator_of_mem hs, Set.indicator_of_mem hgood]
              · rw [Set.indicator_of_notMem hs]
                exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
            have hint_rhs : Integrable (fun s : Td 2 =>
                (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) (shift2 s u)) volume := by
              have hcont_s : Continuous (fun s : Td 2 => shift2 s u) :=
                hshift2_cont.comp (continuous_id.prodMk continuous_const)
              have heq : (fun s : Td 2 => (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) (shift2 s u)) =
                  ({s : Td 2 | shift2 s u ∈ goodEvent R r (fun _ => 0)}).indicator (fun _ => (1 : ℝ)) := by
                ext s; by_cases h : shift2 s u ∈ goodEvent R r (fun _ => 0) <;> simp [h]
              rw [heq]
              exact integrable_indicator_one ((measurableSet_goodEvent R r (fun _ => 0)).preimage hcont_s.measurable)
            calc (9 / 400 : ℝ) ≤ goodProb Finset.univ p b_u := h11
              _ ≤ ∫ s : Td 2, (goodEvent R r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) (shift2 s u) :=
                  integral_mono (integrable_indicator_one (measurableSet_goodEvent Finset.univ p b_u))
                    hint_rhs hmono_s
          · rw [Set.indicator_of_notMem hu, mul_zero]
            exact integral_nonneg fun s => Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have houter2 : (9 / 400 : ℝ) * goodProb S₀ r (fun _ => 0) ≤ goodProb R r (fun _ => 0) := by
          rw [hswap2]
          have h1 : (9 / 400 : ℝ) * goodProb S₀ r (fun _ => 0) =
              ∫ u : Td N, (9 / 400 : ℝ) * (goodEvent S₀ r (fun _ => 0)).indicator (fun _ => (1 : ℝ)) u := by
            unfold goodProb; rw [integral_const_mul]
          rw [h1]
          exact integral_mono
            ((integrable_indicator_one (measurableSet_goodEvent S₀ r (fun _ => 0))).const_mul _)
            hint_prod2.swap.integral_prod_left
            hinner2
        have hS0_prob : (9 / 10 : ℝ) ^ d ≤ goodProb S₀ r (fun _ => 0) := by
          by_cases hd1_eq : d = 1
          · subst hd1_eq
            have hS0_emp : S₀ = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [hS0_emp, goodProb_empty]
            norm_num
          · have hd2 : 1 ≤ d - 1 := by omega
            have hS0_dim : Module.finrank ℚ
                (Submodule.span ℚ ((fun i => fun j : Fin N => (r i j : ℚ)) '' (S₀ : Set ι))) = d - 1 := by
              let g : Fin (d - 1) → (Fin N → ℚ) := fun k => f (idx ⟨k.val, by omega⟩)
              have hrange : Set.range g = (fun i => fun j : Fin N => (r i j : ℚ)) '' (S₀ : Set ι) := by
                ext y; constructor
                · rintro ⟨k, rfl⟩
                  exact ⟨idx ⟨k.val, by omega⟩, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, rfl⟩
                · rintro ⟨i, hi, rfl⟩
                  rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
                  exact ⟨k, rfl⟩
              rw [← hrange]
              have hindg : LinearIndependent ℚ g :=
                hidxInd.comp (fun k : Fin (d - 1) => ⟨k.val, by omega⟩)
                  (fun k₁ k₂ h => Fin.ext (by simpa using congrArg Fin.val h))
              let W0 : Submodule ℚ (Fin N → ℚ) := Submodule.span ℚ (Set.range g)
              have hsp0 : ∀ z (hz : z ∈ W0),
                  (⟨z, hz⟩ : W0) ∈ Submodule.span ℚ (Set.range fun k : Fin (d - 1) =>
                    (⟨g k, Submodule.subset_span ⟨k, rfl⟩⟩ : W0)) := by
                intro z hz
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
                · rintro w ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩
                · exact Submodule.zero_mem _
                · intro a b ha hb iha ihb; exact Submodule.add_mem _ iha ihb
                · intro q a ha iha; exact Submodule.smul_mem _ q iha
              have hb0 : Module.Basis (Fin (d - 1)) ℚ W0 :=
                Module.Basis.mk
                  (v := fun k : Fin (d - 1) => (⟨g k, Submodule.subset_span ⟨k, rfl⟩⟩ : W0))
                  (LinearIndependent.of_comp W0.subtype hindg)
                  (fun ⟨y, hy⟩ _ => hsp0 y hy)
              simpa using (Module.finrank_eq_card_basis hb0)
            have hflag := arbitrary_phase_flag_bound (d - 1) S₀ r (fun _ => 0) hd2
              (fun i hi => hne i (hS0sub hi)) hS0_dim (by omega)
            rw [hS0_card] at hflag
            have hsimp : (9 / 10 : ℝ) ^ (d - 1 - 1) * (((9 + ((d - 1 : ℕ) : ℝ)) - ((d - 1 : ℕ) : ℝ)) / 10) =
                (9 / 10 : ℝ) ^ (d - 1) := by
              rw [show (9 + ((d - 1 : ℕ) : ℝ) - ((d - 1 : ℕ) : ℝ)) / 10 = (9 / 10 : ℝ) by ring,
                ← pow_succ, show d - 1 - 1 + 1 = d - 1 by omega]
            rw [hsimp] at hflag
            have hle_pow : (9 / 10 : ℝ) ^ d ≤ (9 / 10 : ℝ) ^ (d - 1) := by
              have hnn : 0 ≤ (9 / 10 : ℝ) ^ (d - 1) := by positivity
              calc (9 / 10 : ℝ) ^ d
                  = (9 / 10 : ℝ) ^ ((d - 1) + 1) := by congr 1; omega
                _ = (9 / 10 : ℝ) ^ (d - 1) * (9 / 10 : ℝ) := pow_succ _ _
                _ ≤ (9 / 10 : ℝ) ^ (d - 1) := by nlinarith
            exact le_trans hle_pow hflag
        rw [show d + 1 - 1 = d by omega]
        nlinarith [hS0_prob, houter2]

lemma case2_subtorus_bound {d : ℕ} (hd10 : 10 ≤ d) (hd19 : d ≤ 19)
    (A : Fin 19 → Fin d → ℤ) (hrows : ∀ i : Fin 19, (fun j => A i j) ≠ 0)
    (hrank : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i : Fin 19 => fun j : Fin d => (A i j : ℚ)))) = d) :
    (9 / 10 : ℝ) ^ 9 * (9 / 400 : ℝ) ≤ goodProb Finset.univ A (fun _ => 0) := by
  by_cases hd : d = 10
  · subst hd
    have hdim : Module.finrank ℚ
        (Submodule.span ℚ ((fun i : Fin 19 => fun j : Fin 10 => (A i j : ℚ)) ''
          ((Finset.univ : Finset (Fin 19)) : Set (Fin 19)))) = 10 := by
      rw [Finset.coe_univ, Set.image_univ]; exact hrank
    have h := zero_phase_subtorus_bound 10 Finset.univ A (by norm_num) (fun i _ => hrows i) hdim (by simp)
    simpa using h
  · have hd11 : 11 ≤ d := by omega
    have h1 := case1_subtorus_bound hd11 hd19 A hrows hrank (fun _ => 0)
    have hcmp : (9 / 10 : ℝ) ^ 9 * (9 / 400 : ℝ) ≤ (9 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ) := by norm_num
    exact le_trans hcmp h1

lemma lower_density_of_subtorus_bound (v : Fin 19 → ℝ) (hv : ∀ i, v i ≠ 0)
    (a : Fin 19 → ℝ) (M : ℕ) (hM : 1 ≤ M) {d : ℕ} (A : Fin 19 → Fin d → ℤ)
    (hrel : ∀ h : Fin 19 → ℤ, (∀ i, (h i).natAbs ≤ 2 * (M - 1)) →
      ((∀ j : Fin d, ∑ i : Fin 19, h i * A i j = 0) ↔ (∑ i : Fin 19, (h i : ℝ) * v i = 0)))
    (L c ε : ℝ) (hε : 0 < ε)
    (hL : L ≤ ∫ u : Td d, gSmooth M (fun i => (∑ j : Fin d, A i j • u j) + (a i : T1)))
    (hc : c + 2 * ε ≤ L - 19 * (7 / (16 * (M : ℝ)))) :
    ∃ ε' T₀ : ℝ, 0 < ε' ∧ 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      (c + ε') * T ≤ (MeasureTheory.volume
        {t ∈ Set.Icc (0 : ℝ) T | ∀ i, 1 / 20 ≤ rho (t * v i + a i)}).toReal := by
  let I_sub : ℝ := ∫ u : Td d, gSmooth M (fun i => (∑ j : Fin d, A i j • u j) + (a i : T1))
  have ht_g : Filter.Tendsto
      (fun T : ℝ => (1 / T) * ∫ t in (0 : ℝ)..T, gSmooth M (fun i => ((t * v i + a i : ℝ) : T1)))
      Filter.atTop (nhds I_sub) := by
    have h1 := tendsto_gSmooth_time_avg M hM v a
    have h2 := integral_gSmooth_subtorus M hM A a
    have heq : (∑ h ∈ boxH (2 * (M - 1)),
        (if (∑ i : Fin 19, (h i : ℝ) * v i) = 0 then
          ((∏ i : Fin 19, psiHat M (h i)) * ∏ i : Fin 19, fourier (h i) (a i : T1)).re else 0)) = I_sub := by
      rw [show I_sub = _ from h2]
      apply Finset.sum_congr rfl; intro h hh
      have hiff := hrel h ((mem_boxH_iff (2 * (M - 1)) h).mp hh)
      by_cases h0 : (∑ i : Fin 19, (h i : ℝ) * v i) = 0
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h0 hn),
          ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr h0) hn)]
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h0),
          ite_eq_right_iff.mpr (fun hp => absurd (hiff.mp hp) h0)]
    rwa [heq] at h1
  let f_bad : T1 → ℝ := fun z => badSetT.indicator (fun _ => psi M z) z
  have hf_meas : Measurable f_bad :=
    (continuous_psi M hM).measurable.indicator measurableSet_badSetT
  have hf0 : ∀ z : T1, 0 ≤ f_bad z := fun z => Set.indicator_nonneg (fun _ _ => psi_nonneg M hM _) z
  have hf1 : ∀ z : T1, f_bad z ≤ 1 := fun z => by
    by_cases h : z ∈ badSetT
    · simp [f_bad, h, psi_le_one M hM z]
    · simp [f_bad, h]
  have ht_bad : Filter.Tendsto
      (fun T : ℝ => ∑ i : Fin 19, (1 / T) * ∫ t in (0 : ℝ)..T, f_bad ((t * v i + a i : ℝ) : T1))
      Filter.atTop (nhds (∑ _i : Fin 19, ∫ z : T1, f_bad z)) :=
    tendsto_sum_finset Finset.univ
      (fun i T => (1 / T) * ∫ t in (0 : ℝ)..T, f_bad ((t * v i + a i : ℝ) : T1))
      (fun _ => ∫ z : T1, f_bad z)
      (fun i _ => tendsto_periodic_time_avg f_bad hf_meas hf0 hf1 (v i) (a i) (hv i))
  have ht_diff := ht_g.sub ht_bad
  have hlim_ge : c + 2 * ε ≤ I_sub - ∑ _i : Fin 19, ∫ z : T1, f_bad z := by
    have hsum_le : ∑ _i : Fin 19, ∫ z : T1, f_bad z ≤ 19 * (7 / (16 * (M : ℝ))) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (integral_bad_psi_le M hM) (by norm_num)
    linarith
  rw [Metric.tendsto_atTop] at ht_diff
  obtain ⟨T₁, hT₁⟩ := ht_diff ε hε
  refine ⟨ε, max 1 T₁, hε, lt_of_lt_of_le zero_lt_one (le_max_left 1 T₁), fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left 1 T₁) hT
  have hTpos : 0 < T := by linarith
  have hdist := hT₁ T (le_trans (le_max_right 1 T₁) hT)
  rw [Real.dist_eq] at hdist
  have hF_ge : c + ε ≤
      (1 / T) * (∫ t in (0 : ℝ)..T, gSmooth M (fun i => ((t * v i + a i : ℝ) : T1))) -
        ∑ i : Fin 19, (1 / T) * ∫ t in (0 : ℝ)..T, f_bad ((t * v i + a i : ℝ) : T1) := by
    have := (abs_lt.mp hdist).1
    linarith
  let G_set : Set ℝ := {t : ℝ | ∀ i : Fin 19, 1 / 20 ≤ rho (t * v i + a i)}
  have hG_meas : MeasurableSet G_set := by
    have heq : G_set = ⋂ i : Fin 19, {t : ℝ | ((t * v i + a i : ℝ) : T1) ∈ goodSetT} := by
      ext t
      simp only [Set.mem_iInter]
      exact forall_congr' fun _ => Iff.rfl
    rw [heq]
    refine MeasurableSet.iInter fun i => ?_
    have hc_t : Continuous (fun t : ℝ => ((t * v i + a i : ℝ) : T1)) :=
      QuotientAddGroup.continuous_mk.comp (by fun_prop)
    exact measurableSet_goodSetT.preimage hc_t.measurable
  have hpt_t : ∀ t : ℝ,
      gSmooth M (fun i => ((t * v i + a i : ℝ) : T1)) -
        ∑ i : Fin 19, f_bad ((t * v i + a i : ℝ) : T1) ≤
      G_set.indicator (fun _ => (1 : ℝ)) t := by
    intro t
    have hsub := gSmooth_sub_good_le M hM (fun i => ((t * v i + a i : ℝ) : T1))
    have hind : (if ∀ i : Fin 19, ((t * v i + a i : ℝ) : T1) ∈ goodSetT then (1 : ℝ) else 0) =
        G_set.indicator (fun _ => (1 : ℝ)) t := by
      have hiff : (∀ i : Fin 19, ((t * v i + a i : ℝ) : T1) ∈ goodSetT) ↔ t ∈ G_set :=
        forall_congr' fun _ => Iff.rfl
      by_cases h : t ∈ G_set
      · rw [Set.indicator_of_mem h, ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr h) hn)]
      · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr (fun hp => absurd (hiff.mp hp) h)]
    rw [hind] at hsub
    linarith
  have hint_g : IntervalIntegrable
      (fun t : ℝ => gSmooth M (fun i => ((t * v i + a i : ℝ) : T1))) volume 0 T := by
    have hc_g : Continuous (fun t : ℝ => gSmooth M (fun i => ((t * v i + a i : ℝ) : T1))) := by
      unfold gSmooth
      have hc_i : ∀ i : Fin 19, Continuous (fun t : ℝ => psi M ((t * v i + a i : ℝ) : T1)) := fun i =>
        (continuous_psi M hM).comp (QuotientAddGroup.continuous_mk.comp (by fun_prop))
      fun_prop
    exact hc_g.intervalIntegrable 0 T
  have hint_f : ∀ i : Fin 19, IntervalIntegrable
      (fun t : ℝ => f_bad ((t * v i + a i : ℝ) : T1)) volume 0 T := by
    intro i
    rw [intervalIntegrable_iff]
    have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) T)) :=
      ⟨by simp [Real.volume_uIoc]⟩
    have hm : Measurable (fun t : ℝ => f_bad ((t * v i + a i : ℝ) : T1)) :=
      hf_meas.comp (QuotientAddGroup.continuous_mk.measurable.comp (by fun_prop))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hf1 _)
  have hint_sum : IntervalIntegrable
      (fun t : ℝ => ∑ i : Fin 19, f_bad ((t * v i + a i : ℝ) : T1)) volume 0 T :=
    intervalIntegrable_sum_finset Finset.univ _ 0 T (fun i _ => hint_f i)
  have hint_G : IntervalIntegrable (G_set.indicator (fun _ => (1 : ℝ))) volume 0 T := by
    rw [intervalIntegrable_iff]
    have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) T)) :=
      ⟨by simp [Real.volume_uIoc]⟩
    exact (integrable_const (1 : ℝ)).indicator hG_meas
  have hmono_int : (∫ t in (0 : ℝ)..T, gSmooth M (fun i => ((t * v i + a i : ℝ) : T1))) -
      ∑ i : Fin 19, ∫ t in (0 : ℝ)..T, f_bad ((t * v i + a i : ℝ) : T1) ≤
      ∫ t in (0 : ℝ)..T, G_set.indicator (fun _ => (1 : ℝ)) t := by
    rw [← intervalIntegral_sum_finset Finset.univ _ 0 T (fun i _ => hint_f i),
      ← intervalIntegral.integral_sub hint_g hint_sum]
    exact intervalIntegral.integral_mono_on hTpos.le (hint_g.sub hint_sum) hint_G (fun t _ => hpt_t t)
  have hG_int_eq : ∫ t in (0 : ℝ)..T, G_set.indicator (fun _ => (1 : ℝ)) t =
      (MeasureTheory.volume (Set.Ioc (0 : ℝ) T ∩ G_set)).toReal := by
    rw [intervalIntegral.integral_of_le hTpos.le,
      MeasureTheory.integral_indicator hG_meas,
      Measure.restrict_restrict hG_meas,
      setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    rfl
  have hvol_le : (MeasureTheory.volume (Set.Ioc (0 : ℝ) T ∩ G_set)).toReal ≤
      (MeasureTheory.volume {t ∈ Set.Icc (0 : ℝ) T | ∀ i, 1 / 20 ≤ rho (t * v i + a i)}).toReal := by
    refine ENNReal.toReal_mono ?_ (measure_mono ?_)
    · exact measure_ne_top_of_subset (fun t ht => ht.1) (by simp [Real.volume_Icc])
    · intro t ⟨ht1, ht2⟩
      exact ⟨Set.Ioc_subset_Icc_self ht1, ht2⟩
  have hFT : ((1 / T) * (∫ t in (0 : ℝ)..T, gSmooth M (fun i => ((t * v i + a i : ℝ) : T1))) -
      ∑ i : Fin 19, (1 / T) * ∫ t in (0 : ℝ)..T, f_bad ((t * v i + a i : ℝ) : T1)) * T =
      (∫ t in (0 : ℝ)..T, gSmooth M (fun i => ((t * v i + a i : ℝ) : T1))) -
      ∑ i : Fin 19, ∫ t in (0 : ℝ)..T, f_bad ((t * v i + a i : ℝ) : T1) := by
    rw [← Finset.mul_sum, ← mul_sub]
    field_simp [hTpos.ne']
  calc (c + ε) * T
      ≤ ((1 / T) * (∫ t in (0 : ℝ)..T, gSmooth M (fun i => ((t * v i + a i : ℝ) : T1))) -
          ∑ i : Fin 19, (1 / T) * ∫ t in (0 : ℝ)..T, f_bad ((t * v i + a i : ℝ) : T1)) * T :=
        mul_le_mul_of_nonneg_right hF_ge hTpos.le
    _ = (∫ t in (0 : ℝ)..T, gSmooth M (fun i => ((t * v i + a i : ℝ) : T1))) -
          ∑ i : Fin 19, ∫ t in (0 : ℝ)..T, f_bad ((t * v i + a i : ℝ) : T1) := hFT
    _ ≤ ∫ t in (0 : ℝ)..T, G_set.indicator (fun _ => (1 : ℝ)) t := hmono_int
    _ = (MeasureTheory.volume (Set.Ioc (0 : ℝ) T ∩ G_set)).toReal := hG_int_eq
    _ ≤ (MeasureTheory.volume {t ∈ Set.Icc (0 : ℝ) T | ∀ i, 1 / 20 ≤ rho (t * v i + a i)}).toReal := hvol_le

lemma main_theorem_proof :
    ∀ v : Fin 19 → ℝ, (∀ i, v i ≠ 0) →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    let rank : ℕ → ℕ := fun H =>
      Module.finrank ℚ (Submodule.span ℚ
        ((fun h : Fin 19 → ℤ => fun i => (h i : ℚ)) ''
          {h : Fin 19 → ℤ | (∀ i, (h i).natAbs ≤ H) ∧ (∑ i, (h i : ℝ) * v i) = 0}))
    let dense : (Fin 19 → ℝ) → ℝ → Prop := fun a c =>
      ∃ ε T₀ : ℝ, 0 < ε ∧ 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
        (c + ε) * T ≤ (MeasureTheory.volume
          {t ∈ Set.Icc (0 : ℝ) T | ∀ i, 1 / 20 ≤ ρ (t * v i + a i)}).toReal
    (rank 838 ≤ 8 → ∀ a, dense a (93927 / 100000000)) ∧
      (rank 6798 ≤ 9 → dense (fun _ => 0) (33460 / 100000000)) := by
  intro v hv
  dsimp only
  constructor
  · intro hrank a
    have hex : ∃ (d : ℕ) (A : Fin 19 → Fin d → ℤ),
        11 ≤ d ∧ d ≤ 19 ∧
        (∀ h : Fin 19 → ℤ, (∀ i, (h i).natAbs ≤ 838) →
          ((∀ j : Fin d, ∑ i : Fin 19, h i * A i j = 0) ↔ (∑ i : Fin 19, (h i : ℝ) * v i = 0))) ∧
        (∀ i : Fin 19, (fun j : Fin d => A i j) ≠ 0) ∧
        Module.finrank ℚ
          (Submodule.span ℚ (Set.range (fun i : Fin 19 => fun j : Fin d => (A i j : ℚ)))) = d := by
      obtain ⟨A, hrel, hrows, hArank⟩ := exists_orth_matrix v hv 838
      exact ⟨_, A, by omega, by omega, hrel, hrows, hArank⟩
    obtain ⟨d, A, hd11, hd19, hrel, hrows, hArank⟩ := hex
    have hsub_ge : (9 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ) ≤
        ∫ u : Td d, gSmooth 420 (fun i => (∑ j : Fin d, A i j • u j) + (a i : T1)) := by
      rw [integral_gSmooth_eq_avg_good 420 (by norm_num) A a]
      have hconst : (9 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ) =
          ∫ y : Td 19, ((9 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ)) * ∏ i : Fin 19, fejerKernel 420 (y i) := by
        rw [integral_const_mul]
        change _ = _ * ∫ y : Td 19, ∏ i : Fin 19, fejerKernel 420 (y i) ∂(Measure.pi fun _ => volume)
        rw [integral_fintype_prod_eq_prod]
        simp [integral_fejerKernel 420 (by norm_num)]
      rw [hconst]
      have hKcont : Continuous (fun y : Td 19 => ∏ i : Fin 19, fejerKernel 420 (y i)) := by
        have : ∀ i : Fin 19, Continuous (fun y : Td 19 => fejerKernel 420 (y i)) := fun i =>
          (continuous_fejerKernel 420).comp (continuous_apply i)
        fun_prop
      have hKint : Integrable (fun y : Td 19 => ∏ i : Fin 19, fejerKernel 420 (y i)) volume :=
        hKcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hFmeas : Measurable (fun y : Td 19 => goodProb Finset.univ A (fun i => (a i : T1) + y i)) := by
        let S2 : Set (Td 19 × Td d) :=
          {p | ∀ i : Fin 19, (∑ j : Fin d, A i j • p.2 j) + ((a i : T1) + p.1 i) ∈ goodSetT}
        have hSmeas : MeasurableSet S2 := by
          have : S2 = ⋂ i : Fin 19,
              {p : Td 19 × Td d | (∑ j : Fin d, A i j • p.2 j) + ((a i : T1) + p.1 i) ∈ goodSetT} := by
            ext p; simp [S2]
          rw [this]
          refine MeasurableSet.iInter fun i => ?_
          have hc : Continuous (fun p : Td 19 × Td d =>
              (∑ j : Fin d, A i j • p.2 j) + ((a i : T1) + p.1 i)) := by fun_prop
          exact measurableSet_goodSetT.preimage hc.measurable
        have heq : (fun y : Td 19 => goodProb Finset.univ A (fun i => (a i : T1) + y i)) =
            fun y : Td 19 => ∫ u : Td d, S2.indicator (fun _ => (1 : ℝ)) (y, u) := by
          ext y; unfold goodProb
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          have hiff : u ∈ goodEvent Finset.univ A (fun i => (a i : T1) + y i) ↔ (y, u) ∈ S2 := by
            simp [goodEvent, S2]
          by_cases h : u ∈ goodEvent Finset.univ A (fun i => (a i : T1) + y i)
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.mpr h'))]
        rw [heq]
        exact (stronglyMeasurable_const.indicator hSmeas).integral_prod_right'.measurable
      have hint_rhs : Integrable (fun y : Td 19 =>
          goodProb Finset.univ A (fun i => (a i : T1) + y i) * ∏ i : Fin 19, fejerKernel 420 (y i)) volume := by
        refine Integrable.mono' hKint (hFmeas.mul hKcont.measurable).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y => ?_)
        have hKnn : 0 ≤ ∏ i : Fin 19, fejerKernel 420 (y i) :=
          Finset.prod_nonneg fun i _ => fejerKernel_nonneg 420 (by norm_num) _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (goodProb_nonneg _ _ _) hKnn)]
        exact mul_le_of_le_one_left hKnn (goodProb_le_one Finset.univ A (fun i => (a i : T1) + y i))
      refine integral_mono (hKint.const_mul _) hint_rhs fun y => ?_
      exact mul_le_mul_of_nonneg_right
        (case1_subtorus_bound hd11 hd19 A hrows hArank (fun i => (a i : T1) + y i))
        (Finset.prod_nonneg fun i _ => fejerKernel_nonneg 420 (by norm_num) _)
    exact lower_density_of_subtorus_bound v hv a 420 (by norm_num) A hrel
      ((9 / 10 : ℝ) ^ 10 * (1 / 10 : ℝ)) (93927 / 100000000) (1 / 1000) (by norm_num)
      hsub_ge (by norm_num)
  · intro hrank
    have hex : ∃ (d : ℕ) (A : Fin 19 → Fin d → ℤ),
        10 ≤ d ∧ d ≤ 19 ∧
        (∀ h : Fin 19 → ℤ, (∀ i, (h i).natAbs ≤ 6798) →
          ((∀ j : Fin d, ∑ i : Fin 19, h i * A i j = 0) ↔ (∑ i : Fin 19, (h i : ℝ) * v i = 0))) ∧
        (∀ i : Fin 19, (fun j : Fin d => A i j) ≠ 0) ∧
        Module.finrank ℚ
          (Submodule.span ℚ (Set.range (fun i : Fin 19 => fun j : Fin d => (A i j : ℚ)))) = d := by
      obtain ⟨A, hrel, hrows, hArank⟩ := exists_orth_matrix v hv 6798
      exact ⟨_, A, by omega, by omega, hrel, hrows, hArank⟩
    obtain ⟨d, A, hd10, hd19, hrel, hrows, hArank⟩ := hex
    have hgp := case2_subtorus_bound hd10 hd19 A hrows hArank
    have hdiff := integral_good_sub_gSmooth_zero_le 3400 (by norm_num) A hrows
    have hsub_ge : (9 / 10 : ℝ) ^ 9 * (9 / 400 : ℝ) - 19 * (7 / (16 * (3400 : ℝ))) ≤
        ∫ u : Td d, gSmooth 3400 (fun i => (∑ j : Fin d, A i j • u j) + ((0 : ℝ) : T1)) := by
      linarith
    exact lower_density_of_subtorus_bound v hv (fun _ => 0) 3400 (by norm_num) A hrel
      ((9 / 10 : ℝ) ^ 9 * (9 / 400 : ℝ) - 19 * (7 / (16 * (3400 : ℝ))))
      (33460 / 100000000) (1 / 1000) (by norm_num)
      hsub_ge (by norm_num)

end Conjectures.LonelyRunner.ShortRelationsLowerDensityProof
