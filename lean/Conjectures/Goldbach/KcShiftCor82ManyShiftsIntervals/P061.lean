import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P042
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P040

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.SDSum.
Source SHA256 de162945fdbd82559887087e66a46464de65b6a0425a7d2c805be5316570561e; Git blob ef6d4310863197b8876a759ca01009e24caa4cee.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Block 3 of the minor-arc reduction (`SDSumStmt`, the second half of (I.10.5)):
`Σ_D s_D^(1 - 1/(2R)) ≤ 80` with `s_D = κ_J #C_D / (D Y)`.  A product `c ∈ C_D` has
`D Y / 2 ≤ c ≤ 8 D Y` (from `D Y M₁ ≤ c b ≤ 2 c M₁`), so `s_D ≤ 8 κ_J Σ_(c ∈ C_D) 1/c`, each `c`
lies in at most five of the `C_D`, and `κ_J Σ_c 1/c ≤ 1` (the product bound, forked from
KcThm26.MinRed.prodCard_sum_inv_le with the marks of the shift).  So `Σ_D s_D ≤ 40`, and
Hölder's inequality gives the bound, since the number of scales is at most `2R`. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII
namespace C2Red

open KcThm26.MinRed (squarefree_prod_distinct_primes prod_le_prod_nonneg holder_sum_rpow)
open Classical

open Classical in
/-- `(m!)^k ∑ 1/c ≤ V^m` over products `c` of `m` distinct marks from each `P i`. -/
lemma prodCard_sum_inv_le_shift {x : ℝ} {N : ℤ} {k m M : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j)) :
    let P := markSet x N k lam
    let V := Vmass x N k lam
    let isProdCard := fun (c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧ c = ∏ i, ∏ p ∈ S i, p
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 M).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤ V ^ m := by
  classical
  intro P V isProdCard
  set Jp : Finset (Fin k) := Finset.univ with hJpdef
  have hJp_card : Jp.card = k := by rw [hJpdef, Finset.card_univ, Fintype.card_fin]
  have hsingle : ∀ j ∈ Jp,
      (Nat.factorial m : ℝ) *
        ∑ S ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (∑ p ∈ P j, (1 : ℝ) / (p : ℝ)) ^ m := by
    intro j _
    have hgen : ∀ (n : ℕ) (A : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ A, 0 ≤ f x) →
        (Nat.factorial n : ℝ) * ∑ S ∈ A.powersetCard n, ∏ x ∈ S, f x ≤ (∑ x ∈ A, f x) ^ n := by
      intro n
      induction n with
      | zero =>
        intro A f _
        simp [Finset.powersetCard_zero]
      | succ r ih =>
        intro A f hf
        have hstep :
            ((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x ≤
              (∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x := by
          have h1 : ((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x =
              ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, ∏ y ∈ S, f y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hS).2]
          rw [h1]
          have h2 : ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, ∏ y ∈ S, f y =
              ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, f x * ∏ y ∈ S.erase x, f y := by
            refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mul_prod_erase S f hx]
          rw [h2]
          let dom := (A.powersetCard (r + 1)).sigma (fun S => S)
          have hsigma : ∑ S ∈ A.powersetCard (r + 1), ∑ x ∈ S, f x * ∏ y ∈ S.erase x, f y =
              ∑ u ∈ dom, f u.2 * ∏ y ∈ u.1.erase u.2, f y :=
            (Finset.sum_sigma (A.powersetCard (r + 1)) (fun S => S)
              (fun u => f u.2 * ∏ y ∈ u.1.erase u.2, f y)).symm
          rw [hsigma]
          have hprod : (∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ y ∈ T, f y =
              ∑ p ∈ A ×ˢ A.powersetCard r, f p.1 * ∏ y ∈ p.2, f y := by
            rw [Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
          rw [hprod]
          let g : (Σ _ : Finset ℕ, ℕ) → ℕ × Finset ℕ := fun u => (u.2, u.1.erase u.2)
          have hinj : Set.InjOn g (dom : Set _) := by
            intro u₁ hu₁ u₂ hu₂ heq
            rcases Finset.mem_sigma.mp hu₁ with ⟨_, hx1⟩
            rcases Finset.mem_sigma.mp hu₂ with ⟨_, hx2⟩
            have hfst : u₁.2 = u₂.2 := congrArg Prod.fst heq
            have hsnd : u₁.1.erase u₁.2 = u₂.1.erase u₂.2 := congrArg Prod.snd heq
            have hS : u₁.1 = u₂.1 := by
              calc u₁.1 = insert u₁.2 (u₁.1.erase u₁.2) := (Finset.insert_erase hx1).symm
                _ = insert u₂.2 (u₂.1.erase u₂.2) := by rw [hsnd, hfst]
                _ = u₂.1 := Finset.insert_erase hx2
            cases u₁; cases u₂; simp only at hS hfst; subst hS; subst hfst; rfl
          have hsub : dom.image g ⊆ A ×ˢ A.powersetCard r := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
            rcases Finset.mem_sigma.mp hu with ⟨hS, hxS⟩
            rcases Finset.mem_powersetCard.mp hS with ⟨hSA, hScard⟩
            refine Finset.mem_product.mpr ⟨hSA hxS, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
            · exact Finset.Subset.trans (Finset.erase_subset _ _) hSA
            · rw [Finset.card_erase_of_mem hxS, hScard]; omega
          calc
            ∑ u ∈ dom, f u.2 * ∏ y ∈ u.1.erase u.2, f y
                = ∑ p ∈ dom.image g, f p.1 * ∏ y ∈ p.2, f y :=
                  (Finset.sum_image (f := fun p : ℕ × Finset ℕ => f p.1 * ∏ y ∈ p.2, f y) hinj).symm
            _ ≤ ∑ p ∈ A ×ˢ A.powersetCard r, f p.1 * ∏ y ∈ p.2, f y :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
                    rcases Finset.mem_product.mp hp with ⟨hxA, hT⟩
                    exact mul_nonneg (hf p.1 hxA)
                      (Finset.prod_nonneg fun y hy => hf y ((Finset.mem_powersetCard.mp hT).1 hy))
        rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
        calc
          ((r + 1 : ℕ) : ℝ) * ((Nat.factorial r : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x)
              = (Nat.factorial r : ℝ) * (((r + 1 : ℕ) : ℝ) * ∑ S ∈ A.powersetCard (r + 1), ∏ x ∈ S, f x) := by ring
          _ ≤ (Nat.factorial r : ℝ) * ((∑ x ∈ A, f x) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (∑ x ∈ A, f x) * ((Nat.factorial r : ℝ) * ∑ T ∈ A.powersetCard r, ∏ x ∈ T, f x) := by ring
          _ ≤ (∑ x ∈ A, f x) * (∑ x ∈ A, f x) ^ r :=
                mul_le_mul_of_nonneg_left (ih A f hf) (Finset.sum_nonneg hf)
          _ = (∑ x ∈ A, f x) ^ (r + 1) := by rw [pow_succ']
    have hres := hgen m (P j) (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
    convert hres using 2
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => (one_div (p : ℝ)).symm
  let piSet := Jp.pi (fun j => (P j).powersetCard m)
  have hsum_c :
      ∑ c ∈ (Finset.Icc 1 M).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤
        ∏ j ∈ Jp, ∑ T ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    let toPi : ℕ → (j : Fin k) → j ∈ Jp → Finset ℕ :=
      fun c j _ => c.primeFactors.filter (fun p => p ∈ P j)
    have hprod_eq : ∀ c ∈ (Finset.Icc 1 M).filter isProdCard,
        toPi c ∈ piSet ∧ c = ∏ j ∈ Jp.attach, ∏ p ∈ toPi c j.1 j.2, p := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨S, hS, hc_eq⟩
      have hpf_c : c.primeFactors = Jp.biUnion S := by
        rw [hc_eq]
        have hpos : ∀ j ∈ Jp, (∏ p ∈ S j, p) ≠ 0 := fun j hj =>
          (Finset.prod_pos fun p hp =>
            (HA.mem_markSet.mp ((Finset.mem_powersetCard.mp (hS j)).1 hp)).2.1.pos).ne'
        have hpf_prod : ∀ s : Finset (Fin k), (∀ j ∈ s, (∏ p ∈ S j, p) ≠ 0) →
            (∏ j ∈ s, ∏ p ∈ S j, p).primeFactors = s.biUnion (fun j => (∏ p ∈ S j, p).primeFactors) := by
          intro s
          induction s using Finset.induction with
          | empty => intro _; simp
          | @insert j₀ s hj₀ ih =>
            intro hs_pos
            have hj₀_pos : (∏ p ∈ S j₀, p) ≠ 0 := hs_pos j₀ (Finset.mem_insert_self _ _)
            have hs_pos' : ∀ j ∈ s, (∏ p ∈ S j, p) ≠ 0 := fun j hj => hs_pos j (Finset.mem_insert_of_mem hj)
            have hprod_s_pos : (∏ j ∈ s, ∏ p ∈ S j, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs_pos'
            rw [Finset.prod_insert hj₀, Nat.primeFactors_mul hj₀_pos hprod_s_pos, ih hs_pos', Finset.biUnion_insert]
        rw [hpf_prod Jp hpos]
        refine Finset.biUnion_congr rfl fun j hj => ?_
        have hsq := squarefree_prod_distinct_primes (S j) id
          (fun p hp => (HA.mem_markSet.mp ((Finset.mem_powersetCard.mp (hS j)).1 hp)).2.1)
          (Set.injOn_id _)
        simpa using hsq.2
      have hrec : ∀ j (hj : j ∈ Jp), toPi c j hj = S j := by
        intro j hj
        ext p
        simp only [toPi, Finset.mem_filter, hpf_c, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨j', hj', hpj'⟩, hpin⟩
          have heq : j' = j := by
            by_contra hne
            have h1 := (Finset.mem_powersetCard.mp (hS j')).1 hpj'
            exact Finset.disjoint_left.mp (hdisj j' j hne) h1 hpin
          rwa [heq] at hpj'
        · intro hpj
          exact ⟨⟨j, hj, hpj⟩, (Finset.mem_powersetCard.mp (hS j)).1 hpj⟩
      refine ⟨Finset.mem_pi.mpr fun j hj => by rw [hrec j hj]; exact hS j, ?_⟩
      conv_lhs => rw [hc_eq]
      rw [← Finset.prod_attach Jp]
      refine Finset.prod_congr rfl fun j _ => by rw [hrec j.1 j.2]
    let valPi : ((j : Fin k) → j ∈ Jp → Finset ℕ) → ℝ :=
      fun S => ∏ j ∈ Jp.attach, (1 : ℝ) / ((∏ p ∈ S j.1 j.2, p : ℕ) : ℝ)
    have hsum_pi :
        ∑ S ∈ piSet, valPi S =
          ∏ j ∈ Jp, ∑ T ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      simp only [valPi, piSet, Finset.prod_sum]
    have hinj : Set.InjOn toPi (((Finset.Icc 1 M).filter isProdCard : Finset ℕ) : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [(hprod_eq c₁ hc₁).2, (hprod_eq c₂ hc₂).2, heq]
    have hsub_pi : ((Finset.Icc 1 M).filter isProdCard).image toPi ⊆ piSet := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨c, hc, rfl⟩
      exact (hprod_eq c hc).1
    calc
      ∑ c ∈ (Finset.Icc 1 M).filter isProdCard, (1 : ℝ) / (c : ℝ)
          = ∑ c ∈ (Finset.Icc 1 M).filter isProdCard, valPi (toPi c) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have heq := (hprod_eq c hc).2
            conv_lhs => rw [heq]
            simp only [valPi, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      _ = ∑ S ∈ ((Finset.Icc 1 M).filter isProdCard).image toPi, valPi S :=
            (Finset.sum_image (f := valPi) hinj).symm
      _ ≤ ∑ S ∈ piSet, valPi S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pi fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ j ∈ Jp, ∑ T ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := hsum_pi
  calc
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 M).filter isProdCard, (1 : ℝ) / (c : ℝ)
        ≤ ((Nat.factorial m : ℝ) ^ k) *
            ∏ j ∈ Jp, ∑ T ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_c (by positivity)
    _ = ∏ j ∈ Jp, ((Nat.factorial m : ℝ) *
          ∑ T ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hJp_card]
    _ ≤ ∏ j ∈ Jp, (∑ p ∈ P j, (1 : ℝ) / (p : ℝ)) ^ m :=
          prod_le_prod_nonneg (fun _ _ => by positivity) hsingle
    _ = V ^ m := by rw [Finset.prod_pow]; rfl


/-- `κ_J Σ 1/c ≤ 1` over the products of `J + 1` marks from each `P i`. -/
lemma kappa_sum_inv_le {x : ℝ} {N : ℤ} {k J M : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j)) :
    kappaJ x N k lam J *
      ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)), (1 : ℝ) / (c : ℝ) ≤ 1 := by
  have h := prodCard_sum_inv_le_shift (x := x) (N := N) (k := k) (m := J + 1) (M := M)
    (lam := lam) hdisj
  have h' : ((Nat.factorial (J + 1) : ℝ) ^ k) *
      ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)), (1 : ℝ) / (c : ℝ) ≤
        Vmass x N k lam ^ (J + 1) := by
    refine le_trans (le_of_eq ?_) h
    congr 2
  have hV0 : 0 ≤ Vmass x N k lam ^ (J + 1) := pow_nonneg (HA.Vmass_nonneg x N k lam) _
  unfold kappaJ
  rcases eq_or_lt_of_le hV0 with h0 | hpos
  · rw [← h0, div_zero, zero_mul]; norm_num
  · rw [div_mul_eq_mul_div, div_le_one hpos]
    exact h'

/-- A product `c` belongs to at most five of the sets `C_D`. -/
lemma card_scales_le (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J Y M₁ b : ℕ) (hM₁ : 1 ≤ M₁)
    (hb : b ≤ 2 * M₁) (Dy : Finset ℕ) (c : ℕ) :
    (Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b)).card ≤ 5 := by
  set S := Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b) with hS
  have hmem : ∀ r ∈ S, c ≤ 8 * 2 ^ r * Y ∧ 2 ^ r * Y ≤ 2 * c := by
    intro r hr
    have hc := (Finset.mem_filter.mp hr).2
    unfold CsetD at hc
    obtain ⟨hI, -, hcb⟩ := Finset.mem_filter.mp hc
    refine ⟨(Finset.mem_Icc.mp hI).2, ?_⟩
    have h1 : c * b ≤ c * (2 * M₁) := Nat.mul_le_mul_left c hb
    have h2 : 2 ^ r * Y * M₁ ≤ 2 * c * M₁ := by
      calc 2 ^ r * Y * M₁ ≤ c * b := hcb
        _ ≤ c * (2 * M₁) := h1
        _ = 2 * c * M₁ := by ring
    exact Nat.le_of_mul_le_mul_right h2 hM₁
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  · set r₀ := S.min' hne
    have hr₀ := hmem r₀ (S.min'_mem hne)
    have hsub : S ⊆ Finset.Icc r₀ (r₀ + 4) := by
      intro r hr
      refine Finset.mem_Icc.mpr ⟨S.min'_le r hr, ?_⟩
      have h := hmem r hr
      have hY : 0 < Y := by
        rcases Nat.eq_zero_or_pos Y with h0 | h0
        · exfalso
          have := hr₀.1
          rw [h0, mul_zero] at this
          have h2 := h.2
          have hc0 : c = 0 := by omega
          have := (Finset.mem_filter.mp hr).2
          unfold CsetD at this
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp this).1).1
          omega
        · exact h0
      have h16 : 2 ^ r * Y ≤ 2 ^ (r₀ + 4) * Y := by
        calc 2 ^ r * Y ≤ 2 * c := h.2
          _ ≤ 2 * (8 * 2 ^ r₀ * Y) := Nat.mul_le_mul_left 2 hr₀.1
          _ = 2 ^ (r₀ + 4) * Y := by ring
      have h' : 2 ^ r ≤ 2 ^ (r₀ + 4) := Nat.le_of_mul_le_mul_right h16 hY
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h'
    calc S.card ≤ (Finset.Icc r₀ (r₀ + 4)).card := Finset.card_le_card hsub
      _ = 5 := by rw [Nat.card_Icc]; omega

/-- `2 R ≥ L^ϱ`. -/
lemma two_Rpar_ge (x ϱ : ℝ) (hϱ : 0 ≤ ϱ) (hL : 1 ≤ Real.log x) :
    Real.log x ^ ϱ ≤ 2 * (Rpar x ϱ : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := ϱ * Real.log (Real.log x) / Real.log 2 with ht
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hϱ (Real.log_nonneg hL)) hlog2.le
  have hfl : t ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast; exact (Nat.lt_floor_add_one t).le
  have e1 : Real.log x ^ ϱ = (2 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by norm_num), ht]
    field_simp
  have e2 : 2 * (Rpar x ϱ : ℝ) = (2 : ℝ) ^ (((⌊t⌋₊ + 1 : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    unfold Rpar
    push_cast
    rw [pow_succ]
    ring
  rw [e1, e2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl

theorem ev_rpow' (a p q : ℝ) (hpq : p < q) :
    ∀ᶠ u : ℝ in Filter.atTop, a * u ^ p ≤ u ^ q := by
  filter_upwards [Filter.eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < q - p)).eventually_ge_atTop a] with u hu ha
  have h : u ^ q = u ^ (q - p) * u ^ p := by rw [← Real.rpow_add hu]; congr 1; ring
  rw [h]
  exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hu.le _)

set_option maxHeartbeats 1000000 in
theorem sdSum : SDSumStmt := by
  intro θ₂ ι ϱ B₀ k hθ0 hθ1 hι hϱι hϱ1 hB hk N hN
  set K : ℝ := 9 + 8 * (k : ℝ) with hK
  have hev : ∀ᶠ u : ℝ in Filter.atTop, 2 ≤ u ∧ K * u ^ (ι + θ₂) ≤ u ^ ϱ :=
    (Filter.eventually_ge_atTop _).and (ev_rpow' _ _ _ (by linarith))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨80, by norm_num, max 3 (Real.exp L₀), le_max_left _ _, ?_⟩
  intro x hx lam hF Y M₁ b hY hAY hM₁ hb
  have hx0 : 0 < x := by linarith [le_max_left 3 (Real.exp L₀)]
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact (le_max_right _ _).trans hx
  obtain ⟨hL2, hpoly⟩ := hL₀ _ hLge
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith
  have hB0 : (0 : ℝ) < B₀ := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  set J := Jpar x ι with hJ
  set R := Rpar x ϱ with hR
  set Dy := DyadicR x ι lam Y with hDy
  set T := Nat.log 2 ((4 * Y) ^ (2 * J)) with hT
  set κ := kappaJ x N k lam J with hκ
  have hκ0 : 0 ≤ κ := by
    rw [hκ]; unfold kappaJ
    exact div_nonneg (by positivity) (pow_nonneg (HA.Vmass_nonneg x N k lam) _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hRpos : (0 : ℝ) < 2 * (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith
  set s : ℕ → ℝ := fun r =>
    κ * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) / (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) with hs
  have hs0 : ∀ r, 0 ≤ s r := fun r => by
    simp only [hs]; positivity
  -- step 1: `s_r ≤ 8 κ Σ_(c ∈ C_r) 1/c`
  have hstep1 : ∀ r, s r ≤ 8 * κ * ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
    intro r
    have hDY : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) := by
      have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      have : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      positivity
    have hcard : ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) / (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) ≤
        8 * ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      unfold CsetD at hc
      obtain ⟨hI, -⟩ := Finset.mem_filter.mp hc
      obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hI
      have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
      have hc8' : (c : ℝ) ≤ 8 * (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) := by
        have : ((c : ℕ) : ℝ) ≤ ((8 * 2 ^ r * Y : ℕ) : ℝ) := by exact_mod_cast hc8
        push_cast at this ⊢; linarith
      rw [Nat.cast_one, div_le_iff₀ hDY]
      rw [show 8 * (1 / (c : ℝ)) * (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) =
        (8 * (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) / (c : ℝ) by ring, le_div_iff₀ hcpos]
      linarith
    calc s r = κ * (((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) := by simp only [hs]; ring
      _ ≤ κ * (8 * ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard hκ0
      _ = _ := by ring
  -- step 2: the sum over the scales
  set M := 8 * 2 ^ T * Y with hM
  have hsubC : ∀ r ∈ Dy, CsetD x N k lam J (2 ^ r) Y M₁ b ⊆
      (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)) := by
    intro r hr c hc
    have hrT : r ≤ T := by
      have := (Finset.mem_filter.mp hr).1
      rw [Finset.mem_range] at this
      exact Nat.lt_succ_iff.mp this
    unfold CsetD at hc
    obtain ⟨hI, hp, -⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, ?_⟩, hp⟩
    have : 2 ^ r ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hrT
    calc c ≤ 8 * 2 ^ r * Y := hc8
      _ ≤ 8 * 2 ^ T * Y := by gcongr
  set U := Dy.biUnion (fun r => CsetD x N k lam J (2 ^ r) Y M₁ b) with hU
  have hswap : ∑ r ∈ Dy, ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) =
      ∑ c ∈ U, ∑ r ∈ Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b),
        (1 : ℝ) / (c : ℝ) := by
    refine Finset.sum_comm' ?_
    intro r c
    simp only [hU, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hr, hc⟩; exact ⟨⟨hr, hc⟩, r, hr, hc⟩
    · rintro ⟨⟨hr, hc⟩, -⟩; exact ⟨hr, hc⟩
  have hsum2 : ∑ r ∈ Dy, ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) ≤
      5 * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)), (1 : ℝ) / (c : ℝ) := by
    rw [hswap, Finset.mul_sum]
    have hUsub : U ⊆ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)) := by
      intro c hc
      obtain ⟨r, hr, hcr⟩ := Finset.mem_biUnion.mp hc
      exact hsubC r hr hcr
    calc ∑ c ∈ U, ∑ r ∈ Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b),
          (1 : ℝ) / (c : ℝ)
        ≤ ∑ c ∈ U, 5 * ((1 : ℝ) / (c : ℝ)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have h5 : ((Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b)).card : ℝ) ≤ 5 := by
            exact_mod_cast card_scales_le x N k lam J Y M₁ b hM₁ hb Dy c
          exact mul_le_mul_of_nonneg_right h5 (by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ => by positivity
  have hsum : ∑ r ∈ Dy, s r ≤ 40 := by
    have hkS := kappa_sum_inv_le (M := M) (J := J) hdisj
    calc ∑ r ∈ Dy, s r ≤ ∑ r ∈ Dy, 8 * κ *
          ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) :=
          Finset.sum_le_sum fun r _ => hstep1 r
      _ = 8 * κ * ∑ r ∈ Dy, ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 8 * κ * (5 * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)),
            (1 : ℝ) / (c : ℝ)) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = 40 * (κ * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)),
            (1 : ℝ) / (c : ℝ)) := by ring
      _ ≤ 40 * 1 := mul_le_mul_of_nonneg_left hkS (by norm_num)
      _ = 40 := by ring
  -- step 3: the number of scales
  have hcardDy : (Dy.card : ℝ) ≤ 2 * (R : ℝ) := by
    obtain ⟨a, ha⟩ := hAY
    have hYa : (Y : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
      have h1 := HA.AY_le_exp hF hB0 hL1 ha
      have h2 : (Y : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast (HA.AY_facts hF hB0 hL1 ha).1.1
      linarith
    have hDyT : (Dy.card : ℝ) ≤ (T : ℝ) + 1 := by
      have : Dy.card ≤ T + 1 := by
        calc Dy.card ≤ (Finset.range (T + 1)).card := Finset.card_filter_le _ _
          _ = T + 1 := Finset.card_range _
      exact_mod_cast this
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hTlog : (T : ℝ) * Real.log 2 ≤ 2 * (J : ℝ) * Real.log (4 * (Y : ℝ)) := by
      have hpos : (4 * Y) ^ (2 * J) ≠ 0 := by positivity
      have h1 : 2 ^ T ≤ (4 * Y) ^ (2 * J) := Nat.pow_log_le_self 2 hpos
      have h2 : ((2 ^ T : ℕ) : ℝ) ≤ (((4 * Y) ^ (2 * J) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 := Real.log_le_log (by positivity) h2
      push_cast at h3
      rw [Real.log_pow, Real.log_pow] at h3
      push_cast at h3
      linarith
    have hJL : (J : ℝ) ≤ L ^ ι := by
      rw [hJ]; unfold Jpar
      exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
    have hlog4Y : Real.log (4 * (Y : ℝ)) ≤ 2 + 2 * (k : ℝ) * L ^ θ₂ := by
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
      rw [Real.log_mul (by norm_num) hY0.ne']
      have h4 : Real.log 4 ≤ 2 := by
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [this]; linarith [Real.log_two_lt_d9]
      have h5 : Real.log (Y : ℝ) ≤ 2 * (k : ℝ) * L ^ θ₂ := by
        rw [Real.log_le_iff_le_exp hY0]; exact hYa
      linarith
    have hLι : 1 ≤ L ^ ι := Real.one_le_rpow hL1.le hι.le
    have hLθ : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1.le hθ0.le
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
    have hT2 : (T : ℝ) ≤ 4 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) := by
      have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
      have h1 : (T : ℝ) * (1 / 2) ≤ 2 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) := by
        calc (T : ℝ) * (1 / 2) ≤ (T : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2.le hT0
          _ ≤ 2 * (J : ℝ) * Real.log (4 * (Y : ℝ)) := hTlog
          _ ≤ 2 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) :=
              mul_le_mul_of_nonneg_left hlog4Y (by positivity)
      linarith
    have hprod : L ^ (ι + θ₂) = L ^ ι * L ^ θ₂ := Real.rpow_add (by linarith) _ _
    have hpow : (T : ℝ) + 1 ≤ K * L ^ (ι + θ₂) := by
      rw [hprod, hK]
      have h1 : 4 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) ≤
          4 * L ^ ι * (2 + 2 * (k : ℝ) * L ^ θ₂) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e : 4 * L ^ ι * (2 + 2 * (k : ℝ) * L ^ θ₂) =
          8 * L ^ ι + 8 * (k : ℝ) * (L ^ ι * L ^ θ₂) := by ring
      have hP1 : L ^ ι ≤ L ^ ι * L ^ θ₂ := by
        have := mul_le_mul_of_nonneg_left hLθ (by linarith : (0 : ℝ) ≤ L ^ ι)
        linarith
      have hP2 : 1 ≤ L ^ ι * L ^ θ₂ := by linarith
      have e2 : (9 + 8 * (k : ℝ)) * (L ^ ι * L ^ θ₂) =
          9 * (L ^ ι * L ^ θ₂) + 8 * (k : ℝ) * (L ^ ι * L ^ θ₂) := by ring
      rw [e2]
      linarith
    have h2R := two_Rpar_ge x ϱ (by linarith) hL1.le
    linarith
  have hDyR : (Dy.card : ℝ) ^ (1 / (2 * (R : ℝ))) ≤ 2 := by
    have h1 : (Dy.card : ℝ) ≤ (2 : ℝ) ^ (2 * (R : ℝ)) := by
      refine hcardDy.trans ?_
      have : (2 * R : ℕ) < 2 ^ (2 * R) := Nat.lt_two_pow_self
      have h' : ((2 * R : ℕ) : ℝ) ≤ ((2 ^ (2 * R) : ℕ) : ℝ) := by exact_mod_cast this.le
      push_cast at h'
      rw [show (2 : ℝ) ^ (2 * (R : ℝ)) = (2 : ℝ) ^ ((2 * R : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact h'
    calc (Dy.card : ℝ) ^ (1 / (2 * (R : ℝ))) ≤ ((2 : ℝ) ^ (2 * (R : ℝ))) ^ (1 / (2 * (R : ℝ))) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hRpos.ne', Real.rpow_one]
  -- step 4: Hölder
  have hθ01 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) ∧ 1 - 1 / (2 * (R : ℝ)) ≤ 1 := by
    have : 1 / (2 * (R : ℝ)) ≤ 1 := by
      rw [div_le_one hRpos]
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (2 * (R : ℝ)) by positivity]⟩
  have hH := holder_sum_rpow Dy s (fun _ => (1 : ℝ)) (fun r _ => hs0 r) (fun _ _ => zero_le_one) hR1
  simp only [Real.one_rpow, mul_one, Finset.sum_const, nsmul_eq_mul] at hH
  have hS40 : (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤ 40 := by
    calc (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤ (40 : ℝ) ^ (1 - 1 / (2 * (R : ℝ))) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun r _ => hs0 r) hsum hθ01.1
      _ ≤ (40 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ01.2
      _ = 40 := Real.rpow_one _
  calc ∑ r ∈ Dy, (s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤
        (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) * (Dy.card : ℝ) ^ (1 / (2 * (R : ℝ))) :=
        hH
    _ ≤ 40 * 2 := by
        exact mul_le_mul hS40 hDyR (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
    _ = 80 := by norm_num

/- The same scale-sum proof with its shift-independent choices exposed. -/
set_option maxHeartbeats 1000000 in
theorem sdSum_uniform_allN : (∀ (θ₂ ι ϱ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
    2 ≤ B₀ → 1 ≤ k →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
  ∀ Y M₁ b : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty → 1 ≤ M₁ → b ≤ 2 * M₁ →
    ∑ r ∈ DyadicR x ι lam Y,
      (kappaJ x N k lam (Jpar x ι) *
          ((CsetD x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ C') := by
  intro θ₂ ι ϱ B₀ k hθ0 hθ1 hι hϱι hϱ1 hB hk
  set K : ℝ := 9 + 8 * (k : ℝ) with hK
  have hev : ∀ᶠ u : ℝ in Filter.atTop, 2 ≤ u ∧ K * u ^ (ι + θ₂) ≤ u ^ ϱ :=
    (Filter.eventually_ge_atTop _).and (ev_rpow' _ _ _ (by linarith))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨80, by norm_num, max 3 (Real.exp L₀), le_max_left _ _, ?_⟩
  intro x hx N hN lam hF Y M₁ b hY hAY hM₁ hb
  have hx0 : 0 < x := by linarith [le_max_left 3 (Real.exp L₀)]
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact (le_max_right _ _).trans hx
  obtain ⟨hL2, hpoly⟩ := hL₀ _ hLge
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith
  have hB0 : (0 : ℝ) < B₀ := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  set J := Jpar x ι with hJ
  set R := Rpar x ϱ with hR
  set Dy := DyadicR x ι lam Y with hDy
  set T := Nat.log 2 ((4 * Y) ^ (2 * J)) with hT
  set κ := kappaJ x N k lam J with hκ
  have hκ0 : 0 ≤ κ := by
    rw [hκ]; unfold kappaJ
    exact div_nonneg (by positivity) (pow_nonneg (HA.Vmass_nonneg x N k lam) _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hRpos : (0 : ℝ) < 2 * (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith
  set s : ℕ → ℝ := fun r =>
    κ * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) / (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) with hs
  have hs0 : ∀ r, 0 ≤ s r := fun r => by
    simp only [hs]; positivity
  -- step 1: `s_r ≤ 8 κ Σ_(c ∈ C_r) 1/c`
  have hstep1 : ∀ r, s r ≤ 8 * κ * ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
    intro r
    have hDY : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) := by
      have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      have : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      positivity
    have hcard : ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) / (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) ≤
        8 * ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      unfold CsetD at hc
      obtain ⟨hI, -⟩ := Finset.mem_filter.mp hc
      obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hI
      have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc1
      have hc8' : (c : ℝ) ≤ 8 * (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) := by
        have : ((c : ℕ) : ℝ) ≤ ((8 * 2 ^ r * Y : ℕ) : ℝ) := by exact_mod_cast hc8
        push_cast at this ⊢; linarith
      rw [Nat.cast_one, div_le_iff₀ hDY]
      rw [show 8 * (1 / (c : ℝ)) * (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) =
        (8 * (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) / (c : ℝ) by ring, le_div_iff₀ hcpos]
      linarith
    calc s r = κ * (((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) := by simp only [hs]; ring
      _ ≤ κ * (8 * ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard hκ0
      _ = _ := by ring
  -- step 2: the sum over the scales
  set M := 8 * 2 ^ T * Y with hM
  have hsubC : ∀ r ∈ Dy, CsetD x N k lam J (2 ^ r) Y M₁ b ⊆
      (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)) := by
    intro r hr c hc
    have hrT : r ≤ T := by
      have := (Finset.mem_filter.mp hr).1
      rw [Finset.mem_range] at this
      exact Nat.lt_succ_iff.mp this
    unfold CsetD at hc
    obtain ⟨hI, hp, -⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, ?_⟩, hp⟩
    have : 2 ^ r ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hrT
    calc c ≤ 8 * 2 ^ r * Y := hc8
      _ ≤ 8 * 2 ^ T * Y := by gcongr
  set U := Dy.biUnion (fun r => CsetD x N k lam J (2 ^ r) Y M₁ b) with hU
  have hswap : ∑ r ∈ Dy, ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) =
      ∑ c ∈ U, ∑ r ∈ Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b),
        (1 : ℝ) / (c : ℝ) := by
    refine Finset.sum_comm' ?_
    intro r c
    simp only [hU, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hr, hc⟩; exact ⟨⟨hr, hc⟩, r, hr, hc⟩
    · rintro ⟨⟨hr, hc⟩, -⟩; exact ⟨hr, hc⟩
  have hsum2 : ∑ r ∈ Dy, ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) ≤
      5 * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)), (1 : ℝ) / (c : ℝ) := by
    rw [hswap, Finset.mul_sum]
    have hUsub : U ⊆ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)) := by
      intro c hc
      obtain ⟨r, hr, hcr⟩ := Finset.mem_biUnion.mp hc
      exact hsubC r hr hcr
    calc ∑ c ∈ U, ∑ r ∈ Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b),
          (1 : ℝ) / (c : ℝ)
        ≤ ∑ c ∈ U, 5 * ((1 : ℝ) / (c : ℝ)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have h5 : ((Dy.filter (fun r => c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b)).card : ℝ) ≤ 5 := by
            exact_mod_cast card_scales_le x N k lam J Y M₁ b hM₁ hb Dy c
          exact mul_le_mul_of_nonneg_right h5 (by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ => by positivity
  have hsum : ∑ r ∈ Dy, s r ≤ 40 := by
    have hkS := kappa_sum_inv_le (M := M) (J := J) hdisj
    calc ∑ r ∈ Dy, s r ≤ ∑ r ∈ Dy, 8 * κ *
          ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) :=
          Finset.sum_le_sum fun r _ => hstep1 r
      _ = 8 * κ * ∑ r ∈ Dy, ∑ c ∈ CsetD x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 8 * κ * (5 * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)),
            (1 : ℝ) / (c : ℝ)) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = 40 * (κ * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCard x N k lam (J + 1)),
            (1 : ℝ) / (c : ℝ)) := by ring
      _ ≤ 40 * 1 := mul_le_mul_of_nonneg_left hkS (by norm_num)
      _ = 40 := by ring
  -- step 3: the number of scales
  have hcardDy : (Dy.card : ℝ) ≤ 2 * (R : ℝ) := by
    obtain ⟨a, ha⟩ := hAY
    have hYa : (Y : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
      have h1 := HA.AY_le_exp hF hB0 hL1 ha
      have h2 : (Y : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast (HA.AY_facts hF hB0 hL1 ha).1.1
      linarith
    have hDyT : (Dy.card : ℝ) ≤ (T : ℝ) + 1 := by
      have : Dy.card ≤ T + 1 := by
        calc Dy.card ≤ (Finset.range (T + 1)).card := Finset.card_filter_le _ _
          _ = T + 1 := Finset.card_range _
      exact_mod_cast this
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hTlog : (T : ℝ) * Real.log 2 ≤ 2 * (J : ℝ) * Real.log (4 * (Y : ℝ)) := by
      have hpos : (4 * Y) ^ (2 * J) ≠ 0 := by positivity
      have h1 : 2 ^ T ≤ (4 * Y) ^ (2 * J) := Nat.pow_log_le_self 2 hpos
      have h2 : ((2 ^ T : ℕ) : ℝ) ≤ (((4 * Y) ^ (2 * J) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 := Real.log_le_log (by positivity) h2
      push_cast at h3
      rw [Real.log_pow, Real.log_pow] at h3
      push_cast at h3
      linarith
    have hJL : (J : ℝ) ≤ L ^ ι := by
      rw [hJ]; unfold Jpar
      exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
    have hlog4Y : Real.log (4 * (Y : ℝ)) ≤ 2 + 2 * (k : ℝ) * L ^ θ₂ := by
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
      rw [Real.log_mul (by norm_num) hY0.ne']
      have h4 : Real.log 4 ≤ 2 := by
        have : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [this]; linarith [Real.log_two_lt_d9]
      have h5 : Real.log (Y : ℝ) ≤ 2 * (k : ℝ) * L ^ θ₂ := by
        rw [Real.log_le_iff_le_exp hY0]; exact hYa
      linarith
    have hLι : 1 ≤ L ^ ι := Real.one_le_rpow hL1.le hι.le
    have hLθ : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1.le hθ0.le
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
    have hT2 : (T : ℝ) ≤ 4 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) := by
      have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
      have h1 : (T : ℝ) * (1 / 2) ≤ 2 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) := by
        calc (T : ℝ) * (1 / 2) ≤ (T : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2.le hT0
          _ ≤ 2 * (J : ℝ) * Real.log (4 * (Y : ℝ)) := hTlog
          _ ≤ 2 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) :=
              mul_le_mul_of_nonneg_left hlog4Y (by positivity)
      linarith
    have hprod : L ^ (ι + θ₂) = L ^ ι * L ^ θ₂ := Real.rpow_add (by linarith) _ _
    have hpow : (T : ℝ) + 1 ≤ K * L ^ (ι + θ₂) := by
      rw [hprod, hK]
      have h1 : 4 * (J : ℝ) * (2 + 2 * (k : ℝ) * L ^ θ₂) ≤
          4 * L ^ ι * (2 + 2 * (k : ℝ) * L ^ θ₂) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e : 4 * L ^ ι * (2 + 2 * (k : ℝ) * L ^ θ₂) =
          8 * L ^ ι + 8 * (k : ℝ) * (L ^ ι * L ^ θ₂) := by ring
      have hP1 : L ^ ι ≤ L ^ ι * L ^ θ₂ := by
        have := mul_le_mul_of_nonneg_left hLθ (by linarith : (0 : ℝ) ≤ L ^ ι)
        linarith
      have hP2 : 1 ≤ L ^ ι * L ^ θ₂ := by linarith
      have e2 : (9 + 8 * (k : ℝ)) * (L ^ ι * L ^ θ₂) =
          9 * (L ^ ι * L ^ θ₂) + 8 * (k : ℝ) * (L ^ ι * L ^ θ₂) := by ring
      rw [e2]
      linarith
    have h2R := two_Rpar_ge x ϱ (by linarith) hL1.le
    linarith
  have hDyR : (Dy.card : ℝ) ^ (1 / (2 * (R : ℝ))) ≤ 2 := by
    have h1 : (Dy.card : ℝ) ≤ (2 : ℝ) ^ (2 * (R : ℝ)) := by
      refine hcardDy.trans ?_
      have : (2 * R : ℕ) < 2 ^ (2 * R) := Nat.lt_two_pow_self
      have h' : ((2 * R : ℕ) : ℝ) ≤ ((2 ^ (2 * R) : ℕ) : ℝ) := by exact_mod_cast this.le
      push_cast at h'
      rw [show (2 : ℝ) ^ (2 * (R : ℝ)) = (2 : ℝ) ^ ((2 * R : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact h'
    calc (Dy.card : ℝ) ^ (1 / (2 * (R : ℝ))) ≤ ((2 : ℝ) ^ (2 * (R : ℝ))) ^ (1 / (2 * (R : ℝ))) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hRpos.ne', Real.rpow_one]
  -- step 4: Hölder
  have hθ01 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) ∧ 1 - 1 / (2 * (R : ℝ)) ≤ 1 := by
    have : 1 / (2 * (R : ℝ)) ≤ 1 := by
      rw [div_le_one hRpos]
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (2 * (R : ℝ)) by positivity]⟩
  have hH := holder_sum_rpow Dy s (fun _ => (1 : ℝ)) (fun r _ => hs0 r) (fun _ _ => zero_le_one) hR1
  simp only [Real.one_rpow, mul_one, Finset.sum_const, nsmul_eq_mul] at hH
  have hS40 : (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤ 40 := by
    calc (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤ (40 : ℝ) ^ (1 - 1 / (2 * (R : ℝ))) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun r _ => hs0 r) hsum hθ01.1
      _ ≤ (40 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ01.2
      _ = 40 := Real.rpow_one _
  calc ∑ r ∈ Dy, (s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤
        (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) * (Dy.card : ℝ) ^ (1 / (2 * (R : ℝ))) :=
        hH
    _ ≤ 40 * 2 := by
        exact mul_le_mul hS40 hDyR (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
    _ = 80 := by norm_num

end C2Red
end KcShiftTII

end
end SourcePart001

