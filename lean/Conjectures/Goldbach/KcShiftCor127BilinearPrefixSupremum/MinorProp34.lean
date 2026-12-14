import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Assemble
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.SDSum
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem51
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem52
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.Defs

/-!
# Proposition 3.4 (minor arcs) and dyadic scale sum `sdSum127` for Corollary 12.7

Proves:
1. `KcShiftCor127.sdSum127 : KcShiftCor127.SDSum127Stmt`
2. `KcShiftCor127.prop34_127_of_blocks` assembling `Prop34_127Stmt` from
   `Excise127Stmt`, `L93Sabs127Stmt`, `SDSum127Stmt`, `MinBad127Stmt`,
   `MinTransfer127Stmt`, `MinContr127Stmt` with optional roughness `ζβ ∈ {0, ζ}`.
-/

namespace KcShiftCor127

open Finset Complex Filter KcShiftTII KcShiftTII.C2Red KcShiftSharp KcShiftReg KcThm26.MinRed
open Classical

/-! ## Section 1: Basic `markSetR` / `AYR` / `stateSetR` bridge helpers -/

private lemma mem_markSetR_p34_127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {i : Fin k} {ℓ : ℕ} :
    ℓ ∈ markSetR x N k lam i ↔
      (1 ≤ ℓ ∧ ℓ ≤ Nat.floor (5 * x) + N.natAbs) ∧ Nat.Prime ℓ ∧
        Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧
        ¬ (ℓ ∣ N.natAbs) := by
  unfold markSetR
  rw [Finset.mem_filter, Finset.mem_Icc]

private lemma VmassR_nonneg127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) :
    0 ≤ VmassR x N k lam :=
  Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private lemma AYR_subset_AY_p34_127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} {Y : ℕ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x) (hY : 1 ≤ Y) :
    AYR x N k lam Y ⊆ AY x N k lam Y := by
  intro a ha
  obtain ⟨haI, haR⟩ := Finset.mem_filter.mp ha
  have ha1 : 1 ≤ a := le_trans hY (Finset.mem_Icc.mp haI).1
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  exact Finset.mem_filter.mpr ⟨haI, ((inAR_iff_inA_coprime hdisj ha1).mp haR).1⟩

private lemma isProdCard_of_isProdCardR127 {x : ℝ} {N : ℤ} {k m c : ℕ} {lam : ℕ → ℝ}
    (hc : isProdCardR x N k lam m c) : isProdCard x N k lam m c := by
  rcases hc with ⟨S, hS, rfl⟩
  refine ⟨S, fun i => ?_, rfl⟩
  have h1 := Finset.mem_powersetCard.mp (hS i)
  refine Finset.mem_powersetCard.mpr ⟨h1.1.trans ?_, h1.2⟩
  rw [markSetR_eq_filter]
  exact Finset.filter_subset _ _

private lemma isProdCardR_coprime_N127 {x : ℝ} {N : ℤ} {k m c : ℕ} {lam : ℕ → ℝ}
    (hc : isProdCardR x N k lam m c) : Nat.Coprime c N.natAbs := by
  rcases hc with ⟨S, hS, rfl⟩
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun p hp => ?_
  have hpM := mem_markSetR_p34_127.mp ((Finset.mem_powersetCard.mp (hS i)).1 hp)
  exact hpM.2.1.coprime_iff_not_dvd.mpr hpM.2.2.2.2

private lemma mem_stateSetR_iff127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    {u : (ℕ × ℕ) × ℕ} :
    u ∈ stateSetR x N k lam J D Y M₁ M₂ g ↔
      u.1 ∈ (boxD D Y M₁ M₂).filter (inFiber N g) ∧ u.2 ∈ u.1.1.divisors ∧
        u.2 ≤ 8 * D * Y ∧ isProdCardR x N k lam (J + 1) u.2 := by
  unfold stateSetR
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨v, hv, c, hc, rfl⟩; exact ⟨hv, hc.1, hc.2⟩
  · rintro ⟨hv, hc1, hc2⟩; exact ⟨u.1, hv, u.2, ⟨hc1, hc2⟩, rfl⟩

private lemma mem_stateSetR_pos127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    {u : (ℕ × ℕ) × ℕ} (hu : u ∈ stateSetR x N k lam J D Y M₁ M₂ g) :
    u.1 ∈ boxD D Y M₁ M₂ ∧ inFiber N g u.1 :=
  Finset.mem_filter.mp (mem_stateSetR_iff127.mp hu).1

private lemma stateSetR_subset_stateSet127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {J D Y M₁ M₂ g : ℕ} :
    stateSetR x N k lam J D Y M₁ M₂ g ⊆ stateSet x N k lam J D Y M₁ M₂ g := by
  intro u hu
  obtain ⟨hv, hdiv, hc8, hpc⟩ := mem_stateSetR_iff127.mp hu
  exact mem_stateSet_iff.mpr ⟨hv, hdiv, hc8, isProdCard_of_isProdCardR127 hpc⟩

private lemma stateSetR_filter_pos127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ g : ℕ}
    (v : ℕ × ℕ) (hv : v ∈ (boxD D Y M₁ M₂).filter (inFiber N g)) :
    (stateSetR x N k lam J D Y M₁ M₂ g).filter (fun u => u.1 = v) =
      (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCardR x N k lam (J + 1) c)).image
        (fun c => (v, c)) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_image, stateSetR, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨v', hv', c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨v, Finset.mem_filter.mp hv, c, hc, rfl⟩, rfl⟩

/-! ## Section 2: Dyadic scale sum `sdSum127` -/

private lemma prodCardR_sum_inv_le127 {x : ℝ} {N : ℤ} {k m M : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j)) :
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 M).filter (isProdCardR x N k lam m), (1 : ℝ) / (c : ℝ) ≤
      VmassR x N k lam ^ m := by
  set P := markSetR x N k lam
  set V := VmassR x N k lam
  set Jp : Finset (Fin k) := Finset.univ with hJpdef
  have hJp_card : Jp.card = k := by rw [hJpdef, Finset.card_univ, Fintype.card_fin]
  have hsingle : ∀ j ∈ Jp,
      (Nat.factorial m : ℝ) *
        ∑ S ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
        (∑ p ∈ P j, (1 : ℝ) / (p : ℝ)) ^ m := by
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
      ∑ c ∈ (Finset.Icc 1 M).filter (isProdCardR x N k lam m), (1 : ℝ) / (c : ℝ) ≤
        ∏ j ∈ Jp, ∑ T ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    let toPi : ℕ → (j : Fin k) → j ∈ Jp → Finset ℕ :=
      fun c j _ => c.primeFactors.filter (fun p => p ∈ P j)
    have hprod_eq : ∀ c ∈ (Finset.Icc 1 M).filter (isProdCardR x N k lam m),
        toPi c ∈ piSet ∧ c = ∏ j ∈ Jp.attach, ∏ p ∈ toPi c j.1 j.2, p := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨S, hS, hc_eq⟩
      have hpf_c : c.primeFactors = Jp.biUnion S := by
        rw [hc_eq]
        have hpos : ∀ j ∈ Jp, (∏ p ∈ S j, p) ≠ 0 := fun j _ =>
          (Finset.prod_pos fun p hp =>
            (mem_markSetR_p34_127.mp ((Finset.mem_powersetCard.mp (hS j)).1 hp)).2.1.pos).ne'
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
        refine Finset.biUnion_congr rfl fun j _ => ?_
        have hsq := squarefree_prod_distinct_primes (S j) id
          (fun p hp => (mem_markSetR_p34_127.mp ((Finset.mem_powersetCard.mp (hS j)).1 hp)).2.1)
          (Set.injOn_id _)
        simpa using hsq.2
      have hrec : ∀ j (hj : j ∈ Jp), toPi c j hj = S j := by
        intro j hj
        ext p
        simp only [toPi, Finset.mem_filter, hpf_c, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨j', _, hpj'⟩, hpin⟩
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
    have hinj : Set.InjOn toPi (((Finset.Icc 1 M).filter (isProdCardR x N k lam m) : Finset ℕ) : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [(hprod_eq c₁ hc₁).2, (hprod_eq c₂ hc₂).2, heq]
    have hsub_pi : ((Finset.Icc 1 M).filter (isProdCardR x N k lam m)).image toPi ⊆ piSet := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨c, hc, rfl⟩
      exact (hprod_eq c hc).1
    calc
      ∑ c ∈ (Finset.Icc 1 M).filter (isProdCardR x N k lam m), (1 : ℝ) / (c : ℝ)
          = ∑ c ∈ (Finset.Icc 1 M).filter (isProdCardR x N k lam m), valPi (toPi c) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have heq := (hprod_eq c hc).2
            conv_lhs => rw [heq]
            simp only [valPi, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      _ = ∑ S ∈ ((Finset.Icc 1 M).filter (isProdCardR x N k lam m)).image toPi, valPi S :=
            (Finset.sum_image (f := valPi) hinj).symm
      _ ≤ ∑ S ∈ piSet, valPi S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pi fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ j ∈ Jp, ∑ T ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := hsum_pi
  calc
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 M).filter (isProdCardR x N k lam m), (1 : ℝ) / (c : ℝ)
        ≤ ((Nat.factorial m : ℝ) ^ k) *
            ∏ j ∈ Jp, ∑ T ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_c (by positivity)
    _ = ∏ j ∈ Jp, ((Nat.factorial m : ℝ) *
          ∑ T ∈ (P j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hJp_card]
    _ ≤ ∏ j ∈ Jp, (∑ p ∈ P j, (1 : ℝ) / (p : ℝ)) ^ m :=
          prod_le_prod_nonneg (fun _ _ => by positivity) hsingle
    _ = V ^ m := by rw [Finset.prod_pow]; rfl

private lemma kappaJR_sum_inv_le127 {x : ℝ} {N : ℤ} {k J M : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j)) :
    kappaJR x N k lam J *
      ∑ c ∈ (Finset.Icc 1 M).filter (isProdCardR x N k lam (J + 1)), (1 : ℝ) / (c : ℝ) ≤ 1 := by
  have h := prodCardR_sum_inv_le127 (x := x) (N := N) (k := k) (m := J + 1) (M := M) (lam := lam) hdisj
  have hV0 : 0 ≤ VmassR x N k lam ^ (J + 1) := pow_nonneg (VmassR_nonneg127 x N k lam) _
  unfold kappaJR
  rcases eq_or_lt_of_le hV0 with h0 | hpos
  · rw [← h0, div_zero, zero_mul]; norm_num
  · rw [div_mul_eq_mul_div, div_le_one hpos]
    exact h

private lemma card_scalesR_le127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J Y M₁ b : ℕ)
    (hM₁ : 1 ≤ M₁) (hb : b ≤ 2 * M₁) (Dy : Finset ℕ) (c : ℕ) :
    (Dy.filter (fun r => c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b)).card ≤ 5 := by
  set S := Dy.filter (fun r => c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b) with hS
  have hmem : ∀ r ∈ S, c ≤ 8 * 2 ^ r * Y ∧ 2 ^ r * Y ≤ 2 * c := by
    intro r hr
    have hc := (Finset.mem_filter.mp hr).2
    unfold CsetDR at hc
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
          unfold CsetDR at this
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

private lemma sdSum_l1_bound127 {x ι : ℝ} {N : ℤ} {k Y M₁ b : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j))
    (hY : 1 ≤ Y) (hM₁ : 1 ≤ M₁) (hb : b ≤ 2 * M₁) :
    ∑ r ∈ DyadicR x ι lam Y,
      kappaJR x N k lam (Jpar x ι) *
        ((CsetDR x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
        (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) ≤ 40 := by
  set J := Jpar x ι
  set Dy := DyadicR x ι lam Y
  set T := Nat.log 2 ((4 * Y) ^ (2 * J))
  set κ := kappaJR x N k lam J
  have hκ0 : 0 ≤ κ := by
    unfold κ kappaJR
    exact div_nonneg (by positivity) (pow_nonneg (VmassR_nonneg127 x N k lam) _)
  have hstep1 : ∀ r, κ * ((CsetDR x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
        (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) ≤
      8 * κ * ∑ c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
    intro r
    have hDY : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) := by
      have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      have : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      positivity
    have hcard : ((CsetDR x N k lam J (2 ^ r) Y M₁ b).card : ℝ) / (((2 ^ r : ℕ) : ℝ) * (Y : ℝ)) ≤
        8 * ∑ c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      unfold CsetDR at hc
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
    calc κ * ((CsetDR x N k lam J (2 ^ r) Y M₁ b).card : ℝ) / (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))
        = κ * (((CsetDR x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) := by ring
      _ ≤ κ * (8 * ∑ c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard hκ0
      _ = _ := by ring
  set M := 8 * 2 ^ T * Y
  have hsubC : ∀ r ∈ Dy, CsetDR x N k lam J (2 ^ r) Y M₁ b ⊆
      (Finset.Icc 1 M).filter (isProdCardR x N k lam (J + 1)) := by
    intro r hr c hc
    have hrT : r ≤ T := by
      have := (Finset.mem_filter.mp hr).1
      rw [Finset.mem_range] at this
      exact Nat.lt_succ_iff.mp this
    unfold CsetDR at hc
    obtain ⟨hI, hp, -⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, ?_⟩, hp⟩
    have : 2 ^ r ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hrT
    calc c ≤ 8 * 2 ^ r * Y := hc8
      _ ≤ 8 * 2 ^ T * Y := by gcongr
  set U := Dy.biUnion (fun r => CsetDR x N k lam J (2 ^ r) Y M₁ b) with hU
  have hswap : ∑ r ∈ Dy, ∑ c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) =
      ∑ c ∈ U, ∑ r ∈ Dy.filter (fun r => c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b),
        (1 : ℝ) / (c : ℝ) := by
    refine Finset.sum_comm' ?_
    intro r c
    simp only [hU, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨hr, hc⟩; exact ⟨⟨hr, hc⟩, r, hr, hc⟩
    · rintro ⟨⟨hr, hc⟩, -⟩; exact ⟨hr, hc⟩
  have hsum2 : ∑ r ∈ Dy, ∑ c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) ≤
      5 * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCardR x N k lam (J + 1)), (1 : ℝ) / (c : ℝ) := by
    rw [hswap, Finset.mul_sum]
    have hUsub : U ⊆ (Finset.Icc 1 M).filter (isProdCardR x N k lam (J + 1)) := by
      intro c hc
      obtain ⟨r, hr, hcr⟩ := Finset.mem_biUnion.mp hc
      exact hsubC r hr hcr
    calc ∑ c ∈ U, ∑ r ∈ Dy.filter (fun r => c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b),
          (1 : ℝ) / (c : ℝ)
        ≤ ∑ c ∈ U, 5 * ((1 : ℝ) / (c : ℝ)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have h5 : ((Dy.filter (fun r => c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b)).card : ℝ) ≤ 5 := by
            exact_mod_cast card_scalesR_le127 x N k lam J Y M₁ b hM₁ hb Dy c
          exact mul_le_mul_of_nonneg_right h5 (by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hUsub fun _ _ _ => by positivity
  have hkS := kappaJR_sum_inv_le127 (M := M) (J := J) hdisj
  calc _ ≤ ∑ r ∈ Dy, 8 * κ * ∑ c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) :=
        Finset.sum_le_sum fun r _ => hstep1 r
    _ = 8 * κ * ∑ r ∈ Dy, ∑ c ∈ CsetDR x N k lam J (2 ^ r) Y M₁ b, (1 : ℝ) / (c : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ 8 * κ * (5 * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCardR x N k lam (J + 1)),
          (1 : ℝ) / (c : ℝ)) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = 40 * (κ * ∑ c ∈ (Finset.Icc 1 M).filter (isProdCardR x N k lam (J + 1)),
          (1 : ℝ) / (c : ℝ)) := by ring
    _ ≤ 40 * 1 := mul_le_mul_of_nonneg_left hkS (by norm_num)
    _ = 40 := by ring

private lemma sdSum_card_dyadic127 {x θ₂ ι ϱ B₀ : ℝ} {N : ℤ} {k Y : ℕ} {lam : ℕ → ℝ}
    (hθ0 : 0 < θ₂) (hι : 0 < ι) (hϱι : θ₂ + ι < ϱ) (hB0 : 0 < B₀)
    (hL2 : 2 ≤ Real.log x) (hpoly : (9 + 8 * (k : ℝ)) * Real.log x ^ (ι + θ₂) ≤ Real.log x ^ ϱ)
    (hF : Family x k lam B₀ θ₂) (hY : 1 ≤ Y) (hAY : (AYR x N k lam Y).Nonempty) :
    ((DyadicR x ι lam Y).card : ℝ) ≤ 2 * (Rpar x ϱ : ℝ) := by
  set L := Real.log x
  set J := Jpar x ι
  set Dy := DyadicR x ι lam Y
  set T := Nat.log 2 ((4 * Y) ^ (2 * J))
  have hL1 : 1 < L := by linarith
  obtain ⟨a, ha⟩ := hAY
  have haAY : a ∈ AY x N k lam Y := AYR_subset_AY_p34_127 hF hB0 hL1 hY ha
  have hYa : (Y : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := by
    have h1 := HA.AY_le_exp hF hB0 hL1 haAY
    have h2 : (Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast (HA.AY_facts hF hB0 hL1 haAY).1.1
    linarith
  have hDyT : (Dy.card : ℝ) ≤ (T : ℝ) + 1 := by
    have : Dy.card ≤ T + 1 := by
      calc Dy.card ≤ (Finset.range (T + 1)).card := Finset.card_filter_le _ _
        _ = T + 1 := Finset.card_range _
    exact_mod_cast this
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hTlog : (T : ℝ) * Real.log 2 ≤ 2 * (J : ℝ) * Real.log (4 * (Y : ℝ)) := by
    have hpos : (4 * Y) ^ (2 * J) ≠ 0 := by positivity
    have h1 : 2 ^ T ≤ (4 * Y) ^ (2 * J) := Nat.pow_log_le_self 2 hpos
    have h2 : ((2 ^ T : ℕ) : ℝ) ≤ (((4 * Y) ^ (2 * J) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    push_cast at h3
    rw [Real.log_pow, Real.log_pow] at h3
    push_cast at h3
    linarith
  have hJL : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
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
  have hpow : (T : ℝ) + 1 ≤ (9 + 8 * (k : ℝ)) * L ^ (ι + θ₂) := by
    rw [hprod]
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

theorem sdSum127 : SDSum127Stmt := by
  intro θ₂ ι ϱ B₀ k hθ0 _hθ1 hι hϱι _hϱ1 hB _hk
  set K : ℝ := 9 + 8 * (k : ℝ) with hK
  have hev : ∀ᶠ u : ℝ in Filter.atTop, 2 ≤ u ∧ K * u ^ (ι + θ₂) ≤ u ^ ϱ :=
    (Filter.eventually_ge_atTop _).and (ev_rpow' _ _ _ (by linarith))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨80, by norm_num, max 3 (Real.exp L₀), le_max_left _ _, ?_⟩
  intro x hx N _hN _hN35 lam hF Y M₁ b hY hAY hM₁ hb
  have hx0 : 0 < x := by linarith [le_max_left (3 : ℝ) (Real.exp L₀)]
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact (le_max_right _ _).trans hx
  obtain ⟨hL2, hpoly⟩ := hL₀ _ hLge
  have hL1 : 1 < Real.log x := by linarith
  have hB0 : (0 : ℝ) < B₀ := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j) :=
    fun i j hij => markSetR_disjoint hF hB0 hL1 hij
  set R := Rpar x ϱ
  set Dy := DyadicR x ι lam Y
  set s : ℕ → ℝ := fun r =>
    kappaJR x N k lam (Jpar x ι) * ((CsetDR x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
      (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))
  have hs0 : ∀ r, 0 ≤ s r := fun r => by
    unfold s kappaJR
    have := VmassR_nonneg127 x N k lam
    positivity
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hRpos : (0 : ℝ) < 2 * (R : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith
  have hsum : ∑ r ∈ Dy, s r ≤ 40 := sdSum_l1_bound127 hdisj hY hM₁ hb
  have hcardDy : (Dy.card : ℝ) ≤ 2 * (R : ℝ) :=
    sdSum_card_dyadic127 hθ0 hι hϱι hB0 hL2 hpoly hF hY hAY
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
  have hθ01 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) ∧ 1 - 1 / (2 * (R : ℝ)) ≤ 1 := by
    have : 1 / (2 * (R : ℝ)) ≤ 1 := by
      rw [div_le_one hRpos]
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
      linarith
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ 1 / (2 * (R : ℝ)) by positivity]⟩
  have hH := KcThm26.MinRed.holder_sum_rpow Dy s (fun _ => (1 : ℝ)) (fun r _ => hs0 r)
    (fun _ _ => zero_le_one) hR1
  simp only [Real.one_rpow, mul_one, Finset.sum_const, nsmul_eq_mul] at hH
  have hS40 : (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤ 40 := by
    calc (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤ (40 : ℝ) ^ (1 - 1 / (2 * (R : ℝ))) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun r _ => hs0 r) hsum hθ01.1
      _ ≤ (40 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ01.2
      _ = 40 := Real.rpow_one _
  calc ∑ r ∈ Dy, (s r) ^ (1 - 1 / (2 * (R : ℝ))) ≤
        (∑ r ∈ Dy, s r) ^ (1 - 1 / (2 * (R : ℝ))) * (Dy.card : ℝ) ^ (1 / (2 * (R : ℝ))) := hH
    _ ≤ 40 * 2 :=
        mul_le_mul hS40 hDyR (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
    _ = 80 := by norm_num

/-! ## Section 3: Interpolation for `KASR` and `TRSR`, plus `normSq_fDR_le127` -/

private lemma KASR_herm127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y g : ℕ} (hψ_even : ∀ u, ψ (-u) = ψ u) (u u' : (ℕ × ℕ) × ℕ) :
    KASR x N k lam η ψ A₀ h J D Y g u' u = star (KASR x N k lam η ψ A₀ h J D Y g u u') := by
  unfold KASR KTR
  by_cases hg : goodStateR x N k lam D Y u.2 (rFib N g u.1) ∧
      goodStateR x N k lam D Y u'.2 (rFib N g u'.1)
  · have hg' : goodStateR x N k lam D Y u'.2 (rFib N g u'.1) ∧
        goodStateR x N k lam D Y u.2 (rFib N g u.1) := ⟨hg.2, hg.1⟩
    simp only [hg, and_self, ↓reduceIte]
    set d := Nat.gcd u.2 u'.2
    have hd_symm : Nat.gcd u'.2 u.2 = d := Nat.gcd_comm u'.2 u.2
    set detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    have hdet_symm : (u'.1.1 : ℤ) * (u.1.2 : ℤ) - (u'.1.2 : ℤ) * (u.1.1 : ℤ) = -detv := by
      simp only [detv]; ring
    simp only [hd_symm, hdet_symm]
    by_cases hcond : u.2 / d ∈ AYR x N k lam Y ∧ u'.2 / d ∈ AYR x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧
        (d : ℤ) ∣ detv
    · have hneg_dvd : (d : ℤ) ∣ (-detv) := dvd_neg.mpr hcond.2.2.2.2
      simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hneg_dvd,
        and_self, ↓reduceIte]
      have hdiv_neg : (-detv) / (d : ℤ) = -(detv / (d : ℤ)) := Int.neg_ediv_of_dvd hcond.2.2.2.2
      rw [hdiv_neg, Hmin_conj_symm hψ_even (detv / (d : ℤ)) (u'.2 / d) (u.2 / d)]
      simp only [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    · have hcond' : ¬ (u'.2 / d ∈ AYR x N k lam Y ∧ u.2 / d ∈ AYR x N k lam Y ∧ D ≤ d ∧
          d < 2 * D ∧ (d : ℤ) ∣ (-detv)) := by
        intro hc; exact hcond ⟨hc.2.1, hc.1, hc.2.2.1, hc.2.2.2.1, dvd_neg.mp hc.2.2.2.2⟩
      simp only [hcond, hcond', ↓reduceIte, star_zero]
  · have hg' : ¬ (goodStateR x N k lam D Y u'.2 (rFib N g u'.1) ∧
        goodStateR x N k lam D Y u.2 (rFib N g u.1)) := fun h => hg ⟨h.2, h.1⟩
    simp only [hg, hg', ↓reduceIte, star_zero]

private lemma KASR_ne_zero_det127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y g : ℕ} (hψ : IsCutoff ψ) (_hD : 1 ≤ D) (hY : 1 ≤ Y) (hN : N ≠ 0)
    {u u' : (ℕ × ℕ) × ℕ} (hK : KASR x N k lam η ψ A₀ h J D Y g u u' ≠ 0) :
    |(u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)| < 10 * ((D * Y : ℕ) : ℤ) * |N| := by
  unfold KASR at hK
  split_ifs at hK with hg
  swap; · exact absurd rfl hK
  unfold KTR at hK
  simp only at hK
  split_ifs at hK with hc
  swap; · exact absurd rfl hK
  obtain ⟨_, _, hDd, hd2, hdvd⟩ := hc
  set d := Nat.gcd u.2 u'.2
  set dt : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  have hHm : Hmin x N ψ A₀ Y (dt / (d : ℤ)) (u'.2 / d) (u.2 / d) ≠ 0 := right_ne_zero_of_mul hK
  unfold Hmin at hHm
  split_ifs at hHm with hNd
  swap; · exact absurd rfl hHm
  have hψ0 : ψ (((dt / (d : ℤ) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ))) ≠ 0 := by
    intro h0; apply hHm; rw [h0]; simp
  have hlt : |(((dt / (d : ℤ) : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ)))| < 5 := by
    by_contra hge; push Not at hge; exact hψ0 (hψ.2.2.1 _ hge)
  have hNY : (0 : ℝ) < |(N : ℝ) * (Y : ℝ)| := by
    rw [abs_pos]; exact mul_ne_zero (by exact_mod_cast hN) (by positivity)
  rw [abs_div, div_lt_iff₀ hNY] at hlt
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
  have hq : dt = (d : ℤ) * (dt / (d : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
  have hlt' : |dt / (d : ℤ)| < 5 * |N| * (Y : ℤ) := by
    have : ((|dt / (d : ℤ)| : ℤ) : ℝ) < ((5 * |N| * (Y : ℤ) : ℤ) : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Y : ℝ))] at hlt
      linarith
    exact_mod_cast this
  rw [hq, abs_mul, abs_of_pos hdpos]
  have hd2' : (d : ℤ) < 2 * (D : ℤ) := by exact_mod_cast hd2
  have hY' : (0 : ℤ) < (Y : ℤ) := by exact_mod_cast hY
  have hN' : (0 : ℤ) < |N| := abs_pos.mpr hN
  push_cast
  calc (d : ℤ) * |dt / (d : ℤ)| ≤ (d : ℤ) * (5 * |N| * (Y : ℤ)) :=
        mul_le_mul_of_nonneg_left hlt'.le hdpos.le
    _ < 2 * (D : ℤ) * (5 * |N| * (Y : ℤ)) := by
        apply mul_lt_mul_of_pos_right hd2'; positivity
    _ = 10 * ((D : ℤ) * (Y : ℤ)) * |N| := by ring

private lemma interaction_card_le127 (h51 : Lem51Stmt) {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ} {J D Y M₁ M₂ g R : ℕ} (hψ : IsCutoff ψ)
    (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M₁) (hR : 1 ≤ R) (hN : N ≠ 0)
    (hherm : ∀ u ∈ stateSetR x N k lam J D Y M₁ M₂ g, ∀ u' ∈ stateSetR x N k lam J D Y M₁ M₂ g,
      KASR x N k lam η ψ A₀ h J D Y g u' u = star (KASR x N k lam η ψ A₀ h J D Y g u u'))
    (Sset : Finset ((ℕ × ℕ) × ℕ)) (hSS : Sset ⊆ stateSetR x N k lam J D Y M₁ M₂ g)
    (hinj : ∀ u ∈ Sset, ∀ u' ∈ Sset, u.1 = u'.1 → u = u') :
    ∀ u ∈ Sset, ((Sset.filter (fun u' => ∃ w ∈ stateSetR x N k lam J D Y M₁ M₂ g,
        matPow (stateSetR x N k lam J D Y M₁ M₂ g) (KASR x N k lam η ψ A₀ h J D Y g) R w u ≠ 0 ∧
        matPow (stateSetR x N k lam J D Y M₁ M₂ g) (KASR x N k lam η ψ A₀ h J D Y g) R w u' ≠ 0)).card
        : ℝ) ≤ 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) := by
  intro u hu
  set S := stateSetR x N k lam J D Y M₁ M₂ g
  set K := KASR x N k lam η ψ A₀ h J D Y g
  set F := Sset.filter (fun u' => ∃ w ∈ S, matPow S K R w u ≠ 0 ∧ matPow S K R w u' ≠ 0)
  have huS : u ∈ S := hSS hu
  have hpos_u := mem_stateSetR_pos127 huS
  have hT := chain_endpoints_card_le h51 N hN g (D * Y) R (D * Y * M₁)
    (Nat.mul_pos hD hY) hR (Nat.mul_pos (Nat.mul_pos hD hY) hM) u.1 hpos_u.2 (F.image Prod.fst)
    (by
      intro v' hv'
      obtain ⟨u', hu'F, rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨hu'S0, w, hwS, hw1, hw2⟩ := Finset.mem_filter.mp hu'F
      have hu'S : u' ∈ S := hSS hu'S0
      have hw1' : matPow S K R u w ≠ 0 := by
        rw [matPow_herm S K hherm R hwS huS]; exact (star_ne_zero).mpr hw1
      obtain ⟨c1, c10, c1R, c1S, c1K⟩ := exists_chain S K R u w huS hwS hw1'
      obtain ⟨c2, c20, c2R, c2S, c2K⟩ := exists_chain S K R w u' hwS hu'S hw2
      let ch : ℕ → (ℕ × ℕ) × ℕ := fun i => if i ≤ R then c1 i else c2 (i - R)
      have chS : ∀ i, i ≤ 2 * R → ch i ∈ S := by
        intro i hi
        by_cases hiR : i ≤ R
        · simp only [ch, hiR, ↓reduceIte]; exact c1S i hiR
        · simp only [ch, hiR, ↓reduceIte]; exact c2S _ (by omega)
      have chK : ∀ i, i < 2 * R → K (ch i) (ch (i + 1)) ≠ 0 := by
        intro i hi
        by_cases hiR : i < R
        · simp only [ch, show i ≤ R by omega, show i + 1 ≤ R by omega, ↓reduceIte]; exact c1K i hiR
        · by_cases hiR' : i = R
          · subst hiR'
            simp only [ch, le_refl, ↓reduceIte, show ¬ i + 1 ≤ i by omega,
              show i + 1 - i = 0 + 1 by omega]
            rw [c1R, ← c20]; exact c2K 0 (by omega)
          · simp only [ch, show ¬ i ≤ R by omega, show ¬ i + 1 ≤ R by omega, ↓reduceIte,
              show i + 1 - R = (i - R) + 1 by omega]
            exact c2K _ (by omega)
      refine ⟨fun i => (ch i).1, ?_, ?_, ?_, ?_⟩
      · simp [ch, c10]
      · simp only [ch, show ¬ 2 * R ≤ R by omega, ↓reduceIte, show 2 * R - R = R by omega, c2R]
      · intro i hi
        obtain ⟨hb, hf⟩ := mem_stateSetR_pos127 (chS i hi)
        unfold boxD at hb
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hb
        refine ⟨hb.1.1, ?_, hf.1⟩
        have := hb.1.2; nlinarith
      · intro i hi
        exact KASR_ne_zero_det127 hψ hD hY hN (chK i hi))
  have hcard : F.card = (F.image Prod.fst).card := by
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact hinj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  rw [hcard]
  push_cast at hT ⊢
  exact hT

private lemma ApowSR_eq_matPow127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J D Y M₁ M₂ g : ℕ} (m : ℕ) :
    ApowSR x N k lam η ψ A₀ h J D Y M₁ M₂ g m =
      matPow (stateSetR x N k lam J D Y M₁ M₂ g) (KASR x N k lam η ψ A₀ h J D Y g) m := by
  rw [matPow_eq_natRec]; rfl

private lemma TRSR_eq_real127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ}
    {h : ℕ → ℂ} {J R D Y M₁ M₂ : ℕ} (hψ_even : ∀ u, ψ (-u) = ψ u) :
    TRSR x N k lam η ψ A₀ h J R D Y M₁ M₂ =
      ((∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
        kappaJR x N k lam J * ∑ w ∈ stateSetR x N k lam J D Y M₁ M₂ g,
          ‖∑ u' ∈ (stateSetR x N k lam J D Y M₁ M₂ g).filter (fun u => u.1 = v),
            matPow (stateSetR x N k lam J D Y M₁ M₂ g) (KASR x N k lam η ψ A₀ h J D Y g) R w u'‖ ^ 2
        : ℝ) : ℂ) := by
  unfold TRSR
  push_cast
  refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun v hv => ?_))
  congr 1
  set S := stateSetR x N k lam J D Y M₁ M₂ g
  set K := KASR x N k lam η ψ A₀ h J D Y g
  have hK : ∀ u ∈ S, ∀ u' ∈ S, K u' u = star (K u u') :=
    fun u _ u' _ => KASR_herm127 hψ_even u u'
  have hP : S.filter (fun u => u.1 = v) ⊆ S := Finset.filter_subset _ _
  have hb := block_eq_normSq S K hK R _ hP
  push_cast at hb
  rw [← hb, stateSetR_filter_pos127 v hv]
  have hinj : Set.InjOn (fun c : ℕ => (v, c))
      (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCardR x N k lam (J + 1) c)) :=
    fun a _ b _ hab => (Prod.mk.inj hab).2
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun c' _ => ?_)
  rw [ApowSR_eq_matPow127]

private lemma pairASR_le127 (h51 : Lem51Stmt) (h52 : Lem52Stmt) {x : ℝ} {N : ℤ} {k : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {A₀ : ℝ} {h : ℕ → ℂ} {J R D Y M₁ M₂ : ℕ}
    (f : (ℕ × ℕ) × ℕ → ℂ) (s : ℝ) (hκ : 0 ≤ kappaJR x N k lam J) (hs0 : 0 ≤ s)
    (hs : ∀ u, ‖f u‖ ≤ s) (hψ : IsCutoff ψ) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hM : 1 ≤ M₁)
    (hR : 1 ≤ R) (hN : N ≠ 0)
    (huniq : ∀ g, ∀ u ∈ stateSetR x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
      ∀ u' ∈ stateSetR x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u) :
    ‖∑ g ∈ Finset.range N.natAbs, (kappaJR x N k lam J : ℂ) *
        ∑ u ∈ stateSetR x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSetR x N k lam J D Y M₁ M₂ g,
          star (f u) * KASR x N k lam η ψ A₀ h J D Y g u u' * f u'‖ ≤
      (kappaJR x N k lam J * ∑ g ∈ Finset.range N.natAbs,
          ∑ u ∈ stateSetR x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
        (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * s ^ 2 *
          ‖TRSR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
  have hψ_even : ∀ u, ψ (-u) = ψ u := hψ.2.2.2.1
  set κ := kappaJR x N k lam J
  set θ : ℝ := 1 / (2 * (R : ℝ)) with hθ
  set Kc : ℝ := 2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  let S := fun g => stateSetR x N k lam J D Y M₁ M₂ g
  let K := fun g => KASR x N k lam η ψ A₀ h J D Y g
  let Ss := fun g => (S g).filter (fun u => f u ≠ 0)
  let n := fun g => ∑ u ∈ S g, ‖f u‖ ^ 2
  let T := fun g => ∑ u ∈ Ss g, ∑ w ∈ S g, ‖matPow (S g) (K g) R w u‖ ^ 2
  have hn0 : ∀ g, 0 ≤ n g := fun g => Finset.sum_nonneg (fun _ _ => by positivity)
  have hT0 : ∀ g, 0 ≤ T g := fun g => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by positivity))
  have hfib : ∀ g, ‖∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖ ≤
      n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ := by
    intro g
    have hherm : ∀ u ∈ S g, ∀ u' ∈ S g, K g u' u = star (K g u u') :=
      fun u _ u' _ => KASR_herm127 hψ_even u u'
    have hSS : Ss g ⊆ S g := Finset.filter_subset _ _
    have hinj : ∀ u ∈ Ss g, ∀ u' ∈ Ss g, u.1 = u'.1 → u = u' := by
      intro u hu u' hu' he
      have hu1 := Finset.mem_filter.mp hu
      have hu2 := Finset.mem_filter.mp hu'
      exact (huniq g u hu1.1 hu1.2 u' hu2.1 he.symm).symm
    have hcnt := interaction_card_le127 (R := R) h51 hψ hD hY hM hR hN hherm (Ss g) hSS hinj
    let fg : (ℕ × ℕ) × ℕ → ℂ := fun u => if u ∈ Ss g then f u else 0
    have hf0 : ∀ u, u ∉ Ss g → fg u = 0 := fun u hu => by simp [fg, hu]
    have hfgs : ∀ u, ‖fg u‖ ≤ s := fun u => by
      by_cases hu : u ∈ Ss g
      · simp only [fg, hu, ↓reduceIte]; exact hs u
      · simp only [fg, hu, ↓reduceIte, norm_zero]; exact hs0
    have hfg : ∀ u ∈ S g, fg u = f u := by
      intro u hu
      by_cases hne : f u = 0
      · simp [fg, hne]
      · simp [fg, Ss, hu, hne]
    have key := lem52_finset h52 (S g) (K g) hherm R hR (Ss g) hSS fg hf0 s hs0 hfgs Kc hcnt
    have e1 : (∑ u ∈ S g, ∑ u' ∈ S g, star (fg u) * K g u u' * fg u') =
        ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u' :=
      Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun u' hu' => by
        rw [hfg u hu, hfg u' hu']))
    have e2 : (∑ u ∈ S g, ‖fg u‖ ^ 2) = n g :=
      Finset.sum_congr rfl (fun u hu => by rw [hfg u hu])
    rw [e1, e2] at key
    exact key
  have hTRS : (∑ g ∈ Finset.range N.natAbs, κ * T g) ≤ ‖TRSR x N k lam η ψ A₀ h J R D Y M₁ M₂‖ := by
    rw [TRSR_eq_real127 hψ_even, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    refine Finset.sum_le_sum (fun g _ => ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    set Q := fun v => ∑ w ∈ S g, ‖∑ u' ∈ (S g).filter (fun u => u.1 = v),
      matPow (S g) (K g) R w u'‖ ^ 2
    have hQ0 : ∀ v, 0 ≤ Q v := fun v => Finset.sum_nonneg (fun _ _ => by positivity)
    have hsingle : ∀ u ∈ Ss g, (S g).filter (fun u' => u'.1 = u.1) = {u} := by
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      ext u'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact huniq g u hu'.1 hu'.2 u' h1 h2
      · rintro rfl; exact ⟨hu'.1, rfl⟩
    have hTQ : T g = ∑ v ∈ (Ss g).image Prod.fst, Q v := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun u hu => ?_)
        simp only [Q, hsingle u hu, Finset.sum_singleton]
      · intro u hu u' hu' he
        have hu1 := Finset.mem_filter.mp hu
        have hu2 := Finset.mem_filter.mp hu'
        exact (huniq g u hu1.1 hu1.2 u' hu2.1 he.symm).symm
    rw [hTQ]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      have := mem_stateSetR_pos127 (Finset.mem_filter.mp hu).1
      exact Finset.mem_filter.mpr this
    · intro v _ _; exact hQ0 v
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hθ0 : 0 < θ := by rw [hθ]; apply div_pos one_pos; linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith
  have hsplit : ∀ g, κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) =
      (κ * n g) ^ (1 - θ) * (Kc * s ^ 2 * (κ * T g)) ^ θ := by
    intro g
    rw [Real.mul_rpow hκ (hn0 g), show Kc * s ^ 2 * (κ * T g) = κ * (Kc * s ^ 2 * T g) by ring,
      Real.mul_rpow hκ (by have := hT0 g; positivity)]
    have : κ = κ ^ (1 - θ) * κ ^ θ := by
      rw [← Real.rpow_add' hκ (by linarith), sub_add_cancel, Real.rpow_one]
    calc κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ)
        = (κ ^ (1 - θ) * κ ^ θ) * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) := by rw [← this]
      _ = _ := by ring
  calc ‖∑ g ∈ Finset.range N.natAbs, (κ : ℂ) *
        ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖
      ≤ ∑ g ∈ Finset.range N.natAbs, ‖(κ : ℂ) *
          ∑ u ∈ S g, ∑ u' ∈ S g, star (f u) * K g u u' * f u'‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ Finset.range N.natAbs, κ * (n g ^ (1 - θ) * (Kc * s ^ 2 * T g) ^ θ) := by
        refine Finset.sum_le_sum (fun g _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
        exact mul_le_mul_of_nonneg_left (hfib g) hκ
    _ = ∑ g ∈ Finset.range N.natAbs, (κ * n g) ^ (1 - θ) * (Kc * s ^ 2 * (κ * T g)) ^ θ :=
        Finset.sum_congr rfl (fun g _ => hsplit g)
    _ ≤ (∑ g ∈ Finset.range N.natAbs, κ * n g) ^ (1 - θ) *
          (∑ g ∈ Finset.range N.natAbs, Kc * s ^ 2 * (κ * T g)) ^ θ := by
        rw [hθ]
        exact holder_sum_rpow _ _ _ (fun g _ => mul_nonneg hκ (hn0 g))
          (fun g _ => by have := hT0 g; positivity) hR
    _ ≤ (κ * ∑ g ∈ Finset.range N.natAbs, n g) ^ (1 - θ) *
          (Kc * s ^ 2 * ‖TRSR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ θ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by
          apply Real.rpow_nonneg; exact mul_nonneg hκ (Finset.sum_nonneg (fun g _ => hn0 g)))
        apply Real.rpow_le_rpow (by
          have : 0 ≤ ∑ g ∈ Finset.range N.natAbs, κ * T g :=
            Finset.sum_nonneg (fun g _ => mul_nonneg hκ (hT0 g))
          positivity) _ hθ0.le
        exact mul_le_mul_of_nonneg_left hTRS (by positivity)

private lemma normSq_fDR_le127 {x ζ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {J D Y M₁ M₂ a b c₂ d₂ : ℕ}
    {α β : ℕ → ℂ} {A B : ℝ} (hN : N ≠ 0) (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ n, ‖β n‖ ≤ B)
    (hcop : ∀ g, ∀ u ∈ stateSetR x N k lam J D Y M₁ M₂ g, fDR x N ζ a b c₂ d₂ α β u ≠ 0 →
      Nat.Coprime u.1.1 N.natAbs) :
    (∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetR x N k lam J D Y M₁ M₂ g,
        ‖fDR x N ζ a b c₂ d₂ α β u‖ ^ 2) ≤
      A ^ 2 * B ^ 2 *
        ((((Finset.Ioc a b).filter (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
            Nat.Coprime m N.natAbs)).card : ℕ) : ℝ) *
        ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) *
        (((CsetDR x N k lam J D Y M₁ b).card : ℕ) : ℝ) := by
  set f := fDR x N ζ a b c₂ d₂ α β
  set S := fun g => stateSetR x N k lam J D Y M₁ M₂ g
  set Im := (Finset.Ioc a b).filter (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
    Nat.Coprime m N.natAbs)
  set In := (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)
  set Cs := CsetDR x N k lam J D Y M₁ b
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hα 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hβ 0)
  set Act := (Finset.range N.natAbs).sigma (fun g => (S g).filter (fun u => f u ≠ 0))
  have hfval : ∀ u, f u ≠ 0 → (u.1.1 / u.2) ∈ Im ∧ u.1.2 ∈ Finset.Ioc c₂ d₂ ∧
      f u = α (u.1.1 / u.2) * β u.1.2 := by
    intro u hu
    simp only [f, fDR] at hu ⊢
    split_ifs at hu ⊢ with hc
    · exact ⟨hc.1, hc.2, rfl⟩
    · exact absurd rfl hu
  have hsum : (∑ g ∈ Finset.range N.natAbs, ∑ u ∈ S g, ‖f u‖ ^ 2) =
      ∑ p ∈ Act, ‖f p.2‖ ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs with h
    · rfl
    · push Not at h; rw [h, norm_zero]; ring
  have hle : ∀ p ∈ Act, ‖f p.2‖ ^ 2 ≤ A ^ 2 * B ^ 2 := by
    intro p hp
    have hp2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    obtain ⟨_, _, he⟩ := hfval p.2 hp2
    rw [he, norm_mul, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hα _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hβ _) 2) (by positivity) (by positivity)
  have hmap : ∀ p ∈ Act, (p.2.2, p.2.1.1 / p.2.2, p.2.1.2) ∈ Cs ×ˢ Im ×ˢ In := by
    intro p hp
    obtain ⟨hg, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨huS, hne⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hm, hn, he⟩ := hfval p.2 hne
    obtain ⟨hv, hdiv, hc8, hpc⟩ := mem_stateSetR_iff127.mp huS
    have hbox := (Finset.mem_filter.mp hv).1
    unfold boxD at hbox
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hbox
    have hcpos : 0 < p.2.2 := Nat.pos_of_mem_divisors hdiv
    have hdvd : p.2.2 ∣ p.2.1.1 := Nat.dvd_of_mem_divisors hdiv
    have hmb : p.2.1.1 / p.2.2 ≤ b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨hm, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcpos, hc8⟩, hpc, ?_⟩
      calc D * Y * M₁ ≤ p.2.1.1 := hbox.1.1
        _ = p.2.2 * (p.2.1.1 / p.2.2) := (Nat.mul_div_cancel' hdvd).symm
        _ ≤ p.2.2 * b := Nat.mul_le_mul_left _ hmb
    · refine Finset.mem_filter.mpr ⟨hn, ?_⟩
      intro h0; apply hne; rw [he, h0, mul_zero]
  have hinj : Set.InjOn (fun p : (_ : ℕ) × ((ℕ × ℕ) × ℕ) => (p.2.2, p.2.1.1 / p.2.2, p.2.1.2))
      (Act : Set ((_ : ℕ) × ((ℕ × ℕ) × ℕ))) := by
    intro p hp q hq hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hc, hm, hn⟩ := hpq
    obtain ⟨hgp, hp2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hgq, hq2⟩ := Finset.mem_sigma.mp hq
    obtain ⟨hpS, hpne⟩ := Finset.mem_filter.mp hp2
    obtain ⟨hqS, hqne⟩ := Finset.mem_filter.mp hq2
    obtain ⟨hvp, hdp, _, _⟩ := mem_stateSetR_iff127.mp hpS
    obtain ⟨hvq, hdq, _, _⟩ := mem_stateSetR_iff127.mp hqS
    have hx : p.2.1.1 = q.2.1.1 := by
      calc p.2.1.1 = p.2.2 * (p.2.1.1 / p.2.2) :=
            (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdp)).symm
        _ = q.2.2 * (q.2.1.1 / q.2.2) := by rw [hm, hc]
        _ = q.2.1.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdq)
    have hu : p.2 = q.2 := Prod.ext (Prod.ext hx hn) hc
    have hcp := hcop p.1 p.2 hpS hpne
    have hfp := (Finset.mem_filter.mp hvp).2.1
    have hfq := (Finset.mem_filter.mp hvq).2.1
    rw [hu] at hfp
    have hd : N ∣ ((q.1 : ℤ) - (p.1 : ℤ)) * (q.2.1.1 : ℤ) := by
      have := dvd_sub hfp hfq
      have e : ((q.2.1.2 : ℤ) - (p.1 : ℤ) * (q.2.1.1 : ℤ)) -
          ((q.2.1.2 : ℤ) - (q.1 : ℤ) * (q.2.1.1 : ℤ)) = ((q.1 : ℤ) - (p.1 : ℤ)) * (q.2.1.1 : ℤ) := by
        ring
      rwa [e] at this
    have hcop' : IsCoprime N (q.2.1.1 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      rw [hu] at hcp
      simpa [Int.gcd, Int.natAbs_natCast] using hcp
    have hd2 : N ∣ (q.1 : ℤ) - (p.1 : ℤ) := hcop'.dvd_of_dvd_mul_right hd
    have hlp := Finset.mem_range.mp hgp
    have hlq := Finset.mem_range.mp hgq
    have hg : p.1 = q.1 := by
      obtain ⟨t, ht⟩ := hd2
      have hNa : (N.natAbs : ℤ) = |N| := Int.natCast_natAbs N
      have hlt : |(q.1 : ℤ) - (p.1 : ℤ)| < |N| := by
        rw [← hNa, abs_lt]; constructor <;> omega
      rw [ht, abs_mul] at hlt
      have ht0 : t = 0 := by
        by_contra h0
        have : 1 ≤ |t| := Int.one_le_abs h0
        have hN0 : 0 < |N| := abs_pos.mpr hN
        nlinarith
      rw [ht0, mul_zero, sub_eq_zero] at ht
      exact_mod_cast ht.symm
    exact Sigma.ext hg (heq_of_eq hu)
  rw [hsum]
  calc ∑ p ∈ Act, ‖f p.2‖ ^ 2 ≤ ∑ _p ∈ Act, A ^ 2 * B ^ 2 := Finset.sum_le_sum hle
    _ = (Act.card : ℝ) * (A ^ 2 * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Cs ×ˢ Im ×ˢ In).card : ℝ) * (A ^ 2 * B ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := Finset.card_le_card_of_injOn _ hmap hinj
        exact_mod_cast this
    _ = _ := by
        rw [Finset.card_product, Finset.card_product]; push_cast; ring

private lemma state_unique_of_fDR_ne_zero127 {x ζ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    {J D Y M₁ M₂ a b c₂ d₂ g : ℕ} {α β : ℕ → ℂ}
    (hF : Family x k lam B₀ θ₂) (hB0 : 0 < B₀) (hL1 : 1 < Real.log x)
    (hθζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    {u u' : (ℕ × ℕ) × ℕ}
    (hu : u ∈ stateSetR x N k lam J D Y M₁ M₂ g)
    (hf : fDR x N ζ a b c₂ d₂ α β u ≠ 0)
    (hu' : u' ∈ stateSetR x N k lam J D Y M₁ M₂ g)
    (hpos : u'.1 = u.1) : u' = u := by
  have hfD : fD x ζ a b c₂ d₂ α β u ≠ 0 := by
    unfold fDR at hf
    split_ifs at hf with hc
    · unfold fD
      have h1 : (u.1.1 / u.2) ∈ (Finset.Ioc a b).filter
          (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) := by
        obtain ⟨hI, hR, _⟩ := Finset.mem_filter.mp hc.1
        exact Finset.mem_filter.mpr ⟨hI, hR⟩
      have hcond : (u.1.1 / u.2) ∈ (Finset.Ioc a b).filter
          (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ u.1.2 ∈ Finset.Ioc c₂ d₂ :=
        ⟨h1, hc.2⟩
      simp only [hcond]
      exact hf
    · exact absurd rfl hf
  exact state_unique_of_fD_ne_zero hF hB0 hL1 hθζ (stateSetR_subset_stateSet127 hu) hfD
    (stateSetR_subset_stateSet127 hu') hpos

private lemma coprime_first_of_fDR_ne_zero127 {x ζ : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    {J D Y M₁ M₂ a b c₂ d₂ g : ℕ} {α β : ℕ → ℂ}
    {u : (ℕ × ℕ) × ℕ}
    (hu : u ∈ stateSetR x N k lam J D Y M₁ M₂ g)
    (hf : fDR x N ζ a b c₂ d₂ α β u ≠ 0) :
    Nat.Coprime u.1.1 N.natAbs := by
  obtain ⟨_, hdu, _, hpcu⟩ := mem_stateSetR_iff127.mp hu
  have hcop_c : Nat.Coprime u.2 N.natAbs := isProdCardR_coprime_N127 hpcu
  have hcop_m : Nat.Coprime (u.1.1 / u.2) N.natAbs := by
    unfold fDR at hf
    split_ifs at hf with hc
    · exact (Finset.mem_filter.mp hc.1).2.2
    · exact absurd rfl hf
  have heq : u.1.1 = u.2 * (u.1.1 / u.2) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdu)).symm
  rw [heq]
  exact hcop_c.mul_left hcop_m

/-! ## Section 4: Modular assembly helpers and `prop34_127_of_blocks` -/

private lemma card_alpha_bound127 {x δ ζ : ℝ} {N : ℤ} {M₁ a b : ℕ}
    (hxpos : 0 < x) (hL1 : 1 ≤ Real.log x) (hζpos : 0 < ζ)
    (hM₁lo : x ^ δ ≤ (M₁ : ℝ)) (hMa : M₁ ≤ a) (hb : b ≤ 2 * M₁)
    (h26 : 26 * Real.log x ^ ζ ≤ δ * Real.log x) :
    ((((Finset.Ioc a b).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
        Nat.Coprime m N.natAbs)).card : ℕ) : ℝ) ≤
    3 * (M₁ : ℝ) * Real.log x ^ (-ζ) := by
  have hsub : (Finset.Ioc a b).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs) ⊆
      (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) := by
    intro m hm
    obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨h1, h2⟩
  have hc : ((((Finset.Ioc a b).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)).card
        : ℕ) : ℝ) ≤
      ((((Finset.Ioc a b).filter
        (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (rough_card_le_three hxpos hL1 hζpos hM₁lo hMa hb h26)

private lemma card_beta_bound127 {x δ ζ ζβ : ℝ} {N : ℤ} {M₂ c₂ d₂ : ℕ} {βc : ℕ → ℂ}
    (hxpos : 0 < x) (hL1 : 1 ≤ Real.log x) (hζpos : 0 < ζ) (hζβ : ζβ = 0 ∨ ζβ = ζ)
    (hM₂lo : x ^ δ ≤ (M₂ : ℝ)) (hMc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (h26 : 26 * Real.log x ^ ζ ≤ δ * Real.log x)
    (hβsupp : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → βc n = 0) :
    ((((Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * Real.log x ^ (-ζβ) := by
  rcases hζβ with h0 | h0
  · rw [h0, neg_zero, Real.rpow_zero, mul_one]
    have hc1 : (((Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0)).card : ℝ) ≤
        ((Finset.Ioc c₂ d₂).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hc2 : ((Finset.Ioc c₂ d₂).card : ℝ) ≤ (M₂ : ℝ) := by
      rw [Nat.card_Ioc]; exact_mod_cast (show d₂ - c₂ ≤ M₂ by omega)
    linarith
  · rw [h0]
    have hsub : (Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0) ⊆
        (Finset.Ioc c₂ d₂).filter (fun n => n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ)) := by
      intro n hn
      obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
      by_contra hnr
      apply hne
      apply hβsupp n
      rintro ⟨_, _, _, h1 | h2⟩
      · rw [h0] at h1; linarith
      · exact hnr h2
    have hle : (((Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0)).card : ℝ) ≤
        ((((Finset.Ioc c₂ d₂).filter
          (fun n => n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (rough_card_le_three hxpos hL1 hζpos hM₂lo hMc hd h26)

private lemma piece3_bound127 {x ζ ι A₀ E Cbad : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α βc : ℕ → ℂ}
    (hLpos : 0 < Real.log x) (hCbad : 0 < Cbad)
    (hDy_card : ((DyadicR x ι lam Y).card : ℝ) ≤ Real.log x)
    (hbad_per : ∀ r ∈ DyadicR x ι lam Y,
      ‖pairTDR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
        pairADSR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
      Cbad * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))) :
    ‖∑ r ∈ DyadicR x ι lam Y, ((VmassR x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTDR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
          pairADSR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))‖ ≤
      Cbad * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  set L := Real.log x
  set V := VmassR x N k lam
  set Dy := DyadicR x ι lam Y
  have hper : ∀ r ∈ Dy,
      ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTDR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
          pairADSR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))‖ ≤
        Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
    intro r hr
    have hbd := hbad_per r hr
    have hDpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    have hscal : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hDpos.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal]
    calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
            ‖pairTDR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
              pairADSR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖
        ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
            (Cbad * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1))) :=
          mul_le_mul_of_nonneg_left hbd hscal
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
          field_simp [hDpos.ne']
  have hLE : L * L ^ (-(E + 1)) = L ^ (-E) := by
    have e : L * L ^ (-(E + 1)) = L ^ (1 : ℝ) * L ^ (-(E + 1)) := by rw [Real.rpow_one]
    rw [e, ← Real.rpow_add hLpos]; congr 1; ring
  calc _ ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTDR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r) -
            pairADSR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Dy, Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) :=
        Finset.sum_le_sum hper
    _ = (Dy.card : ℝ) * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ L * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) :=
        mul_le_mul_of_nonneg_right hDy_card (by positivity)
    _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L * L ^ (-(E + 1))) := by ring
    _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by rw [hLE]

private lemma piece4_per_scale127
    {x θ₂ ζ ι ϱ A₀ B₀ C E ζβ Mtr : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y D : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α βc : ℕ → ℂ}
    (hL1 : 1 < Real.log x) (hB0_pos : 0 < B₀) (hζ1 : ζ < 1) (hζpos : 0 < ζ)
    (hζβ : ζβ = 0 ∨ ζβ = ζ) (hϱ0 : 0 < ϱ) (hN : N ≠ 0) (hk : 1 ≤ k)
    (hD1 : 1 ≤ D) (hY1 : 1 ≤ Y) (hM₁1 : 1 ≤ M₁) (hM₂1 : 1 ≤ M₂)
    (hJ1 : 1 ≤ Jpar x ι) (hR1 : 1 ≤ Rpar x ϱ)
    (hDhi : D ≤ (4 * Y) ^ (2 * Jpar x ι)) (hJle : (Jpar x ι : ℝ) ≤ Real.log x ^ ι)
    (hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * Real.log x ^ θ₂)
    (h2R_θι : Real.log x ^ (θ₂ + ι) ≤ 2 * (Rpar x ϱ : ℝ))
    (h2R_ϱ : Real.log x ^ ϱ ≤ 2 * (Rpar x ϱ : ℝ))
    (h2θζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    (hψ : IsCutoff ψ) (hFam : Family x k lam B₀ θ₂)
    (hα : ∀ m, ‖α m‖ ≤ Real.log x ^ C) (hβ : ∀ n, ‖βc n‖ ≤ Real.log x ^ C)
    (hMtr0 : 0 ≤ Mtr)
    (hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
        Nat.Coprime m N.natAbs)).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * Real.log x ^ (-ζ))
    (hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * Real.log x ^ (-ζβ))
    (hTR_bd : ‖TRSR x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ /
        (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
      Mtr * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar127 C E ζ ζβ)) :
    ‖((VmassR x N k lam ^ 2 / (D : ℝ) : ℝ) : ℂ) *
      pairADSR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D‖ ≤
    (9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ))) *
      VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) *
      (kappaJR x N k lam (Jpar x ι) * ((CsetDR x N k lam (Jpar x ι) D Y M₁ b).card : ℝ) /
        ((D : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) := by
  set L := Real.log x
  set V := VmassR x N k lam
  set J := Jpar x ι
  set R := Rpar x ϱ
  have hLpos : 0 < L := by linarith
  have hκ0 : 0 ≤ kappaJR x N k lam J := by
    unfold kappaJR; exact div_nonneg (by positivity) (pow_nonneg (VmassR_nonneg127 x N k lam) _)
  have hαstar : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  set f := fDR x N ζ a b c₂ d₂ (fun m => star (α m)) βc
  have hf_bd : ∀ u, ‖f u‖ ≤ L ^ (2 * C) := by
    intro u
    simp only [f, fDR]
    split_ifs
    · rw [norm_mul, norm_star]
      calc ‖α (u.1.1 / u.2)‖ * ‖βc u.1.2‖ ≤ L ^ C * L ^ C :=
            mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by positivity)
        _ = L ^ (2 * C) := by rw [← Real.rpow_add hLpos]; congr 1; ring
    · rw [norm_zero]; positivity
  have huniq : ∀ g, ∀ u ∈ stateSetR x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
      ∀ u' ∈ stateSetR x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u :=
    fun g u hu hf u' hu' hpos =>
      state_unique_of_fDR_ne_zero127 hFam hB0_pos hL1 h2θζ hu hf hu' hpos
  have hpair := pairASR_le127 (x := x) (N := N) (k := k) (lam := lam) (η := η) (ψ := ψ)
    (A₀ := A₀) (h := h) (J := J) (R := R) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂)
    KcShiftTII.lem51 KcShiftTII.lem52 f (L ^ (2 * C)) hκ0 (by positivity) hf_bd
    hψ hD1 hY1 hM₁1 hR1 hN huniq
  have hcop : ∀ g, ∀ u ∈ stateSetR x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
      Nat.Coprime u.1.1 N.natAbs :=
    fun _ _ hu hf => coprime_first_of_fDR_ne_zero127 hu hf
  have hnf := normSq_fDR_le127 (x := x) (ζ := ζ) (N := N) (k := k) (lam := lam)
    (J := J) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂) (a := a) (b := b) (c₂ := c₂) (d₂ := d₂)
    (α := fun m => star (α m)) (β := βc) (A := L ^ C) (B := L ^ C) hN hαstar hβ hcop
  set sD : ℝ := kappaJR x N k lam J * ((CsetDR x N k lam J D Y M₁ b).card : ℝ) /
    ((D : ℝ) * (Y : ℝ)) with hsDdef
  have hsD0 : 0 ≤ sD := by positivity
  have hnorm_le : kappaJR x N k lam J *
        ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetR x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2 ≤
      9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
    have hLC4 : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
      congr 1; push_cast; ring
    have hLcomb : L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ) = L ^ (4 * C - ζ - ζβ) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
    have hnf2 : ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetR x N k lam J D Y M₁ M₂ g,
          ‖f u‖ ^ 2 ≤
        L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
          ((CsetDR x N k lam J D Y M₁ b).card : ℝ) := by
      refine hnf.trans ?_
      rw [hLC4]
      have h1 := mul_le_mul_of_nonneg_left hIm_bd (show 0 ≤ L ^ (4 * C) by positivity)
      have h2 := mul_le_mul h1 hIn_bd (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    have hDYpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
    calc kappaJR x N k lam J *
            ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSetR x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2
        ≤ kappaJR x N k lam J *
            (L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
              ((CsetDR x N k lam J D Y M₁ b).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hnf2 hκ0
      _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) *
            (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ)) * sD := by
          rw [hsDdef]
          have hcancel : ((D : ℝ) * (Y : ℝ)) *
              (kappaJR x N k lam J * ((CsetDR x N k lam J D Y M₁ b).card : ℝ) /
                ((D : ℝ) * (Y : ℝ))) =
              kappaJR x N k lam J * ((CsetDR x N k lam J D Y M₁ b).card : ℝ) :=
            mul_div_cancel₀ _ hDYpos.ne'
          linear_combination
            -(9 * (M₁ : ℝ) * (M₂ : ℝ) * (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ))) * hcancel
      _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
          rw [hLcomb]
  have h1θ0 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) := by
    have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    have : 1 / (2 * (R : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hpair' : ‖pairADSR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D‖ ≤
      (9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD) ^
          (1 - 1 / (2 * (R : ℝ))) *
        (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 *
          ‖TRSR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
    refine hpair.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
    exact Real.rpow_le_rpow
      (mul_nonneg hκ0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
      hnorm_le h1θ0
  have hFpar_eq : Fpar127 C E ζ ζβ = Fpar C E ζ ζβ := by unfold Fpar127 Fpar; ring
  rw [hFpar_eq] at hTR_bd
  exact piece4_scale_le (V := V) (κ := kappaJR x N k lam J) (sD := sD) (Mtr := Mtr)
    hL1 hζpos hζ1 hζβ hϱ0 hD1 hY1 hM₁1 hM₂1 hJ1 hR1 hk hκ0 hsD0 hMtr0
    hDhi hJle hlog4Y h2R_θι h2R_ϱ hpair' hTR_bd

private lemma piece4_sum_bound127
    {x θ₂ ζ ι ϱ δ A₀ B₀ C E ζβ Cctr Ctr Csd : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α βc : ℕ → ℂ}
    (hL1 : 1 < Real.log x) (hB0_pos : 0 < B₀) (hζ1 : ζ < 1) (hζpos : 0 < ζ)
    (hζβ : ζβ = 0 ∨ ζβ = ζ) (hϱ0 : 0 < ϱ) (hN : N ≠ 0) (hk : 1 ≤ k)
    (hY1 : 1 ≤ Y) (hM₁1 : 1 ≤ M₁) (hM₂1 : 1 ≤ M₂)
    (hJ1 : 1 ≤ Jpar x ι) (hR1 : 1 ≤ Rpar x ϱ)
    (hJle : (Jpar x ι : ℝ) ≤ Real.log x ^ ι)
    (hlog4Y : Real.log ((4 * Y : ℕ) : ℝ) ≤ 3 * (k : ℝ) * Real.log x ^ θ₂)
    (h2R_θι : Real.log x ^ (θ₂ + ι) ≤ 2 * (Rpar x ϱ : ℝ))
    (h2R_ϱ : Real.log x ^ ϱ ≤ 2 * (Rpar x ϱ : ℝ))
    (h2θζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    (hψ : IsCutoff ψ) (hFam : Family x k lam B₀ θ₂)
    (hα : ∀ m, ‖α m‖ ≤ Real.log x ^ C) (hβ : ∀ n, ‖βc n‖ ≤ Real.log x ^ C)
    (hCctr : 0 < Cctr) (hCtr : 0 < Ctr)
    (hDy_MR : ∀ r ∈ DyadicR x ι lam Y, MinorRangesR x δ N k lam (Jpar x ι) M₁ M₂ Y (2 ^ r))
    (hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
        Nat.Coprime m N.natAbs)).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * Real.log x ^ (-ζ))
    (hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => βc n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * Real.log x ^ (-ζβ))
    (hctr_per : ∀ r ∈ DyadicR x ι lam Y,
      ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rv ∈ Set.Icc (0 : ℝ) 1,
        ‖MRSR x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) (2 ^ r) Y M₁ M₂
            (Wpar (Rpar x ϱ) (2 ^ r) Y) s t₀ rv‖ ≤
          Cctr * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar127 C E ζ ζβ))
    (htr_per : ∀ r ∈ DyadicR x ι lam Y, ∀ Msup : ℝ, 0 ≤ Msup →
      (∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rv ∈ Set.Icc (0 : ℝ) 1,
        ‖MRSR x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) (2 ^ r) Y M₁ M₂
            (Wpar (Rpar x ϱ) (2 ^ r) Y) s t₀ rv‖ ≤ Msup) →
      ‖TRSR x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) (2 ^ r) Y M₁ M₂ /
          ((((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        Ctr * (Msup + Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar127 C E ζ ζβ)))
    (hsd_bd : ∑ r ∈ DyadicR x ι lam Y,
        (kappaJR x N k lam (Jpar x ι) * ((CsetDR x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ Csd) :
    ‖∑ r ∈ DyadicR x ι lam Y, ((VmassR x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairADSR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
      ((9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Ctr * (Cctr + 1) + 1) * Real.exp (2 / ϱ))) *
        Csd) * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  set L := Real.log x
  set V := VmassR x N k lam
  set J := Jpar x ι
  set R := Rpar x ϱ
  set Dy := DyadicR x ι lam Y
  set F := Fpar127 C E ζ ζβ
  set Mtr : ℝ := Ctr * (Cctr + 1) with hMtrdef
  set K4 : ℝ := 9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ))
  have hper : ∀ r ∈ Dy,
      ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairADSR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
      K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
        (kappaJR x N k lam J * ((CsetDR x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
    intro r hr
    have hMR := hDy_MR r hr
    have hTR_bd := htr_per r hr (Cctr * L ^ (-(2 * (R : ℝ)) * F)) (by positivity) (hctr_per r hr)
    have hTR_bd' : ‖TRSR x N k lam η ψ A₀ h J R (2 ^ r) Y M₁ M₂ /
          ((((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        Mtr * L ^ (-(2 * (R : ℝ)) * F) := by
      refine hTR_bd.trans_eq ?_; rw [hMtrdef]; ring
    exact piece4_per_scale127 hL1 hB0_pos hζ1 hζpos hζβ hϱ0 hN hk
      Nat.one_le_two_pow hY1 hM₁1 hM₂1 hJ1 hR1 hMR.2.2.2.2.2.2.2.2 hJle hlog4Y h2R_θι h2R_ϱ
      h2θζ hψ hFam hα hβ (by positivity) hIm_bd hIn_bd hTR_bd'
  calc _ ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairADSR x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Dy, K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
          (kappaJR x N k lam J * ((CsetDR x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
            (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) :=
        Finset.sum_le_sum hper
    _ = K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
          ∑ r ∈ Dy, (kappaJR x N k lam J * ((CsetDR x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
            (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
        rw [← Finset.mul_sum]
    _ ≤ K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) * Csd :=
        mul_le_mul_of_nonneg_left hsd_bd (by positivity)
    _ = (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring

private lemma norm_four_split127 {q0 s1 : ℂ} {Dy : Finset ℕ} {c t a : ℕ → ℂ} {B1 B2 B3 B4 : ℝ}
    (h1 : ‖q0 - s1‖ ≤ B1)
    (h2 : ‖s1 - ∑ r ∈ Dy, c r * t r‖ ≤ B2)
    (h3 : ‖∑ r ∈ Dy, c r * (t r - a r)‖ ≤ B3)
    (h4 : ‖∑ r ∈ Dy, c r * a r‖ ≤ B4) :
    ‖q0‖ ≤ B1 + B2 + B3 + B4 := by
  have hsplit : (∑ r ∈ Dy, c r * (t r - a r)) + (∑ r ∈ Dy, c r * a r) =
      ∑ r ∈ Dy, c r * t r := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hdec : q0 = (q0 - s1) + (s1 - ∑ r ∈ Dy, c r * t r) +
      (∑ r ∈ Dy, c r * (t r - a r)) + (∑ r ∈ Dy, c r * a r) := by
    linear_combination -hsplit
  rw [hdec]
  have t1 := norm_add_le (q0 - s1) (s1 - ∑ r ∈ Dy, c r * t r)
  have t2 := norm_add_le ((q0 - s1) + (s1 - ∑ r ∈ Dy, c r * t r))
    (∑ r ∈ Dy, c r * (t r - a r))
  have t3 := norm_add_le
    ((q0 - s1) + (s1 - ∑ r ∈ Dy, c r * t r) + (∑ r ∈ Dy, c r * (t r - a r)))
    (∑ r ∈ Dy, c r * a r)
  linarith only [t1, t2, t3, h1, h2, h3, h4]

private lemma prop34_127_at_x
    {θ₂ ζ ι ϱ δ C E ε₁ ζβ Cexc C93 Csd Cbad Ctr Cctr x : ℝ} {k : ℕ}
    {η ψ : ℝ → ℝ}
    (hθ₂0 : 0 < θ₂) (hζ1 : ζ < 1) (hζpos : 0 < ζ) (hι : 0 < ι) (hθιϱ : θ₂ + ι < ϱ)
    (hϱ0 : 0 < ϱ) (hδ0 : 0 < δ) (hζβ : ζβ = 0 ∨ ζβ = ζ) (hk : 1 ≤ k)
    (hCbad : 0 < Cbad) (hCctr : 0 < Cctr) (hCtr : 0 < Ctr)
    (hB0_pos : 0 < B0127 C E ζ ζβ ι ϱ ε₁ k)
    (hψ : IsCutoff ψ)
    (hx3 : 3 ≤ x) (hL2 : 2 ≤ Real.log x)
    (h26 : 26 * Real.log x ^ ζ ≤ δ * Real.log x)
    (h2θζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ)
    (hkL2 : 2 ≤ (k : ℝ) * Real.log x ^ θ₂)
    (h13k : 13 * (k : ℝ) * Real.log x ^ (θ₂ + ι) ≤ Real.log x)
    (hexc_x : ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
      TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
      ∀ (h : ℕ → ℂ), (∀ a', ‖h a'‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
        ‖((QYR x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
          QmajYR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y -
          SminPrimR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc‖ ≤
        Cexc * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E))
    (h93_x : ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
      TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
      ∀ (h : ℕ → ℂ), (∀ a', ‖h a'‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
        ‖SminPrimR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc -
          ∑ r ∈ DyadicR x ι lam Y, ((VmassR x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTDR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
        C93 * VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E))
    (hsd_x : ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ lam : ℕ → ℝ, Family x k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) θ₂ →
      ∀ Y M₁ b : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty → 1 ≤ M₁ → b ≤ 2 * M₁ →
        ∑ r ∈ DyadicR x ι lam Y,
          (kappaJR x N k lam (Jpar x ι) * ((CsetDR x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
            (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ Csd)
    (hbad_x : ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ lam : ℕ → ℝ, Family x k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) θ₂ →
      ∀ M₁ M₂ a b c₂ d₂ Y D : ℕ, MinorRangesR x δ N k lam (Jpar x ι) M₁ M₂ Y D →
        M₁ ≤ a → b ≤ 2 * M₁ → M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
      ∀ α βc : ℕ → ℂ, (∀ m, ‖α m‖ ≤ Real.log x ^ C) → (∀ n, ‖βc n‖ ≤ Real.log x ^ C) →
      ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
        ‖pairTDR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D -
          pairADSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D‖ ≤
        Cbad * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1)))
    (htr_x : ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ lam : ℕ → ℝ, Family x k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) θ₂ →
      ∀ M₁ M₂ Y D : ℕ, MinorRangesR x δ N k lam (Jpar x ι) M₁ M₂ Y D →
      ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
      ∀ Msup : ℝ, 0 ≤ Msup →
        (∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rv ∈ Set.Icc (0 : ℝ) 1,
          ‖MRSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂
              (Wpar (Rpar x ϱ) D Y) s t₀ rv‖ ≤ Msup) →
        ‖TRSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ /
            (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
          Ctr * (Msup + Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar127 C E ζ ζβ)))
    (hctr_x : ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
      ∀ lam : ℕ → ℝ, Family x k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) θ₂ →
      ∀ M₁ M₂ Y D : ℕ, MinorRangesR x δ N k lam (Jpar x ι) M₁ M₂ Y D →
      ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
      ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rv ∈ Set.Icc (0 : ℝ) 1,
        ‖MRSR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂
            (Wpar (Rpar x ϱ) D Y) s t₀ rv‖ ≤
          Cctr * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * Fpar127 C E ζ ζβ)) :
    ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) →
    ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
      TIIData127 x N k lam (B0127 C E ζ ζβ ι ϱ ε₁ k) δ ε₁ θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
    ∀ (h : ℕ → ℂ), (∀ a', ‖h a'‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y → (AYR x N k lam Y).Nonempty →
      ‖((QYR x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y : ℝ) : ℂ) -
          QmajYR x N k lam η ψ (A0127 C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc Y‖ ≤
        (Cexc + C93 + Cbad +
          (9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Ctr * (Cctr + 1) + 1) *
            Real.exp (2 / ϱ))) * Csd) *
        VmassR x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E) := by
  intro N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY1 hAY
  have hD' := hD
  obtain ⟨hFam, hM₁lo, hM₂max, hX34, hX1, hMa, _, hb, hMc, _, hd, hα, hβ, _, hβsupp⟩ := hD'
  set L := Real.log x
  set J := Jpar x ι
  set R := Rpar x ϱ
  set Dy := DyadicR x ι lam Y
  have hxpos : 0 < x := by linarith only [hx3]
  have hx1 : 1 ≤ x := by linarith only [hx3]
  have hL1 : 1 < L := by linarith only [hL2]
  have hLpos : 0 < L := by linarith only [hL2]
  have hM₂lo : x ^ δ ≤ (M₂ : ℝ) := (le_max_left _ _).trans hM₂max
  have hxδ1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ0.le
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast (hxδ1.trans hM₁lo)
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast (hxδ1.trans hM₂lo)
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hAY_old : (AY x N k lam Y).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAY
    exact ⟨a₀, AYR_subset_AY_p34_127 hFam hB0_pos hL1 hY1 ha₀⟩
  obtain ⟨hlog4Y, hDy_card, h2R_θι⟩ :=
    dyadic_log_bounds hFam hB0_pos hL1 hθ₂0 hι hθιϱ hk hY1 hAY_old hkL2 h13k
  have h2R_ϱ : L ^ ϱ ≤ 2 * (R : ℝ) := two_Rpar_ge x ϱ hϱ0.le hL1.le
  have hDy_MR : ∀ r ∈ Dy, MinorRangesR x δ N k lam J M₁ M₂ Y (2 ^ r) := by
    intro r hr
    obtain ⟨hr_rng, hr_lo⟩ := Finset.mem_filter.mp hr
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨hM₁lo, hM₂lo, hX34, hX1, hY1, hAY, Nat.one_le_two_pow, hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  have hP1 := hexc_x N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY1 hAY
  have hP2 := h93_x N hN hN35 lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY1 hAY
  have hP3 := piece3_bound127 hLpos hCbad hDy_card fun r hr =>
    hbad_x N hN hN35 lam hFam M₁ M₂ a b c₂ d₂ Y (2 ^ r) (hDy_MR r hr) hMa hb hMc hd α βc hα hβ h hh
  have hIm_bd := card_alpha_bound127 (N := N) hxpos hL1.le hζpos hM₁lo hMa hb h26
  have hIn_bd := card_beta_bound127 hxpos hL1.le hζpos hζβ hM₂lo hMc hd h26 hβsupp
  have hP4 := piece4_sum_bound127 hL1 hB0_pos hζ1 hζpos hζβ hϱ0 hN hk
    hY1 hM₁1 hM₂1 hJ1 hR1 hJle hlog4Y h2R_θι h2R_ϱ h2θζ hψ hFam hα hβ hCctr hCtr
    hDy_MR hIm_bd hIn_bd
    (fun r hr => hctr_x N hN hN35 lam hFam M₁ M₂ Y (2 ^ r) (hDy_MR r hr) h hh)
    (fun r hr => htr_x N hN hN35 lam hFam M₁ M₂ Y (2 ^ r) (hDy_MR r hr) h hh)
    (hsd_x N hN hN35 lam hFam Y M₁ b hY1 hAY hM₁1 hb)
  have hcomb := norm_four_split127 hP1 hP2 hP3 hP4
  refine hcomb.trans_eq ?_
  ring

theorem prop34_127_of_blocks
    (hexc : Excise127Stmt)
    (h93 : L93Sabs127Stmt)
    (hsd : SDSum127Stmt)
    (hbad : MinBad127Stmt)
    (htr : MinTransfer127Stmt)
    (hctr : MinContr127Stmt) :
    Prop34_127Stmt := by
  intro θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  have hP' := hP
  obtain ⟨hθ₂0, hθ₂h, hθ₂ζ, hζ1, _hζ56, hι, hθιϱ, hϱ1, hδ0, _hδ1, _hC, _hE,
    _hε10, _hε1δ, hζβ, _hF0, hk, _hιk⟩ := hP'
  obtain ⟨_, _, _, _, _, _, _, _, hB36, _, _, _, _, _⟩ := paramHyp127_facts hP
  set B₀ := B0127 C E ζ ζβ ι ϱ ε₁ k
  have hB0_pos : 0 < B₀ := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  have hζpos : 0 < ζ := by linarith
  have hθι1 : θ₂ + ι < 1 := by linarith
  obtain ⟨Cexc, hCexc, x_exc, _hx_exc3, hexc_app⟩ :=
    hexc θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  obtain ⟨C93, hC93, x_93, _hx_933, h93_app⟩ :=
    h93 θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  obtain ⟨Csd, hCsd, x_sd, _hx_sd3, hsd_app⟩ :=
    hsd θ₂ ι ϱ B₀ k hθ₂0 hθ₂h hι hθιϱ hϱ1 hB36 hk
  obtain ⟨Cbad, hCbad, x_bad, _hx_bad3, hbad_app⟩ :=
    hbad θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  obtain ⟨Ctr, hCtr, x_tr, _hx_tr3, htr_app⟩ :=
    htr θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  obtain ⟨Cctr, hCctr, x_ctr, _hx_ctr3, hctr_app⟩ :=
    hctr θ₂ ζ ι ϱ δ C E ε₁ ζβ k hP η ψ hη hψ
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      2 ≤ L ∧
      3 * L ^ θ₂ ≤ L ^ ζ ∧
      (26 / δ) * L ^ ζ ≤ L ^ (1 : ℝ) ∧
      2 ≤ L ^ θ₂ ∧
      13 * (k : ℝ) * L ^ (θ₂ + ι) ≤ L ^ (1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), ev_rpow' 3 θ₂ ζ hθ₂ζ,
      ev_rpow' (26 / δ) ζ 1 hζ1, (tendsto_rpow_atTop hθ₂0).eventually_ge_atTop 2,
      ev_rpow' (13 * (k : ℝ)) (θ₂ + ι) 1 hθι1] with L a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  set K4 : ℝ := 9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Ctr * (Cctr + 1) + 1) * Real.exp (2 / ϱ))
  set Ctot : ℝ := Cexc + C93 + Cbad + K4 * Csd
  have hCtot_pos : 0 < Ctot := by positivity
  set x₀ : ℝ := max (max (max x_exc x_93) (max x_sd x_bad))
    (max (max x_tr x_ctr) (max 3 (Real.exp L₀)))
  have hx0_3 : 3 ≤ x₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Ctot, hCtot_pos, x₀, hx0_3, fun x hx => ?_⟩
  have hxx_exc : x_exc ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_93 : x_93 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_sd : x_sd ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_bad : x_bad ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_tr : x_tr ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hxx_ctr : x_ctr ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hx0_3 hx
  have hxpos : 0 < x := by linarith only [hx3]
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hL2, h3θζ, h26δ, h2θ, h13k⟩ := hL₀ _ hLge
  have hLpos : 0 < Real.log x := by linarith only [hL2]
  rw [Real.rpow_one] at h26δ h13k
  have h26 : 26 * Real.log x ^ ζ ≤ δ * Real.log x := by
    have := mul_le_mul_of_nonneg_left h26δ hδ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hδ0.ne'] at this
  have h2θζ : 2 * Real.log x ^ θ₂ < Real.log x ^ ζ := by
    have : 0 < Real.log x ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith only [h3θζ, this]
  have hkL2 : 2 ≤ (k : ℝ) * Real.log x ^ θ₂ := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith only [hk1r, h2θ]
  exact prop34_127_at_x hθ₂0 hζ1 hζpos hι hθιϱ hϱ0 hδ0 hζβ hk hCbad hCctr hCtr hB0_pos hψ
    hx3 hL2 h26 h2θζ hkL2 h13k (hexc_app x hxx_exc) (h93_app x hxx_93) (hsd_app x hxx_sd)
    (hbad_app x hxx_bad) (htr_app x hxx_tr) (hctr_app x hxx_ctr)

end KcShiftCor127
