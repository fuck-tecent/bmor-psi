import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P019
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P047

/- Original component Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Prod.
Source SHA256 814b38dede768c9640245e38ce8f2b2250536ac924d1c7c9cca667bdc12c505c; Git blob 1cca6b62518fdb413914f5d51057973823db0a1d.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Products of marks (owner MN): forked from `prodCard_sum_inv_le` and the product lemmas of
Conjectures.Goldbach.ChowlaMinorArcDeterminantForm (origin/main 94ecfa98c), with the marks of
an admissible family. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm26.MinRed

open KcThm26

open Classical in
/-- `(m!)^k ∑ 1/c ≤ V^m` over products `c` of `m` distinct marks from each `P i`. -/
lemma prodCard_sum_inv_le {N k m M : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j)) :
    let P := markSet N k lam
    let V := Vmass N k lam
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
            (mem_markSet.mp ((Finset.mem_powersetCard.mp (hS j)).1 hp)).2.1.pos).ne'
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
          (fun p hp => (mem_markSet.mp ((Finset.mem_powersetCard.mp (hS j)).1 hp)).2.1)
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


/-- A product of `m` distinct marks from each `P i` is the product of a disjoint union of marks. -/
lemma prodCard_eq_prod_biUnion {N k : ℕ} {lam : ℕ → ℝ} {m : ℕ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j))
    (S : Fin k → Finset ℕ) (hS : ∀ i, S i ∈ (markSet N k lam i).powersetCard m) :
    (∏ i, ∏ p ∈ S i, p) = ∏ p ∈ Finset.univ.biUnion S, p ∧
      (Finset.univ.biUnion S).card = k * m ∧
      ∀ p ∈ Finset.univ.biUnion S, ∃ i, p ∈ markSet N k lam i := by
  classical
  have hsub : ∀ i, S i ⊆ markSet N k lam i := fun i => (Finset.mem_powersetCard.mp (hS i)).1
  have hpd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact Finset.disjoint_of_subset_left (hsub i)
      (Finset.disjoint_of_subset_right (hsub j) (hdisj i j hij))
  refine ⟨(Finset.prod_biUnion hpd).symm, ?_, ?_⟩
  · rw [Finset.card_biUnion hpd]
    simp only [fun i => (Finset.mem_powersetCard.mp (hS i)).2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    exact ⟨i, hsub i hi⟩

open Classical in
/-- Properties of a product of `m` distinct marks from each `P i` (cf. `prodCard_props` of
ChowlaMinorArcDeterminantForm). -/
lemma prodCard_props {N k m c : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j))
    (hk : 1 ≤ k) (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1)) :
    (∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSet N k lam i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p) →
      Squarefree c ∧ Nat.Coprime c N ∧ c.primeFactors.card = k * m ∧
      (∀ p : ℕ, p.Prime → p ∣ c → ∃ i, p ∈ markSet N k lam i) ∧
      Real.exp ((m : ℝ) * lam 1) ≤ (c : ℝ) := by
  rintro ⟨S, hS, rfl⟩
  obtain ⟨heq, hcard, hmem⟩ := prodCard_eq_prod_biUnion hdisj S hS
  set U := Finset.univ.biUnion S with hU
  have hprime : ∀ p ∈ U, p.Prime := fun p hp => by
    obtain ⟨i, hi⟩ := hmem p hp; exact (mem_markSet.mp hi).2.1
  obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes U id hprime (Set.injOn_id _)
  simp only [id, Finset.image_id] at hsq hpf
  rw [heq]
  refine ⟨hsq, ?_, ?_, ?_, ?_⟩
  · refine Nat.Coprime.prod_left fun p hp => ?_
    obtain ⟨i, hi⟩ := hmem p hp
    have h := mem_markSet.mp hi
    exact h.2.1.coprime_iff_not_dvd.mpr h.2.2.1
  · rw [hpf, hcard]
  · intro p hp hpd
    have hne : (∏ p ∈ U, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hprime q hq).ne_zero
    have : p ∈ (∏ p ∈ U, p).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hne⟩
    rw [hpf] at this
    exact hmem p this
  · have hlow : ∀ p ∈ U, Real.exp (lam 1) ≤ (p : ℝ) := by
      intro p hp
      obtain ⟨i, hi⟩ := hmem p hp
      have h := mem_markSet.mp hi
      exact le_trans (Real.exp_le_exp.mpr (hle i)) h.2.2.2.1.le
    rw [Nat.cast_prod]
    calc Real.exp ((m : ℝ) * lam 1) ≤ Real.exp (((k * m : ℕ) : ℝ) * lam 1) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_right _ hlam.le
          exact_mod_cast Nat.le_mul_of_pos_left m hk
      _ = ∏ _p ∈ U, Real.exp (lam 1) := by
          rw [Finset.prod_const, hcard, ← Real.exp_nat_mul]
      _ ≤ ∏ p ∈ U, (p : ℝ) := prod_le_prod_nonneg (fun _ _ => (Real.exp_pos _).le) hlow

/-- Upper bound for a product of `m` marks from each `P i` at a scale `Y` that meets `A`
(cf. `prodCard_bounds_of_nonempty` of ChowlaMinorArcDeterminantForm). -/
lemma prodCard_le_of_AY {N k m d Y : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j))
    (hA : (AY N k lam Y).Nonempty)
    (hd : ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSet N k lam i).powersetCard m) ∧
        d = ∏ i, ∏ p ∈ S i, p) :
    d ≤ (4 * Y) ^ (2 * m) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  unfold AY at ha₀
  obtain ⟨ha₀I, ha₀A⟩ := Finset.mem_filter.mp ha₀
  obtain ⟨f, hf, ha₀eq⟩ := (inA_iff_prod hdisj a₀).mp ha₀A
  obtain ⟨S, hS, rfl⟩ := hd
  have hstep : ∀ i, ∏ p ∈ S i, p ≤ (f i ^ 2) ^ m := by
    intro i
    have hcard := (Finset.mem_powersetCard.mp (hS i)).2
    rw [← hcard]
    refine Finset.prod_le_pow_card _ _ _ fun p hp => ?_
    have hpi := mem_markSet.mp ((Finset.mem_powersetCard.mp (hS i)).1 hp)
    have hfi := mem_markSet.mp (hf i)
    have h1 : (p : ℝ) < ((f i ^ 2 : ℕ) : ℝ) := by
      calc (p : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := hpi.2.2.2.2
        _ = Real.exp (lam ((i : ℕ) + 1)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ < ((f i : ℕ) : ℝ) ^ 2 := by
            apply pow_lt_pow_left₀ hfi.2.2.2.1 (Real.exp_pos _).le (by norm_num)
        _ = ((f i ^ 2 : ℕ) : ℝ) := by push_cast; ring
    exact_mod_cast h1.le
  calc ∏ i, ∏ p ∈ S i, p ≤ ∏ i, (f i ^ 2) ^ m := Finset.prod_le_prod fun i _ => hstep i
    _ = a₀ ^ (2 * m) := by
          rw [ha₀eq, ← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by rw [pow_mul]
    _ ≤ (4 * Y) ^ (2 * m) := Nat.pow_le_pow_left (Finset.mem_Icc.mp ha₀I).2 _

end KcThm26.MinRed

end
end SourcePart001

