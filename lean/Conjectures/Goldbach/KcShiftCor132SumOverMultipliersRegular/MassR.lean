import Mathlib
import Conjectures.Goldbach.KcShiftLem72MultiplierMass
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs

/-!
# Regular-shift multiplier mass asymptotic (`KcShiftReg.massR`)

Proves the `Moreover` clause of Corollary 13.2 uniformly for all even `N ≠ 0` with
`0 < |N| ≤ x^θ` and every admissible family with exclusion modulus `N`.
-/

namespace KcShiftReg

open Finset KcShiftP71

section MassR

open Classical

private lemma lam_one_le_71 {x B₀ θ₂ : ℝ} {k : ℕ} {lam : ℕ → ℝ}
    (hF : Fam71 x k lam B₀ θ₂) (hB : 0 < B₀) (hL1 : 1 < Real.log x) :
    ∀ i : ℕ, 1 ≤ i → i ≤ k → lam 1 ≤ lam i := by
  have hpos : 0 < lam 1 := lt_of_lt_of_le (mul_pos hB (Real.log_pos hL1)) hF.1
  intro i hi hik
  induction i with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_rfl
    · have ihn := ih hn (by omega)
      have h7 := hF.2.2 n hn (by omega)
      linarith

private lemma lam_mono_71 {x B₀ θ₂ : ℝ} {k : ℕ} {lam : ℕ → ℝ}
    (hF : Fam71 x k lam B₀ θ₂) (hB : 0 < B₀) (hL1 : 1 < Real.log x) :
    ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ k → lam i ≤ lam j := by
  have hpos : 0 < lam 1 := lt_of_lt_of_le (mul_pos hB (Real.log_pos hL1)) hF.1
  have h1le := lam_one_le_71 hF hB hL1
  intro i j hi hij hjk
  induction j with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have ihn := ih (by omega) (by omega)
      have h7 := hF.2.2 n (by omega) (by omega)
      have hn0 : 0 < lam n := lt_of_lt_of_le hpos (h1le n (by omega) (by omega))
      linarith

private lemma lam_seven_71 {x B₀ θ₂ : ℝ} {k : ℕ} {lam : ℕ → ℝ}
    (hF : Fam71 x k lam B₀ θ₂) (hB : 0 < B₀) (hL1 : 1 < Real.log x) :
    ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k → 7 * lam i ≤ lam j := by
  have hpos : 0 < lam 1 := lt_of_lt_of_le (mul_pos hB (Real.log_pos hL1)) hF.1
  have h1le := lam_one_le_71 hF hB hL1
  have hmo := lam_mono_71 hF hB hL1
  intro i j hi hij hjk
  have h7 := hF.2.2 i hi (by omega)
  have hm := hmo (i + 1) j (by omega) (by omega) hjk
  linarith

private lemma squarefree_prod_distinct_primes {α : Type*} (s : Finset α) (f : α → ℕ)
    (hp : ∀ a ∈ s, (f a).Prime) (hinj : Set.InjOn f s) :
    Squarefree (∏ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : (f a).Prime := hp a (Finset.mem_insert_self a s)
    have hps : ∀ b ∈ s, (f b).Prime := fun b hb => hp b (Finset.mem_insert_of_mem hb)
    have hs_sq := ih hps (hinj.mono (Finset.subset_insert a s))
    have hcop : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      refine Nat.Coprime.prod_right fun b hb => ?_
      have hpb : (f b).Prime := hps b hb
      have hne : f a ≠ f b := fun heq =>
        ha (hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) heq ▸ hb)
      exact (Nat.coprime_primes hpa hpb).mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hs_sq⟩

private lemma prod_le_prod_real_m {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hfgs : ∀ b ∈ s, f b ≤ g b := fun b hb => hfg b (Finset.mem_insert_of_mem hb)
    exact mul_le_mul hfga (ih hfs hfgs) (Finset.prod_nonneg hfs) (hfa.trans hfga)

set_option maxHeartbeats 800000 in
theorem massR : MassRStmt := by
  intro θ θ₂ B₀ k hθ0 hθh hθ₂0 hθ₂h hB₀ hk
  obtain ⟨D, hD, hband⟩ := KcLem72Hunt.band_bound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set D' : ℝ := D + 1 with hD'def
  have hD' : 0 < D' := by linarith
  refine ⟨(k : ℝ) * 2 ^ k * D' / (Real.log 2) ^ k,
    div_pos (mul_pos (mul_pos hk0 (by positivity)) hD') (pow_pos hlog2 k),
    Real.exp (Real.exp (6 * D' + 100)), ?_, ?_⟩
  · have h1 := Real.add_one_le_exp (Real.exp (6 * D' + 100))
    have h2 := Real.add_one_le_exp (6 * D' + 100)
    linarith
  intro x hx L N hN hNe hNx lam hF
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hLA : Real.exp (6 * D' + 100) ≤ L := by
    change Real.exp (6 * D' + 100) ≤ Real.log x
    rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hL100 : 100 ≤ L := by
    have := Real.add_one_le_exp (6 * D' + 100); linarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hlL : 6 * D' + 100 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLA
  have hlL0 : 0 < Real.log L := by linarith
  have he1 : D' / Real.log L ≤ 1 / 6 := by
    rw [div_le_iff₀ hlL0]; linarith
  have hlam1_ge : 36 * Real.log L ≤ lam 1 := by
    have h1 := hF.1
    nlinarith
  have hlam1_pos : 0 < lam 1 := by linarith
  have hlam_mono := lam_mono_71 hF (by linarith) hL1
  have hlam_seven := lam_seven_71 hF (by linarith) hL1
  -- Full bands P0 i (without N exclusion)
  set P0 : Fin k → Finset ℕ := fun i =>
    (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter
      (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
        (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1))) with hP0def
  have hmemP0 : ∀ (i : Fin k) (p : ℕ), p ∈ P0 i ↔
      Nat.Prime p ∧ Real.exp (lam ((i : ℕ) + 1)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := by
    intro i p
    simp only [hP0def, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨⟨h.1.one_le, ?_⟩, h⟩
      have hle : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (2 * lam k) :=
        Real.exp_le_exp.mpr (by linarith [hlam_mono ((i : ℕ) + 1) k (by omega) (by omega) le_rfl])
      exact_mod_cast (h.2.2.trans hle).trans (Nat.le_ceil _)
  have hPR_eq : ∀ i : Fin k, markSet71R N k lam i = (P0 i).filter (fun ℓ => ¬ (ℓ ∣ N.natAbs)) := by
    intro i; ext ℓ
    simp only [markSet71R, hP0def, Finset.mem_filter]
    tauto
  have hprimeR : ∀ i : Fin k, ∀ p ∈ markSet71R N k lam i, p.Prime := fun i p hp => by
    rw [hPR_eq] at hp; exact ((hmemP0 i p).mp (Finset.mem_filter.mp hp).1).1
  have hdisjR : ∀ i j : Fin k, i ≠ j → Disjoint (markSet71R N k lam i) (markSet71R N k lam j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hi hj
    rw [hPR_eq] at hi hj
    have hi' := (hmemP0 i p).mp (Finset.mem_filter.mp hi).1
    have hj' := (hmemP0 j p).mp (Finset.mem_filter.mp hj).1
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ (j : ℕ)) with hlt | hlt
    · have h7 := hlam_seven ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
      have hp0 : 0 < lam ((i : ℕ) + 1) := lt_of_lt_of_le hlam1_pos (hlam_mono 1 _ le_rfl (by omega) (by omega))
      have hexp : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (lam ((j : ℕ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [hi'.2.2, hj'.2.1]
    · have h7 := hlam_seven ((j : ℕ) + 1) ((i : ℕ) + 1) (by omega) (by omega) (by omega)
      have hp0 : 0 < lam ((j : ℕ) + 1) := lt_of_lt_of_le hlam1_pos (hlam_mono 1 _ le_rfl (by omega) (by omega))
      have hexp : Real.exp (2 * lam ((j : ℕ) + 1)) ≤ Real.exp (lam ((i : ℕ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [hj'.2.2, hi'.2.1]
  have hAeq : Aset71R N k lam =
      (Fintype.piFinset (markSet71R N k lam)).image (fun f => ∏ i, f i) := by
    ext a
    simp only [Aset71R, InA71R, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
      Fintype.mem_piFinset]
    constructor
    · rintro ⟨_, hsq, hcard, hone⟩
      have hex : ∀ i : Fin k, ∃ p, a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71R N k lam i) = {p} :=
        fun i => Finset.card_eq_one.mp (hone i)
      choose f hf using hex
      have hfmem : ∀ i, f i ∈ a.primeFactors ∧ f i ∈ markSet71R N k lam i := fun i =>
        Finset.mem_filter.mp (by rw [hf i]; exact Finset.mem_singleton_self _)
      have hpw : (Set.univ : Set (Fin k)).PairwiseDisjoint
          (fun i => a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71R N k lam i)) := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro p hpi hpj
        exact Finset.disjoint_left.mp (hdisjR i j hij) (Finset.mem_filter.mp hpi).2
          (Finset.mem_filter.mp hpj).2
      have hsub : Finset.univ.biUnion (fun i => a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71R N k lam i)) ⊆
          a.primeFactors := by
        intro p hp; obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hi).1
      have hcu : (Finset.univ.biUnion (fun i => a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71R N k lam i))).card =
          a.primeFactors.card := by
        rw [Finset.card_biUnion (fun i _ j _ hij => hpw (Set.mem_univ i) (Set.mem_univ j) hij)]
        simp only [hone, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hcard]
      have hpf : a.primeFactors = Finset.univ.image f := by
        rw [(Finset.eq_of_subset_of_card_le hsub hcu.ge).symm]
        ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hf, Finset.mem_singleton,
          Finset.mem_image, eq_comm]
      have hinj : Function.Injective f := KcLem72Hunt.pi_injective _ hdisjR f (fun i => (hfmem i).2)
      refine ⟨f, fun i => (hfmem i).2, ?_⟩
      calc ∏ i, f i = ∏ p ∈ Finset.univ.image f, p :=
            (Finset.prod_image (f := id) (fun i _ j _ h => hinj h)).symm
        _ = ∏ p ∈ a.primeFactors, p := by rw [hpf]
        _ = a := Nat.prod_primeFactors_of_squarefree hsq
    · rintro ⟨f, hf, rfl⟩
      have hinj : Function.Injective f := KcLem72Hunt.pi_injective _ hdisjR f hf
      have hpf : (∏ i, f i).primeFactors = Finset.univ.image f :=
        KcLem72Hunt.primeFactors_prod_fin f hinj (fun i => hprimeR i _ (hf i))
      have hsq : Squarefree (∏ i, f i) :=
        squarefree_prod_distinct_primes Finset.univ f (fun i _ => hprimeR i _ (hf i))
          (fun i _ j _ h => hinj h)
      have h1le : 1 ≤ ∏ i, f i :=
        Finset.one_le_prod fun i _ => (hprimeR i _ (hf i)).one_le
      have hsum_eq : ∑ i : Fin k, 2 * lam ((i : ℕ) + 1) = 2 * ∑ i ∈ Finset.Icc 1 k, lam i := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun j => lam (j + 1)) k]
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      have hbd : ((∏ i, f i : ℕ) : ℝ) ≤ Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) := by
        rw [Nat.cast_prod, ← hsum_eq, Real.exp_sum]
        refine prod_le_prod_real_m Finset.univ _ _ (fun i _ => Nat.cast_nonneg _) (fun i _ => ?_)
        have hi := hf i
        rw [hPR_eq] at hi
        exact ((hmemP0 i (f i)).mp (Finset.mem_filter.mp hi).1).2.2
      refine ⟨⟨h1le, ?_⟩, hsq, ?_, ?_⟩
      · exact_mod_cast hbd.trans (Nat.le_ceil _)
      · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      · intro i
        have hfeq : (∏ j, f j).primeFactors.filter (fun ℓ => ℓ ∈ markSet71R N k lam i) = {f i} := by
          rw [hpf]
          ext p
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨j, rfl⟩, hpi⟩
            by_cases hij : j = i
            · rw [hij]
            · exfalso
              exact Finset.disjoint_left.mp (hdisjR j i hij) (hf j) hpi
          · rintro rfl; exact ⟨⟨i, rfl⟩, hf i⟩
        rw [hfeq, Finset.card_singleton]
  have hpf2 : ∀ a ∈ Aset71R N k lam, ∀ p ∈ a.primeFactors, 2 < p := by
    intro a ha p hp
    rw [hAeq, Finset.mem_image] at ha
    obtain ⟨f, hf, rfl⟩ := ha
    rw [Fintype.mem_piFinset] at hf
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hpd
    have hfi := hf i
    rw [hPR_eq] at hfi
    have hfi' := (hmemP0 i (f i)).mp (Finset.mem_filter.mp hfi).1
    have heq : p = f i := (Nat.prime_dvd_prime_iff_eq hpp hfi'.1).mp hi
    have hy4 : (4 : ℝ) ≤ Real.exp (lam ((i : ℕ) + 1)) := by
      have hlam_ge : (4 : ℝ) ≤ lam ((i : ℕ) + 1) := by
        have := hlam_mono 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega)
        linarith
      linarith [Real.add_one_le_exp (lam ((i : ℕ) + 1))]
    have : (2 : ℝ) < (p : ℝ) := by rw [heq]; linarith [hfi'.2.1]
    exact_mod_cast this
  have hsumeq : ∑ a ∈ Aset71R N k lam, Sa N a / (a : ℝ) =
      Ser N * ∏ i : Fin k, ∑ p ∈ markSet71R N k lam i,
        (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    have h1 : ∀ a ∈ Aset71R N k lam, Sa N a / (a : ℝ) =
        Ser N * ((1 / (a : ℝ)) * ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      intro a ha
      have hc : ∏ p ∈ a.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
          ∏ p ∈ a.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        Finset.prod_congr rfl fun p hp => ite_eq_left (hpf2 a ha p hp)
      unfold Sa; rw [hc]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hAeq,
      KcLem72Hunt.sum_image_prod _ hprimeR hdisjR]
  have hS1 : 1 ≤ Ser N := by
    have hT := KcLem72Hunt.twin_convergence.2
    unfold KcLem72Hunt.twin at hT
    have hf : 1 ≤ ∏ p ∈ N.natAbs.primeFactors,
        (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      refine Finset.one_le_prod₀ fun p _ => ?_
      split_ifs with h
      · have hp : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h
        rw [le_div_iff₀ (by linarith)]; linarith
      · exact le_rfl
    unfold Ser
    nlinarith [mul_le_mul hT hf (by norm_num) (by linarith)]
  have hσ : ∀ i : Fin k, |(∑ p ∈ markSet71R N k lam i,
      (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2| ≤ D' / Real.log L := by
    intro i
    set y : ℝ := Real.exp (lam ((i : ℕ) + 1)) with hydef
    have hlam_ge : 36 * Real.log L ≤ lam ((i : ℕ) + 1) :=
      hlam1_ge.trans (hlam_mono 1 ((i : ℕ) + 1) le_rfl (by omega) (by omega))
    have hy4 : 4 ≤ y := by
      rw [hydef]; linarith [Real.add_one_le_exp (lam ((i : ℕ) + 1))]
    have hsq : y ^ 2 = Real.exp (2 * lam ((i : ℕ) + 1)) := by
      rw [hydef, sq, ← Real.exp_add]; congr 1; ring
    have hb := hband y hy4 (P0 i) (fun p => by rw [hsq, hydef, hmemP0 i p])
    rw [hydef, Real.log_exp] at hb
    have hb' : |(∑ p ∈ P0 i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2| ≤
        D / Real.log L :=
      hb.trans (div_le_div_of_nonneg_left hD.le hlL0 (by linarith))
    have hsplit : ∑ p ∈ P0 i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) =
        (∑ p ∈ (P0 i).filter (fun p => p ∣ N.natAbs),
          (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) +
        (∑ p ∈ markSet71R N k lam i,
          (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      rw [hPR_eq i, Finset.sum_filter_add_sum_filter_not]
    set rem := ∑ p ∈ (P0 i).filter (fun p => p ∣ N.natAbs),
      (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) with hremdef
    have hrem0 : 0 ≤ rem := Finset.sum_nonneg fun p hp => by
      have hp' := (hmemP0 i p).mp (Finset.mem_filter.mp hp).1
      have hp4 : 4 < (p : ℝ) := lt_of_le_of_lt hy4 hp'.2.1
      have : 0 < (p : ℝ) - 2 := by linarith
      have : 0 < (p : ℝ) - 1 := by linarith
      positivity
    have hN1 : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN
    have hsub : (P0 i).filter (fun p => p ∣ N.natAbs) ⊆ N.natAbs.primeFactors := by
      intro p hp
      have h1 := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨((hmemP0 i p).mp h1.1).1, h1.2, Int.natAbs_ne_zero.mpr hN⟩
    have hcard : (((P0 i).filter (fun p => p ∣ N.natAbs)).card : ℝ) ≤ 2 * L := by
      have h1 : (((P0 i).filter (fun p => p ∣ N.natAbs)).card : ℝ) ≤
          (N.natAbs.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have h2 := card_primeFactors_le_two_log hN1
      have hx1 : 1 ≤ x := by
        have h1 := Real.add_one_le_exp (Real.exp (6 * D' + 100))
        have h2 := Real.add_one_le_exp (6 * D' + 100)
        linarith only [hx, h1, h2, hD']
      have h3 : (N.natAbs : ℝ) ≤ x := le_trans hNx (by
        calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hθh])
          _ = x := Real.rpow_one x)
      have h4 : Real.log (N.natAbs : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hN1) h3
      linarith only [h1, h2, h4]
    have hexp_ge : L ^ 4 ≤ y := by
      have h1 : 4 * Real.log L ≤ lam ((i : ℕ) + 1) := by linarith only [hlam_ge, hlL0]
      calc L ^ 4 = Real.exp (4 * Real.log L) := by
            rw [show (4 : ℝ) * Real.log L = Real.log L * (4 : ℕ) by push_cast; ring,
              ← Real.rpow_def_of_pos hL0, Real.rpow_natCast]
        _ ≤ y := Real.exp_le_exp.mpr h1
    have hterm : ∀ p ∈ (P0 i).filter (fun p => p ∣ N.natAbs),
        (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 2 / y := by
      intro p hp
      have hp' := (hmemP0 i p).mp (Finset.mem_filter.mp hp).1
      have hp4 : 4 < (p : ℝ) := lt_of_le_of_lt hy4 hp'.2.1
      have hrat : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
        rw [div_le_iff₀ (by linarith only [hp4])]; linarith only [hp4]
      have hinv : 1 / (p : ℝ) ≤ 1 / y := one_div_le_one_div_of_le (by linarith only [hy4]) hp'.2.1.le
      calc (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (1 / y) * 2 :=
            mul_le_mul hinv hrat (div_nonneg (by linarith only [hp4]) (by linarith only [hp4]))
              (div_nonneg zero_le_one (by linarith only [hy4]))
        _ = 2 / y := by ring
    have hrem_le : rem ≤ 1 / Real.log L := by
      have h1 : rem ≤ 4 * L / y := by
        calc rem ≤ ∑ _p ∈ (P0 i).filter (fun p => p ∣ N.natAbs), (2 / y) := Finset.sum_le_sum hterm
          _ = (((P0 i).filter (fun p => p ∣ N.natAbs)).card : ℝ) * (2 / y) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * L) * (2 / y) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 4 * L / y := by ring
      have hlogL_le : Real.log L ≤ L := by
        have h1 := Real.add_one_le_exp (Real.log L)
        rw [Real.exp_log hL0] at h1
        linarith only [h1]
      have hsqL : 10000 ≤ L ^ 2 := by nlinarith only [hL100]
      have hcuL : 1000000 ≤ L ^ 3 := by nlinarith only [hL100, hsqL]
      have h4L : 4 * L * Real.log L ≤ y := by
        have ha : 4 * L * Real.log L ≤ 4 * L ^ 2 := by nlinarith only [hL0, hlogL_le]
        have hb : 4 * L ^ 2 ≤ L ^ 4 := by nlinarith only [hL100, hsqL, hcuL]
        linarith only [ha, hb, hexp_ge]
      have h2 : 4 * L / y ≤ 1 / Real.log L := by
        rw [div_le_div_iff₀ (by linarith only [hy4]) hlL0]
        linarith only [h4L]
      exact h1.trans h2
    have hdiff_eq : (∑ p ∈ markSet71R N k lam i,
        (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2 =
        ((∑ p ∈ P0 i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2) - rem := by
      linarith only [hsplit]
    rw [hdiff_eq]
    calc |((∑ p ∈ P0 i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2) - rem|
        ≤ |(∑ p ∈ P0 i, (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2))) - Real.log 2| + |rem| :=
          abs_sub _ _
      _ ≤ D / Real.log L + 1 / Real.log L := by rw [abs_of_nonneg hrem0]; linarith only [hb', hrem_le]
      _ = D' / Real.log L := by rw [hD'def]; ring
  have ht := KcLem72Hunt.tail_bounds hk
    (fun i : Fin k => ∑ p ∈ markSet71R N k lam i,
      (1 / (p : ℝ)) * (((p : ℝ) - 1) / ((p : ℝ) - 2)))
    (Ser N) D' (Real.log L) hS1 hD' hlL0 he1 hσ
  rw [hsumeq]
  exact ⟨ht.1, ht.2.1, ht.2.2⟩

end MassR

end KcShiftReg
