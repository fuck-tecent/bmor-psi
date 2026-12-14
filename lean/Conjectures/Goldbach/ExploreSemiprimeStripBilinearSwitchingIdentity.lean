import Mathlib

theorem Conjectures.Goldbach.ExploreSemiprimeStripBilinearSwitchingIdentity : (letI := Classical.propDecidable;
∀ (N : ℕ) (B A : ℝ),
  16 ≤ N → 2 ≤ B → B ≤ A → A ^ 2 ≤ (N : ℝ) →
  let P₁ : Finset ℕ := (Finset.Icc 2 (2 * N)).filter
    (fun p₁ : ℕ => Nat.Prime p₁ ∧ B ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) < A);
  let P₂ : Finset ℕ := (Finset.Icc 2 (2 * N)).filter Nat.Prime;
  let Q : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime;
  (((Finset.Icc N (2 * N - 2)).filter (fun n : ℕ =>
    Nat.Prime (2 * N - n) ∧
    ∃ p₁ ∈ P₁, ∃ p₂ ∈ P₂, p₁ < p₂ ∧ n = p₁ * p₂)).card) =
  ∑ q ∈ Q,
    ∑ p₁ ∈ P₁,
      (P₂.filter (fun p₂ : ℕ => p₁ < p₂ ∧ p₁ * p₂ = 2 * N - q)).card) := by
  intro N B A hN _ _ _
  dsimp only
  let cf : ∀ {α : Type}, (α → Prop) → Finset α → Finset α :=
    fun {α} p s =>
      @Finset.filter α p (fun x => Classical.propDecidable (p x)) s
  have hmem_cf : ∀ {α : Type} (p : α → Prop) (s : Finset α) (x : α),
      x ∈ cf p s ↔ x ∈ s ∧ p x :=
    fun {α} p s x =>
      @Finset.mem_filter α p (fun y => Classical.propDecidable (p y)) s x
  have hcard_cf : ∀ {α : Type} (p : α → Prop) (s : Finset α),
      (cf p s).card =
        ∑ x ∈ s, @ite ℕ (p x) (Classical.propDecidable (p x)) 1 0 :=
    fun {α} p s =>
      @Finset.card_filter α p (fun x => Classical.propDecidable (p x)) s
  set P1 : Finset ℕ := cf
    (fun p1 : ℕ => Nat.Prime p1 ∧ B ≤ (p1 : ℝ) ∧ (p1 : ℝ) < A)
    (Finset.Icc 2 (2 * N)) with hP1
  set P2 : Finset ℕ := cf Nat.Prime (Finset.Icc 2 (2 * N)) with hP2
  set Q : Finset ℕ := cf Nat.Prime (Finset.Icc 2 N) with hQ
  set S : Finset ℕ := cf (fun n : ℕ =>
    Nat.Prime (2 * N - n) ∧
      ∃ p1 ∈ P1, ∃ p2 ∈ P2, p1 < p2 ∧ n = p1 * p2)
    (Finset.Icc N (2 * N - 2)) with hS
  let pT : (ℕ × ℕ × ℕ) → Prop := fun t =>
    t.2.1 < t.2.2 ∧ t.2.1 * t.2.2 = 2 * N - t.1
  let T : Finset (ℕ × ℕ × ℕ) := cf pT (Q ×ˢ (P1 ×ˢ P2))
  have hminfac : ∀ p r : ℕ, Nat.Prime p → Nat.Prime r → p < r →
      Nat.minFac (p * r) = p := by
    intro p r hp hr hpr
    have hp2 : 2 ≤ p := hp.two_le
    have hr2 : 2 ≤ r := hr.two_le
    have h4 : 4 ≤ p * r := Nat.mul_le_mul hp2 hr2
    have hne : p * r ≠ 1 := by omega
    let d := Nat.minFac (p * r)
    have hdvd : d ∣ p * r := Nat.minFac_dvd (p * r)
    have hdp : Nat.Prime d := Nat.minFac_prime hne
    have hle : d ≤ p :=
      Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p r)
    rcases hdp.dvd_mul.mp hdvd with hd | hd
    · rcases hp.eq_one_or_self_of_dvd d hd with h1 | hp_eq
      · exact False.elim (hdp.ne_one h1)
      · exact hp_eq
    · rcases hr.eq_one_or_self_of_dvd d hd with h1 | hr_eq
      · exact False.elim (hdp.ne_one h1)
      · have hrp : r ≤ p := by rw [← hr_eq]; exact hle
        exact False.elim (Nat.not_lt_of_ge hrp hpr)
  let f : ℕ → ℕ × ℕ × ℕ := fun n =>
    (2 * N - n, Nat.minFac n, n / Nat.minFac n)
  have hf_mem : ∀ n ∈ S, f n ∈ T := by
    intro n hn
    have hnIcc : n ∈ Finset.Icc N (2 * N - 2) :=
      ((hmem_cf _ _ _).mp hn).1
    have hnPred := ((hmem_cf _ _ _).mp hn).2
    have hnN : N ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hnMax : n ≤ 2 * N - 2 := (Finset.mem_Icc.mp hnIcc).2
    have hprimeN : Nat.Prime (2 * N - n) := hnPred.1
    obtain ⟨p1, hp1P1, p2, hp2P2, hlt, rfl⟩ := hnPred.2
    have hp1Filter := (hmem_cf _ _ _).mp hp1P1
    have hp1Prime : Nat.Prime p1 := hp1Filter.2.1
    have hp2Prime : Nat.Prime p2 := ((hmem_cf _ _ _).mp hp2P2).2
    have hmin : Nat.minFac (p1 * p2) = p1 :=
      hminfac p1 p2 hp1Prime hp2Prime hlt
    have hquot : (p1 * p2) / p1 = p2 :=
      Nat.mul_div_cancel_left p2 hp1Prime.pos
    have hprodLe2N : p1 * p2 ≤ 2 * N := by omega
    have hqGe2 : 2 ≤ 2 * N - p1 * p2 := by omega
    have hqLeN : 2 * N - p1 * p2 ≤ N := by omega
    have hqPrime : Nat.Prime (2 * N - p1 * p2) := hprimeN
    have hqQ : (2 * N - p1 * p2) ∈ Q :=
      (hmem_cf _ _ _).mpr
        ⟨Finset.mem_Icc.mpr ⟨hqGe2, hqLeN⟩, hqPrime⟩
    have hpair : (2 * N - p1 * p2, p1, p2) ∈ Q ×ˢ (P1 ×ˢ P2) :=
      Finset.mem_product.mpr
        ⟨hqQ, Finset.mem_product.mpr ⟨hp1P1, hp2P2⟩⟩
    have hT : (2 * N - p1 * p2, p1, p2) ∈ T :=
      (hmem_cf _ _ _).mpr
        ⟨hpair, hlt, (Nat.sub_sub_self hprodLe2N).symm⟩
    have hfEq : f (p1 * p2) = (2 * N - p1 * p2, p1, p2) := by
      simp only [f, hmin, hquot]
    rw [hfEq]
    exact hT
  have hf_inj : ∀ n1 ∈ S, ∀ n2 ∈ S, f n1 = f n2 → n1 = n2 := by
    intro n1 hn1 n2 hn2 heq
    have h1max : n1 ≤ 2 * N - 2 :=
      (Finset.mem_Icc.mp ((hmem_cf _ _ _).mp hn1).1).2
    have h2max : n2 ≤ 2 * N - 2 :=
      (Finset.mem_Icc.mp ((hmem_cf _ _ _).mp hn2).1).2
    have hqeq : 2 * N - n1 = 2 * N - n2 := congrArg Prod.fst heq
    omega
  have hf_surj : ∀ t ∈ T, ∃ n, ∃ (_ : n ∈ S), f n = t := by
    intro t ht
    rcases t with ⟨q, p1, p2⟩
    have htFilter := (hmem_cf _ _ _).mp ht
    have htProd := htFilter.1
    have hcond := htFilter.2
    have hlt : p1 < p2 := hcond.1
    have heq : p1 * p2 = 2 * N - q := hcond.2
    have hqPair := Finset.mem_product.mp htProd
    have hqQ : q ∈ Q := hqPair.1
    have hpPair := Finset.mem_product.mp hqPair.2
    have hp1P1 : p1 ∈ P1 := hpPair.1
    have hp2P2 : p2 ∈ P2 := hpPair.2
    have hqFilter := (hmem_cf _ _ _).mp hqQ
    have hqIcc : q ∈ Finset.Icc 2 N := hqFilter.1
    have hqPrime : Nat.Prime q := hqFilter.2
    have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hqIcc).1
    have hqN : q ≤ N := (Finset.mem_Icc.mp hqIcc).2
    have hp1Prime : Nat.Prime p1 := ((hmem_cf _ _ _).mp hp1P1).2.1
    have hp2Prime : Nat.Prime p2 := ((hmem_cf _ _ _).mp hp2P2).2
    let n : ℕ := p1 * p2
    have hnEq : n = 2 * N - q := heq
    have hqLe2N : q ≤ 2 * N := by omega
    have hnN : N ≤ n := by rw [hnEq]; omega
    have hnMax : n ≤ 2 * N - 2 := by rw [hnEq]; omega
    have hsub : 2 * N - n = q := by
      rw [hnEq]
      exact Nat.sub_sub_self hqLe2N
    have hnS : n ∈ S :=
      (hmem_cf _ _ _).mpr
        ⟨Finset.mem_Icc.mpr ⟨hnN, hnMax⟩,
          ⟨by rw [hsub]; exact hqPrime,
            ⟨p1, hp1P1, p2, hp2P2, hlt, rfl⟩⟩⟩
    have hmin : Nat.minFac n = p1 := hminfac p1 p2 hp1Prime hp2Prime hlt
    have hquot : n / p1 = p2 := Nat.mul_div_cancel_left p2 hp1Prime.pos
    have hfEq : f n = (q, p1, p2) := by
      simp only [f, hsub, hmin, hquot]
    exact ⟨n, hnS, hfEq⟩
  have hcard : S.card = T.card :=
    Finset.card_bij (fun n _ => f n) hf_mem hf_inj hf_surj
  have hsum : T.card =
      ∑ q ∈ Q, ∑ p1 ∈ P1,
        (cf (fun p2 => p1 < p2 ∧ p1 * p2 = 2 * N - q) P2).card := by
    change (cf pT (Q ×ˢ (P1 ×ˢ P2))).card = _
    rw [hcard_cf pT (Q ×ˢ (P1 ×ˢ P2))]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [pT]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    dsimp only [pT]
    rw [← hcard_cf (fun p2 => p1 < p2 ∧ p1 * p2 = 2 * N - q) P2]
  have hfinal : S.card =
      ∑ q ∈ Q, ∑ p1 ∈ P1,
        (cf (fun p2 => p1 < p2 ∧ p1 * p2 = 2 * N - q) P2).card :=
    hcard.trans hsum
  simp only [hS, hP1, hP2, hQ, cf] at hfinal
  exact hfinal
