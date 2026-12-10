import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P066

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SBase.
Source SHA256 8a50f7f876d7f2f2ebc76e5750a919c259dd62f7a444e5c31c231678cc1c6abc; Git blob f300bc798391885cc9474bee73acc0cd0d263770.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! MinBadShift, part SBase: the lemmas of KcThm26.BadB (KcTargetThm26BilinearV2/Minor/Bad/Base.lean,
origin/main) that depend on the modulus `H`, forked for a fixed shift.  The single parameter `H`
of the source is split into the scale `X` (real, `L = log X`), the shift `N` (an integer,
nonzero, of either sign: the fibres, the kernel, the coprimality of the marks) and the range
`Bd` of the marks.  The lemmas of the source that do not mention `H` are used as they are
(the namespace `KcThm26.BadB.Sh` resolves to them). -/

namespace KcThm26.BadB.Sh


open scoped BigOperators

variable {X : ℝ} {N : ℤ} {Bd : ℕ}

lemma one_lt_log_of_four_le {X : ℝ} (hH : 4 ≤ X) : (1 : ℝ) < Real.log X := by
  have hHreal : (4 : ℝ) ≤ X := hH
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

def MHs (X : ℝ) (k : ℕ) (Λ : ℕ → ℝ) (Jp : Finset ℕ) (T K : ℝ) : Prop :=
  Jp.card = k ∧ 40 ≤ T ∧ (∀ j, T ≤ Λ j) ∧ (∀ j, 7 * Λ j ≤ Λ (j + 1)) ∧
    ∑ j ∈ Jp, 2 * Λ j ≤ K ∧ K ≤ Real.log X ∧
    2 * Real.log X * Real.exp (-T) ≤ 1 / 120

lemma MHs.card {X : ℝ} {k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MHs X k Λ Jp T K) :
    Jp.card = k := h.1

lemma MHs.T40 {X : ℝ} {k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MHs X k Λ Jp T K) :
    40 ≤ T := h.2.1

lemma MHs.lo {X : ℝ} {k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MHs X k Λ Jp T K) :
    ∀ j, T ≤ Λ j := h.2.2.1

lemma MHs.sum {X : ℝ} {k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MHs X k Λ Jp T K) :
    ∑ j ∈ Jp, 2 * Λ j ≤ K := h.2.2.2.2.1

lemma MHs.KL {X : ℝ} {k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MHs X k Λ Jp T K) :
    K ≤ Real.log X := h.2.2.2.2.2.1

lemma MHs.sub {X : ℝ} {k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MHs X k Λ Jp T K) :
    2 * Real.log X * Real.exp (-T) ≤ 1 / 120 := h.2.2.2.2.2.2

lemma MHs.sp7 {X : ℝ} {k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MHs X k Λ Jp T K)
    {j₁ j₂ : ℕ} (hlt : j₁ < j₂) : 7 * Λ j₁ ≤ Λ j₂ := by
  induction j₂ with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
    · have hm := ih h1
      have h0 : 0 ≤ Λ m := by linarith [h.lo m, h.T40]
      linarith [h.2.2.2.1 m]
    · subst h1; exact h.2.2.2.1 j₁

lemma MHs.sp2 {X : ℝ} {k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MHs X k Λ Jp T K) :
    ∀ j₁ j₂ : ℕ, j₁ < j₂ → 2 * Λ j₁ ≤ Λ j₂ := by
  intro j₁ j₂ hlt
  have := h.sp7 hlt
  have h0 : 0 ≤ Λ j₁ := by linarith [h.lo j₁, h.T40]
  linarith

lemma MHs.le_K {X : ℝ} {k : ℕ} {Λ : ℕ → ℝ} {Jp : Finset ℕ} {T K : ℝ} (h : MHs X k Λ Jp T K)
    {j : ℕ} (hj : j ∈ Jp) : 2 * Λ j ≤ K := by
  refine le_trans ?_ h.sum
  exact Finset.single_le_sum (f := fun j => 2 * Λ j)
    (fun i _ => by have := h.lo i; have := h.T40; linarith) hj

lemma activeProd_props {k : ℕ} {Λ : ℕ → ℝ} {T K : ℝ} (hH : 4 ≤ X)
    (hk : 1 ≤ k) {Jp : Finset ℕ} (hMH : MHs X k Λ Jp T K) {a : ℕ} :
    let L := Real.log X
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    (∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j) →
    Squarefree a ∧
      Nat.Coprime a N.natAbs ∧
      (∀ p : ℕ, p.Prime → p ∣ a → ∃ j ∈ Jp, inInt j p) ∧
      Real.exp T < (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp K := by
  classical
  intro L inInt ⟨f, hf, ha_eq⟩
  have hJp_card := hMH.card
  have hΛ2 := hMH.sp2
  have hinj : Set.InjOn f (Jp : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hfeq
    by_contra hne
    have h1 := hf j₁ hj₁
    have h2 := hf j₂ hj₂
    rw [hfeq] at h1
    exact inInt_disjoint hΛ2 hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2⟩
  obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes Jp f (fun j hj => (hf j hj).1) hinj
  rw [← ha_eq] at hsq hpf
  have ha0 : a ≠ 0 := hsq.ne_zero
  have hcopH : Nat.Coprime a N.natAbs := by
    rw [ha_eq]
    exact Nat.Coprime.prod_left fun j hj => (hf j hj).1.coprime_iff_not_dvd.mpr (hf j hj).2.1
  refine ⟨hsq, hcopH, ?_, ?_, ?_⟩
  · intro p hp hpa
    have hmem : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    rw [hpf] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
    exact ⟨j, hj, hf j hj⟩
  · have hne : Jp.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨j₀, hj₀⟩
    have hfj₀ : Real.exp T < (f j₀ : ℝ) := by
      have h1 := (hf j₀ hj₀).2.2.1
      have hexp : Real.exp T ≤ Real.exp (Λ j₀) := Real.exp_le_exp.mpr (hMH.lo j₀)
      linarith
    have hle_a : f j₀ ≤ a := by
      rw [ha_eq]
      exact Nat.le_of_dvd (Finset.prod_pos fun j hj => (hf j hj).1.pos)
        (Finset.dvd_prod_of_mem f hj₀)
    have hle_r : (f j₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast hle_a
    linarith
  · have hprod_le : (a : ℝ) ≤ Real.exp (∑ j ∈ Jp, 2 * Λ j) := by
      rw [ha_eq, Nat.cast_prod]
      calc
        ∏ j ∈ Jp, (f j : ℝ)
            ≤ ∏ j ∈ Jp, Real.exp (2 * Λ j) :=
              prod_le_prod_nonneg (fun _ _ => by positivity) (fun j hj => (hf j hj).2.2.2)
        _ = Real.exp (∑ j ∈ Jp, 2 * Λ j) := (Real.exp_sum _ _).symm
    exact le_trans hprod_le (Real.exp_le_exp.mpr hMH.sum)

open Classical in
lemma prodCard_sum_inv_le {k m Nn : ℕ} {Λ : ℕ → ℝ}
    (hΛ2 : ∀ j₁ j₂ : ℕ, j₁ < j₂ → 2 * Λ j₁ ≤ Λ j₂)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k) :
    let L := Real.log X
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    let isProdCard := fun (c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 Nn).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤ V ^ m := by
  intro L inInt P_j V_j V isProdCard
  have hsingle : ∀ j ∈ Jp,
      (Nat.factorial m : ℝ) *
        ∑ S ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (V_j j) ^ m := by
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
    have hres := hgen m (P_j j) (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
    convert hres using 2
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => (one_div (p : ℝ)).symm
  let piSet := Jp.pi (fun j => (P_j j).powersetCard m)
  have hsum_c :
      ∑ c ∈ (Finset.Icc 1 Nn).filter isProdCard, (1 : ℝ) / (c : ℝ) ≤
        ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    let toPi : ℕ → (j : ℕ) → j ∈ Jp → Finset ℕ :=
      fun c j _ => c.primeFactors.filter (inInt j)
    have hprod_eq : ∀ c ∈ (Finset.Icc 1 Nn).filter isProdCard,
        toPi c ∈ piSet ∧ c = ∏ j ∈ Jp.attach, ∏ p ∈ toPi c j.1 j.2, p := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨S, hS, hc_eq⟩
      have hpf_c : c.primeFactors = Jp.biUnion S := by
        rw [hc_eq]
        have hpos : ∀ j ∈ Jp, (∏ p ∈ S j, p) ≠ 0 := fun j hj =>
          (Finset.prod_pos fun p hp =>
            (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hp)).2.1.pos).ne'
        have hpf_prod : ∀ s : Finset ℕ, (∀ j ∈ s, (∏ p ∈ S j, p) ≠ 0) →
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
          (fun p hp => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hp)).2.1)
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
            have h1 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j' hj')).1 hpj')).2
            exact inInt_disjoint hΛ2 hne ⟨h1.2.2.1, h1.2.2.2⟩ ⟨hpin.2.2.1, hpin.2.2.2⟩
          rwa [heq] at hpj'
        · intro hpj
          exact ⟨⟨j, hj, hpj⟩, (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hpj)).2⟩
      refine ⟨Finset.mem_pi.mpr fun j hj => by rw [hrec j hj]; exact hS j hj, ?_⟩
      conv_lhs => rw [hc_eq]
      rw [← Finset.prod_attach Jp]
      refine Finset.prod_congr rfl fun j _ => by rw [hrec j.1 j.2]
    let valPi : ((j : ℕ) → j ∈ Jp → Finset ℕ) → ℝ :=
      fun S => ∏ j ∈ Jp.attach, (1 : ℝ) / ((∏ p ∈ S j.1 j.2, p : ℕ) : ℝ)
    have hsum_pi :
        ∑ S ∈ piSet, valPi S =
          ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
      simp only [valPi, piSet, Finset.prod_sum]
    have hinj : Set.InjOn toPi (((Finset.Icc 1 Nn).filter isProdCard : Finset ℕ) : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [(hprod_eq c₁ hc₁).2, (hprod_eq c₂ hc₂).2, heq]
    have hsub_pi : ((Finset.Icc 1 Nn).filter isProdCard).image toPi ⊆ piSet := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨c, hc, rfl⟩
      exact (hprod_eq c hc).1
    calc
      ∑ c ∈ (Finset.Icc 1 Nn).filter isProdCard, (1 : ℝ) / (c : ℝ)
          = ∑ c ∈ (Finset.Icc 1 Nn).filter isProdCard, valPi (toPi c) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have heq := (hprod_eq c hc).2
            conv_lhs => rw [heq]
            simp only [valPi, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      _ = ∑ S ∈ ((Finset.Icc 1 Nn).filter isProdCard).image toPi, valPi S :=
            (Finset.sum_image (f := valPi) hinj).symm
      _ ≤ ∑ S ∈ piSet, valPi S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_pi fun _ _ _ =>
              Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := hsum_pi
  calc
    ((Nat.factorial m : ℝ) ^ k) *
        ∑ c ∈ (Finset.Icc 1 Nn).filter isProdCard, (1 : ℝ) / (c : ℝ)
        ≤ ((Nat.factorial m : ℝ) ^ k) *
            ∏ j ∈ Jp, ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_c (by positivity)
    _ = ∏ j ∈ Jp, ((Nat.factorial m : ℝ) *
          ∑ T ∈ (P_j j).powersetCard m, (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hJp_card]
    _ ≤ ∏ j ∈ Jp, (V_j j) ^ m :=
          prod_le_prod_nonneg (fun _ _ => by positivity) hsingle
    _ = V ^ m := by rw [Finset.prod_pow]

lemma H_min_conj_symm {Y : ℕ} {ψ : ℝ → ℝ} (hψ_even : ∀ u, ψ (-u) = ψ u)
    {m_arc : Set ℝ} (t : ℤ) (a b : ℕ) :
    let H_min := fun (t : ℤ) (a b : ℕ) =>
      if N ∣ t then
        ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    H_min (-t) b a = star (H_min t a b) := by
  intro H_min
  dsimp only [H_min]
  by_cases hH : N ∣ t
  · have hHneg : N ∣ (-t) := dvd_neg.mpr hH
    simp only [hHneg, hH, ↓reduceIte]
    have hψ_eq : ψ (((-t : ℤ) : ℝ) / ((N : ℝ) * (Y : ℝ))) = ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) := by
      rw [Int.cast_neg, neg_div, hψ_even]
    have hdiv_neg : (-t) / N = -(t / N) := by
      rcases hH with ⟨w, rfl⟩
      by_cases hH0 : N = 0
      · simp [hH0]
      · rw [show -(N * w) = N * (-w) by ring, Int.mul_ediv_cancel_left _ hH0,
          Int.mul_ediv_cancel_left _ hH0]
    have hconj :
        (starRingEnd ℂ) (MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))) =
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              ((((-t) / N - (a : ℤ) + (b : ℤ)) : ℤ) : ℂ))) := by
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ => ?_)
      dsimp only
      rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_mul]
      simp only [Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast, hdiv_neg]
      congr 1; push_cast; ring
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hψ_eq, hconj]
  · have hHneg : ¬ (N ∣ (-t)) := fun h => hH (dvd_neg.mp h)
    simp only [hHneg, hH, ↓reduceIte, star_zero]

open Classical in
lemma Vj_bounds {k : ℕ} {Λ : ℕ → ℝ} {T K : ℝ} (hH : 4 ≤ X)
    (hN : N ≠ 0) (hNX : (N.natAbs : ℝ) ≤ X) (hBd : X ≤ (Bd : ℝ))
    {Jp : Finset ℕ} (hMH : MHs X k Λ Jp T K) :
    let L := Real.log X
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let V := ∏ j ∈ Jp, V_j j
    (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j ∧ V_j j ≤ 6) ∧
      ((1 : ℝ) / 30) ^ k ≤ V ∧ V ≤ (6 : ℝ) ^ k := by
  intro L inInt P_j V_j V
  have hJp_card := hMH.card
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hper : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j ∧ V_j j ≤ 6 := by
    intro j hj
    set T' : ℝ := Λ j with hT'
    have hT_ge : 40 ≤ T' := by linarith [hMH.lo j, hMH.T40]
    have h2T_le : 2 * T' ≤ L := le_trans (hMH.le_K hj) hMH.KL
    have hexp2T_le_H : Real.exp (2 * T') ≤ (Bd : ℝ) := by
      calc Real.exp (2 * T') ≤ Real.exp L := Real.exp_le_exp.mpr h2T_le
        _ = X := Real.exp_log (by linarith)
        _ ≤ (Bd : ℝ) := hBd
    set Full : Finset ℕ := (Finset.Icc 1 ⌊Real.exp (2 * T')⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp T' < (p : ℝ))
    have hPsub : P_j j ⊆ Full := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _, hgt, hle⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hgt⟩
      exact Nat.le_floor hle
    have hFsub : Full ⊆ P_j j ∪ (N.natAbs.primeFactors.filter (fun p : ℕ => Real.exp T' < (p : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
      have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T') :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
      have hp_le_H : p ≤ Bd := by
        have : (p : ℝ) ≤ (Bd : ℝ) := hp_le_exp.trans hexp2T_le_H
        exact_mod_cast this
      by_cases hdvd : p ∣ N.natAbs
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, Int.natAbs_ne_zero.mpr hN⟩, hgt⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, hp_le_H⟩, hpr, hdvd, hgt, hp_le_exp⟩)
    have hupper : V_j j ≤ 6 := by
      calc V_j j ≤ ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPsub fun _ _ _ => by positivity
        _ ≤ 6 := sum_inv_primes_exp_interval_le (by linarith : 4 ≤ T')
    set Hbad : Finset ℕ := N.natAbs.primeFactors.filter (fun p : ℕ => Real.exp T' < (p : ℝ))
    have hdiv_sum : ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ 1 / 120 := by
      have hterm : ∀ p ∈ Hbad, (1 : ℝ) / (p : ℝ) ≤ Real.exp (-T) := by
        intro p hp
        have hgt := (Finset.mem_filter.mp hp).2
        have hge : Real.exp T < (p : ℝ) := by
          have h1 : Real.exp T ≤ Real.exp T' := Real.exp_le_exp.mpr (hMH.lo j)
          linarith
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) hge.le
      calc
        ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ Hbad, Real.exp (-T) := Finset.sum_le_sum hterm
        _ = (Hbad.card : ℝ) * Real.exp (-T) := by simp
        _ ≤ (N.natAbs.primeFactors.card : ℝ) * Real.exp (-T) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        _ ≤ (2 * L) * Real.exp (-T) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hN1 : 1 ≤ N.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
              have hN1r : (0 : ℝ) < (N.natAbs : ℝ) := by exact_mod_cast hN1
              exact (primeFactors_card_le_two_log hN1).trans (by
                have := Real.log_le_log hN1r hNX
                linarith)
        _ ≤ 1 / 120 := hMH.sub
    have hlower : (1 : ℝ) / 30 ≤ V_j j := by
      have hF_ge := sum_inv_primes_exp_interval_ge hT_ge
      have hF_le : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤ V_j j + ∑ p ∈ Hbad, (1 : ℝ) / (p : ℝ) := by
        have h1 : ∑ p ∈ Full, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P_j j ∪ Hbad, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by positivity
        have hunion := Finset.sum_union_inter (s₁ := P_j j) (s₂ := Hbad) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        have hinter : 0 ≤ ∑ p ∈ P_j j ∩ Hbad, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      linarith
    exact ⟨hlower, hupper⟩
  refine ⟨hper, ?_, ?_⟩
  · calc ((1 : ℝ) / 30) ^ k = ∏ _j ∈ Jp, ((1 : ℝ) / 30) := by rw [Finset.prod_const, hJp_card]
      _ ≤ ∏ j ∈ Jp, V_j j := prod_le_prod_nonneg (fun _ _ => by positivity) (fun j hj => (hper j hj).1)
  · calc ∏ j ∈ Jp, V_j j ≤ ∏ _j ∈ Jp, (6 : ℝ) :=
          prod_le_prod_nonneg (fun j hj => by linarith [(hper j hj).1]) (fun j hj => (hper j hj).2)
      _ = (6 : ℝ) ^ k := by rw [Finset.prod_const, hJp_card]

open Classical in
lemma prodCard_props {k m c : ℕ} {Λ : ℕ → ℝ} {T : ℝ} (hH : 4 ≤ X) (hk : 1 ≤ k)
    (hΛ2 : ∀ j₁ j₂ : ℕ, j₁ < j₂ → 2 * Λ j₁ ≤ Λ j₂) (hΛT : ∀ j, T ≤ Λ j)
    {Jp : Finset ℕ} (hJp_card : Jp.card = k) :
    let L := Real.log X
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (Λ j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
    let isProdCard := fun (c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    isProdCard c →
      Squarefree c ∧
      Nat.Coprime c N.natAbs ∧
      c.primeFactors.card = k * m ∧
      (∀ p : ℕ, p.Prime → p ∣ c → ∃ j ∈ Jp, p ∈ P_j j) ∧
      Real.exp ((m : ℝ) * T) ≤ (c : ℝ) := by
  intro L inInt P_j isProdCard ⟨S, hS, hc_eq⟩
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hdisj : Set.PairwiseDisjoint (Jp : Set ℕ) S := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp1' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₁ hj₁)).1 hp1)
    have hp2' := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₂ hj₂)).1 hp2)
    exact inInt_disjoint hΛ2 hne ⟨hp1'.2.2.2.1, hp1'.2.2.2.2⟩ ⟨hp2'.2.2.2.1, hp2'.2.2.2.2⟩
  set U : Finset ℕ := Jp.biUnion S
  have hc_U : c = ∏ p ∈ U, p := by
    rw [hc_eq, Finset.prod_biUnion hdisj]
  have hU_pr : ∀ p ∈ U, p.Prime := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpS⟩
    exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hpS)).2.1
  obtain ⟨hsq, hpf⟩ := squarefree_prod_distinct_primes U id hU_pr (fun _ _ _ _ h => h)
  dsimp only [id] at hsq hpf
  rw [Finset.image_id] at hpf
  rw [← hc_U] at hsq hpf
  have hc0 : c ≠ 0 := hsq.ne_zero
  have hcopH : Nat.Coprime c N.natAbs := by
    rw [hc_U]
    refine Nat.Coprime.prod_left fun p hp => ?_
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpS⟩
    have hfilt := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j hj)).1 hpS)).2
    exact hfilt.1.coprime_iff_not_dvd.mpr hfilt.2.1
  have hcard : c.primeFactors.card = k * m := by
    rw [hpf, Finset.card_biUnion hdisj]
    have hsum : ∑ j ∈ Jp, (S j).card = ∑ _j ∈ Jp, m :=
      Finset.sum_congr rfl fun j hj => (Finset.mem_powersetCard.mp (hS j hj)).2
    rw [hsum, Finset.sum_const, smul_eq_mul, hJp_card]
  have hmemP : ∀ p : ℕ, p.Prime → p ∣ c → ∃ j ∈ Jp, p ∈ P_j j := by
    intro p hp hpc
    have hmem : p ∈ U := by rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hp, hpc, hc0⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hpS⟩
    exact ⟨j, hj, (Finset.mem_powersetCard.mp (hS j hj)).1 hpS⟩
  have hge : Real.exp ((m : ℝ) * T) ≤ (c : ℝ) := by
    have hne : Jp.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨j₀, hj₀⟩
    have hSj₀_sub : S j₀ ⊆ U := Finset.subset_biUnion_of_mem S hj₀
    have hdiv : (∏ p ∈ S j₀, p) ∣ c := by
      rw [hc_U]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hSj₀_sub
    have hle_c : ((∏ p ∈ S j₀, p : ℕ) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hdiv
    have hprod_ge : Real.exp ((m : ℝ) * T) ≤ ((∏ p ∈ S j₀, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      have hcard_j₀ : (S j₀).card = m := (Finset.mem_powersetCard.mp (hS j₀ hj₀)).2
      calc
        Real.exp ((m : ℝ) * T)
            = (Real.exp T) ^ m := by rw [← Real.exp_nat_mul]
        _ = ∏ _p ∈ S j₀, Real.exp T := by rw [Finset.prod_const, hcard_j₀]
        _ ≤ ∏ p ∈ S j₀, (p : ℝ) := by
              refine prod_le_prod_nonneg (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
              have hp_in := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hS j₀ hj₀)).1 hp)).2
              have hexp_le : Real.exp T ≤ Real.exp (Λ j₀) := Real.exp_le_exp.mpr (hΛT j₀)
              linarith [hp_in.2.2.1]
    exact hprod_ge.trans hle_c
  exact ⟨hsq, hcopH, hcard, hmemP, hge⟩

-- Per-cell base-point count supplied by the fiber equidistribution theorem
-- (box A = D*Y*M, B0 = N0, S = c*a, line data (1,0) on p | c and (j0, j1) on p | a,
-- r-window [i/G, (i+1)/G]).
open Classical in
def CellProp (X : ℝ) (N : ℤ) (δ c₀ C_F : ℝ) : Prop :=
  ∀ D Y M N₀ c a G i : ℕ, ∀ j₁ j₀ : ℤ,
    1 ≤ D → 1 ≤ Y → X ^ δ ≤ (M : ℝ) →
    X ^ δ ≤ (N₀ : ℝ) →
    (N.natAbs : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
    Squarefree c → Squarefree a → Nat.Coprime c a → Nat.Coprime c N.natAbs → Nat.Coprime a N.natAbs →
    ((c * a : ℕ) : ℝ) ≤ X ^ c₀ →
    (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) →
    1 ≤ G → i < G →
    ((((Finset.range N.natAbs) ×ˢ (Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ
        Finset.Icc N₀ (2 * N₀))).filter
      (fun t : ℕ × (ℕ × ℕ) =>
        N ∣ (t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ) ∧
        Int.gcd (t.2.1 : ℤ) (((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N) = 1 ∧
        c ∣ t.2.1 ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) +
          j₁ * ((((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℕ) : ℤ) ∧
        (i : ℝ) / (G : ℝ) ≤
          (((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ) ∧
        (((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ) ≤ ((i : ℝ) + 1) / (G : ℝ))).card : ℝ) ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C_F * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-c₀))

-- The final normalised bound: RS ≤ D*Y*M*N0 * PhiB.
noncomputable def PhiB (X : ℝ) (k J Y D G : ℕ) (T K A₀ c₀ C_F V κ : ℝ) : ℝ :=
  180 * (1 + 176 * Real.log X ^ (3 * A₀)) * (NBmaxB k J Y D G T K / (G : ℝ)) +
    κ * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * Real.log X ^ (3 * A₀)) / V * 18 *
      NBmaxB k J Y D G T K * C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * X ^ (-c₀)

-- Coordinates (b, a, m, j0) of u' relative to the base point u in the fiber α,
-- where j1 = d * m, d = gcd(c, c'), z = (y - α x)/N, x0 = z⁻¹ mod x, z0 = (z x0 - 1)/x,
-- j1 = z x' - x z', j0 = x0 z' - z0 x'.
def tupleOf (N : ℤ) (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℕ × ℕ × ℤ × ℤ :=
  let d := Nat.gcd u.2 u'.2
  let x : ℤ := (u.1.1 : ℤ)
  let x' : ℤ := (u'.1.1 : ℤ)
  let zz : ℤ := ((u.1.2 : ℤ) - (α : ℤ) * x) / N
  let zz' : ℤ := ((u'.1.2 : ℤ) - (α : ℤ) * x') / N
  let x₀ : ℤ := ((((zz : ZMod u.1.1)⁻¹).val : ℕ) : ℤ)
  let z₀ : ℤ := (zz * x₀ - 1) / x
  let j₁ : ℤ := zz * x' - x * zz'
  let j₀ : ℤ := x₀ * zz' - z₀ * x'
  (u.2 / d, u'.2 / d, j₁ / (d : ℤ), j₀)

end KcThm26.BadB.Sh

end SourcePart001

