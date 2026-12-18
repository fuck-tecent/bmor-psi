import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Brun

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

set_option maxHeartbeats 4000000 in
lemma rpow_le_const_mul_exp {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    x ^ p ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x + 1 := by
  by_cases hx1 : x ≤ 1
  · have hle1 : x ^ p ≤ 1 := Real.rpow_le_one hx hx1 hp
    have hnonneg : 0 ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp x := by positivity
    linarith
  · push Not at hx1
    set m : ℕ := Nat.ceil p
    have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
    have h1 : x ^ p ≤ x ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hpm
    rw [Real.rpow_natCast] at h1
    have h2 : x ^ m / (m.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    have h3 : x ^ m ≤ (m.factorial : ℝ) * Real.exp x := by
      rwa [div_le_iff₀ hfac, mul_comm] at h2
    linarith

/- Split off the full powers of primes at most a real threshold. Uniqueness lets
the Type I argument sum over smooth factors before imposing congruences. -/
noncomputable def smoothPart (z : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), p ^ (n.factorization p)

noncomputable def roughPart (z : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), p ^ (n.factorization p)

set_option maxHeartbeats 4000000 in
lemma smoothPart_mul_roughPart (z : ℝ) (n : ℕ) :
    smoothPart z n * roughPart z n = n := by
  by_cases hn : n = 0
  · simp [smoothPart, roughPart, hn]
  · simp only [smoothPart, roughPart, hn, ↓reduceIte]
    have hsplit := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ => (p : ℝ) ≤ z)
      (fun p => p ^ (n.factorization p))
    have hnot : n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ z) =
        n.primeFactors.filter (fun p : ℕ => z < (p : ℝ)) := by
      ext p; simp only [Finset.mem_filter, not_le]
    rw [← hnot, hsplit, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn

set_option maxHeartbeats 4000000 in
lemma smoothPart_pos {z : ℝ} {n : ℕ} (hn : n ≠ 0) : 0 < smoothPart z n := by
  simp only [smoothPart, hn, ↓reduceIte]
  exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

set_option maxHeartbeats 4000000 in
lemma smoothPart_prime_le {z : ℝ} {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ smoothPart z n)
    (hn : n ≠ 0) : (p : ℝ) ≤ z := by
  simp only [smoothPart, hn, ↓reduceIte] at hdvd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp _ _ hdvd
  have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hp.dvd_of_dvd_pow hpq)
  rw [hqp]
  exact (Finset.mem_filter.mp hq).2

set_option maxHeartbeats 4000000 in
lemma roughPart_prime_gt {z : ℝ} {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ roughPart z n)
    (hn : n ≠ 0) : z < (p : ℝ) := by
  simp only [roughPart, hn, ↓reduceIte] at hdvd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp _ _ hdvd
  have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp (hp.dvd_of_dvd_pow hpq)
  rw [hqp]
  exact (Finset.mem_filter.mp hq).2

set_option maxHeartbeats 4000000 in
lemma isRough_roughPart (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    roughPart z n = 1 ∨ z < ((roughPart z n).minFac : ℝ) := by
  by_cases h1 : roughPart z n = 1
  · exact Or.inl h1
  · right
    have hp : (roughPart z n).minFac.Prime := Nat.minFac_prime h1
    exact roughPart_prime_gt hp (Nat.minFac_dvd _) hn

set_option maxHeartbeats 4000000 in
lemma isSmooth_of_mul_rough_unique {z : ℝ} {s r : ℕ}
    (hs0 : s ≠ 0) (hr0 : r ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ∣ s → (p : ℝ) ≤ z)
    (hr : r = 1 ∨ z < (r.minFac : ℝ)) :
    smoothPart z (s * r) = s ∧ roughPart z (s * r) = r := by
  have hcop : Nat.Coprime s r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd s r).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hps : p ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpr : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hle := hs p hp hps
    rcases hr with rfl | hgt
    · exact hp.not_dvd_one hpr
    · have hmin : r.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpr
      have : z < (p : ℝ) := lt_of_lt_of_le hgt (by exact_mod_cast hmin)
      linarith
  have hmul0 : s * r ≠ 0 := mul_ne_zero hs0 hr0
  have hpf : (s * r).primeFactors = s.primeFactors ∪ r.primeFactors :=
    Nat.primeFactors_mul hs0 hr0
  have hdisj : Disjoint s.primeFactors r.primeFactors := hcop.disjoint_primeFactors
  have hfilt_s : (s * r).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z) = s.primeFactors := by
    rw [hpf, Finset.filter_union]
    have h1 : s.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z) = s.primeFactors :=
      Finset.filter_true_of_mem fun p hp =>
        hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    have h2 : r.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      rcases hr with rfl | hgt
      · simp at hp
      · have hprime := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        have hmin : r.minFac ≤ p := Nat.minFac_le_of_dvd hprime.two_le hdvd
        have : z < (p : ℝ) := lt_of_lt_of_le hgt (by exact_mod_cast hmin)
        linarith
    rw [h1, h2, Finset.union_empty]
  have hs_eq : smoothPart z (s * r) = s := by
    simp only [smoothPart, hmul0, ↓reduceIte, hfilt_s]
    have hcongr : ∀ p ∈ s.primeFactors, p ^ ((s * r).factorization p) = p ^ (s.factorization p) := by
      intro p hp
      rw [Nat.factorization_mul hs0 hr0, Finsupp.add_apply]
      have hnotr : p ∉ r.primeFactors := Finset.disjoint_left.mp hdisj hp
      have hrzero : r.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [hrzero, add_zero]
    rw [Finset.prod_congr rfl hcongr, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hs0
  refine ⟨hs_eq, ?_⟩
  have hprod := smoothPart_mul_roughPart z (s * r)
  rw [hs_eq] at hprod
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs0) hprod

set_option maxHeartbeats 4000000 in
lemma isRough_mul {z : ℝ} {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : a = 1 ∨ z < (a.minFac : ℝ)) (hb : b = 1 ∨ z < (b.minFac : ℝ)) :
    a * b = 1 ∨ z < ((a * b).minFac : ℝ) := by
  by_cases h1 : a * b = 1
  · exact Or.inl h1
  · right
    have hp : (a * b).minFac.Prime := Nat.minFac_prime h1
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (a * b)) with hda | hdb
    · rcases ha with rfl | hgt
      · exact absurd hda hp.not_dvd_one
      · have hle : a.minFac ≤ (a * b).minFac := Nat.minFac_le_of_dvd hp.two_le hda
        exact lt_of_lt_of_le hgt (by exact_mod_cast hle)
    · rcases hb with rfl | hgt
      · exact absurd hdb hp.not_dvd_one
      · have hle : b.minFac ≤ (a * b).minFac := Nat.minFac_le_of_dvd hp.two_le hdb
        exact lt_of_lt_of_le hgt (by exact_mod_cast hle)

set_option maxHeartbeats 4000000 in
lemma isRough_of_dvd {z : ℝ} {d u : ℕ} (hdu : d ∣ u)
    (hu : u = 1 ∨ z < (u.minFac : ℝ)) : d = 1 ∨ z < (d.minFac : ℝ) := by
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have hp : d.minFac.Prime := Nat.minFac_prime hd1
    have hpu : d.minFac ∣ u := dvd_trans (Nat.minFac_dvd d) hdu
    rcases hu with rfl | hgt
    · exact absurd hpu hp.not_dvd_one
    · have hle : u.minFac ≤ d.minFac := Nat.minFac_le_of_dvd hp.two_le hpu
      exact lt_of_lt_of_le hgt (by exact_mod_cast hle)

set_option maxHeartbeats 4000000 in
lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a s)
    have hfa := h a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hfs : ∀ i ∈ s, f i ≤ g i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfa (ih h0s hfs) (Finset.prod_nonneg h0s) (le_trans h0a hfa)

set_option maxHeartbeats 4000000 in
lemma sum_smooth_rpow_le_euler (H : ℕ) (hH : 1 ≤ H) (σ : ℝ) (hσ : 0 < σ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ s ∈ (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ σ)⁻¹ ≤
      ∏ p ∈ P, (1 : ℝ) / (1 - ((p : ℝ) ^ σ)⁻¹) := by
  classical
  induction P using Finset.induction with
  | empty =>
    have hsub : (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ ∅) = {1} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty, Finset.mem_singleton]
      constructor
      · intro ⟨⟨hs1, _⟩, hemp⟩
        by_contra hne
        have hp := Nat.minFac_prime hne
        have hmem : s.minFac ∈ s.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd s, by omega⟩
        rw [hemp] at hmem
        simp at hmem
      · rintro rfl; exact ⟨⟨le_rfl, hH⟩, by simp⟩
    rw [hsub, Finset.sum_singleton, Finset.prod_empty, Nat.cast_one, Real.one_rpow, inv_one]
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    set S_new := (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ insert p P)
    set S_old := (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P)
    have hterm_le :
        ∑ s ∈ S_new, ((s : ℝ) ^ σ)⁻¹ ≤
          (∑ k ∈ Finset.range (H + 1), (((p : ℝ) ^ σ)⁻¹) ^ k) *
            ∑ t ∈ S_old, ((t : ℝ) ^ σ)⁻¹ := by
      set f : ℕ → ℕ × ℕ := fun s => (s.factorization p, s / p ^ (s.factorization p))
      have hinj : Set.InjOn f (S_new : Set ℕ) := by
        intro a ha b hb hab
        have hk : a.factorization p = b.factorization p := congrArg Prod.fst hab
        have ht : a / p ^ (a.factorization p) = b / p ^ (b.factorization p) := congrArg Prod.snd hab
        calc
          a = p ^ (a.factorization p) * (a / p ^ (a.factorization p)) :=
                (Nat.mul_div_cancel' (Nat.ordProj_dvd a p)).symm
          _ = p ^ (b.factorization p) * (b / p ^ (b.factorization p)) := by rw [ht, hk]
          _ = b := Nat.mul_div_cancel' (Nat.ordProj_dvd b p)
      have hmaps : S_new.image f ⊆ Finset.range (H + 1) ×ˢ S_old := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
        rcases Finset.mem_filter.mp hs with ⟨hsIcc, hspf⟩
        rcases Finset.mem_Icc.mp hsIcc with ⟨hs1, hsH⟩
        have hs0 : s ≠ 0 := by omega
        set k := s.factorization p
        set t := s / p ^ k
        have hpk_dvd : p ^ k ∣ s := Nat.ordProj_dvd s p
        have hpk_le : p ^ k ≤ s := Nat.le_of_dvd (by omega) hpk_dvd
        have hk_lt : k < H + 1 := by
          have h2k : k < 2 ^ k := Nat.lt_two_pow_self
          have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          omega
        have ht1 : 1 ≤ t := Nat.div_pos hpk_le (pow_pos hp.pos k)
        have htH : t ≤ H := le_trans (Nat.div_le_self s _) hsH
        have ht_dvd : t ∣ s := Nat.div_dvd_of_dvd hpk_dvd
        have hnotp : ¬ p ∣ t := by
          intro hpt
          have hpk1 : p ^ (k + 1) ∣ s := by
            rw [pow_succ]
            have hmul : p ^ k * p ∣ p ^ k * t := mul_dvd_mul_left (p ^ k) hpt
            rwa [Nat.mul_div_cancel' hpk_dvd] at hmul
          have hle := (hp.pow_dvd_iff_le_factorization hs0).mp hpk1
          omega
        have htpf : t.primeFactors ⊆ P := by
          intro q hq
          have hq_in : q ∈ insert p P := hspf (Nat.primeFactors_mono ht_dvd hs0 hq)
          rcases Finset.mem_insert.mp hq_in with rfl | hqP
          · exact absurd (Nat.dvd_of_mem_primeFactors hq) hnotp
          · exact hqP
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htH⟩, htpf⟩⟩
      have hval : ∀ s ∈ S_new,
          (((p : ℝ) ^ σ)⁻¹) ^ (f s).1 * (((f s).2 : ℝ) ^ σ)⁻¹ = ((s : ℝ) ^ σ)⁻¹ := by
        intro s hs
        set k := s.factorization p
        set t := s / p ^ k
        have hs_eq : p ^ k * t = s := Nat.mul_div_cancel' (Nat.ordProj_dvd s p)
        have hs_real : ((p : ℝ) ^ k) * (t : ℝ) = (s : ℝ) := by exact_mod_cast hs_eq
        rw [← hs_real, Real.mul_rpow (by positivity) (by positivity), mul_inv,
          ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity), mul_comm (k : ℝ) σ,
          Real.rpow_mul (by positivity), Real.rpow_natCast, inv_pow]
      calc
        ∑ s ∈ S_new, ((s : ℝ) ^ σ)⁻¹
            = ∑ s ∈ S_new, ((((p : ℝ) ^ σ)⁻¹) ^ (f s).1 * (((f s).2 : ℝ) ^ σ)⁻¹) :=
                Finset.sum_congr rfl fun s hs => (hval s hs).symm
        _ = ∑ x ∈ S_new.image f, ((((p : ℝ) ^ σ)⁻¹) ^ x.1 * ((x.2 : ℝ) ^ σ)⁻¹) :=
                (Finset.sum_image (f := fun x : ℕ × ℕ => (((p : ℝ) ^ σ)⁻¹) ^ x.1 * ((x.2 : ℝ) ^ σ)⁻¹)
                  (g := f) (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ x ∈ Finset.range (H + 1) ×ˢ S_old, ((((p : ℝ) ^ σ)⁻¹) ^ x.1 * ((x.2 : ℝ) ^ σ)⁻¹) :=
                Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
        _ = (∑ k ∈ Finset.range (H + 1), (((p : ℝ) ^ σ)⁻¹) ^ k) *
              ∑ t ∈ S_old, ((t : ℝ) ^ σ)⁻¹ := by
                simp only [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
    have hgeom : ∑ k ∈ Finset.range (H + 1), (((p : ℝ) ^ σ)⁻¹) ^ k ≤
        (1 : ℝ) / (1 - ((p : ℝ) ^ σ)⁻¹) := by
      set r := ((p : ℝ) ^ σ)⁻¹
      have hr0 : 0 ≤ r := by positivity
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hpσ : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ
      have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hpσ
      rw [geom_sum_eq hr1.ne]
      have h1r : 0 < 1 - r := by linarith
      have hne : r - 1 = -(1 - r) := by ring
      rw [hne, div_neg, ← neg_div, neg_sub]
      refine div_le_div_of_nonneg_right ?_ h1r.le
      have : 0 ≤ r ^ (H + 1) := pow_nonneg hr0 _
      linarith
    rw [Finset.prod_insert hpP]
    refine le_trans hterm_le ?_
    exact mul_le_mul hgeom (ih hP')
      (Finset.sum_nonneg fun _ _ => by positivity)
      (by
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hpσ : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ
        have hr1 : ((p : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpσ
        have hpos : 0 < 1 - ((p : ℝ) ^ σ)⁻¹ := by linarith
        positivity)

set_option maxHeartbeats 4000000 in
lemma rankin_euler_bound {H : ℕ} (hH : 1 ≤ H) {L : ℝ} (hL16 : 16 ≤ L) :
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let η := L ^ (-(3 : ℝ) / 4)
    let P := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
    ∑ s ∈ (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ (1 - η))⁻¹ ≤
      64 * Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ) := by
  classical
  intro z η P
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  have hηpos : 0 < η := Real.rpow_pos_of_pos hLpos _
  have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
    have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
    rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hL34 : (8 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := by
    rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
  have hηhalf : η ≤ 1 / 2 := by
    have hinv : η = (L ^ ((3 : ℝ) / 4))⁻¹ := by
      have : -(3 : ℝ) / 4 = -((3 : ℝ) / 4) := by ring
      rw [show η = L ^ (-(3 : ℝ) / 4) from rfl, this, Real.rpow_neg hLpos.le]
    rw [hinv]
    have : (L ^ ((3 : ℝ) / 4))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL34
    linarith
  have hσpos : 0 < 1 - η := by linarith
  have hz4 : (4 : ℝ) ≤ z := by
    have h4e : (4 : ℝ) ≤ Real.exp 8 := by
      have h1 := Real.add_one_le_exp (8 : ℝ); linarith
    exact le_trans h4e (Real.exp_le_exp.mpr hL34)
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hE := sum_smooth_rpow_le_euler H hH (1 - η) hσpos P hPprime
  set P_small := P.filter (· ≤ 6)
  set P_large := P.filter (fun p => ¬ p ≤ 6)
  have hpos_term : ∀ p ∈ P, 0 ≤ (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) := by
    intro p hp
    have hpr := hPprime p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
    have hpσ : (1 : ℝ) < (p : ℝ) ^ (1 - η) := Real.one_lt_rpow hp1 hσpos
    have : ((p : ℝ) ^ (1 - η))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpσ
    have : 0 < 1 - ((p : ℝ) ^ (1 - η))⁻¹ := by linarith
    positivity
  have hsplit : ∏ p ∈ P, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) =
      (∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) *
        (∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) :=
    (Finset.prod_filter_mul_prod_filter_not P (· ≤ 6) _).symm
  have hsmall : ∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤ 64 := by
    have hsub : P_small ⊆ ({2, 3, 5} : Finset ℕ) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp6⟩
      have hpr := hPprime p hpP
      have hp2 := hpr.two_le
      have : p = 2 ∨ p = 3 ∨ p = 5 := by
        interval_cases p
        · left; rfl
        · right; left; rfl
        · exfalso; exact absurd hpr (by decide)
        · right; right; rfl
        · exfalso; exact absurd hpr (by decide)
      simpa using this
    have hfactor : ∀ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤ 4 := by
      intro p hp
      have hpr := hPprime p (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hpow : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (p : ℝ) ^ (1 - η) := by
        calc
          (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 - η) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ (p : ℝ) ^ (1 - η) := Real.rpow_le_rpow (by norm_num) hp2 hσpos.le
      have hsqrt2 : (4 : ℝ) / 3 < (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : ((4 : ℝ) / 3) ^ (2 : ℕ) < ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
          norm_num
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)]
      have hinv : ((p : ℝ) ^ (1 - η))⁻¹ ≤ 3 / 4 := by
        have : ((p : ℝ) ^ (1 - η))⁻¹ ≤ ((4 : ℝ) / 3)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        linarith
      have hpos : 0 < 1 - ((p : ℝ) ^ (1 - η))⁻¹ := by linarith
      rw [div_le_iff₀ hpos]; linarith
    have hcard : P_small.card ≤ 3 := le_trans (Finset.card_le_card hsub) (by decide)
    calc
      ∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)
          ≤ ∏ _p ∈ P_small, (4 : ℝ) :=
            prod_le_prod_nonneg (fun p hp => hpos_term p (Finset.mem_filter.mp hp).1) hfactor
      _ = (4 : ℝ) ^ P_small.card := by simp
      _ ≤ (4 : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ (by norm_num) hcard
      _ = 64 := by norm_num
  have hlarge : ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤
      Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ) := by
    have hfactor : ∀ p ∈ P_large,
        (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤ Real.exp (2 * Real.exp 1 / (p : ℝ)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpP, hp7⟩
      have hp_le_z : (p : ℝ) ≤ z :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2)
          (Nat.floor_le (by positivity))
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp_ge7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 7 ≤ p)
      have hpη : (p : ℝ) ^ η ≤ Real.exp 1 := by
        have h1 : (p : ℝ) ^ η ≤ z ^ η := Real.rpow_le_rpow hp_pos.le hp_le_z hηpos.le
        have hzη : z ^ η = Real.exp 1 := by
          show (Real.exp (L ^ ((3 : ℝ) / 4))) ^ (L ^ (-(3 : ℝ) / 4)) = Real.exp 1
          rw [← Real.exp_mul, ← Real.rpow_add hLpos]
          norm_num
        linarith
      set x := ((p : ℝ) ^ (1 - η))⁻¹
      have hx_eq : x = (p : ℝ) ^ η / (p : ℝ) := by
        rw [show x = ((p : ℝ) ^ (1 - η))⁻¹ from rfl, Real.rpow_sub hp_pos, Real.rpow_one, inv_div]
      have hx_le : x ≤ Real.exp 1 / (p : ℝ) := by
        rw [hx_eq]; exact div_le_div_of_nonneg_right hpη hp_pos.le
      have hx_half : x ≤ 1 / 2 := by
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have : Real.exp 1 / (p : ℝ) ≤ 3 / 7 := by
          rw [div_le_div_iff₀ hp_pos (by norm_num)]; nlinarith
        linarith
      have hx0 : 0 ≤ x := by positivity
      have h1x : 0 < 1 - x := by linarith
      have hexp_le : (1 : ℝ) / (1 - x) ≤ Real.exp (2 * x) := by
        rw [div_le_iff₀ h1x]
        have hadd := Real.add_one_le_exp (2 * x)
        nlinarith
      have h2x : 2 * x ≤ 2 * Real.exp 1 / (p : ℝ) := by
        have := mul_le_mul_of_nonneg_left hx_le (by norm_num : (0 : ℝ) ≤ 2)
        rwa [mul_div_assoc'] at this
      exact le_trans hexp_le (Real.exp_le_exp.mpr h2x)
    have hprod_le : ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) ≤
        Real.exp (2 * Real.exp 1 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
      calc
        ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)
            ≤ ∏ p ∈ P_large, Real.exp (2 * Real.exp 1 / (p : ℝ)) :=
              prod_le_prod_nonneg (fun p hp => hpos_term p (Finset.mem_filter.mp hp).1) hfactor
        _ = Real.exp (∑ p ∈ P_large, 2 * Real.exp 1 / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ = Real.exp (2 * Real.exp 1 * ∑ p ∈ P_large, (1 : ℝ) / (p : ℝ)) := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        _ ≤ Real.exp (2 * Real.exp 1 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
              apply Real.exp_le_exp.mpr
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
                (by positivity)
    have hsum_p : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ Real.log L + 30 := by
      have hfl4 : 4 ≤ ⌊z⌋₊ := Nat.le_floor hz4
      have hsubP : P ⊆ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
        rcases Finset.mem_Icc.mp hI with ⟨h2, hhi⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hpr⟩
      have hrec := (reciprocal_prime_sum_Icc_bounds ⌊z⌋₊ hfl4).2
      have hlogfl : Real.log (⌊z⌋₊ : ℝ) ≤ L ^ ((3 : ℝ) / 4) := by
        have hpos : (0 : ℝ) < (⌊z⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊z⌋₊)
        calc Real.log (⌊z⌋₊ : ℝ) ≤ Real.log z := Real.log_le_log hpos (Nat.floor_le (by positivity))
          _ = L ^ ((3 : ℝ) / 4) := Real.log_exp _
      have hlogfl_pos : (0 : ℝ) < Real.log (⌊z⌋₊ : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊z⌋₊))
      have hll : Real.log (Real.log (⌊z⌋₊ : ℝ)) ≤ Real.log L := by
        calc Real.log (Real.log (⌊z⌋₊ : ℝ))
            ≤ Real.log (L ^ ((3 : ℝ) / 4)) := Real.log_le_log hlogfl_pos hlogfl
          _ = ((3 : ℝ) / 4) * Real.log L := Real.log_rpow hLpos _
          _ ≤ Real.log L := by
              have : 0 ≤ Real.log L := Real.log_nonneg hL1.le
              linarith
      calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubP fun _ _ _ => by positivity
        _ ≤ Real.log (Real.log (⌊z⌋₊ : ℝ)) + 30 := hrec
        _ ≤ Real.log L + 30 := by linarith
    have h2e : 2 * Real.exp 1 ≤ 24 := by linarith [Real.exp_one_lt_d9]
    calc
      ∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)
          ≤ Real.exp (2 * Real.exp 1 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := hprod_le
      _ ≤ Real.exp (2 * Real.exp 1 * (Real.log L + 30)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_p (by positivity))
      _ = Real.exp (2 * Real.exp 1 * 30) * Real.exp ((2 * Real.exp 1) * Real.log L) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (2 * Real.exp 1 * 30) * L ^ (2 * Real.exp 1) := by
            rw [Real.rpow_def_of_pos hLpos, mul_comm (Real.log L)]
      _ ≤ Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1.le h2e) (by positivity)
  calc
    ∑ s ∈ (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P), ((s : ℝ) ^ (1 - η))⁻¹
        ≤ ∏ p ∈ P, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹) := hE
    _ = (∏ p ∈ P_small, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) *
          (∏ p ∈ P_large, (1 : ℝ) / (1 - ((p : ℝ) ^ (1 - η))⁻¹)) := hsplit
    _ ≤ 64 * (Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ)) :=
          mul_le_mul hsmall hlarge
            (Finset.prod_nonneg fun p hp => hpos_term p (Finset.mem_filter.mp hp).1) (by norm_num)
    _ = 64 * Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ) := by ring

/- Rankin’s trick bounds the contribution of an unusually large smooth part.
The resulting lower bound on H depends only on the required logarithmic saving. -/
set_option maxHeartbeats 4000000 in
lemma rankin_smooth_tail_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀,
      let L := Real.log (H : ℝ)
      let z := Real.exp (L ^ ((3 : ℝ) / 4))
      let W := ⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊
      (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) ≤
        C * (H : ℝ) / L ^ A := by
  classical
  set Pexp : ℝ := 4 * (A + 25)
  have hPpos : 0 < Pexp := by positivity
  set K₀ : ℝ := (((Nat.ceil Pexp).factorial : ℝ) + 1) * ((100 : ℝ) ^ Pexp)
  have hK₀pos : 0 < K₀ := by positivity
  set C₀ : ℝ := 2 * 64 * Real.exp (2 * Real.exp 1 * 30) * K₀
  have hC₀pos : 0 < C₀ := by positivity
  set H₀ : ℕ := max (2 ^ 200) (Nat.ceil (Real.exp 16))
  have hH₀4 : 4 ≤ H₀ := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨C₀, hC₀pos, H₀, hH₀4, fun H hH => ?_⟩
  intro L z W
  have hH200 : 2 ^ 200 ≤ H := le_trans (le_max_left _ _) hH
  have hHexp16 : Real.exp 16 ≤ (H : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hH)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL16 : (16 : ℝ) ≤ L := by
    have := Real.log_le_log (Real.exp_pos 16) hHexp16
    rwa [Real.log_exp] at this
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) < L := by linarith
  set η : ℝ := L ^ (-(3 : ℝ) / 4)
  have hηpos : 0 < η := Real.rpow_pos_of_pos hLpos _
  have hηhalf : η ≤ 1 / 2 := by
    have h16 : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
      have : (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hL34 : (8 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := by
      rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
    have hinv : η = (L ^ ((3 : ℝ) / 4))⁻¹ := by
      have : -(3 : ℝ) / 4 = -((3 : ℝ) / 4) := by ring
      rw [show η = L ^ (-(3 : ℝ) / 4) from rfl, this, Real.rpow_neg hLpos.le]
    rw [hinv]
    have : (L ^ ((3 : ℝ) / 4))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL34
    linarith
  have hH100_ge4 : (4 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) / 100) := by
    have h4 : (4 : ℝ) = ((2 ^ 200 : ℕ) : ℝ) ^ ((1 : ℝ) / 100) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hH200) (by norm_num)
  have hWge : (H : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (W : ℝ) := by
    have hlt : (H : ℝ) ^ ((1 : ℝ) / 100) - 1 < (W : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hWpos : (0 : ℝ) < (W : ℝ) := by linarith
  set P := (Finset.Icc 2 ⌊z⌋₊).filter Nat.Prime
  set S_sm := (Finset.Icc 1 H).filter (fun s => s.primeFactors ⊆ P)
  have hmarkov :
      (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) ≤
        (H : ℝ) * ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, ((s : ℝ) ^ (1 - η))⁻¹ := by
    have h1 :
        (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) ≤
          ∑ n ∈ Finset.Ioo 0 H, ((smoothPart z n : ℝ) / (W : ℝ)) ^ η := by
      have hcard :
          (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ) =
            ∑ _n ∈ (Finset.Ioo 0 H).filter (fun n => W < smoothPart z n), (1 : ℝ) := by simp
      rw [hcard]
      refine le_trans (Finset.sum_le_sum fun n hn => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
      have hgt : (W : ℝ) < (smoothPart z n : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hn).2
      have hge1 : (1 : ℝ) ≤ (smoothPart z n : ℝ) / (W : ℝ) := by
        rw [one_le_div hWpos]; exact hgt.le
      exact Real.one_le_rpow hge1 hηpos.le
    have h2 :
        ∑ n ∈ Finset.Ioo 0 H, ((smoothPart z n : ℝ) / (W : ℝ)) ^ η ≤
          ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, (s : ℝ) ^ η * ((H : ℝ) / (s : ℝ)) := by
      have hrewrite :
          ∑ n ∈ Finset.Ioo 0 H, ((smoothPart z n : ℝ) / (W : ℝ)) ^ η =
            ((W : ℝ) ^ η)⁻¹ * ∑ n ∈ Finset.Ioo 0 H, (smoothPart z n : ℝ) ^ η := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Real.div_rpow (by positivity) hWpos.le, div_eq_inv_mul]
      rw [hrewrite]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hmaps : ∀ n ∈ Finset.Ioo 0 H, smoothPart z n ∈ S_sm := by
        intro n hn
        rcases Finset.mem_Ioo.mp hn with ⟨hn0, hnH⟩
        have hs_pos : 0 < smoothPart z n := smoothPart_pos (by omega)
        have hs_dvd : smoothPart z n ∣ n := ⟨roughPart z n, (smoothPart_mul_roughPart z n).symm⟩
        have hs_le : smoothPart z n ≤ H := le_trans (Nat.le_of_dvd hn0 hs_dvd) hnH.le
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩, fun p hp => ?_⟩
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hpdvd := Nat.dvd_of_mem_primeFactors hp
        have hple := smoothPart_prime_le hprime hpdvd (by omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le, Nat.le_floor hple⟩, hprime⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun s hs => ?_
      have hfib_eq :
          ∑ n ∈ (Finset.Ioo 0 H).filter (fun n => smoothPart z n = s), (smoothPart z n : ℝ) ^ η =
            (((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).card : ℝ) * (s : ℝ) ^ η := by
        rw [Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]]
        simp
      rw [hfib_eq, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
      have hcard_le : ((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).card ≤ H / s := by
        have hsub : ((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).image (· / s) ⊆
            Finset.Icc 1 (H / s) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
          rcases Finset.mem_filter.mp hn with ⟨hnI, hseq⟩
          rcases Finset.mem_Ioo.mp hnI with ⟨hn0, hnH⟩
          have hdvd : s ∣ n := ⟨roughPart z n, by rw [← hseq, smoothPart_mul_roughPart]⟩
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdvd) (by omega),
            Nat.div_le_div_right hnH.le⟩
        have hinj : Set.InjOn (· / s) (((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)) : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          have hda : s ∣ a := ⟨roughPart z a, by rw [← (Finset.mem_filter.mp ha).2, smoothPart_mul_roughPart]⟩
          have hdb : s ∣ b := ⟨roughPart z b, by rw [← (Finset.mem_filter.mp hb).2, smoothPart_mul_roughPart]⟩
          calc a = s * (a / s) := (Nat.mul_div_cancel' hda).symm
            _ = s * (b / s) := by rw [hab]
            _ = b := Nat.mul_div_cancel' hdb
        calc
          ((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).card
              = (((Finset.Ioo 0 H).filter (fun n => smoothPart z n = s)).image (· / s)).card :=
                  (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 (H / s)).card := Finset.card_le_card hsub
          _ = H / s := by simp
      exact le_trans (by exact_mod_cast hcard_le) (Nat.cast_div_le)
    have h3 :
        ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, (s : ℝ) ^ η * ((H : ℝ) / (s : ℝ)) =
          (H : ℝ) * ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, ((s : ℝ) ^ (1 - η))⁻¹ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hspos : (0 : ℝ) < (s : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1; omega : 0 < s)
      rw [Real.rpow_sub hspos, Real.rpow_one, inv_div]
      ring
    linarith [h1, h2, h3]
  have heuler := rankin_euler_bound (by omega : 1 ≤ H) hL16
  have hW_inv : ((W : ℝ) ^ η)⁻¹ ≤ 2 * K₀ / L ^ (A + 25) := by
    have hWlow : (1 : ℝ) / 2 * Real.exp (L ^ ((1 : ℝ) / 4) / 100) ≤ (W : ℝ) ^ η := by
      have h1 : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ η ≤ (W : ℝ) ^ η :=
        Real.rpow_le_rpow (by positivity) hWge hηpos.le
      have h2 : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ η =
          ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ η / (2 : ℝ) ^ η :=
        Real.div_rpow (by positivity) (by norm_num) _
      have h2η : (2 : ℝ) ^ η ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : η ≤ 1)
      have hHη : ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ η = Real.exp (L ^ ((1 : ℝ) / 4) / 100) := by
        rw [← Real.rpow_mul hHpos.le, Real.rpow_def_of_pos hHpos]
        congr 1
        have hmul : L * (1 / 100 * L ^ (-(3 : ℝ) / 4)) = (L ^ (1 : ℝ) * L ^ (-(3 : ℝ) / 4)) / 100 := by
          rw [Real.rpow_one]; ring
        rw [hmul, ← Real.rpow_add hLpos]
        norm_num
      have h3 : Real.exp (L ^ ((1 : ℝ) / 4) / 100) / 2 ≤
          Real.exp (L ^ ((1 : ℝ) / 4) / 100) / (2 : ℝ) ^ η :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.rpow_pos_of_pos (by norm_num) _) h2η
      rw [h2, hHη] at h1
      linarith [h1, h3]
    have hcrush : L ^ (A + 25) ≤ K₀ * Real.exp (L ^ ((1 : ℝ) / 4) / 100) := by
      have hx : 0 ≤ L ^ ((1 : ℝ) / 4) / 100 := by positivity
      have hraw := rpow_le_const_mul_exp hx hPpos.le
      have hmul : (L ^ ((1 : ℝ) / 4) / 100) ^ Pexp = L ^ (A + 25) / (100 : ℝ) ^ Pexp := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hLpos.le]
        congr 1; congr 1; simp only [Pexp]; ring
      rw [hmul, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)] at hraw
      have hexp1 : (1 : ℝ) ≤ Real.exp (L ^ ((1 : ℝ) / 4) / 100) := Real.one_le_exp hx
      calc
        L ^ (A + 25)
            ≤ (((Nat.ceil Pexp).factorial : ℝ) * Real.exp (L ^ ((1 : ℝ) / 4) / 100) + 1) *
                (100 : ℝ) ^ Pexp := hraw
        _ ≤ (((Nat.ceil Pexp).factorial : ℝ) * Real.exp (L ^ ((1 : ℝ) / 4) / 100) +
              Real.exp (L ^ ((1 : ℝ) / 4) / 100)) * (100 : ℝ) ^ Pexp := by gcongr
        _ = K₀ * Real.exp (L ^ ((1 : ℝ) / 4) / 100) := by simp only [K₀]; ring
    have hWeta_pos : 0 < (W : ℝ) ^ η := Real.rpow_pos_of_pos hWpos _
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _), inv_mul_le_iff₀ hWeta_pos]
    calc
      L ^ (A + 25) ≤ K₀ * Real.exp (L ^ ((1 : ℝ) / 4) / 100) := hcrush
      _ = 2 * K₀ * ((1 : ℝ) / 2 * Real.exp (L ^ ((1 : ℝ) / 4) / 100)) := by ring
      _ ≤ 2 * K₀ * (W : ℝ) ^ η := by gcongr
      _ = (W : ℝ) ^ η * (2 * K₀) := by ring
  have hL_ratio : L ^ (24 : ℝ) / L ^ (A + 25) ≤ (1 : ℝ) / L ^ A := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (Real.rpow_pos_of_pos hLpos _), one_mul,
      ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  calc
    (((Finset.Ioo 0 H).filter (fun n => W < smoothPart z n)).card : ℝ)
        ≤ (H : ℝ) * ((W : ℝ) ^ η)⁻¹ * ∑ s ∈ S_sm, ((s : ℝ) ^ (1 - η))⁻¹ := hmarkov
    _ ≤ (H : ℝ) * (2 * K₀ / L ^ (A + 25)) * (64 * Real.exp (2 * Real.exp 1 * 30) * L ^ (24 : ℝ)) := by
          gcongr
    _ = C₀ * (H : ℝ) * (L ^ (24 : ℝ) / L ^ (A + 25)) := by simp only [C₀]; ring
    _ ≤ C₀ * (H : ℝ) * ((1 : ℝ) / L ^ A) := by gcongr
    _ = C₀ * (H : ℝ) / L ^ A := by ring

set_option maxHeartbeats 4000000 in
lemma card_filter_rank_lt (S : Finset ℕ) (m : ℕ) (hm : m ≤ S.card) :
    (S.filter (fun j => (S.filter (· < j)).card < m)).card = m := by
  classical
  have hcard : ∀ (T : Finset ℕ) (r : ℕ), r ≤ T.card →
      (T.filter (fun j => (T.filter (· < j)).card < r)).card = r := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro r hr
      by_cases hT : T = ∅
      · subst hT; simp at hr; subst hr; simp
      · have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
        set M := T.max' hne
        have hMT : M ∈ T := Finset.max'_mem T hne
        set T' := T.erase M
        have hT'sub : T' ⊂ T := Finset.erase_ssubset hMT
        have hT'card : T'.card + 1 = T.card := by
          have := Finset.card_erase_add_one hMT; omega
        have hlt_M : ∀ j ∈ T', j < M := fun j hj =>
          lt_of_le_of_ne (Finset.le_max' T j (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj)
        have hrank_eq : ∀ j ∈ T', (T.filter (· < j)).card = (T'.filter (· < j)).card := by
          intro j hj
          congr 1
          ext x
          simp only [Finset.mem_filter, T', Finset.mem_erase]
          constructor
          · intro ⟨hxT, hxj⟩
            refine ⟨⟨?_, hxT⟩, hxj⟩
            rintro rfl
            have := hlt_M j hj; omega
          · intro ⟨⟨_, hxT⟩, hxj⟩; exact ⟨hxT, hxj⟩
        have hrank_M : (T.filter (· < M)).card = T'.card := by
          have : T.filter (· < M) = T' := by
            ext x
            simp only [Finset.mem_filter, T', Finset.mem_erase]
            constructor
            · intro ⟨hxT, hxM⟩; exact ⟨ne_of_lt hxM, hxT⟩
            · intro ⟨hxne, hxT⟩; exact ⟨hxT, lt_of_le_of_ne (Finset.le_max' T x hxT) hxne⟩
          rw [this]
        by_cases hreq : r = T.card
        · subst hreq
          have hall : T.filter (fun j => (T.filter (· < j)).card < T.card) = T := by
            refine Finset.filter_true_of_mem fun j hj => ?_
            have hss : T.filter (· < j) ⊂ T := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
              have hmem : j ∈ T.filter (· < j) := heq.symm ▸ hj
              exact lt_irrefl j (Finset.mem_filter.mp hmem).2
            exact Finset.card_lt_card hss
          rw [hall]
        · have hr' : r ≤ T'.card := by omega
          have hfilt_eq : T.filter (fun j => (T.filter (· < j)).card < r) =
              T'.filter (fun j => (T'.filter (· < j)).card < r) := by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · intro ⟨hjT, hjr⟩
              by_cases hjM : j = M
              · subst hjM; rw [hrank_M] at hjr; omega
              · have hjT' : j ∈ T' := Finset.mem_erase.mpr ⟨hjM, hjT⟩
                rw [hrank_eq j hjT'] at hjr
                exact ⟨hjT', hjr⟩
            · intro ⟨hjT', hjr⟩
              exact ⟨Finset.mem_of_mem_erase hjT', by rwa [hrank_eq j hjT']⟩
          rw [hfilt_eq]
          exact ih T' hT'sub r hr'
  exact hcard S m hm

set_option maxHeartbeats 4000000 in
lemma card_powersetCard_B_le {H : ℕ} {ε : ℝ} (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1)
    (m : ℕ) :
    let L := Real.log (H : ℝ)
    let B := ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
    (((Finset.range B).powersetCard m).card : ℝ) ≤ ((m.factorial : ℝ) + 1) * L := by
  intro L B
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL.le
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2log2 : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hB_le : (B : ℝ) ≤ Real.log L := by
    have h12 : 0 ≤ 1 / 2 - ε / 4 := by linarith
    have h1 : (B : ℝ) ≤ (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
      Nat.floor_le (by positivity)
    have h2 : (1 / 2 - ε / 4) / Real.log 2 ≤ 1 := by
      rw [div_le_one hlog2]; linarith
    have h3 : (1 / 2 - ε / 4) * Real.log L / Real.log 2 =
        ((1 / 2 - ε / 4) / Real.log 2) * Real.log L := by ring
    rw [h3] at h1
    nlinarith
  have hchoose : B.choose m ≤ B ^ m := Nat.choose_le_pow B m
  have hcard : ((Finset.range B).powersetCard m).card = B.choose m := by simp
  rw [hcard]
  have hpow : (B.choose m : ℝ) ≤ (Real.log L) ^ (m : ℝ) := by
    calc
      (B.choose m : ℝ) ≤ ((B ^ m : ℕ) : ℝ) := by exact_mod_cast hchoose
      _ = (B : ℝ) ^ m := by push_cast; rfl
      _ = (B : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (Real.log L) ^ (m : ℝ) := Real.rpow_le_rpow (by positivity) hB_le (by positivity)
  have hraw := rpow_le_const_mul_exp hlogL0 (by positivity : (0 : ℝ) ≤ (m : ℝ))
  rw [Nat.ceil_natCast, Real.exp_log hLpos] at hraw
  linarith

/- The pattern J consists of the first J.card hit blocks. This ordering makes
the patterns disjoint even when a product hits many more blocks than required. -/
noncomputable def patBlock (ε : ℝ) (H : ℕ) (J : Finset ℕ) (n : ℕ) : Prop :=
  let B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  let S := (Finset.range B).filter (fun j => hitBlock ε H j n)
  S.filter (fun j => (S.filter (· < j)).card < J.card) = J

set_option maxHeartbeats 4000000 in
lemma hitBlock_iff_mem_prPj (ε : ℝ) (H j n : ℕ) :
    hitBlock ε H j n ↔ ∃ p ∈ prPj ε H j, p ∣ n := by
  unfold hitBlock prPj
  constructor
  · rintro ⟨p, hp, hpH, hlo, hhi, hpn⟩
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp, hpH⟩, hpn⟩
    · exact Nat.floor_lt (Real.exp_pos _).le |>.mpr hlo
    · exact Nat.le_floor hhi
  · rintro ⟨p, hp, hpn⟩
    rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr, hpH⟩
    rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
    refine ⟨p, hpr, hpH, ?_, ?_, hpn⟩
    · exact (Nat.floor_lt (Real.exp_pos _).le).mp hlo
    · exact (Nat.le_floor_iff (Real.exp_pos _).le).mp hhi

set_option maxHeartbeats 4000000 in
lemma patBlock_iff_hit_avoid (ε : ℝ) (H : ℕ) (J : Finset ℕ) (n : ℕ)
    (hJsub : J ⊆ Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hJne : J.Nonempty) :
    patBlock ε H J n ↔
      (∀ j ∈ J, hitBlock ε H j n) ∧ (∀ j ∈ (Finset.range (J.max' hJne)) \ J, ¬ hitBlock ε H j n) := by
  classical
  set B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  set S := (Finset.range B).filter (fun j => hitBlock ε H j n)
  set jmax := J.max' hJne
  have hjmaxJ : jmax ∈ J := Finset.max'_mem J hJne
  have hjmaxB : jmax < B := Finset.mem_range.mp (hJsub hjmaxJ)
  unfold patBlock
  dsimp only
  change S.filter (fun j => (S.filter (· < j)).card < J.card) = J ↔ _
  constructor
  · intro hpat
    refine ⟨fun j hj => ?_, fun j hj hhit => ?_⟩
    · have hjS : j ∈ S := (Finset.mem_filter.mp (hpat.symm ▸ hj)).1
      exact (Finset.mem_filter.mp hjS).2
    · rcases Finset.mem_sdiff.mp hj with ⟨hjr, hjnotJ⟩
      have hjjm : j < jmax := Finset.mem_range.mp hjr
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hjjm hjmaxB), hhit⟩
      have hsub_lt : S.filter (· < j) ⊆ S.filter (· < jmax) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hxj⟩
        exact Finset.mem_filter.mpr ⟨hxS, lt_trans hxj hjjm⟩
      have hcard_le : (S.filter (· < j)).card ≤ (S.filter (· < jmax)).card :=
        Finset.card_le_card hsub_lt
      have hjmax_in : jmax ∈ S.filter (fun j => (S.filter (· < j)).card < J.card) :=
        hpat.symm ▸ hjmaxJ
      have hjm_lt : (S.filter (· < jmax)).card < J.card :=
        (Finset.mem_filter.mp hjmax_in).2
      have hj_in : j ∈ S.filter (fun i => (S.filter (· < i)).card < J.card) :=
        Finset.mem_filter.mpr ⟨hjS, lt_of_le_of_lt hcard_le hjm_lt⟩
      rw [hpat] at hj_in
      exact hjnotJ hj_in
  · rintro ⟨hhit, havoid⟩
    have hJS : J ⊆ S := fun j hj => Finset.mem_filter.mpr ⟨hJsub hj, hhit j hj⟩
    have hS_lt_eq : ∀ j ∈ J, S.filter (· < j) = J.filter (· < j) := by
      intro j hj
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxS, hxj⟩
        have hxlt : x < jmax := lt_of_lt_of_le hxj (Finset.le_max' J j hj)
        by_contra hxnot
        have hxnotJ : x ∉ J := fun h => hxnot ⟨h, hxj⟩
        exact havoid x (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hxlt, hxnotJ⟩)
          (Finset.mem_filter.mp hxS).2
      · rintro ⟨hxJ, hxj⟩; exact ⟨hJS hxJ, hxj⟩
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hjS, hjcard⟩
      by_contra hjnotJ
      by_cases hjm : j < jmax
      · exact havoid j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hjm, hjnotJ⟩)
          (Finset.mem_filter.mp hjS).2
      · have hjm_lt : jmax < j := by
          have : j ≠ jmax := fun heq => hjnotJ (heq ▸ hjmaxJ)
          omega
        have hJsub_lt : J ⊆ S.filter (· < j) := fun x hx =>
          Finset.mem_filter.mpr ⟨hJS hx, lt_of_le_of_lt (Finset.le_max' J x hx) hjm_lt⟩
        have := Finset.card_le_card hJsub_lt
        omega
    · intro hjJ
      refine ⟨hJS hjJ, ?_⟩
      rw [hS_lt_eq j hjJ]
      have hss : J.filter (· < j) ⊂ J := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have : j ∈ J.filter (· < j) := heq.symm ▸ hjJ
        exact lt_irrefl j (Finset.mem_filter.mp this).2
      exact Finset.card_lt_card hss

set_option maxHeartbeats 4000000 in
lemma typBlock_iff_exists_unique_patBlock (ε : ℝ) (K H n : ℕ) :
    let B := ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
    typBlock ε K H n ↔
      ∃! J, J ∈ (Finset.range B).powersetCard (3 * K) ∧ patBlock ε H J n := by
  classical
  intro B
  set S := (Finset.range B).filter (fun j => hitBlock ε H j n)
  constructor
  · intro htyp
    set J₀ := S.filter (fun j => (S.filter (· < j)).card < 3 * K)
    have hJ₀card : J₀.card = 3 * K := card_filter_rank_lt S (3 * K) htyp
    have hJ₀sub : J₀ ⊆ Finset.range B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    refine ⟨J₀, ⟨Finset.mem_powersetCard.mpr ⟨hJ₀sub, hJ₀card⟩, ?_⟩, ?_⟩
    · unfold patBlock; dsimp only; rw [hJ₀card]
    · rintro J ⟨hJmem, hJpat⟩
      have hJcard : J.card = 3 * K := (Finset.mem_powersetCard.mp hJmem).2
      unfold patBlock at hJpat; dsimp only at hJpat
      rw [hJcard] at hJpat
      exact hJpat.symm
  · rintro ⟨J, ⟨hJmem, hJpat⟩, _⟩
    have hJcard : J.card = 3 * K := (Finset.mem_powersetCard.mp hJmem).2
    unfold patBlock at hJpat; dsimp only at hJpat
    have hsub : J ⊆ S := by
      rw [← hJpat]; exact Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    unfold typBlock; dsimp only
    change 3 * K ≤ S.card
    omega

set_option maxHeartbeats 4000000 in
lemma patBlock_indicator_inclusion_exclusion (ε : ℝ) (H : ℕ) (J : Finset ℕ) (n : ℕ)
    (hJsub : J ⊆ Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊)
    (hJne : J.Nonempty) :
    (if patBlock ε H J n then (1 : ℝ) else 0) =
      ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card *
        (if ∀ p ∈ (((Finset.range (J.max' hJne)) \ J) ∪ T).biUnion (prPj ε H), ¬ p ∣ n then (1 : ℝ) else 0) := by
  classical
  rw [patBlock_iff_hit_avoid ε H J n hJsub hJne]
  set A := (Finset.range (J.max' hJne)) \ J
  trans ((if ∀ j ∈ A, ¬ hitBlock ε H j n then (1 : ℝ) else 0) *
      ∏ j ∈ J, (1 - (if ¬ hitBlock ε H j n then (1 : ℝ) else 0)))
  · split_ifs with h1 h2 h2
    · rw [one_mul]; symm
      refine Finset.prod_eq_one fun j hj => ?_
      have hh := h1.1 j hj
      simp only [hh, not_true_eq_false, ↓reduceIte, sub_zero]
    · exact absurd h1.2 h2
    · rw [one_mul]; symm
      have hnJ : ¬ ∀ j ∈ J, hitBlock ε H j n := fun hJ => h1 ⟨hJ, h2⟩
      push Not at hnJ
      rcases hnJ with ⟨j₀, hj₀, hnhit⟩
      refine Finset.prod_eq_zero hj₀ ?_
      simp only [hnhit, not_false_eq_true, ↓reduceIte, sub_self]
    · simp
  rw [prod_one_sub_eq_powerset J (fun j => if ¬ hitBlock ε H j n then (1 : ℝ) else 0),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hprodT : (∏ j ∈ T, (if ¬ hitBlock ε H j n then (1 : ℝ) else 0)) =
      if ∀ j ∈ T, ¬ hitBlock ε H j n then (1 : ℝ) else 0 := by
    split_ifs with hT
    · exact Finset.prod_eq_one fun j hj => by
        have h1 := hT j hj
        simp only [h1, not_false_eq_true, ↓reduceIte]
    · push Not at hT
      rcases hT with ⟨j₀, hj₀, hhit⟩
      exact Finset.prod_eq_zero hj₀ (by simp only [hhit, not_true_eq_false, ↓reduceIte])
  rw [hprodT]
  have hiff : ((∀ j ∈ A, ¬ hitBlock ε H j n) ∧ (∀ j ∈ T, ¬ hitBlock ε H j n)) ↔
      (∀ p ∈ (A ∪ T).biUnion (prPj ε H), ¬ p ∣ n) := by
    constructor
    · rintro ⟨hA, hT⟩ p hp hpn
      rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
      have hhit : hitBlock ε H j n := (hitBlock_iff_mem_prPj ε H j n).mpr ⟨p, hpj, hpn⟩
      rcases Finset.mem_union.mp hj with hjA | hjT
      · exact hA j hjA hhit
      · exact hT j hjT hhit
    · intro hno
      refine ⟨fun j hjA hhit => ?_, fun j hjT hhit => ?_⟩
      · rcases (hitBlock_iff_mem_prPj ε H j n).mp hhit with ⟨p, hpj, hpn⟩
        exact hno p (Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_left _ hjA, hpj⟩) hpn
      · rcases (hitBlock_iff_mem_prPj ε H j n).mp hhit with ⟨p, hpj, hpn⟩
        exact hno p (Finset.mem_biUnion.mpr ⟨j, Finset.mem_union_right _ hjT, hpj⟩) hpn
  split_ifs with hA hT hR hR hT hR hR
  · ring
  · exact absurd (hiff.mp ⟨hA, hT⟩) hR
  · exact absurd (hiff.mpr hR).2 hT
  · ring
  · exact absurd (hiff.mpr hR).1 hA
  · ring
  · exact absurd (hiff.mpr hR).1 hA
  · ring

set_option maxHeartbeats 4000000 in
lemma sum_moebius_divisors_real (v : ℕ) :
    ∑ d ∈ v.divisors, (ArithmeticFunction.moebius d : ℝ) = if v = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f v)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  rw [← h, Nat.sum_divisorsAntidiagonal (f := fun x y => (ArithmeticFunction.moebius x : ℝ) *
    ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℝ))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hv0 : v ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hdvd : d ∣ v := (Nat.mem_divisors.mp hd).1
  have hq0 : v / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hdvd)
    (Nat.pos_of_mem_divisors hd)).ne'
  simp [hq0]

set_option maxHeartbeats 4000000 in
lemma dvd_smoothPart_iff {z : ℝ} {d h : ℕ} (hh : h ≠ 0) :
    d ∣ smoothPart z h ↔ d ∣ h ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ z := by
  constructor
  · intro hd
    refine ⟨dvd_trans hd ⟨roughPart z h, (smoothPart_mul_roughPart z h).symm⟩, fun p hp hpd => ?_⟩
    exact smoothPart_prime_le hp (dvd_trans hpd hd) hh
  · rintro ⟨hdh, hsm⟩
    have hcop : Nat.Coprime d (roughPart z h) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set p := (Nat.gcd d (roughPart z h)).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hpr : p ∣ roughPart z h := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      linarith [hsm p hp hpd, roughPart_prime_gt hp hpr hh]
    rw [← smoothPart_mul_roughPart z h] at hdh
    exact hcop.dvd_of_dvd_mul_right hdh

set_option maxHeartbeats 4000000 in
lemma smoothPart_dvd_smoothPart_mul {z : ℝ} {q h : ℕ} (hq : q ≠ 0) (hh : h ≠ 0) :
    smoothPart z h ∣ smoothPart z (q * h) := by
  rw [dvd_smoothPart_iff (mul_ne_zero hq hh)]
  refine ⟨dvd_trans ⟨roughPart z h, (smoothPart_mul_roughPart z h).symm⟩ (dvd_mul_left h q),
    fun p hp hpd => smoothPart_prime_le hp hpd hh⟩

set_option maxHeartbeats 4000000 in
lemma smoothPart_eq_one_iff_isRough {z : ℝ} {h : ℕ} (hh : h ≠ 0) :
    smoothPart z h = 1 ↔ (h = 1 ∨ z < (h.minFac : ℝ)) := by
  constructor
  · intro hs1
    have hr : roughPart z h = h := by
      have := smoothPart_mul_roughPart z h
      rw [hs1, one_mul] at this
      exact this
    rw [← hr]
    exact isRough_roughPart z hh
  · intro hrough
    have h := (isSmooth_of_mul_rough_unique (z := z) (s := 1) (r := h) one_ne_zero hh
      (fun p hp hp1 => absurd hp1 hp.not_dvd_one) hrough).1
    rwa [one_mul] at h

set_option maxHeartbeats 4000000 in
lemma bonferroni_even_err_le (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (r : ℕ) (_hr : 1 ≤ r) (u : ℕ) :
    let approx := ∑ D ∈ Q.powerset.filter (fun D => D.card ≤ 2 * r),
      (-1 : ℝ) ^ D.card * (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
    let exact := if ∀ p ∈ Q, ¬ p ∣ u then (1 : ℝ) else 0
    let err := ∑ D ∈ Q.powersetCard (2 * r), (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)
    0 ≤ approx - exact ∧ approx - exact ≤ err := by
  classical
  intro approx exact err
  set s := Q.filter (fun p => p ∣ u)
  have hdvd_iff : ∀ D ⊆ Q, (∏ p ∈ D, p) ∣ u ↔ D ⊆ s := by
    intro D hDQ
    constructor
    · intro hprod p hpD
      exact Finset.mem_filter.mpr ⟨hDQ hpD, dvd_trans (Finset.dvd_prod_of_mem _ hpD) hprod⟩
    · intro hDs
      refine finset_prod_dvd_of_nat_coprime D id u ?_ (fun p hpD => (Finset.mem_filter.mp (hDs hpD)).2)
      intro p hp q hq hpq
      exact (Nat.coprime_primes (hQ p (hDQ hp)) (hQ q (hDQ hq))).mpr hpq
  have happrox_eq : approx = ∑ D ∈ s.powerset.filter (fun D => D.card ≤ 2 * r), (-1 : ℝ) ^ D.card := by
    have h1 : approx = ∑ D ∈ (Q.powerset.filter (fun D => D.card ≤ 2 * r)).filter (fun D => (∏ p ∈ D, p) ∣ u),
        (-1 : ℝ) ^ D.card := by
      dsimp only [approx]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun D _ => by split_ifs <;> ring
    rw [h1]
    congr 1
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hDQ, hcard⟩, hprod⟩
      exact ⟨(hdvd_iff D hDQ).mp hprod, hcard⟩
    · rintro ⟨hDs, hcard⟩
      have hDQ : D ⊆ Q := hDs.trans (Finset.filter_subset _ _)
      exact ⟨⟨hDQ, hcard⟩, (hdvd_iff D hDQ).mpr hDs⟩
  have hexact_eq : exact = if s = ∅ then (1 : ℝ) else 0 := by
    dsimp only [exact]
    have hiff : (∀ p ∈ Q, ¬ p ∣ u) ↔ s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      simp [s]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  have herr_eq : err = ((s.powersetCard (2 * r)).card : ℝ) := by
    dsimp only [err]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hset_eq : (Q.powersetCard (2 * r)).filter (fun D => (∏ p ∈ D, p) ∣ u) = s.powersetCard (2 * r) := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hDQ, hcard⟩, hprod⟩
        exact ⟨(hdvd_iff D hDQ).mp hprod, hcard⟩
      · rintro ⟨hDs, hcard⟩
        have hDQ : D ⊆ Q := hDs.trans (Finset.filter_subset _ _)
        exact ⟨⟨hDQ, hcard⟩, (hdvd_iff D hDQ).mpr hDs⟩
    rw [hset_eq]
  rw [happrox_eq, hexact_eq, herr_eq]
  have hlow := bonferroni_even_upper s r
  refine ⟨by linarith, ?_⟩
  by_cases hs : s = ∅
  · rw [hs]
    have h1 : (∅ : Finset ℕ).powerset.filter (fun D => D.card ≤ 2 * r) = {∅} := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton,
        and_iff_left_iff_imp]; rintro rfl; simp
    rw [h1, Finset.sum_singleton]; simp
  · simp only [hs, ↓reduceIte, sub_zero]
    have hset : s.powerset.filter (fun t => t.card ≤ 2 * r) =
        (Finset.range (2 * r + 1)).biUnion (fun j => s.powersetCard j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨ht, hcard⟩; exact ⟨t.card, by omega, ht, rfl⟩
      · rintro ⟨j, hj, ht, hcard⟩; exact ⟨ht, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ) (fun j => s.powersetCard j) := by
      intro i _ j _ hij
      simp only [Function.onFun, Finset.disjoint_left]
      intro t hti htj
      exact hij ((Finset.mem_powersetCard.mp hti).2.symm.trans (Finset.mem_powersetCard.mp htj).2)
    rw [hset, Finset.sum_biUnion hdisj]
    have hsimp : (∑ j ∈ Finset.range (2 * r + 1), ∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) =
        ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * (s.card.choose j : ℝ) := by
      apply Finset.sum_congr rfl; intro j _
      have hin : (∑ t ∈ s.powersetCard j, (-1 : ℝ) ^ t.card) = ∑ _t ∈ s.powersetCard j, (-1 : ℝ) ^ j := by
        apply Finset.sum_congr rfl; intro t ht; rw [(Finset.mem_powersetCard.mp ht).2]
      rw [hin, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hsimp, alt_sum_choose s.card (2 * r)
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)), pow_mul]
    simp only [neg_one_sq, one_pow, one_mul, Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_choose (2 * r) (Nat.sub_le s.card 1)

/- Two terms of the truncated sieve can share primes. Sum their joint
divisibility condition to control the second moment of the truncation error. -/
set_option maxHeartbeats 4000000 in
lemma sum_bonferroni_err_sq_le (H r : ℕ) (hr1 : 1 ≤ r) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (Λ : ℝ) (hΛ_ge : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ≤ Λ) (hr : 20 * Λ ≤ (2 * (r - 1) : ℝ)) :
    ∑ u ∈ Finset.Ioo 0 H,
        (∑ D ∈ Q.powersetCard (2 * r), (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)) ^ 2 ≤
      3 * (H : ℝ) * ((3 : ℝ) / 5) ^ (2 * (r - 1)) := by
  classical
  have hΛ0 : 0 ≤ Λ := le_trans (Finset.sum_nonneg fun _ _ => by positivity) hΛ_ge
  set PC := Q.powersetCard (2 * r)
  have hexpand :
      ∑ u ∈ Finset.Ioo 0 H, (∑ D ∈ PC, (if (∏ p ∈ D, p) ∣ u then (1 : ℝ) else 0)) ^ 2 =
        ∑ p ∈ PC ×ˢ PC, (((Finset.Ioo 0 H).filter (fun u => (∏ q ∈ p.1 ∪ p.2, q) ∣ u)).card : ℝ) := by
    have hpt : ∀ u ∈ Finset.Ioo 0 H,
        (∑ D ∈ PC, (if (∏ q ∈ D, q) ∣ u then (1 : ℝ) else 0)) ^ 2 =
          ∑ p ∈ PC ×ˢ PC, (if (∏ q ∈ p.1 ∪ p.2, q) ∣ u then (1 : ℝ) else 0) := by
      intro u _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1Q : p.1 ⊆ Q := (Finset.mem_powersetCard.mp hp1).1
      have h2Q : p.2 ⊆ Q := (Finset.mem_powersetCard.mp hp2).1
      have hiff : ((∏ q ∈ p.1, q) ∣ u ∧ (∏ q ∈ p.2, q) ∣ u) ↔ (∏ q ∈ p.1 ∪ p.2, q) ∣ u := by
        constructor
        · rintro ⟨hd1, hd2⟩
          refine finset_prod_dvd_of_nat_coprime (p.1 ∪ p.2) id u ?_ fun q hq => ?_
          · intro a ha b hb hab
            have haQ : a ∈ Q := by rcases Finset.mem_union.mp ha with h | h; exact h1Q h; exact h2Q h
            have hbQ : b ∈ Q := by rcases Finset.mem_union.mp hb with h | h; exact h1Q h; exact h2Q h
            exact (Nat.coprime_primes (hQ a haQ) (hQ b hbQ)).mpr hab
          · rcases Finset.mem_union.mp hq with h | h
            · exact dvd_trans (Finset.dvd_prod_of_mem _ h) hd1
            · exact dvd_trans (Finset.dvd_prod_of_mem _ h) hd2
        · intro hdu
          refine ⟨dvd_trans ?_ hdu, dvd_trans ?_ hdu⟩
          · exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
          · exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right
      by_cases h1 : (∏ q ∈ p.1, q) ∣ u <;> by_cases h2 : (∏ q ∈ p.2, q) ∣ u
      · have hU := hiff.mp ⟨h1, h2⟩; simp [h1, h2, hU]
      · have hU : ¬ (∏ q ∈ p.1 ∪ p.2, q) ∣ u := fun h => h2 (hiff.mpr h).2
        simp [h1, h2, hU]
      · have hU : ¬ (∏ q ∈ p.1 ∪ p.2, q) ∣ u := fun h => h1 (hiff.mpr h).1
        simp [h1, h2, hU]
      · have hU : ¬ (∏ q ∈ p.1 ∪ p.2, q) ∣ u := fun h => h1 (hiff.mpr h).1
        simp [h1, h2, hU]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_filter]; simp
  rw [hexpand]
  have hcount : ∀ D ⊆ Q,
      (((Finset.Ioo 0 H).filter (fun u => (∏ q ∈ D, q) ∣ u)).card : ℝ) ≤
        (H : ℝ) * ∏ q ∈ D, ((1 : ℝ) / (q : ℝ)) := by
    intro D hDQ
    set M := ∏ q ∈ D, q
    have hMpos : 0 < M := Finset.prod_pos fun q hq => (hQ q (hDQ hq)).pos
    have hcard_le : ((Finset.Ioo 0 H).filter (fun u => M ∣ u)).card ≤ H / M := by
      have hsub : ((Finset.Ioo 0 H).filter (fun u => M ∣ u)).image (· / M) ⊆ Finset.Icc 1 (H / M) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨huI, hMu⟩
        rcases Finset.mem_Ioo.mp huI with ⟨hu0, huH⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu0 hMu) hMpos, Nat.div_le_div_right huH.le⟩
      have hinj : Set.InjOn (· / M) (((Finset.Ioo 0 H).filter (fun u => M ∣ u)) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have haM := (Finset.mem_filter.mp ha).2
        have hbM := (Finset.mem_filter.mp hb).2
        calc a = M * (a / M) := (Nat.mul_div_cancel' haM).symm
          _ = M * (b / M) := by rw [hab]
          _ = b := Nat.mul_div_cancel' hbM
      calc ((Finset.Ioo 0 H).filter (fun u => M ∣ u)).card
          = (((Finset.Ioo 0 H).filter (fun u => M ∣ u)).image (· / M)).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (H / M)).card := Finset.card_le_card hsub
        _ = H / M := by simp
    have hprod_eq : (H : ℝ) * ∏ q ∈ D, ((1 : ℝ) / (q : ℝ)) = (H : ℝ) / (M : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
      congr 1; simp [M]
    rw [hprod_eq]
    exact (by exact_mod_cast hcard_le : (((Finset.Ioo 0 H).filter (fun u => M ∣ u)).card : ℝ) ≤ ((H / M : ℕ) : ℝ)).trans
      Nat.cast_div_le
  set UnionSet := (Finset.Ico (2 * r) (4 * r + 1)).biUnion (fun j => Q.powersetCard j)
  have hmaps : ∀ p ∈ PC ×ˢ PC, p.1 ∪ p.2 ∈ UnionSet := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_powersetCard.mp hp1 with ⟨h1Q, hc1⟩
    rcases Finset.mem_powersetCard.mp hp2 with ⟨h2Q, hc2⟩
    refine Finset.mem_biUnion.mpr ⟨(p.1 ∪ p.2).card, Finset.mem_Ico.mpr ⟨?_, ?_⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.union_subset h1Q h2Q, rfl⟩⟩
    · have := Finset.card_le_card (Finset.subset_union_left (s₁ := p.1) (s₂ := p.2)); omega
    · have := Finset.card_union_le p.1 p.2; omega
  have hdisj : Set.PairwiseDisjoint (Finset.Ico (2 * r) (4 * r + 1) : Set ℕ) (fun j => Q.powersetCard j) := by
    intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro D hDi hDj
    exact hij ((Finset.mem_powersetCard.mp hDi).2.symm.trans (Finset.mem_powersetCard.mp hDj).2)
  calc ∑ p ∈ PC ×ˢ PC, (((Finset.Ioo 0 H).filter (fun u => (∏ q ∈ p.1 ∪ p.2, q) ∣ u)).card : ℝ)
      ≤ ∑ p ∈ PC ×ˢ PC, (H : ℝ) * ∏ q ∈ p.1 ∪ p.2, ((1 : ℝ) / (q : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        exact hcount (p.1 ∪ p.2) (Finset.union_subset (Finset.mem_powersetCard.mp hp1).1
          (Finset.mem_powersetCard.mp hp2).1)
    _ = ∑ D ∈ UnionSet, ∑ p ∈ (PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D),
          (H : ℝ) * ∏ q ∈ p.1 ∪ p.2, ((1 : ℝ) / (q : ℝ)) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ D ∈ UnionSet, (4 : ℝ) ^ D.card * ((H : ℝ) * ∏ q ∈ D, ((1 : ℝ) / (q : ℝ))) := by
        refine Finset.sum_le_sum fun D _ => ?_
        have hcongr : ∑ p ∈ (PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D),
            (H : ℝ) * ∏ q ∈ p.1 ∪ p.2, ((1 : ℝ) / (q : ℝ)) =
            (((PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D)).card : ℝ) *
              ((H : ℝ) * ∏ q ∈ D, ((1 : ℝ) / (q : ℝ))) := by
          rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]]
          simp
        rw [hcongr]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ => by positivity))
        have hfib_sub : (PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D) ⊆ D.powerset ×ˢ D.powerset := by
          intro p hp
          have heq := (Finset.mem_filter.mp hp).2
          exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_left),
            Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_right)⟩
        have hcard_le : ((PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D)).card ≤ 4 ^ D.card := by
          calc ((PC ×ˢ PC).filter (fun p => p.1 ∪ p.2 = D)).card
              ≤ (D.powerset ×ˢ D.powerset).card := Finset.card_le_card hfib_sub
            _ = 2 ^ D.card * 2 ^ D.card := by simp [Finset.card_product, Finset.card_powerset]
            _ = 4 ^ D.card := by rw [← mul_pow]; norm_num
        exact_mod_cast hcard_le
    _ = (H : ℝ) * ∑ j ∈ Finset.Ico (2 * r) (4 * r + 1),
          (4 : ℝ) ^ j * ∑ D ∈ Q.powersetCard j, ∏ q ∈ D, ((1 : ℝ) / (q : ℝ)) := by
        rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D hD => ?_
        rw [(Finset.mem_powersetCard.mp hD).2]; ring
    _ ≤ (H : ℝ) * ∑ j ∈ Finset.Ico (2 * r) (4 * r + 1), (4 * Λ) ^ j / (j.factorial : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
        have hsym := elem_symm_le_pow_div_fact Q (fun q => (1 : ℝ) / (q : ℝ))
          (fun _ _ => by positivity) j
        have hpow : (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) ^ j ≤ Λ ^ j :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hΛ_ge j
        calc (4 : ℝ) ^ j * ∑ D ∈ Q.powersetCard j, ∏ q ∈ D, ((1 : ℝ) / (q : ℝ))
            ≤ (4 : ℝ) ^ j * ((∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) ^ j / (j.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hsym (by positivity)
          _ ≤ (4 : ℝ) ^ j * (Λ ^ j / (j.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (by positivity)) (by positivity)
          _ = (4 * Λ) ^ j / (j.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ (H : ℝ) * (3 * ((3 : ℝ) / 5) ^ (2 * (r - 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsub_ico : Finset.Ico (2 * r) (4 * r + 1) ⊆ Finset.Ioc (2 * (r - 1)) (4 * r + 1) := by
          intro j hj
          rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
          exact Finset.mem_Ioc.mpr ⟨by omega, h2.le⟩
        have hstep := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun j : ℕ => (4 * Λ) ^ j / (j.factorial : ℝ)) hsub_ico
          (fun _ _ _ => by positivity)
        exact hstep.trans (tail_series_bound (4 * Λ) (r - 1) (4 * r + 1) (by positivity)
          (by rw [Nat.cast_sub hr1, Nat.cast_one]; linarith))
    _ = 3 * (H : ℝ) * ((3 : ℝ) / 5) ^ (2 * (r - 1)) := by ring

set_option maxHeartbeats 4000000 in
lemma crt_mod_zero_iff {M₁ M₂ H : ℕ} (hM₁ : 1 ≤ M₁) (_hM₂ : 1 ≤ M₂)
    (hg : Nat.gcd M₁ M₂ ∣ H) :
    ∃ c : ℕ, ∀ u : ℕ, (u % M₁ = H % M₁ ∧ M₂ ∣ u) ↔ u % (Nat.lcm M₁ M₂) = c % (Nat.lcm M₁ M₂) := by
  set g := Nat.gcd M₁ M₂
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left M₂ hM₁
  set M₁' := M₁ / g
  set M₂' := M₂ / g
  set H' := H / g
  have hcop : Nat.Coprime M₁' M₂' := Nat.coprime_div_gcd_div_gcd hgpos
  let cr := Nat.chineseRemainder hcop H' 0
  set c := g * cr.val
  have hM₁_eq : g * M₁' = M₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left M₁ M₂)
  have hM₂_eq : g * M₂' = M₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right M₁ M₂)
  have hH_eq : g * H' = H := Nat.mul_div_cancel' hg
  have hc1 : c ≡ H [MOD M₁] := by
    have h1 : cr.val ≡ H' [MOD M₁'] := cr.property.1
    have h2 : g * cr.val ≡ g * H' [MOD g * M₁'] := by
      rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      exact congrArg (g * ·) h1
    rwa [hH_eq, hM₁_eq] at h2
  have hc2 : M₂ ∣ c := by
    have h1 : M₂' ∣ cr.val := Nat.dvd_of_mod_eq_zero cr.property.2
    rw [← hM₂_eq]
    exact mul_dvd_mul_left g h1
  refine ⟨c, fun u => ?_⟩
  constructor
  · rintro ⟨hu1, hu2⟩
    have huc1 : u ≡ c [MOD M₁] := Nat.ModEq.trans hu1 hc1.symm
    have huc2 : u ≡ c [MOD M₂] := by
      rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hu2, Nat.mod_eq_zero_of_dvd hc2]
    rcases le_total c u with hcu | huc
    · have hd1 : M₁ ∣ u - c := (Nat.modEq_iff_dvd' hcu).mp huc1.symm
      have hd2 : M₂ ∣ u - c := (Nat.modEq_iff_dvd' hcu).mp huc2.symm
      exact ((Nat.modEq_iff_dvd' hcu).mpr (Nat.lcm_dvd hd1 hd2)).symm
    · have hd1 : M₁ ∣ c - u := (Nat.modEq_iff_dvd' huc).mp huc1
      have hd2 : M₂ ∣ c - u := (Nat.modEq_iff_dvd' huc).mp huc2
      exact (Nat.modEq_iff_dvd' huc).mpr (Nat.lcm_dvd hd1 hd2)
  · intro hulcm
    have h1 : u ≡ c [MOD M₁] := Nat.ModEq.of_dvd (Nat.dvd_lcm_left M₁ M₂) hulcm
    have h2 : u ≡ c [MOD M₂] := Nat.ModEq.of_dvd (Nat.dvd_lcm_right M₁ M₂) hulcm
    refine ⟨Nat.ModEq.trans h1 hc1, ?_⟩
    exact Nat.dvd_of_mod_eq_zero (Eq.trans h2 (Nat.mod_eq_zero_of_dvd hc2))

set_option maxHeartbeats 4000000 in
lemma sum_tauK3_tauKk_sq_le (k H : ℕ) (hk : 1 ≤ k) (hH : 4 ≤ H) :
    ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) ≤
      (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) := by
  have hmax : (max H 1 : ℝ) = (H : ℝ) := max_eq_left (by exact_mod_cast (by omega : 1 ≤ H))
  have hL1 : (1 : ℝ) ≤ Real.log (H : ℝ) + 1 := by
    have := one_lt_log_of_four_le hH; linarith
  have h1 : ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2) ≤
      ((∑ w ∈ Finset.Ioo 0 H, (tauK (3 ^ 4) w : ℝ)) +
        (∑ w ∈ Finset.Ioo 0 H, (tauK (k ^ 4) (H - w) : ℝ))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun w hw => ?_
    rcases Finset.mem_Ioo.mp hw with ⟨hw0, hwH⟩
    have ha : (tauK 3 w : ℝ) ^ 4 ≤ (tauK (3 ^ 4) w : ℝ) := by
      exact_mod_cast tauK_pow_le 3 4 w hw0
    have hb : (tauK k (H - w) : ℝ) ^ 4 ≤ (tauK (k ^ 4) (H - w) : ℝ) := by
      exact_mod_cast tauK_pow_le k 4 (H - w) (by omega)
    have ham : (tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2 ≤
        ((tauK 3 w : ℝ) ^ 4 + (tauK k (H - w) : ℝ) ^ 4) / 2 := by
      nlinarith [sq_nonneg ((tauK 3 w : ℝ) ^ 2 - (tauK k (H - w) : ℝ) ^ 2)]
    exact ham.trans (div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num))
  have hsub : Finset.Ioo 0 H ⊆ Finset.Icc 1 H := by
    intro w hw; rcases Finset.mem_Ioo.mp hw with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨h1, h2.le⟩
  have h3_sum : ∑ w ∈ Finset.Ioo 0 H, (tauK (3 ^ 4) w : ℝ) ≤
      (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) := by
    calc ∑ w ∈ Finset.Ioo 0 H, (tauK (3 ^ 4) w : ℝ)
        ≤ ∑ w ∈ Finset.Icc 1 H, (tauK (3 ^ 4) w : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ ≤ (H : ℝ) * (Real.log (max H 1 : ℝ) + 1) ^ (3 ^ 4 - 1) := sum_tauK_le (3 ^ 4) H (by norm_num)
      _ = (H : ℝ) * (Real.log (H : ℝ) + 1) ^ 80 := by rw [hmax]; norm_num
      _ ≤ (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (Nat.cast_nonneg _)
  have hk_sum : ∑ w ∈ Finset.Ioo 0 H, (tauK (k ^ 4) (H - w) : ℝ) ≤
      (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) := by
    have hbij : ∑ w ∈ Finset.Ioo 0 H, (tauK (k ^ 4) (H - w) : ℝ) =
        ∑ u ∈ Finset.Ioo 0 H, (tauK (k ^ 4) u : ℝ) := by
      refine Finset.sum_bij (fun w _ => H - w) ?_ ?_ ?_ ?_
      · intro w hw; rcases Finset.mem_Ioo.mp hw with ⟨h1, h2⟩; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_Ioo.mp ha with ⟨_, ha2⟩; rcases Finset.mem_Ioo.mp hb with ⟨_, hb2⟩; omega
      · intro u hu; rcases Finset.mem_Ioo.mp hu with ⟨hu1, hu2⟩
        exact ⟨H - u, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    calc ∑ u ∈ Finset.Ioo 0 H, (tauK (k ^ 4) u : ℝ)
        ≤ ∑ u ∈ Finset.Icc 1 H, (tauK (k ^ 4) u : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      _ ≤ (H : ℝ) * (Real.log (max H 1 : ℝ) + 1) ^ (k ^ 4 - 1) := sum_tauK_le (k ^ 4) H (one_le_pow₀ hk)
      _ = (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (k ^ 4 - 1) := by rw [hmax]
      _ ≤ (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (Nat.cast_nonneg _)
  calc ∑ w ∈ Finset.Ioo 0 H, ((tauK 3 w : ℝ) ^ 2 * (tauK k (H - w) : ℝ) ^ 2)
      ≤ ((∑ w ∈ Finset.Ioo 0 H, (tauK (3 ^ 4) w : ℝ)) +
          (∑ w ∈ Finset.Ioo 0 H, (tauK (k ^ 4) (H - w) : ℝ))) / 2 := h1
    _ ≤ ((H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) +
          (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4)) / 2 :=
        div_le_div_of_nonneg_right (add_le_add h3_sum hk_sum) (by norm_num)
    _ = (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (81 + k ^ 4) := by ring

end ShiftedPrimeWindow
