import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine2

open scoped BigOperators

namespace TA31D

/-! ### Part 5C: General `GrpDesc` Pair & Triple Count/Sum Bounds (`ZERO q.Prime`!) -/

noncomputable def roughCountIn (U : Finset ℕ) (b0 : ℕ) (G : GrpDesc) (binFn : ℕ → ℕ) (t j : ℕ) : ℕ :=
  (U.filter fun u => cutoff < u.minFac ∧ binFn u = b0 + t ∧ u % G.q = grpRes G j).card

def chunkPairsM (M q N a : ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (M + 1) ×ˢ U).filter fun p =>
    cutoff < p.1.minFac ∧ cutoff < p.2.minFac ∧ p.1 * p.2 ≤ N ∧ (p.1 * p.2) % q = a

theorem mem_chunkPairsM {M q N a : ℕ} {U : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ chunkPairsM M q N a U ↔
      p.1 ∈ Finset.range (M + 1) ∧ p.2 ∈ U ∧
      cutoff < p.1.minFac ∧ cutoff < p.2.minFac ∧ p.1 * p.2 ≤ N ∧ (p.1 * p.2) % q = a := by
  unfold chunkPairsM; rw [Finset.mem_filter, Finset.mem_product, and_assoc]

def chunkPairs (q N a : ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  chunkPairsM splitMax q N a U

theorem mem_chunkPairs {q N a : ℕ} {U : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ chunkPairs q N a U ↔
      p.1 ∈ Finset.range (splitMax + 1) ∧ p.2 ∈ U ∧
      cutoff < p.1.minFac ∧ cutoff < p.2.minFac ∧ p.1 * p.2 ≤ N ∧ (p.1 * p.2) % q = a :=
  mem_chunkPairsM

theorem rough_is_val6 {u : ℕ} (hr : cutoff < u.minFac) : ∃ s, val6 0 s = u := by
  have h2 : ¬ 2 ∣ u := fun hd => by have := Nat.minFac_le_of_dvd (by decide) hd; change 562 < u.minFac at hr; omega
  have h3 : ¬ 3 ∣ u := fun hd => by have := Nat.minFac_le_of_dvd (by decide) hd; change 562 < u.minFac at hr; omega
  have hmod6 : u % 6 = 1 ∨ u % 6 = 5 := by omega
  refine ⟨2 * (u / 6) + if u % 6 = 1 then 0 else 1, ?_⟩
  unfold val6; rcases hmod6 with h | h <;> simp [h] <;> omega

theorem binRoughCountRange_eq_roughCountIn {sMin sCap R bStart nBins : ℕ} {G : GrpDesc} {t j : ℕ} (ht : t < nBins) :
    binRoughCountRange sMin sCap R bStart G t j =
      roughCountIn (((Finset.Ico sMin sCap).image (val6 0)).filter fun u => bStart ≤ logBin R u ∧ logBin R u < bStart + nBins)
        bStart G (logBin R) t j := by
  unfold binRoughCountRange roughCountIn
  have hinj : Function.Injective (val6 0) := fun a b h => by unfold val6 at h; omega
  rw [Finset.filter_filter, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  congr 1; ext s; simp only [Finset.mem_filter]; constructor
  · rintro ⟨hs, hr, hb, hm⟩; exact ⟨hs, ⟨by omega, by omega⟩, hr, hb, hm⟩
  · rintro ⟨hs, _, hr, hb, hm⟩; exact ⟨hs, hr, hb, hm⟩

theorem sum_roughCountIn_hlo_le {b0 nLo : ℕ} {G : GrpDesc} {binLo : ℕ → ℕ}
    {dlog : List (ℕ × ℕ)} (hvd : validDlog G dlog = true) :
    (∑ t ∈ Finset.range nLo, ∑ j ∈ Finset.range G.phi,
      roughCountIn (Finset.range (splitMax + 1)) b0 G binLo t j) ≤ splitSlot := by
  obtain ⟨_, _, _, _, hinj, _, _⟩ := validDlog_facts hvd
  have h1 : ∀ t j, roughCountIn (Finset.range (splitMax + 1)) b0 G binLo t j =
      ((Finset.Ico 0 splitSlot).filter fun s =>
        cutoff < (val6 0 s).minFac ∧ binLo (val6 0 s) = b0 + t ∧ val6 0 s % G.q = grpRes G j).card := fun t j => by
    unfold roughCountIn
    have hinj6 : Function.Injective (val6 0) := fun a b h => by unfold val6 at h; omega
    conv_rhs => rw [← Finset.card_image_of_injective _ hinj6]
    apply congrArg Finset.card; ext u
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, Nat.zero_le, true_and, Finset.mem_range]
    constructor
    · rintro ⟨hu, hr, hb, hm⟩
      obtain ⟨s, rfl⟩ := rough_is_val6 hr
      have hslt : s < splitSlot := by
        by_contra hge
        have h1' : val6 0 splitSlot ≤ val6 0 s := by unfold val6; omega
        have h2' := splitSlot_spec.2; omega
      exact ⟨s, ⟨hslt, hr, hb, hm⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hr, hb, hm⟩, rfl⟩
      have hle : val6 0 s ≤ val6 0 (splitSlot - 1) := by unfold val6; omega
      exact ⟨Nat.lt_succ_of_le (le_trans hle splitSlot_spec.1), hr, hb, hm⟩
  simp_rw [h1]
  let B : ℕ × ℕ → Finset ℕ := fun p =>
    (Finset.Ico 0 splitSlot).filter fun s =>
      cutoff < (val6 0 s).minFac ∧ binLo (val6 0 s) = b0 + p.1 ∧ val6 0 s % G.q = grpRes G p.2
  have hcard : (∑ t ∈ Finset.range nLo, ∑ j ∈ Finset.range G.phi, (B (t, j)).card) =
      ((Finset.range nLo ×ˢ Finset.range G.phi).biUnion B).card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_product]
    · intro p1 hp1 p2 hp2 hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1' h2'
      obtain ⟨_, _, hb1, hm1⟩ := Finset.mem_filter.mp h1'; obtain ⟨_, _, hb2, hm2⟩ := Finset.mem_filter.mp h2'
      exact hne (Prod.ext (by omega) (hinj p1.2 (Finset.mem_range.mp (Finset.mem_product.mp hp1).2)
        p2.2 (Finset.mem_range.mp (Finset.mem_product.mp hp2).2) (hm1.symm.trans hm2)))
  rw [hcard]
  have hsub : (Finset.range nLo ×ˢ Finset.range G.phi).biUnion B ⊆ Finset.Ico 0 splitSlot := by
    intro s hs; obtain ⟨_, _, hsb⟩ := Finset.mem_biUnion.mp hs; exact (Finset.mem_filter.mp hsb).1
  exact (Finset.card_le_card hsub).trans (by simp)

theorem validBin_mul_bounds {R u v : ℕ} {A B : Finset ℕ} {binA binB : ℕ → ℕ}
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (huA : u ∈ A) (hvB : v ∈ B)
    (hA : ValidBinFn64 R A binA) (hB : ValidBinFn R B binB) :
    ((binA u + binB v : ℕ) : ℝ) ≤ (R : ℝ) * Real.log ((u : ℝ) * (v : ℝ)) ∧
    (R : ℝ) * Real.log ((u : ℝ) * (v : ℝ)) < ((binA u + binB v + 2 : ℕ) : ℝ) + 1 / 16 := by
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have ha := hA u huA; have hb := hB v hvB
  rw [Real.log_mul hu0.ne' hv0.ne', mul_add]; push_cast
  constructor <;> linarith

theorem validBin_mul3_bounds {R u v w : ℕ} {A : Finset ℕ} {binA : ℕ → ℕ}
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hw1 : 1 ≤ w) (huA : u ∈ A) (hvA : v ∈ A) (hwA : w ∈ A)
    (hA : ValidBinFn64 R A binA) :
    ((binA u + binA v + binA w : ℕ) : ℝ) ≤ (R : ℝ) * Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ)) ∧
    (R : ℝ) * Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ)) < ((binA u + binA v + binA w + 3 : ℕ) : ℝ) + 1 / 16 := by
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hv0 : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have ha := hA u huA; have hb := hA v hvA; have hc := hA w hwA
  rw [Real.log_mul (mul_pos hu0 hv0).ne' hw0.ne', Real.log_mul hu0.ne' hv0.ne', mul_add, mul_add]; push_cast
  constructor <;> linarith

private theorem coprime_of_mod_coprime {x q : ℕ} (h : Nat.Coprime (x % q) q) : Nat.Coprime x q := by
  unfold Nat.Coprime at h ⊢; rw [Nat.gcd_comm, Nat.gcd_rec]; exact h

private theorem mod_coprime_of_coprime {x q : ℕ} (h : Nat.Coprime x q) : Nat.Coprime (x % q) q := by
  unfold Nat.Coprime at h ⊢; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact h

theorem pairBinCount_gen_eq {A B : Finset ℕ} {binA binB : ℕ → ℕ} {bA bB t j nA nB : ℕ} {G : GrpDesc}
    {dlog : List (ℕ × ℕ)} (hvd : validDlog G dlog = true) (hj : j < G.phi)
    (hbA : ∀ u ∈ A, cutoff < u.minFac → bA ≤ binA u ∧ binA u < bA + nA)
    (hbB : ∀ u ∈ B, cutoff < u.minFac → bB ≤ binB u ∧ binB u < bB + nB) :
    conv2DGrp G (roughCountIn A bA G binA) (roughCountIn B bB G binB) nA nB t j =
      ((A ×ˢ B).filter fun u =>
        cutoff < u.1.minFac ∧ cutoff < u.2.minFac ∧
        binA u.1 + binB u.2 = bA + bB + t ∧ (u.1 * u.2) % G.q = grpRes G j).card := by
  obtain ⟨hG, _, _, _, hinj, hcop_j, _⟩ := validDlog_facts hvd
  have hq0 : 0 < G.q := by have := hG.1; omega
  let FA : ℕ → ℕ → Finset ℕ := fun t0 j0 => A.filter fun n => cutoff < n.minFac ∧ binA n = bA + t0 ∧ n % G.q = grpRes G j0
  let FB : ℕ → ℕ → Finset ℕ := fun t0 j0 => B.filter fun n => cutoff < n.minFac ∧ binB n = bB + t0 ∧ n % G.q = grpRes G j0
  let I : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.range nA ×ˢ Finset.range nB) ×ˢ (Finset.range G.phi ×ˢ Finset.range G.phi)).filter
      fun x => x.1.1 + x.1.2 = t ∧ grpAdd G x.2.1 x.2.2 = j
  have hconv_eq : conv2DGrp G (roughCountIn A bA G binA) (roughCountIn B bB G binB) nA nB t j =
      ∑ x ∈ I, (FA x.1.1 x.2.1 ×ˢ FB x.1.2 x.2.2).card := by
    dsimp only [conv2DGrp, I]; rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
    by_cases ht : t1 + t2 = t
    · simp only [ht, true_and, ite_true]; rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => by
        split_ifs <;> simp [FA, FB, roughCountIn, Finset.card_product]
    · simp only [ht, false_and, ite_false, Finset.sum_const_zero]
  rw [hconv_eq, ← Finset.card_biUnion]
  · congr 1; ext ⟨u1, u2⟩
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_range, I, FA, FB]
    constructor
    · rintro ⟨⟨⟨t1, t2⟩, ⟨j1, j2⟩⟩, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ht, hjmod⟩, ⟨⟨hu1, hr1, hba1, hm1⟩, ⟨hu2, hr2, hbb2, hm2⟩⟩⟩
      refine ⟨⟨hu1, hu2⟩, hr1, hr2, by omega, ?_⟩
      rw [Nat.mul_mod, hm1, hm2, ← grpRes_grpAdd hG j1 j2, hjmod]
    · rintro ⟨⟨hu1, hu2⟩, hr1, hr2, hsum, hmul⟩
      have hcop12 : Nat.Coprime (u1 * u2) G.q := coprime_of_mod_coprime (hmul.symm ▸ hcop_j j hj)
      have hcop1 : Nat.Coprime (u1 % G.q) G.q := mod_coprime_of_coprime (Nat.coprime_mul_iff_left.mp hcop12).1
      have hcop2 : Nat.Coprime (u2 % G.q) G.q := mod_coprime_of_coprime (Nat.coprime_mul_iff_left.mp hcop12).2
      obtain ⟨j1, hj1, hgj1⟩ := validDlog_surj hvd (Nat.mod_lt u1 hq0) hcop1
      obtain ⟨j2, hj2, hgj2⟩ := validDlog_surj hvd (Nat.mod_lt u2 hq0) hcop2
      have h1 := hbA u1 hu1 hr1; have h2 := hbB u2 hu2 hr2
      have hjmod : grpAdd G j1 j2 = j := by
        apply hinj _ (grpAdd_lt hG j1 j2) j hj
        rw [grpRes_grpAdd hG j1 j2, hgj1, hgj2, ← Nat.mul_mod, hmul]
      refine ⟨((binA u1 - bA, binB u2 - bB), (j1, j2)), ?_, ?_⟩
      · dsimp only; exact ⟨⟨⟨by omega, by omega⟩, ⟨hj1, hj2⟩⟩, by omega, hjmod⟩
      · dsimp only; exact ⟨⟨hu1, hr1, by omega, hgj1.symm⟩, ⟨hu2, hr2, by omega, hgj2.symm⟩⟩
  · intro x1 hx1 x2 hx2 hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro ⟨u1, u2⟩ h1 h2
    obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp h1; obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp h2
    obtain ⟨_, _, hb1a, hm1a⟩ := Finset.mem_filter.mp h1a; obtain ⟨_, _, hb1b, hm1b⟩ := Finset.mem_filter.mp h1b
    obtain ⟨_, _, hb2a, hm2a⟩ := Finset.mem_filter.mp h2a; obtain ⟨_, _, hb2b, hm2b⟩ := Finset.mem_filter.mp h2b
    obtain ⟨hj1a, hj1b⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx1).1).2
    obtain ⟨hj2a, hj2b⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx2).1).2
    exact hne (Prod.ext (Prod.ext (by omega) (by omega))
      (Prod.ext (hinj _ (Finset.mem_range.mp hj1a) _ (Finset.mem_range.mp hj2a) (hm1a.symm.trans hm2a))
                (hinj _ (Finset.mem_range.mp hj1b) _ (Finset.mem_range.mp hj2b) (hm1b.symm.trans hm2b))))

theorem tripleBinCount_gen_eq {A : Finset ℕ} {binA : ℕ → ℕ} {b0 t j nT : ℕ} {G : GrpDesc}
    {dlog : List (ℕ × ℕ)} (hvd : validDlog G dlog = true) (hj : j < G.phi) (ht : t < nT)
    (hb0 : ∀ u ∈ A, cutoff < u.minFac → b0 ≤ binA u ∧ binA u < b0 + nT) :
    conv2DGrp G (conv2DGrp G (roughCountIn A b0 G binA) (roughCountIn A b0 G binA) nT nT)
      (roughCountIn A b0 G binA) nT nT t j =
      ((A ×ˢ A ×ˢ A).filter fun u =>
        cutoff < u.1.minFac ∧ cutoff < u.2.1.minFac ∧ cutoff < u.2.2.minFac ∧
        binA u.1 + binA u.2.1 + binA u.2.2 = 3 * b0 + t ∧ (u.1 * u.2.1 * u.2.2) % G.q = grpRes G j).card := by
  obtain ⟨hG, _, _, _, hinj, hcop_j, _⟩ := validDlog_facts hvd
  have hq0 : 0 < G.q := by have := hG.1; omega
  let B1 : ℕ → ℕ → Finset ℕ := fun t0 j0 => A.filter fun n => cutoff < n.minFac ∧ binA n = b0 + t0 ∧ n % G.q = grpRes G j0
  let B2 : ℕ → ℕ → Finset (ℕ × ℕ) := fun t0 j0 =>
    (A ×ˢ A).filter fun u => cutoff < u.1.minFac ∧ cutoff < u.2.minFac ∧
      binA u.1 + binA u.2 = b0 + b0 + t0 ∧ (u.1 * u.2) % G.q = grpRes G j0
  have hB2_card : ∀ t0 < nT, ∀ j0 < G.phi,
      conv2DGrp G (roughCountIn A b0 G binA) (roughCountIn A b0 G binA) nT nT t0 j0 = (B2 t0 j0).card :=
    fun _ _ _ hj0 => pairBinCount_gen_eq hvd hj0 hb0 hb0
  let I3 : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.range nT ×ˢ Finset.range nT) ×ˢ (Finset.range G.phi ×ˢ Finset.range G.phi)).filter
      fun x => x.1.1 + x.1.2 = t ∧ grpAdd G x.2.1 x.2.2 = j
  have hconv3 : conv2DGrp G (conv2DGrp G (roughCountIn A b0 G binA) (roughCountIn A b0 G binA) nT nT)
      (roughCountIn A b0 G binA) nT nT t j =
      ∑ x ∈ I3, ((B2 x.1.1 x.2.1 ×ˢ B1 x.1.2 x.2.2).image (fun p => (p.1.1, p.1.2, p.2))).card := by
    let C2 := conv2DGrp G (roughCountIn A b0 G binA) (roughCountIn A b0 G binA) nT nT
    change conv2DGrp G C2 (roughCountIn A b0 G binA) nT nT t j = _
    dsimp only [conv2DGrp, I3]; rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl fun t2 _ => ?_
    by_cases ht' : t1 + t2 = t
    · simp only [ht', true_and, ite_true]; rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun j2 _ => ?_
      dsimp only; split_ifs with hj'
      · rw [show C2 t1 j1 = (B2 t1 j1).card from hB2_card t1 (Finset.mem_range.mp ht1) j1 (Finset.mem_range.mp hj1),
          Finset.card_image_of_injective _ (fun a b h => by
            cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2),
          Finset.card_product]; rfl
      · rfl
    · simp only [ht', false_and, ite_false, Finset.sum_const_zero]
  rw [hconv3, ← Finset.card_biUnion]
  · congr 1; ext ⟨u1, u2, u3⟩
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range, I3, B1, B2]
    constructor
    · rintro ⟨⟨⟨t1, t2⟩, ⟨j1, j2⟩⟩, ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ht', hjmod⟩, ⟨⟨⟨a1, a2⟩, a3⟩, ⟨⟨⟨ha1, ha2⟩, hr1, hr2, hb12, hm12⟩, ⟨ha3, hr3, hb3, hm3⟩⟩, hmk⟩⟩
      simp only [Prod.mk.injEq] at hmk; obtain ⟨rfl, rfl, rfl⟩ := hmk
      dsimp only at ht' hjmod hb12 hm12 hb3 hm3 ⊢
      refine ⟨⟨ha1, ha2, ha3⟩, hr1, hr2, hr3, by omega, ?_⟩
      rw [Nat.mul_mod, hm12, hm3, ← grpRes_grpAdd hG j1 j2, hjmod]
    · rintro ⟨⟨ha1, ha2, ha3⟩, hr1, hr2, hr3, hsum, hmul⟩
      have hcop123 : Nat.Coprime (u1 * u2 * u3) G.q := coprime_of_mod_coprime (hmul.symm ▸ hcop_j j hj)
      have hcop12 : Nat.Coprime ((u1 * u2) % G.q) G.q := mod_coprime_of_coprime (Nat.coprime_mul_iff_left.mp hcop123).1
      have hcop3 : Nat.Coprime (u3 % G.q) G.q := mod_coprime_of_coprime (Nat.coprime_mul_iff_left.mp hcop123).2
      obtain ⟨j1, hj1, hgj1⟩ := validDlog_surj hvd (Nat.mod_lt (u1 * u2) hq0) hcop12
      obtain ⟨j2, hj2, hgj2⟩ := validDlog_surj hvd (Nat.mod_lt u3 hq0) hcop3
      have hb1 := hb0 u1 ha1 hr1; have hb2 := hb0 u2 ha2 hr2; have hb3 := hb0 u3 ha3 hr3
      have hjmod : grpAdd G j1 j2 = j := by
        apply hinj _ (grpAdd_lt hG j1 j2) j hj
        rw [grpRes_grpAdd hG j1 j2, hgj1, hgj2, ← Nat.mul_mod, hmul]
      refine ⟨((binA u1 + binA u2 - 2 * b0, binA u3 - b0), (j1, j2)), ?_, ?_⟩
      · dsimp only; exact ⟨⟨⟨by omega, by omega⟩, ⟨hj1, hj2⟩⟩, by omega, hjmod⟩
      · exact ⟨((u1, u2), u3), ⟨⟨⟨ha1, ha2⟩, hr1, hr2, by dsimp only; omega, hgj1.symm⟩,
          ⟨ha3, hr3, by dsimp only; omega, hgj2.symm⟩⟩, rfl⟩
  · intro x1 hx1 x2 hx2 hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro ⟨u1, u2, u3⟩ h1 h2
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, ha, he1⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨⟨b1, b2⟩, b3⟩, hb, he2⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq] at he1 he2; obtain ⟨rfl, rfl, rfl⟩ := he1; obtain ⟨rfl, rfl, rfl⟩ := he2
    obtain ⟨h1a, h1b⟩ := Finset.mem_product.mp ha; obtain ⟨h2a, h2b⟩ := Finset.mem_product.mp hb
    obtain ⟨_, _, _, hb1a, hm1a⟩ := Finset.mem_filter.mp h1a; obtain ⟨_, _, hb1b, hm1b⟩ := Finset.mem_filter.mp h1b
    obtain ⟨_, _, _, hb2a, hm2a⟩ := Finset.mem_filter.mp h2a; obtain ⟨_, _, hb2b, hm2b⟩ := Finset.mem_filter.mp h2b
    obtain ⟨hj1a, hj1b⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx1).1).2
    obtain ⟨hj2a, hj2b⟩ := Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx2).1).2
    exact hne (Prod.ext (Prod.ext (by omega) (by omega))
      (Prod.ext (hinj _ (Finset.mem_range.mp hj1a) _ (Finset.mem_range.mp hj2a) (hm1a.symm.trans hm2a))
                (hinj _ (Finset.mem_range.mp hj1b) _ (Finset.mem_range.mp hj2b) (hm1b.symm.trans hm2b))))

private theorem chunkPairSum_real_bounds_M (M : ℕ) {U : Finset ℕ} {binLo binC : ℕ → ℕ}
    {rl b0 bMin j N lN_lo lN_hi cL cH nLo nC : ℕ} {G : GrpDesc}
    (hrl12 : 12 ≤ rl) (hrl18 : rl ≤ 18) (hN1 : 1 ≤ N)
    {dlog : List (ℕ × ℕ)} (hvd : validDlog G dlog = true) (hj : j < G.phi)
    (hVLo : ValidBinFn64 (2 ^ rl) ((Finset.range (M + 1)).filter fun u => cutoff < u.minFac) binLo)
    (hVC : ValidBinFn (2 ^ rl) (U.filter fun u => cutoff < u.minFac) binC)
    (hbLo : ∀ u ∈ Finset.range (M + 1), cutoff < u.minFac → b0 ≤ binLo u ∧ binLo u < b0 + nLo)
    (hbC : ∀ u ∈ U, cutoff < u.minFac → bMin ≤ binC u ∧ binC u < bMin + nC)
    (hlog : (lN_lo : ℝ) ≤ (logScale : ℝ) * Real.log (N : ℝ) ∧ (logScale : ℝ) * Real.log (N : ℝ) ≤ (lN_hi : ℝ))
    (hcL : cL = 0 ∨ 16 * (b0 + bMin + (cL - 1)) + 33 ≤ lN_lo >>> (44 - rl))
    (hcH : ∀ u ∈ Finset.range (M + 1), ∀ v ∈ U,
      cutoff < u.minFac → cutoff < v.minFac → u * v ≤ N → binLo u + binC v < b0 + bMin + cH) :
    let R : ℕ := 2 ^ rl
    let P := conv2DGrp G (roughCountIn (Finset.range (M + 1)) b0 G binLo) (roughCountIn U bMin G binC) nLo nC
    let cntL := ∑ t ∈ Finset.range cL, P t j
    let wsumL := ∑ t ∈ Finset.range cL, t * P t j
    let cntH := ∑ t ∈ Finset.range cH, P t j
    let wsumH := ∑ t ∈ Finset.range cH, t * P t j
    ((wsumL + (b0 + bMin) * cntL : ℕ) : ℝ) ≤ (R : ℝ) * ∑ p ∈ chunkPairsM M G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ∧
    (R : ℝ) * ∑ p ∈ chunkPairsM M G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤
      ((wsumH + (b0 + bMin + 2) * cntH : ℕ) : ℝ) + (cntH : ℝ) / 16 := by
  intro R P cntL wsumL cntH wsumH
  have hR0 : (0 : ℝ) < R := by dsimp [R]; positivity
  let binSet : ℕ → Finset (ℕ × ℕ) := fun t =>
    (Finset.range (M + 1) ×ˢ U).filter fun p =>
      cutoff < p.1.minFac ∧ cutoff < p.2.minFac ∧ binLo p.1 + binC p.2 = b0 + bMin + t ∧ (p.1 * p.2) % G.q = grpRes G j
  have hmem_binSet : ∀ {t p}, p ∈ binSet t ↔
      p.1 ∈ Finset.range (M + 1) ∧ p.2 ∈ U ∧ cutoff < p.1.minFac ∧ cutoff < p.2.minFac ∧
      binLo p.1 + binC p.2 = b0 + bMin + t ∧ (p.1 * p.2) % G.q = grpRes G j := fun {t p} => by
    dsimp only [binSet]; rw [Finset.mem_filter, Finset.mem_product, and_assoc]
  have hP_card : ∀ t, P t j = (binSet t).card := fun t => pairBinCount_gen_eq hvd hj hbLo hbC
  have hdisj : ∀ t1 ∈ Finset.range (max cL cH), ∀ t2 ∈ Finset.range (max cL cH),
      t1 ≠ t2 → Disjoint (binSet t1) (binSet t2) := by
    intro t1 _ t2 _ hne; rw [Finset.disjoint_left]; intro p h1 h2
    have e1 := (hmem_binSet.mp h1).2.2.2.2.1; have e2 := (hmem_binSet.mp h2).2.2.2.2.1; omega
  constructor
  · have hU_sub : (Finset.range cL).biUnion binSet ⊆ chunkPairsM M G.q N (grpRes G j) U := by
      intro ⟨u1, u2⟩ hu
      obtain ⟨t, ht, hub⟩ := Finset.mem_biUnion.mp hu
      have ht' := Finset.mem_range.mp ht
      obtain ⟨hu1m, hu2m, hr1, hr2, hbin, hmod⟩ := hmem_binSet.mp hub
      have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2
      rcases hcL with hcL0 | hcL_le
      · omega
      · have hK16 : ((lN_lo >>> (44 - rl) : ℕ) : ℝ) / 16 ≤ (R : ℝ) * Real.log (N : ℝ) := by
          have hdiv : ((lN_lo >>> (44 - rl) : ℕ) : ℝ) * ((2 ^ (44 - rl) : ℕ) : ℝ) ≤ (lN_lo : ℝ) := by
            rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.div_mul_le_self lN_lo (2 ^ (44 - rl))
          have hls : (logScale : ℝ) = (R : ℝ) * 16 * ((2 ^ (44 - rl) : ℕ) : ℝ) := by
            unfold logScale; dsimp [R]; push_cast
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add, ← pow_add, show rl + 4 + (44 - rl) = 48 by omega]; norm_num
          rw [hls] at hlog; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
          nlinarith [hdiv, hlog.1, show (0 : ℝ) < ((2 ^ (44 - rl) : ℕ) : ℝ) by positivity]
        have hlt := (validBin_mul_bounds (by omega) (by omega)
          (Finset.mem_filter.mpr ⟨hu1m, hr1⟩) (Finset.mem_filter.mpr ⟨hu2m, hr2⟩) hVLo hVC).2
        have hle_t : 16 * (b0 + bMin + t) + 33 ≤ lN_lo >>> (44 - rl) := by omega
        have hle_tR : ((b0 + bMin + t + 2 : ℕ) : ℝ) + 1 / 16 ≤ ((lN_lo >>> (44 - rl) : ℕ) : ℝ) / 16 := by
          have h' : ((16 * (b0 + bMin + t) + 33 : ℕ) : ℝ) ≤ ((lN_lo >>> (44 - rl) : ℕ) : ℝ) := by exact_mod_cast hle_t
          push_cast at h' ⊢; linarith
        rw [hbin] at hlt
        have hlog_lt : (R : ℝ) * Real.log ((u1 : ℝ) * (u2 : ℝ)) < (R : ℝ) * Real.log (N : ℝ) := by linarith
        have hmul_lt : (u1 : ℝ) * (u2 : ℝ) < (N : ℝ) := by
          have hl : Real.log ((u1 : ℝ) * (u2 : ℝ)) < Real.log (N : ℝ) := lt_of_mul_lt_mul_left hlog_lt hR0.le
          rw [← Real.exp_lt_exp, Real.exp_log (by positivity), Real.exp_log (by positivity)] at hl; exact hl
        have hmul_le : u1 * u2 ≤ N := by
          have : ((u1 * u2 : ℕ) : ℝ) < (N : ℝ) := by push_cast; exact hmul_lt
          have : u1 * u2 < N := by exact_mod_cast this
          omega
        exact mem_chunkPairsM.mpr ⟨hu1m, hu2m, hr1, hr2, hmul_le, hmod⟩
    have hsum_lo : ((wsumL + (b0 + bMin) * cntL : ℕ) : ℝ) ≤
        ∑ t ∈ Finset.range cL, ∑ p ∈ binSet t, (R : ℝ) * Real.log ((p.1 : ℝ) * (p.2 : ℝ)) := by
      have h1 : ((wsumL + (b0 + bMin) * cntL : ℕ) : ℝ) =
          ∑ t ∈ Finset.range cL, ((b0 + bMin + t : ℕ) : ℝ) * ((binSet t).card : ℝ) := by
        dsimp only [wsumL, cntL]; push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by rw [hP_card t]; push_cast; ring
      rw [h1]; refine Finset.sum_le_sum fun t _ => ?_
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ⟨u1, u2⟩ hu => ?_
      obtain ⟨hu1m, hu2m, hr1, hr2, hbin, _⟩ := hmem_binSet.mp hu
      have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2
      simpa [hbin, R] using (validBin_mul_bounds (by omega) (by omega)
        (Finset.mem_filter.mpr ⟨hu1m, hr1⟩) (Finset.mem_filter.mpr ⟨hu2m, hr2⟩) hVLo hVC).1
    rw [← Finset.sum_biUnion (fun t1 ht1 t2 ht2 hne => hdisj t1 (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht1; omega))
      t2 (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht2; omega)) hne)] at hsum_lo
    conv_rhs => rw [Finset.mul_sum]
    exact hsum_lo.trans (Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun ⟨u1, u2⟩ hu _ => by
      obtain ⟨_, _, hr1, hr2, _, _⟩ := mem_chunkPairsM.mp hu
      have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2
      exact mul_nonneg hR0.le (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast (show 1 ≤ u1 by omega)) (by exact_mod_cast (show 1 ≤ u2 by omega)))))
  · have hsub : chunkPairsM M G.q N (grpRes G j) U ⊆ (Finset.range cH).biUnion binSet := by
      intro p hp; obtain ⟨hsp, hpU, hr1, hr2, hle, hmod⟩ := mem_chunkPairsM.mp hp
      have hb1 := (hbLo p.1 hsp hr1).1; have hb2 := (hbC p.2 hpU hr2).1
      have hlt := hcH p.1 hsp p.2 hpU hr1 hr2 hle
      exact Finset.mem_biUnion.mpr ⟨binLo p.1 + binC p.2 - (b0 + bMin), Finset.mem_range.mpr (by omega),
        hmem_binSet.mpr ⟨hsp, hpU, hr1, hr2, by omega, hmod⟩⟩
    have hdisjH : Set.PairwiseDisjoint (↑(Finset.range cH) : Set ℕ) binSet :=
      fun t1 ht1 t2 ht2 hne => hdisj t1 (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht1; omega))
        t2 (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht2; omega)) hne
    have hnn : ∀ p ∈ (Finset.range cH).biUnion binSet, 0 ≤ (R : ℝ) * Real.log ((p.1 : ℝ) * (p.2 : ℝ)) := by
      intro p hp; obtain ⟨_, _, hpf⟩ := Finset.mem_biUnion.mp hp
      have h1 := rough_ge_563 (hmem_binSet.mp hpf).2.2.1; have h2 := rough_ge_563 (hmem_binSet.mp hpf).2.2.2.1
      exact mul_nonneg hR0.le (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast (show 1 ≤ p.1 by omega)) (by exact_mod_cast (show 1 ≤ p.2 by omega))))
    calc (R : ℝ) * ∑ p ∈ chunkPairsM M G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))
        = ∑ p ∈ chunkPairsM M G.q N (grpRes G j) U, (R : ℝ) * Real.log ((p.1 : ℝ) * (p.2 : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ (Finset.range cH).biUnion binSet, (R : ℝ) * Real.log ((p.1 : ℝ) * (p.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp)
      _ = ∑ t ∈ Finset.range cH, ∑ p ∈ binSet t, (R : ℝ) * Real.log ((p.1 : ℝ) * (p.2 : ℝ)) := Finset.sum_biUnion hdisjH
      _ ≤ ∑ t ∈ Finset.range cH, ((((b0 + bMin + t + 2 : ℕ) : ℝ) + 1 / 16) * ((P t j : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum; intro t _
          calc ∑ p ∈ binSet t, (R : ℝ) * Real.log ((p.1 : ℝ) * (p.2 : ℝ))
              ≤ ∑ _p ∈ binSet t, (((b0 + bMin + t + 2 : ℕ) : ℝ) + 1 / 16) := by
                apply Finset.sum_le_sum; intro p hp
                obtain ⟨hp1R, hp2U, hr1, hr2, heq, _⟩ := hmem_binSet.mp hp
                have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2
                exact le_of_lt (by simpa [heq, R] using (validBin_mul_bounds (by omega) (by omega)
                  (Finset.mem_filter.mpr ⟨hp1R, hr1⟩) (Finset.mem_filter.mpr ⟨hp2U, hr2⟩) hVLo hVC).2)
            _ = (((b0 + bMin + t + 2 : ℕ) : ℝ) + 1 / 16) * ((P t j : ℕ) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, ← hP_card t, mul_comm]
      _ = ((wsumH + (b0 + bMin + 2) * cntH : ℕ) : ℝ) + (cntH : ℝ) / 16 := by
          dsimp [wsumH, cntH]; push_cast; simp_rw [div_eq_mul_inv]
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring

theorem chunkPairSum_real_bounds {U : Finset ℕ} {binLo binC : ℕ → ℕ}
    {rl b0 bMin j N lN_lo lN_hi cL cH nLo nC : ℕ} {G : GrpDesc}
    (hrl12 : 12 ≤ rl) (hrl18 : rl ≤ 18) (hN1 : 1 ≤ N)
    {dlog : List (ℕ × ℕ)} (hvd : validDlog G dlog = true) (hj : j < G.phi)
    (hVLo : ValidBinFn64 (2 ^ rl) ((Finset.range (splitMax + 1)).filter fun u => cutoff < u.minFac) binLo)
    (hVC : ValidBinFn (2 ^ rl) (U.filter fun u => cutoff < u.minFac) binC)
    (hbLo : ∀ u ∈ Finset.range (splitMax + 1), cutoff < u.minFac → b0 ≤ binLo u ∧ binLo u < b0 + nLo)
    (hbC : ∀ u ∈ U, cutoff < u.minFac → bMin ≤ binC u ∧ binC u < bMin + nC)
    (hlog : (lN_lo : ℝ) ≤ (logScale : ℝ) * Real.log (N : ℝ) ∧ (logScale : ℝ) * Real.log (N : ℝ) ≤ (lN_hi : ℝ))
    (hcL : cL = 0 ∨ 16 * (b0 + bMin + (cL - 1)) + 33 ≤ lN_lo >>> (44 - rl))
    (hcH : ∀ u ∈ Finset.range (splitMax + 1), ∀ v ∈ U,
      cutoff < u.minFac → cutoff < v.minFac → u * v ≤ N → binLo u + binC v < b0 + bMin + cH) :
    let R : ℕ := 2 ^ rl
    let P := conv2DGrp G (roughCountIn (Finset.range (splitMax + 1)) b0 G binLo) (roughCountIn U bMin G binC) nLo nC
    let cntL := ∑ t ∈ Finset.range cL, P t j
    let wsumL := ∑ t ∈ Finset.range cL, t * P t j
    let cntH := ∑ t ∈ Finset.range cH, P t j
    let wsumH := ∑ t ∈ Finset.range cH, t * P t j
    ((wsumL + (b0 + bMin) * cntL : ℕ) : ℝ) ≤ (R : ℝ) * ∑ p ∈ chunkPairs G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ∧
    (R : ℝ) * ∑ p ∈ chunkPairs G.q N (grpRes G j) U, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤
      ((wsumH + (b0 + bMin + 2) * cntH : ℕ) : ℝ) + (cntH : ℝ) / 16 :=
  chunkPairSum_real_bounds_M splitMax hrl12 hrl18 hN1 hvd hj hVLo hVC hbLo hbC hlog hcL hcH

private theorem tripleSum_gen_bounds_M (M : ℕ) (hM_eq : M = splitMax) {binLo : ℕ → ℕ}
    {rl b0 j N lN_lo lN_hi cTL cTH nT : ℕ} {G : GrpDesc}
    (hrl14 : 12 ≤ rl) (hrl18 : rl ≤ 18) (hN : N ≤ upper) (hN1 : 1 ≤ N)
    (hcTL_le : cTL ≤ nT) (hcTH_le : cTH ≤ nT)
    {dlog : List (ℕ × ℕ)} (hvd : validDlog G dlog = true) (hj : j < G.phi)
    (hVLo : ValidBinFn64 (2 ^ rl) ((Finset.range (M + 1)).filter (fun u => cutoff < u.minFac)) binLo)
    (hbLo : ∀ u ∈ Finset.range (M + 1), cutoff < u.minFac → b0 ≤ binLo u ∧ binLo u < b0 + nT)
    (hlog : (lN_lo : ℝ) ≤ (logScale : ℝ) * Real.log (N : ℝ) ∧ (logScale : ℝ) * Real.log (N : ℝ) ≤ (lN_hi : ℝ))
    (hcTL : cTL = 0 ∨ 16 * (3 * b0 + (cTL - 1)) + 49 ≤ lN_lo >>> (44 - rl))
    (hcTH : ∀ u v w, cutoff < u.minFac → cutoff < v.minFac → cutoff < w.minFac →
      u * v * w ≤ N → binLo u + binLo v + binLo w < 3 * b0 + cTH) :
    let R := 2 ^ rl
    let H := roughCountIn (Finset.range (M + 1)) b0 G binLo
    let T := conv2DGrp G (conv2DGrp G H H nT nT) H nT nT
    let cntL := ∑ t ∈ Finset.range cTL, T t j
    let wsumL := ∑ t ∈ Finset.range cTL, t * T t j
    let cntH := ∑ t ∈ Finset.range cTH, T t j
    let wsumH := ∑ t ∈ Finset.range cTH, t * T t j
    let tNL := wsumL + (3 * b0) * cntL
    let tNH := wsumH + (3 * b0 + 3) * cntH + ((cntH + 15) >>> 4)
    (tNL : ℝ) ≤ (R : ℝ) * ∑ u ∈ roughTriples G.q N (grpRes G j), Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ∧
    (R : ℝ) * ∑ u ∈ roughTriples G.q N (grpRes G j), Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ≤ (tNH : ℝ) := by
  intro R H T cntL wsumL cntH wsumH tNL tNH
  have hR0 : (0 : ℝ) < R := by dsimp [R]; positivity
  let binSet : ℕ → Finset (ℕ × ℕ × ℕ) := fun t =>
    (Finset.range (M + 1) ×ˢ Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter fun u =>
      cutoff < u.1.minFac ∧ cutoff < u.2.1.minFac ∧ cutoff < u.2.2.minFac ∧
      binLo u.1 + binLo u.2.1 + binLo u.2.2 = 3 * b0 + t ∧ (u.1 * u.2.1 * u.2.2) % G.q = grpRes G j
  have hmem_binSet : ∀ {t u}, u ∈ binSet t ↔
      u.1 ∈ Finset.range (M + 1) ∧ u.2.1 ∈ Finset.range (M + 1) ∧ u.2.2 ∈ Finset.range (M + 1) ∧
      cutoff < u.1.minFac ∧ cutoff < u.2.1.minFac ∧ cutoff < u.2.2.minFac ∧
      binLo u.1 + binLo u.2.1 + binLo u.2.2 = 3 * b0 + t ∧ (u.1 * u.2.1 * u.2.2) % G.q = grpRes G j := fun {t u} => by
    dsimp only [binSet]; rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, and_assoc, and_assoc]
  have hT_card : ∀ t < nT, T t j = (binSet t).card := fun t ht => tripleBinCount_gen_eq hvd hj ht hbLo
  have hdisj : ∀ t1 ∈ Finset.range (max cTL cTH), ∀ t2 ∈ Finset.range (max cTL cTH),
      t1 ≠ t2 → Disjoint (binSet t1) (binSet t2) := by
    intro t1 _ t2 _ hne; rw [Finset.disjoint_left]; intro u h1 h2
    have e1 := (hmem_binSet.mp h1).2.2.2.2.2.2.1; have e2 := (hmem_binSet.mp h2).2.2.2.2.2.2.1; omega
  have hU_sub : (Finset.range cTL).biUnion binSet ⊆ roughTriples G.q N (grpRes G j) := by
    intro ⟨u1, u2, u3⟩ hu
    obtain ⟨t, ht, hub⟩ := Finset.mem_biUnion.mp hu
    have ht' := Finset.mem_range.mp ht
    obtain ⟨hu1m, hu2m, hu3m, hr1, hr2, hr3, hbin, hmod⟩ := hmem_binSet.mp hub
    have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2; have h3 := rough_ge_563 hr3
    rcases hcTL with hcTL0 | hcTL_le'
    · omega
    · have hK16 : ((lN_lo >>> (44 - rl) : ℕ) : ℝ) / 16 ≤ (R : ℝ) * Real.log (N : ℝ) := by
        have hdiv : ((lN_lo >>> (44 - rl) : ℕ) : ℝ) * ((2 ^ (44 - rl) : ℕ) : ℝ) ≤ (lN_lo : ℝ) := by
          rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.div_mul_le_self lN_lo (2 ^ (44 - rl))
        have hls : (logScale : ℝ) = (R : ℝ) * 16 * ((2 ^ (44 - rl) : ℕ) : ℝ) := by
          unfold logScale; dsimp [R]; push_cast
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add, ← pow_add, show rl + 4 + (44 - rl) = 48 by omega]; norm_num
        rw [hls] at hlog; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
        nlinarith [hdiv, hlog.1, show (0 : ℝ) < ((2 ^ (44 - rl) : ℕ) : ℝ) by positivity]
      have hlt := (validBin_mul3_bounds (by omega) (by omega) (by omega)
        (Finset.mem_filter.mpr ⟨hu1m, hr1⟩) (Finset.mem_filter.mpr ⟨hu2m, hr2⟩) (Finset.mem_filter.mpr ⟨hu3m, hr3⟩) hVLo).2
      have hle_t : 16 * (3 * b0 + t) + 49 ≤ lN_lo >>> (44 - rl) := by omega
      have hle_tR : ((3 * b0 + t + 3 : ℕ) : ℝ) + 1 / 16 ≤ ((lN_lo >>> (44 - rl) : ℕ) : ℝ) / 16 := by
        have h' : ((16 * (3 * b0 + t) + 49 : ℕ) : ℝ) ≤ ((lN_lo >>> (44 - rl) : ℕ) : ℝ) := by exact_mod_cast hle_t
        push_cast at h' ⊢; linarith
      rw [hbin] at hlt
      have hlog_lt : (R : ℝ) * Real.log ((u1 : ℝ) * (u2 : ℝ) * (u3 : ℝ)) < (R : ℝ) * Real.log (N : ℝ) := by linarith
      have hmul_lt : (u1 : ℝ) * (u2 : ℝ) * (u3 : ℝ) < (N : ℝ) := by
        have hl : Real.log ((u1 : ℝ) * (u2 : ℝ) * (u3 : ℝ)) < Real.log (N : ℝ) := lt_of_mul_lt_mul_left hlog_lt hR0.le
        rw [← Real.exp_lt_exp, Real.exp_log (by positivity), Real.exp_log (by positivity)] at hl; exact hl
      have hmul_le : u1 * u2 * u3 ≤ N := by
        have : ((u1 * u2 * u3 : ℕ) : ℝ) < (N : ℝ) := by push_cast; exact hmul_lt
        have : u1 * u2 * u3 < N := by exact_mod_cast this
        omega
      exact mem_roughTriples.mpr ⟨hr1, hr2, hr3, hmul_le, hmod⟩
  have hR_sub : roughTriples G.q N (grpRes G j) ⊆ (Finset.range cTH).biUnion binSet := by
    intro ⟨u1, u2, u3⟩ hu
    obtain ⟨hr1, hr2, hr3, hle, hmod⟩ := mem_roughTriples.mp hu
    have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2; have h3 := rough_ge_563 hr3
    have hu1_le : u1 ≤ M := by
      have h23 : 563 * 563 ≤ u2 * u3 := Nat.mul_le_mul h2 h3
      have hmul : u1 * (563 * 563) ≤ upper := by have := Nat.mul_le_mul_left u1 h23; linarith [hle.trans hN, show u1 * (u2 * u3) = u1 * u2 * u3 by ring]
      rw [hM_eq]; unfold upper at hmul; unfold splitMax; omega
    have hu2_le : u2 ≤ M := by
      have h13 : 563 * 563 ≤ u1 * u3 := Nat.mul_le_mul h1 h3
      have hmul : u2 * (563 * 563) ≤ upper := by have := Nat.mul_le_mul_left u2 h13; linarith [hle.trans hN, show u2 * (u1 * u3) = u1 * u2 * u3 by ring]
      rw [hM_eq]; unfold upper at hmul; unfold splitMax; omega
    have hu3_le : u3 ≤ M := by
      have h12 : 563 * 563 ≤ u1 * u2 := Nat.mul_le_mul h1 h2
      have hmul : u3 * (563 * 563) ≤ upper := by have := Nat.mul_le_mul_left u3 h12; linarith [hle.trans hN, show u3 * (u1 * u2) = u1 * u2 * u3 by ring]
      rw [hM_eq]; unfold upper at hmul; unfold splitMax; omega
    have hb1 := (hbLo u1 (Finset.mem_range.mpr (Nat.lt_succ_of_le hu1_le)) hr1).1
    have hb2 := (hbLo u2 (Finset.mem_range.mpr (Nat.lt_succ_of_le hu2_le)) hr2).1
    have hb3 := (hbLo u3 (Finset.mem_range.mpr (Nat.lt_succ_of_le hu3_le)) hr3).1
    have hhi := hcTH u1 u2 u3 hr1 hr2 hr3 hle
    refine Finset.mem_biUnion.mpr ⟨binLo u1 + binLo u2 + binLo u3 - 3 * b0, Finset.mem_range.mpr (by omega),
      hmem_binSet.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hu1_le),
        Finset.mem_range.mpr (Nat.lt_succ_of_le hu2_le), Finset.mem_range.mpr (Nat.lt_succ_of_le hu3_le),
        hr1, hr2, hr3, by dsimp only; omega, hmod⟩⟩
  constructor
  · have hsum_lo : (tNL : ℝ) ≤ ∑ t ∈ Finset.range cTL, ∑ u ∈ binSet t, (R : ℝ) * Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) := by
      have h1 : (tNL : ℝ) = ∑ t ∈ Finset.range cTL, ((3 * b0 + t : ℕ) : ℝ) * ((binSet t).card : ℝ) := by
        dsimp only [tNL, wsumL, cntL]; push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => by rw [hT_card t (lt_of_lt_of_le (Finset.mem_range.mp ht) hcTL_le)]; push_cast; ring
      rw [h1]; refine Finset.sum_le_sum fun t _ => ?_
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ⟨u1, u2, u3⟩ hu => ?_
      obtain ⟨hu1m, hu2m, hu3m, hr1, hr2, hr3, hbin, _⟩ := hmem_binSet.mp hu
      have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2; have h3 := rough_ge_563 hr3
      simpa [hbin, R] using (validBin_mul3_bounds (by omega) (by omega) (by omega)
        (Finset.mem_filter.mpr ⟨hu1m, hr1⟩) (Finset.mem_filter.mpr ⟨hu2m, hr2⟩) (Finset.mem_filter.mpr ⟨hu3m, hr3⟩) hVLo).1
    rw [← Finset.sum_biUnion (fun t1 ht1 t2 ht2 hne => hdisj t1 (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht1; omega))
      t2 (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht2; omega)) hne)] at hsum_lo
    conv_rhs => rw [Finset.mul_sum]
    exact hsum_lo.trans (Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun ⟨u1, u2, u3⟩ hu _ => by
      obtain ⟨hr1, hr2, hr3, _, _⟩ := mem_roughTriples.mp hu
      have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2; have h3 := rough_ge_563 hr3
      have h12 : 1 ≤ u1 * u2 := by nlinarith
      have h123 : 1 ≤ u1 * u2 * u3 := by nlinarith
      exact mul_nonneg hR0.le (Real.log_nonneg (by exact_mod_cast h123)))
  · have hsum_hi : (∑ t ∈ Finset.range cTH, ∑ u ∈ binSet t, (R : ℝ) * Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) ≤ (tNH : ℝ) := by
      have hceil : (cntH : ℝ) / (16 : ℝ) ≤ (((cntH + 15) >>> 4 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16), Nat.shiftRight_eq_div_pow, show (2 ^ 4 : ℕ) = 16 by decide]
        have hnat := nat_le_ceilDiv_mul cntH 16 (by decide)
        have hreal : (cntH : ℝ) ≤ (((cntH + 15) / 16 * 16 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hreal; exact hreal
      have h1 : (∑ t ∈ Finset.range cTH, (((3 * b0 + t + 3 : ℕ) : ℝ) + 1 / 16) * ((binSet t).card : ℝ)) ≤ (tNH : ℝ) := by
        have hlin : (∑ t ∈ Finset.range cTH, (((3 * b0 + t + 3 : ℕ) : ℝ) + 1 / 16) * ((binSet t).card : ℝ)) =
            (wsumH : ℝ) + ((3 * b0 + 3 : ℕ) : ℝ) * (cntH : ℝ) + (cntH : ℝ) / 16 := by
          dsimp only [wsumH, cntH]; push_cast
          conv_rhs => rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht => by rw [hT_card t (lt_of_lt_of_le (Finset.mem_range.mp ht) hcTH_le)]; push_cast; ring
        rw [hlin]; dsimp only [tNH]; push_cast; linarith
      refine le_trans ?_ h1
      refine Finset.sum_le_sum fun t _ => ?_
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ⟨u1, u2, u3⟩ hu => ?_
      obtain ⟨hu1m, hu2m, hu3m, hr1, hr2, hr3, hbin, _⟩ := hmem_binSet.mp hu
      have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2; have h3 := rough_ge_563 hr3
      exact le_of_lt (by simpa [hbin, R] using (validBin_mul3_bounds (by omega) (by omega) (by omega)
        (Finset.mem_filter.mpr ⟨hu1m, hr1⟩) (Finset.mem_filter.mpr ⟨hu2m, hr2⟩) (Finset.mem_filter.mpr ⟨hu3m, hr3⟩) hVLo).2)
    rw [← Finset.sum_biUnion (fun t1 ht1 t2 ht2 hne => hdisj t1 (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht1; omega))
      t2 (Finset.mem_range.mpr (by have := Finset.mem_range.mp ht2; omega)) hne)] at hsum_hi
    conv_lhs => rw [Finset.mul_sum]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun ⟨u1, u2, u3⟩ hu _ => by
      obtain ⟨t, _, hub⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨_, _, _, hr1, hr2, hr3, _, _⟩ := hmem_binSet.mp hub
      have h1 := rough_ge_563 hr1; have h2 := rough_ge_563 hr2; have h3 := rough_ge_563 hr3
      have h12 : 1 ≤ u1 * u2 := by nlinarith
      have h123 : 1 ≤ u1 * u2 * u3 := by nlinarith
      exact mul_nonneg hR0.le (Real.log_nonneg (by exact_mod_cast h123))).trans hsum_hi

theorem tripleSum_gen_bounds {binLo : ℕ → ℕ}
    {rl b0 j N lN_lo lN_hi cTL cTH nT : ℕ} {G : GrpDesc}
    (hrl14 : 12 ≤ rl) (hrl18 : rl ≤ 18) (hN : N ≤ upper) (hN1 : 1 ≤ N)
    (hcTL_le : cTL ≤ nT) (hcTH_le : cTH ≤ nT)
    {dlog : List (ℕ × ℕ)} (hvd : validDlog G dlog = true) (hj : j < G.phi)
    (hVLo : ValidBinFn64 (2 ^ rl) ((Finset.range (splitMax + 1)).filter (fun u => cutoff < u.minFac)) binLo)
    (hbLo : ∀ u ∈ Finset.range (splitMax + 1), cutoff < u.minFac → b0 ≤ binLo u ∧ binLo u < b0 + nT)
    (hlog : (lN_lo : ℝ) ≤ (logScale : ℝ) * Real.log (N : ℝ) ∧ (logScale : ℝ) * Real.log (N : ℝ) ≤ (lN_hi : ℝ))
    (hcTL : cTL = 0 ∨ 16 * (3 * b0 + (cTL - 1)) + 49 ≤ lN_lo >>> (44 - rl))
    (hcTH : ∀ u v w, cutoff < u.minFac → cutoff < v.minFac → cutoff < w.minFac →
      u * v * w ≤ N → binLo u + binLo v + binLo w < 3 * b0 + cTH) :
    let R := 2 ^ rl
    let H := roughCountIn (Finset.range (splitMax + 1)) b0 G binLo
    let T := conv2DGrp G (conv2DGrp G H H nT nT) H nT nT
    let cntL := ∑ t ∈ Finset.range cTL, T t j
    let wsumL := ∑ t ∈ Finset.range cTL, t * T t j
    let cntH := ∑ t ∈ Finset.range cTH, T t j
    let wsumH := ∑ t ∈ Finset.range cTH, t * T t j
    let tNL := wsumL + (3 * b0) * cntL
    let tNH := wsumH + (3 * b0 + 3) * cntH + ((cntH + 15) >>> 4)
    (tNL : ℝ) ≤ (R : ℝ) * ∑ u ∈ roughTriples G.q N (grpRes G j), Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ∧
    (R : ℝ) * ∑ u ∈ roughTriples G.q N (grpRes G j), Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ≤ (tNH : ℝ) :=
  tripleSum_gen_bounds_M splitMax rfl hrl14 hrl18 hN hN1 hcTL_le hcTH_le hvd hj hVLo hbLo hlog hcTL hcTH

private theorem roughPairs_chunk_decomp_M (M : ℕ) (hM_eq : M = splitMax) {q N a : ℕ} (hN : N ≤ upper)
    {Us : List (Finset ℕ)}
    (hgt : ∀ U ∈ Us, ∀ u ∈ U, M < u)
    (hdisj : Us.Pairwise Disjoint)
    (hcover : ∀ u, cutoff < u.minFac → M < u → u ≤ pairMax → ∃ U ∈ Us, u ∈ U) :
    (∑ p ∈ roughPairs q N a, Real.log ((p.1 : ℝ) * (p.2 : ℝ))) =
      (∑ p ∈ chunkPairsM M q N a (Finset.range (M + 1)), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) +
      2 * (Us.map fun U => ∑ p ∈ chunkPairsM M q N a U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))).sum := by
  let P_lo := chunkPairsM M q N a (Finset.range (M + 1))
  let P_hi := (roughPairs q N a).filter fun p => p.1 ≤ M ∧ M < p.2
  let P_sw := (roughPairs q N a).filter fun p => M < p.1 ∧ p.2 ≤ M
  have h1 : roughPairs q N a = P_lo ∪ (P_hi ∪ P_sw) := by
    ext ⟨u1, u2⟩
    simp only [Finset.mem_union, Finset.mem_filter, P_lo, P_hi, P_sw, mem_chunkPairsM, Finset.mem_range, mem_roughPairs]
    constructor
    · rintro ⟨hr1, hr2, hle, hmod⟩
      by_cases h1 : u1 ≤ M
      · by_cases h2 : u2 ≤ M
        · left; exact ⟨by omega, by omega, hr1, hr2, hle, hmod⟩
        · right; left; exact ⟨⟨hr1, hr2, hle, hmod⟩, h1, by omega⟩
      · have h2 : u2 ≤ M := by
          by_contra hgt2
          have hm : (M + 1) * (M + 1) ≤ u1 * u2 := Nat.mul_le_mul (by omega) (by omega)
          have hup : upper < (M + 1) * (M + 1) := by rw [hM_eq]; exact splitMax_sq_gt
          omega
        right; right; exact ⟨⟨hr1, hr2, hle, hmod⟩, by omega, h2⟩
    · rintro (⟨_, _, hr1, hr2, hle, hmod⟩ | ⟨⟨hr1, hr2, hle, hmod⟩, _, _⟩ | ⟨⟨hr1, hr2, hle, hmod⟩, _, _⟩) <;>
        exact ⟨hr1, hr2, hle, hmod⟩
  have hd1 : Disjoint P_hi P_sw := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  have hd2 : Disjoint P_lo (P_hi ∪ P_sw) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨hp1, hp2, _⟩ := mem_chunkPairsM.mp h1
    have h1a := Finset.mem_range.mp hp1; have h1b := Finset.mem_range.mp hp2
    rcases Finset.mem_union.mp h2 with h2a | h2b
    · have := (Finset.mem_filter.mp h2a).2.2; omega
    · have := (Finset.mem_filter.mp h2b).2.1; omega
  have hswap_eq : (∑ p ∈ P_sw, Real.log ((p.1 : ℝ) * (p.2 : ℝ))) =
      ∑ p ∈ P_hi, Real.log ((p.1 : ℝ) * (p.2 : ℝ)) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨u1, u2⟩ hp
      obtain ⟨hmem, hgt1, hle2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr1, hr2, hle, hmod⟩ := mem_roughPairs.mp hmem
      exact Finset.mem_filter.mpr ⟨mem_roughPairs.mpr ⟨hr2, hr1, by rw [Nat.mul_comm]; exact hle, by rw [Nat.mul_comm]; exact hmod⟩, hle2, hgt1⟩
    · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨u1, u2⟩ hp
      obtain ⟨hmem, hle1, hgt2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr1, hr2, hle, hmod⟩ := mem_roughPairs.mp hmem
      exact ⟨(u2, u1), Finset.mem_filter.mpr ⟨mem_roughPairs.mpr ⟨hr2, hr1, by rw [Nat.mul_comm]; exact hle, by rw [Nat.mul_comm]; exact hmod⟩, hgt2, hle1⟩, rfl⟩
    · intro ⟨u1, u2⟩ _; dsimp only; rw [mul_comm]
  have hchunks_sum : (∑ p ∈ P_hi, Real.log ((p.1 : ℝ) * (p.2 : ℝ))) =
      (Us.map fun U => ∑ p ∈ chunkPairsM M q N a U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))).sum := by
    have hgo : ∀ (ls : List (Finset ℕ)), ls.Pairwise Disjoint →
        (∑ p ∈ ls.foldr (fun U acc => chunkPairsM M q N a U ∪ acc) ∅, Real.log ((p.1 : ℝ) * (p.2 : ℝ))) =
        (ls.map fun U => ∑ p ∈ chunkPairsM M q N a U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))).sum := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons U rest ih =>
        intro hpw; rw [List.pairwise_cons] at hpw
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        have hdisjU : Disjoint (chunkPairsM M q N a U) (rest.foldr (fun V acc => chunkPairsM M q N a V ∪ acc) ∅) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          have hu2 : p.2 ∈ U := (mem_chunkPairsM.mp hp1).2.1
          have hmem_fold : ∀ (ms : List (Finset ℕ)), p ∈ ms.foldr (fun V acc => chunkPairsM M q N a V ∪ acc) ∅ → ∃ V ∈ ms, p.2 ∈ V := by
            intro ms; induction ms with
            | nil => intro h; cases h
            | cons V ms ih' =>
              intro h; simp only [List.foldr_cons, Finset.mem_union] at h
              rcases h with hV | hms
              · exact ⟨V, List.mem_cons_self, (mem_chunkPairsM.mp hV).2.1⟩
              · obtain ⟨W, hW, hpW⟩ := ih' hms; exact ⟨W, List.mem_cons_of_mem _ hW, hpW⟩
          obtain ⟨V, hV, hpV⟩ := hmem_fold rest hp2
          exact Finset.disjoint_left.mp (hpw.1 V hV) hu2 hpV
        rw [Finset.sum_union hdisjU, ih hpw.2]
    rw [← hgo Us hdisj]; congr 1
    ext ⟨u1, u2⟩
    have hmem_fold : ∀ (ms : List (Finset ℕ)), (u1, u2) ∈ ms.foldr (fun V acc => chunkPairsM M q N a V ∪ acc) ∅ ↔
        ∃ V ∈ ms, (u1, u2) ∈ chunkPairsM M q N a V := by
      intro ms; induction ms with
      | nil => simp
      | cons V ms ih' =>
        simp only [List.foldr_cons, Finset.mem_union, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact ⟨V, Or.inl rfl, h⟩
          · obtain ⟨W, hW, hpW⟩ := ih'.mp h; exact ⟨W, Or.inr hW, hpW⟩
        · rintro ⟨W, rfl | hW, hpW⟩
          · exact Or.inl hpW
          · exact Or.inr (ih'.mpr ⟨W, hW, hpW⟩)
    rw [hmem_fold]
    simp only [P_hi, Finset.mem_filter, mem_chunkPairsM, Finset.mem_range, mem_roughPairs]
    constructor
    · rintro ⟨⟨hr1, hr2, hle, hmod⟩, hle1, hgt2⟩
      have h1 := rough_ge_563 hr1
      have hu2_pm : u2 ≤ pairMax := by
        have hmul : 563 * u2 ≤ upper := le_trans (Nat.mul_le_mul_right u2 h1) (hle.trans hN)
        unfold upper at hmul; unfold pairMax; omega
      obtain ⟨U, hU, hu2U⟩ := hcover u2 hr2 hgt2 hu2_pm
      exact ⟨U, hU, by omega, hu2U, hr1, hr2, hle, hmod⟩
    · rintro ⟨U, hU, hle1, hu2U, hr1, hr2, hle, hmod⟩
      exact ⟨⟨hr1, hr2, hle, hmod⟩, by omega, hgt U hU u2 hu2U⟩
  rw [h1, Finset.sum_union hd2, Finset.sum_union hd1, hswap_eq, hchunks_sum]; ring

/-- Exact partition of `roughPairs q N a` into `H_lo × H_lo` plus `2 * ∑_{U ∈ Us} (H_lo × U)`! -/
theorem roughPairs_chunk_decomp {q N a : ℕ} (hN : N ≤ upper)
    {Us : List (Finset ℕ)}
    (hgt : ∀ U ∈ Us, ∀ u ∈ U, splitMax < u)
    (hdisj : Us.Pairwise Disjoint)
    (hcover : ∀ u, cutoff < u.minFac → splitMax < u → u ≤ pairMax → ∃ U ∈ Us, u ∈ U) :
    (∑ p ∈ roughPairs q N a, Real.log ((p.1 : ℝ) * (p.2 : ℝ))) =
      (∑ p ∈ chunkPairs q N a (Finset.range (splitMax + 1)), Real.log ((p.1 : ℝ) * (p.2 : ℝ))) +
      2 * (Us.map fun U => ∑ p ∈ chunkPairs q N a U, Real.log ((p.1 : ℝ) * (p.2 : ℝ))).sum :=
  roughPairs_chunk_decomp_M splitMax rfl hN hgt hdisj hcover

noncomputable def psiAP (q n a : ℕ) : ℝ :=
  ∑ k ∈ residuePrefix q n a, ArithmeticFunction.vonMangoldt k

def KnotOK (c i : ℕ) : Prop :=
  RoughAt c i →
    |psiAP (clsQ c) (clsStep c * i) (clsA c) - ((clsStep c * i : ℕ) : ℝ) / (clsPhi c : ℝ)| ≤
      4 * √((clsStep c * i - clsStep c : ℕ) : ℝ) - (clsStep c : ℝ) / (clsPhi c : ℝ)

set_option maxHeartbeats 600000 in
theorem knotFit_lane_sound {c i R phi pairNumLo pairNumHi tripNumLo tripNumHi B : ℕ}
    (hc : c < 924) (hR : 0 < R) (hphi : clsPhi c = phi) (hphi0 : 0 < phi)
    (hiF : clsFirst c ≤ i) (hiL : i ≤ clsLast c)
    (hN_le : clsStep c * i ≤ upper)
    (hB : B * B ≤ 16 * (clsStep c * i - clsStep c) * (6 * R * phi) * (6 * R * phi))
    (hP_lo : (pairNumLo : ℝ) ≤ (R : ℝ) * ∑ u ∈ roughPairs (clsQ c) (clsStep c * i) (clsA c), Real.log ((u.1 : ℝ) * (u.2 : ℝ)))
    (hP_hi : (R : ℝ) * ∑ u ∈ roughPairs (clsQ c) (clsStep c * i) (clsA c), Real.log ((u.1 : ℝ) * (u.2 : ℝ)) ≤ (pairNumHi : ℝ))
    (hT_lo : (tripNumLo : ℝ) ≤ (R : ℝ) * ∑ u ∈ roughTriples (clsQ c) (clsStep c * i) (clsA c), Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)))
    (hT_hi : (R : ℝ) * ∑ u ∈ roughTriples (clsQ c) (clsStep c * i) (clsA c), Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) ≤ (tripNumHi : ℝ))
    (hU : ctrVal c (i - clsFirst c) * (6 * R * phi) + (2 * phi) * tripNumHi +
          ((clsBand c + smallCap) * (6 * R * phi) + 6 * R * clsStep c) ≤
          (3 * phi) * pairNumLo + (6 * R * (clsStep c * i) + B))
    (hL : (3 * phi) * pairNumHi + (6 * R * (clsStep c * i) + 6 * R * clsStep c + clsBand c * (6 * R * phi)) ≤
          ctrVal c (i - clsFirst c) * (6 * R * phi) + (2 * phi) * tripNumLo + B) :
    KnotOK c i := by
  intro hr
  unfold RoughAt at hr
  have hd := prefixDecomposition (q := clsQ c) (n := clsStep c * i) (a := clsA c) hN_le
  have hs := smallWeight_sum_bounds (q := clsQ c) (n := clsStep c * i) (a := clsA c) hN_le
  have hr' : ((ctrVal c (i - clsFirst c) : ℝ) - (clsBand c : ℝ)) ≤
      (∑ k ∈ residuePrefix (clsQ c) (clsStep c * i) (clsA c), roughWeight k) ∧
      (∑ k ∈ residuePrefix (clsQ c) (clsStep c * i) (clsA c), roughWeight k) ≤
      ((ctrVal c (i - clsFirst c) : ℝ) + (clsBand c : ℝ)) := hr
  set N : ℕ := clsStep c * i
  set D : ℝ := ((6 * R * phi : ℕ) : ℝ)
  have hD0 : (0 : ℝ) < D := by dsimp [D]; positivity
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hphiR : (0 : ℝ) < phi := by exact_mod_cast hphi0
  have hB_le : (B : ℝ) ≤ 4 * D * √((N - clsStep c : ℕ) : ℝ) := by
    have hB2 : ((B : ℝ)) ^ 2 ≤ (4 * D * √((N - clsStep c : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hB' : ((B * B : ℕ) : ℝ) ≤ ((16 * (N - clsStep c) * (6 * R * phi) * (6 * R * phi) : ℕ) : ℝ) := by exact_mod_cast hB
      push_cast at hB'; dsimp only [D]; push_cast; linarith
    nlinarith only [hB2, (Nat.cast_nonneg B : (0 : ℝ) ≤ (B : ℝ)),
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hD0.le) (Real.sqrt_nonneg ((N - clsStep c : ℕ) : ℝ))]
  set A_sum : ℝ := ∑ k ∈ residuePrefix (clsQ c) N (clsA c), roughWeight k
  set P_sum : ℝ := ∑ u ∈ roughPairs (clsQ c) N (clsA c), Real.log ((u.1 : ℝ) * (u.2 : ℝ))
  set T_sum : ℝ := ∑ u ∈ roughTriples (clsQ c) N (clsA c), Real.log ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))
  set S_sum : ℝ := ∑ k ∈ residuePrefix (clsQ c) N (clsA c), smallWeight k
  have hU_R : ((ctrVal c (i - clsFirst c) : ℝ) + clsBand c + smallCap) * D +
      2 * (phi : ℝ) * (tripNumHi : ℝ) + 6 * (R : ℝ) * (clsStep c : ℝ) ≤
      3 * (phi : ℝ) * (pairNumLo : ℝ) + 6 * (R : ℝ) * (N : ℝ) + (B : ℝ) := by
    have hU' : ((ctrVal c (i - clsFirst c) * (6 * R * phi) + (2 * phi) * tripNumHi +
        ((clsBand c + smallCap) * (6 * R * phi) + 6 * R * clsStep c) : ℕ) : ℝ) ≤
        (((3 * phi) * pairNumLo + (6 * R * N + B) : ℕ) : ℝ) := by exact_mod_cast hU
    push_cast at hU'; dsimp only [D]; push_cast; linarith
  have hL_R : 3 * (phi : ℝ) * (pairNumHi : ℝ) + 6 * (R : ℝ) * (N : ℝ) +
      6 * (R : ℝ) * (clsStep c : ℝ) + (clsBand c : ℝ) * D ≤
      (ctrVal c (i - clsFirst c) : ℝ) * D + 2 * (phi : ℝ) * (tripNumLo : ℝ) + (B : ℝ) := by
    have hL' : (((3 * phi) * pairNumHi + (6 * R * N + 6 * R * clsStep c + clsBand c * (6 * R * phi)) : ℕ) : ℝ) ≤
        ((ctrVal c (i - clsFirst c) * (6 * R * phi) + (2 * phi) * tripNumLo + B : ℕ) : ℝ) := by exact_mod_cast hL
    push_cast at hL'; dsimp only [D]; push_cast; linarith
  have hD_eq : D = 6 * (R : ℝ) * (phi : ℝ) := by dsimp [D]; push_cast; ring
  have hpsi : psiAP (clsQ c) N (clsA c) = A_sum - P_sum / 2 + T_sum / 3 + S_sum := by unfold psiAP; exact hd
  have hDP : D * (P_sum / 2) = 3 * (phi : ℝ) * ((R : ℝ) * P_sum) := by rw [hD_eq]; ring
  have hDT : D * (T_sum / 3) = 2 * (phi : ℝ) * ((R : ℝ) * T_sum) := by rw [hD_eq]; ring
  have hDN : D * ((N : ℝ) / (phi : ℝ)) = 6 * (R : ℝ) * (N : ℝ) := by rw [hD_eq]; field_simp [hphiR.ne']
  have hDS : D * ((clsStep c : ℝ) / (phi : ℝ)) = 6 * (R : ℝ) * (clsStep c : ℝ) := by rw [hD_eq]; field_simp [hphiR.ne']
  have hA_lo : ((ctrVal c (i - clsFirst c) : ℝ) - clsBand c) * D ≤ D * A_sum := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr'.1 hD0.le
  have hA_hi : D * A_sum ≤ ((ctrVal c (i - clsFirst c) : ℝ) + clsBand c) * D := by rw [mul_comm _ D]; exact mul_le_mul_of_nonneg_left hr'.2 hD0.le
  have hS_lo : 0 ≤ D * S_sum := mul_nonneg hD0.le hs.1
  have hS_hi : D * S_sum ≤ (smallCap : ℝ) * D := by rw [mul_comm _ D]; exact mul_le_mul_of_nonneg_left hs.2 hD0.le
  have hP1 : 3 * (phi : ℝ) * (pairNumLo : ℝ) ≤ D * (P_sum / 2) := by rw [hDP]; exact mul_le_mul_of_nonneg_left hP_lo (by positivity)
  have hP2 : D * (P_sum / 2) ≤ 3 * (phi : ℝ) * (pairNumHi : ℝ) := by rw [hDP]; exact mul_le_mul_of_nonneg_left hP_hi (by positivity)
  have hT1 : 2 * (phi : ℝ) * (tripNumLo : ℝ) ≤ D * (T_sum / 3) := by rw [hDT]; exact mul_le_mul_of_nonneg_left hT_lo (by positivity)
  have hT2 : D * (T_sum / 3) ≤ 2 * (phi : ℝ) * (tripNumHi : ℝ) := by rw [hDT]; exact mul_le_mul_of_nonneg_left hT_hi (by positivity)
  rw [hpsi, hphi, abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hD0
    have h1 : D * (-(4 * √((N - clsStep c : ℕ) : ℝ) - (clsStep c : ℝ) / (phi : ℝ))) =
        -(4 * D * √((N - clsStep c : ℕ) : ℝ)) + 6 * (R : ℝ) * (clsStep c : ℝ) := by rw [mul_neg, mul_sub, hDS]; ring
    have h2 : D * (A_sum - P_sum / 2 + T_sum / 3 + S_sum - (N : ℝ) / (phi : ℝ)) =
        D * A_sum - D * (P_sum / 2) + D * (T_sum / 3) + D * S_sum - 6 * (R : ℝ) * (N : ℝ) := by rw [← hDN]; ring
    rw [h1, h2]; linarith only [hL_R, hB_le, hA_lo, hS_lo, hP2, hT1]
  · apply le_of_mul_le_mul_left _ hD0
    have h1 : D * (4 * √((N - clsStep c : ℕ) : ℝ) - (clsStep c : ℝ) / (phi : ℝ)) =
        4 * D * √((N - clsStep c : ℕ) : ℝ) - 6 * (R : ℝ) * (clsStep c : ℝ) := by rw [mul_sub, hDS]; ring
    have h2 : D * (A_sum - P_sum / 2 + T_sum / 3 + S_sum - (N : ℝ) / (phi : ℝ)) =
        D * A_sum - D * (P_sum / 2) + D * (T_sum / 3) + D * S_sum - 6 * (R : ℝ) * (N : ℝ) := by rw [← hDN]; ring
    rw [h1, h2]; linarith only [hU_R, hB_le, hA_hi, hS_hi, hP1, hT2]

theorem packW64_guard_sub_bit {L : ℕ} {x y : ℕ → ℕ}
    (hx : ∀ j < L, x j < 2 ^ 63) (hy : ∀ j < L, y j < 2 ^ 63)
    (hcheck : ((packW 64 L (fun j => 2 ^ 63 + x j) - packW 64 L y) &&&
      packW 64 L (fun _ => 2 ^ 63)) = packW 64 L (fun _ => 2 ^ 63)) :
    ∀ j < L, y j ≤ x j := by
  have hle : ∀ j < L, y j ≤ 2 ^ 63 + x j := fun j hj => by have := hy j hj; omega
  have hltA : ∀ j < L, 2 ^ 63 + x j < 2 ^ 64 := fun j hj => by have := hx j hj; omega
  rw [packW_sub_lane hltA hle] at hcheck
  intro j hj
  have hbit := congrArg (fun n => n.testBit (64 * j + 63)) hcheck
  rw [Nat.testBit_and] at hbit
  have hltD : ∀ k < L, 2 ^ 63 + x k - y k < 2 ^ 64 := fun k hk => by have := hltA k hk; omega
  have hltG : ∀ k < L, 2 ^ 63 < 2 ^ 64 := fun _ _ => by decide
  have htb : ∀ (f : ℕ → ℕ), (∀ k < L, f k < 2 ^ 64) → (packW 64 L f).testBit (64 * j + 63) = (f j).testBit 63 := fun f hf => by
    rw [← packW_get (w := 64) (L := L) hj hf, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]; simp
  rw [htb _ hltD, htb _ hltG, Nat.testBit_two_pow_self, Bool.and_true] at hbit
  have hdiv : ((2 ^ 63 + x j - y j) / 2 ^ 63) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbit; exact hbit
  by_contra hgt
  have hlt1 : 2 ^ 63 + x j - y j < 2 ^ 63 := by omega
  rw [Nat.div_eq_of_lt hlt1] at hdiv; simp at hdiv

theorem packW64_and_allBits_eq_self {L b : ℕ} {f : ℕ → ℕ}
    (hb : b ≤ 64) (hf : ∀ j < L, f j < 2 ^ 64)
    (hchk : (packW 64 L f &&& packW 64 L (fun _ => 2 ^ b - 1)) = packW 64 L f) :
    ∀ j < L, f j < 2 ^ b := by
  intro j hj; rw [packW_and_allBits (by decide) hb hf] at hchk
  have hlt_a : ∀ k < L, f k &&& (2 ^ b - 1) < 2 ^ 64 := fun k _ => by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  have hg1 := packW_get (w := 64) (L := L) hj hlt_a; have hg2 := packW_get (w := 64) (L := L) hj hf
  rw [hchk] at hg1; have heq : f j &&& (2 ^ b - 1) = f j := hg1.symm.trans hg2
  rw [← heq, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)

theorem packW64_shiftRight_and_mask {L sh b : ℕ} {f : ℕ → ℕ}
    (hsh : sh + b ≤ 64) (hf : ∀ j < L, f j < 2 ^ (b + sh)) :
    ((packW 64 L f >>> sh) &&& packW 64 L (fun _ => 2 ^ b - 1)) =
      packW 64 L (fun j => f j >>> sh) := by
  have hf64 : ∀ j < L, f j < 2 ^ 64 := fun j hj => (hf j hj).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hfsb : ∀ j < L, f j >>> sh < 2 ^ b := fun j hj => by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hf j hj
  have hfs64 : ∀ j < L, f j >>> sh < 2 ^ 64 := fun j hj => (hfsb j hj).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hm64 : ∀ j < L, 2 ^ b - 1 < 2 ^ 64 := fun _ _ =>
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide : 0 < 1)) (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hi : i < 64 * L
  · set j := i / 64; set k := i % 64
    have hj : j < L := Nat.div_lt_of_lt_mul (by omega); have hk : k < 64 := Nat.mod_lt i (by decide)
    have hi_eq : i = 64 * j + k := by have := Nat.div_add_mod i 64; omega
    have htb_m : (packW 64 L (fun _ => 2 ^ b - 1)).testBit i = decide (k < b) := by
      have h1 := congrArg (fun n => n.testBit k) (packW_get (w := 64) (L := L) hj hm64)
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true,
        Nat.testBit_two_pow_sub_one] at h1
      rw [hi_eq]; exact h1
    have htb_r : (packW 64 L (fun m => f m >>> sh)).testBit i = (f j >>> sh).testBit k := by
      have h1 := congrArg (fun n => n.testBit k) (packW_get (w := 64) (L := L) hj hfs64)
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true] at h1
      rw [hi_eq]; exact h1
    rw [htb_m, htb_r]
    by_cases hkb : k < b
    · simp only [hkb, decide_true, Bool.and_true]
      have h1 := congrArg (fun n => n.testBit (sh + k)) (packW_get (w := 64) (L := L) hj hf64)
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
        decide_eq_true (by omega : sh + k < 64), Bool.and_true] at h1
      rw [show sh + i = 64 * j + (sh + k) by omega, h1, Nat.testBit_shiftRight]
    · simp only [hkb, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow ((hfsb j hj).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · have hge : 64 * L ≤ i := by omega
    rw [Nat.testBit_lt_two_pow ((packW_lt hm64).trans_le (Nat.pow_le_pow_right (by decide) hge)),
      Nat.testBit_lt_two_pow ((packW_lt hfs64).trans_le (Nat.pow_le_pow_right (by decide) hge)), Bool.and_false]

theorem packW64_mul_const {L c : ℕ} {f : ℕ → ℕ} :
    packW 64 L f * c = packW 64 L (fun j => f j * c) := by
  unfold packW; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring

theorem packW64_const_mul_ones {L c : ℕ} :
    c * packW 64 L (fun _ => 1) = packW 64 L (fun _ => c) := by
  rw [Nat.mul_comm, packW64_mul_const]; simp


theorem packW32_topMask_zero {phi d_phi D b : ℕ} {f : ℕ → ℕ → ℕ}
    (hphi0 : 0 < phi) (hphi : phi ≤ 2 ^ d_phi) (hb : b ≤ 32)
    (hf : ∀ t < 2 ^ D, ∀ j < phi, f t j < 2 ^ 32)
    (hzero : (packW (64 * phi) (2 ^ D) (fun t => packW 32 phi (f t)) &&&
      repK D (repK d_phi (2 ^ 32 - 2 ^ b) 32 &&& allBits (32 * phi)) (64 * phi)) = 0) :
    ∀ t < 2 ^ D, ∀ j < phi, f t j < 2 ^ b := by
  set S := 64 * phi
  have hinner_m : repK d_phi (2 ^ 32 - 2 ^ b) 32 &&& allBits (32 * phi) = packW 32 phi (fun _ => 2 ^ 32 - 2 ^ b) := by
    have hlt32 : 2 ^ 32 - 2 ^ b < 2 ^ 32 := Nat.sub_lt (by decide) (by positivity)
    have hpk := repK_and_allBits_eq_packW (d := d_phi) (v := 2 ^ 32 - 2 ^ b) (w := 32) (by decide) le_rfl hlt32
    have hsp := packW_split (w := 32) (A := phi) (B := 2 ^ d_phi - phi) (f := fun _ => 2 ^ 32 - 2 ^ b) (fun _ _ => hlt32)
    rw [show phi + (2 ^ d_phi - phi) = 2 ^ d_phi by omega] at hsp
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, allBits_eq, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 32 * phi
    · simp only [decide_eq_true hi, Bool.and_true]
      have h1 : (repK d_phi (2 ^ 32 - 2 ^ b) 32).testBit i = (packW 32 (2 ^ d_phi) (fun _ => 2 ^ 32 - 2 ^ b)).testBit i := by
        rw [← hpk, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
          decide_eq_true (lt_of_lt_of_le hi (Nat.mul_le_mul_left 32 hphi)), Bool.and_true]
      rw [h1, ← hsp.1, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
    · simp only [decide_eq_false hi, Bool.and_false]
      exact (Nat.testBit_lt_two_pow ((packW_lt (fun _ _ => hlt32)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  have houter_m : repK D (packW 32 phi (fun _ => 2 ^ 32 - 2 ^ b)) S =
      packW S (2 ^ D) (fun _ => packW 32 phi (fun _ => 2 ^ 32 - 2 ^ b)) :=
    repK_eq_packW (by dsimp [S]; omega) ((packW_lt (fun _ _ => Nat.sub_lt (by decide) (by positivity))).trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp [S]; omega)))
  rw [hinner_m, houter_m] at hzero
  intro t ht j hj
  have h1 : ∀ k < 2 ^ D, packW 32 phi (f k) < 2 ^ S := fun k hk =>
    (packW_lt (hf k hk)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [S]; omega))
  have h2 : ∀ k < 2 ^ D, packW 32 phi (fun _ => 2 ^ 32 - 2 ^ b) < 2 ^ S := fun _ _ =>
    (packW_lt (fun _ _ => Nat.sub_lt (by decide) (by positivity))).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [S]; omega))
  have hhi0 : ∀ i, b ≤ i → (f t j).testBit i = false := by
    intro i hi
    by_cases hi32 : i < 32
    · have hbit := congrArg (fun n => n.testBit (S * t + (32 * j + i))) hzero
      rw [Nat.testBit_and, Nat.zero_testBit] at hbit
      have hj_lt : 32 * j + i < S := by dsimp [S]; omega
      have htb_lhs : (packW S (2 ^ D) (fun k => packW 32 phi (f k))).testBit (S * t + (32 * j + i)) = (f t j).testBit i := by
        symm
        rw [← packW_get (w := 32) (L := phi) hj (hf t ht),
          ← packW_get (w := S) (L := 2 ^ D) ht h1,
          Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hi32, Bool.and_true,
          Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hj_lt, Bool.and_true]
      have htb_rhs : (packW S (2 ^ D) (fun _ => packW 32 phi (fun _ => 2 ^ 32 - 2 ^ b))).testBit (S * t + (32 * j + i)) = true := by
        have hmask_tb : (2 ^ 32 - 2 ^ b).testBit i = true := by
          have hsub : 2 ^ 32 - 2 ^ b = (2 ^ (32 - b) - 1) * 2 ^ b := by
            rw [Nat.sub_mul, Nat.one_mul, ← pow_add, Nat.sub_add_cancel hb]
          rw [hsub, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_true hi, Bool.true_and,
            Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
        have h1p := packW_get (w := S) (L := 2 ^ D) ht h2
        have h2p := packW_get (w := 32) (L := phi) hj (fun _ _ => Nat.sub_lt (by decide) (by positivity) : ∀ k < phi, 2 ^ 32 - 2 ^ b < 2 ^ 32)
        rw [← hmask_tb]; conv_rhs => rw [← h2p, ← h1p]
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hi32, Bool.and_true,
          Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hj_lt, Bool.and_true]
      rw [htb_lhs, htb_rhs, Bool.and_true] at hbit; exact hbit
    · exact Nat.testBit_lt_two_pow ((hf t ht j hj).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hmod_eq : f t j = f t j % 2 ^ b := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hib : i < b
    · simp [hib]
    · simp [hib, hhi0 i (by omega)]
  rw [hmod_eq]; exact Nat.mod_lt _ (by positivity)


theorem repK_and_allBits64_eq {phi d_phi v : ℕ} (hphi : phi ≤ 2 ^ d_phi) (hv : v < 2 ^ 64) :
    repK d_phi v 64 &&& allBits (64 * phi) = packW 64 phi (fun _ => v) := by
  have hpk := repK_and_allBits_eq_packW (d := d_phi) (v := v) (w := 64) (by decide) le_rfl hv
  have hsp := packW_split (w := 64) (A := phi) (B := 2 ^ d_phi - phi) (f := fun _ => v) (fun _ _ => hv)
  rw [show phi + (2 ^ d_phi - phi) = 2 ^ d_phi by omega] at hsp
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, allBits_eq, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 64 * phi
  · simp only [decide_eq_true hi, Bool.and_true]
    have h1 : (repK d_phi v 64).testBit i = (packW 64 (2 ^ d_phi) (fun _ => v)).testBit i := by
      rw [← hpk, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
        decide_eq_true (lt_of_lt_of_le hi (Nat.mul_le_mul_left 64 hphi)), Bool.and_true]
    rw [h1, ← hsp.1, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true]
  · simp only [decide_eq_false hi, Bool.and_false]
    exact (Nat.testBit_lt_two_pow ((packW_lt (fun _ _ => hv)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm


theorem eval_cL_ok' {K16_lo bSum nBinsP : ℕ} (hbSum : 1 ≤ bSum) :
    let cL_raw := if K16_lo < 33 then 0 else (K16_lo - 33) >>> 4
    let cL := if cL_raw < bSum then 0 else min (cL_raw - bSum + 1) nBinsP
    cL = 0 ∨ 16 * (bSum + (cL - 1)) + 33 ≤ K16_lo := by
  intro cL_raw cL
  by_cases h0 : cL = 0
  · left; exact h0
  · right
    have hc1 : ¬ (cL_raw < bSum) := fun h => h0 (by dsimp [cL]; rw [if_pos h])
    have hc2 : ¬ (K16_lo < 33) := fun h => by
      have : cL_raw = 0 := by dsimp [cL_raw]; rw [if_pos h]
      omega
    have hcr : cL_raw = (K16_lo - 33) / 16 := by dsimp [cL_raw]; rw [if_neg hc2, Nat.shiftRight_eq_div_pow]
    have hcl_le : cL ≤ cL_raw - bSum + 1 := by dsimp [cL]; rw [if_neg hc1]; exact Nat.min_le_left _ _
    have hdiv := Nat.div_mul_le_self (K16_lo - 33) 16
    omega

theorem eval_cTL_ok {K16_lo b3 nBinsT : ℕ} (hb3 : 1 ≤ b3) :
    let cTL_raw := if K16_lo < 49 then 0 else (K16_lo - 49) >>> 4
    let cTL := if cTL_raw < b3 then 0 else min (cTL_raw - b3 + 1) nBinsT
    cTL = 0 ∨ 16 * (b3 + (cTL - 1)) + 49 ≤ K16_lo := by
  intro cTL_raw cTL
  by_cases h0 : cTL = 0
  · left; exact h0
  · right
    have hc1 : ¬ (cTL_raw < b3) := fun h => h0 (by dsimp [cTL]; rw [if_pos h])
    have hc2 : ¬ (K16_lo < 49) := fun h => by
      have : cTL_raw = 0 := by dsimp [cTL_raw]; rw [if_pos h]
      omega
    have hcr : cTL_raw = (K16_lo - 49) / 16 := by dsimp [cTL_raw]; rw [if_neg hc2, Nat.shiftRight_eq_div_pow]
    have hcl_le : cTL ≤ cTL_raw - b3 + 1 := by dsimp [cTL]; rw [if_neg hc1]; exact Nat.min_le_left _ _
    have hdiv := Nat.div_mul_le_self (K16_lo - 49) 16
    omega

theorem ite_natBlt {α : Sort*} (a b : ℕ) (x y : α) :
    (if Nat.blt a b = true then x else y) = (if a < b then x else y) := by
  simp only [Nat.blt_eq]

theorem chunkPairsM_mono_N {M q N1 N2 a : ℕ} {U : Finset ℕ} (hN : N1 ≤ N2) :
    chunkPairsM M q N1 a U ⊆ chunkPairsM M q N2 a U := by
  intro p hp; obtain ⟨hm1, hm2, h1, h2, h3, h4⟩ := mem_chunkPairsM.mp hp
  exact mem_chunkPairsM.mpr ⟨hm1, hm2, h1, h2, h3.trans hN, h4⟩

theorem chunkPairsM_log_nonneg {M q N a : ℕ} {U : Finset ℕ} {p : ℕ × ℕ}
    (hp : p ∈ chunkPairsM M q N a U) : 0 ≤ Real.log ((p.1 : ℝ) * (p.2 : ℝ)) := by
  obtain ⟨_, _, h1, h2, _, _⟩ := mem_chunkPairsM.mp hp
  have := rough_ge_563 h1; have := rough_ge_563 h2
  have h12 : 1 ≤ p.1 * p.2 := by nlinarith
  exact Real.log_nonneg (by exact_mod_cast h12)

structure RcmPrimeParams where
  dLane : ℕ
  kMain : ℕ
  remCnt : ℕ
  nRep : ℕ

noncomputable def rcmU2 (R bStart nTiles : ℕ) : Finset ℕ :=
  ((Finset.Ico splitSlot (57 * blockLen)).image (val6 0)).filter
    fun u => bStart ≤ logBin R u ∧ logBin R u < bStart + 512 * nTiles


theorem fastLog_bounds {p : ℕ} (hp1 : 1 ≤ p) :
    ((fastLog p).1 : ℝ) ≤ (logScale : ℝ) * Real.log (p : ℝ) ∧
    (logScale : ℝ) * Real.log (p : ℝ) ≤ ((fastLog p).2 : ℝ) := by
  have hs := scaledLogSound hp1; rwa [← fastLog_eq tableOK] at hs

theorem forceNat_congr_eq {α : Type _} {v w : ℕ} {f : ℕ → α} (h : v = w) : forceNat v f = f w := by
  subst h; exact forceNat_eq v f

theorem splitSlot_lt_of_le_splitMax {s : ℕ} (h : val6 0 s ≤ splitMax) : s < splitSlot := by
  by_contra hge
  have h1 := splitSlot_spec.2
  have h2 : val6 0 splitSlot ≤ val6 0 s := by unfold val6; omega
  omega

theorem splitSlot_le_of_gt_splitMax {s : ℕ} (h : splitMax < val6 0 s) : splitSlot ≤ s := by
  by_contra hlt
  have h1 := splitSlot_spec.1
  have h2 : val6 0 s ≤ val6 0 (splitSlot - 1) := by unfold val6; omega
  omega

theorem slot_lt_57_of_le_pairMax {s : ℕ} (h : val6 0 s ≤ pairMax) : s < 57 * blockLen := by
  have hpm : pairMax < val6 0 (57 * blockLen) := by unfold pairMax val6 blockLen; decide
  by_contra hge
  have h2 : val6 0 (57 * blockLen) ≤ val6 0 s := by unfold val6; omega
  omega

theorem filter_ico_splitSlot_eq_range (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ u, P u → cutoff < u.minFac) :
    ((Finset.Ico 0 splitSlot).image (val6 0)).filter P = (Finset.range (splitMax + 1)).filter P := by
  ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨⟨s, ⟨_, hs⟩, rfl⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le (le_trans (by unfold val6; omega : val6 0 s ≤ val6 0 (splitSlot - 1)) splitSlot_spec.1), hp⟩
  · rintro ⟨hu, hp⟩; obtain ⟨s, rfl⟩ := rough_is_val6 (hP u hp)
    exact ⟨⟨s, ⟨Nat.zero_le s, splitSlot_lt_of_le_splitMax (Nat.lt_succ_iff.mp hu)⟩, rfl⟩, hp⟩


theorem logBin_le_fastLog2_shr {rl M u : ℕ} (hrl18 : rl ≤ 18) (h1 : 1 ≤ u) (huM : u ≤ M) :
    logBin (2 ^ rl) u ≤ (fastLog M).2 >>> (48 - rl) := by
  have hfl := (fastLog_bounds (le_trans h1 huM)).2
  have hls : (logScale : ℝ) = ((2 ^ rl : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
    unfold logScale; push_cast; rw [← pow_add, show rl + (48 - rl) = 48 by omega]; norm_num
  have h2p : (0 : ℝ) < ((2 ^ (48 - rl) : ℕ) : ℝ) := by positivity
  have hlog : Real.log (u : ℝ) ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast huM)
  have hlt1 : ((fastLog M).2 : ℝ) < ((((fastLog M).2 >>> (48 - rl)) + 1 : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast nat_lt_succ_div_mul (fastLog M).2 (2 ^ (48 - rl)) (by positivity)
  have hlt2 : ((2 ^ rl : ℕ) : ℝ) * Real.log (u : ℝ) < ((((fastLog M).2 >>> (48 - rl)) + 1 : ℕ) : ℝ) := by
    have hmul : ((2 ^ rl : ℕ) : ℝ) * Real.log (u : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) ≤
        ((2 ^ rl : ℕ) : ℝ) * Real.log (M : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) h2p.le
    have hfl' : ((2 ^ rl : ℕ) : ℝ) * Real.log (M : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) ≤ ((fastLog M).2 : ℝ) := by
      have : ((2 ^ rl : ℕ) : ℝ) * Real.log (M : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) = (logScale : ℝ) * Real.log (M : ℝ) := by
        rw [hls]; ring
      linarith
    exact lt_of_mul_lt_mul_right (by linarith) h2p.le
  have hnn : 0 ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (u : ℝ) := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast h1))
  have hltN : logBin (2 ^ rl) u < (fastLog M).2 >>> (48 - rl) + 1 := by
    unfold logBin; exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hnn) hlt2)
  omega

theorem fastLog1_shr_le_logBin {rl M u : ℕ} (hrl18 : rl ≤ 18) (hM1 : 1 ≤ M) (hMu : M ≤ u) :
    (fastLog M).1 >>> (48 - rl) ≤ logBin (2 ^ rl) u := by
  have hfl := (fastLog_bounds hM1).1
  have hls : (logScale : ℝ) = ((2 ^ rl : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
    unfold logScale; push_cast; rw [← pow_add, show rl + (48 - rl) = 48 by omega]; norm_num
  have h2p : (0 : ℝ) < ((2 ^ (48 - rl) : ℕ) : ℝ) := by positivity
  have hlog : Real.log (M : ℝ) ≤ Real.log (u : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) (by exact_mod_cast hMu)
  have h1 : (((fastLog M).1 >>> (48 - rl) : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) ≤ ((fastLog M).1 : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast Nat.div_mul_le_self (fastLog M).1 (2 ^ (48 - rl))
  have h2 : (((fastLog M).1 >>> (48 - rl) : ℕ) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (u : ℝ) := by
    have h3 : ((fastLog M).1 : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (M : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
      have : ((2 ^ rl : ℕ) : ℝ) * Real.log (M : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) = (logScale : ℝ) * Real.log (M : ℝ) := by
        rw [hls]; ring
      linarith
    have h4 : ((2 ^ rl : ℕ) : ℝ) * Real.log (M : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) ≤
        ((2 ^ rl : ℕ) : ℝ) * Real.log (u : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) h2p.le
    exact le_of_mul_le_mul_right (by linarith) h2p
  unfold logBin; exact Nat.le_floor h2

theorem logBin_hlo_bounds {rl b0 nTilesLo : ℕ} (hrl18 : rl ≤ 18)
    (hlo : b0 ≤ (fastLog 563).1 >>> (48 - rl))
    (hhi : (fastLog splitMax).1 >>> (48 - rl) + 1 - b0 < 512 * nTilesLo)
    {u : ℕ} (hu : u ∈ Finset.range (splitMax + 1)) (hr : cutoff < u.minFac) :
    b0 ≤ logBin (2 ^ rl) u ∧ logBin (2 ^ rl) u < b0 + 512 * nTilesLo := by
  have hu563 : 563 ≤ u := rough_ge_563 hr
  have husp : u ≤ splitMax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hlb_lo : b0 ≤ logBin (2 ^ rl) u := le_trans hlo (fastLog1_shr_le_logBin hrl18 (by decide) hu563)
  have hfl_sp := fastLog_gap (p := splitMax) (by unfold splitMax; decide) (by unfold splitMax upper; decide)
  have hls : (logScale : ℝ) = ((2 ^ rl : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
    unfold logScale; push_cast; rw [← pow_add, show rl + (48 - rl) = 48 by omega]; norm_num
  have h2p : (0 : ℝ) < ((2 ^ (48 - rl) : ℕ) : ℝ) := by positivity
  have hlog_le : Real.log (u : ℝ) ≤ Real.log (splitMax : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast husp)
  have h1 : ((fastLog splitMax).1 : ℝ) < ((((fastLog splitMax).1 >>> (48 - rl)) + 1 : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast nat_lt_succ_div_mul (fastLog splitMax).1 (2 ^ (48 - rl)) (by positivity)
  have h2 : ((2 ^ rl : ℕ) : ℝ) * Real.log (u : ℝ) < ((((fastLog splitMax).1 >>> (48 - rl)) + 2 : ℕ) : ℝ) := by
    have h3 : ((2 ^ rl : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) * Real.log (splitMax : ℝ) ≤ ((fastLog splitMax).1 : ℝ) + 4195000 := by
      rw [← hls]; exact hfl_sp.2
    have h4 : (4195000 : ℝ) ≤ ((2 ^ (48 - rl) : ℕ) : ℝ) := by
      have : 4195000 ≤ 2 ^ (48 - rl) := le_trans (by decide : 4195000 ≤ 2 ^ 30) (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast this
    have h5 : ((2 ^ rl : ℕ) : ℝ) * Real.log (u : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) ≤
        ((2 ^ rl : ℕ) : ℝ) * Real.log (splitMax : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity)) h2p.le
    have h6 : ((((fastLog splitMax).1 >>> (48 - rl)) + 2 : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) =
        ((((fastLog splitMax).1 >>> (48 - rl)) + 1 : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) + ((2 ^ (48 - rl) : ℕ) : ℝ) := by push_cast; ring
    exact lt_of_mul_lt_mul_right (by linarith) h2p.le
  have hnn : 0 ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (u : ℝ) := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ u by omega)))
  have hlt : logBin (2 ^ rl) u < (fastLog splitMax).1 >>> (48 - rl) + 2 := by unfold logBin; exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hnn) h2)
  omega

theorem rcm_init_bounds {rl bStart : ℕ} (hrl18 : rl ≤ 18) (hb0 : 0 < bStart) (hb32 : bStart < 2 ^ 32)
    (hp0_hi : (powLHFast (stepPair rl).1 (stepPair rl).2 bStart).2 <
      ((powLHFast (stepPair rl).1 (stepPair rl).2 bStart).1 >>> 128 + 1) <<< 128) :
    let sp := stepPair rl; let p0 := powLHFast sp.1 sp.2 bStart
    let e0 := p0.1 >>> 128 + 1; let cL0 := mulLo128 p0.1 sp.1; let cH0 := mulHi128 p0.2 sp.2
    ((e0 - 1 : ℕ) : ℝ) < Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
    Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (e0 : ℝ) ∧
    (cL0 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) ∧
    Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH0 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
  intro sp p0 e0 cL0 cH0
  have hsp_b := stepPair_bounds hrl18
  have hp0_b := powLHFast_bounds hb0 hb32 hsp_b.1 hsp_b.2
  rw [show (bStart : ℝ) * (1 / ((2 ^ rl : ℕ) : ℝ)) = (bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ) by ring] at hp0_b
  have he0_a : ((e0 - 1 : ℕ) : ℝ) < Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)) := by
    have hle : ((p0.1 >>> 128 : ℕ) : ℝ) ≤ (p0.1 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
      rw [Nat.shiftRight_eq_div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ 128 : ℕ) : ℝ))]
      exact_mod_cast Nat.div_mul_le_self p0.1 (2 ^ 128)
    rw [show e0 - 1 = p0.1 >>> 128 from Nat.add_sub_cancel _ 1]; exact lt_of_le_of_lt hle hp0_b.1
  have he0_b : Real.exp ((bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (e0 : ℝ) := by
    have hlt : (p0.2 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < (e0 : ℝ) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((2 ^ 128 : ℕ) : ℝ))]
      exact_mod_cast (show p0.2 < e0 * 2 ^ 128 by simpa [Nat.shiftLeft_eq] using hp0_hi)
    exact lt_trans hp0_b.2 hlt
  have hexp1 : (bStart : ℝ) / ((2 ^ rl : ℕ) : ℝ) + 1 / ((2 ^ rl : ℕ) : ℝ) =
      ((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ) := by rw [← add_div]; push_cast; ring
  have hcL0_b : (cL0 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) < Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) := by
    have := mulLo128_lt hp0_b.1.le hsp_b.1.le (Or.inl hp0_b.1); rwa [hexp1] at this
  have hcH0_b : Real.exp (((bStart + 1 : ℕ) : ℝ) / ((2 ^ rl : ℕ) : ℝ)) < (cH0 : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
    have := mulHi128_gt hp0_b.2.le hsp_b.2.le (Or.inl hp0_b.2); rwa [hexp1] at this
  exact ⟨he0_a, he0_b, hcL0_b, hcH0_b⟩


theorem packW_add_shift_trunc {S nBins sh : ℕ} {f g : ℕ → ℕ}
    (hfg : ∀ t < nBins, f t + (if sh ≤ t then g (t - sh) else 0) < 2 ^ S) :
    (packW S nBins f + (packW S nBins g <<< (sh * S))) &&& allBitsRaw (nBins * S) =
      packW S nBins (fun t => f t + if sh ≤ t then g (t - sh) else 0) := by
  rw [allBitsRaw_eq, allBits_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  have hsplit : packW S nBins g * 2 ^ (sh * S) =
      (∑ t ∈ Finset.range nBins, (if sh ≤ t then g (t - sh) else 0) * (2 ^ S) ^ t) +
      (∑ t ∈ Finset.Ico (nBins - sh) nBins, g t * (2 ^ S) ^ (t + sh - nBins)) * 2 ^ (nBins * S) := by
    unfold packW
    rw [← Finset.sum_range_add_sum_Ico (fun t => g t * (2 ^ S) ^ t) (Nat.sub_le nBins sh), Nat.add_mul]
    congr 1
    · rw [Finset.sum_mul, show (∑ t ∈ Finset.range nBins, (if sh ≤ t then g (t - sh) else 0) * (2 ^ S) ^ t) =
          ∑ t ∈ Finset.Ico sh nBins, g (t - sh) * (2 ^ S) ^ t by
        simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun t ht => rfl)
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
      refine Finset.sum_bij (fun t _ => t + sh) ?_ ?_ ?_ ?_
      · intro t ht; have := Finset.mem_range.mp ht; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro t1 _ t2 _ h; omega
      · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk; exact ⟨k - sh, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t _; rw [Nat.add_sub_cancel, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, show S * t + sh * S = S * (t + sh) by ring]
    · rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun t ht => ?_
      have h1 := (Finset.mem_Ico.mp ht).1
      rw [mul_assoc, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 2
      have hle : nBins ≤ t + sh := by omega
      have : S * (t + sh - nBins) + nBins * S = S * ((t + sh - nBins) + nBins) := by ring
      rw [this, Nat.sub_add_cancel hle]; ring
  have hsum : packW S nBins f + packW S nBins g * 2 ^ (sh * S) =
      packW S nBins (fun t => f t + if sh ≤ t then g (t - sh) else 0) +
      (∑ t ∈ Finset.Ico (nBins - sh) nBins, g t * (2 ^ S) ^ (t + sh - nBins)) * 2 ^ (nBins * S) := by
    rw [hsplit, ← Nat.add_assoc]; congr 1; unfold packW; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hsum, Nat.add_mul_mod_self_right]
  have hlt : packW S nBins (fun t => f t + if sh ≤ t then g (t - sh) else 0) < 2 ^ (nBins * S) := by
    have h1 := packW_lt (w := S) (L := nBins) (f := fun t => f t + if sh ≤ t then g (t - sh) else 0) hfg
    rwa [Nat.mul_comm] at h1
  exact Nat.mod_eq_of_lt hlt

theorem two_mul_packW {phi nBins : ℕ} {f : ℕ → ℕ → ℕ} :
    2 * packW (64 * phi) nBins (fun t => packW 32 phi (f t)) =
      packW (64 * phi) nBins (fun t => packW 32 phi (fun j => 2 * f t j)) := by
  unfold packW; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring


theorem sum_shift_split {c sh : ℕ} {f : ℕ → ℕ} :
    (∑ t ∈ Finset.range c, if sh ≤ t then 2 * f (t - sh) else 0) = 2 * ∑ t ∈ Finset.range (c - sh), f t ∧
    (∑ t ∈ Finset.range c, t * (if sh ≤ t then 2 * f (t - sh) else 0)) =
      2 * ((∑ t ∈ Finset.range (c - sh), t * f t) + sh * ∑ t ∈ Finset.range (c - sh), f t) := by
  constructor
  · rw [Finset.mul_sum, show (∑ t ∈ Finset.range c, if sh ≤ t then 2 * f (t - sh) else 0) =
        ∑ t ∈ Finset.Ico sh c, 2 * f (t - sh) by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun t ht => by simp [(Finset.mem_Ico.mp ht).1])
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
    refine Finset.sum_bij (fun t _ => t - sh) ?_ ?_ ?_ ?_
    · intro t ht; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht; exact Finset.mem_range.mpr (by omega)
    · intro t1 h1 t2 h2 he; have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; omega
    · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + sh, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t _; rfl
  · rw [show (∑ t ∈ Finset.range c, t * (if sh ≤ t then 2 * f (t - sh) else 0)) =
        ∑ t ∈ Finset.Ico sh c, 2 * (t * f (t - sh)) by
      have : ∀ t, t * (if sh ≤ t then 2 * f (t - sh) else 0) = if sh ≤ t then 2 * (t * f (t - sh)) else 0 := fun t => by split_ifs <;> ring
      simp_rw [this]; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun t ht => by simp [(Finset.mem_Ico.mp ht).1])
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => t - sh) ?_ ?_ ?_ ?_
    · intro t ht; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht; exact Finset.mem_range.mpr (by omega)
    · intro t1 h1 t2 h2 he; have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; omega
    · intro k hk; have := Finset.mem_range.mp hk; exact ⟨k + sh, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; have hts : (t - sh) + sh = t := Nat.sub_add_cancel (Finset.mem_Ico.mp ht).1
      calc 2 * (t * f (t - sh)) = 2 * (((t - sh) + sh) * f (t - sh)) := by rw [hts]
        _ = 2 * ((t - sh) * f (t - sh) + sh * f (t - sh)) := by ring

theorem pair_valid_lt_lNhi {rl N lN_hi u v : ℕ} {S1 S2 : Finset ℕ} {b1 b2 : ℕ → ℕ}
    (hrl18 : rl ≤ 18) (hu : u ∈ S1) (hv : v ∈ S2) (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (huv : u * v ≤ N)
    (hV1 : ValidBinFn64 (2 ^ rl) S1 b1) (hV2 : ValidBinFn (2 ^ rl) S2 b2)
    (hlog : (logScale : ℝ) * Real.log (N : ℝ) ≤ (lN_hi : ℝ)) :
    b1 u + b2 v ≤ lN_hi >>> (48 - rl) := by
  have hls : (logScale : ℝ) = ((2 ^ rl : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
    unfold logScale; push_cast; rw [← pow_add, show rl + (48 - rl) = 48 by omega]; norm_num
  have h2p : (0 : ℝ) < ((2 ^ (48 - rl) : ℕ) : ℝ) := by positivity
  have hru : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hrv : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hlt1 : (lN_hi : ℝ) < (((lN_hi >>> (48 - rl)) + 1 : ℕ) : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast nat_lt_succ_div_mul lN_hi (2 ^ (48 - rl)) (by positivity)
  have hsum_le : ((b1 u + b2 v : ℕ) : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (N : ℝ) := by
    rw [Nat.cast_add]
    calc (b1 u : ℝ) + (b2 v : ℝ) ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (u : ℝ) + ((2 ^ rl : ℕ) : ℝ) * Real.log (v : ℝ) :=
          by exact add_le_add (hV1 u hu).1 (hV2 v hv).1
      _ = ((2 ^ rl : ℕ) : ℝ) * Real.log ((u : ℝ) * (v : ℝ)) := by rw [Real.log_mul hru.ne' hrv.ne', mul_add]
      _ ≤ ((2 ^ rl : ℕ) : ℝ) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hru hrv) (by exact_mod_cast huv)) (by positivity)
  have hlt2 : ((2 ^ rl : ℕ) : ℝ) * Real.log (N : ℝ) < (((lN_hi >>> (48 - rl)) + 1 : ℕ) : ℝ) := by
    have h1 : ((2 ^ rl : ℕ) : ℝ) * Real.log (N : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) ≤ (lN_hi : ℝ) := by
      have : ((2 ^ rl : ℕ) : ℝ) * Real.log (N : ℝ) * ((2 ^ (48 - rl) : ℕ) : ℝ) = (logScale : ℝ) * Real.log (N : ℝ) := by rw [hls]; ring
      linarith
    exact lt_of_mul_lt_mul_right (by linarith) h2p.le
  have hltN : b1 u + b2 v < lN_hi >>> (48 - rl) + 1 := by exact_mod_cast (lt_of_le_of_lt hsum_le hlt2)
  omega



theorem packW64_guard_sub_bit_canon {G : GrpDesc} (hG : GrpOK G) {x y : ℕ → ℕ}
    (hx : ∀ k < grpM G, x k < 2 ^ 63) (hy : ∀ k < grpM G, y k < 2 ^ 63)
    (hcheck : ((packW 64 (grpM G) (fun k => 2 ^ 63 + x k) - packW 64 (grpM G) y) &&&
      packW 64 (grpM G) (fun k => if grpIsCanon G k then 2 ^ 63 else 0)) =
      packW 64 (grpM G) (fun k => if grpIsCanon G k then 2 ^ 63 else 0)) :
    ∀ j < G.phi, y (grpKIdx G j) ≤ x (grpKIdx G j) := by
  set M := grpM G
  have hle : ∀ k < M, y k ≤ 2 ^ 63 + x k := fun k hk => by have := hy k hk; omega
  have hltA : ∀ k < M, 2 ^ 63 + x k < 2 ^ 64 := fun k hk => by have := hx k hk; omega
  rw [packW_sub_lane hltA hle] at hcheck
  intro j hj
  set k := grpKIdx G j
  have hk : k < M := grpKIdx_lt hG hj
  have hcan : grpIsCanon G k = true := grpIsCanon_grpKIdx hG hj
  have hbit := congrArg (fun n => n.testBit (64 * k + 63)) hcheck
  rw [Nat.testBit_and] at hbit
  have hltD : ∀ m < M, 2 ^ 63 + x m - y m < 2 ^ 64 := fun m hm => by have := hltA m hm; omega
  have hltG : ∀ m < M, (if grpIsCanon G m then 2 ^ 63 else 0) < 2 ^ 64 := fun _ _ => by split_ifs <;> decide
  have htb : ∀ (f : ℕ → ℕ), (∀ m < M, f m < 2 ^ 64) → (packW 64 M f).testBit (64 * k + 63) = (f k).testBit 63 := fun f hf => by
    rw [← packW_get (w := 64) (L := M) hk hf, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]; simp
  rw [htb _ hltD, htb _ hltG, if_pos hcan, Nat.testBit_two_pow_self, Bool.and_true] at hbit
  have hdiv : ((2 ^ 63 + x k - y k) / 2 ^ 63) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbit; exact hbit
  by_contra hgt
  have hlt1 : 2 ^ 63 + x k - y k < 2 ^ 63 := by omega
  rw [Nat.div_eq_of_lt hlt1] at hdiv; simp at hdiv

theorem psiAP_mono (q a : ℕ) {m n : ℕ} (h : m ≤ n) : psiAP q m a ≤ psiAP q n a := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk; obtain ⟨hk1, hk2⟩ := mem_residuePrefix.mp hk; exact mem_residuePrefix.mpr ⟨hk1.trans h, hk2⟩
  · intro k _ _; exact ArithmeticFunction.vonMangoldt_nonneg

private theorem cls_knot_bounds_check :
    natEvery (fun c =>
      Nat.ble (clsStep c * clsFirst c) (10 ^ 10) &&
      Nat.blt (10 ^ 11) (clsStep c * clsLast c) &&
      Nat.blt 0 (clsStep c) &&
      Nat.blt 0 (clsPhi c) &&
      Nat.blt (clsA c) (clsQ c) &&
      Nat.beq (Nat.gcd (clsA c) (clsQ c)) 1) 924 0 = true := by
  decide +kernel

theorem cls_knot_bounds (c : ℕ) (hc : c < 924) :
    clsStep c * clsFirst c ≤ 10 ^ 10 ∧
    10 ^ 11 < clsStep c * clsLast c ∧
    0 < clsStep c ∧
    0 < clsPhi c := by
  have h := natEvery_cover _ 924 0 cls_knot_bounds_check c (Nat.zero_le _) hc
  dsimp only at h; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

theorem clsA_bounds {c : ℕ} (hc : c < 924) : clsA c < clsQ c ∧ (clsA c).Coprime (clsQ c) := by
  have h := natEvery_cover _ 924 0 cls_knot_bounds_check c (Nat.zero_le _) hc
  dsimp only at h; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  exact ⟨h.1.2, h.2⟩

theorem between_knots {c : ℕ} (hc : c < 924)
    (hk : ∀ i, clsFirst c ≤ i → i ≤ clsLast c →
      |psiAP (clsQ c) (clsStep c * i) (clsA c) - ((clsStep c * i : ℕ) : ℝ) / (clsPhi c : ℝ)| ≤
        4 * √((clsStep c * i - clsStep c : ℕ) : ℝ) - (clsStep c : ℝ) / (clsPhi c : ℝ))
    {n : ℕ} (hlo : 10 ^ 10 ≤ n) (hhi : n ≤ 10 ^ 11) :
    |psiAP (clsQ c) n (clsA c) - (n : ℝ) / (clsPhi c : ℝ)| ≤ 4 * √(n : ℝ) := by
  obtain ⟨hF_le, hL_gt, hstep0, hphi0⟩ := cls_knot_bounds c hc
  have hphiR : (0 : ℝ) < (clsPhi c : ℝ) := by exact_mod_cast hphi0
  set step := clsStep c; set i := n / step
  have hbounds : clsFirst c ≤ i ∧ i + 1 ≤ clsLast c ∧ step * i ≤ n ∧ n ≤ step * (i + 1) := by
    have hdm : step * i + n % step = n := Nat.div_add_mod n step
    have hml : n % step < step := Nat.mod_lt n hstep0
    have h1 : clsFirst c ≤ i := (Nat.le_div_iff_mul_le hstep0).mpr (by rw [Nat.mul_comm]; exact hF_le.trans hlo)
    have h2 : i + 1 ≤ clsLast c := by
      by_contra hgt; have hge : clsLast c ≤ i := by omega
      have h3 : step * clsLast c ≤ step * i := Nat.mul_le_mul_left step hge
      have h4 : step * i ≤ n := Nat.mul_div_le n step; omega
    exact ⟨h1, h2, Nat.mul_div_le n step, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
  have bL := abs_le.mp (hk i hbounds.1 (by omega))
  have bR := abs_le.mp (hk (i + 1) (by omega) hbounds.2.1)
  have mL := psiAP_mono (clsQ c) (clsA c) hbounds.2.2.1
  have mR := psiAP_mono (clsQ c) (clsA c) hbounds.2.2.2
  have hsqL : √((step * i - step : ℕ) : ℝ) ≤ √(n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show step * i - step ≤ n by omega))
  have hsqR : √((step * (i + 1) - step : ℕ) : ℝ) ≤ √(n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show step * (i + 1) - step ≤ n by rw [Nat.mul_add, Nat.mul_one]; omega))
  have e1 : (n : ℝ) / (clsPhi c : ℝ) - ((step * i : ℕ) : ℝ) / (clsPhi c : ℝ) ≤ (step : ℝ) / (clsPhi c : ℝ) := by
    rw [← sub_div]; apply div_le_div_of_nonneg_right _ hphiR.le
    have hle : n ≤ step * i + step := by rw [Nat.mul_add, Nat.mul_one] at hbounds; omega
    have hleR : (n : ℝ) ≤ ((step * i : ℕ) : ℝ) + (step : ℝ) := by exact_mod_cast hle
    linarith
  have e2 : ((step * (i + 1) : ℕ) : ℝ) / (clsPhi c : ℝ) - (n : ℝ) / (clsPhi c : ℝ) ≤ (step : ℝ) / (clsPhi c : ℝ) := by
    rw [← sub_div]; apply div_le_div_of_nonneg_right _ hphiR.le
    have hle : step * (i + 1) ≤ n + step := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hleR : ((step * (i + 1) : ℕ) : ℝ) ≤ (n : ℝ) + (step : ℝ) := by exact_mod_cast hle
    linarith
  rw [abs_le]; constructor <;> linarith only [bL.1, bL.2, bR.1, bR.2, mL, mR, hsqL, hsqR, e1, e2]

private def isOddPrimeGt52Le105 (q : ℕ) : Bool :=
  Nat.ble 53 q && Nat.ble q 105 && Nat.beq (Nat.mod q 2) 1 &&
  natEvery (fun d => !Nat.beq (Nat.mod q d) 0) (Nat.sub q 2) 2

private theorem isOddPrimeGt52Le105_of_prime {q : ℕ} (hq53 : 53 ≤ q) (hq105 : q ≤ 105)
    (hodd : Odd q) (hp : Nat.Prime q) : isOddPrimeGt52Le105 q = true := by
  unfold isOddPrimeGt52Le105
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  refine ⟨⟨⟨hq53, hq105⟩, Nat.odd_iff.mp hodd⟩, ?_⟩
  suffices hdiv : ∀ n s, 2 ≤ s → s + n ≤ q → natEvery (fun d => !Nat.beq (Nat.mod q d) 0) n s = true from
    hdiv (q - 2) 2 le_rfl (by omega)
  intro n; induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro s hs hle; unfold natEvery
    have hmod : q % s ≠ 0 := by
      intro h0
      rcases hp.eq_one_or_self_of_dvd s (Nat.dvd_of_mod_eq_zero h0) with rfl | rfl <;> omega
    have hb : (!Nat.beq (Nat.mod q s) 0) = true := by
      cases h : Nat.beq (Nat.mod q s) 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hmod
    rw [hb]; simp only [ite_true]; exact ih (s + 1) (by omega) (by omega)

private def clsOfCheck (q : ℕ) : Bool :=
  if isOddPrimeGt52Le105 q then
    let tot := Nat.sub q 1
    natEvery (fun a =>
      if Nat.beq (Nat.gcd a q) 1 then
        natAny (fun c => Nat.beq (clsQ c) q && Nat.beq (clsA c) a && Nat.beq (clsPhi c) tot) 924 0
      else true) q 0
  else true

private theorem clsOfCheck_all : natEvery clsOfCheck 106 0 = true := by
  decide +kernel

theorem class_of_table {q a : ℕ} (hq53 : 53 ≤ q) (hq105 : q ≤ 105)
    (hodd : Odd q) (hp : Nat.Prime q)
    (ha : a < q) (hcop : a.Coprime q) :
    ∃ c < 924, clsQ c = q ∧ clsA c = a ∧ clsPhi c = Nat.totient q := by
  have h1 := natEvery_cover _ 106 0 clsOfCheck_all q (Nat.zero_le _) (by omega)
  dsimp only at h1; unfold clsOfCheck at h1
  rw [isOddPrimeGt52Le105_of_prime hq53 hq105 hodd hp] at h1; simp only [ite_true] at h1
  have h2 := natEvery_cover _ q 0 h1 a (Nat.zero_le _) (by omega)
  dsimp only at h2
  have hcop_b : Nat.beq (Nat.gcd a q) 1 = true := Nat.beq_eq.mpr hcop
  rw [hcop_b] at h2; simp only [ite_true] at h2
  obtain ⟨c, _, hc, hca⟩ := (natAny_iff _ 924 0).mp h2
  simp only [Bool.and_eq_true, Nat.beq_eq] at hca
  exact ⟨c, by omega, hca.1.1, hca.1.2, hca.2.trans (Nat.totient_prime hp).symm⟩

theorem final_from_gt52
    (hrough : RoughRange 0 nBlk)
    (hknots : ∀ c < 924, ∀ i, clsFirst c ≤ i → i ≤ clsLast c → KnotOK c i) :
    ∀ (x1 x2 x3 : ℕ), (53 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → Nat.Prime x1 → x2 < x1 → x2.Coprime x1 →
      (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → x3 ≤ (10 : ℕ) ^ (11 : ℕ) →
      |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1,
        ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 + Real.log ↑x3 := by
  intro q a n hq53 hq105 hodd hp ha hcop hlo _ hhi
  have hrough_of : ∀ c < 924, ∀ i, clsFirst c ≤ i → i ≤ clsLast c → RoughAt c i := by
    intro c hc i hiF hiL
    apply hrough c hc i hiF hiL
    · obtain ⟨hW, hF, _⟩ := clsMeta_grp hc rfl
      have hlt : clsGrp c < 6 := clsGrp_lt6 hc
      have h1 : 0 < clsW c * clsFirst c := by rw [hW, hF]; interval_cases (clsGrp c) <;> decide
      have h2 : clsW c * clsFirst c ≤ clsW c * i := Nat.mul_le_mul_left _ hiF
      rw [Nat.zero_mul]; omega
    · obtain ⟨hW, _, hL⟩ := clsMeta_grp hc rfl
      have hlt : clsGrp c < 6 := clsGrp_lt6 hc
      have h1 : clsW c * clsLast c ≤ nBlk * blockLen := by rw [hW, hL]; interval_cases (clsGrp c) <;> decide
      have h2 : clsW c * i ≤ clsW c * clsLast c := Nat.mul_le_mul_left _ hiL
      omega
  have hset : residuePrefix q n a = (Finset.range (n + 1)).filter (fun k => k % q = a % q) := by
    ext k; rw [mem_residuePrefix, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.mod_eq_of_lt ha]
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ (10 : ℕ) ^ (10 : ℕ)) hlo
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  obtain ⟨c, hc, hcq, hca, hcphi⟩ := class_of_table hq53 hq105 hodd hp ha hcop
  have h := between_knots hc (fun i hiF hiL => hknots c hc i hiF hiL (hrough_of c hc i hiF hiL)) hlo hhi
  rw [hcq, hca, hcphi] at h
  unfold psiAP at h; rw [hset] at h
  linarith

end TA31D
