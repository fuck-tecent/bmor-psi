import Conjectures.Cuts.Taska31d1c027f364c492c7a3a4d.ConvEngine1

open scoped BigOperators

namespace TA31D

/-! ### Part 4I: Generalized 2D Kronecker Multiplication + Cyclic Folding (`conv2D`, `kronMulFoldW_eq`) -/

/-- Exact 2D convolution (linear in bin index `t`, cyclic mod `phi` in class index `j`). -/
def conv2D (f g : ℕ → ℕ → ℕ) (phi nA nB t j : ℕ) : ℕ :=
  ∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB,
    if t1 + t2 = t then
      ∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi,
        if (j1 + j2) % phi = j then f t1 j1 * g t2 j2 else 0
    else 0

theorem kronMulFoldW_eq {wLane phi D nA nB : ℕ} {f g : ℕ → ℕ → ℕ}
    (hw0 : 0 < wLane) (hphi0 : 0 < phi)
    (hconv_lt : ∀ t < 2 ^ D, ∀ j < phi, conv2D f g phi nA nB t j < 2 ^ wLane) :
    let S := 2 * wLane * phi
    let A := packW S nA (fun t => packW wLane phi (f t))
    let B := packW S nB (fun t => packW wLane phi (g t))
    let P_trunc := (A * B) &&& (2 ^ (2 ^ D * S) - 1)
    let maskLo := repK D (2 ^ (wLane * phi) - 1) S
    ((P_trunc &&& maskLo) + ((P_trunc >>> (wLane * phi)) &&& maskLo)) =
      packW S (2 ^ D) (fun t => packW wLane phi (conv2D f g phi nA nB t)) := by
  intro S A B P_trunc maskLo
  let c : ℕ → ℕ → ℕ := fun t s =>
    ∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB,
      if t1 + t2 = t then
        ∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi,
          if j1 + j2 = s then f t1 j1 * g t2 j2 else 0
      else 0
  have hc_sum : ∀ t < 2 ^ D, ∀ j < phi, c t j + c t (j + phi) = conv2D f g phi nA nB t j := by
    intro t _ j hj; dsimp only [c, conv2D]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t2 _ => ?_
    by_cases ht : t1 + t2 = t
    · simp only [ht, ite_true]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j1 hj1 => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j2 hj2 => ?_
      have hj1' := Finset.mem_range.mp hj1; have hj2' := Finset.mem_range.mp hj2
      by_cases h1 : j1 + j2 = j
      · have h2 : ¬ (j1 + j2 = j + phi) := by omega
        have hm : (j1 + j2) % phi = j := by rw [h1, Nat.mod_eq_of_lt hj]
        rw [if_pos h1, if_neg h2, if_pos hm, Nat.add_zero]
      · by_cases h2 : j1 + j2 = j + phi
        · have hm : (j1 + j2) % phi = j := by rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
          rw [if_neg h1, if_pos h2, if_pos hm, Nat.zero_add]
        · have hm : ¬ ((j1 + j2) % phi = j) := by
            intro he
            by_cases hlt : j1 + j2 < phi
            · rw [Nat.mod_eq_of_lt hlt] at he; exact h1 he
            · have hlt2 : j1 + j2 - phi < phi := by omega
              have hmod : (j1 + j2) % phi = j1 + j2 - phi := by
                have heq : (j1 + j2 - phi) + phi = j1 + j2 := by omega
                conv_lhs => rw [← heq]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
              rw [hmod] at he; omega
          simp [h1, h2, hm]
    · simp [ht]
  have hc_lt : ∀ t < 2 ^ D, ∀ s < 2 * phi, c t s < 2 ^ wLane := fun t ht s hs => by
    by_cases hsp : s < phi
    · have := hc_sum t ht s hsp; have := hconv_lt t ht s hsp; omega
    · have hsp' : s - phi < phi := by omega
      have := hc_sum t ht (s - phi) hsp'; have := hconv_lt t ht (s - phi) hsp'
      rw [show s - phi + phi = s by omega] at *; omega
  have hAB : A * B = ∑ t ∈ Finset.range (nA + nB),
      (∑ s ∈ Finset.range (2 * phi), c t s * 2 ^ (wLane * s)) * 2 ^ (S * t) := by
    dsimp only [A, B]; unfold packW; simp_rw [← pow_mul]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hinner : ∀ t1 t2,
        ((∑ j1 ∈ Finset.range phi, f t1 j1 * 2 ^ (wLane * j1)) * 2 ^ (S * t1)) *
        ((∑ j2 ∈ Finset.range phi, g t2 j2 * 2 ^ (wLane * j2)) * 2 ^ (S * t2)) =
        (∑ s ∈ Finset.range (2 * phi),
          (∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi, if j1 + j2 = s then f t1 j1 * g t2 j2 else 0) * 2 ^ (wLane * s)) *
        2 ^ (S * (t1 + t2)) := by
      intro t1 t2
      have hp : (∑ j1 ∈ Finset.range phi, f t1 j1 * 2 ^ (wLane * j1)) *
          (∑ j2 ∈ Finset.range phi, g t2 j2 * 2 ^ (wLane * j2)) =
          ∑ s ∈ Finset.range (2 * phi),
            (∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi, if j1 + j2 = s then f t1 j1 * g t2 j2 else 0) * 2 ^ (wLane * s) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        have h1 : (∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi, f t1 j1 * 2 ^ (wLane * j1) * (g t2 j2 * 2 ^ (wLane * j2))) =
            ∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi,
              ∑ s ∈ Finset.range (2 * phi), if j1 + j2 = s then f t1 j1 * g t2 j2 * 2 ^ (wLane * s) else 0 := by
          refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun j2 hj2 => ?_
          have hlt : j1 + j2 < 2 * phi := by have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2; omega
          rw [Finset.sum_eq_single (j1 + j2)]
          · simp only [ite_true]; rw [show wLane * (j1 + j2) = wLane * j1 + wLane * j2 by ring, pow_add]; ring
          · intro s _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
        rw [h1]
        conv_lhs => rw [Finset.sum_comm]; arg 2; ext j2; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => by split_ifs <;> simp
      calc ((∑ j1 ∈ Finset.range phi, f t1 j1 * 2 ^ (wLane * j1)) * 2 ^ (S * t1)) *
            ((∑ j2 ∈ Finset.range phi, g t2 j2 * 2 ^ (wLane * j2)) * 2 ^ (S * t2))
          = ((∑ j1 ∈ Finset.range phi, f t1 j1 * 2 ^ (wLane * j1)) *
             (∑ j2 ∈ Finset.range phi, g t2 j2 * 2 ^ (wLane * j2))) * (2 ^ (S * t1) * 2 ^ (S * t2)) := by ring
        _ = _ := by rw [hp, ← pow_add, ← Nat.mul_add]
    simp_rw [hinner]
    have h2 : (∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB,
        (∑ s ∈ Finset.range (2 * phi),
          (∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi, if j1 + j2 = s then f t1 j1 * g t2 j2 else 0) * 2 ^ (wLane * s)) *
        2 ^ (S * (t1 + t2))) =
        ∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB, ∑ t ∈ Finset.range (nA + nB),
          if t1 + t2 = t then
            (∑ s ∈ Finset.range (2 * phi),
              (∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi, if j1 + j2 = s then f t1 j1 * g t2 j2 else 0) * 2 ^ (wLane * s)) *
            2 ^ (S * t)
          else 0 := by
      refine Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl fun t2 ht2 => ?_
      have hlt : t1 + t2 < nA + nB := by have := Finset.mem_range.mp ht1; have := Finset.mem_range.mp ht2; omega
      symm; rw [Finset.sum_eq_single (t1 + t2)]
      · simp
      · intro t _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    rw [h2]
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext t2; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfac : ∀ t1 t2,
        (if t1 + t2 = t then
          (∑ s ∈ Finset.range (2 * phi),
            (∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi, if j1 + j2 = s then f t1 j1 * g t2 j2 else 0) * 2 ^ (wLane * s)) *
          2 ^ (S * t) else 0) =
        (if t1 + t2 = t then
          (∑ s ∈ Finset.range (2 * phi),
            (∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi, if j1 + j2 = s then f t1 j1 * g t2 j2 else 0) * 2 ^ (wLane * s))
          else 0) * 2 ^ (S * t) := fun t1 t2 => by split_ifs <;> simp
    simp_rw [hfac, ← Finset.sum_mul]; congr 1; symm; dsimp only [c]
    have dsimp_c : ∀ s, (∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB,
        if t1 + t2 = t then
          ∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi, if j1 + j2 = s then f t1 j1 * g t2 j2 else 0
        else 0) * 2 ^ (wLane * s) =
        ∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB,
          if t1 + t2 = t then
            (∑ j1 ∈ Finset.range phi, ∑ j2 ∈ Finset.range phi, if j1 + j2 = s then f t1 j1 * g t2 j2 else 0) * 2 ^ (wLane * s)
          else 0 := fun s => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t1 _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t2 _ => by split_ifs <;> simp
    simp_rw [dsimp_c]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t1 _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t2 _ => by by_cases ht : t1 + t2 = t <;> simp [ht]
  have hP_trunc : P_trunc = packW S (2 ^ D) (fun t => packW wLane (2 * phi) (c t)) := by
    dsimp only [P_trunc]; rw [hAB, Nat.and_two_pow_sub_one_eq_mod]
    have hsplit_sum : (∑ t ∈ Finset.range (nA + nB), (∑ s ∈ Finset.range (2 * phi), c t s * 2 ^ (wLane * s)) * 2 ^ (S * t)) % 2 ^ (2 ^ D * S) =
        (∑ t ∈ Finset.range (2 ^ D), (∑ s ∈ Finset.range (2 * phi), c t s * 2 ^ (wLane * s)) * 2 ^ (S * t)) % 2 ^ (2 ^ D * S) := by
      have hzero_hi : ∀ t, nA + nB ≤ t → (∑ s ∈ Finset.range (2 * phi), c t s * 2 ^ (wLane * s)) = 0 := fun t ht => by
        apply Finset.sum_eq_zero; intro s _
        have : c t s = 0 := by
          dsimp only [c]; apply Finset.sum_eq_zero; intro t1 ht1; apply Finset.sum_eq_zero; intro t2 ht2
          have := Finset.mem_range.mp ht1; have := Finset.mem_range.mp ht2; simp [show ¬ (t1 + t2 = t) by omega]
        simp [this]
      by_cases hle : nA + nB ≤ 2 ^ D
      · congr 1; apply Finset.sum_subset (Finset.range_mono hle); intro t _ hnot
        simp [hzero_hi t (by simp only [Finset.mem_range] at hnot; omega)]
      · have hsp : Finset.range (nA + nB) = Finset.range (2 ^ D) ∪ Finset.Ico (2 ^ D) (nA + nB) := by
          ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (2 ^ D)) (Finset.Ico (2 ^ D) (nA + nB)) := by
          rw [Finset.disjoint_left]; intro t h1 h2; have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
        rw [hsp, Finset.sum_union hdisj]
        have hdvd : 2 ^ (2 ^ D * S) ∣ ∑ t ∈ Finset.Ico (2 ^ D) (nA + nB),
            (∑ s ∈ Finset.range (2 * phi), c t s * 2 ^ (wLane * s)) * 2 ^ (S * t) := by
          apply Finset.dvd_sum; intro t ht; apply dvd_mul_of_dvd_right
          exact pow_dvd_pow 2 (by rw [Nat.mul_comm (2 ^ D) S]; exact Nat.mul_le_mul_left S (Finset.mem_Ico.mp ht).1)
        obtain ⟨q', hq'⟩ := hdvd; rw [hq', Nat.add_mul_mod_self_left]
    rw [hsplit_sum]
    have hltP : (∑ t ∈ Finset.range (2 ^ D), (∑ s ∈ Finset.range (2 * phi), c t s * 2 ^ (wLane * s)) * 2 ^ (S * t)) < 2 ^ (2 ^ D * S) := by
      have h1 := packW_lt (w := S) (L := 2 ^ D) (f := fun t => packW wLane (2 * phi) (c t))
        (fun t ht => by have := packW_lt (hc_lt t ht); rwa [show wLane * (2 * phi) = S by dsimp [S]; ring] at this)
      unfold packW at h1; simp_rw [← pow_mul] at h1; rwa [Nat.mul_comm S (2 ^ D)] at h1
    rw [Nat.mod_eq_of_lt hltP]; unfold packW; simp_rw [← pow_mul]
  have hbin_lt : ∀ t < 2 ^ D, packW wLane (2 * phi) (c t) < 2 ^ S := fun t ht => by
    have := packW_lt (hc_lt t ht); rwa [show wLane * (2 * phi) = S by dsimp [S]; ring] at this
  have hS_pos : 0 < S := by dsimp [S]; positivity
  have hwphi_le : wLane * phi ≤ S := by dsimp [S]; nlinarith
  have hlo : (P_trunc &&& maskLo) = packW S (2 ^ D) (fun t => packW wLane phi (fun j => c t j)) := by
    rw [hP_trunc]; dsimp only [maskLo]
    rw [packW_and_repK_eq hS_pos hwphi_le le_rfl hbin_lt]
    change ∑ t ∈ Finset.range (2 ^ D), _ = ∑ t ∈ Finset.range (2 ^ D), _
    refine Finset.sum_congr rfl fun t ht => ?_; dsimp only; congr 1
    have hsp := packW_split (w := wLane) (A := phi) (B := phi) (f := c t)
      (fun s hs => hc_lt t (Finset.mem_range.mp ht) s (by omega))
    rw [show phi + phi = 2 * phi by ring] at hsp; exact hsp.1
  have hhi : ((P_trunc >>> (wLane * phi)) &&& maskLo) = packW S (2 ^ D) (fun t => packW wLane phi (fun j => c t (j + phi))) := by
    rw [hP_trunc]; dsimp only [maskLo]
    rw [packW_shiftRight_and_repK_eq hS_pos (by dsimp [S]; nlinarith) le_rfl hbin_lt]
    change ∑ t ∈ Finset.range (2 ^ D), _ = ∑ t ∈ Finset.range (2 ^ D), _
    refine Finset.sum_congr rfl fun t ht => ?_; dsimp only; congr 1
    have hsp := packW_split (w := wLane) (A := phi) (B := phi) (f := c t)
      (fun s hs => hc_lt t (Finset.mem_range.mp ht) s (by omega))
    rw [show phi + phi = 2 * phi by ring] at hsp; rw [hsp.2]
    have hlt_hi : packW wLane phi (fun j => c t (phi + j)) < 2 ^ (wLane * phi) :=
      packW_lt (fun j hj => hc_lt t (Finset.mem_range.mp ht) (phi + j) (by omega))
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt_hi]
    unfold packW; refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [Nat.add_comm j phi]
  rw [hlo, hhi, packW_add]
  change ∑ t ∈ Finset.range (2 ^ D), _ = ∑ t ∈ Finset.range (2 ^ D), _
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.mp ht; dsimp only; congr 1; rw [packW_add]
  unfold packW; refine Finset.sum_congr rfl fun j hj => by congr 1; exact hc_sum t ht' j (Finset.mem_range.mp hj)



/-! ### Part 4D: Finite Abelian Group Convolution (`conv2DGrp`, `packW32_fold_step`, `foldGrp`, `kronMulFoldGrp_eq`) -/

def conv2DGrp (G : GrpDesc) (f g : ℕ → ℕ → ℕ) (nA nB t j : ℕ) : ℕ :=
  ∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB,
    if t1 + t2 = t then
      ∑ j1 ∈ Finset.range G.phi, ∑ j2 ∈ Finset.range G.phi,
        if grpAdd G j1 j2 = j then f t1 j1 * g t2 j2 else 0
    else 0

theorem conv2DGrp_comm (G : GrpDesc) (f g : ℕ → ℕ → ℕ) (nA nB t j : ℕ) :
    conv2DGrp G f g nA nB t j = conv2DGrp G g f nB nA t j := by
  unfold conv2DGrp; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t2 _ => Finset.sum_congr rfl fun t1 _ => ?_
  rw [Nat.add_comm t1 t2]
  by_cases ht : t2 + t1 = t
  · simp only [ht, ite_true]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j1 _ => by
      rw [grpAdd_comm G j1 j2, Nat.mul_comm]
  · simp [ht]

theorem conv2DGrp_le_mul_sum {G : GrpDesc} {f g : ℕ → ℕ → ℕ} {nA nB B t j : ℕ}
    (hG : GrpOK G) (hj : j < G.phi)
    (hf : ∀ t1 < nA, ∀ j1 < G.phi, f t1 j1 ≤ B) :
    conv2DGrp G f g nA nB t j ≤ B * ∑ t2 ∈ Finset.range nB, ∑ j2 ∈ Finset.range G.phi, g t2 j2 := by
  unfold conv2DGrp; rw [Finset.mul_sum]
  have h1 : (∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB,
      if t1 + t2 = t then ∑ j1 ∈ Finset.range G.phi, ∑ j2 ∈ Finset.range G.phi,
        if grpAdd G j1 j2 = j then f t1 j1 * g t2 j2 else 0 else 0) =
      ∑ t2 ∈ Finset.range nB, ∑ j2 ∈ Finset.range G.phi,
        (∑ t1 ∈ Finset.range nA, ∑ j1 ∈ Finset.range G.phi,
          if t1 + t2 = t ∧ grpAdd G j1 j2 = j then f t1 j1 else 0) * g t2 j2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t2 _ => ?_
    have hswap : ∀ t1, (if t1 + t2 = t then ∑ j1 ∈ Finset.range G.phi, ∑ j2 ∈ Finset.range G.phi,
        if grpAdd G j1 j2 = j then f t1 j1 * g t2 j2 else 0 else 0) =
        ∑ j2 ∈ Finset.range G.phi, ∑ j1 ∈ Finset.range G.phi,
          if t1 + t2 = t ∧ grpAdd G j1 j2 = j then f t1 j1 * g t2 j2 else 0 := fun t1 => by
      by_cases ht : t1 + t2 = t
      · simp only [ht, true_and, ite_true]; rw [Finset.sum_comm]
      · simp [ht]
    simp_rw [hswap]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j2 _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j1 _ => by split_ifs <;> simp
  rw [h1]; refine Finset.sum_le_sum fun t2 _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j2 hj2 => ?_; apply Nat.mul_le_mul_right
  have hj2' := Finset.mem_range.mp hj2
  by_cases ht2 : t2 ≤ t ∧ t - t2 < nA
  · rw [Finset.sum_eq_single (t - t2)]
    · set j1_0 := grpSub G j j2
      have hj1_lt : j1_0 < G.phi := grpSub_lt hG j j2
      rw [Finset.sum_eq_single j1_0]
      · split_ifs; exact hf (t - t2) ht2.2 j1_0 hj1_lt; exact Nat.zero_le _
      · intro j1 hj1 hne
        have hnot : ¬ (grpAdd G j1 j2 = j) := fun he => hne ((grpAdd_eq_iff hG (Finset.mem_range.mp hj1) hj2' hj).mp he)
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj1_lt) hnot
    · intro t1 _ hne; apply Finset.sum_eq_zero; intro j1 _; simp [show ¬ (t1 + t2 = t) by omega]
    · intro hnot; exact absurd (Finset.mem_range.mpr ht2.2) hnot
  · have hzero : (∑ t1 ∈ Finset.range nA, ∑ j1 ∈ Finset.range G.phi,
        if t1 + t2 = t ∧ grpAdd G j1 j2 = j then f t1 j1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro t1 ht1; apply Finset.sum_eq_zero; intro j1 _
      have := Finset.mem_range.mp ht1; simp [show ¬ (t1 + t2 = t) by omega]
    rw [hzero]; exact Nat.zero_le _

theorem conv2DGrp_extend {G : GrpDesc} {f g : ℕ → ℕ → ℕ} {nA nB nA' nB' t j : ℕ}
    (hA : nA ≤ nA') (hB : nB ≤ nB')
    (hf0 : ∀ t1, nA ≤ t1 → ∀ j1 < G.phi, f t1 j1 = 0)
    (hg0 : ∀ t2, nB ≤ t2 → ∀ j2 < G.phi, g t2 j2 = 0) :
    conv2DGrp G f g nA nB t j = conv2DGrp G f g nA' nB' t j := by
  unfold conv2DGrp
  symm; rw [Finset.sum_subset (Finset.range_mono hA)]
  · refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.sum_subset (Finset.range_mono hB)]
    · intro t2 _ ht2
      have hge : nB ≤ t2 := by simp only [Finset.mem_range] at ht2; omega
      split_ifs
      · apply Finset.sum_eq_zero; intro j1 _; apply Finset.sum_eq_zero; intro j2 hj2
        simp [hg0 t2 hge j2 (Finset.mem_range.mp hj2)]
      · rfl
  · intro t1 _ ht1
    have hge : nA ≤ t1 := by simp only [Finset.mem_range] at ht1; omega
    apply Finset.sum_eq_zero; intro t2 _
    split_ifs
    · apply Finset.sum_eq_zero; intro j1 hj1; apply Finset.sum_eq_zero; intro j2 _
      simp [hf0 t1 hge j1 (Finset.mem_range.mp hj1)]
    · rfl

theorem conv2DGrp_zero_of_ge {G : GrpDesc} {f g : ℕ → ℕ → ℕ} {nA nB t j : ℕ} (ht : nA + nB ≤ t) :
    conv2DGrp G f g nA nB t j = 0 := by
  unfold conv2DGrp; apply Finset.sum_eq_zero; intro t1 ht1; apply Finset.sum_eq_zero; intro t2 ht2
  have := Finset.mem_range.mp ht1; have := Finset.mem_range.mp ht2; simp [show ¬ (t1 + t2 = t) by omega]

theorem repK_eq_packW {d v w : ℕ} (hw : 0 < w) (hv : v < 2 ^ w) :
    repK d v w = packW w (2 ^ d) (fun _ => v) := by
  have h1 := repK_and_allBits_eq_packW (d := d) (w := w) (L := 2 ^ d) (v := v) hw le_rfl hv
  have hlt : repK d v w < 2 ^ (w * 2 ^ d) := by
    apply lt_pow_two_of_testBit_eq_false; intro i hi
    cases hb : (repK d v w).testBit i with
    | false => rfl
    | true =>
      obtain ⟨t, ht, hle, hbit⟩ := (testBit_repK d v w i).mp hb
      have hge : w ≤ i - w * t := by
        have : w * (t + 1) ≤ w * 2 ^ d := Nat.mul_le_mul_left w ht
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      exact absurd hbit (by rw [Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hge))]; decide)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt] at h1
  exact h1

theorem packW32_fold_step {M D delta : ℕ} {P : ℕ → Bool} {h : ℕ → ℕ → ℕ}
    (hM0 : 0 < M) (hdelta : delta < M)
    (hP_shift : ∀ k < M, P k = false → delta ≤ k ∧ P (k - delta) = true)
    (hh_lt : ∀ t < 2 ^ D, ∀ k < M, h t k < 2 ^ 32)
    (hsum_lt : ∀ t < 2 ^ D, ∀ k < M, P k = true →
      h t k + (if k + delta < M ∧ P (k + delta) = false then h t (k + delta) else 0) < 2 ^ 32) :
    let S := 64 * M
    let mLo := repK D (packW 32 M (fun k => if P k then 2 ^ 32 - 1 else 0)) S
    let mHi := repK D (packW 32 M (fun k => if P k then 0 else 2 ^ 32 - 1)) S
    let X := packW S (2 ^ D) (fun t => packW 32 M (h t))
    ((X &&& mLo) + ((X &&& mHi) >>> (32 * delta))) =
      packW S (2 ^ D) (fun t => packW 32 M (fun k =>
        if P k then h t k + (if k + delta < M ∧ P (k + delta) = false then h t (k + delta) else 0)
        else 0)) := by
  intro S mLo mHi X
  have hS0 : 0 < S := by dsimp [S]; omega
  have hMlt : ∀ (f : ℕ → ℕ), (∀ k < M, f k < 2 ^ 32) → packW 32 M f < 2 ^ S := fun f hf =>
    (packW_lt hf).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [S]; omega))
  have hX_lt : ∀ t < 2 ^ D, packW 32 M (h t) < 2 ^ S := fun t ht => hMlt _ (hh_lt t ht)
  have hmLo_in : ∀ k < M, (if P k then 2 ^ 32 - 1 else 0) < 2 ^ 32 := fun _ _ => by split_ifs <;> decide
  have hmHi_in : ∀ k < M, (if P k then 0 else 2 ^ 32 - 1) < 2 ^ 32 := fun _ _ => by split_ifs <;> decide
  have hmLo_pk : mLo = packW S (2 ^ D) (fun _ => packW 32 M (fun k => if P k then 2 ^ 32 - 1 else 0)) :=
    repK_eq_packW hS0 (hMlt _ hmLo_in)
  have hmHi_pk : mHi = packW S (2 ^ D) (fun _ => packW 32 M (fun k => if P k then 0 else 2 ^ 32 - 1)) :=
    repK_eq_packW hS0 (hMlt _ hmHi_in)
  have hband_in : ∀ (a : ℕ → ℕ) (Q : ℕ → Bool), (∀ k < M, a k < 2 ^ 32) →
      (packW 32 M a &&& packW 32 M (fun k => if Q k then 2 ^ 32 - 1 else 0)) =
        packW 32 M (fun k => if Q k then a k else 0) := by
    intro a Q ha
    have hq_lt : ∀ k < M, (if Q k then 2 ^ 32 - 1 else 0) < 2 ^ 32 := fun _ _ => by split_ifs <;> decide
    have hr_lt : ∀ k < M, (if Q k then a k else 0) < 2 ^ 32 := fun k hk => by split_ifs; exact ha k hk; decide
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    by_cases hi : i < 32 * M
    · set k := i / 32; set b := i % 32
      have hk : k < M := Nat.div_lt_of_lt_mul (by omega)
      have hb : b < 32 := Nat.mod_lt i (by decide)
      have hi_eq : i = 32 * k + b := by have := Nat.div_add_mod i 32; omega
      have htb : ∀ (f : ℕ → ℕ), (∀ j < M, f j < 2 ^ 32) → (packW 32 M f).testBit i = (f k).testBit b := fun f hf => by
        rw [hi_eq, ← packW_get (w := 32) (L := M) hk hf, Nat.testBit_and, Nat.testBit_shiftRight,
          Nat.testBit_two_pow_sub_one, decide_eq_true hb, Bool.and_true]
      rw [htb a ha, htb _ hq_lt, htb _ hr_lt]
      cases hQk : Q k
      · simp
      · simp only [ite_true, Nat.testBit_two_pow_sub_one, decide_eq_true hb, Bool.and_true]
    · have hge : 32 * M ≤ i := by omega
      rw [Nat.testBit_lt_two_pow ((packW_lt ha).trans_le (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow ((packW_lt hr_lt).trans_le (Nat.pow_le_pow_right (by decide) hge)), Bool.false_and]
  have hband_out : ∀ (F G : ℕ → ℕ), (∀ t < 2 ^ D, F t < 2 ^ S) → (∀ t < 2 ^ D, G t < 2 ^ S) →
      (packW S (2 ^ D) F &&& packW S (2 ^ D) G) = packW S (2 ^ D) (fun t => F t &&& G t) := by
    intro F G hF hG'
    have hFG : ∀ t < 2 ^ D, F t &&& G t < 2 ^ S := fun t ht => by
      apply lt_pow_two_of_testBit_eq_false; intro i hi
      rw [Nat.testBit_and, Nat.testBit_lt_two_pow ((hF t ht).trans_le (Nat.pow_le_pow_right (by decide) hi)), Bool.false_and]
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    by_cases hi : i < S * 2 ^ D
    · set t := i / S; set b := i % S
      have ht : t < 2 ^ D := Nat.div_lt_of_lt_mul (by omega)
      have hb : b < S := Nat.mod_lt i hS0
      have hi_eq : i = S * t + b := (Nat.div_add_mod i S).symm
      have htb : ∀ (f : ℕ → ℕ), (∀ u < 2 ^ D, f u < 2 ^ S) → (packW S (2 ^ D) f).testBit i = (f t).testBit b := fun f hf => by
        rw [hi_eq, ← packW_get (w := S) (L := 2 ^ D) ht hf, Nat.testBit_and, Nat.testBit_shiftRight,
          Nat.testBit_two_pow_sub_one, decide_eq_true hb, Bool.and_true]
      rw [htb F hF, htb G hG', htb _ hFG, Nat.testBit_and]
    · have hge : S * 2 ^ D ≤ i := by omega
      rw [Nat.testBit_lt_two_pow ((packW_lt hF).trans_le (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow ((packW_lt hFG).trans_le (Nat.pow_le_pow_right (by decide) hge)), Bool.false_and]
  have hXlo : X &&& mLo = packW S (2 ^ D) (fun t => packW 32 M (fun k => if P k then h t k else 0)) := by
    rw [hmLo_pk, hband_out _ _ hX_lt (fun _ _ => hMlt _ hmLo_in)]
    unfold packW; refine Finset.sum_congr rfl fun t ht => congrArg (· * _) (hband_in (h t) P (hh_lt t (Finset.mem_range.mp ht)))
  have hXhi0 : X &&& mHi = packW S (2 ^ D) (fun t => packW 32 M (fun k => if !P k then h t k else 0)) := by
    have hmHi_eq : (fun k => if P k then 0 else 2 ^ 32 - 1) = (fun k => if !P k then 2 ^ 32 - 1 else 0) := by
      funext k; cases P k <;> rfl
    rw [hmHi_pk, hmHi_eq, hband_out _ _ hX_lt (fun _ _ => hMlt _ (fun k hk => by cases P k <;> decide))]
    unfold packW; refine Finset.sum_congr rfl fun t ht => congrArg (· * _) (hband_in (h t) (fun k => !P k) (hh_lt t (Finset.mem_range.mp ht)))
  have hXhi_sh : (X &&& mHi) >>> (32 * delta) =
      packW S (2 ^ D) (fun t => packW 32 M (fun k => if P k then (if k + delta < M ∧ P (k + delta) = false then h t (k + delta) else 0) else 0)) := by
    rw [hXhi0]
    have hbin_sh : ∀ t < 2 ^ D, packW 32 M (fun k => if !P k then h t k else 0) =
        packW 32 M (fun k => if P k then (if k + delta < M ∧ P (k + delta) = false then h t (k + delta) else 0) else 0) * 2 ^ (32 * delta) := by
      intro t ht; unfold packW; rw [Finset.sum_mul]
      have hzero_lo : ∀ k < delta, (if !P k then h t k else 0) = 0 := fun k hk => by
        cases hPk : P k with
        | true => simp
        | false => have := (hP_shift k (by omega) hPk).1; omega
      have hzero_hi : ∀ k, M - delta ≤ k → k < M →
          (if P k then (if k + delta < M ∧ P (k + delta) = false then h t (k + delta) else 0) else 0) = 0 := fun k hk _ => by
        have hnot : ¬ (k + delta < M) := by omega
        simp [hnot]
      rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hdelta)]
      have h1 : (∑ k ∈ Finset.range delta, (if !P k then h t k else 0) * (2 ^ 32) ^ k) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hzero_lo k (Finset.mem_range.mp hk), Nat.zero_mul]
      rw [h1, Nat.zero_add]
      symm; rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le M delta)]
      have h2 : (∑ k ∈ Finset.Ico (M - delta) M,
          (if P k then (if k + delta < M ∧ P (k + delta) = false then h t (k + delta) else 0) else 0) * (2 ^ 32) ^ k * 2 ^ (32 * delta)) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          obtain ⟨h1', h2'⟩ := Finset.mem_Ico.mp hk; rw [hzero_hi k h1' h2', Nat.zero_mul, Nat.zero_mul]
      rw [h2, Nat.add_zero]
      refine Finset.sum_bij (fun k _ => k + delta) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro a _ b _ he; omega
      · intro k hk; obtain ⟨h1', h2'⟩ := Finset.mem_Ico.mp hk
        exact ⟨k - delta, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        have hltM : k + delta < M := by omega
        cases hPkd : P (k + delta) with
        | true => simp [hPkd]
        | false =>
          have hPk : P k = true := by
            have := (hP_shift (k + delta) hltM hPkd).2
            rwa [Nat.add_sub_cancel] at this
          simp only [hPk, hltM, hPkd, and_self, ite_true, Bool.not_false]
          rw [mul_assoc, ← pow_mul, ← pow_add, show 32 * k + 32 * delta = 32 * (k + delta) by ring, pow_mul]
    have hpack_mul : packW S (2 ^ D) (fun t => packW 32 M (fun k => if !P k then h t k else 0)) =
        packW S (2 ^ D) (fun t => packW 32 M (fun k => if P k then (if k + delta < M ∧ P (k + delta) = false then h t (k + delta) else 0) else 0)) * 2 ^ (32 * delta) := by
      rw [packW, packW, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hbin_sh t (Finset.mem_range.mp ht)]; ring
    rw [hpack_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity)]
  rw [hXlo, hXhi_sh, packW_add]
  rw [packW, packW]; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
  rw [packW_add, packW, packW]; refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
  cases P k <;> simp

structure FoldGrpMasks where
  do1 : Bool
  sh1 : ℕ
  m1Lo : ℕ
  m1Hi : ℕ
  do2 : Bool
  sh2 : ℕ
  m2Lo : ℕ
  m2Hi : ℕ

noncomputable def mkFoldGrpMasks (G : GrpDesc) (D : ℕ) : FoldGrpMasks :=
  let s1 := grpStr1 G
  let s2 := grpStr2 G
  let M := grpM G
  let S := Nat.mul 64 M
  let do1 := Nat.blt 1 G.m1
  let do2 := Nat.blt 1 G.m2
  let m1Lo := if do1 then repK D (packW 32 M (fun k => if Nat.blt (k % s1) G.m1 then 0xffffffff else 0)) S else 0
  let m1Hi := if do1 then repK D (packW 32 M (fun k => if Nat.blt (k % s1) G.m1 then 0 else 0xffffffff)) S else 0
  let m2Lo := if do2 then repK D (packW 32 M (fun k => if Nat.blt ((k / s1) % s2) G.m2 then 0xffffffff else 0)) S else 0
  let m2Hi := if do2 then repK D (packW 32 M (fun k => if Nat.blt ((k / s1) % s2) G.m2 then 0 else 0xffffffff)) S else 0
  { do1, sh1 := Nat.mul 32 G.m1, m1Lo, m1Hi,
    do2, sh2 := Nat.mul 32 (Nat.mul s1 G.m2), m2Lo, m2Hi }

noncomputable def foldGrp (fm : FoldGrpMasks) (x : ℕ) : ℕ :=
  let x1 := if fm.do1 then
      forceNat (Nat.land x fm.m1Lo) fun lo =>
      forceNat (Nat.shiftRight (Nat.land x fm.m1Hi) fm.sh1) fun hi =>
        Nat.add lo hi
    else x
  if fm.do2 then
    forceNat (Nat.land x1 fm.m2Lo) fun lo =>
    forceNat (Nat.shiftRight (Nat.land x1 fm.m2Hi) fm.sh2) fun hi =>
      Nat.add lo hi
  else x1

set_option maxHeartbeats 1200000 in
theorem kronMulFoldGrp_eq {G : GrpDesc} {D nA nB : ℕ} {f g : ℕ → ℕ → ℕ}
    (hG : GrpOK G)
    (hconv_lt : ∀ t < 2 ^ D, ∀ j < G.phi, conv2DGrp G f g nA nB t j < 2 ^ 32) :
    let M := grpM G
    let S := 64 * M
    let A := packW S nA (fun t => packW 32 M (liftGrp G f t))
    let B := packW S nB (fun t => packW 32 M (liftGrp G g t))
    let P_trunc := (A * B) &&& (2 ^ (2 ^ D * S) - 1)
    let maskLo := repK D (2 ^ (32 * M) - 1) S
    let raw := (P_trunc &&& maskLo) + ((P_trunc >>> (32 * M)) &&& maskLo)
    foldGrp (mkFoldGrpMasks G D) raw =
      packW S (2 ^ D) (fun t => packW 32 M (liftGrp G (conv2DGrp G f g nA nB) t)) := by
  intro M S A B P_trunc maskLo raw
  set s1 := grpStr1 G; set s2 := grpStr2 G
  have hm1 : 0 < G.m1 := hG.2.1; have hm2 : 0 < G.m2 := hG.2.2.1; have hm3 : 0 < G.m3 := hG.2.2.2.1
  have hs1_ge := grpStr1_ge hG; have hs2_ge := grpStr2_ge hG
  have hM0 : 0 < M := grpM_pos hG
  -- Express `conv2D (liftGrp G f) (liftGrp G g) M nA nB t k` via `(c1, c2, c3)` coordinates of `k < M`!
  let c0 : ℕ → ℕ → ℕ := conv2D (liftGrp G f) (liftGrp G g) M nA nB
  have hmod_kidx : ∀ j1 < G.phi, ∀ j2 < G.phi,
      (grpKIdx G j1 + grpKIdx G j2) % M =
        (grpC1 G j1 + grpC1 G j2) + s1 * ((grpC2 G j1 + grpC2 G j2) + s2 * ((grpC3 G j1 + grpC3 G j2) % G.m3)) := by
    intro j1 hj1 j2 hj2
    obtain ⟨a1, a2, a3, _⟩ := grpC_bounds hG hj1
    obtain ⟨b1, b2, b3, _⟩ := grpC_bounds hG hj2
    have hab1 : grpC1 G j1 + grpC1 G j2 < s1 := by dsimp [s1, grpStr1]; split_ifs <;> omega
    have hab2 : grpC2 G j1 + grpC2 G j2 < s2 := by dsimp [s2, grpStr2]; split_ifs <;> omega
    have hdiv3 := Nat.div_add_mod (grpC3 G j1 + grpC3 G j2) G.m3
    have hsum : grpKIdx G j1 + grpKIdx G j2 =
        ((grpC1 G j1 + grpC1 G j2) + s1 * ((grpC2 G j1 + grpC2 G j2) + s2 * ((grpC3 G j1 + grpC3 G j2) % G.m3))) +
        M * ((grpC3 G j1 + grpC3 G j2) / G.m3) := by
      have hM_eq : M = s1 * s2 * G.m3 := rfl
      unfold grpKIdx; dsimp only [s1, s2] at hdiv3 ⊢; rw [hM_eq]
      have h3eq : grpStr2 G * (grpC3 G j1 + grpC3 G j2) =
          grpStr2 G * (G.m3 * ((grpC3 G j1 + grpC3 G j2) / G.m3) + (grpC3 G j1 + grpC3 G j2) % G.m3) :=
        congrArg (grpStr2 G * ·) hdiv3.symm
      calc grpC1 G j1 + grpStr1 G * (grpC2 G j1 + grpStr2 G * grpC3 G j1) +
            (grpC1 G j2 + grpStr1 G * (grpC2 G j2 + grpStr2 G * grpC3 G j2))
          = (grpC1 G j1 + grpC1 G j2) + grpStr1 G * ((grpC2 G j1 + grpC2 G j2) + grpStr2 G * (grpC3 G j1 + grpC3 G j2)) := by ring
        _ = (grpC1 G j1 + grpC1 G j2) + grpStr1 G * ((grpC2 G j1 + grpC2 G j2) + grpStr2 G * (G.m3 * ((grpC3 G j1 + grpC3 G j2) / G.m3) + (grpC3 G j1 + grpC3 G j2) % G.m3)) := by rw [h3eq]
        _ = _ := by ring
    have hltM : (grpC1 G j1 + grpC1 G j2) + s1 * ((grpC2 G j1 + grpC2 G j2) + s2 * ((grpC3 G j1 + grpC3 G j2) % G.m3)) < M := by
      have h3lt := Nat.mod_lt (grpC3 G j1 + grpC3 G j2) hm3
      have h1 : (grpC2 G j1 + grpC2 G j2) + s2 * ((grpC3 G j1 + grpC3 G j2) % G.m3) < s2 * G.m3 := by
        have hle : s2 * ((grpC3 G j1 + grpC3 G j2) % G.m3 + 1) ≤ s2 * G.m3 := Nat.mul_le_mul_left s2 (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle; omega
      have h2 : (grpC1 G j1 + grpC1 G j2) + s1 * ((grpC2 G j1 + grpC2 G j2) + s2 * ((grpC3 G j1 + grpC3 G j2) % G.m3)) < s1 * (s2 * G.m3) := by
        have hle : s1 * ((grpC2 G j1 + grpC2 G j2) + s2 * ((grpC3 G j1 + grpC3 G j2) % G.m3) + 1) ≤ s1 * (s2 * G.m3) := Nat.mul_le_mul_left s1 (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle; omega
      change _ < s1 * s2 * G.m3; rwa [Nat.mul_assoc]
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltM]
  have hc0_eq : ∀ t k, k < M →
      c0 t k = ∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB,
        if t1 + t2 = t then
          ∑ j1 ∈ Finset.range G.phi, ∑ j2 ∈ Finset.range G.phi,
            if grpC1 G j1 + grpC1 G j2 = k % s1 ∧ grpC2 G j1 + grpC2 G j2 = (k / s1) % s2 ∧
               (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2) then f t1 j1 * g t2 j2 else 0
        else 0 := by
    intro t k hk; dsimp only [c0]; unfold conv2D
    refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
    by_cases ht : t1 + t2 = t
    · simp only [ht, ite_true]
      -- Reindex canonical `k1, k2 ∈ range M` to `j1, j2 ∈ range G.phi` via `grpKIdx G`!
      have hreidx : ∀ (F : ℕ → ℕ),
          (∑ k1 ∈ Finset.range M, if grpIsCanon G k1 then F k1 else 0) =
          ∑ j1 ∈ Finset.range G.phi, F (grpKIdx G j1) := fun F => by
        rw [← Finset.sum_filter]
        symm; refine Finset.sum_bij (fun j _ => grpKIdx G j) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (grpKIdx_lt hG (Finset.mem_range.mp hj)), grpIsCanon_grpKIdx hG (Finset.mem_range.mp hj)⟩
        · intro a ha b hb he; exact grpKIdx_inj hG (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) he
        · intro k1 hk1; obtain ⟨_, hcan⟩ := Finset.mem_filter.mp hk1
          obtain ⟨hk_eq, hj_lt⟩ := grpKIdx_grpJOfK hG hcan
          exact ⟨grpJOfK G k1, Finset.mem_range.mpr hj_lt, hk_eq⟩
        · intro _ _; rfl
      have h1 : (∑ k1 ∈ Finset.range M, ∑ k2 ∈ Finset.range M,
          if (k1 + k2) % M = k then liftGrp G f t1 k1 * liftGrp G g t2 k2 else 0) =
          ∑ k1 ∈ Finset.range M, if grpIsCanon G k1 then
            (∑ k2 ∈ Finset.range M, if grpIsCanon G k2 then
              (if (k1 + k2) % M = k then f t1 (grpJOfK G k1) * g t2 (grpJOfK G k2) else 0) else 0) else 0 := by
        refine Finset.sum_congr rfl fun k1 _ => ?_
        unfold liftGrp
        by_cases h1c : grpIsCanon G k1 = true
        · simp only [h1c, ite_true]; refine Finset.sum_congr rfl fun k2 _ => by by_cases h2c : grpIsCanon G k2 = true <;> simp [h2c]
        · simp [h1c]
      rw [h1, hreidx]
      refine Finset.sum_congr rfl fun j1 hj1 => ?_
      rw [hreidx]
      refine Finset.sum_congr rfl fun j2 hj2 => ?_
      have hj1' := Finset.mem_range.mp hj1; have hj2' := Finset.mem_range.mp hj2
      rw [grpJOfK_grpKIdx hG hj1', grpJOfK_grpKIdx hG hj2', hmod_kidx j1 hj1' j2 hj2']
      have hk_eq : k = k % s1 + s1 * ((k / s1) % s2 + s2 * (k / (s1 * s2))) := by
        have d1 := Nat.div_add_mod k s1; have d2 := Nat.div_add_mod (k / s1) s2
        rw [Nat.div_div_eq_div_mul] at d2
        have hm : s1 * (s2 * (k / (s1 * s2)) + (k / s1) % s2) = s1 * (k / s1) := by rw [d2]
        linarith
      have hco_lhs := grp_coords_of_pack
        (a := grpC1 G j1 + grpC1 G j2) (b := grpC2 G j1 + grpC2 G j2) (c := (grpC3 G j1 + grpC3 G j2) % G.m3)
        (m1 := s1) (m2 := s2)
        (by obtain ⟨a1, _, _, _⟩ := grpC_bounds hG hj1'; obtain ⟨b1, _, _, _⟩ := grpC_bounds hG hj2'; dsimp [s1, grpStr1]; split_ifs <;> omega)
        (by obtain ⟨_, a2, _, _⟩ := grpC_bounds hG hj1'; obtain ⟨_, b2, _, _⟩ := grpC_bounds hG hj2'; dsimp [s2, grpStr2]; split_ifs <;> omega)
      have hiff : (grpC1 G j1 + grpC1 G j2) + s1 * ((grpC2 G j1 + grpC2 G j2) + s2 * ((grpC3 G j1 + grpC3 G j2) % G.m3)) = k ↔
          grpC1 G j1 + grpC1 G j2 = k % s1 ∧ grpC2 G j1 + grpC2 G j2 = (k / s1) % s2 ∧
          (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2) := by
        constructor
        · intro he
          exact ⟨by rw [← he]; exact hco_lhs.1.symm, by rw [← he]; exact hco_lhs.2.1.symm, by rw [← he]; exact hco_lhs.2.2.symm⟩
        · rintro ⟨e1, e2, e3⟩; rw [e1, e2, e3, ← hk_eq]
      by_cases hcond : grpC1 G j1 + grpC1 G j2 = k % s1 ∧ grpC2 G j1 + grpC2 G j2 = (k / s1) % s2 ∧
          (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2)
      · rw [if_pos (hiff.mpr hcond), if_pos hcond]
      · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
    · simp [ht]
  -- Helper: any sub-coordinate-sum is `≤ conv2DGrp G f g nA nB t j_mod < 2^32`!
  have hsum_le_conv : ∀ t < 2 ^ D, ∀ k < M,
      let jMod := (k % s1 % G.m1) + G.m1 * (((k / s1) % s2 % G.m2) + G.m2 * (k / (s1 * s2)))
      jMod < G.phi ∧
      (∀ (Q : ℕ → ℕ → Prop) [∀ a b, Decidable (Q a b)],
        (∀ j1 < G.phi, ∀ j2 < G.phi, Q j1 j2 → grpAdd G j1 j2 = jMod) →
        (∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB, if t1 + t2 = t then
          ∑ j1 ∈ Finset.range G.phi, ∑ j2 ∈ Finset.range G.phi, if Q j1 j2 then f t1 j1 * g t2 j2 else 0 else 0) ≤
        conv2DGrp G f g nA nB t jMod) := by
    intro t _ k hk jMod
    have hk3 : k / (s1 * s2) < G.m3 := Nat.div_lt_of_lt_mul hk
    have hjMod_lt : jMod < G.phi := by
      dsimp only [jMod]; rw [hG.2.2.2.2.1]
      have h1 := Nat.mod_lt (k % s1) hm1; have h2 := Nat.mod_lt ((k / s1) % s2) hm2
      have ha : (k / s1) % s2 % G.m2 + G.m2 * (k / (s1 * s2)) < G.m2 * G.m3 := by
        have hle : G.m2 * (k / (s1 * s2) + 1) ≤ G.m2 * G.m3 := Nat.mul_le_mul_left G.m2 (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle; omega
      have hb : k % s1 % G.m1 + G.m1 * ((k / s1) % s2 % G.m2 + G.m2 * (k / (s1 * s2))) < G.m1 * (G.m2 * G.m3) := by
        have hle : G.m1 * ((k / s1) % s2 % G.m2 + G.m2 * (k / (s1 * s2)) + 1) ≤ G.m1 * (G.m2 * G.m3) := Nat.mul_le_mul_left G.m1 (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle; omega
      rwa [Nat.mul_assoc]
    refine ⟨hjMod_lt, fun Q _ hQ => ?_⟩
    unfold conv2DGrp
    refine Finset.sum_le_sum fun t1 _ => Finset.sum_le_sum fun t2 _ => ?_
    split_ifs
    · refine Finset.sum_le_sum fun j1 hj1 => Finset.sum_le_sum fun j2 hj2 => ?_
      by_cases hq : Q j1 j2
      · rw [if_pos hq, if_pos (hQ j1 (Finset.mem_range.mp hj1) j2 (Finset.mem_range.mp hj2) hq)]
      · rw [if_neg hq]; exact Nat.zero_le _
    · exact le_rfl
  have hc0_lt : ∀ t < 2 ^ D, ∀ k < M, c0 t k < 2 ^ 32 := fun t ht k hk => by
    rw [hc0_eq t k hk]
    obtain ⟨hj_lt, hle⟩ := hsum_le_conv t ht k hk
    have hle' := hle (fun j1 j2 => grpC1 G j1 + grpC1 G j2 = k % s1 ∧ grpC2 G j1 + grpC2 G j2 = (k / s1) % s2 ∧
        (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2)) (fun j1 _ j2 _ ⟨e1, e2, e3⟩ => by
      unfold grpAdd; rw [e1, e2, e3])
    exact lt_of_le_of_lt hle' (hconv_lt t ht _ hj_lt)
  have hraw : raw = packW S (2 ^ D) (fun t => packW 32 M (c0 t)) := by
    have hkr := kronMulFoldW_eq (wLane := 32) (phi := M) (D := D) (nA := nA) (nB := nB)
      (f := liftGrp G f) (g := liftGrp G g) (by decide) hM0 hc0_lt
    simpa only [S, show 2 * 32 * M = 64 * M by ring] using hkr
  -- Intermediate function after Step 1 (`c1` folded mod `m1`)!
  let c1 : ℕ → ℕ → ℕ := fun t k =>
    if k % s1 < G.m1 then
      ∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB,
        if t1 + t2 = t then
          ∑ j1 ∈ Finset.range G.phi, ∑ j2 ∈ Finset.range G.phi,
            if (grpC1 G j1 + grpC1 G j2) % G.m1 = k % s1 ∧ grpC2 G j1 + grpC2 G j2 = (k / s1) % s2 ∧
               (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2) then f t1 j1 * g t2 j2 else 0
        else 0
    else 0
  have hc1_lt : ∀ t < 2 ^ D, ∀ k < M, c1 t k < 2 ^ 32 := fun t ht k hk => by
    dsimp only [c1]; split_ifs with hc
    · obtain ⟨hj_lt, hle⟩ := hsum_le_conv t ht k hk
      have hle' := hle (fun j1 j2 => (grpC1 G j1 + grpC1 G j2) % G.m1 = k % s1 ∧ grpC2 G j1 + grpC2 G j2 = (k / s1) % s2 ∧
          (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2)) (fun j1 _ j2 _ ⟨e1, e2, e3⟩ => by
        unfold grpAdd; rw [e1, e2, e3, Nat.mod_eq_of_lt hc])
      exact lt_of_le_of_lt hle' (hconv_lt t ht _ hj_lt)
    · decide
  -- Prove Step 1 transforms `packW S (2^D) (packW 32 M c0)` into `packW S (2^D) (packW 32 M c1)`!
  unfold foldGrp mkFoldGrpMasks; dsimp only; rw [hraw]
  set x1 := if Nat.blt 1 G.m1 = true then
      forceNat (Nat.land (packW S (2 ^ D) fun t => packW 32 M (c0 t))
        (if Nat.blt 1 G.m1 = true then repK D (packW 32 M fun k => if Nat.blt (k % s1) G.m1 then 0xffffffff else 0) S else 0)) fun lo =>
      forceNat (Nat.shiftRight (Nat.land (packW S (2 ^ D) fun t => packW 32 M (c0 t))
        (if Nat.blt 1 G.m1 = true then repK D (packW 32 M fun k => if Nat.blt (k % s1) G.m1 then 0 else 0xffffffff) S else 0)) (Nat.mul 32 G.m1)) fun hi =>
      Nat.add lo hi
    else packW S (2 ^ D) fun t => packW 32 M (c0 t)
  have hx1_eq : x1 = packW S (2 ^ D) (fun t => packW 32 M (c1 t)) := by
    by_cases h1gt : 1 < G.m1
    · have hb1 : Nat.blt 1 G.m1 = true := Nat.blt_eq.mpr h1gt
      have hs1_eq : s1 = 2 * G.m1 - 1 := by dsimp [s1, grpStr1]; rw [if_neg (by omega)]
      have hdm1 : G.m1 < M := by
        have h1 : 1 ≤ s2 * G.m3 := Nat.mul_pos hs2_ge.2 hm3
        have h2 : s1 ≤ s1 * (s2 * G.m3) := Nat.le_mul_of_pos_right s1 h1
        change G.m1 < s1 * s2 * G.m3; rw [Nat.mul_assoc]; omega
      dsimp only [x1]; simp only [hb1, ite_true, forceNat_eq]
      have hP1 : ∀ k < M, Nat.blt (k % s1) G.m1 = false → G.m1 ≤ k ∧ Nat.blt ((k - G.m1) % s1) G.m1 = true := by
        intro k _ hf
        have hge : G.m1 ≤ k % s1 := by
          by_contra hlt; have := Nat.blt_eq.mpr (by omega : k % s1 < G.m1); rw [this] at hf; exact Bool.noConfusion hf
        have hlt_s1 : k % s1 < s1 := Nat.mod_lt k hs1_ge.2
        have hdm := Nat.div_add_mod k s1
        have hsub : k - G.m1 = s1 * (k / s1) + (k % s1 - G.m1) := by omega
        refine ⟨by omega, Nat.blt_eq.mpr ?_⟩
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have hstep1_eq : ∀ t < 2 ^ D, ∀ k < M,
          (if Nat.blt (k % s1) G.m1 = true then
            c0 t k + (if k + G.m1 < M ∧ Nat.blt ((k + G.m1) % s1) G.m1 = false then c0 t (k + G.m1) else 0)
           else 0) = c1 t k := by
        intro t _ k hk
        by_cases hlt1 : k % s1 < G.m1
        · simp only [Nat.blt_eq.mpr hlt1, ite_true, c1, hlt1]
          rw [hc0_eq t k hk]
          have hdm := Nat.div_add_mod k s1
          by_cases hlt2 : k % s1 + G.m1 < s1
          · have hk_add_lt : k + G.m1 < M := by
              have hdiv_lt : k / s1 < s2 * G.m3 := by
                apply Nat.div_lt_of_lt_mul; change k < s1 * s2 * G.m3 at hk; rwa [Nat.mul_assoc] at hk
              have h1 : s1 * (k / s1 + 1) ≤ s1 * (s2 * G.m3) := Nat.mul_le_mul_left s1 (by omega)
              rw [Nat.mul_add, Nat.mul_one] at h1; change k + G.m1 < s1 * s2 * G.m3; rw [Nat.mul_assoc]; omega
            have hadd_eq : k + G.m1 = s1 * (k / s1) + (k % s1 + G.m1) := by omega
            have hmod_a : (k + G.m1) % s1 = k % s1 + G.m1 := by rw [hadd_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
            have hdiv_a : (k + G.m1) / s1 = k / s1 := by rw [hadd_eq, Nat.mul_add_div hs1_ge.2, Nat.div_eq_of_lt hlt2, Nat.add_zero]
            have hdiv12_a : (k + G.m1) / (s1 * s2) = k / (s1 * s2) := by rw [← Nat.div_div_eq_div_mul, hdiv_a, Nat.div_div_eq_div_mul]
            have hbf : Nat.blt ((k + G.m1) % s1) G.m1 = false := by
              cases hb : Nat.blt ((k + G.m1) % s1) G.m1 with | false => rfl | true => have := Nat.blt_eq.mp hb; omega
            rw [if_pos ⟨hk_add_lt, hbf⟩, hc0_eq t (k + G.m1) hk_add_lt, hmod_a, hdiv_a, hdiv12_a]
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t1 _ => ?_
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t2 _ => ?_
            split_ifs
            · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j1 hj1 => ?_
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j2 hj2 => ?_
              have ha1 := (grpC_bounds hG (Finset.mem_range.mp hj1)).1
              have hb1' := (grpC_bounds hG (Finset.mem_range.mp hj2)).1
              set u := grpC1 G j1 + grpC1 G j2
              have hu_lt : u < 2 * G.m1 - 1 := by omega
              have hmod_u : u % G.m1 = k % s1 ↔ u = k % s1 ∨ u = k % s1 + G.m1 := by
                by_cases hlm : u < G.m1
                · rw [Nat.mod_eq_of_lt hlm]; omega
                · have hmod' : u % G.m1 = u - G.m1 := by
                    have : (u - G.m1) + G.m1 = u := by omega
                    conv_lhs => rw [← this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod']; omega
              by_cases hrest : grpC2 G j1 + grpC2 G j2 = (k / s1) % s2 ∧ (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2)
              · by_cases hu1 : u = k % s1
                · have hu2 : u ≠ k % s1 + G.m1 := by omega
                  have hm1' : u % G.m1 = k % s1 := hmod_u.mpr (Or.inl hu1)
                  rw [if_pos ⟨hu1, hrest⟩, if_neg (fun h => hu2 h.1), if_pos ⟨hm1', hrest⟩, Nat.add_zero]
                · by_cases hu2 : u = k % s1 + G.m1
                  · have hm2' : u % G.m1 = k % s1 := hmod_u.mpr (Or.inr hu2)
                    rw [if_neg (fun h => hu1 h.1), if_pos ⟨hu2, hrest⟩, if_pos ⟨hm2', hrest⟩, Nat.zero_add]
                  · have hu3 : u % G.m1 ≠ k % s1 := fun h => by rcases hmod_u.mp h with h' | h' <;> [exact hu1 h'; exact hu2 h']
                    rw [if_neg (fun h => hu1 h.1), if_neg (fun h => hu2 h.1), if_neg (fun h => hu3 h.1), Nat.add_zero]
              · simp [hrest]
            · rfl
          · have hk_eq_m1 : k % s1 = G.m1 - 1 := by omega
            have hnot_cond : ¬ (k + G.m1 < M ∧ Nat.blt ((k + G.m1) % s1) G.m1 = false) := by
              intro ⟨_, hbf⟩
              have hadd_eq : k + G.m1 = s1 * (k / s1 + 1) + 0 := by rw [Nat.mul_add, Nat.mul_one]; omega
              have hmod0 : (k + G.m1) % s1 = 0 := by rw [hadd_eq, Nat.mul_add_mod, Nat.zero_mod]
              rw [hmod0, Nat.blt_eq.mpr hm1] at hbf; exact Bool.noConfusion hbf
            rw [if_neg hnot_cond, Nat.add_zero]
            refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
            split_ifs
            · refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun j2 hj2 => ?_
              have ha1 := (grpC_bounds hG (Finset.mem_range.mp hj1)).1
              have hb1' := (grpC_bounds hG (Finset.mem_range.mp hj2)).1
              set u := grpC1 G j1 + grpC1 G j2
              have hmod_u : u % G.m1 = k % s1 ↔ u = k % s1 := by
                by_cases hlm : u < G.m1
                · rw [Nat.mod_eq_of_lt hlm]
                · have hmod' : u % G.m1 = u - G.m1 := by
                    have : (u - G.m1) + G.m1 = u := by omega
                    conv_lhs => rw [← this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod']; omega
              by_cases hu : u = k % s1
              · have hm' : u % G.m1 = k % s1 := hmod_u.mpr hu
                by_cases hrest : grpC2 G j1 + grpC2 G j2 = (k / s1) % s2 ∧ (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2)
                · rw [if_pos ⟨hu, hrest⟩, if_pos ⟨hm', hrest⟩]
                · rw [if_neg (fun h => hrest h.2), if_neg (fun h => hrest h.2)]
              · have hm' : u % G.m1 ≠ k % s1 := fun h => hu (hmod_u.mp h)
                rw [if_neg (fun h => hu h.1), if_neg (fun h => hm' h.1)]
            · rfl
        · have hbf : Nat.blt (k % s1) G.m1 = false := by
            cases hb : Nat.blt (k % s1) G.m1 with | false => rfl | true => exact absurd (Nat.blt_eq.mp hb) hlt1
          simp [hbf, c1, hlt1]
      have hfs := packW32_fold_step (M := M) (D := D) (delta := G.m1) (P := fun k => Nat.blt (k % s1) G.m1) (h := c0)
        hM0 hdm1 hP1 hc0_lt (fun t ht k hk hPk => by
          have := hstep1_eq t ht k hk; rw [if_pos hPk] at this; rw [this]; exact hc1_lt t ht k hk)
      dsimp only at hfs
      change ((packW S (2 ^ D) (fun t => packW 32 M (c0 t)) &&& repK D (packW 32 M fun k => if Nat.blt (k % s1) G.m1 then 2 ^ 32 - 1 else 0) S) +
        ((packW S (2 ^ D) (fun t => packW 32 M (c0 t)) &&& repK D (packW 32 M fun k => if Nat.blt (k % s1) G.m1 then 0 else 2 ^ 32 - 1) S) >>> (32 * G.m1))) = _
      rw [hfs]; unfold packW; refine Finset.sum_congr rfl fun t ht => congrArg (· * _) ?_
      refine Finset.sum_congr rfl fun k hk => congrArg (· * _) (hstep1_eq t (Finset.mem_range.mp ht) k (Finset.mem_range.mp hk))
    · have hm1_1 : G.m1 = 1 := by omega
      have hs1_1 : s1 = 1 := by dsimp [s1, grpStr1]; simp [hm1_1]
      have hbf : Nat.blt 1 G.m1 = false := by rw [hm1_1]; rfl
      dsimp only [x1]; simp only [hbf, Bool.false_eq_true, ite_false]
      unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
      refine Finset.sum_congr rfl fun k hk => congrArg (· * _) ?_
      rw [hc0_eq t k (Finset.mem_range.mp hk)]; dsimp only [c1]
      rw [hs1_1, hm1_1, Nat.mod_one, if_pos (by decide : 0 < 1)]
      refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
      split_ifs
      · refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun j2 hj2 => ?_
        have ha1 := (grpC_bounds hG (Finset.mem_range.mp hj1)).1
        have hb1' := (grpC_bounds hG (Finset.mem_range.mp hj2)).1
        rw [hm1_1] at ha1 hb1'; have e1 : grpC1 G j1 = 0 := by omega
        have e2 : grpC1 G j2 = 0 := by omega
        simp [e1, e2]
      · rfl
  -- Now Step 2 transforms `x1` into `liftGrp G (conv2DGrp G f g nA nB)`!
  change (if Nat.blt 1 G.m2 = true then
      forceNat (Nat.land x1 (if Nat.blt 1 G.m2 = true then repK D (packW 32 M fun k => if Nat.blt ((k / s1) % s2) G.m2 then 0xffffffff else 0) S else 0)) fun lo =>
      forceNat (Nat.shiftRight (Nat.land x1 (if Nat.blt 1 G.m2 = true then repK D (packW 32 M fun k => if Nat.blt ((k / s1) % s2) G.m2 then 0 else 0xffffffff) S else 0)) (Nat.mul 32 (Nat.mul s1 G.m2))) fun hi =>
      Nat.add lo hi
    else x1) = _
  rw [hx1_eq]
  -- Helper: canonical `c2` equals `liftGrp G (conv2DGrp G f g nA nB)`!
  have hlift_eq : ∀ t k, k < M →
      (if k % s1 < G.m1 ∧ (k / s1) % s2 < G.m2 then
        ∑ t1 ∈ Finset.range nA, ∑ t2 ∈ Finset.range nB,
          if t1 + t2 = t then
            ∑ j1 ∈ Finset.range G.phi, ∑ j2 ∈ Finset.range G.phi,
              if (grpC1 G j1 + grpC1 G j2) % G.m1 = k % s1 ∧ (grpC2 G j1 + grpC2 G j2) % G.m2 = (k / s1) % s2 ∧
                 (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2) then f t1 j1 * g t2 j2 else 0
          else 0
      else 0) = liftGrp G (conv2DGrp G f g nA nB) t k := by
    intro t k hk
    have hk3 : k / (s1 * s2) < G.m3 := Nat.div_lt_of_lt_mul hk
    unfold liftGrp grpIsCanon; dsimp only
    by_cases hc : k % s1 < G.m1 ∧ (k / s1) % s2 < G.m2
    · rw [if_pos hc]
      have hcan : (Nat.blt (k % s1) G.m1 && Nat.blt ((k / s1) % s2) G.m2 && Nat.blt (k / (s1 * s2)) G.m3) = true := by
        simp only [Bool.and_eq_true, Nat.blt_eq]; exact ⟨hc, hk3⟩
      rw [if_pos hcan]; unfold conv2DGrp
      refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
      split_ifs
      · refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
        have hcoJ := grp_coords_of_pack (a := k % s1) (b := (k / s1) % s2) (c := k / (s1 * s2)) hc.1 hc.2
        have hcoA := grpAdd_coords hG j1 j2
        have hiff : ((grpC1 G j1 + grpC1 G j2) % G.m1 = k % s1 ∧ (grpC2 G j1 + grpC2 G j2) % G.m2 = (k / s1) % s2 ∧
            (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2)) ↔ grpAdd G j1 j2 = grpJOfK G k := by
          constructor
          · rintro ⟨e1, e2, e3⟩; unfold grpAdd grpJOfK; dsimp only [s1, s2] at e1 e2 e3 ⊢; rw [e1, e2, e3]
          · intro he
            have h1 : grpC1 G (grpAdd G j1 j2) = grpC1 G (grpJOfK G k) := congrArg (grpC1 G) he
            have h2 : grpC2 G (grpAdd G j1 j2) = grpC2 G (grpJOfK G k) := congrArg (grpC2 G) he
            have h3 : grpC3 G (grpAdd G j1 j2) = grpC3 G (grpJOfK G k) := congrArg (grpC3 G) he
            unfold grpC1 grpJOfK at h1; unfold grpC2 grpJOfK at h2; unfold grpC3 grpJOfK at h3
            dsimp only at h1 h2 h3
            rw [hcoJ.1] at h1; rw [hcoJ.2.1] at h2; rw [hcoJ.2.2] at h3
            exact ⟨hcoA.1.symm.trans h1, hcoA.2.1.symm.trans h2, hcoA.2.2.symm.trans h3⟩
        by_cases hcond : grpAdd G j1 j2 = grpJOfK G k
        · rw [if_pos (hiff.mpr hcond), if_pos hcond]
        · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
      · rfl
    · rw [if_neg hc]
      have hncan : (Nat.blt (k % s1) G.m1 && Nat.blt ((k / s1) % s2) G.m2 && Nat.blt (k / (s1 * s2)) G.m3) = false := by
        cases h : (Nat.blt (k % s1) G.m1 && Nat.blt ((k / s1) % s2) G.m2 && Nat.blt (k / (s1 * s2)) G.m3) with
        | false => rfl
        | true => simp only [Bool.and_eq_true, Nat.blt_eq] at h; exact absurd h.1 hc
      rw [if_neg (by rw [hncan]; decide)]
  by_cases h2gt : 1 < G.m2
  · have hb2 : Nat.blt 1 G.m2 = true := Nat.blt_eq.mpr h2gt
    have hs2_eq : s2 = 2 * G.m2 - 1 := by dsimp [s2, grpStr2]; rw [if_neg (by omega)]
    have hdm2 : s1 * G.m2 < M := by
      have h1 : s1 * G.m2 < s1 * s2 := Nat.mul_lt_mul_of_pos_left (by omega) hs1_ge.2
      have h2 : s1 * s2 ≤ s1 * s2 * G.m3 := Nat.le_mul_of_pos_right (s1 * s2) hm3
      change s1 * G.m2 < s1 * s2 * G.m3; omega
    simp only [hb2, ite_true, forceNat_eq]
    have hP2 : ∀ k < M, Nat.blt ((k / s1) % s2) G.m2 = false → s1 * G.m2 ≤ k ∧ Nat.blt (((k - s1 * G.m2) / s1) % s2) G.m2 = true := by
      intro k _ hf
      have hge : G.m2 ≤ (k / s1) % s2 := by
        by_contra hlt; have := Nat.blt_eq.mpr (by omega : (k / s1) % s2 < G.m2); rw [this] at hf; exact Bool.noConfusion hf
      have hlt_s2 : (k / s1) % s2 < s2 := Nat.mod_lt _ hs2_ge.2
      have hdm1 := Nat.div_add_mod k s1; have hdm2' := Nat.div_add_mod (k / s1) s2
      have hle_k : s1 * G.m2 ≤ k := le_trans (Nat.mul_le_mul_left s1 (by omega : G.m2 ≤ k / s1)) (by omega)
      have hsub_div : (k - s1 * G.m2) / s1 = k / s1 - G.m2 := by
        have hle1 : s1 * G.m2 ≤ s1 * (k / s1) := Nat.mul_le_mul_left s1 (by omega)
        have hk' : k = s1 * (k / s1 - G.m2) + k % s1 + s1 * G.m2 := by
          have := Nat.mul_sub s1 (k / s1) G.m2; omega
        have heq : k - s1 * G.m2 = s1 * (k / s1 - G.m2) + k % s1 := by omega
        rw [heq, Nat.mul_add_div hs1_ge.2, Nat.div_eq_of_lt (Nat.mod_lt k hs1_ge.2), Nat.add_zero]
      refine ⟨hle_k, Nat.blt_eq.mpr ?_⟩
      rw [hsub_div]
      have hsub2 : k / s1 - G.m2 = s2 * (k / s1 / s2) + ((k / s1) % s2 - G.m2) := by omega
      rw [hsub2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    have hstep2_eq : ∀ t < 2 ^ D, ∀ k < M,
        (if Nat.blt ((k / s1) % s2) G.m2 = true then
          c1 t k + (if k + s1 * G.m2 < M ∧ Nat.blt (((k + s1 * G.m2) / s1) % s2) G.m2 = false then c1 t (k + s1 * G.m2) else 0)
         else 0) = liftGrp G (conv2DGrp G f g nA nB) t k := by
      intro t _ k hk
      rw [← hlift_eq t k hk]
      by_cases hlt2 : (k / s1) % s2 < G.m2
      · simp only [Nat.blt_eq.mpr hlt2, ite_true]
        by_cases hlt1 : k % s1 < G.m1
        · conv_rhs => rw [if_pos ⟨hlt1, hlt2⟩]
          have hmod1_a : (k + s1 * G.m2) % s1 = k % s1 := Nat.add_mul_mod_self_left k s1 G.m2
          have hdiv1_a : (k + s1 * G.m2) / s1 = k / s1 + G.m2 := by rw [Nat.add_mul_div_left k G.m2 hs1_ge.2]
          by_cases hsum2 : (k / s1) % s2 + G.m2 < s2
          · have hk_add_lt : k + s1 * G.m2 < M := by
              have hd2 := Nat.div_add_mod (k / s1) s2; have hd1 := Nat.div_add_mod k s1
              have hq3_lt : k / s1 / s2 < G.m3 := by
                rw [Nat.div_div_eq_div_mul]; exact Nat.div_lt_of_lt_mul hk
              have hdiv_lt : k / s1 + G.m2 < s2 * G.m3 := by
                have hle : s2 * (k / s1 / s2 + 1) ≤ s2 * G.m3 := Nat.mul_le_mul_left s2 (by omega)
                rw [Nat.mul_add, Nat.mul_one] at hle; omega
              have hle2 : s1 * (k / s1 + G.m2 + 1) ≤ s1 * (s2 * G.m3) := Nat.mul_le_mul_left s1 (by omega)
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hle2
              have hrm := Nat.mod_lt k hs1_ge.2
              change k + s1 * G.m2 < s1 * s2 * G.m3; rw [Nat.mul_assoc]; omega
            have hd2 := Nat.div_add_mod (k / s1) s2
            have hadd2_eq : k / s1 + G.m2 = s2 * (k / s1 / s2) + ((k / s1) % s2 + G.m2) := by omega
            have hmod2_a : ((k + s1 * G.m2) / s1) % s2 = (k / s1) % s2 + G.m2 := by
              rw [hdiv1_a, hadd2_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum2]
            have hdiv12_a : (k + s1 * G.m2) / (s1 * s2) = k / (s1 * s2) := by
              rw [← Nat.div_div_eq_div_mul, hdiv1_a, hadd2_eq, Nat.mul_add_div hs2_ge.2, Nat.div_eq_of_lt hsum2, Nat.add_zero, Nat.div_div_eq_div_mul]
            have hbf : Nat.blt (((k + s1 * G.m2) / s1) % s2) G.m2 = false := by
              cases hb : Nat.blt (((k + s1 * G.m2) / s1) % s2) G.m2 with | false => rfl | true => have := Nat.blt_eq.mp hb; omega
            rw [if_pos ⟨hk_add_lt, hbf⟩]; dsimp only [c1]
            rw [if_pos hlt1, hmod1_a, if_pos hlt1, hmod2_a, hdiv12_a]
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t1 _ => ?_
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t2 _ => ?_
            split_ifs
            · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j1 hj1 => ?_
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j2 hj2 => ?_
              have ha2 := (grpC_bounds hG (Finset.mem_range.mp hj1)).2.1
              have hb2' := (grpC_bounds hG (Finset.mem_range.mp hj2)).2.1
              set u := grpC2 G j1 + grpC2 G j2
              have hmod_u : u % G.m2 = (k / s1) % s2 ↔ u = (k / s1) % s2 ∨ u = (k / s1) % s2 + G.m2 := by
                by_cases hlm : u < G.m2
                · rw [Nat.mod_eq_of_lt hlm]; omega
                · have hmod' : u % G.m2 = u - G.m2 := by
                    have : (u - G.m2) + G.m2 = u := by omega
                    conv_lhs => rw [← this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod']; omega
              by_cases hrest : (grpC1 G j1 + grpC1 G j2) % G.m1 = k % s1 ∧ (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2)
              · by_cases hu1 : u = (k / s1) % s2
                · have hu2 : u ≠ (k / s1) % s2 + G.m2 := by omega
                  have hm1' : u % G.m2 = (k / s1) % s2 := hmod_u.mpr (Or.inl hu1)
                  rw [if_pos ⟨hrest.1, hu1, hrest.2⟩, if_neg (fun h => hu2 h.2.1), if_pos ⟨hrest.1, hm1', hrest.2⟩, Nat.add_zero]
                · by_cases hu2 : u = (k / s1) % s2 + G.m2
                  · have hm2' : u % G.m2 = (k / s1) % s2 := hmod_u.mpr (Or.inr hu2)
                    rw [if_neg (fun h => hu1 h.2.1), if_pos ⟨hrest.1, hu2, hrest.2⟩, if_pos ⟨hrest.1, hm2', hrest.2⟩, Nat.zero_add]
                  · have hu3 : u % G.m2 ≠ (k / s1) % s2 := fun h => by rcases hmod_u.mp h with h' | h' <;> [exact hu1 h'; exact hu2 h']
                    rw [if_neg (fun h => hu1 h.2.1), if_neg (fun h => hu2 h.2.1), if_neg (fun h => hu3 h.2.1), Nat.add_zero]
              · rw [if_neg (fun h => hrest ⟨h.1, h.2.2⟩), if_neg (fun h => hrest ⟨h.1, h.2.2⟩), if_neg (fun h => hrest ⟨h.1, h.2.2⟩), Nat.add_zero]
            · rfl
          · have hnot_cond : ¬ (k + s1 * G.m2 < M ∧ Nat.blt (((k + s1 * G.m2) / s1) % s2) G.m2 = false) := by
              intro ⟨_, hbf⟩
              have hd2 := Nat.div_add_mod (k / s1) s2
              have hadd2 : k / s1 + G.m2 = s2 * (k / s1 / s2 + 1) + 0 := by rw [Nat.mul_add, Nat.mul_one]; omega
              have hmod0 : ((k + s1 * G.m2) / s1) % s2 = 0 := by rw [hdiv1_a, hadd2, Nat.mul_add_mod, Nat.zero_mod]
              rw [hmod0, Nat.blt_eq.mpr hm2] at hbf; exact Bool.noConfusion hbf
            rw [if_neg hnot_cond, Nat.add_zero]; dsimp only [c1]; rw [if_pos hlt1]
            refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
            split_ifs
            · refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun j2 hj2 => ?_
              have ha2 := (grpC_bounds hG (Finset.mem_range.mp hj1)).2.1
              have hb2' := (grpC_bounds hG (Finset.mem_range.mp hj2)).2.1
              set u := grpC2 G j1 + grpC2 G j2
              have hmod_u : u % G.m2 = (k / s1) % s2 ↔ u = (k / s1) % s2 := by
                by_cases hlm : u < G.m2
                · rw [Nat.mod_eq_of_lt hlm]
                · have hmod' : u % G.m2 = u - G.m2 := by
                    have : (u - G.m2) + G.m2 = u := by omega
                    conv_lhs => rw [← this]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod']; omega
              by_cases hu : u = (k / s1) % s2
              · have hm' : u % G.m2 = (k / s1) % s2 := hmod_u.mpr hu
                by_cases hrest : (grpC1 G j1 + grpC1 G j2) % G.m1 = k % s1 ∧ (grpC3 G j1 + grpC3 G j2) % G.m3 = k / (s1 * s2)
                · rw [if_pos ⟨hrest.1, hu, hrest.2⟩, if_pos ⟨hrest.1, hm', hrest.2⟩]
                · rw [if_neg (fun h => hrest ⟨h.1, h.2.2⟩), if_neg (fun h => hrest ⟨h.1, h.2.2⟩)]
              · have hm' : u % G.m2 ≠ (k / s1) % s2 := fun h => hu (hmod_u.mp h)
                rw [if_neg (fun h => hu h.2.1), if_neg (fun h => hm' h.2.1)]
            · rfl
        · have hmod1_a : (k + s1 * G.m2) % s1 = k % s1 := Nat.add_mul_mod_self_left k s1 G.m2
          dsimp only [c1]; simp [hlt1, hmod1_a]
      · have hbf : Nat.blt ((k / s1) % s2) G.m2 = false := by
          cases hb : Nat.blt ((k / s1) % s2) G.m2 with | false => rfl | true => exact absurd (Nat.blt_eq.mp hb) hlt2
        simp [hbf, hlt2]
    have hfs := packW32_fold_step (M := M) (D := D) (delta := s1 * G.m2) (P := fun k => Nat.blt ((k / s1) % s2) G.m2) (h := c1)
      hM0 hdm2 hP2 hc1_lt (fun t ht k hk hPk => by
        have := hstep2_eq t ht k hk; rw [if_pos hPk] at this; rw [this]
        unfold liftGrp; split_ifs with hcan
        · exact hconv_lt t ht _ (grpKIdx_grpJOfK hG hcan).2
        · decide)
    dsimp only at hfs
    change ((packW S (2 ^ D) (fun t => packW 32 M (c1 t)) &&& repK D (packW 32 M fun k => if Nat.blt ((k / s1) % s2) G.m2 then 2 ^ 32 - 1 else 0) S) +
      ((packW S (2 ^ D) (fun t => packW 32 M (c1 t)) &&& repK D (packW 32 M fun k => if Nat.blt ((k / s1) % s2) G.m2 then 0 else 2 ^ 32 - 1) S) >>> (32 * (s1 * G.m2)))) = _
    rw [hfs]; unfold packW; refine Finset.sum_congr rfl fun t ht => congrArg (· * _) ?_
    refine Finset.sum_congr rfl fun k hk => congrArg (· * _) (hstep2_eq t (Finset.mem_range.mp ht) k (Finset.mem_range.mp hk))
  · have hm2_1 : G.m2 = 1 := by omega
    have hs2_1 : s2 = 1 := by dsimp [s2, grpStr2]; simp [hm2_1]
    have hbf : Nat.blt 1 G.m2 = false := by rw [hm2_1]; rfl
    simp only [hbf, Bool.false_eq_true, ite_false]
    unfold packW; refine Finset.sum_congr rfl fun t _ => congrArg (· * _) ?_
    refine Finset.sum_congr rfl fun k hk => congrArg (· * _) ?_
    rw [← hlift_eq t k (Finset.mem_range.mp hk)]; dsimp only [c1]
    rw [hs2_1, hm2_1, Nat.mod_one]
    by_cases hlt1 : k % s1 < G.m1
    · simp only [hlt1, show 0 < 1 by decide, and_self, ite_true]
      refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
      split_ifs
      · refine Finset.sum_congr rfl fun j1 hj1 => Finset.sum_congr rfl fun j2 hj2 => ?_
        have ha2 := (grpC_bounds hG (Finset.mem_range.mp hj1)).2.1
        have hb2' := (grpC_bounds hG (Finset.mem_range.mp hj2)).2.1
        rw [hm2_1] at ha2 hb2'; have e1 : grpC2 G j1 = 0 := by omega
        have e2 : grpC2 G j2 = 0 := by omega
        simp [e1, e2]
      · rfl
    · simp [hlt1]

/-! ### Part 5A: `packW64_topMask_zero`, `unpack16to64`, `unpack32to64`, and 3-Level `BufCursorW` -/

theorem packW64_topMask_zero {phi d_phi L b : ℕ} {f : ℕ → ℕ → ℕ}
    (hphi0 : 0 < phi) (hphi : phi ≤ 2 ^ d_phi) (hb : b ≤ 64)
    (hf : ∀ t < L, ∀ j < phi, f t j < 2 ^ 64)
    {M : ℕ} (hM : M = packW (64 * phi) L (fun _ => packW 64 phi (fun _ => 2 ^ 64 - 2 ^ b)))
    (hzero : (packW (64 * phi) L (fun t => packW 64 phi (f t)) &&& M) = 0) :
    ∀ t < L, ∀ j < phi, f t j < 2 ^ b := by
  intro t ht j hj
  rw [hM] at hzero
  have h1 : ∀ k < L, packW 64 phi (f k) < 2 ^ (64 * phi) := fun k hk => packW_lt (hf k hk)
  have h2 : ∀ k < L, packW 64 phi (fun _ => 2 ^ 64 - 2 ^ b) < 2 ^ (64 * phi) := fun _ _ =>
    packW_lt (fun _ _ => Nat.sub_lt (by decide) (by positivity))
  have hhi0 : ∀ i, b ≤ i → (f t j).testBit i = false := by
    intro i hi
    by_cases hi64 : i < 64
    · have hbit := congrArg (fun n => n.testBit (64 * phi * t + (64 * j + i))) hzero
      rw [Nat.testBit_and, Nat.zero_testBit] at hbit
      have hj_lt : 64 * j + i < 64 * phi := by omega
      have htb_lhs : (packW (64 * phi) L (fun k => packW 64 phi (f k))).testBit (64 * phi * t + (64 * j + i)) =
          (f t j).testBit i := by
        symm
        rw [← packW_get (w := 64) (L := phi) hj (hf t ht),
          ← packW_get (w := 64 * phi) (L := L) ht h1,
          Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hi64, Bool.and_true,
          Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hj_lt, Bool.and_true]
      have htb_rhs : (packW (64 * phi) L (fun _ => packW 64 phi (fun _ => 2 ^ 64 - 2 ^ b))).testBit (64 * phi * t + (64 * j + i)) = true := by
        have hmask_tb : (2 ^ 64 - 2 ^ b).testBit i = true := by
          have hsub : 2 ^ 64 - 2 ^ b = (2 ^ (64 - b) - 1) * 2 ^ b := by
            rw [Nat.sub_mul, Nat.one_mul, ← pow_add, Nat.sub_add_cancel hb]
          rw [hsub, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_true hi, Bool.true_and,
            Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
        have h1p := packW_get (w := 64 * phi) (L := L) ht h2
        have h2p := packW_get (w := 64) (L := phi) hj (fun _ _ => Nat.sub_lt (by decide) (by positivity) : ∀ k < phi, 2 ^ 64 - 2 ^ b < 2 ^ 64)
        rw [← hmask_tb]; conv_rhs => rw [← h2p, ← h1p]
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, decide_eq_true hi64, Bool.and_true,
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

/-- Unpack a single bin `packW 16 phi g` into `packW 64 phi g` in `2 * log2(phi)` bit ops (short-circuits on `0`!). -/
noncomputable def unpack16to64 (sp16 sp32 : List (ℕ × ℕ × ℕ)) (v : ℕ) : ℕ :=
  if Nat.beq v 0 then 0
  else forceNat (spreadLanePre sp16 v) fun t => spreadLanePre sp32 t

/-- Unpack a single bin `packW 32 phi g` into `packW 64 phi g` in `log2(phi)` bit ops (short-circuits on `0`!). -/
noncomputable def unpack32to64 (sp32 : List (ℕ × ℕ × ℕ)) (v : ℕ) : ℕ :=
  if Nat.beq v 0 then 0
  else spreadLanePre sp32 v

theorem unpack16to64_eq {phi d_phi : ℕ} {g : ℕ → ℕ}
    (hphi0 : 0 < phi) (hdphi : phi ≤ 2 ^ d_phi)
    (hg : ∀ j < phi, g j < 2 ^ 16) :
    unpack16to64 (mkLaneSpread 16 0 (64 * phi) phi d_phi) (mkLaneSpread 32 0 (64 * phi) phi d_phi)
      (packW 16 phi g) = packW 64 phi g := by
  unfold unpack16to64
  by_cases hz : packW 16 phi g = 0
  · rw [hz]; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
    symm; unfold packW; apply Finset.sum_eq_zero; intro j hj
    have hgj := packW_get (w := 16) (L := phi) (Finset.mem_range.mp hj) hg
    rw [hz] at hgj; have : g j = 0 := by simpa using hgj.symm
    simp [this]
  · have hbf : Nat.beq (packW 16 phi g) 0 = false := by
      cases h : Nat.beq (packW 16 phi g) 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
    simp only [hbf, Bool.false_eq_true, ite_false, forceNat_eq]
    have hpk1 : ∀ (S : ℕ) (x : ℕ), packW S (2 ^ 0) (fun _ => x) = x := fun _ _ => by simp [packW]
    have h1 := spreadLanePre_eq (wLane := 16) (D := 0) (S := 64 * phi) (phi := phi) (d_phi := d_phi)
      (by decide) hphi0 hdphi (by omega) (f := fun _ => g) (fun _ _ j hj => hg j hj)
    have h2 := spreadLanePre_eq (wLane := 32) (D := 0) (S := 64 * phi) (phi := phi) (d_phi := d_phi)
      (by decide) hphi0 hdphi (by omega) (f := fun _ => g) (fun _ _ j hj => (hg j hj).trans (by decide))
    rw [hpk1, hpk1] at h1 h2
    rw [h1, h2]

theorem unpack32to64_eq {phi d_phi : ℕ} {g : ℕ → ℕ}
    (hphi0 : 0 < phi) (hdphi : phi ≤ 2 ^ d_phi)
    (hg : ∀ j < phi, g j < 2 ^ 32) :
    unpack32to64 (mkLaneSpread 32 0 (64 * phi) phi d_phi) (packW 32 phi g) = packW 64 phi g := by
  unfold unpack32to64
  by_cases hz : packW 32 phi g = 0
  · rw [hz]; simp only [show Nat.beq 0 0 = true from rfl, ite_true]
    symm; unfold packW; apply Finset.sum_eq_zero; intro j hj
    have hgj := packW_get (w := 32) (L := phi) (Finset.mem_range.mp hj) hg
    rw [hz] at hgj; have : g j = 0 := by simpa using hgj.symm
    simp [this]
  · have hbf : Nat.beq (packW 32 phi g) 0 = false := by
      cases h : Nat.beq (packW 32 phi g) 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
    simp only [hbf, Bool.false_eq_true, ite_false]
    have hpk1 : ∀ (S : ℕ) (x : ℕ), packW S (2 ^ 0) (fun _ => x) = x := fun _ _ => by simp [packW]
    have h2 := spreadLanePre_eq (wLane := 32) (D := 0) (S := 64 * phi) (phi := phi) (d_phi := d_phi)
      (by decide) hphi0 hdphi (by omega) (f := fun _ => g) (fun _ _ j hj => hg j hj)
    rwa [hpk1, hpk1] at h2

theorem peel_bits {x a b w : ℕ} :
    ((x >>> a) &&& allBits (b + w)) &&& allBits w = (x >>> a) &&& allBits w ∧
    (((x >>> a) &&& allBits (b + w)) >>> w) = (x >>> (a + w)) &&& allBits b := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [allBits_eq, allBits_eq, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < w
    · have hi2 : i < b + w := by omega
      simp [hi, hi2]
    · simp [hi]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [allBits_eq, allBits_eq, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    rw [show a + (w + i) = a + w + i by omega]
    by_cases hi : i < b
    · have hi2 : w + i < b + w := by omega
      simp [hi, hi2]
    · have hi2 : ¬ (w + i < b + w) := by omega
      simp [hi, hi2]

/-- Parameterized `64`-bin mini / `4096`-bin mega cursor over `packW (2*wLane*phi) nBins (fun t => packW wLane phi (f t))`,
    accumulating `cnt` and `wsum` in `64`-bit lanes with `vRaw == 0` fast-path! -/
structure BufCursorW where
  pos : ℕ
  cnt : ℕ
  wsum : ℕ
  mini : ℕ
  miniLeft : ℕ
  mega : ℕ
  megaLeft : ℕ
  rest : ℕ

def BufCursorWOK (wLane phi nBins : ℕ) (f : ℕ → ℕ → ℕ) (X : ℕ) (cur : BufCursorW) : Prop :=
  let S := 2 * wLane * phi
  cur.pos ≤ nBins ∧
  cur.cnt = packW 64 phi (fun j => ∑ t ∈ Finset.range cur.pos, f t j) ∧
  cur.wsum = packW 64 phi (fun j => ∑ t ∈ Finset.range cur.pos, t * f t j) ∧
  (∀ j < phi, (∑ t ∈ Finset.range cur.pos, f t j) < 2 ^ 38) ∧
  (∀ j < phi, (∑ t ∈ Finset.range cur.pos, t * f t j) < 2 ^ 62) ∧
  cur.mini = ((X >>> (cur.pos * S)) &&& allBits (cur.miniLeft * S)) ∧
  cur.mega = ((X >>> ((cur.pos + cur.miniLeft) * S)) &&& allBits (cur.megaLeft * 64 * S)) ∧
  cur.rest = (X >>> ((cur.pos + cur.miniLeft + cur.megaLeft * 64) * S))

theorem bufCursorWOK_init {wLane phi nBins : ℕ} {f : ℕ → ℕ → ℕ} {X : ℕ} :
    BufCursorWOK wLane phi nBins f X ⟨0, 0, 0, 0, 0, 0, 0, X⟩ := by
  refine ⟨Nat.zero_le _, by simp [packW], by simp [packW],
    fun _ _ => by simp, fun _ _ => by simp,
    by simp [allBits_eq], by simp [allBits_eq], by simp⟩

noncomputable def stepCursorAccW (mTop26_1 mTop2_1 : ℕ) (unpack : ℕ → ℕ) (pos cnt wsum vRaw : ℕ) : Option (ℕ × ℕ) :=
  if Nat.beq vRaw 0 then some (cnt, wsum)
  else
    forceNat (unpack vRaw) fun v =>
    forceNat (Nat.add cnt v) fun cnt' =>
    forceNat (Nat.add wsum (Nat.mul pos v)) fun wsum' =>
      if Nat.beq (Nat.land cnt' mTop26_1) 0 && Nat.beq (Nat.land wsum' mTop2_1) 0 then
        some (cnt', wsum')
      else none

noncomputable def stepCursor1W (S maskS mask64S mask4096S mTop26_1 mTop2_1 : ℕ) (unpack : ℕ → ℕ) (cur : BufCursorW) : Option BufCursorW :=
  if Nat.beq cur.miniLeft 0 then
    if Nat.beq cur.megaLeft 0 then
      forceNat (Nat.land cur.rest mask4096S) fun mega' =>
      forceNat (Nat.shiftRight cur.rest (Nat.mul 4096 S)) fun rest' =>
      forceNat (Nat.land mega' mask64S) fun mini' =>
      forceNat (Nat.shiftRight mega' (Nat.mul 64 S)) fun mega'' =>
      forceNat (Nat.land mini' maskS) fun vRaw =>
      match stepCursorAccW mTop26_1 mTop2_1 unpack cur.pos cur.cnt cur.wsum vRaw with
      | none => none
      | some (cnt', wsum') =>
        forceNat (Nat.add cur.pos 1) fun pos' =>
        forceNat (Nat.shiftRight mini' S) fun mini'' =>
          some ⟨pos', cnt', wsum', mini'', 63, mega'', 63, rest'⟩
    else
      forceNat (Nat.land cur.mega mask64S) fun mini' =>
      forceNat (Nat.shiftRight cur.mega (Nat.mul 64 S)) fun mega' =>
      forceNat (Nat.land mini' maskS) fun vRaw =>
      match stepCursorAccW mTop26_1 mTop2_1 unpack cur.pos cur.cnt cur.wsum vRaw with
      | none => none
      | some (cnt', wsum') =>
        forceNat (Nat.add cur.pos 1) fun pos' =>
        forceNat (Nat.shiftRight mini' S) fun mini'' =>
        forceNat (Nat.sub cur.megaLeft 1) fun mgL' =>
          some ⟨pos', cnt', wsum', mini'', 63, mega', mgL', cur.rest⟩
  else
    forceNat (Nat.land cur.mini maskS) fun vRaw =>
    match stepCursorAccW mTop26_1 mTop2_1 unpack cur.pos cur.cnt cur.wsum vRaw with
    | none => none
    | some (cnt', wsum') =>
      forceNat (Nat.add cur.pos 1) fun pos' =>
      forceNat (Nat.shiftRight cur.mini S) fun mini'' =>
      forceNat (Nat.sub cur.miniLeft 1) fun mnL' =>
        some ⟨pos', cnt', wsum', mini'', mnL', cur.mega, cur.megaLeft, cur.rest⟩

noncomputable def advanceCursorSmallW (S maskS mask64S mask4096S mTop26_1 mTop2_1 : ℕ) (unpack : ℕ → ℕ) :
    ℕ → BufCursorW → Option BufCursorW
  | 0, cur => some cur
  | n + 1, cur =>
    match stepCursor1W S maskS mask64S mask4096S mTop26_1 mTop2_1 unpack cur with
    | none => none
    | some cur' => advanceCursorSmallW S maskS mask64S mask4096S mTop26_1 mTop2_1 unpack n cur'

noncomputable def advanceCursor64W (S maskS mask64S mask4096S mTop26_1 mTop2_1 : ℕ) (unpack : ℕ → ℕ) :
    ℕ → BufCursorW → Option BufCursorW
  | 0, cur => some cur
  | n + 1, cur =>
    match advanceCursorSmallW S maskS mask64S mask4096S mTop26_1 mTop2_1 unpack 64 cur with
    | none => none
    | some cur' => advanceCursor64W S maskS mask64S mask4096S mTop26_1 mTop2_1 unpack n cur'

noncomputable def advanceCursor4096W (S maskS mask64S mask4096S mTop26_1 mTop2_1 : ℕ) (unpack : ℕ → ℕ) :
    ℕ → BufCursorW → Option BufCursorW
  | 0, cur => some cur
  | n + 1, cur =>
    match advanceCursor64W S maskS mask64S mask4096S mTop26_1 mTop2_1 unpack 64 cur with
    | none => none
    | some cur' => advanceCursor4096W S maskS mask64S mask4096S mTop26_1 mTop2_1 unpack n cur'

/-- 3-level nested advance (`4096` -> `64` -> `1`): max recursion depth `< 1024` even for 4,000,000-bin jumps! -/
noncomputable def advanceCursorToW (S maskS mask64S mask4096S mTop26_1 mTop2_1 : ℕ) (unpack : ℕ → ℕ)
    (target : ℕ) (cur : BufCursorW) : Option BufCursorW :=
  if Nat.ble cur.pos target then
    let d := Nat.sub target cur.pos
    let q4096 := Nat.div d 4096
    let rem4096 := Nat.mod d 4096
    let q64 := Nat.div rem4096 64
    let r64 := Nat.mod rem4096 64
    match advanceCursor4096W S maskS mask64S mask4096S mTop26_1 mTop2_1 unpack q4096 cur with
    | none => none
    | some c1 =>
    match advanceCursor64W S maskS mask64S mask4096S mTop26_1 mTop2_1 unpack q64 c1 with
    | none => none
    | some c2 =>
      advanceCursorSmallW S maskS mask64S mask4096S mTop26_1 mTop2_1 unpack r64 c2
  else none

theorem stepCursorAccW_sound {wLane phi d_phi nBins : ℕ} {f : ℕ → ℕ → ℕ} {unpack : ℕ → ℕ}
    {pos cnt wsum cnt' wsum' : ℕ}
    (hw1 : 1 ≤ wLane) (hw32 : wLane ≤ 32) (hphi0 : 0 < phi) (hphi : phi ≤ 2 ^ d_phi)
    (hnBins : nBins < 2 ^ 24) (hpos_lt : pos < nBins)
    (hf : ∀ t < nBins, ∀ j < phi, f t j < 2 ^ wLane)
    (hunpack : unpack (packW wLane phi (f pos)) = packW 64 phi (f pos))
    (hcnt : cnt = packW 64 phi (fun j => ∑ t ∈ Finset.range pos, f t j))
    (hwsum : wsum = packW 64 phi (fun j => ∑ t ∈ Finset.range pos, t * f t j))
    (hbc : ∀ j < phi, (∑ t ∈ Finset.range pos, f t j) < 2 ^ 38)
    (hbw : ∀ j < phi, (∑ t ∈ Finset.range pos, t * f t j) < 2 ^ 62)
    (hok : stepCursorAccW (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38)) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62))
      unpack pos cnt wsum (packW wLane phi (f pos)) = some (cnt', wsum')) :
    cnt' = packW 64 phi (fun j => ∑ t ∈ Finset.range (pos + 1), f t j) ∧
    wsum' = packW 64 phi (fun j => ∑ t ∈ Finset.range (pos + 1), t * f t j) ∧
    (∀ j < phi, (∑ t ∈ Finset.range (pos + 1), f t j) < 2 ^ 38) ∧
    (∀ j < phi, (∑ t ∈ Finset.range (pos + 1), t * f t j) < 2 ^ 62) := by
  unfold stepCursorAccW at hok
  by_cases hz : packW wLane phi (f pos) = 0
  · rw [hz, show Nat.beq 0 0 = true from rfl] at hok; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    have hf0 : ∀ j < phi, f pos j = 0 := fun j hj => by
      have hg := packW_get (w := wLane) (L := phi) hj (hf pos hpos_lt)
      rw [hz] at hg; simpa using hg.symm
    refine ⟨?_, ?_, fun j hj => by rw [Finset.sum_range_succ, hf0 j hj, Nat.add_zero]; exact hbc j hj,
      fun j hj => by rw [Finset.sum_range_succ, hf0 j hj, Nat.mul_zero, Nat.add_zero]; exact hbw j hj⟩
    · rw [hcnt]; unfold packW; refine Finset.sum_congr rfl fun j hj => by dsimp only; rw [Finset.sum_range_succ, hf0 j (Finset.mem_range.mp hj), Nat.add_zero]
    · rw [hwsum]; unfold packW; refine Finset.sum_congr rfl fun j hj => by dsimp only; rw [Finset.sum_range_succ, hf0 j (Finset.mem_range.mp hj), Nat.mul_zero, Nat.add_zero]
  · have hbf : Nat.beq (packW wLane phi (f pos)) 0 = false := by
      cases h : Nat.beq (packW wLane phi (f pos)) 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hz
    rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false, forceNat_eq, hunpack] at hok
    cases hchk : (Nat.beq (Nat.land (Nat.add cnt (packW 64 phi (f pos))) _) 0 &&
        Nat.beq (Nat.land (Nat.add wsum (Nat.mul pos (packW 64 phi (f pos)))) _) 0) with
    | false => rw [hchk] at hok; simp at hok
    | true =>
      rw [hchk] at hok; simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
      have hc_eq : cnt + packW 64 phi (f pos) = packW 64 phi (fun j => (∑ t ∈ Finset.range pos, f t j) + f pos j) := by
        rw [hcnt, packW_add]
      have hmul_eq : pos * packW 64 phi (f pos) = packW 64 phi (fun j => pos * f pos j) := by
        unfold packW; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hw_eq : wsum + pos * packW 64 phi (f pos) = packW 64 phi (fun j => (∑ t ∈ Finset.range pos, t * f t j) + pos * f pos j) := by
        rw [hwsum, hmul_eq, packW_add]
      have hf32 : ∀ j < phi, f pos j < 2 ^ 32 := fun j hj =>
        (hf pos hpos_lt j hj).trans_le (Nat.pow_le_pow_right (by decide) hw32)
      have hc_lt64 : ∀ _ < 1, ∀ j < phi, (∑ t ∈ Finset.range pos, f t j) + f pos j < 2 ^ 64 := fun _ _ j hj => by
        have := hbc j hj; have := hf32 j hj; have : 2 ^ 38 + 2 ^ 32 < 2 ^ 64 := by norm_num
        omega
      have hw_lt64 : ∀ _ < 1, ∀ j < phi, (∑ t ∈ Finset.range pos, t * f t j) + pos * f pos j < 2 ^ 64 := fun _ _ j hj => by
        have h1 := hbw j hj; have h2 := hf32 j hj
        have h3 : pos * f pos j < 2 ^ 24 * 2 ^ 32 := Nat.mul_lt_mul'' (by omega) h2
        have h4 : 2 ^ 62 + 2 ^ 24 * 2 ^ 32 < 2 ^ 64 := by norm_num
        omega
      have hpk1 : ∀ (w : ℕ) (g : ℕ → ℕ), packW w 1 g = g 0 := fun _ _ => by simp [packW]
      have hm1' : (packW (64 * phi) 1 (fun _ => packW 64 phi (fun j => (∑ t ∈ Finset.range pos, f t j) + f pos j)) &&&
          packW (64 * phi) 1 (fun _ => packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38))) = 0 := by
        rw [hpk1, hpk1, ← hc_eq]; exact hchk.1
      have hm2' : (packW (64 * phi) 1 (fun _ => packW 64 phi (fun j => (∑ t ∈ Finset.range pos, t * f t j) + pos * f pos j)) &&&
          packW (64 * phi) 1 (fun _ => packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62))) = 0 := by
        rw [hpk1, hpk1, ← hw_eq]; exact hchk.2
      have hb1 := packW64_topMask_zero (L := 1) (b := 38) hphi0 hphi (by decide) hc_lt64 rfl hm1' 0 (by decide)
      have hb2 := packW64_topMask_zero (L := 1) (b := 62) hphi0 hphi (by decide) hw_lt64 rfl hm2' 0 (by decide)
      refine ⟨by change cnt + _ = _; rw [hc_eq]; unfold packW; refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [Finset.sum_range_succ],
        by change wsum + pos * _ = _; rw [hw_eq]; unfold packW; refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [Finset.sum_range_succ],
        fun j hj => by rw [Finset.sum_range_succ]; exact hb1 j hj,
        fun j hj => by rw [Finset.sum_range_succ]; exact hb2 j hj⟩

theorem stepCursor1W_sound {wLane phi d_phi nBins : ℕ} {f : ℕ → ℕ → ℕ} {unpack : ℕ → ℕ} {cur cur' : BufCursorW}
    (hw1 : 1 ≤ wLane) (hw32 : wLane ≤ 32) (hphi0 : 0 < phi) (hphi : phi ≤ 2 ^ d_phi)
    (hnBins : nBins < 2 ^ 24) (hpos_lt : cur.pos < nBins)
    (hf : ∀ t < nBins, ∀ j < phi, f t j < 2 ^ wLane)
    (hunpack : ∀ t < nBins, unpack (packW wLane phi (f t)) = packW 64 phi (f t))
    (hOK : BufCursorWOK wLane phi nBins f (packW (2 * wLane * phi) nBins (fun t => packW wLane phi (f t))) cur)
    (hok : stepCursor1W (2 * wLane * phi) (allBits (2 * wLane * phi)) (allBits (64 * (2 * wLane * phi)))
      (allBits (4096 * (2 * wLane * phi))) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38))
      (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62)) unpack cur = some cur') :
    cur'.pos = cur.pos + 1 ∧
    BufCursorWOK wLane phi nBins f (packW (2 * wLane * phi) nBins (fun t => packW wLane phi (f t))) cur' := by
  set S := 2 * wLane * phi
  set X := packW S nBins (fun t => packW wLane phi (f t))
  obtain ⟨_, hcnt, hwsum, hbc, hbw, hmini, hmega, hrest⟩ := hOK
  have hXbin_lt : ∀ t < nBins, packW wLane phi (f t) < 2 ^ S := fun t ht =>
    (packW_lt (hf t ht)).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [S]; nlinarith))
  have hv_eq : ((X >>> (cur.pos * S)) &&& allBits S) = packW wLane phi (f cur.pos) := by
    rw [allBits_eq, show cur.pos * S = S * cur.pos by ring]
    exact packW_get (w := S) (L := nBins) hpos_lt hXbin_lt
  unfold stepCursor1W at hok; simp only [forceNat_eq] at hok
  by_cases hml0 : cur.miniLeft = 0
  · rw [Nat.beq_eq.mpr hml0] at hok; simp only [ite_true] at hok
    by_cases hmg0 : cur.megaLeft = 0
    · rw [Nat.beq_eq.mpr hmg0] at hok; simp only [ite_true] at hok
      rw [hrest, hml0, hmg0] at hok; simp only [Nat.add_zero, Nat.zero_mul] at hok
      have hp1 := peel_bits (x := X) (a := cur.pos * S) (b := 63 * 64 * S) (w := 64 * S)
      rw [show 63 * 64 * S + 64 * S = 4096 * S by ring] at hp1
      have hp2 := peel_bits (x := X) (a := cur.pos * S) (b := 63 * S) (w := S)
      rw [show 63 * S + S = 64 * S by ring] at hp2
      change (match stepCursorAccW _ _ unpack cur.pos cur.cnt cur.wsum
          ((((X >>> (cur.pos * S)) &&& allBits (4096 * S)) &&& allBits (64 * S)) &&& allBits S) with
        | none => none
        | some (cnt', wsum') =>
          some ⟨cur.pos + 1, cnt', wsum',
            ((((X >>> (cur.pos * S)) &&& allBits (4096 * S)) &&& allBits (64 * S)) >>> S), 63,
            (((X >>> (cur.pos * S)) &&& allBits (4096 * S)) >>> (64 * S)), 63,
            ((X >>> (cur.pos * S)) >>> (4096 * S))⟩) = some cur' at hok
      rw [hp1.1, hp2.1, hv_eq, hp2.2, hp1.2] at hok
      cases ha : stepCursorAccW _ _ unpack cur.pos cur.cnt cur.wsum (packW wLane phi (f cur.pos)) with
      | none => rw [ha] at hok; cases hok
      | some p =>
        rcases p with ⟨cnt', wsum'⟩; rw [ha] at hok; simp only [Option.some.injEq] at hok; subst hok
        obtain ⟨h1, h2, h3, h4⟩ := stepCursorAccW_sound hw1 hw32 hphi0 hphi hnBins hpos_lt hf (hunpack cur.pos hpos_lt) hcnt hwsum hbc hbw ha
        refine ⟨rfl, by dsimp only; omega, h1, h2, h3, h4,
          by dsimp only; rw [show cur.pos * S + S = (cur.pos + 1) * S by ring],
          by dsimp only; rw [show cur.pos * S + 64 * S = (cur.pos + 1 + 63) * S by ring], ?_⟩
        dsimp only
        have hsr : ∀ x a b, (x >>> a) >>> b = x >>> (a + b) := fun x a b => by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_assoc]
        rw [hsr, show cur.pos * S + 4096 * S = (cur.pos + 1 + 63 + 63 * 64) * S by ring]
    · have hbm : Nat.beq cur.megaLeft 0 = false := by cases h : Nat.beq cur.megaLeft 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hmg0
      rw [hbm] at hok; simp only [Bool.false_eq_true, ite_false] at hok
      rw [hmega, hml0] at hok; simp only [Nat.add_zero] at hok
      have hp1 := peel_bits (x := X) (a := cur.pos * S) (b := (cur.megaLeft - 1) * 64 * S) (w := 64 * S)
      have hmg_eq : (cur.megaLeft - 1) * 64 * S + 64 * S = cur.megaLeft * 64 * S := by
        have h1 : cur.megaLeft = (cur.megaLeft - 1) + 1 := by omega
        conv_rhs => rw [h1]
        ring
      rw [hmg_eq] at hp1
      have hp2 := peel_bits (x := X) (a := cur.pos * S) (b := 63 * S) (w := S)
      rw [show 63 * S + S = 64 * S by ring] at hp2
      change (match stepCursorAccW _ _ unpack cur.pos cur.cnt cur.wsum
          ((((X >>> (cur.pos * S)) &&& allBits (cur.megaLeft * 64 * S)) &&& allBits (64 * S)) &&& allBits S) with
        | none => none
        | some (cnt', wsum') =>
          some ⟨cur.pos + 1, cnt', wsum',
            ((((X >>> (cur.pos * S)) &&& allBits (cur.megaLeft * 64 * S)) &&& allBits (64 * S)) >>> S), 63,
            (((X >>> (cur.pos * S)) &&& allBits (cur.megaLeft * 64 * S)) >>> (64 * S)), cur.megaLeft - 1,
            cur.rest⟩) = some cur' at hok
      rw [hp1.1, hp2.1, hv_eq, hp2.2, hp1.2] at hok
      cases ha : stepCursorAccW _ _ unpack cur.pos cur.cnt cur.wsum (packW wLane phi (f cur.pos)) with
      | none => rw [ha] at hok; cases hok
      | some p =>
        rcases p with ⟨cnt', wsum'⟩; rw [ha] at hok; simp only [Option.some.injEq] at hok; subst hok
        obtain ⟨h1, h2, h3, h4⟩ := stepCursorAccW_sound hw1 hw32 hphi0 hphi hnBins hpos_lt hf (hunpack cur.pos hpos_lt) hcnt hwsum hbc hbw ha
        refine ⟨rfl, by dsimp only; omega, h1, h2, h3, h4,
          by dsimp only; rw [show cur.pos * S + S = (cur.pos + 1) * S by ring],
          by dsimp only; rw [show cur.pos * S + 64 * S = (cur.pos + 1 + 63) * S by ring],
          by dsimp only; rw [hrest, hml0, show cur.pos + 0 + cur.megaLeft * 64 = cur.pos + 1 + 63 + (cur.megaLeft - 1) * 64 by omega]⟩
  · have hbm : Nat.beq cur.miniLeft 0 = false := by cases h : Nat.beq cur.miniLeft 0 with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) hml0
    rw [hbm] at hok; simp only [Bool.false_eq_true, ite_false] at hok
    rw [hmini] at hok
    have hp2 := peel_bits (x := X) (a := cur.pos * S) (b := (cur.miniLeft - 1) * S) (w := S)
    have hml_eq : (cur.miniLeft - 1) * S + S = cur.miniLeft * S := by
      have : cur.miniLeft = (cur.miniLeft - 1) + 1 := by omega
      conv_rhs => rw [this]; ring
    rw [hml_eq] at hp2
    change (match stepCursorAccW _ _ unpack cur.pos cur.cnt cur.wsum
        (((X >>> (cur.pos * S)) &&& allBits (cur.miniLeft * S)) &&& allBits S) with
      | none => none
      | some (cnt', wsum') =>
        some ⟨cur.pos + 1, cnt', wsum',
          (((X >>> (cur.pos * S)) &&& allBits (cur.miniLeft * S)) >>> S), cur.miniLeft - 1,
          cur.mega, cur.megaLeft, cur.rest⟩) = some cur' at hok
    rw [hp2.1, hv_eq, hp2.2] at hok
    cases ha : stepCursorAccW _ _ unpack cur.pos cur.cnt cur.wsum (packW wLane phi (f cur.pos)) with
    | none => rw [ha] at hok; cases hok
    | some p =>
      rcases p with ⟨cnt', wsum'⟩; rw [ha] at hok; simp only [Option.some.injEq] at hok; subst hok
      obtain ⟨h1, h2, h3, h4⟩ := stepCursorAccW_sound hw1 hw32 hphi0 hphi hnBins hpos_lt hf (hunpack cur.pos hpos_lt) hcnt hwsum hbc hbw ha
      refine ⟨rfl, by dsimp only; omega, h1, h2, h3, h4,
        by dsimp only; rw [show cur.pos * S + S = (cur.pos + 1) * S by ring],
        by dsimp only; rw [hmega, show cur.pos + cur.miniLeft = cur.pos + 1 + (cur.miniLeft - 1) by omega],
        by dsimp only; rw [hrest, show cur.pos + cur.miniLeft = cur.pos + 1 + (cur.miniLeft - 1) by omega]⟩

theorem advanceCursorToW_sound {wLane phi d_phi nBins target : ℕ} {f : ℕ → ℕ → ℕ} {unpack : ℕ → ℕ} {cur cur' : BufCursorW}
    (hw1 : 1 ≤ wLane) (hw32 : wLane ≤ 32) (hphi0 : 0 < phi) (hphi : phi ≤ 2 ^ d_phi)
    (hnBins : nBins < 2 ^ 24) (hf : ∀ t < nBins, ∀ j < phi, f t j < 2 ^ wLane)
    (hunpack : ∀ t < nBins, unpack (packW wLane phi (f t)) = packW 64 phi (f t))
    (htarg : target ≤ nBins)
    (hOK : BufCursorWOK wLane phi nBins f (packW (2 * wLane * phi) nBins (fun t => packW wLane phi (f t))) cur)
    (hok : advanceCursorToW (2 * wLane * phi) (allBits (2 * wLane * phi)) (allBits (64 * (2 * wLane * phi)))
      (allBits (4096 * (2 * wLane * phi))) (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38))
      (packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62)) unpack target cur = some cur') :
    cur'.pos = target ∧
    BufCursorWOK wLane phi nBins f (packW (2 * wLane * phi) nBins (fun t => packW wLane phi (f t))) cur' := by
  set S := 2 * wLane * phi
  set m26 := packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 38)
  set m2 := packW 64 phi (fun _ => 2 ^ 64 - 2 ^ 62)
  set X := packW S nBins (fun t => packW wLane phi (f t))
  have hSm : ∀ n c c', c.pos + n ≤ nBins → BufCursorWOK wLane phi nBins f X c →
      advanceCursorSmallW S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 unpack n c = some c' →
      c'.pos = c.pos + n ∧ BufCursorWOK wLane phi nBins f X c' := by
    intro n; induction n with
    | zero => intro c c' _ hO h; unfold advanceCursorSmallW at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hO⟩
    | succ k ih =>
      intro c c' hle hO h; unfold advanceCursorSmallW at h
      cases hs : stepCursor1W S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 unpack c with
      | none => rw [hs] at h; cases h
      | some c1 =>
        rw [hs] at h
        obtain ⟨hp1, hO1⟩ := stepCursor1W_sound hw1 hw32 hphi0 hphi hnBins (by omega) hf hunpack hO hs
        obtain ⟨hp2, hO2⟩ := ih c1 c' (by omega) hO1 h
        exact ⟨by omega, hO2⟩
  have h64 : ∀ n c c', c.pos + 64 * n ≤ nBins → BufCursorWOK wLane phi nBins f X c →
      advanceCursor64W S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 unpack n c = some c' →
      c'.pos = c.pos + 64 * n ∧ BufCursorWOK wLane phi nBins f X c' := by
    intro n; induction n with
    | zero => intro c c' _ hO h; unfold advanceCursor64W at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hO⟩
    | succ k ih =>
      intro c c' hle hO h; unfold advanceCursor64W at h
      cases hs : advanceCursorSmallW S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 unpack 64 c with
      | none => rw [hs] at h; cases h
      | some c1 =>
        rw [hs] at h
        obtain ⟨hp1, hO1⟩ := hSm 64 c c1 (by omega) hO hs
        obtain ⟨hp2, hO2⟩ := ih c1 c' (by omega) hO1 h
        exact ⟨by omega, hO2⟩
  have h4096 : ∀ n c c', c.pos + 4096 * n ≤ nBins → BufCursorWOK wLane phi nBins f X c →
      advanceCursor4096W S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 unpack n c = some c' →
      c'.pos = c.pos + 4096 * n ∧ BufCursorWOK wLane phi nBins f X c' := by
    intro n; induction n with
    | zero => intro c c' _ hO h; unfold advanceCursor4096W at h; simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hO⟩
    | succ k ih =>
      intro c c' hle hO h; unfold advanceCursor4096W at h
      cases hs : advanceCursor64W S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 unpack 64 c with
      | none => rw [hs] at h; cases h
      | some c1 =>
        rw [hs] at h
        have hle1 : c.pos + 64 * 64 ≤ nBins := le_trans (Nat.add_le_add_left (by nlinarith : 64 * 64 ≤ 4096 * (k + 1)) c.pos) hle
        obtain ⟨hp1, hO1⟩ := h64 64 c c1 hle1 hO hs
        have hle2 : c1.pos + 4096 * k ≤ nBins := by rw [hp1]; linarith
        obtain ⟨hp2, hO2⟩ := ih c1 c' hle2 hO1 h
        exact ⟨by rw [hp2, hp1]; ring, hO2⟩
  unfold advanceCursorToW at hok
  cases hle : Nat.ble cur.pos target with
  | false => rw [hle] at hok; cases hok
  | true =>
    rw [hle] at hok; simp only [ite_true] at hok
    have hpos_le : cur.pos ≤ target := Nat.ble_eq.mp hle
    set d := target - cur.pos
    have hd_add : cur.pos + d = target := by omega
    have hd_eq : 4096 * (d / 4096) + 64 * (d % 4096 / 64) + d % 4096 % 64 = d := by omega
    have hsub_d : target.sub cur.pos = d := rfl
    have hdiv_d : ∀ a b, Nat.div a b = a / b := fun _ _ => rfl
    have hmod_d : ∀ a b, Nat.mod a b = a % b := fun _ _ => rfl
    rw [hsub_d, hdiv_d, hmod_d, hdiv_d, hmod_d] at hok
    cases h1 : advanceCursor4096W S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 unpack (d / 4096) cur with
    | none => rw [h1] at hok; cases hok
    | some c1 =>
      rw [h1] at hok; dsimp only at hok
      have hle1 : cur.pos + 4096 * (d / 4096) ≤ nBins := by
        have := Nat.zero_le (64 * (d % 4096 / 64)); have := Nat.zero_le (d % 4096 % 64); linarith [hd_eq, hd_add, htarg]
      obtain ⟨hp1, hO1⟩ := h4096 (d / 4096) cur c1 hle1 hOK h1
      cases h2 : advanceCursor64W S (allBits S) (allBits (64 * S)) (allBits (4096 * S)) m26 m2 unpack (d % 4096 / 64) c1 with
      | none => rw [h2] at hok; cases hok
      | some c2 =>
        rw [h2] at hok; dsimp only at hok
        have hle2 : c1.pos + 64 * (d % 4096 / 64) ≤ nBins := by
          have := Nat.zero_le (d % 4096 % 64); linarith [hp1, hd_eq, hd_add, htarg]
        obtain ⟨hp2, hO2⟩ := h64 (d % 4096 / 64) c1 c2 hle2 hO1 h2
        obtain ⟨hp3, hO3⟩ := hSm (d % 4096 % 64) c2 cur' (by linarith [hp2, hp1, hd_eq, hd_add, htarg]) hO2 hok
        exact ⟨by linarith [hp3, hp2, hp1, hd_eq, hd_add], hO3⟩

/-! ### Part 5B: `SplCacheQ` (Rough Splines) and `ChunkSplData` / `ChunkSplCache` (Pair Chunk Splines) -/

structure SplCacheQ where
  s : ℕ
  y0 : ℕ
  dy : ℕ

def SplCacheQOK (grp phi : ℕ) (laneOf : ℕ → ℕ) (sc : SplCacheQ) : Prop :=
  let L := grpLen grp
  let spl := grpSpline grp
  let fy0 : ℕ → ℕ := fun j => (spl >>> (32 * (L * sc.s + laneOf j))) &&& 0xffffffff
  let fy1 : ℕ → ℕ := fun j => (spl >>> (32 * (L * (sc.s + 1) + laneOf j))) &&& 0xffffffff
  sc.s = 999999 ∨
  (sc.y0 = packW 64 phi fy0 ∧
   sc.dy = packW 64 phi (fun j => fy1 j - fy0 j) ∧
   (∀ j < phi, fy1 j < 2 ^ 25) ∧
   (∀ j < phi, fy0 j ≤ fy1 j))

noncomputable def loadSplQGo (spl L s : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Option (ℕ × ℕ)
  | [], acc0, accD => some (acc0, accD)
  | (j, ln) :: rest, acc0, accD =>
    forceNat (Nat.land (Nat.shiftRight spl (Nat.mul 32 (Nat.add (Nat.mul L s) ln))) 0xffffffff) fun v0 =>
    forceNat (Nat.land (Nat.shiftRight spl (Nat.mul 32 (Nat.add (Nat.mul L (Nat.add s 1)) ln))) 0xffffffff) fun v1 =>
    if Nat.blt v1 (Nat.shiftLeft 1 25) && Nat.ble v0 v1 then
      let sh := Nat.mul 64 j
      forceNat (Nat.add acc0 (Nat.shiftLeft v0 sh)) fun acc0' =>
      forceNat (Nat.add accD (Nat.shiftLeft (Nat.sub v1 v0) sh)) fun accD' =>
        loadSplQGo spl L s rest acc0' accD'
    else none

noncomputable def refreshSplQ (spl L s : ℕ) (laneMap : List (ℕ × ℕ)) (sc : SplCacheQ) : Option SplCacheQ :=
  if Nat.beq s sc.s then some sc
  else
    match loadSplQGo spl L s laneMap 0 0 with
    | none => none
    | some (y0, dy) => some ⟨s, y0, dy⟩

def mkLaneMap (phi : ℕ) (laneOf : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range phi).map fun j => (j, laneOf j)

theorem loadSplQGo_sound (grp s : ℕ) (laneOf : ℕ → ℕ) :
    let L := grpLen grp
    let spl := grpSpline grp
    let fy0 : ℕ → ℕ := fun j => (spl >>> (32 * (L * s + laneOf j))) &&& 0xffffffff
    let fy1 : ℕ → ℕ := fun j => (spl >>> (32 * (L * (s + 1) + laneOf j))) &&& 0xffffffff
    ∀ (l : List ℕ) (acc0 accD y0 dy : ℕ),
      loadSplQGo spl L s (l.map fun j => (j, laneOf j)) acc0 accD = some (y0, dy) →
      y0 = acc0 + (l.map fun j => fy0 j * 2 ^ (64 * j)).sum ∧
      dy = accD + (l.map fun j => (fy1 j - fy0 j) * 2 ^ (64 * j)).sum ∧
      (∀ j ∈ l, fy1 j < 2 ^ 25 ∧ fy0 j ≤ fy1 j) := by
  intro L spl fy0 fy1 l
  induction l with
  | nil =>
    intro acc0 accD y0 dy hok
    unfold loadSplQGo at hok; simp only [List.map_nil, Option.some.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨by simp, by simp, fun _ h => by cases h⟩
  | cons j rest ih =>
    intro acc0 accD y0 dy hok
    simp only [List.map_cons, loadSplQGo, forceNat_eq] at hok
    cases hc : (Nat.blt (fy1 j) (Nat.shiftLeft 1 25) && Nat.ble (fy0 j) (fy1 j)) with
    | false =>
      change (if (Nat.blt (fy1 j) (Nat.shiftLeft 1 25) && Nat.ble (fy0 j) (fy1 j)) = true then _ else none) = some (y0, dy) at hok
      rw [hc] at hok; simp at hok
    | true =>
      change (if (Nat.blt (fy1 j) (Nat.shiftLeft 1 25) && Nat.ble (fy0 j) (fy1 j)) = true then _ else none) = some (y0, dy) at hok
      rw [hc] at hok; simp only [ite_true] at hok
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
      have h25 : fy1 j < 2 ^ 25 := by have := hc.1; rwa [show Nat.shiftLeft 1 25 = 2 ^ 25 by decide] at this
      obtain ⟨h1, h2, h3⟩ := ih _ _ y0 dy hok
      refine ⟨?_, ?_, fun x hx => ?_⟩
      · rw [h1]; simp only [List.map_cons, List.sum_cons]
        change acc0 + (fy0 j <<< (64 * j)) + _ = _; rw [Nat.shiftLeft_eq]; ring
      · rw [h2]; simp only [List.map_cons, List.sum_cons]
        change accD + ((fy1 j - fy0 j) <<< (64 * j)) + _ = _; rw [Nat.shiftLeft_eq]; ring
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨h25, hc.2⟩
        · exact h3 x hmem

theorem list_sum_range_eq_finset {n : ℕ} (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

theorem refreshSplQ_sound {grp phi s : ℕ} {laneOf : ℕ → ℕ} {sc sc' : SplCacheQ}
    (hs : s < 999999) (hSC : SplCacheQOK grp phi laneOf sc)
    (hok : refreshSplQ (grpSpline grp) (grpLen grp) s (mkLaneMap phi laneOf) sc = some sc') :
    SplCacheQOK grp phi laneOf sc' ∧ sc'.s = s := by
  unfold refreshSplQ at hok
  by_cases heq : s = sc.s
  · rw [Nat.beq_eq.mpr heq] at hok; simp only [ite_true, Option.some.injEq] at hok
    subst hok; exact ⟨hSC, heq.symm⟩
  · have hbf : Nat.beq s sc.s = false := by
      cases h : Nat.beq s sc.s with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) heq
    rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false] at hok
    unfold mkLaneMap at hok
    cases hl : loadSplQGo (grpSpline grp) (grpLen grp) s ((List.range phi).map fun j => (j, laneOf j)) 0 0 with
    | none => rw [hl] at hok; simp at hok
    | some r =>
      rcases r with ⟨y0, dy⟩
      rw [hl] at hok; simp only [Option.some.injEq] at hok; subst hok
      obtain ⟨h1, h2, h3⟩ := loadSplQGo_sound grp s laneOf (List.range phi) 0 0 y0 dy hl
      rw [Nat.zero_add, list_sum_range_eq_finset] at h1 h2
      refine ⟨Or.inr ⟨by unfold packW; simp_rw [← pow_mul]; exact h1,
        by unfold packW; simp_rw [← pow_mul]; exact h2,
        fun j hj => (h3 j (List.mem_range.mpr hj)).1,
        fun j hj => (h3 j (List.mem_range.mpr hj)).2⟩, rfl⟩


/-! ### Part 5B-Grp: `SplCacheQGrpOK` (`M = grpM G` lanes, canonical lanes loaded via `grpKIdx G`) -/

def SplCacheQGrpOK (grp : ℕ) (G : GrpDesc) (laneOf : ℕ → ℕ) (sc : SplCacheQ) : Prop :=
  let L := grpLen grp
  let spl := grpSpline grp
  let fy0 : ℕ → ℕ := fun j => (spl >>> (32 * (L * sc.s + laneOf j))) &&& 0xffffffff
  let fy1 : ℕ → ℕ := fun j => (spl >>> (32 * (L * (sc.s + 1) + laneOf j))) &&& 0xffffffff
  sc.s = 999999 ∨
  (sc.y0 = packW 64 (grpM G) (liftGrp G (fun _ j => fy0 j) 0) ∧
   sc.dy = packW 64 (grpM G) (liftGrp G (fun _ j => fy1 j - fy0 j) 0) ∧
   (∀ j < G.phi, fy1 j < 2 ^ 25) ∧
   (∀ j < G.phi, fy0 j ≤ fy1 j))

def mkLaneMapGrp (G : GrpDesc) (laneOf : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range G.phi).map fun j => (grpKIdx G j, laneOf j)

theorem loadSplQGo_grp_sound (grp s : ℕ) (G : GrpDesc) (laneOf : ℕ → ℕ) :
    let L := grpLen grp
    let spl := grpSpline grp
    let fy0 : ℕ → ℕ := fun j => (spl >>> (32 * (L * s + laneOf j))) &&& 0xffffffff
    let fy1 : ℕ → ℕ := fun j => (spl >>> (32 * (L * (s + 1) + laneOf j))) &&& 0xffffffff
    ∀ (l : List ℕ) (acc0 accD y0 dy : ℕ),
      loadSplQGo spl L s (l.map fun j => (grpKIdx G j, laneOf j)) acc0 accD = some (y0, dy) →
      y0 = acc0 + (l.map fun j => fy0 j * 2 ^ (64 * grpKIdx G j)).sum ∧
      dy = accD + (l.map fun j => (fy1 j - fy0 j) * 2 ^ (64 * grpKIdx G j)).sum ∧
      (∀ j ∈ l, fy1 j < 2 ^ 25 ∧ fy0 j ≤ fy1 j) := by
  intro L spl fy0 fy1 l
  induction l with
  | nil =>
    intro acc0 accD y0 dy hok
    unfold loadSplQGo at hok; simp only [List.map_nil, Option.some.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨by simp, by simp, fun _ h => by cases h⟩
  | cons j rest ih =>
    intro acc0 accD y0 dy hok
    simp only [List.map_cons, loadSplQGo, forceNat_eq] at hok
    cases hc : (Nat.blt (fy1 j) (Nat.shiftLeft 1 25) && Nat.ble (fy0 j) (fy1 j)) with
    | false =>
      change (if (Nat.blt (fy1 j) (Nat.shiftLeft 1 25) && Nat.ble (fy0 j) (fy1 j)) = true then _ else none) = some (y0, dy) at hok
      rw [hc] at hok; simp at hok
    | true =>
      change (if (Nat.blt (fy1 j) (Nat.shiftLeft 1 25) && Nat.ble (fy0 j) (fy1 j)) = true then _ else none) = some (y0, dy) at hok
      rw [hc] at hok; simp only [ite_true] at hok
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
      have h25 : fy1 j < 2 ^ 25 := by have := hc.1; rwa [show Nat.shiftLeft 1 25 = 2 ^ 25 by decide] at this
      obtain ⟨h1, h2, h3⟩ := ih _ _ y0 dy hok
      refine ⟨?_, ?_, fun x hx => ?_⟩
      · rw [h1]; simp only [List.map_cons, List.sum_cons]
        change acc0 + (fy0 j <<< (64 * grpKIdx G j)) + _ = _; rw [Nat.shiftLeft_eq]; ring
      · rw [h2]; simp only [List.map_cons, List.sum_cons]
        change accD + ((fy1 j - fy0 j) <<< (64 * grpKIdx G j)) + _ = _; rw [Nat.shiftLeft_eq]; ring
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨h25, hc.2⟩
        · exact h3 x hmem

theorem sum_grpKIdx_eq_packW_liftGrp {G : GrpDesc} (hG : GrpOK G) (w : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ Finset.range G.phi, f j * 2 ^ (w * grpKIdx G j)) =
      packW w (grpM G) (liftGrp G (fun _ j => f j) 0) := by
  unfold packW liftGrp; simp_rw [← pow_mul]
  have h1 : (∑ k ∈ Finset.range (grpM G), (if grpIsCanon G k = true then f (grpJOfK G k) else 0) * 2 ^ (w * k)) =
      ∑ k ∈ (Finset.range (grpM G)).filter (fun k => grpIsCanon G k = true), f (grpJOfK G k) * 2 ^ (w * k) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [h1]
  refine Finset.sum_bij (fun j _ => grpKIdx G j) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (grpKIdx_lt hG (Finset.mem_range.mp hj)), grpIsCanon_grpKIdx hG (Finset.mem_range.mp hj)⟩
  · intro a ha b hb he; exact grpKIdx_inj hG (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) he
  · intro k hk; obtain ⟨_, hcan⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk_eq, hj_lt⟩ := grpKIdx_grpJOfK hG hcan
    exact ⟨grpJOfK G k, Finset.mem_range.mpr hj_lt, hk_eq⟩
  · intro j hj; rw [grpJOfK_grpKIdx hG (Finset.mem_range.mp hj)]

theorem refreshSplQGrp_sound {grp s : ℕ} {G : GrpDesc} {laneOf : ℕ → ℕ} {sc sc' : SplCacheQ}
    (hG : GrpOK G) (hs : s < 999999) (hSC : SplCacheQGrpOK grp G laneOf sc)
    (hok : refreshSplQ (grpSpline grp) (grpLen grp) s (mkLaneMapGrp G laneOf) sc = some sc') :
    SplCacheQGrpOK grp G laneOf sc' ∧ sc'.s = s := by
  unfold refreshSplQ at hok
  by_cases heq : s = sc.s
  · rw [Nat.beq_eq.mpr heq] at hok; simp only [ite_true, Option.some.injEq] at hok
    subst hok; exact ⟨hSC, heq.symm⟩
  · have hbf : Nat.beq s sc.s = false := by
      cases h : Nat.beq s sc.s with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true h) heq
    rw [hbf] at hok; simp only [Bool.false_eq_true, ite_false] at hok
    unfold mkLaneMapGrp at hok
    cases hl : loadSplQGo (grpSpline grp) (grpLen grp) s ((List.range G.phi).map fun j => (grpKIdx G j, laneOf j)) 0 0 with
    | none => rw [hl] at hok; simp at hok
    | some r =>
      rcases r with ⟨y0, dy⟩
      rw [hl] at hok; simp only [Option.some.injEq] at hok; subst hok
      obtain ⟨h1, h2, h3⟩ := loadSplQGo_grp_sound grp s G laneOf (List.range G.phi) 0 0 y0 dy hl
      rw [Nat.zero_add, list_sum_range_eq_finset] at h1 h2
      rw [sum_grpKIdx_eq_packW_liftGrp hG 64] at h1 h2
      exact ⟨Or.inr ⟨h1, h2,
        fun j hj => (h3 j (List.mem_range.mpr hj)).1,
        fun j hj => (h3 j (List.mem_range.mpr hj)).2⟩, rfl⟩

end TA31D
