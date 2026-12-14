import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Boxes

namespace LargeBaseDigits.Sieving

open scoped BigOperators
open Finset Filter Maynard2019PrimesMissingDecimalDigit

section Term4Core

def isGood3 (C : HarmanCutoffs) (M jp jq jr : ℕ) : Prop :=
  let L := bucketEdge C.X M
  C.z₁ ≤ L jp ∧ C.z₁ ≤ L jq ∧ C.z₁ ≤ L jr ∧
  jq < jp ∧ jq < jr ∧ jp ≠ jr ∧
  L (jp + 1) ≤ C.z₂ ∧
  C.z₃ ≤ L jp * L jq ∧ L (jp + 1) * L (jq + 1) ≤ C.z₅ ∧
  C.z₆ ≤ L jp * L jq * L jq ∧
  L (jp + 1) * L (jq + 1) * L (jr + 1) * L (jr + 1) ≤ C.X ∧
  ((C.z₂ ≤ L jp * L jr ∧ L (jp + 1) * L (jr + 1) ≤ C.z₃) ∨
   (C.z₅ ≤ L jp * L jr ∧ L (jp + 1) * L (jr + 1) ≤ C.z₆) ∨
   (C.z₂ ≤ L jq * L jr ∧ L (jq + 1) * L (jr + 1) ≤ C.z₃) ∨
   (C.z₅ ≤ L jq * L jr ∧ L (jq + 1) * L (jr + 1) ≤ C.z₆))

noncomputable instance instDecidableIsGood3 (C : HarmanCutoffs) (M jp jq jr : ℕ) :
    Decidable (isGood3 C M jp jq jr) := by
  unfold isGood3; infer_instance

lemma bucketEdge_ge_2500_of_mem_z1 (cfg : Profile) {k M j p : ℕ} (hM10000 : 10000 ≤ M)
    (hX_100 : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hp_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((647 : ℝ) / 10000) ≤ (p : ℝ))
    (hp_hi : p < bucketEdge (cfg.radix ^ k) M (j + 1)) :
    ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (bucketEdge (cfg.radix ^ k) M j : ℝ) := by
  set X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hB_le : (p : ℝ) ≤ X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) :=
    (by exact_mod_cast hp_hi.le : (p : ℝ) ≤ (bucketEdge (cfg.radix ^ k) M (j + 1) : ℝ)).trans (Nat.floor_le (by positivity))
  have hsplit : X ^ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) = X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
    rw [← Real.rpow_add hXpos]; congr 1; push_cast; ring
  have hM_inv : (1 : ℝ) / (M : ℝ) ≤ (1 : ℝ) / 10000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM10000)
  have hXj : X ^ ((646 : ℝ) / 10000) ≤ X ^ ((j : ℝ) / (M : ℝ)) := by
    have h1 : X ^ ((646 : ℝ) / 10000) * X ^ ((1 : ℝ) / (M : ℝ)) ≤
        X ^ ((j : ℝ) / (M : ℝ)) * X ^ ((1 : ℝ) / (M : ℝ)) := by
      rw [← Real.rpow_add hXpos, ← hsplit]
      exact (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans (hp_lo.trans hB_le)
    exact le_of_mul_le_mul_right h1 (by positivity)
  have h2 : 2 * X ^ ((1 : ℝ) / 2500) ≤ X ^ ((646 : ℝ) / 10000) := by
    have hmul := mul_le_mul_of_nonneg_right hX_100 (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 2500))
    rw [← Real.rpow_add hXpos] at hmul
    exact hmul.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hX25 : 1 ≤ X ^ ((1 : ℝ) / 2500) := Real.one_le_rpow hX1 (by norm_num)
  have hfl := Nat.lt_floor_add_one (X ^ ((j : ℝ) / (M : ℝ)))
  change X ^ ((1 : ℝ) / 2500) ≤ (⌊X ^ ((j : ℝ) / (M : ℝ))⌋₊ : ℝ)
  linarith

lemma mem_term4_of_isGood3 {C : HarmanCutoffs} {M jp jq jr p q r : ℕ}
    (hX1 : 1 ≤ C.X) (hM : 1 ≤ M)
    (hg : isGood3 C M jp jq jr)
    (hp : p ∈ primeBucket C.X M jp) (hq : q ∈ primeBucket C.X M jq) (hr : r ∈ primeBucket C.X M jr) :
    (p, q) ∈ reg2 C ∧ r ∈ primeIco q (Nat.sqrt (C.X / (p * q)) + 1) ∧ ¬ noTypeII3 C p q r := by
  rcases hg with ⟨hzp, hzq, hzr, hqp, hqr, _, hpz2, hpqz3, hpqz5, hpq2z6, hpqr2X, hcase⟩
  rcases mem_primeBucket.mp hp with ⟨hp_lo, hp_hi, hp_pr⟩
  rcases mem_primeBucket.mp hq with ⟨hq_lo, hq_hi, hq_pr⟩
  rcases mem_primeBucket.mp hr with ⟨hr_lo, hr_hi, hr_pr⟩
  have hmono : ∀ a b, a ≤ b → bucketEdge C.X M a ≤ bucketEdge C.X M b := fun a b h => bucketEdge_mono hX1 hM h
  have hq_lt_p : q < p := lt_of_lt_of_le hq_hi ((hmono (jq + 1) jp (by omega)).trans hp_lo)
  have hq_lt_r : q < r := lt_of_lt_of_le hq_hi ((hmono (jq + 1) jr (by omega)).trans hr_lo)
  have hp_lt_z2 : p < C.z₂ := lt_of_lt_of_le hp_hi hpz2
  have hp_ge_z1 : C.z₁ ≤ p := hzp.trans hp_lo
  have hq_ge_z1 : C.z₁ ≤ q := hzq.trans hq_lo
  have hpq_ge_z3 : C.z₃ ≤ p * q := hpqz3.trans (Nat.mul_le_mul hp_lo hq_lo)
  have hpq_lt_z5 : p * q < C.z₅ := lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi) hpqz5
  have hpq2_ge_z6 : C.z₆ ≤ p * q * q :=
    hpq2z6.trans (Nat.mul_le_mul (Nat.mul_le_mul hp_lo hq_lo) hq_lo)
  have hpqr2_lt_X : p * q * r * r < C.X := by
    have h1 : p * q < bucketEdge C.X M (jp + 1) * bucketEdge C.X M (jq + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hp_hi hq_hi
    have h2 : r * r < bucketEdge C.X M (jr + 1) * bucketEdge C.X M (jr + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hr_hi hr_hi
    have h3 : (p * q) * (r * r) < (bucketEdge C.X M (jp + 1) * bucketEdge C.X M (jq + 1)) *
        (bucketEdge C.X M (jr + 1) * bucketEdge C.X M (jr + 1)) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    have h4 : p * q * r * r = (p * q) * (r * r) := by ring
    have h5 : bucketEdge C.X M (jp + 1) * bucketEdge C.X M (jq + 1) * bucketEdge C.X M (jr + 1) *
        bucketEdge C.X M (jr + 1) = (bucketEdge C.X M (jp + 1) * bucketEdge C.X M (jq + 1)) *
        (bucketEdge C.X M (jr + 1) * bucketEdge C.X M (jr + 1)) := by ring
    omega
  have hpq2_lt_X : p * q * q < C.X := by
    have h1 : p * q * q ≤ p * q * r := Nat.mul_le_mul_left (p * q) hq_lt_r.le
    have h2 : p * q * r ≤ p * q * r * r := Nat.le_mul_of_pos_right _ hr_pr.pos
    omega
  have hreg2 : (p, q) ∈ reg2 C := by
    refine Finset.mem_filter.mpr ⟨mem_pairSet.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp_ge_z1, hp_lt_z2⟩, hp_pr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ge_z1, hq_lt_p⟩, hq_pr⟩⟩,
      hpq2_lt_X, hpq_ge_z3, hpq_lt_z5, hpq2_ge_z6⟩
  have hr_mem : r ∈ primeIco q (Nat.sqrt (C.X / (p * q)) + 1) := by
    have hr2_le : r * r ≤ C.X / (p * q) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hp_pr.pos hq_pr.pos)]
      have heq : r * r * (p * q) = p * q * r * r := by ring
      omega
    have hr_sq : r ≤ Nat.sqrt (C.X / (p * q)) := Nat.le_sqrt.mpr hr2_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_lt_r.le, Nat.lt_succ_of_le hr_sq⟩, hr_pr⟩
  have hnot3 : ¬ noTypeII3 C p q r := by
    intro hno
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hno.2.2.2.2.1 (Or.inl ⟨h1.trans (Nat.mul_le_mul hp_lo hr_lo),
        lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hp_hi hr_hi) h2⟩)
    · exact hno.2.2.2.2.1 (Or.inr ⟨h1.trans (Nat.mul_le_mul hp_lo hr_lo),
        lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hp_hi hr_hi) h2⟩)
    · exact hno.2.2.2.2.2.1 (Or.inl ⟨h1.trans (Nat.mul_le_mul hq_lo hr_lo),
        lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hq_hi hr_hi) h2⟩)
    · exact hno.2.2.2.2.2.1 (Or.inr ⟨h1.trans (Nat.mul_le_mul hq_lo hr_lo),
        lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hq_hi hr_hi) h2⟩)
  exact ⟨hreg2, hr_mem, hnot3⟩

lemma term4_good_box_le (cfg : Profile) {k M jp jq jr : ℕ} {ε' : ℝ} {C : HarmanCutoffs}
    (hCX : C.X = cfg.radix ^ k) (hM : 1 ≤ M) (hjp : jp < M) (hjq : jq < M) (hjr : jr < M)
    (hz1_2500 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (C.z₁ : ℝ))
    (hz1_20 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (C.z₁ : ℝ))
    (hz2_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ))
    (hz3_hi : (C.z₃ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000))
    (hz5_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (C.z₅ : ℝ))
    (hz6_hi : (C.z₆ : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))
    (hsum_inv : ∑ p ∈ primeIco C.z₁ (cfg.radix ^ k), (1 : ℝ) / (p : ℝ) ≤ 4)
    (hg : isGood3 C M jp jq jr)
    (htII : ∀ (z' L' : ℕ) (U_set V_set : Finset ℕ) (α_u β_v : ℕ → ℝ),
      ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z' : ℝ) → z' ≤ L' →
      ((∀ u ∈ U_set, ((cfg.radix ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
       (∀ u ∈ U_set, ((cfg.radix ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ (u : ℝ) ∧
          (u : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) →
      (∀ u ∈ U_set, 1 ≤ u ∧ isRough z' u ∧ |α_u u| ≤ 1) →
      (∀ v ∈ V_set, 1 ≤ v ∧ isRough z' v ∧ |β_v v| ≤ 1) →
      (∀ m : ℕ, m < cfg.radix ^ k → ∑ v ∈ V_set.filter (fun v => v ∣ m ∧ 2 ≤ m / v ∧ isRough L' (m / v)), |β_v v| ≤ 500) →
      (∑ u ∈ U_set, (1 : ℝ) / (u : ℝ)) * (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      (∑ v ∈ V_set, (1 : ℝ) / (v : ℝ)) ≤ 4096 →
      |∑ u ∈ U_set, ∑ v ∈ V_set, ∑ n ∈ (siftSet (cfg.radix ^ k) (u * v) L').erase 1,
          α_u u * β_v v * cfg.weight k (u * v * n)| ≤ ε' * (cfg.mass k / (k : ℝ))) :
    |∑ p ∈ primeBucket (cfg.radix ^ k) M jp, ∑ q ∈ primeBucket (cfg.radix ^ k) M jq, ∑ r ∈ primeBucket (cfg.radix ^ k) M jr,
        ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (jr + 1))).erase 1,
          cfg.weight k (p * q * r * n)| ≤ ε' * (cfg.mass k / (k : ℝ)) := by
  have hX1 : 1 ≤ cfg.radix ^ k := Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  unfold isGood3 at hg; rw [hCX] at hg
  rcases hg with ⟨hzp, hzq, hzr, _, hqr, hpr, _, _, _, _, _, hcase⟩
  have hsub_B : ∀ j < M, C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j → primeBucket (cfg.radix ^ k) M j ⊆ primeIco C.z₁ (cfg.radix ^ k) := by
    intro j hj hzj p hp
    rcases mem_primeBucket.mp hp with ⟨hlo, hhi, hpr'⟩
    have hBX : bucketEdge (cfg.radix ^ k) M (j + 1) ≤ cfg.radix ^ k := by
      conv_rhs => rw [← bucketEdge_self (X := cfg.radix ^ k) hM]
      exact bucketEdge_mono hX1 hM (by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hzj.trans hlo, lt_of_lt_of_le hhi hBX⟩, hpr'⟩
  have hBp := hsub_B jp hjp hzp
  have hBq := hsub_B jq hjq hzq
  have hBr := hsub_B jr hjr hzr
  have hzL : C.z₁ ≤ bucketEdge (cfg.radix ^ k) M (jr + 1) := hzr.trans (bucketEdge_mono hX1 hM (Nat.le_succ jr))
  have hcase_pr : ∀ (A B : Finset ℕ) (ja jb : ℕ), A = primeBucket (cfg.radix ^ k) M ja → B = primeBucket (cfg.radix ^ k) M jb →
      ((C.z₂ ≤ bucketEdge (cfg.radix ^ k) M ja * bucketEdge (cfg.radix ^ k) M jb ∧
        bucketEdge (cfg.radix ^ k) M (ja + 1) * bucketEdge (cfg.radix ^ k) M (jb + 1) ≤ C.z₃) ∨
       (C.z₅ ≤ bucketEdge (cfg.radix ^ k) M ja * bucketEdge (cfg.radix ^ k) M jb ∧
        bucketEdge (cfg.radix ^ k) M (ja + 1) * bucketEdge (cfg.radix ^ k) M (jb + 1) ≤ C.z₆)) →
      ((∀ a ∈ A, ∀ b ∈ B, ((cfg.radix ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ ((a * b : ℕ) : ℝ) ∧
          ((a * b : ℕ) : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42495 : ℝ) / 100000)) ∨
       (∀ a ∈ A, ∀ b ∈ B, ((cfg.radix ^ k : ℕ) : ℝ) ^ ((57505 : ℝ) / 100000) ≤ ((a * b : ℕ) : ℝ) ∧
          ((a * b : ℕ) : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((63991 : ℝ) / 100000))) := by
    intro A B ja jb hA hB hc
    subst hA; subst hB
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; intro a ha b hb
      rcases mem_primeBucket.mp ha with ⟨ha1, ha2, _⟩
      rcases mem_primeBucket.mp hb with ⟨hb1, hb2, _⟩
      exact ⟨hz2_lo.trans (Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul ha1 hb1))),
        (Nat.cast_le.mpr ((Nat.mul_le_mul ha2.le hb2.le).trans h2)).trans hz3_hi⟩
    · right; intro a ha b hb
      rcases mem_primeBucket.mp ha with ⟨ha1, ha2, _⟩
      rcases mem_primeBucket.mp hb with ⟨hb1, hb2, _⟩
      exact ⟨hz5_lo.trans (Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul ha1 hb1))),
        (Nat.cast_le.mpr ((Nat.mul_le_mul ha2.le hb2.le).trans h2)).trans hz6_hi⟩
  rcases hcase with hc1 | hc2 | hc3 | hc4
  · have hrew : ∑ p ∈ primeBucket (cfg.radix ^ k) M jp, ∑ q ∈ primeBucket (cfg.radix ^ k) M jq, ∑ r ∈ primeBucket (cfg.radix ^ k) M jr,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (jr + 1))).erase 1,
            cfg.weight k (p * q * r * n) =
        ∑ p ∈ primeBucket (cfg.radix ^ k) M jp, ∑ r ∈ primeBucket (cfg.radix ^ k) M jr, ∑ q ∈ primeBucket (cfg.radix ^ k) M jq,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (p * r * q) (bucketEdge (cfg.radix ^ k) M (jr + 1))).erase 1,
            cfg.weight k (p * r * q * n) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by rw [mul_right_comm p q r]
    rw [hrew]
    exact good_box_2_1_typeII_le cfg hz1_2500 hz1_20 hzL hsum_inv _ _ _ hBp hBr hBq
      (primeBucket_disjoint hX1 hM hpr) (hcase_pr _ _ jp jr rfl rfl (Or.inl hc1)) htII
  · have hrew : ∑ p ∈ primeBucket (cfg.radix ^ k) M jp, ∑ q ∈ primeBucket (cfg.radix ^ k) M jq, ∑ r ∈ primeBucket (cfg.radix ^ k) M jr,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (jr + 1))).erase 1,
            cfg.weight k (p * q * r * n) =
        ∑ p ∈ primeBucket (cfg.radix ^ k) M jp, ∑ r ∈ primeBucket (cfg.radix ^ k) M jr, ∑ q ∈ primeBucket (cfg.radix ^ k) M jq,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (p * r * q) (bucketEdge (cfg.radix ^ k) M (jr + 1))).erase 1,
            cfg.weight k (p * r * q * n) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by rw [mul_right_comm p q r]
    rw [hrew]
    exact good_box_2_1_typeII_le cfg hz1_2500 hz1_20 hzL hsum_inv _ _ _ hBp hBr hBq
      (primeBucket_disjoint hX1 hM hpr) (hcase_pr _ _ jp jr rfl rfl (Or.inr hc2)) htII
  · have hrew : ∑ p ∈ primeBucket (cfg.radix ^ k) M jp, ∑ q ∈ primeBucket (cfg.radix ^ k) M jq, ∑ r ∈ primeBucket (cfg.radix ^ k) M jr,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (jr + 1))).erase 1,
            cfg.weight k (p * q * r * n) =
        ∑ q ∈ primeBucket (cfg.radix ^ k) M jq, ∑ r ∈ primeBucket (cfg.radix ^ k) M jr, ∑ p ∈ primeBucket (cfg.radix ^ k) M jp,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (q * r * p) (bucketEdge (cfg.radix ^ k) M (jr + 1))).erase 1,
            cfg.weight k (q * r * p * n) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by
        have hmul : p * q * r = q * r * p := by ring
        rw [hmul]
    rw [hrew]
    exact good_box_2_1_typeII_le cfg hz1_2500 hz1_20 hzL hsum_inv _ _ _ hBq hBr hBp
      (primeBucket_disjoint hX1 hM (Nat.ne_of_lt hqr)) (hcase_pr _ _ jq jr rfl rfl (Or.inl hc3)) htII
  · have hrew : ∑ p ∈ primeBucket (cfg.radix ^ k) M jp, ∑ q ∈ primeBucket (cfg.radix ^ k) M jq, ∑ r ∈ primeBucket (cfg.radix ^ k) M jr,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (p * q * r) (bucketEdge (cfg.radix ^ k) M (jr + 1))).erase 1,
            cfg.weight k (p * q * r * n) =
        ∑ q ∈ primeBucket (cfg.radix ^ k) M jq, ∑ r ∈ primeBucket (cfg.radix ^ k) M jr, ∑ p ∈ primeBucket (cfg.radix ^ k) M jp,
          ∑ n ∈ (siftSet (cfg.radix ^ k) (q * r * p) (bucketEdge (cfg.radix ^ k) M (jr + 1))).erase 1,
            cfg.weight k (q * r * p * n) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by
        have hmul : p * q * r = q * r * p := by ring
        rw [hmul]
    rw [hrew]
    exact good_box_2_1_typeII_le cfg hz1_2500 hz1_20 hzL hsum_inv _ _ _ hBq hBr hBp
      (primeBucket_disjoint hX1 hM (Nat.ne_of_lt hqr)) (hcase_pr _ _ jq jr rfl rfl (Or.inr hc4)) htII

lemma prime_of_near_X_sift (cfg : Profile) {k d z n : ℕ} {c : ℝ}
    (hXgt1 : (1 : ℝ) < ((cfg.radix ^ k : ℕ) : ℝ))
    (hz20 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (z : ℝ))
    (hc_le : c ≤ (1 : ℝ) / 40)
    (hnear : ((cfg.radix ^ k : ℕ) : ℝ) ≤ (d : ℝ) * (z : ℝ) * ((cfg.radix ^ k : ℕ) : ℝ) ^ c)
    (hn : n ∈ (siftSet (cfg.radix ^ k) d z).erase 1) :
    n.Prime ∧ (z : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (z : ℝ) * ((cfg.radix ^ k : ℕ) : ℝ) ^ c := by
  have hne1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
  rcases mem_siftSet.mp (Finset.mem_erase.mp hn).2 with ⟨hn1, _, hdn, hnr⟩
  have hXpos : (0 : ℝ) < ((cfg.radix ^ k : ℕ) : ℝ) := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    by_contra hle; push Not at hle
    have hd0 : d = 0 := by exact_mod_cast (le_antisymm hle (Nat.cast_nonneg d))
    rw [hd0, Nat.cast_zero, zero_mul, zero_mul] at hnear; linarith
  have hzpos : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (by positivity) hz20
  have hn_lt_strip : (n : ℝ) < (z : ℝ) * ((cfg.radix ^ k : ℕ) : ℝ) ^ c := by
    have hdnR : (d : ℝ) * (n : ℝ) < ((cfg.radix ^ k : ℕ) : ℝ) := by exact_mod_cast hdn
    have h1 : (d : ℝ) * (n : ℝ) < (d : ℝ) * ((z : ℝ) * ((cfg.radix ^ k : ℕ) : ℝ) ^ c) := by
      have hrew : (d : ℝ) * ((z : ℝ) * ((cfg.radix ^ k : ℕ) : ℝ) ^ c) =
          (d : ℝ) * (z : ℝ) * ((cfg.radix ^ k : ℕ) : ℝ) ^ c := by ring
      linarith
    exact lt_of_mul_lt_mul_left h1 hdpos.le
  have hXc_lt_z : ((cfg.radix ^ k : ℕ) : ℝ) ^ c < (z : ℝ) :=
    (Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by linarith : c < (1 : ℝ) / 20)).trans_le hz20
  have hn_lt_z2 : (n : ℝ) < (z : ℝ) * (z : ℝ) :=
    hn_lt_strip.trans (mul_lt_mul_of_pos_left hXc_lt_z hzpos)
  have hn_prime : n.Prime := by
    by_contra hnp
    have hm := Nat.minFac_prime hne1
    have hge : z ≤ n.minFac := hnr n.minFac hm (Nat.minFac_dvd n)
    have hsq : n.minFac * n.minFac ≤ n := (sq n.minFac).symm ▸ Nat.minFac_sq_le_self hn1 hnp
    have hz2_le : z * z ≤ n := (Nat.mul_le_mul hge hge).trans hsq
    have hz2R : (z : ℝ) * (z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hz2_le
    linarith
  have hzn : z ≤ n := hnr n hn_prime (dvd_refl n)
  exact ⟨hn_prime, by exact_mod_cast hzn, hn_lt_strip.le⟩

lemma term4_bad_cases (cfg : Profile) {k M jp jq jr p q r : ℕ} {C : HarmanCutoffs}
    (hCX : C.X = cfg.radix ^ k) (hM10000 : 10000 ≤ M)
    (hX_100 : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hgap : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hz1_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((647 : ℝ) / 10000) ≤ (C.z₁ : ℝ))
    (hz2_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((36005 : ℝ) / 100000) ≤ (C.z₂ : ℝ))
    (hz3_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42485 : ℝ) / 100000) ≤ (C.z₃ : ℝ))
    (hpq : (p, q) ∈ reg2 C) (hr : r ∈ primeIco q (Nat.sqrt (C.X / (p * q)) + 1))
    (hnot3 : ¬ noTypeII3 C p q r)
    (hbp : p ∈ primeBucket (cfg.radix ^ k) M jp) (hbq : q ∈ primeBucket (cfg.radix ^ k) M jq)
    (hbr : r ∈ primeBucket (cfg.radix ^ k) M jr) (hbad : ¬ isGood3 C M jp jq jr) :
    let X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
    let δ : ℝ := (2 : ℝ) / (M : ℝ)
    (jp = jq ∨ jq = jr ∨ jp = jr) ∨
    ((C.z₁ : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    ((C.z₁ : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    ((C.z₁ : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (C.z₁ : ℝ) * X ^ δ) ∨
    ((C.z₂ : ℝ) / X ^ δ ≤ (p : ℝ) ∧ (p : ℝ) ≤ (C.z₂ : ℝ)) ∨
    ((C.z₃ : ℝ) ≤ ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) ≤ (C.z₃ : ℝ) * X ^ (2 * δ)) ∨
    ((C.z₅ : ℝ) / X ^ (2 * δ) ≤ ((p * q : ℕ) : ℝ) ∧ ((p * q : ℕ) : ℝ) ≤ (C.z₅ : ℝ)) ∨
    ((C.z₆ : ℝ) ≤ ((p * q * q : ℕ) : ℝ) ∧ ((p * q * q : ℕ) : ℝ) ≤ (C.z₆ : ℝ) * X ^ (3 * δ)) ∨
    (X ≤ ((p * q * r : ℕ) : ℝ) * (r : ℝ) * X ^ (4 * δ)) ∨
    (∃ Z ∈ ({C.z₂, C.z₃, C.z₅, C.z₆} : Finset ℕ),
      (Z : ℝ) / X ^ (2 * δ) ≤ ((p * r : ℕ) : ℝ) ∧ ((p * r : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ)) ∨
    (∃ Z ∈ ({C.z₂, C.z₃, C.z₅, C.z₆} : Finset ℕ),
      (Z : ℝ) / X ^ (2 * δ) ≤ ((q * r : ℕ) : ℝ) ∧ ((q * r : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ)) := by
  intro X δ
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hM1 : 1 ≤ M := by omega
  have hX1N : 1 ≤ cfg.radix ^ k := Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hpq' := Finset.mem_filter.mp hpq
  rcases mem_pairSet.mp hpq'.1 with ⟨hp_ico, hq_ico⟩
  have hp_ge_z1 : C.z₁ ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_ico).1).1
  have hp_lt_z2 : p < C.z₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_ico).1).2
  have hq_ge_z1 : C.z₁ ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq_ico).1).1
  have hq_lt_p : q < p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq_ico).1).2
  have hr_ge_q : q ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
  have hr_lt_sq : r < Nat.sqrt (C.X / (p * q)) + 1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).2
  have hr_ge_z1 : C.z₁ ≤ r := hq_ge_z1.trans hr_ge_q
  have hpq_ge_z3 : C.z₃ ≤ p * q := hpq'.2.2.1
  have hpq_lt_z5 : p * q < C.z₅ := hpq'.2.2.2.1
  have hpq2_ge_z6 : C.z₆ ≤ p * q * q := hpq'.2.2.2.2
  have hp_b := primeBucket_bounds cfg hM1 (bucketEdge_ge_2500_of_mem_z1 cfg hM10000 hX_100
    (hz1_lo.trans (Nat.cast_le.mpr hp_ge_z1)) (mem_primeBucket.mp hbp).2.1) hgap hbp
  have hq_b := primeBucket_bounds cfg hM1 (bucketEdge_ge_2500_of_mem_z1 cfg hM10000 hX_100
    (hz1_lo.trans (Nat.cast_le.mpr hq_ge_z1)) (mem_primeBucket.mp hbq).2.1) hgap hbq
  have hr_b := primeBucket_bounds cfg hM1 (bucketEdge_ge_2500_of_mem_z1 cfg hM10000 hX_100
    (hz1_lo.trans (Nat.cast_le.mpr hr_ge_z1)) (mem_primeBucket.mp hbr).2.1) hgap hbr
  set L := bucketEdge (cfg.radix ^ k) M
  by_cases h1 : L jp < C.z₁
  · right; left
    exact ⟨Nat.cast_le.mpr hp_ge_z1, hp_b.2.2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1.le) (by positivity))⟩
  by_cases h2 : L jq < C.z₁
  · right; right; left
    exact ⟨Nat.cast_le.mpr hq_ge_z1, hq_b.2.2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2.le) (by positivity))⟩
  by_cases h3 : L jr < C.z₁
  · right; right; right; left
    exact ⟨Nat.cast_le.mpr hr_ge_z1, hr_b.2.2.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h3.le) (by positivity))⟩
  by_cases h4 : jp = jq ∨ jq = jr ∨ jp = jr
  · exact Or.inl h4
  have hq_lt_jp : jq < jp := by
    by_contra hge; push Not at hge
    have hgt : jp < jq := by omega
    have hle : bucketEdge (cfg.radix ^ k) M (jp + 1) ≤ bucketEdge (cfg.radix ^ k) M jq := bucketEdge_mono hX1N hM1 (by omega)
    have hp_lt := (mem_primeBucket.mp hbp).2.1
    have hq_lo := (mem_primeBucket.mp hbq).1
    omega
  have hq_lt_jr : jq < jr := by
    by_contra hge; push Not at hge
    have hgt : jr < jq := by omega
    have hle : bucketEdge (cfg.radix ^ k) M (jr + 1) ≤ bucketEdge (cfg.radix ^ k) M jq := bucketEdge_mono hX1N hM1 (by omega)
    have hr_lt := (mem_primeBucket.mp hbr).2.1
    have hq_lo := (mem_primeBucket.mp hbq).1
    omega
  have hpr_ne : jp ≠ jr := fun h => h4 (Or.inr (Or.inr h))
  by_cases h5 : C.z₂ < L (jp + 1)
  · right; right; right; right; left
    refine ⟨?_, Nat.cast_le.mpr hp_lt_z2.le⟩
    rw [div_le_iff₀ (by positivity)]
    exact (Nat.cast_le.mpr h5.le).trans hp_b.2.2.1
  by_cases h6 : L jp * L jq < C.z₃
  · right; right; right; right; right; left
    refine ⟨Nat.cast_le.mpr hpq_ge_z3, ?_⟩
    rw [Nat.cast_mul]
    have hpow : X ^ δ * X ^ δ = X ^ (2 * δ) := by rw [← Real.rpow_add hXpos]; ring_nf
    have hm : (p : ℝ) * (q : ℝ) ≤ (L jp : ℝ) * X ^ δ * ((L jq : ℝ) * X ^ δ) :=
      mul_le_mul hp_b.2.2.2 hq_b.2.2.2 (Nat.cast_nonneg _) (by positivity)
    calc (p : ℝ) * (q : ℝ) ≤ (L jp : ℝ) * X ^ δ * ((L jq : ℝ) * X ^ δ) := hm
      _ = ((L jp * L jq : ℕ) : ℝ) * (X ^ δ * X ^ δ) := by rw [Nat.cast_mul]; ring
      _ = ((L jp * L jq : ℕ) : ℝ) * X ^ (2 * δ) := by rw [hpow]
      _ ≤ (C.z₃ : ℝ) * X ^ (2 * δ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h6.le) (by positivity)
  by_cases h7 : C.z₅ < L (jp + 1) * L (jq + 1)
  · right; right; right; right; right; right; left
    refine ⟨?_, Nat.cast_le.mpr hpq_lt_z5.le⟩
    rw [div_le_iff₀ (by positivity), Nat.cast_mul]
    have hpow : X ^ δ * X ^ δ = X ^ (2 * δ) := by rw [← Real.rpow_add hXpos]; ring_nf
    have hm : (L (jp + 1) : ℝ) * (L (jq + 1) : ℝ) ≤ (p : ℝ) * X ^ δ * ((q : ℝ) * X ^ δ) :=
      mul_le_mul hp_b.2.2.1 hq_b.2.2.1 (Nat.cast_nonneg _) (by positivity)
    have hleR : (C.z₅ : ℝ) ≤ (L (jp + 1) : ℝ) * (L (jq + 1) : ℝ) := by exact_mod_cast h7.le
    calc (C.z₅ : ℝ) ≤ (L (jp + 1) : ℝ) * (L (jq + 1) : ℝ) := hleR
      _ ≤ (p : ℝ) * X ^ δ * ((q : ℝ) * X ^ δ) := hm
      _ = (p : ℝ) * (q : ℝ) * (X ^ δ * X ^ δ) := by ring
      _ = (p : ℝ) * (q : ℝ) * X ^ (2 * δ) := by rw [hpow]
  by_cases h8 : L jp * L jq * L jq < C.z₆
  · right; right; right; right; right; right; right; left
    refine ⟨Nat.cast_le.mpr hpq2_ge_z6, ?_⟩
    push_cast
    have hm1 := mul_le_mul hp_b.2.2.2 hq_b.2.2.2 (Nat.cast_nonneg _) (by positivity)
    have hm2 := mul_le_mul hm1 hq_b.2.2.2 (Nat.cast_nonneg _) (by positivity)
    have hpow : X ^ δ * X ^ δ * X ^ δ = X ^ (3 * δ) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; ring_nf
    have hleR : ((L jp * L jq * L jq : ℕ) : ℝ) ≤ (C.z₆ : ℝ) := by exact_mod_cast h8.le
    push_cast at hleR
    calc (p : ℝ) * (q : ℝ) * (q : ℝ)
        ≤ (L jp : ℝ) * X ^ δ * ((L jq : ℝ) * X ^ δ) * ((L jq : ℝ) * X ^ δ) := hm2
      _ = ((L jp : ℝ) * (L jq : ℝ) * (L jq : ℝ)) * (X ^ δ * X ^ δ * X ^ δ) := by ring
      _ ≤ (C.z₆ : ℝ) * X ^ (3 * δ) := by rw [hpow]; exact mul_le_mul_of_nonneg_right hleR (by positivity)
  by_cases h9 : cfg.radix ^ k < L (jp + 1) * L (jq + 1) * L (jr + 1) * L (jr + 1)
  · right; right; right; right; right; right; right; right; left
    have hleR : X ≤ (L (jp + 1) : ℝ) * (L (jq + 1) : ℝ) * (L (jr + 1) : ℝ) * (L (jr + 1) : ℝ) := by
      dsimp [X]; exact_mod_cast h9.le
    have hm1 := mul_le_mul hp_b.2.2.1 hq_b.2.2.1 (Nat.cast_nonneg _) (by positivity)
    have hm2 := mul_le_mul hm1 hr_b.2.2.1 (Nat.cast_nonneg _) (by positivity)
    have hm3 := mul_le_mul hm2 hr_b.2.2.1 (Nat.cast_nonneg _) (by positivity)
    have hpow : X ^ δ * X ^ δ * X ^ δ * X ^ δ = X ^ (4 * δ) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; ring_nf
    push_cast
    calc X ≤ (L (jp + 1) : ℝ) * (L (jq + 1) : ℝ) * (L (jr + 1) : ℝ) * (L (jr + 1) : ℝ) := hleR
      _ ≤ (p : ℝ) * X ^ δ * ((q : ℝ) * X ^ δ) * ((r : ℝ) * X ^ δ) * ((r : ℝ) * X ^ δ) := hm3
      _ = (p : ℝ) * (q : ℝ) * (r : ℝ) * (r : ℝ) * (X ^ δ * X ^ δ * X ^ δ * X ^ δ) := by ring
      _ = (p : ℝ) * (q : ℝ) * (r : ℝ) * (r : ℝ) * X ^ (4 * δ) := by rw [hpow]
  have hnot_cases : ¬ ((C.z₂ ≤ L jp * L jr ∧ L (jp + 1) * L (jr + 1) ≤ C.z₃) ∨
      (C.z₅ ≤ L jp * L jr ∧ L (jp + 1) * L (jr + 1) ≤ C.z₆) ∨
      (C.z₂ ≤ L jq * L jr ∧ L (jq + 1) * L (jr + 1) ≤ C.z₃) ∨
      (C.z₅ ≤ L jq * L jr ∧ L (jq + 1) * L (jr + 1) ≤ C.z₆)) := by
    intro hc
    apply hbad; unfold isGood3; rw [hCX]
    exact ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt h2, Nat.le_of_not_lt h3, hq_lt_jp, hq_lt_jr, hpr_ne,
      Nat.le_of_not_lt h5, Nat.le_of_not_lt h6, Nat.le_of_not_lt h7, Nat.le_of_not_lt h8, Nat.le_of_not_lt h9, hc⟩
  have hr_lt_z2 : r < C.z₂ := by
    have hr2_le : r * r ≤ C.X / (p * q) := Nat.le_sqrt.mp (by omega)
    have hpqr2 : p * q * (r * r) ≤ C.X := by
      have := Nat.mul_le_mul_left (p * q) hr2_le
      exact this.trans (Nat.mul_div_le C.X (p * q))
    have hr2R : (r : ℝ) * (r : ℝ) ≤ X ^ ((57515 : ℝ) / 100000) := by
      have h1 : X ^ ((42485 : ℝ) / 100000) * ((r : ℝ) * (r : ℝ)) ≤ X := by
        have hpqR : X ^ ((42485 : ℝ) / 100000) ≤ ((p * q : ℕ) : ℝ) := hz3_lo.trans (Nat.cast_le.mpr hpq_ge_z3)
        have hle : ((p * q : ℕ) : ℝ) * ((r : ℝ) * (r : ℝ)) ≤ X := by
          dsimp [X]; rw [← hCX]; exact_mod_cast hpqr2
        exact (mul_le_mul_of_nonneg_right hpqR (by positivity)).trans hle
      have h2 : X = X ^ ((42485 : ℝ) / 100000) * X ^ ((57515 : ℝ) / 100000) := by
        rw [← Real.rpow_add hXpos]; norm_num
      conv_rhs at h1 => rw [h2]
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hrR : (r : ℝ) < (C.z₂ : ℝ) := by
      by_contra hge; push Not at hge
      have hrz : X ^ ((36005 : ℝ) / 100000) ≤ (r : ℝ) := hz2_lo.trans hge
      have hsq := mul_le_mul hrz hrz (by positivity) (by positivity)
      rw [← Real.rpow_add hXpos] at hsq
      have hXgt1 : 1 < X := by
        have h := hX_100; have h2 : X ^ ((1 : ℝ) / 100) ≤ X :=
          (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans_eq (Real.rpow_one X)
        linarith
      have hlt : X ^ ((57515 : ℝ) / 100000) < X ^ ((36005 : ℝ) / 100000 + (36005 : ℝ) / 100000) :=
        Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num)
      linarith
    exact_mod_cast hrR
  have hpr_or_qr : inTypeII C (p * r) ∨ inTypeII C (q * r) := by
    by_contra hneither; push Not at hneither
    apply hnot3
    have hz23 : C.z₂ ≤ C.z₃ := C.h23; have hz35 : C.z₃ ≤ C.z₅ := le_trans C.h34 C.h45
    have hz56 : C.z₅ ≤ C.z₆ := C.h56
    have hpqr_ge_z6 : C.z₆ ≤ p * q * r := hpq2_ge_z6.trans (Nat.mul_le_mul_left (p * q) hr_ge_q)
    refine ⟨?_, ?_, ?_, ?_, hneither.1, hneither.2, ?_⟩ <;> (unfold inTypeII; omega)
  have hstrip_of_in : ∀ (a b ja jb : ℕ),
      (a : ℝ) ≤ (L ja : ℝ) * X ^ δ → (L (ja + 1) : ℝ) ≤ (a : ℝ) * X ^ δ →
      (b : ℝ) ≤ (L jb : ℝ) * X ^ δ → (L (jb + 1) : ℝ) ≤ (b : ℝ) * X ^ δ →
      inTypeII C (a * b) →
      ¬ (C.z₂ ≤ L ja * L jb ∧ L (ja + 1) * L (jb + 1) ≤ C.z₃) →
      ¬ (C.z₅ ≤ L ja * L jb ∧ L (ja + 1) * L (jb + 1) ≤ C.z₆) →
      ∃ Z ∈ ({C.z₂, C.z₃, C.z₅, C.z₆} : Finset ℕ),
        (Z : ℝ) / X ^ (2 * δ) ≤ ((a * b : ℕ) : ℝ) ∧ ((a * b : ℕ) : ℝ) ≤ (Z : ℝ) * X ^ (2 * δ) := by
    intro a b ja jb ha_u ha_l hb_u hb_l hin hnA hnB
    have hX2 : 1 ≤ X ^ (2 * δ) := Real.one_le_rpow hX1 (by positivity)
    have hpow : X ^ δ * X ^ δ = X ^ (2 * δ) := by rw [← Real.rpow_add hXpos]; ring_nf
    have hup : ((a * b : ℕ) : ℝ) ≤ ((L ja * L jb : ℕ) : ℝ) * X ^ (2 * δ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      calc (a : ℝ) * (b : ℝ) ≤ (L ja : ℝ) * X ^ δ * ((L jb : ℝ) * X ^ δ) :=
            mul_le_mul ha_u hb_u (Nat.cast_nonneg _) (by positivity)
        _ = (L ja : ℝ) * (L jb : ℝ) * (X ^ δ * X ^ δ) := by ring
        _ = (L ja : ℝ) * (L jb : ℝ) * X ^ (2 * δ) := by rw [hpow]
    have hdn : ((L (ja + 1) * L (jb + 1) : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) * X ^ (2 * δ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      calc (L (ja + 1) : ℝ) * (L (jb + 1) : ℝ) ≤ (a : ℝ) * X ^ δ * ((b : ℝ) * X ^ δ) :=
            mul_le_mul ha_l hb_l (Nat.cast_nonneg _) (by positivity)
        _ = (a : ℝ) * (b : ℝ) * (X ^ δ * X ^ δ) := by ring
        _ = (a : ℝ) * (b : ℝ) * X ^ (2 * δ) := by rw [hpow]
    rcases hin with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · by_cases hA1 : L ja * L jb < C.z₂
      · refine ⟨C.z₂, by simp, ?_, hup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA1.le) (by positivity))⟩
        exact (div_le_self (Nat.cast_nonneg _) hX2).trans (Nat.cast_le.mpr hlo)
      · have hA2 : C.z₃ < L (ja + 1) * L (jb + 1) := by omega
        refine ⟨C.z₃, by simp, ?_, (Nat.cast_le.mpr hhi.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX2)⟩
        rw [div_le_iff₀ (by positivity)]
        exact (Nat.cast_le.mpr hA2.le).trans hdn
    · by_cases hB1 : L ja * L jb < C.z₅
      · refine ⟨C.z₅, by simp, ?_, hup.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB1.le) (by positivity))⟩
        exact (div_le_self (Nat.cast_nonneg _) hX2).trans (Nat.cast_le.mpr hlo)
      · have hB2 : C.z₆ < L (ja + 1) * L (jb + 1) := by omega
        refine ⟨C.z₆, by simp, ?_, (Nat.cast_le.mpr hhi.le).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hX2)⟩
        rw [div_le_iff₀ (by positivity)]
        exact (Nat.cast_le.mpr hB2.le).trans hdn
  rcases hpr_or_qr with hpr_in | hqr_in
  · right; right; right; right; right; right; right; right; right; left
    exact hstrip_of_in p r jp jr hp_b.2.2.2 hp_b.2.2.1 hr_b.2.2.2 hr_b.2.2.1 hpr_in
      (fun h => hnot_cases (Or.inl h)) (fun h => hnot_cases (Or.inr (Or.inl h)))
  · right; right; right; right; right; right; right; right; right; right
    exact hstrip_of_in q r jq jr hq_b.2.2.2 hq_b.2.2.1 hr_b.2.2.2 hr_b.2.2.1 hqr_in
      (fun h => hnot_cases (Or.inr (Or.inr (Or.inl h)))) (fun h => hnot_cases (Or.inr (Or.inr (Or.inr h))))

lemma term4_n1_bd (cfg : Profile) {k : ℕ} {ε : ℝ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (T_all : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ t ∈ T_all, t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P ∧ t.1 * t.2.1 * t.2.2 < cfg.radix ^ (k - k / 30000))
    (hsm : ∀ (S : Finset ℕ) (α : ℕ → ℝ),
      (∀ d ∈ S, d < cfg.radix ^ (k - k / 30000) ∧ |α d| ≤ 6) →
      |∑ d ∈ S, α d * cfg.weight k d| ≤ (ε / 10) * (cfg.mass k / (k : ℝ))) :
    |∑ t ∈ T_all, cfg.weight k (t.1 * t.2.1 * t.2.2)| ≤
      (ε / 10) * (cfg.mass k / (k : ℝ)) := by
  set S_img : Finset ℕ := T_all.image (fun t => t.1 * t.2.1 * t.2.2)
  let α : ℕ → ℝ := fun d => ((T_all.filter (fun t => t.1 * t.2.1 * t.2.2 = d)).card : ℝ)
  have hfib_rew : ∑ t ∈ T_all, cfg.weight k (t.1 * t.2.1 * t.2.2) =
      ∑ d ∈ S_img, α d * cfg.weight k d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ × ℕ × ℕ => t.1 * t.2.1 * t.2.2)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [α]
    rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]), Finset.sum_const, nsmul_eq_mul]
  rw [hfib_rew]
  have hα_bd : ∀ d ∈ S_img, d < cfg.radix ^ (k - k / 30000) ∧ |α d| ≤ 6 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨t₀, ht₀, rfl⟩
    refine ⟨(hT t₀ ht₀).2.2.2, ?_⟩
    dsimp only [α]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    set F := T_all.filter (fun t => t.1 * t.2.1 * t.2.2 = t₀.1 * t₀.2.1 * t₀.2.2)
    have hP0 := hT t₀ ht₀
    have hp0 := hP t₀.1 hP0.1; have hq0 := hP t₀.2.1 hP0.2.1; have hr0 := hP t₀.2.2 hP0.2.2.1
    have hsub_r : F.image (fun t : ℕ × ℕ × ℕ => t.2.2) ⊆ {t₀.1, t₀.2.1, t₀.2.2} := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨t, htF, rfl⟩
      have ht' := Finset.mem_filter.mp htF
      have hcp := hP t.2.2 (hT t ht'.1).2.2.1
      have hdvd : t.2.2 ∣ t₀.1 * t₀.2.1 * t₀.2.2 := ⟨t.1 * t.2.1, by linarith [ht'.2, mul_comm (t.1 * t.2.1) t.2.2]⟩
      rcases hcp.dvd_mul.mp hdvd with hab | hc_d
      · rcases hcp.dvd_mul.mp hab with ha_d | hb_d
        · rw [(Nat.prime_dvd_prime_iff_eq hcp hp0).mp ha_d]; simp
        · rw [(Nat.prime_dvd_prime_iff_eq hcp hq0).mp hb_d]; simp
      · rw [(Nat.prime_dvd_prime_iff_eq hcp hr0).mp hc_d]; simp
    have hcard_r : (F.image (fun t : ℕ × ℕ × ℕ => t.2.2)).card ≤ 3 := by
      have h1 : ({t₀.1, t₀.2.1, t₀.2.2} : Finset ℕ).card ≤ 3 := by
        calc ({t₀.1, t₀.2.1, t₀.2.2} : Finset ℕ).card ≤ ({t₀.2.1, t₀.2.2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({t₀.2.2} : Finset ℕ).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      exact (Finset.card_le_card hsub_r).trans h1
    have hcard_F : F.card ≤ 6 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun t : ℕ × ℕ × ℕ => t.2.2)
        (fun t ht => Finset.mem_image_of_mem (fun t : ℕ × ℕ × ℕ => t.2.2) ht)]
      calc ∑ c ∈ F.image (fun t : ℕ × ℕ × ℕ => t.2.2), (F.filter (fun t => t.2.2 = c)).card
          ≤ ∑ _c ∈ F.image (fun t : ℕ × ℕ × ℕ => t.2.2), 2 := by
            refine Finset.sum_le_sum fun c hc => ?_
            rcases Finset.mem_image.mp hc with ⟨t₁, ht₁, rfl⟩
            have hc1p := hP t₁.2.2 (hT t₁ (Finset.mem_filter.mp ht₁).1).2.2.1
            set Fc := F.filter (fun t => t.2.2 = t₁.2.2)
            have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1)) (Fc : Set _) := by
              intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              have hc1 := (Finset.mem_filter.mp h₁).2; have hc2 := (Finset.mem_filter.mp h₂).2
              subst hc1; subst hc2; rfl
            rw [← Finset.card_image_of_injOn hinj]
            have hsub2 : Fc.image (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1)) ⊆
                (P ×ˢ P).filter (fun ab => ab.1 * ab.2 = (t₀.1 * t₀.2.1 * t₀.2.2) / t₁.2.2) := by
              intro ab hab
              rcases Finset.mem_image.mp hab with ⟨t', ht', rfl⟩
              have hF' := (Finset.mem_filter.mp ht').1
              have hc' : t'.2.2 = t₁.2.2 := (Finset.mem_filter.mp ht').2
              have hP' := hT t' (Finset.mem_filter.mp hF').1
              have hmul : t'.1 * t'.2.1 * t₁.2.2 = t₀.1 * t₀.2.1 * t₀.2.2 := by rw [← hc']; exact (Finset.mem_filter.mp hF').2
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP'.1, hP'.2.1⟩,
                by rw [← hmul, Nat.mul_div_cancel _ hc1p.pos]⟩
            exact (Finset.card_le_card hsub2).trans (card_prime_pair_mul_eq_le_two (P ×ˢ P) _ fun y hy =>
              ⟨hP y.1 (Finset.mem_product.mp hy).1, hP y.2 (Finset.mem_product.mp hy).2⟩)
        _ = (F.image (fun t : ℕ × ℕ × ℕ => t.2.2)).card * 2 := by simp
        _ ≤ 3 * 2 := Nat.mul_le_mul_right 2 hcard_r
        _ = 6 := by norm_num
    exact_mod_cast hcard_F
  exact hsm S_img α hα_bd

lemma term4_good_diag_bd (cfg : Profile) {k M D_max : ℕ} {B_pair : ℝ} {C : HarmanCutoffs}
    (hCX : C.X = cfg.radix ^ k) (hM10000 : 10000 ≤ M)
    (hX_100 : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hgap : (2 : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (M : ℝ)))
    (hz1_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((647 : ℝ) / 10000) ≤ (C.z₁ : ℝ))
    (hz1_20 : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20) ≤ (C.z₁ : ℝ))
    (hz3_lo : ((cfg.radix ^ k : ℕ) : ℝ) ^ ((42485 : ℝ) / 100000) ≤ (C.z₃ : ℝ))
    (hle_Dmax : ∀ {n : ℕ}, (n : ℝ) ≤ ((cfg.radix ^ k : ℕ) : ℝ) ^ ((644 : ℝ) / 1000) → n ≤ D_max)
    (T_all : Finset (ℕ × ℕ × ℕ))
    (hT_info : ∀ t ∈ T_all, t.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ t.2.1 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧
      t.2.2 ∈ primeIco C.z₁ (cfg.radix ^ k) ∧ C.z₃ ≤ t.1 * t.2.1 ∧ t.1 * t.2.1 * t.2.2 * t.2.2 ≤ cfg.radix ^ k)
    (hB_pair : ∑ j ∈ (Finset.range M).filter (fun j => C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j),
      ∑ x ∈ primeBucket (cfg.radix ^ k) M j, ∑ y ∈ primeBucket (cfg.radix ^ k) M j,
        (if x * y ≤ D_max then ∑ m ∈ siftSet (cfg.radix ^ k) (x * y) C.z₁, |cfg.weight k (x * y * m)| else 0) ≤ B_pair) :
    let J3 := (Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M
    let box3 : (ℕ × ℕ) × ℕ → Finset (ℕ × ℕ × ℕ) := fun j =>
      T_all.filter (fun t => t.1 ∈ primeBucket (cfg.radix ^ k) M j.1.1 ∧
        t.2.1 ∈ primeBucket (cfg.radix ^ k) M j.1.2 ∧ t.2.2 ∈ primeBucket (cfg.radix ^ k) M j.2)
    |∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
        ∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 \
            siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| ≤ 400 * B_pair := by
  intro J3 box3
  set X : ℝ := ((cfg.radix ^ k : ℕ) : ℝ)
  set P := primeIco C.z₁ (cfg.radix ^ k)
  set δ : ℝ := (2 : ℝ) / (M : ℝ)
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hX1N : 1 ≤ cfg.radix ^ k := Nat.one_le_pow k cfg.radix (lt_of_lt_of_le (by decide : 0 < 16) cfg.large)
  have hM1 : 1 ≤ M := by omega
  have hδ_le : δ ≤ (2 : ℝ) / 10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hM10000)
  have hP_spec : ∀ p ∈ P, p.Prime ∧ C.z₁ ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set LHS_set := ((J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2)).sigma (fun j =>
    (box3 j).sigma (fun t => (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 \
      siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1)))
  set RHS_set := (((Finset.range M).filter (fun jr => C.z₁ ≤ bucketEdge (cfg.radix ^ k) M jr)).sigma (fun jr =>
    (primeBucket (cfg.radix ^ k) M jr).sigma (fun r =>
      ((primeBucket (cfg.radix ^ k) M jr).filter (fun p' => r * p' ≤ D_max)).sigma (fun p' =>
        P.sigma (fun p => P.sigma (fun q => siftSet (cfg.radix ^ k) (r * p' * p * q) C.z₁))))))
  have hstep1 : ∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
        |∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 \
            siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
          cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| ≤
      ∑ jr ∈ (Finset.range M).filter (fun jr => C.z₁ ≤ bucketEdge (cfg.radix ^ k) M jr),
        ∑ r ∈ primeBucket (cfg.radix ^ k) M jr, ∑ p' ∈ primeBucket (cfg.radix ^ k) M jr,
          (if r * p' ≤ D_max then ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (r * p' * p * q) C.z₁,
            |cfg.weight k (r * p' * p * q * m)| else 0) := by
    have hlhs_le : ∑ j ∈ J3.filter (fun j => isGood3 C M j.1.1 j.1.2 j.2),
          |∑ t ∈ box3 j, ∑ n ∈ (siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) t.2.2 \
              siftSet (cfg.radix ^ k) (t.1 * t.2.1 * t.2.2) (bucketEdge (cfg.radix ^ k) M (j.2 + 1))).erase 1,
            cfg.weight k (t.1 * t.2.1 * t.2.2 * n)| ≤
        ∑ y ∈ LHS_set, |cfg.weight k (y.2.1.1 * y.2.1.2.1 * y.2.1.2.2 * y.2.2)| := by
      rw [Finset.sum_sigma]; refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_sigma]; exact Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
    have hrhs_eq : ∑ jr ∈ (Finset.range M).filter (fun jr => C.z₁ ≤ bucketEdge (cfg.radix ^ k) M jr),
          ∑ r ∈ primeBucket (cfg.radix ^ k) M jr, ∑ p' ∈ primeBucket (cfg.radix ^ k) M jr,
            (if r * p' ≤ D_max then ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (r * p' * p * q) C.z₁,
              |cfg.weight k (r * p' * p * q * m)| else 0) =
        ∑ z ∈ RHS_set, |cfg.weight k (z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2.1 * z.2.2.2.2.2)| := by
      dsimp only [RHS_set]
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun jr _ => ?_
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_sigma, Finset.sum_filter]; refine Finset.sum_congr rfl fun p' _ => ?_
      split_ifs
      · rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_sigma]
      · rfl
    rw [hrhs_eq]; refine hlhs_le.trans ?_
    let φ : (Σ _ : (ℕ × ℕ) × ℕ, Σ _ : ℕ × ℕ × ℕ, ℕ) →
        (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
      fun y => ⟨y.1.2, y.2.1.2.2, y.2.2.minFac, y.2.1.1, y.2.1.2.1, y.2.2 / y.2.2.minFac⟩
    have hφ_mem : ∀ y ∈ LHS_set, φ y ∈ RHS_set := by
      intro ⟨j, ⟨p, q, r⟩, n⟩ hy
      rcases Finset.mem_sigma.mp hy with ⟨hj, htn⟩
      rcases Finset.mem_sigma.mp htn with ⟨ht, hn⟩
      have hj' := Finset.mem_filter.mp hj; have ht' := Finset.mem_filter.mp ht
      have hPt := hT_info (p, q, r) ht'.1
      have hne1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
      rcases Finset.mem_sdiff.mp (Finset.mem_erase.mp hn).2 with ⟨hn_s, hn_notL⟩
      rcases mem_siftSet.mp hn_s with ⟨hn1, _, hdn, hnr⟩
      dsimp only at hne1 hn1 hdn hnr
      have hp'_pr : n.minFac.Prime := Nat.minFac_prime hne1
      have hp'_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hr_le_p' : r ≤ n.minFac := hnr n.minFac hp'_pr hp'_dvd
      have hp'_lt_L : n.minFac < bucketEdge (cfg.radix ^ k) M (j.2 + 1) := by
        by_contra hge; push Not at hge
        have hn2 : 2 ≤ n := by omega
        exact hn_notL (mem_siftSet.mpr ⟨hn1, Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left n
          (Nat.mul_pos (Nat.mul_pos (hP_spec p hPt.1).1.pos (hP_spec q hPt.2.1).1.pos) (hP_spec r hPt.2.2.1).1.pos)) hdn,
          hdn, (isRough_iff_le_minFac hn2).mpr hge⟩)
      have hrb := mem_primeBucket.mp ht'.2.2.2
      have hp'_mem : n.minFac ∈ primeBucket (cfg.radix ^ k) M j.2 :=
        mem_primeBucket.mpr ⟨hrb.1.trans hr_le_p', hp'_lt_L, hp'_pr⟩
      have hrp'_le : r * n.minFac ≤ D_max := by
        have hr_b := primeBucket_bounds cfg hM1 (bucketEdge_ge_2500_of_mem_z1 cfg hM10000 hX_100
          (hz1_lo.trans (Nat.cast_le.mpr (hP_spec r hPt.2.2.1).2)) hrb.2.1) hgap ht'.2.2.2
        have hp'_leR : (n.minFac : ℝ) ≤ (r : ℝ) * X ^ δ := (Nat.cast_le.mpr hp'_lt_L.le).trans hr_b.2.2.1
        have hr2_le : (r : ℝ) * (r : ℝ) ≤ X ^ ((57515 : ℝ) / 100000) := by
          have h1 : X ^ ((42485 : ℝ) / 100000) * ((r : ℝ) * (r : ℝ)) ≤ X := by
            have hle : ((p * q : ℕ) : ℝ) * ((r : ℝ) * (r : ℝ)) ≤ X := by
              have h2 : p * q * (r * r) ≤ cfg.radix ^ k := by linarith [hPt.2.2.2.2, show p * q * (r * r) = p * q * r * r by ring]
              dsimp [X]; exact_mod_cast h2
            exact (mul_le_mul_of_nonneg_right (hz3_lo.trans (Nat.cast_le.mpr hPt.2.2.2.1)) (by positivity)).trans hle
          have h2 : X = X ^ ((42485 : ℝ) / 100000) * X ^ ((57515 : ℝ) / 100000) := by
            rw [← Real.rpow_add hXpos]; norm_num
          conv_rhs at h1 => rw [h2]
          exact le_of_mul_le_mul_left h1 (by positivity)
        refine hle_Dmax ?_
        rw [Nat.cast_mul]
        calc (r : ℝ) * (n.minFac : ℝ) ≤ (r : ℝ) * ((r : ℝ) * X ^ δ) := mul_le_mul_of_nonneg_left hp'_leR (Nat.cast_nonneg _)
          _ = (r : ℝ) * (r : ℝ) * X ^ δ := by ring
          _ ≤ X ^ ((57515 : ℝ) / 100000) * X ^ ((2 : ℝ) / 10000) :=
              mul_le_mul hr2_le (Real.rpow_le_rpow_of_exponent_le hX1 hδ_le) (by positivity) (by positivity)
          _ = X ^ ((57535 : ℝ) / 100000) := by rw [← Real.rpow_add hXpos]; norm_num
          _ ≤ X ^ ((644 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      have hm_eq : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hp'_dvd
      have hm1 : 1 ≤ n / n.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp'_pr.pos
      have hmul_lt : r * n.minFac * p * q * (n / n.minFac) < cfg.radix ^ k := by
        have heq : r * n.minFac * p * q * (n / n.minFac) = p * q * r * (n.minFac * (n / n.minFac)) := by ring
        rw [heq, hm_eq]; exact hdn
      have hm_ltX : n / n.minFac < cfg.radix ^ k := Nat.lt_of_le_of_lt (Nat.div_le_self n _) (mem_siftSet.mp hn_s).2.1
      have hm_r : isRough C.z₁ (n / n.minFac) := fun l hl hldvd =>
        (hP_spec r hPt.2.2.1).2.trans (hnr l hl (dvd_trans hldvd (Nat.div_dvd_of_dvd hp'_dvd)))
      have hj_r := (Finset.mem_product.mp hj'.1).2
      have hzr : C.z₁ ≤ bucketEdge (cfg.radix ^ k) M j.2 := by
        have hg := hj'.2; unfold isGood3 at hg; rw [hCX] at hg; exact hg.2.2.1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hj_r, hzr⟩,
        Finset.mem_sigma.mpr ⟨ht'.2.2.2,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hp'_mem, hrp'_le⟩,
            Finset.mem_sigma.mpr ⟨hPt.1, Finset.mem_sigma.mpr ⟨hPt.2.1,
              mem_siftSet.mpr ⟨hm1, hm_ltX, hmul_lt, hm_r⟩⟩⟩⟩⟩⟩
    have hφ_inj : Set.InjOn φ (LHS_set : Set _) := by
      intro ⟨j₁, ⟨p₁, q₁, r₁⟩, n₁⟩ h₁ ⟨j₂, ⟨p₂, q₂, r₂⟩, n₂⟩ h₂ heq
      dsimp only [φ] at heq
      have h1' := Finset.mem_sigma.mp h₁; have h2' := Finset.mem_sigma.mp h₂
      have ht1 := Finset.mem_sigma.mp h1'.2; have ht2 := Finset.mem_sigma.mp h2'.2
      have hb1 := (Finset.mem_filter.mp ht1.1).2; have hb2 := (Finset.mem_filter.mp ht2.1).2
      have heq_jr : j₁.2 = j₂.2 := congrArg Sigma.fst heq
      have heq1 := eq_of_heq (Sigma.mk.inj heq).2
      have heq_r : r₁ = r₂ := congrArg Sigma.fst heq1
      have heq2 := eq_of_heq (Sigma.mk.inj heq1).2
      have heq_mf : n₁.minFac = n₂.minFac := congrArg Sigma.fst heq2
      have heq3 := eq_of_heq (Sigma.mk.inj heq2).2
      have heq_p : p₁ = p₂ := congrArg Sigma.fst heq3
      have heq4 := eq_of_heq (Sigma.mk.inj heq3).2
      have heq_q : q₁ = q₂ := congrArg Sigma.fst heq4
      have heq_div : n₁ / n₁.minFac = n₂ / n₂.minFac := eq_of_heq (Sigma.mk.inj heq4).2
      have hn_eq : n₁ = n₂ := by
        rw [← Nat.mul_div_cancel' (Nat.minFac_dvd n₁), ← Nat.mul_div_cancel' (Nat.minFac_dvd n₂), heq_div, heq_mf]
      subst heq_p; subst heq_q; subst heq_r; subst hn_eq
      have ejp := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp hb1.1).1, (mem_primeBucket.mp hb1.1).2.1⟩
        ⟨(mem_primeBucket.mp hb2.1).1, (mem_primeBucket.mp hb2.1).2.1⟩
      have ejq := bucketEdge_idx_unique hX1N hM1 ⟨(mem_primeBucket.mp hb1.2.1).1, (mem_primeBucket.mp hb1.2.1).2.1⟩
        ⟨(mem_primeBucket.mp hb2.2.1).1, (mem_primeBucket.mp hb2.2.1).2.1⟩
      rcases j₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases j₂ with ⟨⟨a₂, b₂⟩, c₂⟩
      dsimp only at ejp ejq heq_jr; subst ejp; subst ejq; subst heq_jr; rfl
    calc ∑ y ∈ LHS_set, |cfg.weight k (y.2.1.1 * y.2.1.2.1 * y.2.1.2.2 * y.2.2)|
        = ∑ z ∈ LHS_set.image φ, |cfg.weight k (z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2.1 * z.2.2.2.2.2)| := by
          rw [Finset.sum_image (fun a ha b hb h => hφ_inj ha hb h)]
          refine Finset.sum_congr rfl fun ⟨j, ⟨p, q, r⟩, n⟩ _ => ?_
          have hmul : r * n.minFac * p * q * (n / n.minFac) = p * q * r * (n.minFac * (n / n.minFac)) := by ring
          dsimp only [φ]; rw [hmul, Nat.mul_div_cancel' (Nat.minFac_dvd n)]
      _ ≤ ∑ z ∈ RHS_set, |cfg.weight k (z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2.1 * z.2.2.2.2.2)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hφ_mem) fun _ _ _ => abs_nonneg _
  refine hstep1.trans ?_
  have hstep2 : ∑ jr ∈ (Finset.range M).filter (fun jr => C.z₁ ≤ bucketEdge (cfg.radix ^ k) M jr),
        ∑ r ∈ primeBucket (cfg.radix ^ k) M jr, ∑ p' ∈ primeBucket (cfg.radix ^ k) M jr,
          (if r * p' ≤ D_max then ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ siftSet (cfg.radix ^ k) (r * p' * p * q) C.z₁,
            |cfg.weight k (r * p' * p * q * m)| else 0) ≤
      400 * ∑ jr ∈ (Finset.range M).filter (fun jr => C.z₁ ≤ bucketEdge (cfg.radix ^ k) M jr),
        ∑ r ∈ primeBucket (cfg.radix ^ k) M jr, ∑ p' ∈ primeBucket (cfg.radix ^ k) M jr,
          (if r * p' ≤ D_max then ∑ m ∈ siftSet (cfg.radix ^ k) (r * p') C.z₁,
            |cfg.weight k (r * p' * m)| else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun jr _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p' hp' => ?_
    split_ifs
    · exact collapse_2primes_sift_le cfg (Nat.mul_pos (mem_primeBucket.mp hr).2.2.one_le (mem_primeBucket.mp hp').2.2.one_le)
        hz1_20 P P hP_spec hP_spec (cfg.weight k)
    · norm_num
  exact hstep2.trans (mul_le_mul_of_nonneg_left hB_pair (by norm_num))

end Term4Core

end LargeBaseDigits.Sieving
