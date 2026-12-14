import Conjectures.PlanarJacobian.BlueWindowInverseBound.Case5075Helpers
import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass.C50

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

theorem isCoprime_of_no_common_root {A B : k[X]} (hno : ∀ z : k, ¬ (A.IsRoot z ∧ B.IsRoot z)) :
    IsCoprime A B := by
  classical
  have hg_ne : EuclideanDomain.gcd A B ≠ 0 := fun h0 => by
    obtain ⟨qA, hqA⟩ := EuclideanDomain.gcd_dvd_left A B
    obtain ⟨qB, hqB⟩ := EuclideanDomain.gcd_dvd_right A B
    rw [h0, zero_mul] at hqA hqB; exact hno 0 ⟨by simp [hqA], by simp [hqB]⟩
  have hgcd_deg : (EuclideanDomain.gcd A B).natDegree = 0 := by
    by_contra hpos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (by rw [degree_eq_natDegree hg_ne]; exact Nat.cast_ne_zero.mpr hpos)
    obtain ⟨qA, hqA⟩ := EuclideanDomain.gcd_dvd_left A B
    obtain ⟨qB, hqB⟩ := EuclideanDomain.gcd_dvd_right A B
    exact hno z ⟨by rw [hqA, IsRoot, eval_mul, IsRoot.def.mp hz, zero_mul],
                 by rw [hqB, IsRoot, eval_mul, IsRoot.def.mp hz, zero_mul]⟩
  have hg_C : EuclideanDomain.gcd A B = C ((EuclideanDomain.gcd A B).coeff 0) := eq_C_of_natDegree_eq_zero hgcd_deg
  have hc0 : (EuclideanDomain.gcd A B).coeff 0 ≠ 0 := fun h => hg_ne (by rw [hg_C, h, map_zero])
  have hbez := EuclideanDomain.gcd_eq_gcd_ab A B; rw [hg_C] at hbez
  refine ⟨C ((EuclideanDomain.gcd A B).coeff 0)⁻¹ * EuclideanDomain.gcdA A B,
          C ((EuclideanDomain.gcd A B).coeff 0)⁻¹ * EuclideanDomain.gcdB A B, ?_⟩
  linear_combination C ((EuclideanDomain.gcd A B).coeff 0)⁻¹ * hbez.symm +
    (by rw [← C_mul, inv_mul_cancel₀ hc0, map_one] : C ((EuclideanDomain.gcd A B).coeff 0)⁻¹ * C ((EuclideanDomain.gcd A B).coeff 0) = 1)

set_option maxHeartbeats 2500000 in
theorem branchB_mason_stothers {e2 v : L1 k} {c' C1 : k} (he2_ne : e2 ≠ 0) (hc' : c' ≠ 0)
    (heq2 : e2 ^ 3 - single 4 (6 : k) * v ^ 2 = single 3 (-(8 : k) / 3 * c') + single 4 C1) :
    ∃ o d : ℤ, (o = 0 ∨ o = 1) ∧ (d = 1 ∨ d = 2) ∧ e2.coeff d ≠ 0 ∧
      (∀ n < o, e2.coeff n = 0) ∧ (∀ n, d < n → e2.coeff n = 0) ∧ (∀ n < -2, v.coeff n = 0) := by
  classical
  have hcc_ne : -(8 : k) / 3 * c' ≠ 0 := mul_ne_zero (by norm_num) hc'
  obtain ⟨o, d, hod, heo_nz, hed_nz, heo_lo, hed_hi⟩ := L1_min_max_supp he2_ne
  have he3_lo : ∀ n < 3 * o, (e2 ^ 3).coeff n = 0 := by
    rw [pow_succ, pow_two]; exact fun n hn => L1_supp_ge_mul (L1_supp_ge_mul heo_lo heo_lo) heo_lo n (by omega)
  have he3_bot : (e2 ^ 3).coeff (3 * o) = e2.coeff o ^ 3 := by
    rw [pow_succ, pow_two]; have h1 := L1_bot_coeff_mul (L1_supp_ge_mul heo_lo heo_lo) heo_lo
    rw [show o + o + o = 3 * o by ring, L1_bot_coeff_mul heo_lo heo_lo] at h1; rw [h1]; ring
  have he3_top : (e2 ^ 3).coeff (3 * d) = e2.coeff d ^ 3 := by
    rw [pow_succ, pow_two]; have h1 := L1_top_coeff_mul (L1_supp_le_mul hed_hi hed_hi) hed_hi
    rw [show d + d + d = 3 * d by ring, L1_top_coeff_mul hed_hi hed_hi] at h1; rw [h1]; ring
  -- Case o >= 2 impossible
  have ho_le1 : o ≤ 1 := by
    by_contra hgt
    by_cases hv0 : v = 0
    · rw [hv0, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at heq2
      have h3 := congrArg (fun x : L1 k => x.coeff 3) heq2
      rw [he3_lo 3 (by omega), L1_coeff_add, L1_coeff_single, L1_coeff_single] at h3; simp at h3; exact hc' h3
    · obtain ⟨mv, _, _, hmv_nz, _, hmv_lo, _⟩ := L1_min_max_supp hv0
      by_cases hmv : 4 + 2 * mv < 3
      · have hc := congrArg (fun x : L1 k => x.coeff (4 + 2 * mv)) heq2
        rw [L1_coeff_sub, he3_lo _ (by omega), L1_coeff_single_mul, show 4 + 2 * mv - 4 = mv + mv by ring,
          pow_two, L1_bot_coeff_mul hmv_lo hmv_lo, zero_sub, L1_coeff_add, L1_coeff_single, L1_coeff_single,
          ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at hc
        exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (mul_ne_zero hmv_nz hmv_nz)) hc
      · have hc := congrArg (fun x : L1 k => x.coeff 3) heq2
        rw [L1_coeff_sub, he3_lo 3 (by omega), L1_coeff_single_mul, pow_two,
          L1_supp_ge_mul hmv_lo hmv_lo (3 - 4) (by omega), mul_zero, sub_zero, L1_coeff_add,
          L1_coeff_single, L1_coeff_single] at hc; simp at hc; exact hc' hc
  -- Helper: Lr = C (-8/3*c') + C C1 * X has embedY Lr = single 0 (-8/3*c') + single 1 C1
  set Lr : k[X] := C (-(8 : k) / 3 * c') + C C1 * X
  have hLr_emb : embedY Lr = single 0 (-(8 : k) / 3 * c') + single 1 C1 := by
    dsimp only [Lr]; rw [map_add, map_mul embedY, L1_embedY_C, L1_embedY_C, L1_embedY_X, L1_single_mul_single]; simp
  have hLr_ne : Lr ≠ 0 := fun h => hcc_ne (by have := congrArg (Polynomial.eval 0) h; simpa [Lr] using this)
  have hLr_deg : Lr.natDegree ≤ 1 := by dsimp only [Lr]; compute_degree!
  -- Case o = 1
  by_cases ho1 : o = 1
  · subst ho1
    by_cases hv0 : v = 0
    · rw [hv0, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at heq2
      have hd_le1 : d ≤ 1 := by
        by_contra hgt; have hc := congrArg (fun x : L1 k => x.coeff (3 * d)) heq2
        rw [he3_top, L1_coeff_add, L1_coeff_single, L1_coeff_single, ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at hc
        exact pow_ne_zero 3 hed_nz hc
      exact ⟨1, 1, Or.inr rfl, Or.inl rfl, by rwa [show (1 : ℤ) = d by omega], heo_lo, by rwa [show (1 : ℤ) = d by omega],
        fun n _ => by rw [hv0]; exact L1_coeff_zero n⟩
    · obtain ⟨mv, _, _, hmv_nz, _, hmv_lo, _⟩ := L1_min_max_supp hv0
      have hmv_nn : 0 ≤ mv := by
        by_contra hlt; have hc := congrArg (fun x : L1 k => x.coeff (4 + 2 * mv)) heq2
        rw [L1_coeff_sub, he3_lo _ (by omega), L1_coeff_single_mul, show 4 + 2 * mv - 4 = mv + mv by ring,
          pow_two, L1_bot_coeff_mul hmv_lo hmv_lo, zero_sub, L1_coeff_add, L1_coeff_single, L1_coeff_single,
          ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at hc
        exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (mul_ne_zero hmv_nz hmv_nz)) hc
      obtain ⟨Pe, hPe_emb, hPe_c⟩ := L1_to_poly_of_lower_bound (f := e2) (lo := 1) fun n hn => by
        by_contra hlt; exact Finsupp.mem_support_iff.mp hn (heo_lo n (by omega))
      obtain ⟨Pv, hPv_emb, hPv_c⟩ := L1_to_poly_of_lower_bound (f := v) (lo := 0) fun n hn => by
        by_contra hlt; exact Finsupp.mem_support_iff.mp hn (hmv_lo n (by omega))
      have hPe0 : Pe.coeff 0 ≠ 0 := by rw [hPe_c 0]; simpa using heo_nz
      have hPe_ne : Pe ≠ 0 := fun h => hPe0 (by rw [h, Polynomial.coeff_zero])
      have hPv_ne : Pv ≠ 0 := fun h => hv0 (by rw [h, map_zero] at hPv_emb; simpa using hPv_emb.symm)
      have hPe_deg : Pe.natDegree = (d - 1).toNat := le_antisymm
        (natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by rw [hPe_c]; exact hed_hi _ (by omega))
        (le_natDegree_of_ne_zero (by rw [hPe_c, show (1 : ℤ) + ((d - 1).toNat : ℤ) = d by omega]; exact hed_nz))
      set A : k[X] := Pe ^ 3; set B : k[X] := -C (6 : k) * X * Pv ^ 2
      have hsum : A + B = Lr := by
        apply L1_embedY_inj
        have hmul := congrArg (single (-3) (1 : k) * ·) heq2
        rw [mul_sub, mul_add, L1_single_mul_single, L1_single_mul_single] at hmul
        have heA : embedY A = single (-3) (1 : k) * e2 ^ 3 := by
          dsimp only [A]; rw [map_pow, hPe_emb, mul_pow, L1_single_pow]; congr 1; congr 1; ring
        have heB : embedY B = -(single (-3) (1 : k) * (single 4 (6 : k) * v ^ 2)) := by
          dsimp only [B]; rw [map_mul, map_mul, map_neg, map_pow, L1_embedY_C, L1_embedY_X, hPv_emb]
          rw [show single (-0 : ℤ) (1 : k) * v = v by simp, ← mul_assoc, L1_single_neg,
            L1_single_mul_single, L1_single_mul_single, ← neg_mul, L1_single_neg]; congr 2; ring
        rw [map_add, heA, heB, hLr_emb, ← sub_eq_add_neg, hmul]; congr 1 <;> congr 1 <;> norm_num
      have hA_ne : A ≠ 0 := pow_ne_zero 3 hPe_ne
      have hB_ne : B ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (by norm_num))) X_ne_zero) (pow_ne_zero 2 hPv_ne)
      have hcop : IsCoprime A B := isCoprime_of_no_common_root fun z ⟨hzA, hzB⟩ => by
        have hPz : Pe.IsRoot z := by simpa [A, IsRoot] using hzA
        by_cases hz0 : z = 0
        · exact hPe0 (by simpa [hz0, IsRoot, Polynomial.coeff_zero_eq_eval_zero] using hPz)
        · have hPvz : Pv.IsRoot z := by simpa [B, IsRoot, hz0] using hzB
          have hdLr : (X - C z) ^ 2 ∣ Lr := hsum ▸ dvd_add ((pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hPz) 2).trans (pow_dvd_pow Pe (by decide)))
            (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hPvz) 2) _)
          have := natDegree_le_of_dvd hdLr hLr_ne; rw [natDegree_pow, natDegree_X_sub_C, mul_one] at this; omega
      have hA_deg : A.natDegree = 3 * Pe.natDegree := by dsimp only [A]; rw [natDegree_pow]
      have hB_deg : B.natDegree = 2 * Pv.natDegree + 1 := by
        dsimp only [B]; rw [natDegree_mul (mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (by norm_num))) X_ne_zero) (pow_ne_zero 2 hPv_ne),
          natDegree_mul (neg_ne_zero.mpr (C_ne_zero.mpr (by norm_num))) X_ne_zero, natDegree_neg, natDegree_C, zero_add, natDegree_X, natDegree_pow]; ring
      have hms := mason_stothers hA_ne hB_ne hLr_ne hsum hcop (Or.inr (by omega))
      have hrad : (A * B * Lr).roots.toFinset.card ≤ Pe.natDegree + Pv.natDegree + 2 := by
        have h1 := (rad_card_mul_le (A * B) Lr (mul_ne_zero hA_ne hB_ne) hLr_ne).trans
          (Nat.add_le_add_right (rad_card_mul_le A B hA_ne hB_ne) _)
        have hA_r : A.roots.toFinset.card ≤ Pe.natDegree := (rad_card_pow_le Pe 3).trans (rad_card_le_natDegree Pe)
        have hB_r : B.roots.toFinset.card ≤ 1 + Pv.natDegree := by
          dsimp only [B]; rw [show -C (6 : k) * X * Pv ^ 2 = C (-(6 : k)) * (X * Pv ^ 2) by rw [map_neg]; ring,
            rad_card_C_mul (-(6 : k)) (by norm_num)]
          exact (rad_card_mul_le X (Pv ^ 2) X_ne_zero (pow_ne_zero 2 hPv_ne)).trans
            (Nat.add_le_add ((rad_card_le_natDegree X).trans (by simp)) ((rad_card_pow_le Pv 2).trans (rad_card_le_natDegree Pv)))
        have hCr_r : Lr.roots.toFinset.card ≤ 1 := (rad_card_le_natDegree Lr).trans hLr_deg
        omega
      have htri1 : A.natDegree ≤ max B.natDegree Lr.natDegree := by
        rw [show A = Lr - B by linear_combination hsum]; exact (natDegree_sub_le Lr B).trans (by rw [max_comm])
      have htri2 : B.natDegree ≤ max A.natDegree Lr.natDegree := by
        rw [show B = Lr - A by linear_combination hsum]; exact (natDegree_sub_le Lr A).trans (by rw [max_comm])
      exact ⟨1, d, Or.inr rfl, by omega, hed_nz, heo_lo, hed_hi, fun n hn => hmv_lo n (by omega)⟩
  -- Case o <= 0
  · have hv_ne : v ≠ 0 := fun hv0 => by
      rw [hv0, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at heq2
      have hc := congrArg (fun x : L1 k => x.coeff (3 * o)) heq2
      rw [he3_bot, L1_coeff_add, L1_coeff_single, L1_coeff_single, ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at hc
      exact pow_ne_zero 3 heo_nz hc
    obtain ⟨mv, _, _, hmv_nz, _, hmv_lo, _⟩ := L1_min_max_supp hv_ne
    have hbot_eq : 3 * o = 4 + 2 * mv := by
      by_contra hne
      by_cases hlt : 3 * o < 4 + 2 * mv
      · have hc := congrArg (fun x : L1 k => x.coeff (3 * o)) heq2
        rw [L1_coeff_sub, he3_bot, L1_coeff_single_mul, pow_two, L1_supp_ge_mul hmv_lo hmv_lo (3 * o - 4) (by omega),
          mul_zero, sub_zero, L1_coeff_add, L1_coeff_single, L1_coeff_single, ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at hc
        exact pow_ne_zero 3 heo_nz hc
      · have hc := congrArg (fun x : L1 k => x.coeff (4 + 2 * mv)) heq2
        rw [L1_coeff_sub, he3_lo _ (by omega), L1_coeff_single_mul, show 4 + 2 * mv - 4 = mv + mv by ring,
          pow_two, L1_bot_coeff_mul hmv_lo hmv_lo, zero_sub, L1_coeff_add, L1_coeff_single, L1_coeff_single,
          ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at hc
        exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (mul_ne_zero hmv_nz hmv_nz)) hc
    let m : ℕ := ((-o) / 2).toNat
    have ho_eq : o = -(2 * (m : ℤ)) := by omega
    have hmv_eq : mv = -(3 * (m : ℤ) + 2) := by omega
    obtain ⟨Pe, hPe_emb, hPe_c⟩ := L1_to_poly_of_lower_bound (f := e2) (lo := -(2 * (m : ℤ))) fun n hn => by
      by_contra hlt; exact Finsupp.mem_support_iff.mp hn (heo_lo n (by omega))
    obtain ⟨Pv, hPv_emb, hPv_c⟩ := L1_to_poly_of_lower_bound (f := v) (lo := -(3 * (m : ℤ) + 2)) fun n hn => by
      by_contra hlt; exact Finsupp.mem_support_iff.mp hn (hmv_lo n (by omega))
    have hPe0 : Pe.coeff 0 ≠ 0 := by rw [hPe_c 0]; simpa [← ho_eq] using heo_nz
    have hPe_ne : Pe ≠ 0 := fun h => hPe0 (by rw [h, Polynomial.coeff_zero])
    have hPv_ne : Pv ≠ 0 := fun h => by have := hPv_c 0; rw [h, Polynomial.coeff_zero] at this; exact hmv_nz (by simpa [← hmv_eq] using this.symm)
    have hPe_deg : Pe.natDegree = (d + 2 * (m : ℤ)).toNat := le_antisymm
      (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by rw [hPe_c]; exact hed_hi _ (by omega))
      (le_natDegree_of_ne_zero (by rw [hPe_c, show -(2 * (m : ℤ)) + ((d + 2 * (m : ℤ)).toNat : ℤ) = d by omega]; exact hed_nz))
    set A : k[X] := Pe ^ 3; set B : k[X] := -C (6 : k) * Pv ^ 2; set Cr : k[X] := X ^ (6 * m + 3) * Lr
    have hsum : A + B = Cr := by
      apply L1_embedY_inj
      have hmul := congrArg (single (6 * (m : ℤ)) (1 : k) * ·) heq2
      rw [mul_sub, mul_add, L1_single_mul_single, L1_single_mul_single] at hmul
      have heA : embedY A = single (6 * (m : ℤ)) (1 : k) * e2 ^ 3 := by
        dsimp only [A]; rw [map_pow, hPe_emb, mul_pow, L1_single_pow]; congr 1; congr 1; ring; norm_num
      have heB : embedY B = -(single (6 * (m : ℤ)) (1 : k) * (single 4 (6 : k) * v ^ 2)) := by
        dsimp only [B]; rw [map_mul, map_neg, map_pow, L1_embedY_C, hPv_emb, mul_pow, L1_single_pow,
          ← mul_assoc, L1_single_neg, L1_single_mul_single, ← mul_assoc, L1_single_mul_single, ← neg_mul, L1_single_neg]
        congr 2; ring; norm_num
      have heCr : embedY Cr = single (6 * (m : ℤ) + 3) (-(8 : k) / 3 * c') + single (6 * (m : ℤ) + 4) C1 := by
        dsimp only [Cr]; rw [map_mul, map_pow, L1_embedY_X, L1_single_pow, hLr_emb, mul_add,
          L1_single_mul_single, L1_single_mul_single]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      rw [map_add, heA, heB, heCr, ← sub_eq_add_neg, hmul]; congr 1 <;> congr 1 <;> ring
    have hA_ne : A ≠ 0 := pow_ne_zero 3 hPe_ne
    have hB_ne : B ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (by norm_num))) (pow_ne_zero 2 hPv_ne)
    have hCr_ne : Cr ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hLr_ne
    have hCr_deg : Cr.natDegree = 6 * m + 3 + Lr.natDegree := by
      dsimp only [Cr]; rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hLr_ne, natDegree_X_pow]
    have hcop : IsCoprime A B := isCoprime_of_no_common_root fun z ⟨hzA, hzB⟩ => by
      have hPz : Pe.IsRoot z := by simpa [A, IsRoot] using hzA
      by_cases hz0 : z = 0
      · exact hPe0 (by simpa [hz0, IsRoot, Polynomial.coeff_zero_eq_eval_zero] using hPz)
      · have hPvz : Pv.IsRoot z := by simpa [B, IsRoot, hz0] using hzB
        have hdCr : (X - C z) ^ 2 ∣ Cr := hsum ▸ dvd_add ((pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hPz) 2).trans (pow_dvd_pow Pe (by decide)))
          (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hPvz) 2) _)
        have hrm2 : 2 ≤ Cr.rootMultiplicity z := (le_rootMultiplicity_iff hCr_ne).mpr hdCr
        have hrm_eq : Cr.rootMultiplicity z = Lr.rootMultiplicity z := by
          dsimp only [Cr]; rw [rootMultiplicity_mul hCr_ne, rootMultiplicity_eq_zero (by simp [IsRoot, hz0]), zero_add]
        have hrm_le : Lr.rootMultiplicity z ≤ 1 :=
          le_trans (b := Lr.natDegree) (by rw [← count_roots]; exact (Multiset.count_le_card _ _).trans (card_roots' Lr)) hLr_deg
        omega
    have hA_deg : A.natDegree = 3 * Pe.natDegree := by dsimp only [A]; rw [natDegree_pow]
    have hB_deg : B.natDegree = 2 * Pv.natDegree := by
      dsimp only [B]; rw [natDegree_mul (neg_ne_zero.mpr (C_ne_zero.mpr (by norm_num))) (pow_ne_zero 2 hPv_ne),
        natDegree_neg, natDegree_C, zero_add, natDegree_pow]
    have htriC : Cr.natDegree ≤ max A.natDegree B.natDegree := by rw [← hsum]; exact natDegree_add_le A B
    have htriA : A.natDegree ≤ max B.natDegree Cr.natDegree := by
      rw [show A = Cr - B by linear_combination hsum]; exact (natDegree_sub_le Cr B).trans (by rw [max_comm])
    have htriB : B.natDegree ≤ max A.natDegree Cr.natDegree := by
      rw [show B = Cr - A by linear_combination hsum]; exact (natDegree_sub_le Cr A).trans (by rw [max_comm])
    have hnc : 0 < A.natDegree ∨ 0 < B.natDegree := by omega
    have hms := mason_stothers hA_ne hB_ne hCr_ne hsum hcop hnc
    have hrad : (A * B * Cr).roots.toFinset.card ≤ Pe.natDegree + Pv.natDegree + 2 := by
      have h1 := (rad_card_mul_le (A * B) Cr (mul_ne_zero hA_ne hB_ne) hCr_ne).trans
        (Nat.add_le_add_right (rad_card_mul_le A B hA_ne hB_ne) _)
      have hA_r : A.roots.toFinset.card ≤ Pe.natDegree := (rad_card_pow_le Pe 3).trans (rad_card_le_natDegree Pe)
      have hB_r : B.roots.toFinset.card ≤ Pv.natDegree := by
        dsimp only [B]; rw [show -C (6 : k) * Pv ^ 2 = C (-(6 : k)) * Pv ^ 2 by rw [map_neg],
          rad_card_C_mul (-(6 : k)) (by norm_num)]
        exact (rad_card_pow_le Pv 2).trans (rad_card_le_natDegree Pv)
      have hCr_r : Cr.roots.toFinset.card ≤ 2 := by
        dsimp only [Cr]
        have hx1 : (X ^ (6 * m + 3) : k[X]).roots.toFinset.card ≤ 1 :=
          (rad_card_pow_le X _).trans ((rad_card_le_natDegree X).trans (by simp))
        have hlr1 : Lr.roots.toFinset.card ≤ 1 := (rad_card_le_natDegree Lr).trans hLr_deg
        exact (rad_card_mul_le (X ^ (6 * m + 3)) Lr (pow_ne_zero _ X_ne_zero) hLr_ne).trans (Nat.add_le_add hx1 hlr1)
      omega
    have ho0 : o = 0 := by omega
    exact ⟨0, d, Or.inl rfl, by omega, hed_nz, ho0 ▸ heo_lo, hed_hi, fun n hn => hmv_lo n (by omega)⟩

end BlueWindowClass.C50
