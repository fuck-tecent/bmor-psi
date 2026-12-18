import Mathlib

theorem Conjectures.TriangleLogSaving.T011 :
    ∀ (M Δ : ℕ) (V j : ℤ) (v : Fin (M + 1) → ℤ),
  (∀ m : Fin (M + 1), |v m - (V - (m.1 : ℤ))| ≤ (Δ : ℤ)) →
  (∀ v0 : ℤ, (Finset.univ.filter (fun m : Fin (M + 1) => v m = v0)).card ≤ 2 * Δ + 1) ∧
  (∑ m : Fin (M + 1),
    (if j ≤ v m
     then Real.rpow (2 : ℝ) (-((v m - j : ℤ) : ℝ))
     else Real.rpow (2 : ℝ) (-(((j - v m : ℤ) : ℝ) / 2))))
    ≤ 5 * ((2 * Δ + 1 : ℕ) : ℝ) := by
  classical
  intro M Δ V j v hv
  have hcount : ∀ v0 : ℤ,
      (Finset.univ.filter (fun m : Fin (M + 1) => v m = v0)).card ≤ 2 * Δ + 1 := by
    intro v0
    let S : Finset (Fin (M + 1)) :=
      Finset.univ.filter (fun m : Fin (M + 1) => v m = v0)
    let g : Fin (M + 1) → ℤ := fun m => (m.1 : ℤ)
    have hinj : Function.Injective g := by
      intro a b hab
      have hvalz : (a.1 : ℤ) = (b.1 : ℤ) := by simpa [g] using hab
      exact Fin.ext (by exact_mod_cast hvalz)
    have hsub : S.image g ⊆ Finset.Icc (V - v0 - (Δ : ℤ)) (V - v0 + (Δ : ℤ)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
      have hvm : v m = v0 := (Finset.mem_filter.mp hm).2
      have habs := hv m
      rw [hvm, abs_le] at habs
      rw [Finset.mem_Icc]
      constructor <;> linarith [habs.1, habs.2]
    calc S.card = (S.image g).card := (Finset.card_image_of_injective S hinj).symm
      _ ≤ (Finset.Icc (V - v0 - (Δ : ℤ)) (V - v0 + (Δ : ℤ))).card :=
          Finset.card_le_card hsub
      _ = 2 * Δ + 1 := by
          rw [Int.card_Icc]
          have hdiff : V - v0 + (Δ : ℤ) + 1 - (V - v0 - (Δ : ℤ)) = ((2 * Δ + 1 : ℕ) : ℤ) := by
            push_cast
            ring
          rw [hdiff]
          exact Int.toNat_natCast (2 * Δ + 1)
  refine ⟨hcount, ?_⟩
  let w : ℤ → ℝ := fun t =>
    if j ≤ t then Real.rpow (2 : ℝ) (-((t - j : ℤ) : ℝ))
    else Real.rpow (2 : ℝ) (-(((j - t : ℤ) : ℝ) / 2))
  have hw_nonneg : ∀ t : ℤ, 0 ≤ w t := by
    intro t
    dsimp [w]
    split_ifs
    · exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    · exact le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  let F : Finset ℤ := Finset.univ.image v
  have hF_mem : ∀ m ∈ Finset.univ, v m ∈ F := by
    intro m hm
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := F) (g := v)
    hF_mem (fun m => w (v m))
  have hsum_reindex :
      (∑ m : Fin (M + 1), w (v m)) =
        ∑ t ∈ F, ((Finset.univ.filter (fun m : Fin (M + 1) => v m = t)).card : ℝ) * w t := by
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro t ht
    calc (∑ m ∈ Finset.univ.filter (fun m : Fin (M + 1) => v m = t), w (v m))
        = ∑ m ∈ Finset.univ.filter (fun m : Fin (M + 1) => v m = t), w t := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [(Finset.mem_filter.mp hm).2]
      _ = ((Finset.univ.filter (fun m : Fin (M + 1) => v m = t)).card : ℝ) * w t := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hstep1 :
      (∑ m : Fin (M + 1), w (v m)) ≤
        ((2 * Δ + 1 : ℕ) : ℝ) * ∑ t ∈ F, w t := by
    rw [hsum_reindex, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount t) (hw_nonneg t)
  let I : Finset ℤ := Finset.Icc (V - (M : ℤ) - (Δ : ℤ)) (V + (Δ : ℤ))
  have hFI : F ⊆ I := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨m, _, rfl⟩
    have hmM : (m.1 : ℤ) ≤ (M : ℤ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp m.2)
    have habs := hv m
    rw [abs_le] at habs
    rw [Finset.mem_Icc]
    constructor <;> linarith [habs.1, habs.2]
  have hFI_sum : (∑ t ∈ F, w t) ≤ ∑ t ∈ I, w t := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hFI
    intro t ht hnt
    exact hw_nonneg t
  have hgeo_half : ∀ S : Finset ℕ, (∑ r ∈ S, ((1 : ℝ) / 2) ^ r) ≤ 2 := by
    intro S
    have hsummable : Summable (fun r : ℕ => ((1 : ℝ) / 2) ^ r) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have hle := Summable.sum_le_tsum S
      (fun r _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2) r) hsummable
    have htsum : (∑' r : ℕ, ((1 : ℝ) / 2) ^ r) = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hgeo_34_pos : ∀ S : Finset ℕ, (0 : ℕ) ∉ S →
      (∑ r ∈ S, ((3 : ℝ) / 4) ^ r) ≤ 3 := by
    intro S h0
    have hsummable : Summable (fun r : ℕ => ((3 : ℝ) / 4) ^ r) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have htsum : (∑' r : ℕ, ((3 : ℝ) / 4) ^ r) = 4 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    let S' : Finset ℕ := insert 0 S
    have hle := Summable.sum_le_tsum S'
      (fun r _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 4) r) hsummable
    have hsum_insert : (∑ r ∈ S', ((3 : ℝ) / 4) ^ r) =
        1 + ∑ r ∈ S, ((3 : ℝ) / 4) ^ r := by
      dsimp [S']
      rw [Finset.sum_insert h0]
      norm_num
    linarith
  have hbase : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    have hsqrt_ge : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hnegrpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 by rw [Real.sqrt_eq_rpow]]
    have hinv : (Real.sqrt 2)⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4 / 3) hsqrt_ge
    calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := hnegrpow
      _ ≤ (4 / 3 : ℝ)⁻¹ := hinv
      _ = 3 / 4 := by norm_num
  let A : Finset ℤ := I.filter (fun t => j ≤ t)
  let B : Finset ℤ := I.filter (fun t => ¬ j ≤ t)
  have hsplit : (∑ t ∈ I, w t) = (∑ t ∈ A, w t) + (∑ t ∈ B, w t) := by
    dsimp [A, B]
    rw [← Finset.sum_filter_add_sum_filter_not I (fun t => j ≤ t) w]
  have hAterm : ∀ t ∈ A, w t = ((1 : ℝ) / 2) ^ ((t - j).toNat) := by
    intro t ht
    have hjt : j ≤ t := (Finset.mem_filter.mp ht).2
    dsimp [w]
    rw [if_pos hjt]
    have hnonneg : 0 ≤ t - j := by linarith
    have hcast : (((t - j).toNat : ℕ) : ℝ) = ((t - j : ℤ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnonneg)
    rw [← hcast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [one_div, inv_pow]
  let rA : ℤ → ℕ := fun t => (t - j).toNat
  have hrA_inj : Set.InjOn rA (A : Set ℤ) := by
    intro a ha b hb hab
    have hja : j ≤ a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hjb : j ≤ b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have ha0 : 0 ≤ a - j := by linarith
    have hb0 : 0 ≤ b - j := by linarith
    dsimp [rA] at hab
    have ha' : ((rA a : ℕ) : ℤ) = a - j := Int.toNat_of_nonneg ha0
    have hb' : ((rA b : ℕ) : ℤ) = b - j := Int.toNat_of_nonneg hb0
    have hcast : ((rA a : ℕ) : ℤ) = ((rA b : ℕ) : ℤ) := by exact_mod_cast hab
    rw [ha', hb'] at hcast
    linarith
  have hAsum_le : (∑ t ∈ A, w t) ≤ 2 := by
    have hrewrite : (∑ t ∈ A, w t) = ∑ r ∈ A.image rA, ((1 : ℝ) / 2) ^ r := by
      rw [Finset.sum_image (s := A) (g := rA) (f := fun r => ((1 : ℝ) / 2) ^ r) hrA_inj]
      apply Finset.sum_congr rfl
      intro t ht
      exact hAterm t ht
    rw [hrewrite]
    exact hgeo_half _
  have hbound_rpow : ∀ r : ℕ,
      Real.rpow (2 : ℝ) (-((r : ℝ) / 2)) ≤ ((3 : ℝ) / 4) ^ r := by
    intro r
    have hpow_eq : Real.rpow (2 : ℝ) (-((r : ℝ) / 2)) =
        (Real.rpow (2 : ℝ) (-(1 / 2 : ℝ))) ^ r := by
      change (2 : ℝ) ^ (-((r : ℝ) / 2)) =
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ r
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) r]
      change (2 : ℝ) ^ (-((r : ℝ) / 2)) =
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (r : ℝ)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [hpow_eq]
    exact pow_le_pow_left₀ (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hbase r
  have hBterm : ∀ t ∈ B, w t ≤ ((3 : ℝ) / 4) ^ ((j - t).toNat) := by
    intro t ht
    have hjt : ¬ j ≤ t := (Finset.mem_filter.mp ht).2
    have hpos : 0 < j - t := by omega
    have hcast : ((((j - t).toNat : ℕ) : ℝ) = ((j - t : ℤ) : ℝ)) := by
      exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hpos))
    dsimp [w]
    rw [if_neg hjt, ← hcast]
    exact hbound_rpow ((j - t).toNat)
  let rB : ℤ → ℕ := fun t => (j - t).toNat
  have hrB_inj : Set.InjOn rB (B : Set ℤ) := by
    intro a ha b hb hab
    have hja : ¬ j ≤ a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hjb : ¬ j ≤ b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have ha0 : 0 ≤ j - a := by omega
    have hb0 : 0 ≤ j - b := by omega
    dsimp [rB] at hab
    have ha' : ((rB a : ℕ) : ℤ) = j - a := Int.toNat_of_nonneg ha0
    have hb' : ((rB b : ℕ) : ℤ) = j - b := Int.toNat_of_nonneg hb0
    have hcast : ((rB a : ℕ) : ℤ) = ((rB b : ℕ) : ℤ) := by exact_mod_cast hab
    rw [ha', hb'] at hcast
    linarith
  have hBsum_le : (∑ t ∈ B, w t) ≤ 3 := by
    have hstep : (∑ t ∈ B, w t) ≤ ∑ r ∈ B.image rB, ((3 : ℝ) / 4) ^ r := by
      rw [Finset.sum_image (s := B) (g := rB) (f := fun r => ((3 : ℝ) / 4) ^ r) hrB_inj]
      apply Finset.sum_le_sum
      intro t ht
      exact hBterm t ht
    have h0not : (0 : ℕ) ∉ B.image rB := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t, ht, hrt⟩
      have hjt : ¬ j ≤ t := (Finset.mem_filter.mp ht).2
      have hpos : 0 < j - t := by omega
      have hrpos : 1 ≤ rB t := by
        have hcast : (rB t : ℤ) = j - t := Int.toNat_of_nonneg (le_of_lt hpos)
        dsimp [rB]
        omega
      omega
    have hgeom := hgeo_34_pos (B.image rB) h0not
    exact hstep.trans hgeom
  have hI_sum : (∑ t ∈ I, w t) ≤ 5 := by
    rw [hsplit]
    linarith
  have hF_sum : (∑ t ∈ F, w t) ≤ 5 := hFI_sum.trans hI_sum
  have hfinal : (∑ m : Fin (M + 1), w (v m)) ≤ 5 * ((2 * Δ + 1 : ℕ) : ℝ) := by
    have h1 := hstep1.trans (mul_le_mul_of_nonneg_left hF_sum (by positivity))
    have hcomm : ((2 * Δ + 1 : ℕ) : ℝ) * 5 = 5 * ((2 * Δ + 1 : ℕ) : ℝ) := by ring
    linarith
  simpa [w] using hfinal
