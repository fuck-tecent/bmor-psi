import Conjectures.PlanarJacobian.BlueWindowInverseBound.OppositeTransfer
import Conjectures.PlanarJacobian.BlueWindowInverseBound.MasonStothers

noncomputable section
namespace BlueWindowClass

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section LowerSlopeCore

omit [CharZero k] [IsAlgClosed k] in
theorem shiftMap_preserves_capped_below {F : L k} {K N : ℕ} (hKN : K ≤ N) (α : k)
    (hcap : capped 1 (-(K : ℤ)) 0 F) :
    capped 1 (-(K : ℤ)) 0 (shiftMap (N : ℤ) α F) := by
  rintro ⟨i, j⟩ he
  obtain ⟨n, hle, hn⟩ := (shiftMap_spec (N := (N : ℤ)) α F).source he
  have h := hcap _ hn
  simp only [wt, one_mul, neg_mul] at h ⊢
  have hdiff : 0 ≤ (n : ℤ) - (j : ℤ) := by omega
  have hmul : (K : ℤ) * ((n : ℤ) - j) ≤ (N : ℤ) * ((n : ℤ) - j) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hKN) hdiff
  linarith

omit [CharZero k] [IsAlgClosed k] in
theorem shiftMap_self_row {F : L k} {N : ℤ} {d : ℕ} {g : k[X]} (α : k)
    (hrow : RowAt (-1) N F d g) :
    RowAt (-1) N (shiftMap N α F) d (g.comp (X + C α)) := by
  have hcap : capped (-1) N (d : ℤ) (shiftMap N α F) := by
    rintro ⟨i, j⟩ he
    obtain ⟨n, _, hn⟩ := (shiftMap_spec (N := N) α F).source he
    have h := hrow.cap _ hn
    simp only [wt, neg_one_mul] at h ⊢
    linarith
  have hlineF : Line N F (d : ℤ) g := by
    intro j
    rw [← hrow.row]
    exact (topRow_coeff (ρ := -1) (σ := N) (d := (d : ℤ)) (by decide)
      (i := N * (j : ℤ) - (d : ℤ)) (j := j) (by simp only [wt]; ring) F).symm
  have hlineG : Line N (shiftMap N α F) (d : ℤ) (g.comp (X + C α)) :=
    (shiftMap_spec (N := N) α F).row hlineF
  have htop : topRow (-1) N (d : ℤ) (shiftMap N α F) = g.comp (X + C α) := by
    ext j
    rw [topRow_coeff (ρ := -1) (σ := N) (d := (d : ℤ)) (by decide)
      (i := N * (j : ℤ) - (d : ℤ)) (j := j) (by simp only [wt]; ring) (shiftMap N α F)]
    exact hlineG j
  have hnz : g.comp (X + C α) ≠ 0 := by
    rw [Ne, comp_X_add_C_eq_zero_iff]
    exact hrow.nz
  exact ⟨hcap, htop, hnz⟩

omit [CharZero k] [IsAlgClosed k] in
/-- Rotate a `(B, -1)` face of `embed P` with weight `d = B * M - r` (`0 ≤ r < B`) to the `(-1, B)`
face of `rotated P`: if `H = X^r * R.comp (X^B)`, then the rotated top row is `X^M * R`. -/
theorem rotate_face_offset {P : Plane k} {B M r : ℕ} {H : k[X]}
    (hB : 0 < B) (hr_lt : r < B) (hBM : r ≤ B * M)
    (hrow : RowAt (B : ℤ) (-1) (embed P) (B * M - r) H) :
    ∃ R : k[X], H = X ^ r * R.comp (X ^ B) ∧
      RowAt (-1) (B : ℤ) (rotated P) (B * M - r) (X ^ M * R) := by
  have hd_cast : ((B * M - r : ℕ) : ℤ) = (B : ℤ) * (M : ℤ) - (r : ℤ) := by
    rw [Nat.cast_sub hBM, Nat.cast_mul]
  have hcap : capped (-1) (B : ℤ) ((B * M - r : ℕ) : ℤ) (rotated P) := by
    rintro ⟨i, j⟩ he
    rw [rotated_support] at he
    obtain ⟨u, hu, eq⟩ := Finset.mem_image.mp he
    have hu' : includeExp u ∈ (embed P).coeff.support := by
      rw [support_embed_eq]; exact Finset.mem_image_of_mem _ hu
    have hle := hrow.cap _ hu'
    simp only [Prod.mk.injEq] at eq
    rcases eq with ⟨rfl, rfl⟩
    change (B : ℤ) * ((u 0 : ℕ) : ℤ) + (-1 : ℤ) * ((u 1 : ℕ) : ℤ) ≤ ((B * M - r : ℕ) : ℤ) at hle
    change (-1 : ℤ) * ((u 1 : ℕ) : ℤ) + (B : ℤ) * ((u 0 : ℕ) : ℤ) ≤ ((B * M - r : ℕ) : ℤ)
    omega
  have hH_mod : ∀ j ∈ H.support, r ≤ j ∧ B ∣ (j - r) := by
    intro j hj
    rw [← hrow.row] at hj
    obtain ⟨i, hi⟩ := topRow_grid (B : ℤ) (-1) ((B * M - r : ℕ) : ℤ) (embed P) j hj
    rw [hd_cast] at hi
    have hdiv : (B : ℤ) ∣ (j : ℤ) - (r : ℤ) := ⟨i - M, by linear_combination -hi⟩
    have hj_ge : r ≤ j := by
      by_contra hlt
      obtain ⟨q, hq⟩ := hdiv
      have : (j : ℤ) - (r : ℤ) < 0 := by omega
      have : -(B : ℤ) < (j : ℤ) - (r : ℤ) := by omega
      have : q < 0 := by nlinarith
      have : -1 < q := by nlinarith
      omega
    refine ⟨hj_ge, ?_⟩
    obtain ⟨q, hq⟩ := hdiv
    have hq0 : 0 ≤ q := by nlinarith
    have hq_eq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    exact ⟨q.toNat, by zify [hj_ge]; rw [hq_eq]; exact hq⟩
  let R : k[X] := ∑ t ∈ Finset.range (H.natDegree / B + 1), C (H.coeff (r + B * t)) * X ^ t
  have hR_coeff : ∀ t : ℕ, R.coeff t = H.coeff (r + B * t) := by
    intro t
    have hsum_c : R.coeff t = ∑ s ∈ Finset.range (H.natDegree / B + 1),
        (C (H.coeff (r + B * s)) * X ^ s).coeff t := by
      simp [R]
    rw [hsum_c]
    by_cases ht : t < H.natDegree / B + 1
    · rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst; simp [hst.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr ht) hnot
    · rw [Finset.sum_eq_zero]
      · symm; apply coeff_eq_zero_of_natDegree_lt
        have hlt : H.natDegree < B * (H.natDegree / B + 1) := by
          have := Nat.div_add_mod H.natDegree B; have := Nat.mod_lt H.natDegree hB; nlinarith
        nlinarith
      · intro s hs; have hst : s ≠ t := by have := Finset.mem_range.mp hs; omega
        simp [hst.symm]
  have hcomp_coeff : ∀ j : ℕ, (X ^ r * R.comp (X ^ B)).coeff j =
      if r ≤ j ∧ B ∣ (j - r) then R.coeff ((j - r) / B) else 0 := by
    intro j
    rw [coeff_X_pow_mul']
    by_cases hrj : r ≤ j
    · rw [ite_eq_left hrj]
      rw [comp_eq_sum_left, Polynomial.sum_def]
      have hsum : (∑ n ∈ R.support, C (R.coeff n) * (X ^ B) ^ n).coeff (j - r) =
          ∑ n ∈ R.support, (C (R.coeff n) * X ^ (B * n)).coeff (j - r) := by
        simp [pow_mul]
      rw [hsum]
      by_cases hdiv : B ∣ (j - r)
      · rw [ite_eq_left ⟨hrj, hdiv⟩]
        obtain ⟨t, ht⟩ := hdiv
        have ht_eq : (j - r) / B = t := by rw [ht, Nat.mul_div_cancel_left t hB]
        rw [ht_eq]
        by_cases hm : t ∈ R.support
        · rw [Finset.sum_eq_single t]
          · simp [ht]
          · intro n _ hnt; simp; intro heq; exfalso; apply hnt
            exact Nat.eq_of_mul_eq_mul_left hB (heq.symm.trans ht)
          · intro h; exact (h hm).elim
        · rw [Finset.sum_eq_zero]
          · exact (notMem_support_iff.mp hm).symm
          · intro n hn; simp; intro heq; exfalso; apply hm
            rwa [← Nat.eq_of_mul_eq_mul_left hB (heq.symm.trans ht)]
      · rw [ite_eq_right (fun h => hdiv h.2), Finset.sum_eq_zero]
        intro n _; simp; intro heq; exact (hdiv ⟨n, heq⟩).elim
    · rw [ite_eq_right hrj, ite_eq_right (fun h => hrj h.1)]
  have hH_eq : H = X ^ r * R.comp (X ^ B) := by
    ext j
    rw [hcomp_coeff]
    by_cases hj : j ∈ H.support
    · obtain ⟨hrj, hdiv⟩ := hH_mod j hj
      rw [ite_eq_left ⟨hrj, hdiv⟩, hR_coeff, Nat.mul_div_cancel' hdiv, Nat.add_sub_cancel' hrj]
    · have h0 : H.coeff j = 0 := notMem_support_iff.mp hj
      rw [h0]
      split_ifs with h
      · rw [hR_coeff, Nat.mul_div_cancel' h.2, Nat.add_sub_cancel' h.1, h0]
      · rfl
  have htop : topRow (-1) (B : ℤ) ((B * M - r : ℕ) : ℤ) (rotated P) = X ^ M * R := by
    ext t
    rw [coeff_X_pow_mul']
    by_cases hMt : M ≤ t
    · rw [ite_eq_left hMt, hR_coeff]
      have hwt_rot : wt (-1) (B : ℤ) (((r + B * (t - M) : ℕ) : ℤ), t) = ((B * M - r : ℕ) : ℤ) := by
        rw [hd_cast]; simp only [wt]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hMt]; ring
      rw [topRow_coeff (ρ := -1) (σ := (B : ℤ)) (d := ((B * M - r : ℕ) : ℤ)) (by decide) hwt_rot (rotated P)]
      have hwt_emb : wt (B : ℤ) (-1) ((t : ℤ), r + B * (t - M)) = ((B * M - r : ℕ) : ℤ) := by
        rw [hd_cast]; simp only [wt]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hMt]; ring
      have hc_emb := topRow_coeff (ρ := (B : ℤ)) (σ := -1) (d := ((B * M - r : ℕ) : ℤ)) (by omega) hwt_emb (embed P)
      rw [hrow.row] at hc_emb
      rw [rotated_coeff_nat, ← hc_emb]
    · rw [ite_eq_right hMt]
      by_contra hne
      obtain ⟨i, hi⟩ := topRow_grid (-1) (B : ℤ) ((B * M - r : ℕ) : ℤ) (rotated P) t (mem_support_iff.mpr hne)
      rw [hd_cast] at hi
      have hmem : (i, t) ∈ (rotated P).coeff.support := by
        rw [Finsupp.mem_support_iff]
        rwa [← topRow_coeff (ρ := -1) (σ := (B : ℤ)) (d := ((B * M - r : ℕ) : ℤ)) (by decide) (by simpa [wt, hd_cast] using hi) (rotated P)]
      rw [rotated_support] at hmem
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
      simp only [Prod.mk.injEq] at hu
      have hi_nonneg : 0 ≤ i := by rw [← hu.1]; omega
      nlinarith
  have hnz : X ^ M * R ≠ 0 := by
    intro h0; apply hrow.nz
    have hR0 : R = 0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero M X_ne_zero)
    rw [hH_eq, hR0, zero_comp, mul_zero]
  exact ⟨R, hH_eq, ⟨hcap, htop, hnz⟩⟩

omit [CharZero k] [IsAlgClosed k] in
theorem neg_cut_degree {F : L k} {Rhi Shi ρ σ i0 : ℤ} {j0 : ℕ}
    (hρ : 0 < ρ) (hord : Rhi * σ < Shi * ρ)
    (hprior : capped (-Rhi) Shi (-Rhi * i0 + Shi * (j0 : ℤ)) F)
    (hcorn : F.coeff (i0, j0) ≠ 0) :
    (topRow (-ρ) σ (-ρ * i0 + σ * (j0 : ℤ)) F).natDegree = j0 := by
  have hcj0 : (topRow (-ρ) σ (-ρ * i0 + σ * (j0 : ℤ)) F).coeff j0 = F.coeff (i0, j0) :=
    topRow_coeff (ρ := -ρ) (σ := σ) (d := -ρ * i0 + σ * (j0 : ℤ)) (by omega)
      (i := i0) (j := j0) (by simp [wt]) F
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (hcj0.symm ▸ hcorn))
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  by_contra hne
  have hmem : j ∈ (topRow (-ρ) σ (-ρ * i0 + σ * (j0 : ℤ)) F).support :=
    mem_support_iff.mpr hne
  obtain ⟨i, hi⟩ := topRow_grid (-ρ) σ (-ρ * i0 + σ * (j0 : ℤ)) F j hmem
  have hsupp : (i, j) ∈ F.coeff.support := by
    rw [Finsupp.mem_support_iff]
    rwa [← topRow_coeff (ρ := -ρ) (σ := σ) (d := -ρ * i0 + σ * (j0 : ℤ)) (by omega)
      (by simpa [wt] using hi) F]
  have hp := hprior (i, j) hsupp
  simp only [wt] at hp
  have heq : ρ * (i0 - i) = σ * ((j0 : ℤ) - j) := by linear_combination hi
  have hle : Rhi * (i0 - i) ≤ Shi * ((j0 : ℤ) - j) := by linarith
  have h1 : Rhi * (ρ * (i0 - i)) ≤ Shi * (ρ * ((j0 : ℤ) - j)) := by
    have := mul_le_mul_of_nonneg_left hle hρ.le
    linarith
  rw [heq] at h1
  have h2 : (Shi * ρ - Rhi * σ) * ((j : ℤ) - j0) ≤ 0 := by nlinarith
  have h3 : 0 < (Shi * ρ - Rhi * σ) * ((j : ℤ) - j0) :=
    mul_pos (by omega) (by omega)
  omega

theorem single_angle_neg {F : L k} {ρ σ i0 : ℤ} {d j0 : ℕ} {b : k[X]}
    (hρ : 0 < ρ) (hrow : RowAt (-ρ) σ F d b)
    (hline : (-ρ) * i0 + σ * (j0 : ℤ) = d) (hdeg : b.natDegree = j0)
    (hlow : ∃ j ∈ b.support, j < j0)
    (hone : ¬ ∃ x y : k, b.IsRoot x ∧ b.IsRoot y ∧ x ≠ y) :
    ∃ n : ℤ, σ = n * ρ := by
  have hj0_pos : 0 < j0 := by obtain ⟨j, _, hj⟩ := hlow; omega
  have hmem : j0 - 1 ∈ b.support :=
    mem_support_iff.mpr fun hz => hone (two_roots_of_gap hdeg hlow hz)
  rw [← hrow.row] at hmem
  obtain ⟨i, hi⟩ := topRow_grid (-ρ) σ d F (j0 - 1) hmem
  rw [Nat.cast_sub (by omega : 1 ≤ j0), Nat.cast_one] at hi
  refine ⟨i0 - i, ?_⟩
  linear_combination hline - hi

omit [CharZero k] [IsAlgClosed k] in
private theorem rootMultiplicity_pow_L (f : k[X]) (hf : f ≠ 0) (z : k) :
    ∀ n : ℕ, (f ^ n).rootMultiplicity z = n * f.rootMultiplicity z
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hf) hf),
      rootMultiplicity_pow_L f hf z n, Nat.succ_mul]

/-- Lower-slope sweep for a coprime corner `(i0, j0)` (`p*(i0, j0)` on `F`, `q*(i0, j0)` on `G`). -/
theorem coprime_lower_sweep {F G : L k} {p q i0 j0 : ℕ} {Rhi Shi Rlo Slo : ℤ} {c : k}
    (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hj0 : 0 < j0) (hcop_ij : Nat.Coprime i0 j0)
    (hRhi : 0 < Rhi) (hRlo : 0 < Rlo) (hSlo_gt : Rlo < Slo)
    (hslope : Rhi * Slo ≤ Shi * Rlo)
    (hwt_lo : 0 < (-Rlo) * (i0 : ℤ) + Slo * (j0 : ℤ))
    (hcrit : Slo - Rlo ≤ ((p + q : ℕ) : ℤ) * ((-Rlo) * (i0 : ℤ) + Slo * (j0 : ℤ)))
    (hnoint : ∀ n : ℤ, ¬ (Slo < n * Rlo ∧ n * Rhi < Shi))
    (hFhi : capped (-Rhi) Shi (((p : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ)))) F)
    (hGhi : capped (-Rhi) Shi (((q : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ)))) G)
    (hFclear : ∀ e ∈ F.coeff.support, wt (-Rhi) Shi e = (p : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ)) → p * j0 ≤ e.2)
    (hGclear : ∀ e ∈ G.coeff.support, wt (-Rhi) Shi e = (q : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ)) → q * j0 ≤ e.2)
    (hFcorn : F.coeff (((p * i0 : ℕ) : ℤ), p * j0) ≠ 0)
    (hGcorn : G.coeff (((q * i0 : ℕ) : ℤ), q * j0) ≠ 0)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    capped (-Rlo) Slo ((p : ℤ) * ((-Rlo) * (i0 : ℤ) + Slo * (j0 : ℤ))) F ∧
    capped (-Rlo) Slo ((q : ℤ) * ((-Rlo) * (i0 : ℤ) + Slo * (j0 : ℤ))) G := by
  classical
  let offF : Finset (ℤ × ℤ) := F.coeff.support.image fun e => (((p * i0 : ℕ) : ℤ) - e.1, ((p * j0 : ℕ) : ℤ) - e.2)
  let offG : Finset (ℤ × ℤ) := G.coeff.support.image fun e => (((q * i0 : ℕ) : ℤ) - e.1, ((q * j0 : ℕ) : ℤ) - e.2)
  let S : Finset (ℤ × ℤ) := offF ∪ offG
  have hcap_iff : ∀ R T : ℤ,
      (capped (-R) T ((p : ℤ) * ((-R) * (i0 : ℤ) + T * (j0 : ℤ))) F ∧
       capped (-R) T ((q : ℤ) * ((-R) * (i0 : ℤ) + T * (j0 : ℤ))) G) ↔
      ∀ z ∈ S, R * z.1 ≤ T * z.2 := by
    intro R T
    constructor
    · rintro ⟨hF, hG⟩ z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
        have hc := hF e he; simp only [wt] at hc; push_cast at hc ⊢; linarith
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
        have hc := hG e he; simp only [wt] at hc; push_cast at hc ⊢; linarith
    · intro h
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have hz := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
        simp only [wt]; push_cast at hz ⊢; linarith
      · have hz := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
        simp only [wt]; push_cast at hz ⊢; linarith
  have hprior : ∀ z ∈ S, Rhi * z.1 ≤ Shi * z.2 := (hcap_iff Rhi Shi).mp ⟨hFhi, hGhi⟩
  rcases supporting_cut hRhi hRlo hslope hprior with done | ⟨ρ, σ, hρ, hle_hi, hlt_lo, hcap_S, hhit⟩
  · exact (hcap_iff Rlo Slo).mpr done
  exfalso
  obtain ⟨hFρ, hGρ⟩ := (hcap_iff ρ σ).mpr hcap_S
  have hstrict_hi : Rhi * σ < Shi * ρ := by
    refine lt_of_le_of_ne hle_hi fun heq => ?_
    rcases Finset.mem_union.mp hhit with h | h
    · obtain ⟨e, he, heq_e⟩ := Finset.mem_image.mp h
      rw [Prod.mk.injEq] at heq_e
      have hwt_e : wt (-Rhi) Shi e = (p : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ)) := by
        simp only [wt]; push_cast at heq_e ⊢; linear_combination heq + Rhi * heq_e.1 - Shi * heq_e.2
      have hge := hFclear e he hwt_e
      omega
    · obtain ⟨e, he, heq_e⟩ := Finset.mem_image.mp h
      rw [Prod.mk.injEq] at heq_e
      have hwt_e : wt (-Rhi) Shi e = (q : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ)) := by
        simp only [wt]; push_cast at heq_e ⊢; linear_combination heq + Rhi * heq_e.1 - Shi * heq_e.2
      have hge := hGclear e he hwt_e
      omega
  have hv_pos : 0 < (-ρ) * (i0 : ℤ) + σ * (j0 : ℤ) := by
    have h1 : 0 < (Rlo * σ - Slo * ρ) * (j0 : ℤ) := mul_pos (by omega) (by omega)
    have h2 : Rlo * ((-ρ) * (i0 : ℤ) + σ * (j0 : ℤ)) =
        ρ * ((-Rlo) * (i0 : ℤ) + Slo * (j0 : ℤ)) + (Rlo * σ - Slo * ρ) * (j0 : ℤ) := by ring
    have h3 : 0 < ρ * ((-Rlo) * (i0 : ℤ) + Slo * (j0 : ℤ)) := mul_pos hρ hwt_lo
    nlinarith
  have hD_pos : 0 < σ - ρ := by nlinarith
  have hstrict_crit : σ - ρ < ((p + q : ℕ) : ℤ) * ((-ρ) * (i0 : ℤ) + σ * (j0 : ℤ)) := by
    have h1 : 0 < Rlo * σ - Slo * ρ := by omega
    have h2 : 0 < ((p + q : ℕ) : ℤ) * (j0 : ℤ) - 1 := by
      have : 2 ≤ (p + q) * j0 := by nlinarith
      omega
    have h3 : Rlo * (((p + q : ℕ) : ℤ) * ((-ρ) * (i0 : ℤ) + σ * (j0 : ℤ)) - (σ - ρ)) =
        ρ * (((p + q : ℕ) : ℤ) * ((-Rlo) * (i0 : ℤ) + Slo * (j0 : ℤ)) - (Slo - Rlo)) +
        (Rlo * σ - Slo * ρ) * (((p + q : ℕ) : ℤ) * (j0 : ℤ) - 1) := by ring
    have h4 : 0 ≤ ρ * (((p + q : ℕ) : ℤ) * ((-Rlo) * (i0 : ℤ) + Slo * (j0 : ℤ)) - (Slo - Rlo)) :=
      mul_nonneg hρ.le (by omega)
    have h5 : 0 < (Rlo * σ - Slo * ρ) * (((p + q : ℕ) : ℤ) * (j0 : ℤ) - 1) := mul_pos h1 h2
    nlinarith
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hv_pos.le
  have hv_nat : 0 < v := by omega
  have hFp_wt : (p : ℤ) * ((-ρ) * (i0 : ℤ) + σ * (j0 : ℤ)) = ((p * v : ℕ) : ℤ) := by
    rw [hv]; push_cast; ring
  have hGq_wt : (q : ℤ) * ((-ρ) * (i0 : ℤ) + σ * (j0 : ℤ)) = ((q * v : ℕ) : ℤ) := by
    rw [hv]; push_cast; ring
  rw [hFp_wt] at hFρ
  rw [hGq_wt] at hGρ
  have hdegF : (topRow (-ρ) σ ((p * v : ℕ) : ℤ) F).natDegree = p * j0 := by
    have heqF : (-ρ) * ((p * i0 : ℕ) : ℤ) + σ * ((p * j0 : ℕ) : ℤ) = ((p * v : ℕ) : ℤ) := by
      push_cast; linear_combination (p : ℤ) * hv
    have heqFhi : (-Rhi) * ((p * i0 : ℕ) : ℤ) + Shi * ((p * j0 : ℕ) : ℤ) =
        (p : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ)) := by push_cast; ring
    rw [← heqF]
    exact neg_cut_degree hρ hstrict_hi (heqFhi ▸ hFhi) hFcorn
  have hdegG : (topRow (-ρ) σ ((q * v : ℕ) : ℤ) G).natDegree = q * j0 := by
    have heqG : (-ρ) * ((q * i0 : ℕ) : ℤ) + σ * ((q * j0 : ℕ) : ℤ) = ((q * v : ℕ) : ℤ) := by
      push_cast; linear_combination (q : ℤ) * hv
    have heqGhi : (-Rhi) * ((q * i0 : ℕ) : ℤ) + Shi * ((q * j0 : ℕ) : ℤ) =
        (q : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ)) := by push_cast; ring
    rw [← heqG]
    exact neg_cut_degree hρ hstrict_hi (heqGhi ▸ hGhi) hGcorn
  have hcomm := row_commute_pq (p := p) (q := q) (ρ := -ρ) (σ := σ) (d := v)
    (by omega) (by omega) hv_nat (by rw [← hv]; linarith) hFρ hGρ hj
  have hother : (∃ j ∈ (topRow (-ρ) σ ((p * v : ℕ) : ℤ) F).support, j < p * j0) ∨
      (∃ j ∈ (topRow (-ρ) σ ((q * v : ℕ) : ℤ) G).support, j < q * j0) := by
    rcases Finset.mem_union.mp hhit with h | h
    · left
      obtain ⟨e, he, heq_e⟩ := Finset.mem_image.mp h
      rw [Prod.mk.injEq] at heq_e
      have hwt_e : wt (-ρ) σ (e.1, e.2) = ((p * v : ℕ) : ℤ) := by
        simp only [wt]; rw [← hFp_wt]; push_cast at heq_e ⊢; linear_combination ρ * heq_e.1 - σ * heq_e.2
      refine ⟨e.2, mem_support_iff.mpr ?_, by omega⟩
      rw [topRow_coeff (ρ := -ρ) (σ := σ) (d := ((p * v : ℕ) : ℤ)) (by omega) hwt_e F]
      exact Finsupp.mem_support_iff.mp he
    · right
      obtain ⟨e, he, heq_e⟩ := Finset.mem_image.mp h
      rw [Prod.mk.injEq] at heq_e
      have hwt_e : wt (-ρ) σ (e.1, e.2) = ((q * v : ℕ) : ℤ) := by
        simp only [wt]; rw [← hGq_wt]; push_cast at heq_e ⊢; linear_combination ρ * heq_e.1 - σ * heq_e.2
      refine ⟨e.2, mem_support_iff.mpr ?_, by omega⟩
      rw [topRow_coeff (ρ := -ρ) (σ := σ) (d := ((q * v : ℕ) : ℤ)) (by omega) hwt_e G]
      exact Finsupp.mem_support_iff.mp he
  obtain ⟨f, a, b, hf_deg, ha, _, hF_eq, _, hf_low, _⟩ :=
    common_face_grid_pq (p := p) (q := q) (ρ := -ρ) (σ := σ) (u := (i0 : ℤ)) (v := j0) (h := v)
      (by omega) (by omega) hcop hj0 hdegF hdegG hcomm hv
      (topRow_grid (-ρ) σ _ F) (topRow_grid (-ρ) σ _ G) hother
  have hf_ne : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hFrow : RowAt (-ρ) σ F (p * v) (C a * f ^ p) :=
    ⟨hFρ, hF_eq, mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero p hf_ne)⟩
  by_cases htwo : ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y
  · obtain ⟨x, y, hx, hy, hxy⟩ := htwo
    obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le hD_pos.le
    have hD_nat : 0 < D := by omega
    have ⟨hm_gt, hm_i, hm_j⟩ := corner_denominator_pq (l := 1) (p := p) (d := v) (D := D)
      (a := i0) (b := j0) (by omega) (by omega) (by omega) hv_nat hD_nat
      (by simpa using hv) hFrow hf_deg hc hj hx hy hxy
    have h1 := Nat.dvd_gcd hm_i hm_j
    rw [hcop_ij.gcd_eq_one] at h1
    have := Nat.le_of_dvd (by decide) h1
    omega
  · have hlow_b : ∃ j ∈ (C a * f ^ p).support, j < p * j0 := by
      have htr : (C a * f ^ p).rootMultiplicity 0 = p * f.rootMultiplicity 0 := by
        rw [rootMultiplicity_C_mul ha, rootMultiplicity_pow_L f hf_ne 0 p]
      have hne0 : C a * f ^ p ≠ 0 := hFrow.nz
      refine ⟨(C a * f ^ p).natTrailingDegree, natTrailingDegree_mem_support_of_nonzero hne0, ?_⟩
      rw [← rootMultiplicity_eq_natTrailingDegree', htr]
      exact Nat.mul_lt_mul_of_pos_left hf_low (by omega)
    have hone_b : ¬ ∃ x y : k, (C a * f ^ p).IsRoot x ∧ (C a * f ^ p).IsRoot y ∧ x ≠ y := by
      rintro ⟨x, y, hx, hy, hxy⟩
      have hx' : f.IsRoot x := by
        simp only [IsRoot, eval_mul, eval_C, eval_pow] at hx
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left ha)
      have hy' : f.IsRoot y := by
        simp only [IsRoot, eval_mul, eval_C, eval_pow] at hy
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy).resolve_left ha)
      exact htwo ⟨x, y, hx', hy', hxy⟩
    have hdeg_b : (C a * f ^ p).natDegree = p * j0 := by rw [← hF_eq]; exact hdegF
    have hline_b : (-ρ) * ((p * i0 : ℕ) : ℤ) + σ * ((p * j0 : ℕ) : ℤ) = ((p * v : ℕ) : ℤ) := by
      push_cast; linear_combination (p : ℤ) * hv
    obtain ⟨n, hn⟩ := single_angle_neg hρ hFrow hline_b hdeg_b hlow_b hone_b
    apply hnoint n
    refine ⟨?_, ?_⟩
    · have : Slo * ρ < (n * Rlo) * ρ := by rw [hn] at hlt_lo; linarith
      exact lt_of_mul_lt_mul_right this hρ.le
    · have : (n * Rhi) * ρ < Shi * ρ := by rw [hn] at hstrict_hi; linarith
      exact lt_of_mul_lt_mul_right this hρ.le

/-- At an integer slope `(-1, n)` for a coprime corner `(i0, j0)` (`1 < n`), the face polynomial
has a single root `γ`, so `shiftMap n γ` makes `topRow (-1) n _ F'` and `G'` monomials. -/
theorem integer_slope_shift {F G : L k} {p q i0 j0 : ℕ} {n : ℕ} {Rhi Shi : ℤ} {c : k}
    (hp : 2 ≤ p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (hj0 : 0 < j0) (hcop_ij : Nat.Coprime i0 j0)
    (hn_gt1 : 1 < n) (hRhi : 0 < Rhi) (hord : Rhi * (n : ℤ) < Shi)
    (hv_pos : 0 < -(i0 : ℤ) + (n : ℤ) * (j0 : ℤ))
    (hcrit : (n : ℤ) - 1 < ((p + q : ℕ) : ℤ) * (-(i0 : ℤ) + (n : ℤ) * (j0 : ℤ)))
    (hFhi : capped (-Rhi) Shi ((p : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ))) F)
    (hGhi : capped (-Rhi) Shi ((q : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ))) G)
    (hFn : capped (-1) (n : ℤ) ((p : ℤ) * (-(i0 : ℤ) + (n : ℤ) * (j0 : ℤ))) F)
    (hGn : capped (-1) (n : ℤ) ((q : ℤ) * (-(i0 : ℤ) + (n : ℤ) * (j0 : ℤ))) G)
    (hFcorn : F.coeff (((p * i0 : ℕ) : ℤ), p * j0) ≠ 0)
    (hGcorn : G.coeff (((q * i0 : ℕ) : ℤ), q * j0) ≠ 0)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    ∃ γ a b : k, a ≠ 0 ∧ b ≠ 0 ∧
      let F' := shiftMap (n : ℤ) γ F
      let G' := shiftMap (n : ℤ) γ G
      RowAt (-1) (n : ℤ) F' (p * (-(i0 : ℤ) + (n : ℤ) * (j0 : ℤ)).toNat) (C a * X ^ (p * j0)) ∧
      RowAt (-1) (n : ℤ) G' (q * (-(i0 : ℤ) + (n : ℤ) * (j0 : ℤ)).toNat) (C b * X ^ (q * j0)) ∧
      F'.coeff (((p * i0 : ℕ) : ℤ), p * j0) ≠ 0 ∧
      G'.coeff (((q * i0 : ℕ) : ℤ), q * j0) ≠ 0 ∧
      (∀ e ∈ F'.coeff.support, wt (-1) (n : ℤ) e = (p : ℤ) * (-(i0 : ℤ) + (n : ℤ) * (j0 : ℤ)) → p * j0 ≤ e.2) ∧
      (∀ e ∈ G'.coeff.support, wt (-1) (n : ℤ) e = (q : ℤ) * (-(i0 : ℤ) + (n : ℤ) * (j0 : ℤ)) → q * j0 ≤ e.2) ∧
      jac F' G' = single (0, 0) c := by
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hv_pos.le
  have hv_nat : 0 < v := by omega
  have hv_toNat : (-(i0 : ℤ) + (n : ℤ) * (j0 : ℤ)).toNat = v := by omega
  have hFp_wt : (p : ℤ) * (-(i0 : ℤ) + (n : ℤ) * (j0 : ℤ)) = ((p * v : ℕ) : ℤ) := by
    rw [hv]; push_cast; ring
  have hGq_wt : (q : ℤ) * (-(i0 : ℤ) + (n : ℤ) * (j0 : ℤ)) = ((q * v : ℕ) : ℤ) := by
    rw [hv]; push_cast; ring
  rw [hFp_wt] at hFn
  rw [hGq_wt] at hGn
  have hdegF : (topRow (-1) (n : ℤ) ((p * v : ℕ) : ℤ) F).natDegree = p * j0 := by
    have heqF : (-1 : ℤ) * ((p * i0 : ℕ) : ℤ) + (n : ℤ) * ((p * j0 : ℕ) : ℤ) = ((p * v : ℕ) : ℤ) := by
      push_cast; linear_combination (p : ℤ) * hv
    have heqFhi : (-Rhi) * ((p * i0 : ℕ) : ℤ) + Shi * ((p * j0 : ℕ) : ℤ) =
        (p : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ)) := by push_cast; ring
    rw [← heqF]
    exact neg_cut_degree (by decide) (by simpa using hord) (heqFhi ▸ hFhi) hFcorn
  have hdegG : (topRow (-1) (n : ℤ) ((q * v : ℕ) : ℤ) G).natDegree = q * j0 := by
    have heqG : (-1 : ℤ) * ((q * i0 : ℕ) : ℤ) + (n : ℤ) * ((q * j0 : ℕ) : ℤ) = ((q * v : ℕ) : ℤ) := by
      push_cast; linear_combination (q : ℤ) * hv
    have heqGhi : (-Rhi) * ((q * i0 : ℕ) : ℤ) + Shi * ((q * j0 : ℕ) : ℤ) =
        (q : ℤ) * ((-Rhi) * (i0 : ℤ) + Shi * (j0 : ℤ)) := by push_cast; ring
    rw [← heqG]
    exact neg_cut_degree (by decide) (by simpa using hord) (heqGhi ▸ hGhi) hGcorn
  have hcomm := row_commute_pq (p := p) (q := q) (ρ := -1) (σ := (n : ℤ)) (d := v)
    (by omega) (by omega) hv_nat (by rw [← hv]; linarith) hFn hGn hj
  obtain ⟨f, a0, b0, hf_deg, ha0, hb0, hF_eq, hG_eq⟩ :=
    face_root_pq (by omega) (by omega) hcop hj0 hdegF hdegG hcomm
  have hf_ne : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hFrow : RowAt (-1) (n : ℤ) F (p * v) (C a0 * f ^ p) :=
    ⟨hFn, hF_eq, mul_ne_zero (C_ne_zero.mpr ha0) (pow_ne_zero p hf_ne)⟩
  have hGrow : RowAt (-1) (n : ℤ) G (q * v) (C b0 * f ^ q) :=
    ⟨hGn, hG_eq, mul_ne_zero (C_ne_zero.mpr hb0) (pow_ne_zero q hf_ne)⟩
  have hone : ¬ ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
    rintro ⟨x, y, hx, hy, hxy⟩
    have ⟨hm_gt, hm_i, hm_j⟩ := corner_denominator_pq (l := 1) (p := p) (d := v) (D := n - 1)
      (a := i0) (b := j0) (by omega) (by decide) (by omega) hv_nat (by omega)
      (by simpa using hv) hFrow hf_deg hc hj hx hy hxy
    have h1 := Nat.dvd_gcd hm_i hm_j
    rw [hcop_ij.gcd_eq_one] at h1
    have := Nat.le_of_dvd (by decide) h1
    omega
  obtain ⟨γ, hγ_ord⟩ := single_order hf_ne hf_deg hone
  obtain ⟨S, hS⟩ := pow_rootMultiplicity_dvd f γ
  rw [hγ_ord] at hS
  have hS_ne : S ≠ 0 := by intro h; apply hf_ne; rw [hS, h, mul_zero]
  have hS_deg : S.natDegree = 0 := by
    have h1 := congrArg natDegree hS
    rw [hf_deg, natDegree_mul (pow_ne_zero j0 (X_sub_C_ne_zero γ)) hS_ne, natDegree_pow,
      natDegree_X_sub_C, mul_one] at h1
    omega
  have hS_C : S = C (S.coeff 0) := eq_C_of_natDegree_eq_zero hS_deg
  have hs0_ne : S.coeff 0 ≠ 0 := by intro h; apply hS_ne; rw [hS_C, h, map_zero]
  have hf_form : f = C (S.coeff 0) * (X - C γ) ^ j0 := by
    rw [hS, mul_comm]; conv_lhs => rw [hS_C]
  have hf_comp : f.comp (X + C γ) = C (S.coeff 0) * X ^ j0 := by
    rw [hf_form, mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
  have hFrow' := shiftMap_self_row γ hFrow
  have hGrow' := shiftMap_self_row γ hGrow
  have hFp_comp : (C a0 * f ^ p).comp (X + C γ) = C (a0 * (S.coeff 0) ^ p) * X ^ (p * j0) := by
    rw [mul_comp, C_comp, pow_comp, hf_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← pow_mul, mul_comm j0 p]
  have hGq_comp : (C b0 * f ^ q).comp (X + C γ) = C (b0 * (S.coeff 0) ^ q) * X ^ (q * j0) := by
    rw [mul_comp, C_comp, pow_comp, hf_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← pow_mul, mul_comm j0 q]
  rw [hFp_comp] at hFrow'
  rw [hGq_comp] at hGrow'
  have ha_ne : a0 * (S.coeff 0) ^ p ≠ 0 := mul_ne_zero ha0 (pow_ne_zero p hs0_ne)
  have hb_ne : b0 * (S.coeff 0) ^ q ≠ 0 := mul_ne_zero hb0 (pow_ne_zero q hs0_ne)
  have hFcorn' : (shiftMap (n : ℤ) γ F).coeff (((p * i0 : ℕ) : ℤ), p * j0) ≠ 0 := by
    have h1 := topRow_coeff (ρ := -1) (σ := (n : ℤ)) (d := ((p * v : ℕ) : ℤ)) (by decide)
      (i := ((p * i0 : ℕ) : ℤ)) (j := p * j0)
      (by simp only [wt]; push_cast; linear_combination (p : ℤ) * hv) (shiftMap (n : ℤ) γ F)
    rw [hFrow'.row] at h1
    rw [← h1, coeff_C_mul, coeff_X_pow_self, mul_one]
    exact ha_ne
  have hGcorn' : (shiftMap (n : ℤ) γ G).coeff (((q * i0 : ℕ) : ℤ), q * j0) ≠ 0 := by
    have h1 := topRow_coeff (ρ := -1) (σ := (n : ℤ)) (d := ((q * v : ℕ) : ℤ)) (by decide)
      (i := ((q * i0 : ℕ) : ℤ)) (j := q * j0)
      (by simp only [wt]; push_cast; linear_combination (q : ℤ) * hv) (shiftMap (n : ℤ) γ G)
    rw [hGrow'.row] at h1
    rw [← h1, coeff_C_mul, coeff_X_pow_self, mul_one]
    exact hb_ne
  refine ⟨γ, a0 * (S.coeff 0) ^ p, b0 * (S.coeff 0) ^ q, ha_ne, hb_ne, ?_, ?_, hFcorn', hGcorn', ?_, ?_, ?_⟩
  · rwa [hv_toNat]
  · rwa [hv_toNat]
  · intro e he hwt
    rw [hFp_wt] at hwt
    have hc_nz := Finsupp.mem_support_iff.mp he
    have h1 := topRow_coeff (ρ := -1) (σ := (n : ℤ)) (d := ((p * v : ℕ) : ℤ)) (by decide)
      (i := e.1) (j := e.2) hwt (shiftMap (n : ℤ) γ F)
    rw [hFrow'.row] at h1
    have hne : (C (a0 * (S.coeff 0) ^ p) * X ^ (p * j0)).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
    rw [coeff_C_mul, coeff_X_pow] at hne
    by_contra hlt
    rw [ite_eq_right (by omega), mul_zero] at hne
    exact hne rfl
  · intro e he hwt
    rw [hGq_wt] at hwt
    have hc_nz := Finsupp.mem_support_iff.mp he
    have h1 := topRow_coeff (ρ := -1) (σ := (n : ℤ)) (d := ((q * v : ℕ) : ℤ)) (by decide)
      (i := e.1) (j := e.2) hwt (shiftMap (n : ℤ) γ G)
    rw [hGrow'.row] at h1
    have hne : (C (b0 * (S.coeff 0) ^ q) * X ^ (q * j0)).coeff e.2 ≠ 0 := h1.symm ▸ hc_nz
    rw [coeff_C_mul, coeff_X_pow] at hne
    by_contra hlt
    rw [ite_eq_right (by omega), mul_zero] at hne
    exact hne rfl
  · rw [shiftMap_jac, hj, shiftMap_constant]

omit [IsAlgClosed k] in
theorem critical_stop_contra {F G : L k} {p q d : ℕ} {R S : ℤ} {c : k}
    (hR : 0 < R) (hcrit : ((p + q : ℕ) : ℤ) * (d : ℤ) = S - R)
    (hndP : ¬ R ∣ ((p * d : ℕ) : ℤ)) (hndQ : ¬ R ∣ ((q * d : ℕ) : ℤ))
    (hF : capped (-R) S ((p * d : ℕ) : ℤ) F) (hG : capped (-R) S ((q * d : ℕ) : ℤ) G)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) : False := by
  have heq := topRow_jac hF hG
  have h0 : ((p * d : ℕ) : ℤ) + ((q * d : ℕ) : ℤ) - (-R + S) = 0 := by
    push_cast at hcrit ⊢; linarith
  rw [h0, hj, topRow_single, ite_eq_left (by simp [wt]), monomial_zero_left] at heq
  have hp0 : (topRow (-R) S ((p * d : ℕ) : ℤ) F).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    by_contra hne
    obtain ⟨i, hi⟩ := topRow_grid (-R) S ((p * d : ℕ) : ℤ) F 0 (mem_support_iff.mpr hne)
    exact hndP ⟨-i, by simp only [Nat.cast_zero, mul_zero, add_zero] at hi; linarith⟩
  have hq0 : (topRow (-R) S ((q * d : ℕ) : ℤ) G).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    by_contra hne
    obtain ⟨i, hi⟩ := topRow_grid (-R) S ((q * d : ℕ) : ℤ) G 0 (mem_support_iff.mpr hne)
    exact hndQ ⟨-i, by simp only [Nat.cast_zero, mul_zero, add_zero] at hi; linarith⟩
  have hev := congrArg (Polynomial.eval 0) heq
  simp only [eval_sub, eval_mul, eval_C, hp0, hq0, mul_zero, zero_mul, sub_self] at hev
  have hR_ne : ((-R : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hR_ne hc hev

end LowerSlopeCore

section UnivariateLaurent

/-- Univariate Laurent polynomials `k[Y, Y⁻¹]` as `AddMonoidAlgebra k ℤ`. -/
abbrev L1 (k : Type*) [Field k] := AddMonoidAlgebra k ℤ

omit [CharZero k] [IsAlgClosed k] in
theorem L1_single_mul_single (m n : ℤ) (a b : k) :
    (single m a : L1 k) * single n b = single (m + n) (a * b) :=
  AddMonoidAlgebra.single_mul_single m n a b

omit [CharZero k] [IsAlgClosed k] in
theorem L1_single_zero_nat (n : ℕ) : (single (0 : ℤ) (n : k) : L1 k) = (n : L1 k) :=
  map_natCast (singleZeroRingHom : k →+* L1 k) n

/-- Formal derivative `d/dY` on `L1 k`: sends `a * Y^n` to `(n * a) * Y^(n - 1)`. -/
def dY : L1 k →ₗ[k] L1 k where
  toFun f := f.coeff.sum fun n a => single (n - 1) ((n : k) * a)
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index (fun _ => by simp) (fun _ _ _ _ => by rw [mul_add, single_add])
  map_smul' r f := by
    simp only [RingHom.id_apply, AddMonoidAlgebra.coeff_smul]
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    rw [Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only
    rw [smul_eq_mul, smul_single, smul_eq_mul]
    congr 1; ring

omit [CharZero k] [IsAlgClosed k] in
theorem dY_single (n : ℤ) (a : k) :
    dY (single n a : L1 k) = single (n - 1) ((n : k) * a) := by
  change (single n a : L1 k).coeff.sum (fun m b => single (m - 1) ((m : k) * b)) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

omit [CharZero k] [IsAlgClosed k] in
theorem dY_coeff (f : L1 k) (n : ℤ) :
    (dY f).coeff n = ((n + 1 : ℤ) : k) * f.coeff (n + 1) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq, mul_add]
  | single m a =>
    rw [dY_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : m = n + 1
    · subst h; simp
    · have h' : m - 1 ≠ n := by omega
      simp [h, h']

omit [CharZero k] [IsAlgClosed k] in
theorem dY_mul (f g : L1 k) : dY (f * g) = dY f * g + f * dY g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [add_mul, map_add, map_add, add_mul, add_mul, hp, hq]; abel
  | single m a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs =>
      rw [mul_add, map_add, map_add, mul_add, mul_add, hr, hs]; abel
    | single n b =>
      rw [L1_single_mul_single, dY_single, dY_single, dY_single,
        L1_single_mul_single, L1_single_mul_single]
      have he1 : m - 1 + n = m + n - 1 := by ring
      have he2 : m + (n - 1) = m + n - 1 := by ring
      rw [he1, he2, ← single_add]
      congr 1
      push_cast; ring

omit [CharZero k] [IsAlgClosed k] in
theorem dY_pow (f : L1 k) : ∀ n : ℕ, dY (f ^ n) = (n : k) • (f ^ (n - 1) * dY f)
  | 0 => by simp only [pow_zero, Nat.cast_zero, zero_smul]; change dY (single (0 : ℤ) (1 : k)) = 0; rw [dY_single]; simp
  | 1 => by simp
  | n + 2 => by
    rw [pow_succ, dY_mul, dY_pow f (n + 1)]
    have h1 : n + 1 - 1 = n := by omega
    have h2 : n + 2 - 1 = n + 1 := by omega
    rw [h1, h2, pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have hm : (f ^ n * dY f) * f = f ^ n * f * dY f := by ring
    rw [add_mul, smul_mul_assoc, hm]
    have h2s : (2 : k) • (f ^ n * f * dY f) = (f ^ n * f * dY f) + (f ^ n * f * dY f) := by
      rw [← one_add_one_eq_two, add_smul, one_smul]
    rw [show (↑(2 : ℕ) : k) = (2 : k) by norm_num, h2s]
    abel

omit [CharZero k] [IsAlgClosed k] in
theorem dY_one : dY (1 : L1 k) = 0 := by
  change dY (single (0 : ℤ) (1 : k)) = 0
  rw [dY_single]; simp

omit [CharZero k] [IsAlgClosed k] in
theorem dY_single_zero (a : k) : dY (single (0 : ℤ) a : L1 k) = 0 := by
  rw [dY_single]; simp

omit [IsAlgClosed k] in
theorem dY_eq_zero_iff (f : L1 k) : dY f = 0 ↔ ∃ c : k, f = single (0 : ℤ) c := by
  constructor
  · intro hf
    refine ⟨f.coeff 0, ?_⟩
    apply AddMonoidAlgebra.ext
    ext n
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : n = 0
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h)]
      have hc := congrArg (fun g : L1 k => g.coeff (n - 1)) hf
      rw [dY_coeff, show n - 1 + 1 = n by ring, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact (mul_eq_zero.mp hc).resolve_left (Int.cast_ne_zero.mpr h)
  · rintro ⟨c, rfl⟩
    exact dY_single_zero c

omit [IsAlgClosed k] in
theorem dY_eq_single_neg {f : L1 k} {m : ℕ} {a : k} (hm : 0 < m)
    (hf : dY f = single (-((m : ℤ) + 1)) a) :
    ∃ c : k, f = single (-(m : ℤ)) (-a / (m : k)) + single (0 : ℤ) c := by
  have hsub : dY (f - single (-(m : ℤ)) (-a / (m : k))) = 0 := by
    rw [map_sub, hf, dY_single, show -(m : ℤ) - 1 = -((m : ℤ) + 1) by ring]
    have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hc : ((-(m : ℤ) : ℤ) : k) * (-a / (m : k)) = a := by
      push_cast; field_simp
    rw [hc, sub_self]
  obtain ⟨c, hc⟩ := (dY_eq_zero_iff _).mp hsub
  exact ⟨c, eq_add_of_sub_eq' (by simpa [add_comm] using hc)⟩

/-- Embed `k[X]` into `L1 k` via `X^n ↦ single (n : ℤ) 1`. -/
def embedY : k[X] →+* L1 k :=
  Polynomial.eval₂RingHom singleZeroRingHom (single (1 : ℤ) 1)

omit [CharZero k] [IsAlgClosed k] in
theorem embedY_monomial (n : ℕ) (a : k) :
    embedY (monomial n a) = (single (n : ℤ) a : L1 k) := by
  rw [embedY, coe_eval₂RingHom, eval₂_monomial, single_pow]
  change single (0 : ℤ) a * single (n • (1 : ℤ)) (1 ^ n) = _
  rw [L1_single_mul_single, one_pow, mul_one, zero_add, nsmul_eq_mul, mul_one]

omit [CharZero k] [IsAlgClosed k] in
theorem embedY_coeff (p : k[X]) (n : ℤ) :
    (embedY p).coeff n = if 0 ≤ n then p.coeff n.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, Polynomial.coeff_add]
    split <;> simp
  | monomial m a =>
    rw [embedY_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, coeff_monomial]
    by_cases h : (m : ℤ) = n
    · subst h; simp
    · rw [ite_eq_right h]
      split_ifs with h0
      · symm; exact Finsupp.single_eq_of_ne (by omega)
      · rfl

omit [CharZero k] [IsAlgClosed k] in
theorem embedY_dY (p : k[X]) : dY (embedY p) = embedY p.derivative := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, derivative_add, map_add, hf, hg]
  | monomial m a =>
    rw [embedY_monomial, dY_single, derivative_monomial, embedY_monomial]
    cases m with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, Nat.cast_succ, show (n : ℤ) + 1 - 1 = (n : ℤ) by ring,
        Int.cast_add, Int.cast_natCast, Int.cast_one, mul_comm]
      push_cast; rfl

private def doubleHomZ : ℤ →+ ℤ where
  toFun n := 2 * n
  map_zero' := by simp
  map_add' a b := by ring

/-- `Y ↦ t^2` doubling hom `L1 k →+* L1 k` for handling half-integer powers without square roots. -/
def doubleY : L1 k →+* L1 k :=
  mapDomainRingHom k doubleHomZ

omit [CharZero k] [IsAlgClosed k] in
theorem doubleY_single (n : ℤ) (a : k) :
    doubleY (single n a : L1 k) = single (2 * n) a :=
  mapDomain_single

omit [CharZero k] [IsAlgClosed k] in
theorem doubleY_coeff (f : L1 k) (n : ℤ) :
    (doubleY f).coeff n = if 2 ∣ n then f.coeff (n / 2) else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hp, hq]
    split <;> simp
  | single m a =>
    rw [doubleY_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : 2 * m = n
    · subst h
      rw [ite_eq_left rfl, ite_eq_left ⟨m, rfl⟩, Int.mul_ediv_cancel_left m (by decide), ite_eq_left rfl]
    · rw [ite_eq_right h]
      split
      · next hd =>
        obtain ⟨r, rfl⟩ := hd
        rw [Int.mul_ediv_cancel_left r (by decide), ite_eq_right (by omega)]
      · rfl

omit [CharZero k] [IsAlgClosed k] in
theorem doubleY_dY (f : L1 k) :
    dY (doubleY f) = single (1 : ℤ) (2 : k) * doubleY (dY f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, mul_add, hp, hq]
  | single m a =>
    rw [doubleY_single, dY_single, dY_single, doubleY_single, L1_single_mul_single]
    congr 1
    · ring
    · push_cast; ring

/-- Coefficient-wise `dY` on `(L1 k)[X]`. -/
def dYP : (L1 k)[X] →ₗ[k] (L1 k)[X] where
  toFun P := P.sum fun i c => monomial i (dY c)
  map_add' P Q := by
    refine Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by rw [map_add, map_add])
  map_smul' r P := by
    simp only [RingHom.id_apply]
    refine Polynomial.ext_iff.mpr fun i => ?_
    change (Polynomial.lcoeff (L1 k) i) ((r • P).sum fun j c => monomial j (dY c)) =
      r • (Polynomial.lcoeff (L1 k) i) (P.sum fun j c => monomial j (dY c))
    rw [Polynomial.sum_def, Polynomial.sum_def, map_sum, map_sum, Finset.smul_sum]
    have hsub : (r • P).support ⊆ P.support := Polynomial.support_smul r P
    rw [Finset.sum_subset hsub (fun j _ hj => by
      simp only [mem_support_iff, not_not, Polynomial.coeff_smul, smul_eq_zero] at hj
      rcases hj with rfl | hj0
      · simp [Polynomial.lcoeff_apply]
      · simp [Polynomial.lcoeff_apply, hj0])]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.lcoeff_apply, coeff_monomial, coeff_smul, map_smul]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]

theorem dYP_coeff (P : (L1 k)[X]) (i : ℕ) : (dYP P).coeff i = dY (P.coeff i) := by
  change (Polynomial.lcoeff (L1 k) i) (P.sum fun j c => monomial j (dY c)) = dY (P.coeff i)
  rw [Polynomial.sum_def, map_sum]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · simp [Polynomial.lcoeff_apply]
    · intro j _ hji; simp [Polynomial.lcoeff_apply, coeff_monomial, hji]
    · intro h; exact (h hi).elim
  · rw [Finset.sum_eq_zero]
    · simp only [mem_support_iff, not_not] at hi; rw [hi, map_zero]
    · intro j hj; have hji : j ≠ i := fun h => hi (h ▸ hj); simp [Polynomial.lcoeff_apply, coeff_monomial, hji]

theorem dYP_monomial (i : ℕ) (c : L1 k) : dYP (monomial i c) = monomial i (dY c) := by
  refine Polynomial.ext_iff.mpr fun j => ?_
  rw [dYP_coeff, coeff_monomial, coeff_monomial]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem dYP_C (c : L1 k) : dYP (C c) = C (dY c) := by
  simpa using dYP_monomial 0 c

theorem dYP_X : dYP (X : (L1 k)[X]) = 0 := by
  refine Polynomial.ext_iff.mpr fun j => ?_
  rw [dYP_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp [dY_one]

theorem dYP_mul (P Q : (L1 k)[X]) : dYP (P * Q) = dYP P * Q + P * dYP Q := by
  refine Polynomial.ext_iff.mpr fun n => ?_
  rw [dYP_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul, Polynomial.coeff_mul,
    map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dY_mul, dYP_coeff, dYP_coeff]

theorem dYP_pow (P : (L1 k)[X]) : ∀ n : ℕ, dYP (P ^ n) = (n : (L1 k)[X]) * P ^ (n - 1) * dYP P
  | 0 => by simp only [pow_zero, Nat.cast_zero, zero_mul]; exact (dYP_C 1).trans (by simp [dY_one])
  | 1 => by simp
  | n + 2 => by
    rw [pow_succ, dYP_mul, dYP_pow P (n + 1)]
    have h1 : n + 1 - 1 = n := by omega
    have h2 : n + 2 - 1 = n + 1 := by omega
    rw [h1, h2, pow_succ]
    push_cast
    ring

/-- Jacobian bracket in `(L1 k)[X]`: `P_X * Q_Y - P_Y * Q_X`. -/
def L1jac (P Q : (L1 k)[X]) : (L1 k)[X] :=
  P.derivative * dYP Q - dYP P * Q.derivative

/-- Lift `k[Y][X]` to `(L1 k)[X]` via `embedY`. -/
def liftL1 : Polynomial (Polynomial k) →+* (L1 k)[X] :=
  Polynomial.mapRingHom embedY

omit [CharZero k] [IsAlgClosed k] in
theorem liftL1_coeff (P : Polynomial (Polynomial k)) (i : ℕ) :
    (liftL1 P).coeff i = embedY (P.coeff i) := by
  simp [liftL1]

theorem liftL1_jac (P Q : Polynomial (Polynomial k)) :
    liftL1 (jac9 P Q) = L1jac (liftL1 P) (liftL1 Q) := by
  have hd : ∀ F : Polynomial (Polynomial k),
      liftL1 F.derivative = (liftL1 F).derivative ∧ liftL1 (dy9 F) = dYP (liftL1 F) := by
    intro F
    constructor
    · exact (Polynomial.derivative_map (p := F) (f := embedY)).symm
    · refine Polynomial.ext_iff.mpr fun i => ?_
      rw [liftL1_coeff, dyCoeff9, dYP_coeff, liftL1_coeff, embedY_dY]
  rw [jac9, map_sub, map_mul, map_mul, (hd P).1, (hd Q).1, (hd P).2, (hd Q).2, L1jac]

theorem dYP_comp (P : (L1 k)[X]) (A : (L1 k)[X]) :
    dYP (P.comp A) = (dYP P).comp A + P.derivative.comp A * dYP A := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [add_comp, map_add, map_add, add_comp, derivative_add, add_comp, add_mul, hf, hg]; ring
  | monomial n c =>
    rw [monomial_comp, dYP_mul, dYP_C, dYP_pow, dYP_monomial, monomial_comp, derivative_monomial]
    cases n with
    | zero => simp
    | succ m =>
      rw [monomial_comp, Nat.add_sub_cancel, map_mul, map_natCast]
      ring

theorem L1jac_comp_linear (P Q : (L1 k)[X]) (a b : L1 k) :
    L1jac (P.comp (C a * X + C b)) (Q.comp (C a * X + C b)) =
      C a * (L1jac P Q).comp (C a * X + C b) := by
  set A : (L1 k)[X] := C a * X + C b
  have hA' : A.derivative = C a := by simp [A]
  rw [L1jac, derivative_comp, derivative_comp, hA', dYP_comp, dYP_comp,
    L1jac, sub_comp, mul_comp, mul_comp]
  ring

theorem L1jac_doubleY (P Q : (L1 k)[X]) :
    L1jac (P.map doubleY) (Q.map doubleY) =
      C (single (1 : ℤ) (2 : k)) * (L1jac P Q).map doubleY := by
  have hd : ∀ F : (L1 k)[X],
      (F.map doubleY).derivative = F.derivative.map doubleY ∧
      dYP (F.map doubleY) = C (single (1 : ℤ) (2 : k)) * (dYP F).map doubleY := by
    intro F
    constructor
    · exact Polynomial.derivative_map (p := F) (f := doubleY)
    · refine Polynomial.ext_iff.mpr fun i => ?_
      rw [dYP_coeff, Polynomial.coeff_map, doubleY_dY, coeff_C_mul, Polynomial.coeff_map, dYP_coeff]
  rw [L1jac, (hd P).1, (hd Q).1, (hd P).2, (hd Q).2, L1jac, Polynomial.map_sub,
    Polynomial.map_mul, Polynomial.map_mul]
  ring

omit [CharZero k] [IsAlgClosed k] in
theorem L1_mul_eq_single {f g : L1 k} {n : ℤ} {a : k} (ha : a ≠ 0)
    (h : f * g = single n a) :
    ∃ n1 a1 n2 a2, f = single n1 a1 ∧ g = single n2 a2 ∧ n1 + n2 = n ∧ a1 * a2 = a := by
  have hf_ne : f ≠ 0 := by
    rintro rfl; rw [zero_mul] at h
    have h0 := congrArg (fun x : L1 k => x.coeff n) h.symm
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    exact ha h0
  have hg_ne : g ≠ 0 := by
    rintro rfl; rw [mul_zero] at h
    have h0 := congrArg (fun x : L1 k => x.coeff n) h.symm
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    exact ha h0
  have hf_cnz : f.coeff ≠ 0 := fun hc => hf_ne (AddMonoidAlgebra.ext hc)
  have hg_cnz : g.coeff ≠ 0 := fun hc => hg_ne (AddMonoidAlgebra.ext hc)
  have hsf : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_cnz
  have hsg : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg_cnz
  let fmin := f.coeff.support.min' hsf
  let fmax := f.coeff.support.max' hsf
  let gmin := g.coeff.support.min' hsg
  let gmax := g.coeff.support.max' hsg
  have hfmin_nz : f.coeff fmin ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsf)
  have hfmax_nz : f.coeff fmax ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsf)
  have hgmin_nz : g.coeff gmin ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsg)
  have hgmax_nz : g.coeff gmax ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsg)
  have hprod_min : (f * g).coeff (fmin + gmin) = f.coeff fmin * g.coeff gmin := by
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single fmin]
    · rw [Finsupp.sum_eq_single gmin]
      · simp
      · intro j _ hne; simp [show fmin + j ≠ fmin + gmin by omega]
      · intro _; simp
    · intro i hi _
      rw [Finsupp.sum, Finset.sum_eq_zero]
      intro j hj
      have hi_ge : fmin ≤ i := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hi)
      have hj_ge : gmin ≤ j := Finset.min'_le _ _ hj
      have hgt : fmin + gmin < i + j := by omega
      simp [ne_of_gt hgt]
    · intro _; simp
  have hprod_max : (f * g).coeff (fmax + gmax) = f.coeff fmax * g.coeff gmax := by
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single fmax]
    · rw [Finsupp.sum_eq_single gmax]
      · simp
      · intro j _ hne; simp [show fmax + j ≠ fmax + gmax by omega]
      · intro _; simp
    · intro i hi _
      rw [Finsupp.sum, Finset.sum_eq_zero]
      intro j hj
      have hi_le : i ≤ fmax := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hi)
      have hj_le : j ≤ gmax := Finset.le_max' _ _ hj
      have hlt : i + j < fmax + gmax := by omega
      simp [ne_of_lt hlt]
    · intro _; simp
  have hmin_eq : fmin + gmin = n := by
    have hnz : (f * g).coeff (fmin + gmin) ≠ 0 := hprod_min.symm ▸ mul_ne_zero hfmin_nz hgmin_nz
    rw [h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hnz
    by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hnz; exact hnz rfl
  have hmax_eq : fmax + gmax = n := by
    have hnz : (f * g).coeff (fmax + gmax) ≠ 0 := hprod_max.symm ▸ mul_ne_zero hfmax_nz hgmax_nz
    rw [h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hnz
    by_contra hne; rw [ite_eq_right (Ne.symm hne)] at hnz; exact hnz rfl
  have hf_le : fmin ≤ fmax := Finset.min'_le _ _ (Finset.max'_mem _ hsf)
  have hg_le : gmin ≤ gmax := Finset.min'_le _ _ (Finset.max'_mem _ hsg)
  have hf_eq : fmin = fmax := by omega
  have hg_eq : gmin = gmax := by omega
  have hf_single : f = single fmin (f.coeff fmin) := by
    apply AddMonoidAlgebra.ext; ext i
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hi : i = fmin
    · subst hi; simp
    · rw [ite_eq_right (Ne.symm hi)]
      by_contra hne
      have hmem : i ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
      have h1 : fmin ≤ i := Finset.min'_le _ _ hmem
      have h2 : i ≤ fmax := Finset.le_max' _ _ hmem
      omega
  have hg_single : g = single gmin (g.coeff gmin) := by
    apply AddMonoidAlgebra.ext; ext j
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hj : j = gmin
    · subst hj; simp
    · rw [ite_eq_right (Ne.symm hj)]
      by_contra hne
      have hmem : j ∈ g.coeff.support := Finsupp.mem_support_iff.mpr hne
      have h1 : gmin ≤ j := Finset.min'_le _ _ hmem
      have h2 : j ≤ gmax := Finset.le_max' _ _ hmem
      omega
  have ha_eq : f.coeff fmin * g.coeff gmin = a := by
    rw [← hprod_min, h, AddMonoidAlgebra.coeff_single, hmin_eq, Finsupp.single_eq_same]
  exact ⟨fmin, f.coeff fmin, gmin, g.coeff gmin, hf_single, hg_single, hmin_eq, ha_eq⟩

omit [CharZero k] [IsAlgClosed k] in
theorem L1_to_poly_of_lower_bound {f : L1 k} {lo : ℤ}
    (hlo : ∀ n ∈ f.coeff.support, lo ≤ n) :
    ∃ p : k[X], embedY p = single (-lo) (1 : k) * f ∧
      ∀ m : ℕ, p.coeff m = f.coeff (lo + m) := by
  let p : k[X] := f.coeff.sum fun n a => monomial (n - lo).toNat a
  have hp_coeff : ∀ m : ℕ, p.coeff m = f.coeff (lo + m) := by
    intro m
    change (Polynomial.lcoeff k m) (f.coeff.sum fun n a => monomial (n - lo).toNat a) = f.coeff (lo + m)
    rw [Finsupp.sum, map_sum]
    by_cases hmem : lo + (m : ℤ) ∈ f.coeff.support
    · rw [Finset.sum_eq_single (lo + m)]
      · simp [Polynomial.lcoeff_apply, coeff_monomial]
      · intro n hn hne
        have hn_ge := hlo n hn
        have hne' : (n - lo).toNat ≠ m := by omega
        simp [Polynomial.lcoeff_apply, coeff_monomial, hne']
      · intro h; exact (h hmem).elim
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
      · intro n hn
        have hn_ge := hlo n hn
        have hne' : (n - lo).toNat ≠ m := by
          intro heq; apply hmem
          have : n = lo + m := by omega
          rwa [← this]
        simp [Polynomial.lcoeff_apply, coeff_monomial, hne']
  refine ⟨p, ?_, hp_coeff⟩
  apply AddMonoidAlgebra.ext; ext n
  rw [embedY_coeff]
  have hmul : (single (-lo) (1 : k) * f).coeff n = f.coeff (n + lo) := by
    rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    rw [Finsupp.sum_eq_single (n + lo)]
    · rw [one_mul, ite_eq_left (by ring)]
    · intro m _ hne; rw [ite_eq_right (by omega)]
    · intro _; simp
  rw [hmul]
  split_ifs with h0
  · rw [hp_coeff, show lo + (n.toNat : ℤ) = n + lo by omega]
  · symm; apply Finsupp.notMem_support_iff.mp
    intro hm; have := hlo _ hm; omega

end UnivariateLaurent

section Deg4Universal

omit [CharZero k] [IsAlgClosed k] in
theorem L1_smul_eq_single_mul (r : k) (x : L1 k) :
    r • x = single (0 : ℤ) r * x := by
  apply AddMonoidAlgebra.ext; ext m
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_eq_single m]
  · simp
  · intro j _ hne; simp [hne]
  · intro _; simp

theorem deg4_jac_expand (A B T q5 q4 q3 q2 q1 q0 : L1 k) :
    L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0) =
      C ((4 : k) • dY q5) * X ^ 8 +
      C ((4 : k) • dY q4 - (12 : k) • dY A) * X ^ 7 +
      C ((4 : k) • dY q3 + (4 : k) • (A * dY q5) - (10 : k) • (dY A * q5) - (6 : k) • dY B) * X ^ 6 +
      C ((4 : k) • dY q2 + (4 : k) • (A * dY q4) + B * dY q5 - (8 : k) • (dY A * q4) -
         (5 : k) • (dY B * q5) - (6 : k) • ((2 : k) • (A * dY A) + dY T)) * X ^ 5 +
      C ((4 : k) • dY q1 + (4 : k) • (A * dY q3) + B * dY q4 - (6 : k) • (dY A * q3) -
         (4 : k) • (dY B * q4) - (5 : k) • (((2 : k) • (A * dY A) + dY T) * q5)) * X ^ 4 +
      C ((4 : k) • dY q0 + (4 : k) • (A * dY q2) + B * dY q3 - (4 : k) • (dY A * q2) -
         (3 : k) • (dY B * q3) - (4 : k) • (((2 : k) • (A * dY A) + dY T) * q4)) * X ^ 3 +
      C ((4 : k) • (A * dY q1) + B * dY q2 - (2 : k) • (dY A * q1) -
         (2 : k) • (dY B * q2) - (3 : k) • (((2 : k) • (A * dY A) + dY T) * q3)) * X ^ 2 +
      C ((4 : k) • (A * dY q0) + B * dY q1 - dY B * q1 -
         (2 : k) • (((2 : k) • (A * dY A) + dY T) * q2)) * X +
      C (B * dY q0 - ((2 : k) • (A * dY A) + dY T) * q1) := by
  set P : (L1 k)[X] := (X ^ 2 + C A) ^ 2 + C B * X + C T
  set Q : (L1 k)[X] := X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0
  have hS2 : (single (0 : ℤ) (2 : k) : L1 k) = (2 : L1 k) := L1_single_zero_nat 2
  have hP' : P.derivative = (4 : (L1 k)[X]) * X ^ 3 + (4 : (L1 k)[X]) * C A * X + C B := by
    simp only [P, derivative_add, derivative_pow, derivative_C, derivative_mul,
      derivative_X, add_zero, mul_one, zero_mul, Nat.cast_ofNat, map_ofNat]
    ring
  have hPy : dYP P = (2 : (L1 k)[X]) * C (dY A) * X ^ 2 + C (dY B) * X + C ((2 : k) • (A * dY A) + dY T) := by
    have hPexp : P = X ^ 4 + C ((2 : k) • A) * X ^ 2 + C B * X + C (A * A + T) := by
      simp only [P, L1_smul_eq_single_mul, hS2, map_add, map_mul, map_ofNat]
      ring
    rw [hPexp, map_add, map_add, map_add, dYP_pow, dYP_X, mul_zero, zero_add,
      dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, mul_zero, add_zero,
      dYP_mul, dYP_C, dYP_X, mul_zero, add_zero, dYP_C,
      map_add, dY_mul, map_smul]
    simp only [L1_smul_eq_single_mul, hS2, map_add, map_mul, map_ofNat]
    ring
  have hQ' : Q.derivative = (6 : (L1 k)[X]) * X ^ 5 + (5 : (L1 k)[X]) * C q5 * X ^ 4 +
      (4 : (L1 k)[X]) * C q4 * X ^ 3 + (3 : (L1 k)[X]) * C q3 * X ^ 2 +
      (2 : (L1 k)[X]) * C q2 * X + C q1 := by
    simp only [Q, derivative_add, derivative_mul, derivative_C, derivative_pow,
      derivative_X, zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_ofNat]
    ring
  have hQy : dYP Q = C (dY q5) * X ^ 5 + C (dY q4) * X ^ 4 + C (dY q3) * X ^ 3 +
      C (dY q2) * X ^ 2 + C (dY q1) * X + C (dY q0) := by
    simp only [Q, map_add, dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, zero_add, add_zero]
  rw [L1jac, hP', hPy, hQ', hQy]
  simp only [L1_smul_eq_single_mul, map_add, map_sub, map_mul,
    show (single (0 : ℤ) (4 : k) : L1 k) = 4 from L1_single_zero_nat 4,
    show (single (0 : ℤ) (12 : k) : L1 k) = 12 from L1_single_zero_nat 12,
    show (single (0 : ℤ) (10 : k) : L1 k) = 10 from L1_single_zero_nat 10,
    show (single (0 : ℤ) (6 : k) : L1 k) = 6 from L1_single_zero_nat 6,
    show (single (0 : ℤ) (8 : k) : L1 k) = 8 from L1_single_zero_nat 8,
    show (single (0 : ℤ) (5 : k) : L1 k) = 5 from L1_single_zero_nat 5,
    show (single (0 : ℤ) (2 : k) : L1 k) = 2 from L1_single_zero_nat 2,
    show (single (0 : ℤ) (3 : k) : L1 k) = 3 from L1_single_zero_nat 3,
    map_ofNat]
  ring

omit [IsAlgClosed k] in
private theorem L1_cancel_nat {m : ℕ} {x : L1 k} (hm : 0 < m) (h : (m : L1 k) * x = 0) : x = 0 := by
  have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsm : (m : k) • x = 0 := by rw [L1_smul_eq_single_mul, L1_single_zero_nat]; exact h
  have := congrArg (fun y : L1 k => ((m : k)⁻¹) • y) hsm
  simpa [smul_smul, inv_mul_cancel₀ hm_ne] using this

omit [IsAlgClosed k] in
private theorem L1_cancel_four {x : L1 k} (h : (4 : k) • x = 0) : x = 0 := by
  apply L1_cancel_nat (m := 4) (by decide)
  have h4 : (single (0 : ℤ) (4 : k) : L1 k) = ((4 : ℕ) : L1 k) := L1_single_zero_nat 4
  rwa [L1_smul_eq_single_mul, h4] at h

omit [IsAlgClosed k] in
private theorem cancel_eight_alg {R : Type*} [CommRing R] [Algebra k R] {x y : R}
    (h : (8 : R) * x = (8 : R) * y) : x = y := by
  have hu : algebraMap k R ((8 : k)⁻¹) * (8 : R) = 1 := by
    rw [← map_ofNat (algebraMap k R) 8, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  calc x = algebraMap k R ((8 : k)⁻¹) * ((8 : R) * x) := by
        rw [← mul_assoc, hu, one_mul]
    _ = algebraMap k R ((8 : k)⁻¹) * ((8 : R) * y) := by rw [h]
    _ = y := by rw [← mul_assoc, hu, one_mul]

-- Pure commutative-algebra identities over any k-algebra R (no L1 / dY unfolding!)
omit [IsAlgClosed k] in
private theorem deg4_alg_c2 {R : Type*} [CommRing R] [Algebra k R]
    (A B T dA dB dT : R) (c5 c4 c3 c2 c1 : k) :
    (4 : k) • (A * (((3 : k) / 2) • (dA * B + A * dB) + ((3 : k) / 2 * c3) • dA +
        c4 • dB + ((15 : k) / 4 * c5) • (A * dA) + ((5 : k) / 4 * c5) • dT)) +
      B * ((6 : k) • (A * dA) + (2 * c4) • dA + ((3 : k) / 2) • dT + ((5 : k) / 4 * c5) • dB) -
      (2 : k) • (dA * (((3 : k) / 2) • (A * B) + ((3 : k) / 2 * c3) • A + c4 • B +
        ((15 : k) / 8 * c5) • (A * A) + ((5 : k) / 4 * c5) • T + algebraMap k R c1)) -
      (2 : k) • (dB * ((3 : k) • (A * A) + (2 * c4) • A + ((3 : k) / 2) • T +
        ((5 : k) / 4 * c5) • B + algebraMap k R c2)) -
      (3 : k) • (((2 : k) • (A * dA) + dT) * (((3 : k) / 2) • B + ((5 : k) / 2 * c5) • A +
        algebraMap k R c3)) =
    -((3 : k) • (dB * T + B * dT) + (2 * c1) • dA + (2 * c2) • dB +
      ((3 : k) / 2 * c3) • (dA * A + A * dA) + (3 * c3) • dT +
      ((5 : k) / 4 * c5) • ((dA * A + A * dA) * A + A * A * dA) +
      ((5 : k) / 2 * c5) • (dA * T + A * dT) +
      ((5 : k) / 8 * c5) • (dB * B + B * dB)) := by
  apply cancel_eight_alg (k := k)
  let u : R := algebraMap k R ((8 : k)⁻¹)
  have hu : (8 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 8, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hr : ∀ (a n : k) (m : ℕ), a * (8 : k) = (m : k) * n → n ≠ 0 →
      algebraMap k R (a / n) = (m : R) * u := fun a n m hm hn => by
    have h1 : a / n = (m : k) * (8 : k)⁻¹ := by
      field_simp [hn]; linear_combination hm
    rw [h1, map_mul, map_natCast]
  have h32 : algebraMap k R ((3 : k) / 2) = 12 * u := by
    simpa using hr 3 2 12 (by norm_num) (by norm_num)
  have h52 : algebraMap k R ((5 : k) / 2) = 20 * u := by
    simpa using hr 5 2 20 (by norm_num) (by norm_num)
  have h54 : algebraMap k R ((5 : k) / 4) = 10 * u := by
    simpa using hr 5 4 10 (by norm_num) (by norm_num)
  have h154 : algebraMap k R ((15 : k) / 4) = 30 * u := by
    simpa using hr 15 4 30 (by norm_num) (by norm_num)
  have h58 : algebraMap k R ((5 : k) / 8) = 5 * u := by
    simpa using hr 5 8 5 (by norm_num) (by norm_num)
  have h158 : algebraMap k R ((15 : k) / 8) = 15 * u := by
    simpa using hr 15 8 15 (by norm_num) (by norm_num)
  simp only [Algebra.smul_def, map_mul, map_ofNat, h32, h52, h54, h154, h58, h158]
  set C5 := algebraMap k R c5; set C4 := algebraMap k R c4; set C3 := algebraMap k R c3
  set C2 := algebraMap k R c2; set C1 := algebraMap k R c1
  linear_combination (24 * (2 * A ^ 2 * dB - 2 * A * B * dA + 2 * A * C3 * dA - B * dT - T * dB)) * hu

omit [IsAlgClosed k] in
private theorem deg4_alg_c1 {R : Type*} [CommRing R] [Algebra k R]
    (A B T dA dB dT : R) (c5 c4 c3 c2 c1 : k) :
    (4 : k) • (A * ((3 : k) • (A * A * dA) + ((3 : k) / 2) • (dA * T + A * dT) +
        ((3 : k) / 4) • (B * dB) + (2 * c4) • (A * dA) + c4 • dT + c2 • dA +
        ((3 : k) / 4 * c3) • dB + ((5 : k) / 8 * c5) • (dA * B + A * dB))) +
      B * (((3 : k) / 2) • (dA * B + A * dB) + ((3 : k) / 2 * c3) • dA +
        c4 • dB + ((15 : k) / 4 * c5) • (A * dA) + ((5 : k) / 4 * c5) • dT) -
      dB * (((3 : k) / 2) • (A * B) + ((3 : k) / 2 * c3) • A + c4 • B +
        ((15 : k) / 8 * c5) • (A * A) + ((5 : k) / 4 * c5) • T + algebraMap k R c1) -
      (2 : k) • (((2 : k) • (A * dA) + dT) * ((3 : k) • (A * A) + (2 * c4) • A +
        ((3 : k) / 2) • T + ((5 : k) / 4 * c5) • B + algebraMap k R c2)) =
    ((3 : k) / 2) • ((dA * B + A * dB) * B + A * B * dB) - ((3 : k) / 2) • (dT * T + T * dT) -
      c1 • dB - (2 * c2) • dT + ((3 : k) / 2 * c3) • (dA * B + A * dB) +
      ((5 : k) / 8 * c5) • ((dA * A + A * dA) * B + A * A * dB) -
      ((5 : k) / 4 * c5) • (dB * T + B * dT) := by
  apply cancel_eight_alg (k := k)
  let u : R := algebraMap k R ((8 : k)⁻¹)
  have hu : (8 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 8, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hr : ∀ (a n : k) (m : ℕ), a * (8 : k) = (m : k) * n → n ≠ 0 →
      algebraMap k R (a / n) = (m : R) * u := fun a n m hm hn => by
    have h1 : a / n = (m : k) * (8 : k)⁻¹ := by
      field_simp [hn]; linear_combination hm
    rw [h1, map_mul, map_natCast]
  have h32 : algebraMap k R ((3 : k) / 2) = 12 * u := by
    simpa using hr 3 2 12 (by norm_num) (by norm_num)
  have h34 : algebraMap k R ((3 : k) / 4) = 6 * u := by
    simpa using hr 3 4 6 (by norm_num) (by norm_num)
  have h54 : algebraMap k R ((5 : k) / 4) = 10 * u := by
    simpa using hr 5 4 10 (by norm_num) (by norm_num)
  have h154 : algebraMap k R ((15 : k) / 4) = 30 * u := by
    simpa using hr 15 4 30 (by norm_num) (by norm_num)
  have h58 : algebraMap k R ((5 : k) / 8) = 5 * u := by
    simpa using hr 5 8 5 (by norm_num) (by norm_num)
  have h158 : algebraMap k R ((15 : k) / 8) = 15 * u := by
    simpa using hr 15 8 15 (by norm_num) (by norm_num)
  simp only [Algebra.smul_def, map_mul, map_ofNat, h32, h34, h54, h154, h58, h158]
  set C5 := algebraMap k R c5; set C4 := algebraMap k R c4; set C3 := algebraMap k R c3
  set C2 := algebraMap k R c2; set C1 := algebraMap k R c1
  linear_combination (48 * A ^ 2 * dT) * hu

omit [IsAlgClosed k] in
private theorem deg4_alg_c0 {R : Type*} [CommRing R] [Algebra k R]
    (A B T dA dB dT : R) (c4 c2 : k) :
    B * ((3 : k) • (A * A * dA) + ((3 : k) / 2) • (dA * T + A * dT) +
        ((3 : k) / 4) • (B * dB) + (2 * c4) • (A * dA) + c4 • dT + c2 • dA) -
      ((2 : k) • (A * dA) + dT) * (((3 : k) / 2) • (A * B) + c4 • B) =
    ((1 : k) / 2) • (((3 : k) • (B * T) + (2 * c2) • B) * dA) +
      ((1 : k) / 4) • ((dB * B + B * dB) * B + B * B * dB) := by
  apply cancel_eight_alg (k := k)
  let u : R := algebraMap k R ((8 : k)⁻¹)
  have hu : (8 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 8, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hr : ∀ (a n : k) (m : ℕ), a * (8 : k) = (m : k) * n → n ≠ 0 →
      algebraMap k R (a / n) = (m : R) * u := fun a n m hm hn => by
    have h1 : a / n = (m : k) * (8 : k)⁻¹ := by
      field_simp [hn]; linear_combination hm
    rw [h1, map_mul, map_natCast]
  have h12 : algebraMap k R ((1 : k) / 2) = 4 * u := by
    simpa using hr 1 2 4 (by norm_num) (by norm_num)
  have h14 : algebraMap k R ((1 : k) / 4) = 2 * u := by
    simpa using hr 1 4 2 (by norm_num) (by norm_num)
  have h32 : algebraMap k R ((3 : k) / 2) = 12 * u := by
    simpa using hr 3 2 12 (by norm_num) (by norm_num)
  have h34 : algebraMap k R ((3 : k) / 4) = 6 * u := by
    simpa using hr 3 4 6 (by norm_num) (by norm_num)
  simp only [Algebra.smul_def, map_mul, map_ofNat, h12, h14, h32, h34]
  set C4 := algebraMap k R c4; set C2 := algebraMap k R c2
  linear_combination (-8 * B * dA * (3 * A ^ 2 + C2)) * hu

omit [IsAlgClosed k] in
private theorem deg4_alg_q1 {R : Type*} [CommRing R] [Algebra k R]
    (A B T dA dB dT dq1 : R) (c5 c4 c3 : k)
    (he4 : (4 : k) • dq1 + (4 : k) • (A * (((3 : k) / 2) • dB + ((5 : k) / 2 * c5) • dA)) +
      B * ((3 : k) • dA) -
      (6 : k) • (dA * (((3 : k) / 2) • B + ((5 : k) / 2 * c5) • A + algebraMap k R c3)) -
      (4 : k) • (dB * ((3 : k) • A + algebraMap k R c4)) -
      (5 : k) • (((2 : k) • (A * dA) + dT) * algebraMap k R c5) = 0) :
    (8 : k) • (dq1 - (((3 : k) / 2) • (dA * B + A * dB) + ((3 : k) / 2 * c3) • dA + c4 • dB +
      ((15 : k) / 8 * c5) • (dA * A + A * dA) + ((5 : k) / 4 * c5) • dT)) = 0 := by
  let u : R := algebraMap k R ((8 : k)⁻¹)
  have hu : (8 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 8, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hr : ∀ (a n : k) (m : ℕ), a * (8 : k) = (m : k) * n → n ≠ 0 →
      algebraMap k R (a / n) = (m : R) * u := fun a n m hm hn => by
    have h1 : a / n = (m : k) * (8 : k)⁻¹ := by
      field_simp [hn]; linear_combination hm
    rw [h1, map_mul, map_natCast]
  have h32 : algebraMap k R ((3 : k) / 2) = 12 * u := by
    simpa using hr 3 2 12 (by norm_num) (by norm_num)
  have h52 : algebraMap k R ((5 : k) / 2) = 20 * u := by
    simpa using hr 5 2 20 (by norm_num) (by norm_num)
  have h54 : algebraMap k R ((5 : k) / 4) = 10 * u := by
    simpa using hr 5 4 10 (by norm_num) (by norm_num)
  have h158 : algebraMap k R ((15 : k) / 8) = 15 * u := by
    simpa using hr 15 8 15 (by norm_num) (by norm_num)
  simp only [Algebra.smul_def, map_mul, map_ofNat, h32, h52, h54, h158] at he4 ⊢
  set C5 := algebraMap k R c5; set C4 := algebraMap k R c4; set C3 := algebraMap k R c3
  linear_combination 2 * he4 + (2 * (-10 * A * C5 * dA - 12 * A * dB + 3 * B * dA - 6 * C3 * dA - 5 * C5 * dT)) * hu

omit [IsAlgClosed k] in
private theorem deg4_alg_q0 {R : Type*} [CommRing R] [Algebra k R]
    (A B T dA dB dT dq0 : R) (c5 c4 c3 c2 : k)
    (he3 : (4 : k) • dq0 + (4 : k) • (A * ((6 : k) • (A * dA) + (2 * c4) • dA +
        ((3 : k) / 2) • dT + ((5 : k) / 4 * c5) • dB)) +
      B * (((3 : k) / 2) • dB + ((5 : k) / 2 * c5) • dA) -
      (4 : k) • (dA * ((3 : k) • (A * A) + (2 * c4) • A + ((3 : k) / 2) • T +
        ((5 : k) / 4 * c5) • B + algebraMap k R c2)) -
      (3 : k) • (dB * (((3 : k) / 2) • B + ((5 : k) / 2 * c5) • A + algebraMap k R c3)) -
      (4 : k) • (((2 : k) • (A * dA) + dT) * ((3 : k) • A + algebraMap k R c4)) = 0) :
    (8 : k) • (dq0 - (((dA * A + A * dA) * A + A * A * dA) + ((3 : k) / 2) • (dA * T + A * dT) +
      ((3 : k) / 8) • (dB * B + B * dB) + c4 • (dA * A + A * dA) + c4 • dT + c2 • dA +
      ((3 : k) / 4 * c3) • dB + ((5 : k) / 8 * c5) • (dA * B + A * dB))) = 0 := by
  let u : R := algebraMap k R ((8 : k)⁻¹)
  have hu : (8 : R) * u = 1 := by
    rw [← map_ofNat (algebraMap k R) 8, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hr : ∀ (a n : k) (m : ℕ), a * (8 : k) = (m : k) * n → n ≠ 0 →
      algebraMap k R (a / n) = (m : R) * u := fun a n m hm hn => by
    have h1 : a / n = (m : k) * (8 : k)⁻¹ := by
      field_simp [hn]; linear_combination hm
    rw [h1, map_mul, map_natCast]
  have h32 : algebraMap k R ((3 : k) / 2) = 12 * u := by
    simpa using hr 3 2 12 (by norm_num) (by norm_num)
  have h34 : algebraMap k R ((3 : k) / 4) = 6 * u := by
    simpa using hr 3 4 6 (by norm_num) (by norm_num)
  have h38 : algebraMap k R ((3 : k) / 8) = 3 * u := by
    simpa using hr 3 8 3 (by norm_num) (by norm_num)
  have h52 : algebraMap k R ((5 : k) / 2) = 20 * u := by
    simpa using hr 5 2 20 (by norm_num) (by norm_num)
  have h54 : algebraMap k R ((5 : k) / 4) = 10 * u := by
    simpa using hr 5 4 10 (by norm_num) (by norm_num)
  have h58 : algebraMap k R ((5 : k) / 8) = 5 * u := by
    simpa using hr 5 8 5 (by norm_num) (by norm_num)
  simp only [Algebra.smul_def, map_mul, map_ofNat, h32, h34, h38, h52, h54, h58] at he3 ⊢
  set C5 := algebraMap k R c5; set C4 := algebraMap k R c4; set C3 := algebraMap k R c3
  set C2 := algebraMap k R c2
  linear_combination 2 * he3 + (-6 * (4 * A * dT + C3 * dB)) * hu

private theorem deg4_solve_q5_q2 {A B T q5 q4 q3 q2 q1 q0 : L1 k}
    (h8 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 8 = 0)
    (h7 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 7 = 0)
    (h6 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 6 = 0)
    (h5 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 5 = 0) :
    ∃ c5 c4 c3 c2 : k,
      q5 = single 0 c5 ∧
      q4 = (3 : k) • A + single 0 c4 ∧
      q3 = ((3 : k) / 2) • B + ((5 : k) / 2 * c5) • A + single 0 c3 ∧
      q2 = (3 : k) • (A * A) + (2 * c4) • A + ((3 : k) / 2) • T + ((5 : k) / 4 * c5) • B + single 0 c2 := by
  have hJexp := deg4_jac_expand A B T q5 q4 q3 q2 q1 q0
  have halg : ∀ r : k, (single (0 : ℤ) r : L1 k) = algebraMap k (L1 k) r := fun _ => rfl
  have he8 : (4 : k) • dY q5 = 0 := by
    have h := congrArg (fun F => F.coeff 8) hJexp; rw [h8] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero] at h
    exact h.symm
  have hdq5 : dY q5 = 0 := L1_cancel_four he8
  obtain ⟨c5, hq5⟩ := (dY_eq_zero_iff q5).mp hdq5
  have he7 : (4 : k) • dY q4 - (12 : k) • dY A = 0 := by
    have h := congrArg (fun F => F.coeff 7) hJexp; rw [h7] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hdq4 : dY (q4 - (3 : k) • A) = 0 := by
    apply L1_cancel_four; rw [map_sub, map_smul, smul_sub, smul_smul]; norm_num; exact he7
  obtain ⟨c4, hc4⟩ := (dY_eq_zero_iff _).mp hdq4
  have hq4 : q4 = (3 : k) • A + single 0 c4 := eq_add_of_sub_eq' (by simpa [add_comm] using hc4)
  have hdq4_val : dY q4 = (3 : k) • dY A := by rw [hq4, map_add, map_smul, dY_single_zero, add_zero]
  have he6 : (4 : k) • dY q3 + (4 : k) • (A * dY q5) - (10 : k) • (dY A * q5) - (6 : k) • dY B = 0 := by
    have h := congrArg (fun F => F.coeff 6) hJexp; rw [h6] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hdq3 : dY (q3 - (((3 : k) / 2) • B + ((5 : k) / 2 * c5) • A)) = 0 := by
    apply L1_cancel_four
    rw [hdq5, hq5, mul_zero, smul_zero, add_zero] at he6
    simp only [map_sub, map_add, map_smul]
    simp only [Algebra.smul_def, halg] at he6 ⊢
    have h1 : algebraMap k (L1 k) 4 * algebraMap k (L1 k) ((3 : k) / 2) = algebraMap k (L1 k) 6 := by
      rw [← map_mul]; congr 1; norm_num
    have h2 : algebraMap k (L1 k) 4 * algebraMap k (L1 k) ((5 : k) / 2 * c5) =
        algebraMap k (L1 k) 10 * algebraMap k (L1 k) c5 := by
      rw [← map_mul, ← map_mul]; congr 1; ring
    linear_combination he6 - h1 * dY B - h2 * dY A
  obtain ⟨c3, hc3⟩ := (dY_eq_zero_iff _).mp hdq3
  have hq3 : q3 = ((3 : k) / 2) • B + ((5 : k) / 2 * c5) • A + single 0 c3 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc3)
  have he5 : (4 : k) • dY q2 + (4 : k) • (A * dY q4) + B * dY q5 - (8 : k) • (dY A * q4) -
      (5 : k) • (dY B * q5) - (6 : k) • ((2 : k) • (A * dY A) + dY T) = 0 := by
    have h := congrArg (fun F => F.coeff 5) hJexp; rw [h5] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hdq2 : dY (q2 - ((3 : k) • (A * A) + (2 * c4) • A + ((3 : k) / 2) • T + ((5 : k) / 4 * c5) • B)) = 0 := by
    apply L1_cancel_four
    rw [hdq4_val, hq4, hdq5, hq5, mul_zero, add_zero] at he5
    simp only [map_sub, map_add, map_smul, dY_mul]
    simp only [Algebra.smul_def, halg] at he5 ⊢
    have h1 : algebraMap k (L1 k) 4 * algebraMap k (L1 k) ((3 : k) / 2) = algebraMap k (L1 k) 6 := by
      rw [← map_mul]; congr 1; norm_num
    have h2 : algebraMap k (L1 k) 4 * algebraMap k (L1 k) ((5 : k) / 4 * c5) =
        algebraMap k (L1 k) 5 * algebraMap k (L1 k) c5 := by
      rw [← map_mul, ← map_mul]; congr 1; ring
    have h3a : algebraMap k (L1 k) 4 * algebraMap k (L1 k) (2 * c4) =
        algebraMap k (L1 k) 8 * algebraMap k (L1 k) c4 := by
      rw [← map_mul, ← map_mul]; congr 1; ring
    simp only [map_ofNat] at he5 h1 h2 h3a ⊢
    linear_combination he5 - h1 * dY T - h2 * dY B - h3a * dY A
  obtain ⟨c2, hc2⟩ := (dY_eq_zero_iff _).mp hdq2
  have hq2 : q2 = (3 : k) • (A * A) + (2 * c4) • A + ((3 : k) / 2) • T + ((5 : k) / 4 * c5) • B + single 0 c2 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc2)
  exact ⟨c5, c4, c3, c2, hq5, hq4, hq3, hq2⟩

private theorem deg4_solve_all {A B T q5 q4 q3 q2 q1 q0 : L1 k}
    (h8 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 8 = 0)
    (h7 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 7 = 0)
    (h6 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 6 = 0)
    (h5 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 5 = 0)
    (h4 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 4 = 0)
    (h3 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 3 = 0) :
    ∃ c5 c4 c3 c2 c1 c0 : k,
      q5 = single 0 c5 ∧
      q4 = (3 : k) • A + single 0 c4 ∧
      q3 = ((3 : k) / 2) • B + ((5 : k) / 2 * c5) • A + single 0 c3 ∧
      q2 = (3 : k) • (A * A) + (2 * c4) • A + ((3 : k) / 2) • T + ((5 : k) / 4 * c5) • B + single 0 c2 ∧
      q1 = ((3 : k) / 2) • (A * B) + ((3 : k) / 2 * c3) • A + c4 • B +
           ((15 : k) / 8 * c5) • (A * A) + ((5 : k) / 4 * c5) • T + single 0 c1 ∧
      q0 = A * A * A + ((3 : k) / 2) • (A * T) + ((3 : k) / 8) • (B * B) +
           c4 • (A * A) + c4 • T + c2 • A + ((3 : k) / 4 * c3) • B +
           ((5 : k) / 8 * c5) • (A * B) + single 0 c0 := by
  obtain ⟨c5, c4, c3, c2, hq5, hq4, hq3, hq2⟩ := deg4_solve_q5_q2 h8 h7 h6 h5
  have hJexp := deg4_jac_expand A B T q5 q4 q3 q2 q1 q0
  have halg : ∀ r : k, (single (0 : ℤ) r : L1 k) = algebraMap k (L1 k) r := fun _ => rfl
  have hdq4_val : dY q4 = (3 : k) • dY A := by rw [hq4, map_add, map_smul, dY_single_zero, add_zero]
  have hdq3_val : dY q3 = ((3 : k) / 2) • dY B + ((5 : k) / 2 * c5) • dY A := by
    rw [hq3, map_add, map_add, map_smul, map_smul, dY_single_zero, add_zero]
  have hdq2_val : dY q2 = (6 : k) • (A * dY A) + (2 * c4) • dY A + ((3 : k) / 2) • dY T + ((5 : k) / 4 * c5) • dY B := by
    rw [hq2]
    simp only [map_add, map_smul, dY_single_zero, add_zero, dY_mul]
    simp only [Algebra.smul_def, map_ofNat]
    ring
  have he4 : (4 : k) • dY q1 + (4 : k) • (A * dY q3) + B * dY q4 - (6 : k) • (dY A * q3) -
      (4 : k) • (dY B * q4) - (5 : k) • (((2 : k) • (A * dY A) + dY T) * q5) = 0 := by
    have h := congrArg (fun F => F.coeff 4) hJexp; rw [h4] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hdq1 : dY (q1 - (((3 : k) / 2) • (A * B) + ((3 : k) / 2 * c3) • A + c4 • B +
      ((15 : k) / 8 * c5) • (A * A) + ((5 : k) / 4 * c5) • T)) = 0 := by
    rw [hdq4_val, hdq3_val, hq5, hq4, hq3, halg, halg, halg] at he4
    have h8z := deg4_alg_q1 A B T (dY A) (dY B) (dY T) (dY q1) c5 c4 c3 he4
    apply L1_cancel_nat (m := 8) (by decide)
    rw [← L1_single_zero_nat 8, ← L1_smul_eq_single_mul, Nat.cast_ofNat]
    simpa only [map_sub, map_add, map_smul, dY_mul] using h8z
  obtain ⟨c1, hc1⟩ := (dY_eq_zero_iff _).mp hdq1
  have hq1 : q1 = ((3 : k) / 2) • (A * B) + ((3 : k) / 2 * c3) • A + c4 • B +
      ((15 : k) / 8 * c5) • (A * A) + ((5 : k) / 4 * c5) • T + single 0 c1 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc1)
  have he3 : (4 : k) • dY q0 + (4 : k) • (A * dY q2) + B * dY q3 - (4 : k) • (dY A * q2) -
      (3 : k) • (dY B * q3) - (4 : k) • (((2 : k) • (A * dY A) + dY T) * q4) = 0 := by
    have h := congrArg (fun F => F.coeff 3) hJexp; rw [h3] at h
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h
    exact h.symm
  have hdq0 : dY (q0 - (A * A * A + ((3 : k) / 2) • (A * T) + ((3 : k) / 8) • (B * B) +
      c4 • (A * A) + c4 • T + c2 • A + ((3 : k) / 4 * c3) • B + ((5 : k) / 8 * c5) • (A * B))) = 0 := by
    rw [hdq3_val, hdq2_val, hq4, hq3, hq2, halg, halg, halg] at he3
    have h8z := deg4_alg_q0 A B T (dY A) (dY B) (dY T) (dY q0) c5 c4 c3 c2 he3
    apply L1_cancel_nat (m := 8) (by decide)
    rw [← L1_single_zero_nat 8, ← L1_smul_eq_single_mul, Nat.cast_ofNat]
    simpa only [map_sub, map_add, map_smul, dY_mul] using h8z
  obtain ⟨c0, hc0⟩ := (dY_eq_zero_iff _).mp hdq0
  have hq0 : q0 = A * A * A + ((3 : k) / 2) • (A * T) + ((3 : k) / 8) • (B * B) +
      c4 • (A * A) + c4 • T + c2 • A + ((3 : k) / 4 * c3) • B + ((5 : k) / 8 * c5) • (A * B) + single 0 c0 :=
    eq_add_of_sub_eq' (by simpa [add_comm] using hc0)
  exact ⟨c5, c4, c3, c2, c1, c0, hq5, hq4, hq3, hq2, hq1, hq0⟩

theorem deg4_integrals {A B T q5 q4 q3 q2 q1 q0 : L1 k}
    (h8 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 8 = 0)
    (h7 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 7 = 0)
    (h6 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 6 = 0)
    (h5 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 5 = 0)
    (h4 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 4 = 0)
    (h3 : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 3 = 0) :
    ∃ c5 c4 c3 c2 c1 c0 : k,
      q5 = single 0 c5 ∧
      q4 = (3 : k) • A + single 0 c4 ∧
      q3 = ((3 : k) / 2) • B + ((5 : k) / 2 * c5) • A + single 0 c3 ∧
      q2 = (3 : k) • (A * A) + (2 * c4) • A + ((3 : k) / 2) • T + ((5 : k) / 4 * c5) • B + single 0 c2 ∧
      q1 = ((3 : k) / 2) • (A * B) + ((3 : k) / 2 * c3) • A + c4 • B +
           ((15 : k) / 8 * c5) • (A * A) + ((5 : k) / 4 * c5) • T + single 0 c1 ∧
      q0 = A * A * A + ((3 : k) / 2) • (A * T) + ((3 : k) / 8) • (B * B) +
           c4 • (A * A) + c4 • T + c2 • A + ((3 : k) / 4 * c3) • B +
           ((5 : k) / 8 * c5) • (A * B) + single 0 c0 ∧
      (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
        (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 2 =
        -dY ((3 : k) • (B * T) + (2 * c1) • A + (2 * c2) • B +
             ((3 : k) / 2 * c3) • (A * A) + (3 * c3) • T +
             ((5 : k) / 4 * c5) • (A * A * A) + ((5 : k) / 2 * c5) • (A * T) +
             ((5 : k) / 8 * c5) • (B * B)) ∧
      (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
        (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 1 =
        dY (((3 : k) / 2) • (A * B * B) - ((3 : k) / 2) • (T * T) - c1 • B - (2 * c2) • T +
            ((3 : k) / 2 * c3) • (A * B) + ((5 : k) / 8 * c5) • (A * A * B) -
            ((5 : k) / 4 * c5) • (B * T)) ∧
      (c5 = 0 → c3 = 0 → c1 = 0 →
        (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
          (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 0 =
          ((1 : k) / 2) • (((3 : k) • (B * T) + (2 * c2) • B) * dY A) +
          dY (((1 : k) / 4) • (B * B * B))) := by
  obtain ⟨c5, c4, c3, c2, c1, c0, hq5, hq4, hq3, hq2, hq1, hq0⟩ :=
    deg4_solve_all h8 h7 h6 h5 h4 h3
  have hJexp := deg4_jac_expand A B T q5 q4 q3 q2 q1 q0
  have halg : ∀ r : k, (single (0 : ℤ) r : L1 k) = algebraMap k (L1 k) r := fun _ => rfl
  have hdq2_val : dY q2 = (6 : k) • (A * dY A) + (2 * c4) • dY A + ((3 : k) / 2) • dY T + ((5 : k) / 4 * c5) • dY B := by
    rw [hq2]
    simp only [map_add, map_smul, dY_single_zero, add_zero, dY_mul]
    simp only [Algebra.smul_def, map_ofNat]
    ring
  have hdq1_val : dY q1 = ((3 : k) / 2) • (dY A * B + A * dY B) + ((3 : k) / 2 * c3) • dY A +
      c4 • dY B + ((15 : k) / 4 * c5) • (A * dY A) + ((5 : k) / 4 * c5) • dY T := by
    rw [hq1]
    simp only [map_add, map_smul, dY_single_zero, add_zero, dY_mul]
    simp only [Algebra.smul_def]
    have h2 : algebraMap k (L1 k) ((15 : k) / 8 * c5) * (dY A * A + A * dY A) =
        algebraMap k (L1 k) ((15 : k) / 4 * c5) * (A * dY A) := by
      have : dY A * A + A * dY A = algebraMap k (L1 k) 2 * (A * dY A) := by rw [map_ofNat]; ring
      rw [this, ← mul_assoc, ← map_mul]; congr 1; congr 1; ring
    rw [h2]
  have hdq0_val : dY q0 = (3 : k) • (A * A * dY A) + ((3 : k) / 2) • (dY A * T + A * dY T) +
      ((3 : k) / 4) • (B * dY B) + (2 * c4) • (A * dY A) + c4 • dY T + c2 • dY A +
      ((3 : k) / 4 * c3) • dY B + ((5 : k) / 8 * c5) • (dY A * B + A * dY B) := by
    rw [hq0]
    simp only [map_add, map_smul, dY_mul, dY_single_zero, add_zero]
    simp only [Algebra.smul_def]
    have h1 : (dY A * A + A * dY A) * A + A * A * dY A = algebraMap k (L1 k) 3 * (A * A * dY A) := by
      rw [map_ofNat]; ring
    have h2 : algebraMap k (L1 k) ((3 : k) / 8) * (dY B * B + B * dY B) =
        algebraMap k (L1 k) ((3 : k) / 4) * (B * dY B) := by
      have : dY B * B + B * dY B = algebraMap k (L1 k) 2 * (B * dY B) := by rw [map_ofNat]; ring
      rw [this, ← mul_assoc, ← map_mul]; congr 1; congr 1; norm_num
    have h3a : algebraMap k (L1 k) c4 * (dY A * A + A * dY A) =
        algebraMap k (L1 k) (2 * c4) * (A * dY A) := by
      have : dY A * A + A * dY A = algebraMap k (L1 k) 2 * (A * dY A) := by rw [map_ofNat]; ring
      rw [this, ← mul_assoc, ← map_mul]; congr 1; congr 1; ring
    rw [h1, h2, h3a]
  refine ⟨c5, c4, c3, c2, c1, c0, hq5, hq4, hq3, hq2, hq1, hq0, ?_, ?_, ?_⟩
  · have hc2_eq := congrArg (fun F => F.coeff 2) hJexp
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc2_eq
    rw [hc2_eq, hdq2_val, hdq1_val, hq3, hq2, hq1, halg, halg, halg]
    simp only [map_add, map_smul, dY_mul]
    exact deg4_alg_c2 A B T (dY A) (dY B) (dY T) c5 c4 c3 c2 c1
  · have hc1_eq := congrArg (fun F => F.coeff 1) hJexp
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc1_eq
    rw [hc1_eq, hdq1_val, hdq0_val, hq2, hq1, halg, halg]
    simp only [map_add, map_sub, map_smul, dY_mul]
    exact deg4_alg_c1 A B T (dY A) (dY B) (dY T) c5 c4 c3 c2 c1
  · intro hc5_0 hc3_0 hc1_0
    have hc0_eq := congrArg (fun F => F.coeff 0) hJexp
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at hc0_eq
    rw [hc0_eq, hdq0_val, hq1, hc5_0, hc3_0, hc1_0]
    simp only [mul_zero, zero_smul, add_zero, AddMonoidAlgebra.single_zero, map_smul, dY_mul]
    exact deg4_alg_c0 A B T (dY A) (dY B) (dY T) c4 c2

end Deg4Universal

end BlueWindowClass
