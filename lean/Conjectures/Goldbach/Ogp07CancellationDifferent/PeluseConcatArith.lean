import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseConcatCore

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse

/-!
# KKL §7 Arithmetic Domination & Multilinear Box-Norm Concatenation (`Peluse Thm 3.7`)

Completes the quantitative box-norm concatenation pipeline (`KKL §7` / `Peluse §3`):
1. Elementary linear congruence bounds (`card_Icc_mod_le`, `card_lin_sol_2_le`,
   `card_lin_sol_3_le`) and uniform 4-fold domination `fourfold_weight_dom`
   (handling both `A ≠ 0` and `A = 0` uniformly via fiberwise counting).
2. Good-tuple density (`good_tuple_fraction`) and one-variable affine concatenation
   (`affine_concat_step`) built on `PeluseConcatCore.concat_fourfold`.
3. Multilinear last-variable peeling (`derivLast`, `restrictLast`) and `r`-step
   concatenation (`multilinear_box_concat`) turning arbitrary pure multilinear
   homogeneous degree-`(d - 1)` directions into a single fixed box norm.
4. Exact shift/sign invariances of `boxPowR` converting between `unifSymm` and
   positive odd intervals `unifIcc 1 (2 * H + 1)` with zero loss.
-/

/-! ## Section 0: Weight Indicator & `boxPowR` Exact Shift/Sign Invariances -/

lemma boxPowR_equiv {a b : ℕ} (e : Fin a ≃ Fin b) (μ : Fin b → DirWeight) (f : ℤ → ℂ) :
    boxPowR (μ ∘ e) f = boxPowR μ f := by
  have hab : a = b := by simpa using Fintype.card_congr e
  subst hab
  exact boxPowR_perm e μ f

lemma DirWeight.w_eq_sum_ite (μ : DirWeight) (z : ℤ) :
    (μ.w z : ℂ) = ∑ x ∈ μ.supp, (μ.w x : ℂ) * (if x = z then 1 else 0) := by
  by_cases hz : z ∈ μ.supp
  · rw [Finset.sum_eq_single z]
    · simp
    · intro x _ hxz; simp [hxz]
    · intro h; exact absurd hz h
  · rw [μ.zero_of_not_mem z hz, Complex.ofReal_zero]
    refine (Finset.sum_eq_zero fun x hx => ?_).symm
    have hne : x ≠ z := fun h => hz (h ▸ hx)
    simp [hne]

lemma DirWeight.w_eq_re_sum_ite (μ : DirWeight) (z : ℤ) :
    μ.w z = (∑ x ∈ μ.supp, (μ.w x : ℂ) * (if x = z then 1 else 0)).re := by
  rw [← μ.w_eq_sum_ite z, Complex.ofReal_re]

lemma boxPowR_congr_fejer_w {s : ℕ} (μ ν : Fin s → DirWeight)
    (hw : ∀ i z, (μ i).fejer.w z = (ν i).fejer.w z) (f : ℤ → ℂ) :
    boxPowR μ f = boxPowR ν f := by
  unfold boxPowR
  congr 1
  rw [boxPow_eq_fejer, boxPow_eq_fejer]
  let S : Fin s → Finset ℤ := fun i => (μ i).fejer.supp ∪ (ν i).fejer.supp
  have hsub_μ : Fintype.piFinset (fun i => (μ i).fejer.supp) ⊆ Fintype.piFinset S := by
    intro d hd
    rw [Fintype.mem_piFinset] at hd ⊢
    intro i; exact Finset.mem_union_left _ (hd i)
  have hsub_ν : Fintype.piFinset (fun i => (ν i).fejer.supp) ⊆ Fintype.piFinset S := by
    intro d hd
    rw [Fintype.mem_piFinset] at hd ⊢
    intro i; exact Finset.mem_union_right _ (hd i)
  have h1 :
      ∑ d ∈ Fintype.piFinset (fun i => (μ i).fejer.supp),
        ((∏ i : Fin s, (μ i).fejer.w (d i) : ℝ) : ℂ) * ∑' x : ℤ, deltaVec d f x =
      ∑ d ∈ Fintype.piFinset S,
        ((∏ i : Fin s, (μ i).fejer.w (d i) : ℝ) : ℂ) * ∑' x : ℤ, deltaVec d f x := by
    refine Finset.sum_subset hsub_μ fun d _ hd => ?_
    have hex : ∃ i : Fin s, d i ∉ (μ i).fejer.supp := by
      by_contra hall; push Not at hall
      exact hd (Fintype.mem_piFinset.mpr hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hprod0 : (∏ i : Fin s, (μ i).fejer.w (d i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) ((μ i₀).fejer.zero_of_not_mem _ hi₀)
    rw [hprod0, Complex.ofReal_zero, zero_mul]
  have h2 :
      ∑ d ∈ Fintype.piFinset (fun i => (ν i).fejer.supp),
        ((∏ i : Fin s, (ν i).fejer.w (d i) : ℝ) : ℂ) * ∑' x : ℤ, deltaVec d f x =
      ∑ d ∈ Fintype.piFinset S,
        ((∏ i : Fin s, (ν i).fejer.w (d i) : ℝ) : ℂ) * ∑' x : ℤ, deltaVec d f x := by
    refine Finset.sum_subset hsub_ν fun d _ hd => ?_
    have hex : ∃ i : Fin s, d i ∉ (ν i).fejer.supp := by
      by_contra hall; push Not at hall
      exact hd (Fintype.mem_piFinset.mpr hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hprod0 : (∏ i : Fin s, (ν i).fejer.w (d i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) ((ν i₀).fejer.zero_of_not_mem _ hi₀)
    rw [hprod0, Complex.ofReal_zero, zero_mul]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 2
  exact Finset.prod_congr rfl fun i _ => hw i (d i)

lemma DirWeight.fejer_scale_unifIcc_odd_w (H : ℕ) (q z : ℤ) :
    ((DirWeight.unifIcc 1 ((2 * H + 1 : ℕ) : ℤ) (by omega)).scale q).fejer.w z =
    ((DirWeight.unifSymm H).scale q).fejer.w z := by
  apply Complex.ofReal_injective
  rw [DirWeight.w_eq_sum_ite, DirWeight.w_eq_sum_ite]
  unfold DirWeight.fejer DirWeight.scale
  rw [DirWeight.sum_sub, DirWeight.sum_sub]
  have hL : ∀ μ : DirWeight,
      ∑ x ∈ (μ.map (fun t => q * t)).supp, ∑ y ∈ (μ.map (fun t => q * t)).supp,
        ((μ.map (fun t => q * t)).w x : ℂ) * ((μ.map (fun t => q * t)).w y : ℂ) *
          (if x - y = z then (1 : ℂ) else 0) =
      ∑ a ∈ μ.supp, ∑ b ∈ μ.supp,
        (μ.w a : ℂ) * (μ.w b : ℂ) * (if q * a - q * b = z then (1 : ℂ) else 0) := by
    intro μ
    have step1 : ∀ x : ℤ,
        ∑ y ∈ (μ.map (fun t => q * t)).supp,
          ((μ.map (fun t => q * t)).w x : ℂ) * ((μ.map (fun t => q * t)).w y : ℂ) *
            (if x - y = z then (1 : ℂ) else 0) =
        ((μ.map (fun t => q * t)).w x : ℂ) *
          ∑ b ∈ μ.supp, (μ.w b : ℂ) * (if x - q * b = z then (1 : ℂ) else 0) := fun x => by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      exact μ.sum_map (fun t => q * t) (fun y => if x - y = z then (1 : ℂ) else 0)
    simp_rw [step1]
    rw [μ.sum_map (fun t => q * t) (fun x => ∑ b ∈ μ.supp, (μ.w b : ℂ) * (if x - q * b = z then (1 : ℂ) else 0))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hL, hL]
  unfold DirWeight.unifSymm DirWeight.unifIcc DirWeight.unif
  dsimp only
  have hcard1 : (Finset.Icc (1 : ℤ) ((2 * H + 1 : ℕ) : ℤ)).card = 2 * H + 1 := by
    rw [Int.card_Icc]; omega
  have hcard2 : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
    rw [Int.card_Icc]; omega
  refine Finset.sum_bij (fun a _ => a - ((H : ℤ) + 1)) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
  · intro a₁ _ a₂ _ h; omega
  · intro b hb; rw [Finset.mem_Icc] at hb
    exact ⟨b + ((H : ℤ) + 1), Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro a ha
    refine Finset.sum_bij (fun b _ => b - ((H : ℤ) + 1)) ?_ ?_ ?_ ?_
    · intro b hb; rw [Finset.mem_Icc] at hb ⊢; omega
    · intro b₁ _ b₂ _ h; omega
    · intro c hc; rw [Finset.mem_Icc] at hc
      exact ⟨c + ((H : ℤ) + 1), Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro b hb
      have ha' : a - ((H : ℤ) + 1) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
        rw [Finset.mem_Icc] at ha ⊢; omega
      have hb' : b - ((H : ℤ) + 1) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
        rw [Finset.mem_Icc] at hb ⊢; omega
      have hdiff : q * a - q * b = q * (a - ((H : ℤ) + 1)) - q * (b - ((H : ℤ) + 1)) := by ring
      simp only [eq_true ha, eq_true hb, eq_true ha', eq_true hb', ↓reduceIte, hcard1, hcard2, hdiff]

lemma DirWeight.fejer_scale_unifSymm_neg_w (H : ℕ) (q z : ℤ) :
    ((DirWeight.unifSymm H).scale (-q)).fejer.w z =
    ((DirWeight.unifSymm H).scale q).fejer.w z := by
  apply Complex.ofReal_injective
  rw [DirWeight.w_eq_sum_ite, DirWeight.w_eq_sum_ite]
  unfold DirWeight.fejer DirWeight.scale
  rw [DirWeight.sum_sub, DirWeight.sum_sub]
  have hL : ∀ (c : ℤ) (μ : DirWeight),
      ∑ x ∈ (μ.map (fun t => c * t)).supp, ∑ y ∈ (μ.map (fun t => c * t)).supp,
        ((μ.map (fun t => c * t)).w x : ℂ) * ((μ.map (fun t => c * t)).w y : ℂ) *
          (if x - y = z then (1 : ℂ) else 0) =
      ∑ a ∈ μ.supp, ∑ b ∈ μ.supp,
        (μ.w a : ℂ) * (μ.w b : ℂ) * (if c * a - c * b = z then (1 : ℂ) else 0) := by
    intro c μ
    have step1 : ∀ x : ℤ,
        ∑ y ∈ (μ.map (fun t => c * t)).supp,
          ((μ.map (fun t => c * t)).w x : ℂ) * ((μ.map (fun t => c * t)).w y : ℂ) *
            (if x - y = z then (1 : ℂ) else 0) =
        ((μ.map (fun t => c * t)).w x : ℂ) *
          ∑ b ∈ μ.supp, (μ.w b : ℂ) * (if x - c * b = z then (1 : ℂ) else 0) := fun x => by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      exact μ.sum_map (fun t => c * t) (fun y => if x - y = z then (1 : ℂ) else 0)
    simp_rw [step1]
    rw [μ.sum_map (fun t => c * t) (fun x => ∑ b ∈ μ.supp, (μ.w b : ℂ) * (if x - c * b = z then (1 : ℂ) else 0))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hL, hL]
  unfold DirWeight.unifSymm DirWeight.unifIcc DirWeight.unif
  dsimp only
  refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
  · intro a₁ _ a₂ _ h; omega
  · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨-b, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro a ha
    refine Finset.sum_bij (fun b _ => -b) ?_ ?_ ?_ ?_
    · intro b hb; rw [Finset.mem_Icc] at hb ⊢; omega
    · intro b₁ _ b₂ _ h; omega
    · intro c hc; rw [Finset.mem_Icc] at hc; exact ⟨-c, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro b hb
      have ha' : -a ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by rw [Finset.mem_Icc] at ha ⊢; omega
      have hb' : -b ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by rw [Finset.mem_Icc] at hb ⊢; omega
      have hdiff : -q * a - -q * b = q * -a - q * -b := by ring
      simp only [eq_true ha, eq_true hb, eq_true ha', eq_true hb', ↓reduceIte, hdiff]

lemma boxPowR_unifIcc_odd_eq_unifSymm {s : ℕ} (H : ℕ) (q : Fin s → ℤ) (f : ℤ → ℂ) :
    boxPowR (fun i => (DirWeight.unifIcc 1 ((2 * H + 1 : ℕ) : ℤ) (by omega)).scale (q i)) f =
    boxPowR (fun i => (DirWeight.unifSymm H).scale (q i)) f :=
  boxPowR_congr_fejer_w _ _ (fun i z => DirWeight.fejer_scale_unifIcc_odd_w H (q i) z) f

lemma boxPowR_unifSymm_eq_unifIcc_natAbs {s : ℕ} (H : ℕ) (q : Fin s → ℤ) (f : ℤ → ℂ) :
    boxPowR (fun i => (DirWeight.unifSymm H).scale (q i)) f =
    boxPowR (fun i => (DirWeight.unifIcc 1 ((2 * H + 1 : ℕ) : ℤ) (by omega)).scale ((q i).natAbs : ℤ)) f := by
  refine boxPowR_congr_fejer_w _ _ (fun i z => ?_) f
  rw [DirWeight.fejer_scale_unifIcc_odd_w]
  by_cases hq : 0 ≤ q i
  · have hnat : ((q i).natAbs : ℤ) = q i := Int.natAbs_of_nonneg hq
    rw [hnat]
  · have hnat : ((q i).natAbs : ℤ) = -(q i) := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [hnat, DirWeight.fejer_scale_unifSymm_neg_w]

/-! ## Section 1: KKL §7 Elementary Congruence Bounds & 4-Fold Domination -/

lemma card_Icc_mod_le (a b r : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.Icc a b).filter (fun x : ℤ => (m : ℤ) ∣ (x - r))).card ≤
      (b - a).toNat / m + 1 := by
  set S := (Finset.Icc a b).filter (fun x : ℤ => (m : ℤ) ∣ (x - r))
  by_cases hne : S.Nonempty
  · let x₀ := S.min' hne
    have hx₀_mem : x₀ ∈ S := Finset.min'_mem S hne
    have hx₀_filt := Finset.mem_filter.mp hx₀_mem
    have hx₀_Icc := Finset.mem_Icc.mp hx₀_filt.1
    let φ : ℤ → ℕ := fun x => (x - x₀).toNat / m
    have hmap : ∀ x ∈ S, φ x ∈ Finset.range ((b - a).toNat / m + 1) := by
      intro x hx
      have hx_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hge : x₀ ≤ x := Finset.min'_le S x hx
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.div_le_div_right (by omega)
    have hinj : Set.InjOn φ (S : Set ℤ) := by
      intro x hx y hy hxy
      have hxf := Finset.mem_filter.mp hx
      have hyf := Finset.mem_filter.mp hy
      have hx_ge : x₀ ≤ x := Finset.min'_le S x hx
      have hy_ge : x₀ ≤ y := Finset.min'_le S y hy
      have hdx : (m : ℤ) ∣ (x - x₀) := by
        have hsub : x - x₀ = (x - r) - (x₀ - r) := by ring
        rw [hsub]; exact dvd_sub hxf.2 hx₀_filt.2
      have hdy : (m : ℤ) ∣ (y - x₀) := by
        have hsub : y - x₀ = (y - r) - (x₀ - r) := by ring
        rw [hsub]; exact dvd_sub hyf.2 hx₀_filt.2
      have hdx_nat : m ∣ (x - x₀).toNat := by
        rcases hdx with ⟨k, hk⟩
        refine ⟨k.toNat, ?_⟩
        have hk0 : 0 ≤ k := by nlinarith
        have hcast : ((x - x₀).toNat : ℤ) = ((m * k.toNat : ℕ) : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hk0]; exact hk
        exact_mod_cast hcast
      have hdy_nat : m ∣ (y - x₀).toNat := by
        rcases hdy with ⟨k, hk⟩
        refine ⟨k.toNat, ?_⟩
        have hk0 : 0 ≤ k := by nlinarith
        have hcast : ((y - x₀).toNat : ℤ) = ((m * k.toNat : ℕ) : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hk0]; exact hk
        exact_mod_cast hcast
      have hmul : (x - x₀).toNat = (y - x₀).toNat := by
        calc (x - x₀).toNat = m * ((x - x₀).toNat / m) := (Nat.mul_div_cancel' hdx_nat).symm
          _ = m * ((y - x₀).toNat / m) := congrArg (m * ·) hxy
          _ = (y - x₀).toNat := Nat.mul_div_cancel' hdy_nat
      omega
    have hcard := Finset.card_le_card_of_injOn φ hmap hinj
    simpa only [Finset.card_range] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

lemma card_lin_sol_2_le (L : ℕ) {d₁ d₂ : ℤ} (hd₁ : d₁ ≠ 0) (v : ℤ) :
    (((Finset.Icc (-(L : ℤ)) L) ×ˢ (Finset.Icc (-(L : ℤ)) L)).filter
      (fun p : ℤ × ℤ => d₁ * p.1 - d₂ * p.2 = v)).card ≤
      (2 * L) / (d₁.natAbs / Int.gcd d₁ d₂) + 1 := by
  set I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  set S := (I ×ˢ I).filter (fun p : ℤ × ℤ => d₁ * p.1 - d₂ * p.2 = v)
  set g₁₂ := Int.gcd d₁ d₂
  have hd₁_pos : 0 < d₁.natAbs := Int.natAbs_pos.mpr hd₁
  have hg₁₂_pos : 0 < g₁₂ := Nat.gcd_pos_of_pos_left d₂.natAbs hd₁_pos
  have hg₁₂_dvd1 : g₁₂ ∣ d₁.natAbs := Nat.gcd_dvd_left d₁.natAbs d₂.natAbs
  have hm_pos : 1 ≤ d₁.natAbs / g₁₂ :=
    Nat.div_pos (Nat.le_of_dvd hd₁_pos hg₁₂_dvd1) hg₁₂_pos
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hp₀_eq : d₁ * p₀.1 - d₂ * p₀.2 = v := (Finset.mem_filter.mp hp₀).2
    let T := I.filter (fun y : ℤ => ((d₁.natAbs / g₁₂ : ℕ) : ℤ) ∣ (y - p₀.2))
    have hmap : ∀ p ∈ S, p.2 ∈ T := by
      intro p hp
      have hpf := Finset.mem_filter.mp hp
      have hpI := Finset.mem_product.mp hpf.1
      refine Finset.mem_filter.mpr ⟨hpI.2, ?_⟩
      have heq : d₁ * (p.1 - p₀.1) = d₂ * (p.2 - p₀.2) := by linarith [hpf.2, hp₀_eq]
      have hdvd_nat : d₁.natAbs ∣ d₂.natAbs * (p.2 - p₀.2).natAbs := by
        refine ⟨(p.1 - p₀.1).natAbs, ?_⟩
        have hna := congrArg Int.natAbs heq
        simp only [Int.natAbs_mul] at hna
        exact hna.symm
      have hdiv_dvd : (d₁.natAbs / g₁₂) ∣ (d₂.natAbs / g₁₂) * (p.2 - p₀.2).natAbs := by
        have hg₁₂_dvd2 : g₁₂ ∣ d₂.natAbs := Nat.gcd_dvd_right d₁.natAbs d₂.natAbs
        have h1 : g₁₂ * (d₁.natAbs / g₁₂) ∣ g₁₂ * ((d₂.natAbs / g₁₂) * (p.2 - p₀.2).natAbs) := by
          rw [Nat.mul_div_cancel' hg₁₂_dvd1, ← mul_assoc, Nat.mul_div_cancel' hg₁₂_dvd2]
          exact hdvd_nat
        exact (Nat.mul_dvd_mul_iff_left hg₁₂_pos).mp h1
      have hcop : Nat.Coprime (d₁.natAbs / g₁₂) (d₂.natAbs / g₁₂) :=
        Nat.coprime_div_gcd_div_gcd hg₁₂_pos
      have hdvd_y : (d₁.natAbs / g₁₂) ∣ (p.2 - p₀.2).natAbs :=
        hcop.dvd_of_dvd_mul_left hdiv_dvd
      exact Int.natCast_dvd.mpr hdvd_y
    have hinj : Set.InjOn Prod.snd (S : Set (ℤ × ℤ)) := by
      intro p hp q hq h2
      have hpeq := (Finset.mem_filter.mp hp).2
      have hqeq := (Finset.mem_filter.mp hq).2
      have h1 : d₁ * (p.1 - q.1) = 0 := by
        calc d₁ * (p.1 - q.1) = (d₁ * p.1 - d₂ * p.2) - (d₁ * q.1 - d₂ * q.2) := by rw [h2]; ring
          _ = v - v := by rw [hpeq, hqeq]
          _ = 0 := sub_self v
      have hpq1 : p.1 = q.1 := by
        rcases mul_eq_zero.mp h1 with h0 | h0
        · exact absurd h0 hd₁
        · omega
      exact Prod.ext hpq1 h2
    have hcard := Finset.card_le_card_of_injOn Prod.snd hmap hinj
    have hT := card_Icc_mod_le (-(L : ℤ)) (L : ℤ) p₀.2 hm_pos
    have h2L : ((L : ℤ) - (-(L : ℤ))).toNat = 2 * L := by omega
    rw [h2L] at hT
    exact hcard.trans hT
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

lemma card_lin_sol_3_le {L : ℕ} (hL : 1 ≤ L) {d₁ d₂ d₃ : ℤ}
    (hd₁ : d₁ ≠ 0) (hd₁L : d₁.natAbs ≤ L) (u : ℤ) :
    (((Finset.Icc (-(L : ℤ)) L) ×ˢ (Finset.Icc (-(L : ℤ)) L) ×ˢ (Finset.Icc (-(L : ℤ)) L)).filter
      (fun p : ℤ × ℤ × ℤ => d₁ * p.1 - d₂ * p.2.1 - d₃ * p.2.2 = u)).card ≤
      (9 * (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) * (L : ℝ) ^ 2) / (d₁.natAbs : ℝ) := by
  set I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  set S := (I ×ˢ I ×ˢ I).filter (fun p : ℤ × ℤ × ℤ => d₁ * p.1 - d₂ * p.2.1 - d₃ * p.2.2 = u)
  set g₁₂ := Int.gcd d₁ d₂
  set g := Nat.gcd g₁₂ d₃.natAbs
  have hd₁_pos : 0 < d₁.natAbs := Int.natAbs_pos.mpr hd₁
  have hg₁₂_pos : 0 < g₁₂ := Nat.gcd_pos_of_pos_left d₂.natAbs hd₁_pos
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₃.natAbs hg₁₂_pos
  have hg₁₂_dvd1 : g₁₂ ∣ d₁.natAbs := Nat.gcd_dvd_left d₁.natAbs d₂.natAbs
  have hg_dvd12 : g ∣ g₁₂ := Nat.gcd_dvd_left g₁₂ d₃.natAbs
  have hg₁₂_le : g₁₂ ≤ d₁.natAbs := Nat.le_of_dvd hd₁_pos hg₁₂_dvd1
  have hg_le : g ≤ g₁₂ := Nat.le_of_dvd hg₁₂_pos hg_dvd12
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hp₀_eq : d₁ * p₀.1 - d₂ * p₀.2.1 - d₃ * p₀.2.2 = u := (Finset.mem_filter.mp hp₀).2
    let m₃_step := g₁₂ / g
    have hm₃_pos : 1 ≤ m₃_step := Nat.div_pos hg_le hg_pos
    have hm₃_leL : m₃_step ≤ L := (Nat.div_le_self g₁₂ g).trans (hg₁₂_le.trans hd₁L)
    let T₃ := I.filter (fun m₃ : ℤ => (m₃_step : ℤ) ∣ (m₃ - p₀.2.2))
    let B₂ : ℕ := (2 * L) / (d₁.natAbs / g₁₂) + 1
    -- Decompose `S.card` by fiber over `m₃ = p.2.2 ∈ T₃`
    have hcard_nat : S.card ≤ T₃.card * B₂ := by
      have hmaps : ∀ p ∈ S, p.2.2 ∈ T₃ := by
        intro p hp
        have hpf := Finset.mem_filter.mp hp
        have hpI := Finset.mem_product.mp hpf.1
        have hpI2 := Finset.mem_product.mp hpI.2
        refine Finset.mem_filter.mpr ⟨hpI2.2, ?_⟩
        have hdiff : d₁ * (p.1 - p₀.1) - d₂ * (p.2.1 - p₀.2.1) = d₃ * (p.2.2 - p₀.2.2) := by
          linarith [hpf.2, hp₀_eq]
        have hg₁₂_dvd_lhs : (g₁₂ : ℤ) ∣ d₁ * (p.1 - p₀.1) - d₂ * (p.2.1 - p₀.2.1) :=
          dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hg₁₂_dvd1) _)
            (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right d₁.natAbs d₂.natAbs)) _)
        have hg₁₂_dvd_rhs : (g₁₂ : ℤ) ∣ d₃ * (p.2.2 - p₀.2.2) := hdiff ▸ hg₁₂_dvd_lhs
        have hg₁₂_nat : g₁₂ ∣ d₃.natAbs * (p.2.2 - p₀.2.2).natAbs := by
          have := Int.natCast_dvd.mp hg₁₂_dvd_rhs
          rwa [Int.natAbs_mul] at this
        have hdiv_dvd : m₃_step ∣ (d₃.natAbs / g) * (p.2.2 - p₀.2.2).natAbs := by
          have h1 : g * m₃_step ∣ g * ((d₃.natAbs / g) * (p.2.2 - p₀.2.2).natAbs) := by
            rw [Nat.mul_div_cancel' hg_dvd12, ← mul_assoc,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right g₁₂ d₃.natAbs)]
            exact hg₁₂_nat
          exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
        have hcop : Nat.Coprime m₃_step (d₃.natAbs / g) :=
          Nat.coprime_div_gcd_div_gcd hg_pos
        exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left hdiv_dvd)
      have hfib : ∀ m₃ ∈ T₃, (S.filter (fun p => p.2.2 = m₃)).card ≤ B₂ := by
        intro m₃ _
        let F₂ := (I ×ˢ I).filter (fun q : ℤ × ℤ => d₁ * q.1 - d₂ * q.2 = u + d₃ * m₃)
        have hle : (S.filter (fun p => p.2.2 = m₃)).card ≤ F₂.card := by
          refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1)) ?_ ?_
          · intro p hp
            have h1 := Finset.mem_filter.mp hp
            have h2 := Finset.mem_filter.mp h1.1
            have hpI := Finset.mem_product.mp h2.1
            have hpI2 := Finset.mem_product.mp hpI.2
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpI.1, hpI2.1⟩, ?_⟩
            dsimp only
            rw [← h1.2]; linarith [h2.2]
          · intro p hp q hq heq
            have hp3 := (Finset.mem_filter.mp hp).2
            have hq3 := (Finset.mem_filter.mp hq).2
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            exact Prod.ext h1 (Prod.ext h2 (hp3.trans hq3.symm))
        exact hle.trans (card_lin_sol_2_le L hd₁ (u + d₃ * m₃))
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
      calc ∑ m₃ ∈ T₃, ∑ _p ∈ S.filter (fun p => p.2.2 = m₃), 1
          = ∑ m₃ ∈ T₃, (S.filter (fun p => p.2.2 = m₃)).card :=
            Finset.sum_congr rfl fun m₃ _ => by simp
        _ ≤ ∑ _m₃ ∈ T₃, B₂ := Finset.sum_le_sum hfib
        _ = T₃.card * B₂ := by simp
    -- Bound `T₃.card` and `B₂` in `ℝ`, cancelling `g₁₂` cleanly!
    have hT₃_nat : T₃.card ≤ (2 * L) / m₃_step + 1 := by
      have h := card_Icc_mod_le (-(L : ℤ)) (L : ℤ) p₀.2.2 hm₃_pos
      have h2L : ((L : ℤ) - (-(L : ℤ))).toNat = 2 * L := by omega
      rwa [h2L] at h
    have hstep_bound : ∀ {m : ℕ}, 1 ≤ m → m ≤ L →
        (((2 * L) / m + 1 : ℕ) : ℝ) ≤ 3 * (L : ℝ) / (m : ℝ) := by
      intro m hm1 hmL
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : (((2 * L) / m : ℕ) : ℝ) ≤ (2 * L : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmpos]
        exact_mod_cast Nat.div_mul_le_self (2 * L) m
      have h1le : (1 : ℝ) ≤ (L : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmpos, one_mul]; exact_mod_cast hmL
      have hsum3 : (2 * (L : ℝ)) / (m : ℝ) + (L : ℝ) / (m : ℝ) = 3 * (L : ℝ) / (m : ℝ) := by ring
      push_cast
      linarith
    have hT₃_real : (T₃.card : ℝ) ≤ 3 * (L : ℝ) / (m₃_step : ℝ) :=
      (Nat.cast_le.mpr hT₃_nat).trans (hstep_bound hm₃_pos hm₃_leL)
    have hm₂_pos : 1 ≤ d₁.natAbs / g₁₂ := Nat.div_pos hg₁₂_le hg₁₂_pos
    have hm₂_leL : d₁.natAbs / g₁₂ ≤ L := (Nat.div_le_self d₁.natAbs g₁₂).trans hd₁L
    have hB₂_real : (B₂ : ℝ) ≤ 3 * (L : ℝ) / ((d₁.natAbs / g₁₂ : ℕ) : ℝ) :=
      hstep_bound hm₂_pos hm₂_leL
    have hm₃_cast : (m₃_step : ℝ) = (g₁₂ : ℝ) / (g : ℝ) := by
      dsimp only [m₃_step]
      exact Nat.cast_div hg_dvd12 (Nat.cast_ne_zero.mpr (by omega))
    have hm₂_cast : ((d₁.natAbs / g₁₂ : ℕ) : ℝ) = (d₁.natAbs : ℝ) / (g₁₂ : ℝ) :=
      Nat.cast_div hg₁₂_dvd1 (Nat.cast_ne_zero.mpr (by omega))
    have hprod_le : (S.card : ℝ) ≤ (3 * (L : ℝ) / (m₃_step : ℝ)) * (3 * (L : ℝ) / ((d₁.natAbs / g₁₂ : ℕ) : ℝ)) := by
      calc (S.card : ℝ) ≤ (T₃.card : ℝ) * (B₂ : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ _ := mul_le_mul hT₃_real hB₂_real (Nat.cast_nonneg _) (by positivity)
    refine hprod_le.trans (le_of_eq ?_)
    rw [hm₃_cast, hm₂_cast]
    have hg12_ne : (g₁₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1_ne : (d₁.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **KKL §7 4-Fold Domination (`fourfold_weight_dom`)**:
    For ANY `A, B ∈ ℤ` (works uniformly for BOTH `A ≠ 0` and `A = 0`!), `1 ≤ H`, `2 * H ≤ L`,
    `x₀, x₁, x₂, x₃ ∈ [-H, H]` with `d_i = x_{i-1} - x₃ ≠ 0`, `H ≤ K_d * |d₁|`, and
    `gcd(d₁, d₂, d₃) ≤ K_g`, the 4-fold difference of `(unifSymm L).scale (A * x_i + B)` is
    pointwise dominated by `80 * K_d * K_g` times
    `((unifSymm (6 * H * L)).scale A).add ((unifSymm (4 * L)).scale (A * x₃ + B))`! -/
lemma fourfold_weight_dom {H L K_d K_g : ℕ} (hH : 1 ≤ H) (hHL : 2 * H ≤ L)
    (hKd : 1 ≤ K_d) (_hKg : 1 ≤ K_g)
    (A B x₀ x₁ x₂ x₃ : ℤ)
    (hx₀ : x₀ ∈ Finset.Icc (-(H : ℤ)) H) (hx₁ : x₁ ∈ Finset.Icc (-(H : ℤ)) H)
    (hx₂ : x₂ ∈ Finset.Icc (-(H : ℤ)) H) (hx₃ : x₃ ∈ Finset.Icc (-(H : ℤ)) H)
    (hd₁ : x₀ - x₃ ≠ 0) (hKd_b : H ≤ K_d * (x₀ - x₃).natAbs)
    (hKg_b : Nat.gcd (Int.gcd (x₀ - x₃) (x₁ - x₃)) (x₂ - x₃).natAbs ≤ K_g) :
    let μ := fun x => (DirWeight.unifSymm L).scale (A * x + B)
    let μ₄ := ((μ x₀).sub (μ x₁)).sub ((μ x₂).sub (μ x₃))
    let α := (DirWeight.unifSymm (6 * H * L)).scale A
    let β := (DirWeight.unifSymm (4 * L)).scale (A * x₃ + B)
    ∀ z : ℤ, μ₄.w z ≤ (80 * (K_d : ℝ) * (K_g : ℝ)) * (α.add β).w z := by
  intro μ μ₄ α β z
  set I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  set I_u := Finset.Icc (-((6 * H * L : ℕ) : ℤ)) ((6 * H * L : ℕ) : ℤ)
  set I_m := Finset.Icc (-((4 * L : ℕ) : ℤ)) ((4 * L : ℕ) : ℤ)
  set d₁ := x₀ - x₃
  set d₂ := x₁ - x₃
  set d₃ := x₂ - x₃
  have hI_card : I.card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  have hIu_card : I_u.card = 12 * H * L + 1 := by
    rw [Int.card_Icc]
    have h : ((6 * H * L : ℕ) : ℤ) + 1 - -((6 * H * L : ℕ) : ℤ) = ((12 * H * L + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h]; exact Int.toNat_natCast _
  have hIm_card : I_m.card = 8 * L + 1 := by rw [Int.card_Icc]; omega
  -- Exact count representation of `μ₄.w z`
  let F_lhs := (I ×ˢ I ×ˢ I ×ˢ I).filter (fun p : ℤ × ℤ × ℤ × ℤ =>
    (A * x₀ + B) * p.1 - (A * x₁ + B) * p.2.1 - ((A * x₂ + B) * p.2.2.1 - (A * x₃ + B) * p.2.2.2) = z)
  have hμ₄_eq : μ₄.w z = (((2 * L + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (F_lhs.card : ℝ) := by
    apply Complex.ofReal_injective
    rw [DirWeight.w_eq_sum_ite]
    -- Expand `μ₄ = ((μ x₀).sub (μ x₁)).sub ((μ x₂).sub (μ x₃))` via `sum_sub` + `sum_map`!
    have hsub_map : ∀ (c₁ c₂ : ℤ) (g : ℤ → ℂ),
        ∑ w ∈ (((DirWeight.unifSymm L).scale c₁).sub ((DirWeight.unifSymm L).scale c₂)).supp,
          ((((DirWeight.unifSymm L).scale c₁).sub ((DirWeight.unifSymm L).scale c₂)).w w : ℂ) * g w =
        ∑ a ∈ I, ∑ b ∈ I,
          ((((2 * L + 1 : ℕ) : ℝ) : ℂ) ^ 2)⁻¹ * g (c₁ * a - c₂ * b) := by
      intro c₁ c₂ g
      rw [DirWeight.sum_sub]
      have step_b : ∀ x : ℤ,
          ∑ y ∈ ((DirWeight.unifSymm L).scale c₂).supp,
            (((DirWeight.unifSymm L).scale c₁).w x : ℂ) * (((DirWeight.unifSymm L).scale c₂).w y : ℂ) * g (x - y) =
          (((DirWeight.unifSymm L).scale c₁).w x : ℂ) *
            ∑ b ∈ (DirWeight.unifSymm L).supp, ((DirWeight.unifSymm L).w b : ℂ) * g (x - c₂ * b) := fun x => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        exact (DirWeight.unifSymm L).sum_map (fun t => c₂ * t) (fun y => g (x - y))
      simp_rw [step_b]
      unfold DirWeight.scale
      rw [(DirWeight.unifSymm L).sum_map (fun t => c₁ * t)
        (fun x => ∑ b ∈ (DirWeight.unifSymm L).supp, ((DirWeight.unifSymm L).w b : ℂ) * g (x - c₂ * b))]
      change ∑ a ∈ I, ((DirWeight.unifSymm L).w a : ℂ) *
          ∑ b ∈ I, ((DirWeight.unifSymm L).w b : ℂ) * g (c₁ * a - c₂ * b) = _
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hw : ∀ t ∈ I, ((DirWeight.unifSymm L).w t : ℂ) = (((2 * L + 1 : ℕ) : ℝ) : ℂ)⁻¹ := fun t ht => by
        unfold DirWeight.unifSymm DirWeight.unifIcc DirWeight.unif
        have ht' : t ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := ht
        simp only [eq_true ht', ↓reduceIte]
        rw [show (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 from hI_card]
        simp [one_div]
      rw [hw a ha, hw b hb, ← mul_assoc, ← mul_inv, ← sq]
    have hμ4_c :
        ∑ w ∈ μ₄.supp, (μ₄.w w : ℂ) * (if w = z then (1 : ℂ) else 0) =
        ∑ m₀ ∈ I, ∑ m₁ ∈ I, ∑ m₂ ∈ I, ∑ m₃ ∈ I,
          ((((2 * L + 1 : ℕ) : ℝ) : ℂ) ^ 4)⁻¹ *
            (if (A * x₀ + B) * m₀ - (A * x₁ + B) * m₁ - ((A * x₂ + B) * m₂ - (A * x₃ + B) * m₃) = z
              then (1 : ℂ) else 0) := by
      dsimp only [μ₄, μ]
      rw [DirWeight.sum_sub]
      have step_r : ∀ u₁ : ℤ,
          ∑ u₂ ∈ (((DirWeight.unifSymm L).scale (A * x₂ + B)).sub ((DirWeight.unifSymm L).scale (A * x₃ + B))).supp,
            ((((DirWeight.unifSymm L).scale (A * x₀ + B)).sub ((DirWeight.unifSymm L).scale (A * x₁ + B))).w u₁ : ℂ) *
            ((((DirWeight.unifSymm L).scale (A * x₂ + B)).sub ((DirWeight.unifSymm L).scale (A * x₃ + B))).w u₂ : ℂ) *
            (if u₁ - u₂ = z then (1 : ℂ) else 0) =
          ((((DirWeight.unifSymm L).scale (A * x₀ + B)).sub ((DirWeight.unifSymm L).scale (A * x₁ + B))).w u₁ : ℂ) *
            ∑ m₂ ∈ I, ∑ m₃ ∈ I, ((((2 * L + 1 : ℕ) : ℝ) : ℂ) ^ 2)⁻¹ *
              (if u₁ - ((A * x₂ + B) * m₂ - (A * x₃ + B) * m₃) = z then (1 : ℂ) else 0) := fun u₁ => by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        exact hsub_map (A * x₂ + B) (A * x₃ + B) (fun u₂ => if u₁ - u₂ = z then (1 : ℂ) else 0)
      simp_rw [step_r]
      rw [hsub_map (A * x₀ + B) (A * x₁ + B)]
      refine Finset.sum_congr rfl fun m₀ _ => Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₃ _ => ?_
      have h4 : ((((2 * L + 1 : ℕ) : ℝ) : ℂ) ^ 2)⁻¹ * ((((2 * L + 1 : ℕ) : ℝ) : ℂ) ^ 2)⁻¹ =
          ((((2 * L + 1 : ℕ) : ℝ) : ℂ) ^ 4)⁻¹ := by
        rw [← mul_inv, ← pow_add]
      rw [← mul_assoc, h4]
    rw [hμ4_c]
    simp_rw [← Finset.mul_sum, ← Finset.sum_product']
    rw [Finset.sum_boole]
    push_cast; rfl
  -- Exact count representation of `(α.add β).w z`
  let F_rhs := (I_u ×ˢ I_m).filter (fun q : ℤ × ℤ => A * q.1 + (A * x₃ + B) * q.2 = z)
  have hαβ_eq : (α.add β).w z =
      ((((12 * H * L + 1 : ℕ) : ℝ) * ((8 * L + 1 : ℕ) : ℝ))⁻¹) * (F_rhs.card : ℝ) := by
    apply Complex.ofReal_injective
    rw [DirWeight.w_eq_sum_ite]
    dsimp only [α, β]
    rw [DirWeight.sum_add]
    have step_m : ∀ u' : ℤ,
        ∑ v' ∈ ((DirWeight.unifSymm (4 * L)).scale (A * x₃ + B)).supp,
          (((DirWeight.unifSymm (6 * H * L)).scale A).w u' : ℂ) *
          (((DirWeight.unifSymm (4 * L)).scale (A * x₃ + B)).w v' : ℂ) *
          (if u' + v' = z then (1 : ℂ) else 0) =
        (((DirWeight.unifSymm (6 * H * L)).scale A).w u' : ℂ) *
          ∑ m ∈ I_m, ((((8 * L + 1 : ℕ) : ℝ) : ℂ)⁻¹) *
            (if u' + (A * x₃ + B) * m = z then (1 : ℂ) else 0) := fun u' => by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      unfold DirWeight.scale
      rw [(DirWeight.unifSymm (4 * L)).sum_map (fun t => (A * x₃ + B) * t)
        (fun v' => if u' + v' = z then (1 : ℂ) else 0)]
      change ∑ m ∈ I_m, ((DirWeight.unifSymm (4 * L)).w m : ℂ) *
          (if u' + (A * x₃ + B) * m = z then (1 : ℂ) else 0) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      congr 1
      unfold DirWeight.unifSymm DirWeight.unifIcc DirWeight.unif
      have hm' : m ∈ Finset.Icc (-((4 * L : ℕ) : ℤ)) ((4 * L : ℕ) : ℤ) := hm
      simp only [eq_true hm', ↓reduceIte]
      rw [show (Finset.Icc (-((4 * L : ℕ) : ℤ)) ((4 * L : ℕ) : ℤ)).card = 8 * L + 1 from hIm_card]
      simp [one_div]
    simp_rw [step_m]
    unfold DirWeight.scale
    rw [(DirWeight.unifSymm (6 * H * L)).sum_map (fun t => A * t)
      (fun u' => ∑ m ∈ I_m, ((((8 * L + 1 : ℕ) : ℝ) : ℂ)⁻¹) * (if u' + (A * x₃ + B) * m = z then (1 : ℂ) else 0))]
    change ∑ u ∈ I_u, ((DirWeight.unifSymm (6 * H * L)).w u : ℂ) *
        ∑ m ∈ I_m, ((((8 * L + 1 : ℕ) : ℝ) : ℂ)⁻¹) * (if A * u + (A * x₃ + B) * m = z then (1 : ℂ) else 0) = _
    have hsum_eq :
        ∑ u ∈ I_u, ((DirWeight.unifSymm (6 * H * L)).w u : ℂ) *
          ∑ m ∈ I_m, ((((8 * L + 1 : ℕ) : ℝ) : ℂ)⁻¹) * (if A * u + (A * x₃ + B) * m = z then (1 : ℂ) else 0) =
        (((((12 * H * L + 1 : ℕ) : ℝ) * ((8 * L + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ q ∈ I_u ×ˢ I_m, (if A * q.1 + (A * x₃ + B) * q.2 = z then (1 : ℂ) else 0) := by
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hwu : ((DirWeight.unifSymm (6 * H * L)).w u : ℂ) = ((((12 * H * L + 1 : ℕ) : ℝ) : ℂ)⁻¹) := by
        unfold DirWeight.unifSymm DirWeight.unifIcc DirWeight.unif
        have hu' : u ∈ Finset.Icc (-((6 * H * L : ℕ) : ℤ)) ((6 * H * L : ℕ) : ℤ) := hu
        simp only [eq_true hu', ↓reduceIte]
        rw [show (Finset.Icc (-((6 * H * L : ℕ) : ℤ)) ((6 * H * L : ℕ) : ℤ)).card = 12 * H * L + 1 from hIu_card]
        simp [one_div]
      rw [hwu, Complex.ofReal_inv, Complex.ofReal_mul, mul_inv]
      ring
    rw [hsum_eq, Finset.sum_boole]
    push_cast; rfl
  -- Fiberwise map `Φ : F_lhs → F_rhs` with each fiber bounded by `card_lin_sol_3_le`!
  let Φ : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ := fun p =>
    (d₁ * p.1 - d₂ * p.2.1 - d₃ * p.2.2.1, p.1 - p.2.1 - p.2.2.1 + p.2.2.2)
  have hmaps : ∀ p ∈ F_lhs, Φ p ∈ F_rhs := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have h0 := Finset.mem_product.mp hpf.1
    have h1 := Finset.mem_product.mp h0.2
    have h2 := Finset.mem_product.mp h1.2
    have hm₀ := Finset.mem_Icc.mp h0.1
    have hm₁ := Finset.mem_Icc.mp h1.1
    have hm₂ := Finset.mem_Icc.mp h2.1
    have hm₃ := Finset.mem_Icc.mp h2.2
    have hx₀' := Finset.mem_Icc.mp hx₀
    have hx₁' := Finset.mem_Icc.mp hx₁
    have hx₂' := Finset.mem_Icc.mp hx₂
    have hx₃' := Finset.mem_Icc.mp hx₃
    have hd₁_le : |d₁| ≤ 2 * (H : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hd₂_le : |d₂| ≤ 2 * (H : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hd₃_le : |d₃| ≤ 2 * (H : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hm₀_le : |p.1| ≤ (L : ℤ) := abs_le.mpr hm₀
    have hm₁_le : |p.2.1| ≤ (L : ℤ) := abs_le.mpr hm₁
    have hm₂_le : |p.2.2.1| ≤ (L : ℤ) := abs_le.mpr hm₂
    have hu_abs : |d₁ * p.1 - d₂ * p.2.1 - d₃ * p.2.2.1| ≤ ((6 * H * L : ℕ) : ℤ) := by
      have htri : |d₁ * p.1 - d₂ * p.2.1 - d₃ * p.2.2.1| ≤ |d₁ * p.1| + |d₂ * p.2.1| + |d₃ * p.2.2.1| := by
        calc |d₁ * p.1 - d₂ * p.2.1 - d₃ * p.2.2.1|
            ≤ |d₁ * p.1 - d₂ * p.2.1| + |d₃ * p.2.2.1| := abs_sub _ _
          _ ≤ |d₁ * p.1| + |d₂ * p.2.1| + |d₃ * p.2.2.1| := add_le_add (abs_sub _ _) le_rfl
      have hm1 : |d₁ * p.1| ≤ 2 * (H : ℤ) * (L : ℤ) := by
        rw [abs_mul]; exact mul_le_mul hd₁_le hm₀_le (abs_nonneg _) (by omega)
      have hm2 : |d₂ * p.2.1| ≤ 2 * (H : ℤ) * (L : ℤ) := by
        rw [abs_mul]; exact mul_le_mul hd₂_le hm₁_le (abs_nonneg _) (by omega)
      have hm3 : |d₃ * p.2.2.1| ≤ 2 * (H : ℤ) * (L : ℤ) := by
        rw [abs_mul]; exact mul_le_mul hd₃_le hm₂_le (abs_nonneg _) (by omega)
      push_cast; linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hu_abs),
      Finset.mem_Icc.mpr (by dsimp only [Φ]; push_cast; omega)⟩, ?_⟩
    dsimp only [Φ, d₁, d₂, d₃]
    linarith [hpf.2]
  have hd₁L : d₁.natAbs ≤ L := by
    have hx₀' := Finset.mem_Icc.mp hx₀
    have hx₃' := Finset.mem_Icc.mp hx₃
    omega
  have hfib_le : ∀ q ∈ F_rhs,
      ((F_lhs.filter (fun p => Φ p = q)).card : ℝ) ≤
      (9 * (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) * (L : ℝ) ^ 2) / (d₁.natAbs : ℝ) := by
    intro q _
    let F₃ := (I ×ˢ I ×ˢ I).filter (fun t : ℤ × ℤ × ℤ => d₁ * t.1 - d₂ * t.2.1 - d₃ * t.2.2 = q.1)
    have hcard_le : (F_lhs.filter (fun p => Φ p = q)).card ≤ F₃.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1, p.2.2.1)) ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_filter.mp h1.1
        have h0 := Finset.mem_product.mp h2.1
        have ha := Finset.mem_product.mp h0.2
        have hb := Finset.mem_product.mp ha.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h0.1, Finset.mem_product.mpr ⟨ha.1, hb.1⟩⟩, ?_⟩
        exact congrArg Prod.fst h1.2
      · intro p hp r hr heq
        have h123 : (p.1, p.2.1, p.2.2.1) = (r.1, r.2.1, r.2.2.1) := heq
        rcases Prod.mk.inj h123 with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩
        have hp2 := congrArg Prod.snd (Finset.mem_filter.mp hp).2
        have hr2 := congrArg Prod.snd (Finset.mem_filter.mp hr).2
        dsimp only [Φ] at hp2 hr2
        have h4 : p.2.2.2 = r.2.2.2 := by omega
        exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    exact (Nat.cast_le.mpr hcard_le).trans (card_lin_sol_3_le (by omega) hd₁ hd₁L q.1)
  have hF_le : (F_lhs.card : ℝ) ≤
      ((9 * (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) * (L : ℝ) ^ 2) / (d₁.natAbs : ℝ)) * (F_rhs.card : ℝ) := by
    have hsum : (F_lhs.card : ℝ) = ∑ q ∈ F_rhs, ((F_lhs.filter (fun p => Φ p = q)).card : ℝ) := by
      have hnat : F_lhs.card = ∑ q ∈ F_rhs, (F_lhs.filter (fun p => Φ p = q)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        exact Finset.sum_congr rfl fun q _ => by simp
      exact_mod_cast hnat
    rw [hsum]
    calc ∑ q ∈ F_rhs, ((F_lhs.filter (fun p => Φ p = q)).card : ℝ)
        ≤ ∑ _q ∈ F_rhs, (9 * (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) * (L : ℝ) ^ 2) / (d₁.natAbs : ℝ) :=
          Finset.sum_le_sum hfib_le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hμ₄_eq, hαβ_eq]
  -- Bound the prefactor `((2L+1)^4)⁻¹ * (9 * g * L^2 / |d₁|) * (12 H L + 1) * (8 L + 1) ≤ 80 * K_d * K_g`!
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1pos : (0 : ℝ) < (d₁.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd₁)
  have hpref :
      (((2 * L + 1 : ℕ) : ℝ) ^ 4)⁻¹ *
        ((9 * (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) * (L : ℝ) ^ 2) / (d₁.natAbs : ℝ)) ≤
      (80 * (K_d : ℝ) * (K_g : ℝ)) * ((((12 * H * L + 1 : ℕ) : ℝ) * ((8 * L + 1 : ℕ) : ℝ))⁻¹) := by
    have h12 : ((12 * H * L + 1 : ℕ) : ℝ) ≤ 13 * (H : ℝ) * (L : ℝ) := by
      have : 12 * H * L + 1 ≤ 13 * H * L := by nlinarith
      exact_mod_cast this
    have h8 : ((8 * L + 1 : ℕ) : ℝ) ≤ 9 * (L : ℝ) := by
      have : 8 * L + 1 ≤ 9 * L := by omega
      exact_mod_cast this
    have h2L4 : 16 * (L : ℝ) ^ 4 ≤ ((2 * L + 1 : ℕ) : ℝ) ^ 4 := by
      have h2 : 2 * (L : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc 16 * (L : ℝ) ^ 4 = (2 * (L : ℝ)) ^ 4 := by ring
        _ ≤ ((2 * L + 1 : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    have hKd_r : (H : ℝ) / (d₁.natAbs : ℝ) ≤ (K_d : ℝ) := by
      rw [div_le_iff₀ hd1pos]
      have : (H : ℝ) ≤ (K_d : ℝ) * (d₁.natAbs : ℝ) := by exact_mod_cast hKd_b
      linarith
    have hKg_r : (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) ≤ (K_g : ℝ) := by exact_mod_cast hKg_b
    have hprod_num : ((12 * H * L + 1 : ℕ) : ℝ) * ((8 * L + 1 : ℕ) : ℝ) ≤ 117 * (H : ℝ) * (L : ℝ) ^ 2 := by
      calc ((12 * H * L + 1 : ℕ) : ℝ) * ((8 * L + 1 : ℕ) : ℝ)
          ≤ (13 * (H : ℝ) * (L : ℝ)) * (9 * (L : ℝ)) := mul_le_mul h12 h8 (by positivity) (by positivity)
        _ = 117 * (H : ℝ) * (L : ℝ) ^ 2 := by ring
    have hinv_den : (((2 * L + 1 : ℕ) : ℝ) ^ 4)⁻¹ ≤ (16 * (L : ℝ) ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) h2L4
    have hstep1 :
        (((2 * L + 1 : ℕ) : ℝ) ^ 4)⁻¹ *
          ((9 * (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) * (L : ℝ) ^ 2) / (d₁.natAbs : ℝ)) *
          (((12 * H * L + 1 : ℕ) : ℝ) * ((8 * L + 1 : ℕ) : ℝ)) ≤
        80 * (K_d : ℝ) * (K_g : ℝ) := by
      calc _ ≤ (16 * (L : ℝ) ^ 4)⁻¹ *
              ((9 * (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) * (L : ℝ) ^ 2) / (d₁.natAbs : ℝ)) *
              (117 * (H : ℝ) * (L : ℝ) ^ 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hinv_den (by positivity))
              hprod_num (by positivity) (by positivity)
        _ = (1053 / 16 : ℝ) * ((H : ℝ) / (d₁.natAbs : ℝ)) * (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) := by
            field_simp; ring
        _ ≤ 80 * (K_d : ℝ) * (K_g : ℝ) := by
            have h1 : (1053 / 16 : ℝ) * ((H : ℝ) / (d₁.natAbs : ℝ)) ≤ 80 * (K_d : ℝ) := by
              nlinarith only [hKd_r, hHpos, hd1pos]
            exact mul_le_mul h1 hKg_r (Nat.cast_nonneg _) (by positivity)
    exact (le_mul_inv_iff₀ (by positivity)).mpr hstep1
  calc (((2 * L + 1 : ℕ) : ℝ) ^ 4)⁻¹ * (F_lhs.card : ℝ)
      ≤ (((2 * L + 1 : ℕ) : ℝ) ^ 4)⁻¹ *
          (((9 * (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) * (L : ℝ) ^ 2) / (d₁.natAbs : ℝ)) * (F_rhs.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hF_le (by positivity)
    _ = ((((2 * L + 1 : ℕ) : ℝ) ^ 4)⁻¹ *
          ((9 * (Nat.gcd (Int.gcd d₁ d₂) d₃.natAbs : ℝ) * (L : ℝ) ^ 2) / (d₁.natAbs : ℝ))) * (F_rhs.card : ℝ) := by
        ring
    _ ≤ ((80 * (K_d : ℝ) * (K_g : ℝ)) * ((((12 * H * L + 1 : ℕ) : ℝ) * ((8 * L + 1 : ℕ) : ℝ))⁻¹)) * (F_rhs.card : ℝ) :=
        mul_le_mul_of_nonneg_right hpref (Nat.cast_nonneg _)
    _ = (80 * (K_d : ℝ) * (K_g : ℝ)) *
          (((((12 * H * L + 1 : ℕ) : ℝ) * ((8 * L + 1 : ℕ) : ℝ))⁻¹) * (F_rhs.card : ℝ)) := by ring


lemma DirWeight.fejer_map_add_w (μ : DirWeight) (c z : ℤ) :
    (μ.map (fun t => t + c)).fejer.w z = μ.fejer.w z := by
  apply Complex.ofReal_injective
  rw [DirWeight.w_eq_sum_ite, DirWeight.w_eq_sum_ite]
  unfold DirWeight.fejer
  rw [DirWeight.sum_sub, DirWeight.sum_sub]
  have step1 : ∀ x : ℤ,
      ∑ y ∈ (μ.map (fun t => t + c)).supp,
        ((μ.map (fun t => t + c)).w x : ℂ) * ((μ.map (fun t => t + c)).w y : ℂ) *
          (if x - y = z then (1 : ℂ) else 0) =
      ((μ.map (fun t => t + c)).w x : ℂ) *
        ∑ b ∈ μ.supp, (μ.w b : ℂ) * (if x - (b + c) = z then (1 : ℂ) else 0) := fun x => by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    exact μ.sum_map (fun t => t + c) (fun y => if x - y = z then (1 : ℂ) else 0)
  simp_rw [step1]
  rw [μ.sum_map (fun t => t + c)
    (fun x => ∑ b ∈ μ.supp, (μ.w b : ℂ) * (if x - (b + c) = z then (1 : ℂ) else 0))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsub : (a + c) - (b + c) = a - b := by ring
  rw [hsub]; ring

/-- Replacing one coordinate `unifIcc 1 (2 * L + 1)` by `(unifIcc 1 H).scale q₀` at cost `(4 * q₀)^2`. -/
lemma boxPowR_replace_one_unifIcc {m : ℕ} (hm : 1 ≤ m) {B : Finset ℤ}
    {H L q₀ : ℕ} (hH : 1 ≤ H) (hHL : H ≤ L) (hq₀ : 1 ≤ q₀)
    (μ : Fin m → DirWeight) {f : ℤ → ℂ} (hf : SupportedOn B f) :
    boxPowR (Fin.cons (α := fun _ => DirWeight)
      (DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)) μ) f ≤
    (4 * (q₀ : ℝ)) ^ 2 *
      boxPowR (Fin.cons (α := fun _ => DirWeight)
        ((DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ)) μ) f := by
  let ν₀ : DirWeight := (DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ)
  let Q_cnt : ℕ := (2 * L) / (q₀ * H) + 1
  let K : ℕ := q₀ * Q_cnt
  have hKpos : 1 ≤ K := Nat.mul_pos hq₀ (Nat.succ_pos _)
  let off : Fin K → ℤ := fun idx =>
    1 + ((idx.val % q₀ : ℕ) : ℤ) + (q₀ : ℤ) * ((idx.val / q₀ : ℕ) : ℤ) * (H : ℤ) - (q₀ : ℤ)
  let ν_j : Fin K → DirWeight := fun idx => ν₀.map (fun t => t + off idx)
  let ν_mix : DirWeight :=
    { supp := (Finset.univ : Finset (Fin K)).biUnion (fun idx => (ν_j idx).supp)
      w := fun z => (K : ℝ)⁻¹ * ∑ idx : Fin K, (ν_j idx).w z
      nonneg := fun z => mul_nonneg (by positivity) (Finset.sum_nonneg fun idx _ => (ν_j idx).nonneg z)
      zero_of_not_mem := fun z hz => by
        have h0 : ∀ idx : Fin K, (ν_j idx).w z = 0 := fun idx =>
          (ν_j idx).zero_of_not_mem z fun hmem => hz (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hmem⟩)
        simp [h0]
      sum_eq_one := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have h1 : ∀ idx : Fin K,
            ∑ z ∈ (Finset.univ : Finset (Fin K)).biUnion (fun i => (ν_j i).supp), (ν_j idx).w z = 1 := by
          intro idx
          have hsub : (ν_j idx).supp ⊆ (Finset.univ : Finset (Fin K)).biUnion (fun i => (ν_j i).supp) :=
            Finset.subset_biUnion_of_mem (fun i => (ν_j i).supp) (Finset.mem_univ idx)
          have hs := (ν_j idx).sum_subset_real hsub (fun _ => (1 : ℝ))
          simp only [mul_one] at hs
          exact hs.trans (ν_j idx).sum_eq_one
        simp_rw [h1]
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))] }
  -- Fact A: pointwise domination `(unifIcc 1 (2*L+1)).w z ≤ 4 * q₀ * ν_mix.w z`
  have hdom : ∀ z : ℤ,
      (DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)).w z ≤ (4 * (q₀ : ℝ)) * ν_mix.w z := by
    intro z
    by_cases hz : z ∈ Finset.Icc (1 : ℤ) ((2 * L + 1 : ℕ) : ℤ)
    · have hz' := Finset.mem_Icc.mp hz
      let n : ℕ := (z - 1).toNat
      have hn_le : n ≤ 2 * L := by omega
      let r : ℕ := n % q₀
      let m₀ : ℕ := n / q₀
      let b : ℕ := m₀ / H
      let t₀ : ℕ := m₀ % H
      have hr_lt : r < q₀ := Nat.mod_lt n hq₀
      have ht₀_lt : t₀ < H := Nat.mod_lt m₀ hH
      have hb_lt : b < Q_cnt := by
        have hdiv : b = n / (q₀ * H) := Nat.div_div_eq_div_mul n q₀ H
        have hle : n / (q₀ * H) ≤ (2 * L) / (q₀ * H) := Nat.div_le_div_right hn_le
        dsimp only [Q_cnt]; omega
      let idx₀ : Fin K := ⟨b * q₀ + r, by
        have : b * q₀ + r < (b + 1) * q₀ := by rw [add_mul, one_mul]; omega
        have : (b + 1) * q₀ ≤ Q_cnt * q₀ := Nat.mul_le_mul_right q₀ hb_lt
        dsimp only [K]; nlinarith⟩
      have hidx_mod : idx₀.val % q₀ = r := by
        dsimp only [idx₀]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      have hidx_div : idx₀.val / q₀ = b := by
        dsimp only [idx₀]
        rw [mul_comm b q₀, Nat.mul_add_div hq₀, Nat.div_eq_of_lt hr_lt, add_zero]
      -- Lower bound `(ν_j idx₀).w z ≥ (H : ℝ)⁻¹`!
      have hνj_ge : (H : ℝ)⁻¹ ≤ (ν_j idx₀).w z := by
        have hw_eq : (ν_j idx₀).w z =
            ∑ t ∈ Finset.Icc (1 : ℤ) (H : ℤ),
              (H : ℝ)⁻¹ * (if (q₀ : ℤ) * t + off idx₀ = z then (1 : ℝ) else 0) := by
          apply Complex.ofReal_injective
          rw [DirWeight.w_eq_sum_ite]
          dsimp only [ν_j, ν₀, DirWeight.scale]
          rw [DirWeight.sum_map, DirWeight.sum_map]
          have hHcard : (Finset.Icc (1 : ℤ) (H : ℤ)).card = H := by rw [Int.card_Icc]; omega
          simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv]
          refine Finset.sum_congr rfl fun t ht => ?_
          unfold DirWeight.unifIcc DirWeight.unif
          simp only [eq_true ht, ↓reduceIte, hHcard, one_div, Complex.ofReal_inv]
          split_ifs <;> simp
        rw [hw_eq]
        have ht_mem : ((t₀ : ℤ) + 1) ∈ Finset.Icc (1 : ℤ) (H : ℤ) :=
          Finset.mem_Icc.mpr (by omega)
        have ht_hit : (q₀ : ℤ) * ((t₀ : ℤ) + 1) + off idx₀ = z := by
          dsimp only [off]
          rw [hidx_mod, hidx_div]
          have hm₀_eq : q₀ * m₀ + r = n := Nat.div_add_mod n q₀
          have hb_eq : H * b + t₀ = m₀ := Nat.div_add_mod m₀ H
          have hn_z : (n : ℤ) = z - 1 := by omega
          have hm₀_z : (q₀ : ℤ) * (m₀ : ℤ) + (r : ℤ) = (n : ℤ) := by exact_mod_cast hm₀_eq
          have hb_z : (H : ℤ) * (b : ℤ) + (t₀ : ℤ) = (m₀ : ℤ) := by exact_mod_cast hb_eq
          rw [← hb_z] at hm₀_z
          linarith
        have hsingle := Finset.single_le_sum
          (f := fun t : ℤ => (H : ℝ)⁻¹ * (if (q₀ : ℤ) * t + off idx₀ = z then (1 : ℝ) else 0))
          (fun t _ => by split_ifs <;> positivity) ht_mem
        simpa only [eq_true ht_hit, ↓reduceIte, mul_one] using hsingle
      have hmix_ge : ((K : ℝ) * (H : ℝ))⁻¹ ≤ ν_mix.w z := by
        dsimp only [ν_mix]
        have hsum_ge : (ν_j idx₀).w z ≤ ∑ idx : Fin K, (ν_j idx).w z :=
          Finset.single_le_sum (fun idx _ => (ν_j idx).nonneg z) (Finset.mem_univ idx₀)
        rw [mul_inv]
        exact mul_le_mul_of_nonneg_left (hνj_ge.trans hsum_ge) (by positivity)
      have hKH_le : (K : ℝ) * (H : ℝ) ≤ 4 * (q₀ : ℝ) * ((2 * L + 1 : ℕ) : ℝ) := by
        have hnat : K * H ≤ 4 * q₀ * (2 * L + 1) := by
          have h1 : Q_cnt * (q₀ * H) ≤ 2 * L + q₀ * H := by
            dsimp only [Q_cnt]
            rw [add_mul, one_mul]
            exact Nat.add_le_add_right (Nat.div_mul_le_self (2 * L) (q₀ * H)) _
          have h2 : K * H = Q_cnt * (q₀ * H) := by dsimp only [K]; ring
          have h3 : q₀ * H ≤ q₀ * L := Nat.mul_le_mul_left q₀ hHL
          have h4 : 2 * L ≤ 2 * q₀ * L := by
            calc 2 * L = 2 * 1 * L := by ring
              _ ≤ 2 * q₀ * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 hq₀)
          nlinarith
        exact_mod_cast hnat
      have hlhs_w : (DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)).w z =
          ((2 * L + 1 : ℕ) : ℝ)⁻¹ := by
        unfold DirWeight.unifIcc DirWeight.unif
        have hcard : (Finset.Icc (1 : ℤ) ((2 * L + 1 : ℕ) : ℤ)).card = 2 * L + 1 := by
          rw [Int.card_Icc]; omega
        simp only [eq_true hz, ↓reduceIte, hcard, one_div]
      rw [hlhs_w]
      have h1 : ((2 * L + 1 : ℕ) : ℝ)⁻¹ ≤ (4 * (q₀ : ℝ)) * ((K : ℝ) * (H : ℝ))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have hpos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
        rw [inv_mul_le_iff₀ hpos]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hmix_ge (by positivity))
    · have h0 : (DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)).w z = 0 :=
        (DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)).zero_of_not_mem z hz
      rw [h0]
      exact mul_nonneg (by positivity) (ν_mix.nonneg z)
  -- Enlarge coordinate `0` from `unifIcc 1 (2*L+1)` to `ν_mix` via `boxPowR_enlarge`!
  let K_en : Fin (m + 1) → ℝ := Fin.cons (4 * (q₀ : ℝ)) (fun _ => 1)
  have hK_en_nn : ∀ i, 0 ≤ K_en i := fun i => by
    cases i using Fin.cases with
    | zero => simp only [K_en, Fin.cons_zero]; positivity
    | succ _ => simp only [K_en, Fin.cons_succ]; norm_num
  have hdom_vec : ∀ i z,
      (Fin.cons (α := fun _ => DirWeight) (DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)) μ i).w z ≤
      K_en i * (Fin.cons (α := fun _ => DirWeight) ν_mix μ i).w z := fun i z => by
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero, K_en]; exact hdom z
    | succ j => simp only [Fin.cons_succ, K_en, one_mul, le_rfl]
  have hen := boxPowR_enlarge (by omega : 2 ≤ m + 1) _ _ K_en hK_en_nn hdom_vec hf
  have hprodK : (∏ i : Fin (m + 1), (K_en i) ^ 2) = (4 * (q₀ : ℝ)) ^ 2 := by
    rw [Fin.prod_univ_succ]
    simp [K_en]
  rw [hprodK] at hen
  refine hen.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- Fact B + C: convexity of `boxPowR (Fin.cons ν_mix μ) f` + shift invariance `(ν_j idx).fejer.w = ν₀.fejer.w`!
  -- Permute `Fin.cons ν μ` to `Fin.append μ (fun _ : Fin 1 => ν)`!
  let eLast : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := fun i => if h : i.val < m then (⟨i.val, h⟩ : Fin m).succ else 0
      invFun := fun i => i.cases (Fin.last m) Fin.castSucc
      left_inv := fun i => by
        by_cases h : i.val < m
        · simp only [eq_true h, ↓reduceDIte, Fin.cases_succ]; ext; rfl
        · simp only [eq_false h, ↓reduceDIte, Fin.cases_zero]; ext; dsimp only [Fin.last]; omega
      right_inv := fun i => by
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp [j.isLt] }
  have happ_eq : ∀ ν : DirWeight,
      boxPowR (Fin.cons (α := fun _ => DirWeight) ν μ) f =
      boxPowR (Fin.append μ (fun _ : Fin 1 => ν)) f := fun ν => by
    have hcomp : Fin.append μ (fun _ : Fin 1 => ν) = (Fin.cons (α := fun _ => DirWeight) ν μ) ∘ eLast := by
      ext i
      dsimp only [Function.comp_apply, eLast, Equiv.coe_fn_mk]
      cases i using Fin.addCases with
      | left j =>
        have hlt : (Fin.castAdd 1 j).val < m := j.isLt
        simp only [eq_true hlt, ↓reduceDIte, Fin.append_left]
        have hs : (⟨(Fin.castAdd 1 j).val, hlt⟩ : Fin m) = j := by ext; rfl
        rw [hs, Fin.cons_succ]
      | right j =>
        fin_cases j
        simp [Fin.append_right, Fin.val_natAdd]
    rw [hcomp, boxPowR_perm eLast]
  -- 1D convexity: `boxPowR (fun _ : Fin 1 => ν_mix) g ≤ (K : ℝ)⁻¹ * ∑ idx, boxPowR (fun _ : Fin 1 => ν_j idx) g`
  have hconv1 : ∀ {B' : Finset ℤ} {g : ℤ → ℂ}, SupportedOn B' g →
      boxPowR (fun _ : Fin 1 => ν_mix) g ≤
        (K : ℝ)⁻¹ * ∑ idx : Fin K, boxPowR (fun _ : Fin 1 => ν_j idx) g := by
    intro B' g hg
    have h1 := boxPow_one_eq_norm_sq ν_mix hg
    have h1j : ∀ idx : Fin K,
        boxPowR (fun _ : Fin 1 => ν_j idx) g =
        ∑' x : ℤ, ‖∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z)‖ ^ 2 := by
      intro idx
      have hj := boxPow_one_eq_norm_sq (ν_j idx) hg
      unfold boxPowR
      rw [hj]
      have hre : (∑' x : ℤ, ((‖∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z)‖ ^ 2 : ℝ) : ℂ)).re =
          ∑' x : ℤ, ‖∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z)‖ ^ 2 := by
        have hsupp_all : ∀ x : ℤ, x ∉ (B' ×ˢ (ν_j idx).supp).image (fun p => p.1 - p.2) →
            ‖∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z)‖ ^ 2 = 0 := by
          intro x hx
          have hsum0 : ∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z) = 0 := by
            refine Finset.sum_eq_zero fun z hz => ?_
            have hxz : x + z ∉ B' := fun hmem =>
              hx (Finset.mem_image.mpr ⟨(x + z, z), Finset.mem_product.mpr ⟨hmem, hz⟩, by ring⟩)
            rw [hg _ hxz, mul_zero]
          rw [hsum0, norm_zero, zero_pow (by norm_num)]
        rw [tsum_eq_sum (s := (B' ×ˢ (ν_j idx).supp).image (fun p => p.1 - p.2))
          (fun x hx => by simp [hsupp_all x hx]),
            tsum_eq_sum (s := (B' ×ˢ (ν_j idx).supp).image (fun p => p.1 - p.2)) hsupp_all,
            Complex.re_sum]
        exact Finset.sum_congr rfl fun x _ => Complex.ofReal_re _
      exact hre
    -- Common finite support `B_ext` for `x`
    let B_ext : Finset ℤ := (B' ×ˢ ν_mix.supp).image (fun p => p.1 - p.2)
    have hsupp_mix : ∀ x : ℤ, x ∉ B_ext →
        ‖∑ z ∈ ν_mix.supp, (ν_mix.w z : ℂ) * g (x + z)‖ ^ 2 = 0 := by
      intro x hx
      have hsum0 : ∑ z ∈ ν_mix.supp, (ν_mix.w z : ℂ) * g (x + z) = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        have hxz : x + z ∉ B' := fun hmem =>
          hx (Finset.mem_image.mpr ⟨(x + z, z), Finset.mem_product.mpr ⟨hmem, hz⟩, by ring⟩)
        rw [hg _ hxz, mul_zero]
      rw [hsum0, norm_zero, zero_pow (by norm_num)]
    have hsupp_j : ∀ idx : Fin K, ∀ x : ℤ, x ∉ B_ext →
        ‖∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z)‖ ^ 2 = 0 := by
      intro idx x hx
      have hsum0 : ∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z) = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        have hzm : z ∈ ν_mix.supp := Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hz⟩
        have hxz : x + z ∉ B' := fun hmem =>
          hx (Finset.mem_image.mpr ⟨(x + z, z), Finset.mem_product.mpr ⟨hmem, hzm⟩, by ring⟩)
        rw [hg _ hxz, mul_zero]
      rw [hsum0, norm_zero, zero_pow (by norm_num)]
    have hlhs_fin : boxPowR (fun _ : Fin 1 => ν_mix) g =
        ∑ x ∈ B_ext, ‖∑ z ∈ ν_mix.supp, (ν_mix.w z : ℂ) * g (x + z)‖ ^ 2 := by
      unfold boxPowR; rw [h1]
      rw [tsum_eq_sum (s := B_ext) (fun x hx => by simp [hsupp_mix x hx]), Complex.re_sum]
      exact Finset.sum_congr rfl fun x _ => Complex.ofReal_re _
    have hrhs_fin : ∀ idx : Fin K, boxPowR (fun _ : Fin 1 => ν_j idx) g =
        ∑ x ∈ B_ext, ‖∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z)‖ ^ 2 := fun idx => by
      rw [h1j idx, tsum_eq_sum (s := B_ext) (hsupp_j idx)]
    rw [hlhs_fin]
    simp_rw [hrhs_fin]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hpt_eq : ∑ z ∈ ν_mix.supp, (ν_mix.w z : ℂ) * g (x + z) =
        ∑ idx : Fin K, ((K : ℝ)⁻¹ : ℂ) * ∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z) := by
      have hsub_idx : ∀ idx : Fin K,
          ∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z) =
          ∑ z ∈ ν_mix.supp, ((ν_j idx).w z : ℂ) * g (x + z) := fun idx =>
        ((ν_j idx).sum_subset (Finset.subset_biUnion_of_mem (fun i => (ν_j i).supp) (Finset.mem_univ idx))
          (fun z => g (x + z))).symm
      simp_rw [hsub_idx, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [ν_mix]
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hpt_eq]
    have hWsum : ∑ _idx : Fin K, (K : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    have hcs := norm_sum_sq_le_of_prob (Finset.univ : Finset (Fin K)) (fun _ => (K : ℝ)⁻¹)
      (fun _ _ => by positivity) hWsum
      (fun idx => ∑ z ∈ (ν_j idx).supp, ((ν_j idx).w z : ℂ) * g (x + z))
    simpa only [← Finset.mul_sum, Complex.ofReal_inv] using hcs
  -- Assemble across outer `μ` via `boxPowR_append`!
  rw [happ_eq ν_mix, boxPowR_append]
  have hstep :
      ∑ h ∈ Fintype.piFinset (fun i => (μ i).supp),
      ∑ h' ∈ Fintype.piFinset (fun i => (μ i).supp),
        (∏ i : Fin m, (μ i).w (h i) * (μ i).w (h' i)) *
          boxPowR (fun _ : Fin 1 => ν_mix) (deltaPrimeVec h h' f) ≤
      (K : ℝ)⁻¹ * ∑ idx : Fin K, boxPowR (Fin.cons (α := fun _ => DirWeight) (ν_j idx) μ) f := by
    have h1 :
        ∑ h ∈ Fintype.piFinset (fun i => (μ i).supp),
        ∑ h' ∈ Fintype.piFinset (fun i => (μ i).supp),
          (∏ i : Fin m, (μ i).w (h i) * (μ i).w (h' i)) *
            boxPowR (fun _ : Fin 1 => ν_mix) (deltaPrimeVec h h' f) ≤
        ∑ h ∈ Fintype.piFinset (fun i => (μ i).supp),
        ∑ h' ∈ Fintype.piFinset (fun i => (μ i).supp),
          (∏ i : Fin m, (μ i).w (h i) * (μ i).w (h' i)) *
            ((K : ℝ)⁻¹ * ∑ idx : Fin K, boxPowR (fun _ : Fin 1 => ν_j idx) (deltaPrimeVec h h' f)) :=
      Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun h' _ =>
        mul_le_mul_of_nonneg_left (hconv1 (supportedOn_deltaPrimeVec hf h h'))
          (Finset.prod_nonneg fun i _ => mul_nonneg ((μ i).nonneg _) ((μ i).nonneg _))
    refine h1.trans (le_of_eq ?_)
    simp_rw [happ_eq, boxPowR_append, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext h
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    refine Finset.sum_congr rfl fun h _ => ?_
    refine Finset.sum_congr rfl fun h' _ => by ring
  refine hstep.trans (le_of_eq ?_)
  have hshift : ∀ idx : Fin K,
      boxPowR (Fin.cons (α := fun _ => DirWeight) (ν_j idx) μ) f =
      boxPowR (Fin.cons (α := fun _ => DirWeight) ν₀ μ) f := fun idx => by
    refine boxPowR_congr_fejer_w _ _ (fun i z => ?_) f
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact DirWeight.fejer_map_add_w ν₀ (off idx) z
    | succ j => simp only [Fin.cons_succ]
  simp_rw [hshift]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

/-- Replace ALL `q` trailing copies of `unifIcc 1 (2 * L + 1)` by `(unifIcc 1 H).scale q₀`! -/
lemma boxPowR_replace_unifIcc_by_scale {s q : ℕ} (hsq : 2 ≤ s + q) {B : Finset ℤ}
    {H L q₀ : ℕ} (hH : 1 ≤ H) (hHL : H ≤ L) (hq₀ : 1 ≤ q₀)
    (μ : Fin s → DirWeight) {f : ℤ → ℂ} (hf : SupportedOn B f) :
    boxPowR (Fin.append μ (fun _ : Fin q =>
      DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega))) f ≤
    (4 * (q₀ : ℝ)) ^ (2 * q) *
      boxPowR (Fin.append μ (fun _ : Fin q =>
        (DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ))) f := by
  let ν₁ : DirWeight := DirWeight.unifIcc 1 ((2 * L + 1 : ℕ) : ℤ) (by omega)
  let ν₂ : DirWeight := (DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ)
  suffices htele : ∀ t : ℕ, t ≤ q →
      boxPowR (Fin.append μ (fun _ : Fin q => ν₁)) f ≤
      (4 * (q₀ : ℝ)) ^ (2 * t) *
        boxPowR (Fin.append μ (fun i : Fin q => if i.val < t then ν₂ else ν₁)) f by
    have hfull := htele q le_rfl
    have heq : (fun i : Fin q => if i.val < q then ν₂ else ν₁) = fun _ => ν₂ := by
      ext i; simp [i.isLt]
    rwa [heq] at hfull
  intro t ht
  induction t with
  | zero =>
    have heq : (fun i : Fin q => if i.val < 0 then ν₂ else ν₁) = fun _ => ν₁ := by ext i; simp
    rw [heq]; simp
  | succ t ih =>
    refine (ih (Nat.le_of_succ_le ht)).trans ?_
    have hmul : (4 * (q₀ : ℝ)) ^ (2 * (t + 1)) = (4 * (q₀ : ℝ)) ^ (2 * t) * (4 * (q₀ : ℝ)) ^ 2 := by
      rw [← pow_add]; ring
    rw [hmul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Swap index `Fin.natAdd s ⟨t, ht⟩` to `0` and apply `boxPowR_replace_one_unifIcc`!
    let idx0 : Fin (s + q) := Fin.natAdd s ⟨t, ht⟩
    let m : ℕ := s + q - 1
    have hm1 : 1 ≤ m := by omega
    have hmsq : m + 1 = s + q := by omega
    let e0 : Fin (m + 1) ≃ Fin (s + q) :=
      (finCongr hmsq).trans (Equiv.swap (Fin.cast hmsq (0 : Fin (m + 1))) idx0)
    let γ₁ : Fin (s + q) → DirWeight := Fin.append μ (fun i : Fin q => if i.val < t then ν₂ else ν₁)
    let γ₂ : Fin (s + q) → DirWeight := Fin.append μ (fun i : Fin q => if i.val < t + 1 then ν₂ else ν₁)
    let rest : Fin m → DirWeight := fun j => γ₁ (e0 j.succ)
    have hγ₁ : γ₁ ∘ e0 = Fin.cons (α := fun _ => DirWeight) ν₁ rest := by
      ext i; cases i using Fin.cases with
      | zero =>
        simp only [Function.comp_apply, e0, Equiv.trans_apply, finCongr_apply, Equiv.swap_apply_left,
          Fin.cons_zero, γ₁, idx0, Fin.append_right]
        simp
      | succ j => simp only [Function.comp_apply, Fin.cons_succ, rest]
    have hγ₂ : γ₂ ∘ e0 = Fin.cons (α := fun _ => DirWeight) ν₂ rest := by
      ext i; cases i using Fin.cases with
      | zero =>
        simp only [Function.comp_apply, e0, Equiv.trans_apply, finCongr_apply, Equiv.swap_apply_left,
          Fin.cons_zero, γ₂, idx0, Fin.append_right]
        simp
      | succ j =>
        simp only [Function.comp_apply, Fin.cons_succ, rest]
        have hne : e0 j.succ ≠ idx0 := fun h => by
          have : e0 j.succ = e0 0 := h.trans (by simp [e0])
          have hbad := congrArg Fin.val (e0.injective this)
          simp at hbad
        cases hx : e0 j.succ using Fin.addCases with
        | left a => simp [γ₁, γ₂, Fin.append_left]
        | right b =>
          simp only [γ₁, γ₂, Fin.append_right]
          have hb_ne : b.val ≠ t := fun h => hne (hx.trans (congrArg (Fin.natAdd s) (Fin.ext h)))
          by_cases hlt : b.val < t
          · have hlt1 : b.val < t + 1 := by omega
            simp only [eq_true hlt, eq_true hlt1, ↓reduceIte]
          · have hlt1 : ¬ (b.val < t + 1) := by omega
            simp only [eq_false hlt, eq_false hlt1, ↓reduceIte]
    change boxPowR γ₁ f ≤ (4 * (q₀ : ℝ)) ^ 2 * boxPowR γ₂ f
    rw [← boxPowR_equiv e0 γ₁ f, ← boxPowR_equiv e0 γ₂ f, hγ₁, hγ₂]
    exact boxPowR_replace_one_unifIcc hm1 hH hHL hq₀ rest hf

end Conjectures.Goldbach.Ogp07.Peluse
