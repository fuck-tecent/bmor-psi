import Conjectures.PlanarJacobian.RedAsymptoticCurveSingularParametrizations.AbhyankarMohTower

noncomputable section

namespace AsymCurve

open MvPolynomial

private lemma lemma6_all_isPolyL {n s : ℕ} {g : ℕ → LPoly} {m : ℕ → ℤ} {a : ℕ → ℕ}
    {S_r : ℕ → Finset (ℤ × ℕ)} {c_r : ℕ → ℤ × ℕ → ℂ}
    (ha_pos : ∀ l ≤ s, 0 < a l)
    (hg0_poly : IsPolyL (g 0))
    (hg_mon : ∀ l ≤ s + 1, (g l).Monic)
    (hg_deg : ∀ l ≤ s + 1, (g l).natDegree = degRadix a l)
    (hg_rec : ∀ l ≤ s, g (l + 1) = (g l) ^ (a l) - stdSum g a l (S_r l) (c_r l))
    (hS_spec : ∀ l ≤ s, ∀ x ∈ S_r l,
      c_r l x ≠ 0 ∧ x.2 < degRadix a (l + 1) ∧ zDegStd n m a l x.1 x.2 ≤ (a l : ℤ) * m l)
    (hS_gt : ∀ l < s, ∀ x ∈ S_r l, m (l + 1) < zDegStd n m a l x.1 x.2)
    (hm_step : ∀ l < s, m (l + 1) < (a l : ℤ) * m l)
    (hgs1_poly : IsPolyL (g (s + 1))) :
    ∀ k ≤ s, IsPolyL (g k) := by
  classical
  -- Main induction: ∀ k ≤ s, gapL (g (k + 1)) ≤ gapL (g k)
  have hmono : ∀ k ≤ s, gapL (g (k + 1)) ≤ gapL (g k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hks
      have hchain : ∀ u v, u ≤ v → v ≤ k → gapL (g v) ≤ gapL (g u) := by
        intro u v huv hv
        induction v with
        | zero =>
          have hu0 : u = 0 := by omega
          subst hu0; exact le_rfl
        | succ v ihv =>
          by_cases heq : u = v + 1
          · subst heq; exact le_rfl
          · exact (ih v (by omega) (by omega)).trans (ihv (by omega) (by omega))
      by_cases hk_poly : IsPolyL (g k)
      · rw [gapL_eq_top_of_isPolyL hk_poly]; exact le_top
      · have hgk_mon := hg_mon k (by omega)
        set γ : MonIdx := topL (g k) hgk_mon.ne_zero - topNegL (g k) hk_poly
        have hgap_k : gapL (g k) = ↑γ := gapL_of_not_isPolyL hgk_mon.ne_zero hk_poly
        have hex_p : ∃ p, p ≤ k ∧ gapL (g p) = ↑γ := ⟨k, le_rfl, hgap_k⟩
        set p := Nat.find hex_p
        have hp_spec : p ≤ k ∧ gapL (g p) = ↑γ := Nat.find_spec hex_p
        have hp_pos : 0 < p := by
          by_contra h0
          have hp0 : p = 0 := by omega
          have htop : gapL (g 0) = ⊤ := gapL_eq_top_of_isPolyL hg0_poly
          rw [hp0, htop] at hp_spec
          exact WithTop.top_ne_coe hp_spec.2
        have hp_lt_prev : (γ : WithTop MonIdx) < gapL (g (p - 1)) := by
          have hle : (γ : WithTop MonIdx) ≤ gapL (g (p - 1)) :=
            hp_spec.2 ▸ hchain (p - 1) p (by omega) hp_spec.1
          refine lt_of_le_of_ne hle ?_
          intro heq
          have hmin := Nat.find_min hex_p (show p - 1 < p by omega)
          exact hmin ⟨by omega, heq.symm⟩
        have hgp_mon := hg_mon p (by omega)
        have hgp_not_poly : ¬ IsPolyL (g p) := fun hp_poly =>
          WithTop.top_ne_coe ((gapL_eq_top_of_isPolyL hp_poly).symm.trans hp_spec.2)
        -- Step 1: Identify topNegL (g p) as mkIdx idx_* i_* for some (i_*, idx_*) ∈ S_r (p - 1) with i_* < 0!
        set q_p : MonIdx := topNegL (g p) hgp_not_poly
        have hqp_mem := topNegL_mem (g p) hgp_not_poly
        have hqp_coeff : coeffL (g p) q_p ≠ 0 := ((mem_negSuppL_iff _ _).mp hqp_mem).1
        have hqp_neg : (ofLex q_p).2 < 0 := ((mem_negSuppL_iff _ _).mp hqp_mem).2
        have hqp_eq : q_p = mkIdx (degRadix a p) 0 - γ := by
          have h1 : gapL (g p) = ↑(topL (g p) hgp_mon.ne_zero - q_p) :=
            gapL_of_not_isPolyL hgp_mon.ne_zero hgp_not_poly
          rw [hp_spec.2, WithTop.coe_eq_coe, topL_of_monic hgp_mon, hg_deg p (by omega)] at h1
          have : q_p = mkIdx (degRadix a p) 0 - γ := by rw [h1]; abel
          exact this
        have hpow_p_zero : coeffL ((g (p - 1)) ^ (a (p - 1))) q_p = 0 := by
          by_contra hne
          have hpow_mon : ((g (p - 1)) ^ (a (p - 1))).Monic := (hg_mon (p - 1) (by omega)).pow _
          have hpow_deg : ((g (p - 1)) ^ (a (p - 1))).natDegree = degRadix a p := by
            rw [(hg_mon (p - 1) (by omega)).natDegree_pow, hg_deg (p - 1) (by omega)]
            have hp_eq : p - 1 + 1 = p := by omega
            rw [← hp_eq]; change a (p - 1) * degRadix a (p - 1) = degRadix a (p - 1) * a (p - 1); ring
          have hq_in : q_p ∈ negSuppL ((g (p - 1)) ^ (a (p - 1))) := (mem_negSuppL_iff _ _).mpr ⟨hne, hqp_neg⟩
          have hle := gapL_le_sub_of_mem_negSuppL hpow_mon.ne_zero hq_in
          rw [gapL_pow (hg_mon (p - 1) (by omega)) (ha_pos (p - 1) (by omega)),
            topL_of_monic hpow_mon, hpow_deg, hqp_eq, sub_sub_cancel] at hle
          exact not_lt_of_ge hle hp_lt_prev
        have hstd_p_ne : coeffL (stdSum g a (p - 1) (S_r (p - 1)) (c_r (p - 1))) q_p ≠ 0 := by
          have hrec_p : g p = (g (p - 1)) ^ (a (p - 1)) - stdSum g a (p - 1) (S_r (p - 1)) (c_r (p - 1)) := by
            have := hg_rec (p - 1) (by omega); rwa [Nat.sub_add_cancel hp_pos] at this
          rw [hrec_p, coeffL_sub, hpow_p_zero, zero_sub, neg_ne_zero] at hqp_coeff
          exact hqp_coeff
        -- Every x ∈ S_r (p - 1) with 0 ≤ x.1 has coeff 0 at q_p (since gap ≥ gapL (g (p-1)) > γ)
        have hex_star : ∃ x ∈ S_r (p - 1), x.1 < 0 ∧ mkIdx x.2 x.1 = q_p := by
          -- First find some x ∈ S_r (p - 1) with nonzero coeff at q_p; since all have coeff 0 above q_p or top ≤ q_p!
          rw [coeffL_stdSum_eq_sum] at hstd_p_ne
          have hex1 : ∃ x ∈ S_r (p - 1), c_r (p - 1) x * coeffL (stdMon g a (p - 1) x.1 x.2) q_p ≠ 0 := by
            by_contra hall; push Not at hall
            exact hstd_p_ne (Finset.sum_eq_zero hall)
          obtain ⟨x, hx_mem, hx_ne⟩ := hex1
          have hx_c := right_ne_zero_of_mul hx_ne
          have hx_spec := hS_spec (p - 1) (by omega) x hx_mem
          have hx_deg_lt : x.2 < degRadix a p := by
            have := hx_spec.2.1; rwa [Nat.sub_add_cancel hp_pos] at this
          have hx_neg : x.1 < 0 := by
            by_contra hnn
            have hi : 0 ≤ x.1 := by omega
            have hq_ge : mkIdx (degRadix a (p - 1 + 1)) 0 - γ ≤ q_p := by
              rw [Nat.sub_add_cancel hp_pos, hqp_eq]
            have hγ_le : ∀ l ≤ p - 1, (γ : WithTop MonIdx) ≤ gapL (g l) := fun l hl =>
              (le_of_lt hp_lt_prev).trans (hchain l (p - 1) hl (by omega))
            exact hx_c (coeffL_pos_stdMon_zero (fun l hl => ha_pos l (by omega))
              (fun l hl => hg_mon l (by omega)) (fun l hl => hg_deg l (by omega))
              hγ_le hi hx_spec.2.1 hqp_neg hq_ge)
          -- Show mkIdx x.2 x.1 ≥ q_p, and in fact if some y ∈ S_neg has mkIdx y.2 y.1 > q_p,
          -- then the max such y would give a negative term in g p strictly above q_p = topNegL (g p)!
          set S_neg_p := (S_r (p - 1)).filter fun y => y.1 < 0
          have hSneg_ne : S_neg_p.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx_mem, hx_neg⟩⟩
          set T_img := S_neg_p.image fun y => mkIdx y.2 y.1
          set q_max := T_img.max' (hSneg_ne.image _)
          obtain ⟨x_star, hx_star_f, hq_max_eq⟩ := Finset.mem_image.mp (Finset.max'_mem T_img (hSneg_ne.image _))
          have hq_max_eq' : mkIdx x_star.2 x_star.1 = q_max := hq_max_eq
          have hx_star_mem : x_star ∈ S_r (p - 1) := (Finset.mem_filter.mp hx_star_f).1
          have hx_star_neg : x_star.1 < 0 := (Finset.mem_filter.mp hx_star_f).2
          have hqp_le_qmax : q_p ≤ q_max := by
            obtain ⟨hbm, hbd⟩ := bStd_monic_and_deg (fun l hl => ha_pos l (by omega))
              (fun l hl => hg_mon l (by omega)) (fun l hl => hg_deg l (by omega)) hx_spec.2.1
            have hle1 : q_p ≤ mkIdx x.2 x.1 := by
              have h1 := (coeffL_T_mul_monic_top hbm x.1).2 q_p ((mem_suppL_iff _ _).mpr hx_c)
              rwa [hbd] at h1
            have hle2 : mkIdx x.2 x.1 ≤ q_max :=
              Finset.le_max' T_img _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_mem, hx_neg⟩, rfl⟩)
            exact hle1.trans hle2
          have hqmax_le_qp : q_max ≤ q_p := by
            by_contra hgt
            have hlt : q_p < q_max := not_le.mp hgt
            have hqmax_neg : (ofLex q_max).2 < 0 := by rw [← hq_max_eq']; exact hx_star_neg
            have hrec_p : g p = (g (p - 1)) ^ (a (p - 1)) - stdSum g a (p - 1) (S_r (p - 1)) (c_r (p - 1)) := by
              have := hg_rec (p - 1) (by omega); rwa [Nat.sub_add_cancel hp_pos] at this
            have hpow0 : coeffL ((g (p - 1)) ^ (a (p - 1))) q_max = 0 := by
              by_contra hne
              have hpow_mon : ((g (p - 1)) ^ (a (p - 1))).Monic := (hg_mon (p - 1) (by omega)).pow _
              have hpow_deg : ((g (p - 1)) ^ (a (p - 1))).natDegree = degRadix a p := by
                rw [(hg_mon (p - 1) (by omega)).natDegree_pow, hg_deg (p - 1) (by omega)]
                have hp_eq : p - 1 + 1 = p := by omega
                rw [← hp_eq]; change a (p - 1) * degRadix a (p - 1) = degRadix a (p - 1) * a (p - 1); ring
              have hle := gapL_le_sub_of_mem_negSuppL hpow_mon.ne_zero
                ((mem_negSuppL_iff _ _).mpr ⟨hne, hqmax_neg⟩)
              rw [gapL_pow (hg_mon (p - 1) (by omega)) (ha_pos (p - 1) (by omega)),
                topL_of_monic hpow_mon, hpow_deg] at hle
              have hlt2 : mkIdx (degRadix a p) 0 - q_max < mkIdx (degRadix a p) 0 - q_p :=
                sub_lt_sub_left hlt _
              rw [hqp_eq, sub_sub_cancel] at hlt2
              exact not_lt_of_ge hle (lt_trans (WithTop.coe_lt_coe.mpr hlt2) hp_lt_prev)
            have hstd_qmax : coeffL (stdSum g a (p - 1) (S_r (p - 1)) (c_r (p - 1))) q_max =
                c_r (p - 1) x_star := by
              rw [coeffL_stdSum_eq_sum, Finset.sum_eq_single x_star]
              · obtain ⟨hbm, hbd⟩ := bStd_monic_and_deg (fun l hl => ha_pos l (by omega))
                  (fun l hl => hg_mon l (by omega)) (fun l hl => hg_deg l (by omega))
                  (hS_spec (p - 1) (by omega) x_star hx_star_mem).2.1
                rw [← hq_max_eq']
                have htop1 := (coeffL_T_mul_monic_top hbm x_star.1).1
                rw [hbd] at htop1
                change c_r (p - 1) x_star * coeffL (Polynomial.C (LaurentPolynomial.T x_star.1) *
                  bStd g a (p - 1) x_star.2) (mkIdx x_star.2 x_star.1) = _
                rw [htop1, mul_one]
              · intro y hy hne_y
                by_cases hy_neg : y.1 < 0
                · obtain ⟨hbm, hbd⟩ := bStd_monic_and_deg (fun l hl => ha_pos l (by omega))
                    (fun l hl => hg_mon l (by omega)) (fun l hl => hg_deg l (by omega))
                    (hS_spec (p - 1) (by omega) y hy).2.1
                  have hyle : mkIdx y.2 y.1 ≤ q_max :=
                    Finset.le_max' T_img _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hy_neg⟩, rfl⟩)
                  have hylt : mkIdx y.2 y.1 < q_max := lt_of_le_of_ne hyle (fun heq => hne_y (by
                    rw [← hq_max_eq'] at heq
                    have h1 := congrArg (fun z => (ofLex z).1) heq
                    have h2 := congrArg (fun z => (ofLex z).2) heq
                    dsimp [mkIdx] at h1 h2
                    exact Prod.ext h2 (by exact_mod_cast h1)))
                  have h0 : coeffL (stdMon g a (p - 1) y.1 y.2) q_max = 0 := by
                    by_contra hc
                    have hle := (coeffL_T_mul_monic_top hbm y.1).2 q_max ((mem_suppL_iff _ _).mpr hc)
                    rw [hbd] at hle
                    exact not_lt_of_ge hle hylt
                  rw [h0, mul_zero]
                · have hγ_le : ∀ l ≤ p - 1, (γ : WithTop MonIdx) ≤ gapL (g l) := fun l hl =>
                    (le_of_lt hp_lt_prev).trans (hchain l (p - 1) hl (by omega))
                  have h0 := coeffL_pos_stdMon_zero (fun l hl => ha_pos l (by omega))
                    (fun l hl => hg_mon l (by omega)) (fun l hl => hg_deg l (by omega))
                    hγ_le (not_lt.mp hy_neg) (hS_spec (p - 1) (by omega) y hy).2.1 hqmax_neg
                    (by rw [Nat.sub_add_cancel hp_pos, ← hqp_eq]; exact le_of_lt hlt)
                  rw [h0, mul_zero]
              · intro hnot; exact absurd hx_star_mem hnot
            have hgp_qmax : coeffL (g p) q_max ≠ 0 := by
              rw [hrec_p, coeffL_sub, hpow0, hstd_qmax, zero_sub, neg_ne_zero]
              exact (hS_spec (p - 1) (by omega) x_star hx_star_mem).1
            have hle_top := le_topNegL hgp_not_poly ((mem_negSuppL_iff _ _).mpr ⟨hgp_qmax, hqmax_neg⟩)
            exact not_lt_of_ge hle_top hlt
          exact ⟨x_star, hx_star_mem, hx_star_neg, hq_max_eq'.trans (le_antisymm hqmax_le_qp hqp_le_qmax)⟩
        obtain ⟨x_star, hx_star_mem, hx_star_neg, hqp_star⟩ := hex_star
        have hx_star_deg : x_star.2 < degRadix a p := by
          have := (hS_spec (p - 1) (by omega) x_star hx_star_mem).2.1
          rwa [Nat.sub_add_cancel hp_pos] at this
        have hx_star_zgt : m p < zDegStd n m a (p - 1) x_star.1 x_star.2 := by
          have := hS_gt (p - 1) (by omega) x_star hx_star_mem
          rwa [Nat.sub_add_cancel hp_pos] at this
        -- Step 2: Analyze g (k + 1) = (g k) ^ (a k) - stdSum g a k (S_r k) (c_r k) at μ_* = topL - γ!
        set μ_star : MonIdx := mkIdx (degRadix a (k + 1)) 0 - γ
        have hD_le : degRadix a p ≤ degRadix a (k + 1) :=
          degRadix_mono ha_pos p (k + 1) (by omega) (by omega)
        set idx_crit : ℕ := x_star.2 + (degRadix a (k + 1) - degRadix a p)
        have hμ_eq : μ_star = mkIdx idx_crit x_star.1 := by
          have hγ_eq : γ = mkIdx (degRadix a p) 0 - mkIdx x_star.2 x_star.1 := by
            rw [hqp_star, hqp_eq]; abel
          dsimp only [μ_star]
          rw [hγ_eq]
          apply ofLex.injective; ext
          · change (degRadix a (k + 1) : ℤ) - ((degRadix a p : ℤ) - (x_star.2 : ℤ)) = (idx_crit : ℤ)
            dsimp only [idx_crit]; omega
          · change (0 : ℤ) - (0 - x_star.1) = x_star.1; ring
        have hμ_neg : (ofLex μ_star).2 < 0 := by rw [hμ_eq]; exact hx_star_neg
        have hγ_all_le : ∀ l ≤ k, (γ : WithTop MonIdx) ≤ gapL (g l) := fun l hl =>
          hgap_k ▸ hchain l k hl (le_refl k)
        set S_neg_k := (S_r k).filter fun y => y.1 < 0
        by_cases hgt_ex : ∃ y ∈ S_neg_k, μ_star < mkIdx y.2 y.1
        · -- Subcase 1: max negative k-standard monomial > μ_* survives in g (k + 1)!
          have hSneg_ne : S_neg_k.Nonempty := by obtain ⟨y, hy, _⟩ := hgt_ex; exact ⟨y, hy⟩
          set T_img := S_neg_k.image fun y => mkIdx y.2 y.1
          set q_max := T_img.max' (hSneg_ne.image _)
          obtain ⟨y_max, hy_max_f, hqmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem T_img (hSneg_ne.image _))
          have hqmax_eq' : mkIdx y_max.2 y_max.1 = q_max := hqmax_eq
          have hy_max_mem : y_max ∈ S_r k := (Finset.mem_filter.mp hy_max_f).1
          have hy_max_neg : y_max.1 < 0 := (Finset.mem_filter.mp hy_max_f).2
          have hμ_lt_qmax : μ_star < q_max := by
            obtain ⟨y, hy, hlt⟩ := hgt_ex
            exact lt_of_lt_of_le hlt (Finset.le_max' T_img _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
          have hqmax_neg : (ofLex q_max).2 < 0 := by rw [← hqmax_eq']; exact hy_max_neg
          have hpow_k_zero : coeffL ((g k) ^ (a k)) q_max = 0 := by
            by_contra hne
            have hpow_mon : ((g k) ^ (a k)).Monic := hgk_mon.pow (a k)
            have hpow_deg : ((g k) ^ (a k)).natDegree = degRadix a (k + 1) := by
              rw [hgk_mon.natDegree_pow, hg_deg k (by omega)]
              change a k * degRadix a k = degRadix a k * a k; ring
            have hle := gapL_le_sub_of_mem_negSuppL hpow_mon.ne_zero
              ((mem_negSuppL_iff _ _).mpr ⟨hne, hqmax_neg⟩)
            rw [gapL_pow hgk_mon (ha_pos k hks), hgap_k, topL_of_monic hpow_mon, hpow_deg,
              WithTop.coe_le_coe] at hle
            have hlt2 : mkIdx (degRadix a (k + 1)) 0 - q_max < mkIdx (degRadix a (k + 1)) 0 - μ_star :=
              sub_lt_sub_left hμ_lt_qmax _
            have hsub_μ : mkIdx (degRadix a (k + 1)) 0 - μ_star = γ := by dsimp only [μ_star]; abel
            rw [hsub_μ] at hlt2
            exact not_lt_of_ge hle hlt2
          have hstd_k_qmax : coeffL (stdSum g a k (S_r k) (c_r k)) q_max = c_r k y_max := by
            rw [coeffL_stdSum_eq_sum, Finset.sum_eq_single y_max]
            · obtain ⟨hbm, hbd⟩ := bStd_monic_and_deg (fun l hl => ha_pos l (by omega))
                (fun l hl => hg_mon l (by omega)) (fun l hl => hg_deg l (by omega))
                (hS_spec k hks y_max hy_max_mem).2.1
              rw [← hqmax_eq']
              have htop1 := (coeffL_T_mul_monic_top hbm y_max.1).1
              rw [hbd] at htop1
              change c_r k y_max * coeffL (Polynomial.C (LaurentPolynomial.T y_max.1) *
                bStd g a k y_max.2) (mkIdx y_max.2 y_max.1) = _
              rw [htop1, mul_one]
            · intro y hy hne_y
              by_cases hy_neg : y.1 < 0
              · obtain ⟨hbm, hbd⟩ := bStd_monic_and_deg (fun l hl => ha_pos l (by omega))
                  (fun l hl => hg_mon l (by omega)) (fun l hl => hg_deg l (by omega))
                  (hS_spec k hks y hy).2.1
                have hyle : mkIdx y.2 y.1 ≤ q_max :=
                  Finset.le_max' T_img _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hy_neg⟩, rfl⟩)
                have hylt : mkIdx y.2 y.1 < q_max := lt_of_le_of_ne hyle (fun heq => hne_y (by
                  rw [← hqmax_eq'] at heq
                  have h1 := congrArg (fun z => (ofLex z).1) heq
                  have h2 := congrArg (fun z => (ofLex z).2) heq
                  dsimp [mkIdx] at h1 h2
                  exact Prod.ext h2 (by exact_mod_cast h1)))
                have h0 : coeffL (stdMon g a k y.1 y.2) q_max = 0 := by
                  by_contra hc
                  have hle := (coeffL_T_mul_monic_top hbm y.1).2 q_max ((mem_suppL_iff _ _).mpr hc)
                  rw [hbd] at hle
                  exact not_lt_of_ge hle hylt
                rw [h0, mul_zero]
              · have h0 := coeffL_pos_stdMon_zero (fun l hl => ha_pos l (by omega))
                  (fun l hl => hg_mon l (by omega)) (fun l hl => hg_deg l (by omega))
                  hγ_all_le (not_lt.mp hy_neg) (hS_spec k hks y hy).2.1 hqmax_neg (le_of_lt hμ_lt_qmax)
                rw [h0, mul_zero]
            · intro hnot; exact absurd hy_max_mem hnot
          have hgk1_qmax : coeffL (g (k + 1)) q_max ≠ 0 := by
            rw [hg_rec k hks, coeffL_sub, hpow_k_zero, hstd_k_qmax, zero_sub, neg_ne_zero]
            exact (hS_spec k hks y_max hy_max_mem).1
          have hle := gapL_le_sub_of_mem_negSuppL (hg_mon (k + 1) (by omega)).ne_zero
            ((mem_negSuppL_iff _ _).mpr ⟨hgk1_qmax, hqmax_neg⟩)
          rw [topL_of_monic (hg_mon (k + 1) (by omega)), hg_deg (k + 1) (by omega)] at hle
          rw [hgap_k]
          refine hle.trans (WithTop.coe_le_coe.mpr ?_)
          have hsub_μ : mkIdx (degRadix a (k + 1)) 0 - μ_star = γ := by dsimp only [μ_star]; abel
          rw [← hsub_μ]
          exact sub_le_sub_left (le_of_lt hμ_lt_qmax) _
        · -- Subcase 2: every negative k-standard monomial in S_r k has top < μ_*, so μ_* survives!
          push Not at hgt_ex
          -- Show no y ∈ S_neg_k has mkIdx y.2 y.1 = μ_* via telescoping z-degree!
          have hlt_all : ∀ y ∈ S_neg_k, mkIdx y.2 y.1 < μ_star := by
            intro y hy
            refine lt_of_le_of_ne (hgt_ex y hy) ?_
            intro heq
            rw [hμ_eq] at heq
            have hy1 : y.1 = x_star.1 := congrArg (fun z => (ofLex z).2) heq
            have hy2 : y.2 = idx_crit := by
              have h1 := congrArg (fun z => (ofLex z).1) heq
              dsimp [mkIdx] at h1; exact_mod_cast h1
            -- Compute digits of idx_crit
            set e_crit : ℕ → ℕ := fun l => if l < p then digitRadix a x_star.2 l else a l - 1
            have he_lt : ∀ l < k + 1, e_crit l < a l := by
              intro l hl
              dsimp only [e_crit]
              split_ifs
              · exact digitRadix_lt (ha_pos l (by omega)) _
              · have := ha_pos l (by omega); omega
            have hsum_crit : ∑ l ∈ Finset.range (k + 1), e_crit l * degRadix a l = idx_crit := by
              have hsplit : Finset.range (k + 1) = Finset.range p ∪ Finset.Icc p k := by
                ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
              rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
                rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega)]
              have hlo : ∑ l ∈ Finset.range p, e_crit l * degRadix a l = x_star.2 := by
                have hc : ∑ l ∈ Finset.range p, e_crit l * degRadix a l =
                    ∑ l ∈ Finset.range p, digitRadix a x_star.2 l * degRadix a l :=
                  Finset.sum_congr rfl (fun l hl => by simp [e_crit, Finset.mem_range.mp hl])
                rw [hc]
                exact sum_digitRadix_mul (fun l hl => ha_pos l (by omega)) x_star.2 hx_star_deg
              have hhi : ∑ l ∈ Finset.Icc p k, e_crit l * degRadix a l = degRadix a (k + 1) - degRadix a p := by
                have hc : ∑ l ∈ Finset.Icc p k, e_crit l * degRadix a l =
                    ∑ l ∈ Finset.Icc p k, (a l - 1) * degRadix a l :=
                  Finset.sum_congr rfl (fun l hl => by
                    have hge : ¬ l < p := by have := (Finset.mem_Icc.mp hl).1; omega
                    simp [e_crit, hge])
                rw [hc]
                exact sum_pred_mul_degRadix hp_spec.1 (fun l hl => ha_pos l (by omega))
              rw [hlo, hhi]
            have hdig_crit := (digitRadix_of_sum (fun l hl => ha_pos l (by omega)) he_lt).2
            rw [hsum_crit] at hdig_crit
            have hzdeg_crit : zDegStd n m a k y.1 y.2 =
                zDegStd n m a (p - 1) x_star.1 x_star.2 +
                  ∑ l ∈ Finset.Icc p k, ((a l : ℤ) - 1) * m l := by
              rw [hy1, hy2]
              unfold zDegStd
              have hsplit : Finset.range (k + 1) = Finset.range p ∪ Finset.Icc p k := by
                ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
              rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
                rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega), Nat.sub_add_cancel hp_pos]
              have hlo : ∑ l ∈ Finset.range p, (digitRadix a idx_crit l : ℤ) * m l =
                  ∑ l ∈ Finset.range p, (digitRadix a x_star.2 l : ℤ) * m l := by
                apply Finset.sum_congr rfl; intro l hl
                have hlp : l < p := Finset.mem_range.mp hl
                rw [hdig_crit l (by omega)]; simp [e_crit, hlp]
              have hhi : ∑ l ∈ Finset.Icc p k, (digitRadix a idx_crit l : ℤ) * m l =
                  ∑ l ∈ Finset.Icc p k, ((a l : ℤ) - 1) * m l := by
                apply Finset.sum_congr rfl; intro l hl
                have hl1 := (Finset.mem_Icc.mp hl).1
                have hl2 := (Finset.mem_Icc.mp hl).2
                rw [hdig_crit l (by omega)]
                have hnl : ¬ l < p := by omega
                simp only [e_crit, if_neg hnl]
                have ha1 := ha_pos l (by omega)
                rw [Nat.cast_sub ha1, Nat.cast_one]
              rw [hlo, hhi]; ring
            have hgt_ak := telescoping_zdeg_gt hp_spec.1 (fun l hl1 hl2 => hm_step l (by omega)) hx_star_zgt
            have hle_ak := (hS_spec k hks y (Finset.mem_filter.mp hy).1).2.2
            omega
          -- Therefore coeffL (stdSum g a k (S_r k) (c_r k)) μ_* = 0!
          have hstd_μ0 : coeffL (stdSum g a k (S_r k) (c_r k)) μ_star = 0 := by
            rw [coeffL_stdSum_eq_sum]
            apply Finset.sum_eq_zero; intro y hy
            by_cases hy_neg : y.1 < 0
            · obtain ⟨hbm, hbd⟩ := bStd_monic_and_deg (fun l hl => ha_pos l (by omega))
                (fun l hl => hg_mon l (by omega)) (fun l hl => hg_deg l (by omega))
                (hS_spec k hks y hy).2.1
              have hylt := hlt_all y (Finset.mem_filter.mpr ⟨hy, hy_neg⟩)
              have h0 : coeffL (stdMon g a k y.1 y.2) μ_star = 0 := by
                by_contra hc
                have hle := (coeffL_T_mul_monic_top hbm y.1).2 μ_star ((mem_suppL_iff _ _).mpr hc)
                rw [hbd] at hle
                exact not_lt_of_ge hle hylt
              rw [h0, mul_zero]
            · have h0 := coeffL_pos_stdMon_zero (fun l hl => ha_pos l (by omega))
                (fun l hl => hg_mon l (by omega)) (fun l hl => hg_deg l (by omega))
                hγ_all_le (not_lt.mp hy_neg) (hS_spec k hks y hy).2.1 hμ_neg le_rfl
              rw [h0, mul_zero]
          -- And coeffL ((g k) ^ (a k)) μ_* ≠ 0 by pow_topNegL_and_coeff!
          have hpow_μ_ne : coeffL ((g k) ^ (a k)) μ_star ≠ 0 := by
            obtain ⟨_, hcoeff⟩ := pow_topNegL_and_coeff hgk_mon hk_poly (a k) (ha_pos k hks)
            have hμ_pow : (a k - 1) • topL (g k) hgk_mon.ne_zero + topNegL (g k) hk_poly = μ_star := by
              have htop_k : topL (g k) hgk_mon.ne_zero = mkIdx (degRadix a k) 0 := by
                rw [topL_of_monic hgk_mon, hg_deg k (by omega)]
              have ha_top : a k • topL (g k) hgk_mon.ne_zero = mkIdx (degRadix a (k + 1)) 0 := by
                rw [htop_k]
                apply ofLex.injective; ext
                · change a k • (degRadix a k : ℤ) = (degRadix a k * a k : ℕ)
                  simp [nsmul_eq_mul, mul_comm]
                · simp [mkIdx]
              have hsub_eq : (a k - 1) • topL (g k) hgk_mon.ne_zero + topL (g k) hgk_mon.ne_zero =
                  a k • topL (g k) hgk_mon.ne_zero := by
                rw [← succ_nsmul, Nat.sub_add_cancel (ha_pos k hks)]
              dsimp only [μ_star, γ]
              rw [← ha_top, ← hsub_eq]; abel
            rw [← hμ_pow, hcoeff]
            exact mul_ne_zero (Nat.cast_ne_zero.mpr (by have := ha_pos k hks; omega))
              ((mem_negSuppL_iff _ _).mp (topNegL_mem (g k) hk_poly)).1
          have hgk1_μ : coeffL (g (k + 1)) μ_star ≠ 0 := by
            rw [hg_rec k hks, coeffL_sub, hstd_μ0, sub_zero]; exact hpow_μ_ne
          have hle := gapL_le_sub_of_mem_negSuppL (hg_mon (k + 1) (by omega)).ne_zero
            ((mem_negSuppL_iff _ _).mpr ⟨hgk1_μ, hμ_neg⟩)
          rw [topL_of_monic (hg_mon (k + 1) (by omega)), hg_deg (k + 1) (by omega)] at hle
          have hsub_μ : mkIdx (degRadix a (k + 1)) 0 - μ_star = γ := by dsimp only [μ_star]; abel
          rw [hsub_μ] at hle
          rw [hgap_k]
          exact hle
  -- Downward chain from gapL (g (s + 1)) = ⊤ gives IsPolyL (g k) for all k ≤ s!
  intro k hks
  have hle_top : gapL (g (s + 1)) ≤ gapL (g k) := by
    have hchain : ∀ r, k + r ≤ s + 1 → gapL (g (k + r)) ≤ gapL (g k) := by
      intro r; induction r with
      | zero => intro _; exact le_rfl
      | succ r ihr =>
        intro hr
        exact (hmono (k + r) (by omega)).trans (ihr (by omega))
    have := hchain (s + 1 - k) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at this
  rw [gapL_eq_top_of_isPolyL hgs1_poly, top_le_iff] at hle_top
  exact isPolyL_of_gapL_eq_top (hg_mon k (by omega)).ne_zero hle_top

/-! ### Part 6: Tower construction, `ams_divisibility`, and `rectify_smooth_curve_to_line` -/

private lemma intDegree_nonneg_of_isPolyL {f₀ g₀ : Polynomial ℂ} (hf₀ : f₀ ≠ 0)
    {h : LPoly} (hpoly : IsPolyL h) (hne : evL f₀ g₀ hf₀ h ≠ 0) :
    0 ≤ (evL f₀ g₀ hf₀ h).intDegree := by
  set P : A := ∑ j ∈ h.support, ∑ i ∈ (h.coeff j).coeff.support,
    C ((h.coeff j).coeff i) * X 0 ^ i.toNat * X 1 ^ j
  have htoL : toL P = h := by
    apply Polynomial.ext; intro j
    ext i
    have hcoeff_P : ∀ (j₀ : ℕ) (i₀ : ℤ),
        ((toL P).coeff j₀).coeff i₀ = (h.coeff j₀).coeff i₀ := by
      intro j₀ i₀
      have hsingle_T : ∀ (k : ℕ) (c : ℂ),
          toL (C c * X 0 ^ k * X 1 ^ j₀) =
            Polynomial.monomial j₀ (LaurentPolynomial.C c * LaurentPolynomial.T (k : ℤ)) := by
        intro k c
        simp only [toL, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
        have hTpow : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ) ^ k = LaurentPolynomial.T (k : ℤ) := by
          induction k with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, ihm, ← LaurentPolynomial.T_add]
            congr 1
        rw [hTpow]
      dsimp only [P]
      rw [map_sum]
      have hsum_coeff : ∀ (s : Finset ℕ) (F : ℕ → LPoly),
          ((∑ x ∈ s, F x).coeff j₀).coeff i₀ = ∑ x ∈ s, ((F x).coeff j₀).coeff i₀ := by
        intro s F; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add]
          change ((F a).coeff j₀).coeff i₀ + ((∑ x ∈ s, F x).coeff j₀).coeff i₀ = _
          rw [ih]
      have hsum_coeffZ : ∀ (s : Finset ℤ) (F : ℤ → LPoly),
          ((∑ x ∈ s, F x).coeff j₀).coeff i₀ = ∑ x ∈ s, ((F x).coeff j₀).coeff i₀ := by
        intro s F; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add]
          change ((F a).coeff j₀).coeff i₀ + ((∑ x ∈ s, F x).coeff j₀).coeff i₀ = _
          rw [ih]
      rw [hsum_coeff]
      have hterm : ∀ j₁ ∈ h.support,
          ((toL (∑ i₁ ∈ (h.coeff j₁).coeff.support,
            C ((h.coeff j₁).coeff i₁) * X 0 ^ i₁.toNat * X 1 ^ j₁)).coeff j₀).coeff i₀ =
          if j₁ = j₀ then (h.coeff j₀).coeff i₀ else 0 := by
        intro j₁ _
        rw [map_sum, hsum_coeffZ]
        have hinner : ∀ i₁ ∈ (h.coeff j₁).coeff.support,
            ((toL (C ((h.coeff j₁).coeff i₁) * X 0 ^ i₁.toNat * X 1 ^ j₁)).coeff j₀).coeff i₀ =
            if j₁ = j₀ ∧ i₁ = i₀ then (h.coeff j₁).coeff i₁ else 0 := by
          intro i₁ hi₁
          have hi₁_nn : 0 ≤ i₁ := by
            by_contra hlt
            exact (Finsupp.mem_support_iff.mp hi₁) (hpoly j₁ i₁ (by omega))
          have hTpow : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ) ^ i₁.toNat =
              LaurentPolynomial.T i₁ := by
            have h1 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℂ) ^ i₁.toNat =
                LaurentPolynomial.T (i₁.toNat : ℤ) := by
              induction i₁.toNat with
              | zero => simp
              | succ m ihm => rw [pow_succ, ihm, ← LaurentPolynomial.T_add]; congr 1
            rw [h1, Int.toNat_of_nonneg hi₁_nn]
          have heq_m : toL (C ((h.coeff j₁).coeff i₁) * X 0 ^ i₁.toNat * X 1 ^ j₁) =
              Polynomial.monomial j₁ (LaurentPolynomial.C ((h.coeff j₁).coeff i₁) * LaurentPolynomial.T i₁) := by
            simp only [toL, map_mul, map_pow, eval₂Hom_C, eval₂Hom_X', RingHom.comp_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            rw [← Polynomial.C_pow, hTpow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
          rw [heq_m, Polynomial.coeff_monomial]
          by_cases hj : j₁ = j₀
          · subst hj
            rw [Finsupp.single_eq_same]
            have hsingle : (LaurentPolynomial.C ((h.coeff j₁).coeff i₁) * LaurentPolynomial.T i₁).coeff =
                Finsupp.single i₁ ((h.coeff j₁).coeff i₁) := by
              rw [← LaurentPolynomial.single_eq_C_mul_T]; rfl
            rw [hsingle, Finsupp.single_apply]
            by_cases hi : i₁ = i₀ <;> simp [hi]
          · rw [Finsupp.single_eq_of_ne (Ne.symm hj), if_neg (fun h => hj h.1)]; rfl
        rw [Finset.sum_congr rfl hinner]
        by_cases hj : j₁ = j₀
        · subst hj
          rw [if_pos rfl]
          by_cases hi₀ : i₀ ∈ (h.coeff j₁).coeff.support
          · rw [Finset.sum_eq_single i₀]
            · simp
            · intro i₁ _ hne; simp [hne]
            · intro hnot; exact absurd hi₀ hnot
          · rw [Finset.sum_eq_zero (fun i₁ hi₁ => by
                have hne : i₁ ≠ i₀ := fun heq => hi₀ (heq ▸ hi₁)
                simp [hne]), Finsupp.notMem_support_iff.mp hi₀]
        · rw [if_neg hj]
          apply Finset.sum_eq_zero; intro i₁ _; simp [hj]
      rw [Finset.sum_congr rfl hterm]
      by_cases hj₀ : j₀ ∈ h.support
      · rw [Finset.sum_eq_single j₀]
        · simp
        · intro j₁ _ hne; rw [if_neg hne]
        · intro hnot; exact absurd hj₀ hnot
      · rw [Finset.sum_eq_zero (fun j₁ hj₁ => by
            have hne : j₁ ≠ j₀ := fun heq => hj₀ (heq ▸ hj₁)
            rw [if_neg hne]), Polynomial.notMem_support_iff.mp hj₀]; rfl
    exact hcoeff_P j i
  rw [← htoL, evL_toL, RatFunc.intDegree_polynomial]
  exact Nat.cast_nonneg _

private lemma poly_rem_mod_monic {f₀ g₀ : Polynomial ℂ} (hf₀ : f₀ ≠ 0)
    {H₀ : LPoly} (hH₀_mon : H₀.Monic) (hH₀_poly : IsPolyL H₀) (hH₀_ev : evL f₀ g₀ hf₀ H₀ = 0)
    (W : LPoly) (hW_poly : IsPolyL W) :
    ∃ W_rem : LPoly, IsPolyL W_rem ∧ (W_rem = 0 ∨ W_rem.natDegree < H₀.natDegree) ∧
      evL f₀ g₀ hf₀ W_rem = evL f₀ g₀ hf₀ W := by
  suffices hind : ∀ N : ℕ, ∀ W : LPoly, W.natDegree ≤ N → IsPolyL W →
      ∃ W_rem : LPoly, IsPolyL W_rem ∧ (W_rem = 0 ∨ W_rem.natDegree < H₀.natDegree) ∧
        evL f₀ g₀ hf₀ W_rem = evL f₀ g₀ hf₀ W from
    hind W.natDegree W le_rfl hW_poly
  intro N
  induction N with
  | zero =>
    intro W hW_le hW_poly
    by_cases hH0 : H₀.natDegree = 0
    · have hH1 : H₀ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hH₀_mon hH0
      rw [hH1, map_one] at hH₀_ev
      exact absurd hH₀_ev one_ne_zero
    · exact ⟨W, hW_poly, Or.inr (by omega), rfl⟩
  | succ N ih =>
    intro W hW_le hW_poly
    by_cases hlt : W = 0 ∨ W.natDegree < H₀.natDegree
    · exact ⟨W, hW_poly, hlt, rfl⟩
    · push Not at hlt
      by_cases hleN : W.natDegree ≤ N
      · exact ih W hleN hW_poly
      · have hW_deg : W.natDegree = N + 1 := by omega
        set q : LaurentPolynomial ℂ := W.coeff (N + 1)
        set k : ℕ := N + 1 - H₀.natDegree
        set W' : LPoly := W - Polynomial.C q * Polynomial.X ^ k * H₀
        have hW'_poly : IsPolyL W' :=
          isPolyL_sub hW_poly (isPolyL_mul (isPolyL_mul (isPolyL_C_laurent (fun i hi => hW_poly (N + 1) i hi))
            (isPolyL_pow isPolyL_X k)) hH₀_poly)
        have hW'_ev : evL f₀ g₀ hf₀ W' = evL f₀ g₀ hf₀ W := by
          dsimp only [W']; rw [map_sub, map_mul, hH₀_ev, mul_zero, sub_zero]
        have hW'_le : W'.natDegree ≤ N := by
          have hsub_le : W'.natDegree ≤ N + 1 := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (le_of_eq hW_deg) ?_)
            refine Polynomial.natDegree_mul_le.trans ?_
            have h1 : (Polynomial.C q * Polynomial.X ^ k).natDegree ≤ k := by
              refine Polynomial.natDegree_mul_le.trans ?_
              rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
            omega
          by_cases h0 : W' = 0
          · rw [h0, Polynomial.natDegree_zero]; omega
          · have hne : W'.natDegree ≠ N + 1 := by
              intro heq
              have hlc : W'.coeff (N + 1) ≠ 0 := by rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
              apply hlc
              dsimp only [W']
              rw [Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
              have hXk : (Polynomial.X ^ k * H₀).coeff (N + 1) = 1 := by
                rw [mul_comm, Polynomial.coeff_mul_X_pow']
                have hk_le : k ≤ N + 1 := by omega
                rw [if_pos hk_le, show N + 1 - k = H₀.natDegree by omega, ← Polynomial.leadingCoeff,
                  hH₀_mon.leadingCoeff]
              rw [hXk, mul_one, sub_self]
            omega
        obtain ⟨W_rem, hrem_poly, hrem_lt, hrem_ev⟩ := ih W' hW'_le hW'_poly
        exact ⟨W_rem, hrem_poly, hrem_lt, hrem_ev.trans hW'_ev⟩

private lemma exists_full_tower {f₀ g₀ : Polynomial ℂ} (hf₀ : 0 < f₀.natDegree) (hg₀ : 0 < g₀.natDegree)
    {R : A} (hR : eval₂Hom Polynomial.C ![f₀, g₀] R = Polynomial.X)
    (hf₀_ne : f₀ ≠ 0) (hg₀_ne : g₀ ≠ 0) :
    ∃ (s : ℕ) (g : ℕ → LPoly) (m : ℕ → ℤ) (d a : ℕ → ℕ)
      (S_r : ℕ → Finset (ℤ × ℕ)) (c_r : ℕ → ℤ × ℕ → ℂ),
      g 0 = Polynomial.X ∧ m 0 = (g₀.natDegree : ℤ) ∧
      d s = 1 ∧
      (∀ l ≤ s, 0 < d l) ∧
      (d 0 = Nat.gcd f₀.natDegree (m 0).natAbs ∧ a 0 = f₀.natDegree / d 0) ∧
      (∀ l < s, d (l + 1) = Nat.gcd (d l) (m (l + 1)).natAbs ∧ a (l + 1) = d l / d (l + 1) ∧
        d (l + 1) < d l) ∧
      (∀ l ≤ s + 1, (g l).Monic ∧ (g l).natDegree = degRadix a l) ∧
      (∀ l ≤ s, evL f₀ g₀ hf₀_ne (g l) ≠ 0 ∧ (evL f₀ g₀ hf₀_ne (g l)).intDegree = m l) ∧
      (∀ l ≤ s, g (l + 1) = (g l) ^ (a l) - stdSum g a l (S_r l) (c_r l)) ∧
      (∀ l ≤ s, ∀ x ∈ S_r l, c_r l x ≠ 0 ∧ x.2 < degRadix a (l + 1) ∧
        zDegStd f₀.natDegree m a l x.1 x.2 ≤ (a l : ℤ) * m l) ∧
      (∀ l < s, ∀ x ∈ S_r l, m (l + 1) < zDegStd f₀.natDegree m a l x.1 x.2) ∧
      (∀ l < s, m (l + 1) < (a l : ℤ) * m l) ∧
      g (s + 1) = toL (curveResultant f₀ g₀) ∧
      IsPolyL (g (s + 1)) ∧ evL f₀ g₀ hf₀_ne (g (s + 1)) = 0 := by
  classical
  -- Extend initial tower by strong induction on D = d k
  suffices hext : ∀ D : ℕ, ∀ (k : ℕ) (g : ℕ → LPoly) (m : ℕ → ℤ) (d a : ℕ → ℕ)
      (S_r : ℕ → Finset (ℤ × ℕ)) (c_r : ℕ → ℤ × ℕ → ℂ),
      d k = D →
      g 0 = Polynomial.X → m 0 = (g₀.natDegree : ℤ) →
      (∀ l ≤ k, 0 < d l) →
      (d 0 = Nat.gcd f₀.natDegree (m 0).natAbs ∧ a 0 = f₀.natDegree / d 0) →
      (∀ l < k, d (l + 1) = Nat.gcd (d l) (m (l + 1)).natAbs ∧ a (l + 1) = d l / d (l + 1) ∧
        d (l + 1) < d l) →
      (∀ l ≤ k, (g l).Monic ∧ (g l).natDegree = degRadix a l) →
      (∀ l ≤ k, evL f₀ g₀ hf₀_ne (g l) ≠ 0 ∧ (evL f₀ g₀ hf₀_ne (g l)).intDegree = m l) →
      (∀ l < k, g (l + 1) = (g l) ^ (a l) - stdSum g a l (S_r l) (c_r l)) →
      (∀ l < k, ∀ x ∈ S_r l, c_r l x ≠ 0 ∧ x.2 < degRadix a (l + 1) ∧
        zDegStd f₀.natDegree m a l x.1 x.2 ≤ (a l : ℤ) * m l) →
      (∀ l < k, ∀ x ∈ S_r l, m (l + 1) < zDegStd f₀.natDegree m a l x.1 x.2) →
      (∀ l < k, m (l + 1) < (a l : ℤ) * m l) →
      ∃ (s : ℕ) (g' : ℕ → LPoly) (m' : ℕ → ℤ) (d' a' : ℕ → ℕ)
        (S_r' : ℕ → Finset (ℤ × ℕ)) (c_r' : ℕ → ℤ × ℕ → ℂ),
        g' 0 = Polynomial.X ∧ m' 0 = (g₀.natDegree : ℤ) ∧
        d' s = 1 ∧
        (∀ l ≤ s, 0 < d' l) ∧
        (d' 0 = Nat.gcd f₀.natDegree (m' 0).natAbs ∧ a' 0 = f₀.natDegree / d' 0) ∧
        (∀ l < s, d' (l + 1) = Nat.gcd (d' l) (m' (l + 1)).natAbs ∧ a' (l + 1) = d' l / d' (l + 1) ∧
          d' (l + 1) < d' l) ∧
        (∀ l ≤ s + 1, (g' l).Monic ∧ (g' l).natDegree = degRadix a' l) ∧
        (∀ l ≤ s, evL f₀ g₀ hf₀_ne (g' l) ≠ 0 ∧ (evL f₀ g₀ hf₀_ne (g' l)).intDegree = m' l) ∧
        (∀ l ≤ s, g' (l + 1) = (g' l) ^ (a' l) - stdSum g' a' l (S_r' l) (c_r' l)) ∧
        (∀ l ≤ s, ∀ x ∈ S_r' l, c_r' l x ≠ 0 ∧ x.2 < degRadix a' (l + 1) ∧
          zDegStd f₀.natDegree m' a' l x.1 x.2 ≤ (a' l : ℤ) * m' l) ∧
        (∀ l < s, ∀ x ∈ S_r' l, m' (l + 1) < zDegStd f₀.natDegree m' a' l x.1 x.2) ∧
        (∀ l < s, m' (l + 1) < (a' l : ℤ) * m' l) ∧
        g' (s + 1) = toL (curveResultant f₀ g₀) ∧
        IsPolyL (g' (s + 1)) ∧ evL f₀ g₀ hf₀_ne (g' (s + 1)) = 0 by
    set d0 := Nat.gcd f₀.natDegree g₀.natDegree
    have hd0_pos : 0 < d0 := Nat.gcd_pos_of_pos_left _ hf₀
    refine hext d0 0 (fun _ => Polynomial.X) (fun _ => (g₀.natDegree : ℤ))
      (fun _ => d0) (fun _ => f₀.natDegree / d0) (fun _ => ∅) (fun _ _ => 0)
      rfl rfl rfl (fun l hl => by omega) ⟨by simp [d0], rfl⟩
      (fun l hl => by omega)
      (fun l hl => by
        have : l = 0 := by omega
        subst this; exact ⟨Polynomial.monic_X, by simp [degRadix]⟩)
      (fun l hl => by
        have : l = 0 := by omega
        subst this
        have hX : evL f₀ g₀ hf₀_ne Polynomial.X = algebraMap (Polynomial ℂ) (RatFunc ℂ) g₀ := by
          simp [evL, Polynomial.coe_eval₂RingHom]
        rw [hX]
        exact ⟨RatFunc.algebraMap_ne_zero hg₀_ne, RatFunc.intDegree_polynomial⟩)
      (fun l hl => by omega) (fun l hl => by omega) (fun l hl => by omega) (fun l hl => by omega)
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro k g m d a S_r c_r hdk hg0 hm0 hd_pos hd0 hd_step hg_mon hg_ev hg_rec hS_spec hS_gt hm_step
    have hD_pos : 0 < D := hdk ▸ hd_pos k (le_refl k)
    by_cases hD1 : D = 1
    · have hdk1 : d k = 1 := hdk.trans hD1
      obtain ⟨Sk, ck, hH₀_mon, hH₀_deg, hH₀_poly, hSk, hH₀_eq⟩ :=
        tower_step_eq_one hf₀ hg₀ hd_pos hd0 (fun l hl => ⟨(hd_step l hl).1, (hd_step l hl).2.1⟩)
          hdk1 (fun l hl => (hg_mon l hl).1) (fun l hl => (hg_mon l hl).2) hf₀_ne hg₀_ne
          (fun l hl => (hg_ev l hl).1) (fun l hl => (hg_ev l hl).2)
      set g' : ℕ → LPoly := fun l => if l ≤ k then g l else toL (curveResultant f₀ g₀)
      set S_r' : ℕ → Finset (ℤ × ℕ) := fun l => if l < k then S_r l else Sk
      set c_r' : ℕ → ℤ × ℕ → ℂ := fun l => if l < k then c_r l else ck
      have hstd_eq : ∀ l ≤ k, ∀ S c, stdSum g' a l S c = stdSum g a l S c := by
        intro l hl S c
        unfold stdSum stdMon bStd
        apply Finset.sum_congr rfl; intro x _
        congr 2
        apply Finset.prod_congr rfl; intro j hj
        have hjl : j ≤ k := by have := Finset.mem_range.mp hj; omega
        simp [g', hjl]
      have hH₀_ev : evL f₀ g₀ hf₀_ne (toL (curveResultant f₀ g₀)) = 0 := by
        rw [evL_toL]
        have h0 : eval₂Hom Polynomial.C ![f₀, g₀] (curveResultant f₀ g₀) = 0 := by
          apply Polynomial.funext; intro t
          have hφ_ev : ∀ P : A, (eval₂Hom Polynomial.C ![f₀, g₀] P).eval t = eval ![f₀.eval t, g₀.eval t] P := by
            intro P; induction P using MvPolynomial.induction_on with
            | C a => simp
            | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq]
            | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, map_mul, hp]; fin_cases i <;> simp
          rw [hφ_ev, Polynomial.eval_zero, ← evalX_eval, evalX_curveResultant hf₀ hg₀ (f₀.eval t),
            Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
          have hfu_ne : f₀ - Polynomial.C (f₀.eval t) ≠ 0 := fun h => by
            have hd : (f₀ - Polynomial.C (f₀.eval t)).natDegree = f₀.natDegree :=
              Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf₀)
            rw [h, Polynomial.natDegree_zero] at hd; omega
          exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (g₀.eval t),
            Multiset.mem_map.mpr ⟨t, (Polynomial.mem_roots hfu_ne).mpr (by simp), rfl⟩, by simp⟩
        rw [h0, map_zero]
      refine ⟨k, g', m, d, a, S_r', c_r', by simp [g', hg0], hm0, hdk1, hd_pos, hd0, hd_step,
        ?_, ?_, ?_, ?_, ?_, hm_step, by simp [g'], by simp [g', hH₀_poly], by simp [g', hH₀_ev]⟩
      · intro l hl
        by_cases hlk : l ≤ k
        · simp [g', hlk, hg_mon l hlk]
        · have heq : l = k + 1 := by omega
          subst heq; simp [g', hH₀_mon, hH₀_deg]
      · intro l hl; simp [g', hl, hg_ev l hl]
      · intro l hl
        by_cases hlt : l < k
        · have hl1 : l + 1 ≤ k := by omega
          simp only [g', S_r', c_r', if_pos hl, if_pos hl1, if_pos hlt]
          rw [hstd_eq l hl, hg_rec l hlt]
        · have heq : l = k := by omega
          subst l
          simp only [g', S_r', c_r', if_pos (le_refl k), if_neg (lt_irrefl k),
            show ¬ k + 1 ≤ k by omega, ↓reduceIte]
          rw [hstd_eq k (le_refl k), hH₀_eq]
      · intro l hl
        by_cases hlt : l < k
        · simp only [S_r', c_r', if_pos hlt]; exact hS_spec l hlt
        · have heq : l = k := by omega
          subst l; simp only [S_r', c_r', if_neg (lt_irrefl k)]; exact hSk
      · intro l hlt; simp only [S_r', if_pos hlt]; exact hS_gt l hlt
    · have hdk_gt : 1 < d k := by omega
      obtain ⟨Sk, ck, hgn_mon, hgn_deg, hgn_ne, hgn_ndvd, hgn_lt, hSk⟩ :=
        tower_step_gt_one hf₀ hg₀ hR hd_pos hd0 (fun l hl => ⟨(hd_step l hl).1, (hd_step l hl).2.1⟩)
          hdk_gt (fun l hl => (hg_mon l hl).1) (fun l hl => (hg_mon l hl).2) hf₀_ne hg₀_ne
          (fun l hl => (hg_ev l hl).1) (fun l hl => (hg_ev l hl).2)
      set g_next := (g k) ^ (a k) - stdSum g a k Sk ck
      set m_next : ℤ := (evL f₀ g₀ hf₀_ne g_next).intDegree
      set d_next : ℕ := Nat.gcd (d k) m_next.natAbs
      have hd_next_pos : 0 < d_next := Nat.gcd_pos_of_pos_left _ (hd_pos k (le_refl _))
      have hd_next_lt : d_next < d k := by
        have hle : d_next ≤ d k := Nat.le_of_dvd (hd_pos k (le_refl _)) (Nat.gcd_dvd_left _ _)
        refine lt_of_le_of_ne hle ?_
        intro heq
        apply hgn_ndvd
        have h1 : d k ∣ m_next.natAbs := heq ▸ Nat.gcd_dvd_right (d k) m_next.natAbs
        exact Int.natCast_dvd.mpr h1
      set g' : ℕ → LPoly := fun l => if l ≤ k then g l else g_next
      set m' : ℕ → ℤ := fun l => if l ≤ k then m l else m_next
      set d' : ℕ → ℕ := fun l => if l ≤ k then d l else d_next
      set a' : ℕ → ℕ := fun l => if l ≤ k then a l else d k / d_next
      set S_r' : ℕ → Finset (ℤ × ℕ) := fun l => if l < k then S_r l else Sk
      set c_r' : ℕ → ℤ × ℕ → ℂ := fun l => if l < k then c_r l else ck
      have hdegR_eq : ∀ l ≤ k + 1, degRadix a' l = degRadix a l := by
        intro l hl
        induction l with
        | zero => rfl
        | succ l ihl =>
          change degRadix a' l * a' l = degRadix a l * a l
          rw [ihl (by omega)]; simp [a', show l ≤ k by omega]
      have hdig_eq : ∀ l ≤ k, ∀ idx, digitRadix a' idx l = digitRadix a idx l := by
        intro l hl idx; unfold digitRadix; rw [hdegR_eq l (by omega)]; simp [a', hl]
      have hzdeg_eq : ∀ l ≤ k, ∀ i idx, zDegStd f₀.natDegree m' a' l i idx = zDegStd f₀.natDegree m a l i idx := by
        intro l hl i idx; unfold zDegStd; congr 1
        apply Finset.sum_congr rfl; intro j hj
        have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
        rw [hdig_eq j hjk]; simp [m', hjk]
      have hstd_eq : ∀ l ≤ k, ∀ S c, stdSum g' a' l S c = stdSum g a l S c := by
        intro l hl S c; unfold stdSum stdMon bStd
        apply Finset.sum_congr rfl; intro x _; congr 2
        apply Finset.prod_congr rfl; intro j hj
        have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
        rw [hdig_eq j hjk]; simp [g', hjk]
      refine ih d_next (by omega) (k + 1) g' m' d' a' S_r' c_r'
        (by simp [d']) (by simp [g', hg0]) (by simp [m', hm0])
        (fun l hl => by by_cases h : l ≤ k; simp [d', h, hd_pos l h]; simp [d', h, hd_next_pos])
        ⟨by simp [d', m', hd0.1], by simp [a', d', hd0.2]⟩
        (fun l hl => by
          by_cases h : l < k
          · have h1 : l ≤ k := by omega
            have h2 : l + 1 ≤ k := by omega
            simp only [d', m', a', if_pos h1, if_pos h2]
            exact hd_step l h
          · have heq : l = k := by omega
            subst l
            simp only [d', m', a', if_pos (le_refl k), show ¬ k + 1 ≤ k by omega, ↓reduceIte]
            exact ⟨by simp [d_next], by simp, hd_next_lt⟩)
        (fun l hl => by
          by_cases h : l ≤ k
          · simp only [g', if_pos h]; rw [hdegR_eq l hl]; exact hg_mon l h
          · have heq : l = k + 1 := by omega
            subst l
            simp only [g', show ¬ k + 1 ≤ k by omega, ↓reduceIte]
            rw [hdegR_eq (k + 1) (le_refl _)]
            exact ⟨hgn_mon, hgn_deg⟩)
        (fun l hl => by
          by_cases h : l ≤ k
          · simp only [g', m', if_pos h]; exact hg_ev l h
          · have heq : l = k + 1 := by omega
            subst l
            simp only [g', m', show ¬ k + 1 ≤ k by omega, ↓reduceIte]
            exact ⟨hgn_ne, rfl⟩)
        (fun l hl => by
          by_cases h : l < k
          · have h1 : l ≤ k := by omega
            have h2 : l + 1 ≤ k := by omega
            simp only [g', a', S_r', c_r', if_pos h1, if_pos h2, if_pos h]
            rw [hstd_eq l h1, hg_rec l h]
          · have heq : l = k := by omega
            subst l
            simp only [g', a', S_r', c_r', if_pos (le_refl k), show ¬ k + 1 ≤ k by omega,
              lt_irrefl k, ↓reduceIte]
            rw [hstd_eq k (le_refl k)])
        (fun l hl => by
          by_cases h : l < k
          · have h1 : l ≤ k := by omega
            simp only [S_r', c_r', a', m', if_pos h, if_pos h1]
            intro x hx
            rw [hdegR_eq (l + 1) (by omega), hzdeg_eq l h1]
            exact hS_spec l h x hx
          · have heq : l = k := by omega
            subst l
            simp only [S_r', c_r', a', m', lt_irrefl k, if_pos (le_refl k), ↓reduceIte]
            intro x hx
            rw [hdegR_eq (k + 1) (le_refl _), hzdeg_eq k (le_refl k)]
            have hxs := hSk x hx
            exact ⟨hxs.1, hxs.2.1, hxs.2.2.2⟩)
        (fun l hl => by
          by_cases h : l < k
          · have h1 : l ≤ k := by omega
            have h2 : l + 1 ≤ k := by omega
            simp only [S_r', m', if_pos h, if_pos h2]
            intro x hx
            rw [hzdeg_eq l h1]
            exact hS_gt l h x hx
          · have heq : l = k := by omega
            subst l
            simp only [S_r', m', lt_irrefl k, show ¬ k + 1 ≤ k by omega, ↓reduceIte]
            intro x hx
            rw [hzdeg_eq k (le_refl k)]
            exact (hSk x hx).2.2.1)
        (fun l hl => by
          by_cases h : l < k
          · have h1 : l ≤ k := by omega
            have h2 : l + 1 ≤ k := by omega
            simp only [m', a', if_pos h1, if_pos h2]
            exact hm_step l h
          · have heq : l = k := by omega
            subst l
            simp only [m', a', if_pos (le_refl k), show ¬ k + 1 ≤ k by omega, ↓reduceIte]
            exact hgn_lt)

theorem ams_divisibility {f₀ g₀ : Polynomial ℂ} (hf₀ : 0 < f₀.natDegree) (hg₀ : 0 < g₀.natDegree)
    {R : A} (hR : eval₂Hom Polynomial.C ![f₀, g₀] R = Polynomial.X) :
    f₀.natDegree ∣ g₀.natDegree ∨ g₀.natDegree ∣ f₀.natDegree := by
  classical
  set n := f₀.natDegree
  have hf₀_ne : f₀ ≠ 0 := fun h => by dsimp only [n] at hf₀; rw [h, Polynomial.natDegree_zero] at hf₀; omega
  have hg₀_ne : g₀ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hg₀; omega
  by_cases hn1 : n = 1
  · left; rw [hn1]; exact one_dvd _
  by_cases hm01 : g₀.natDegree = 1
  · right; rw [hm01]; exact one_dvd _
  obtain ⟨s, g, m, d, a, S_r, c_r, hg0, hm0, hds1, hd_pos, hd0, hd_step, hg_mon, hg_ev,
    hg_rec, hS_spec, hS_gt, hm_step, hgs1_eq, hgs1_poly, hgs1_ev⟩ :=
    exists_full_tower hf₀ hg₀ hR hf₀_ne hg₀_ne
  have ha_pos : ∀ l ≤ s, 0 < a l := by
    intro l hl
    cases l with
    | zero =>
      rw [hd0.2]
      exact Nat.div_pos (Nat.le_of_dvd hf₀ (hd0.1 ▸ Nat.gcd_dvd_left _ _)) (hd_pos 0 (Nat.zero_le _))
    | succ l' =>
      obtain ⟨hg, ha', _⟩ := hd_step l' (by omega)
      rw [ha']
      exact Nat.div_pos (Nat.le_of_dvd (hd_pos l' (by omega)) (hg ▸ Nat.gcd_dvd_left _ _))
        (hd_pos (l' + 1) hl)
  have hg_poly : ∀ l ≤ s, IsPolyL (g l) :=
    lemma6_all_isPolyL ha_pos (by rw [hg0]; exact isPolyL_X)
      (fun l hl => (hg_mon l hl).1) (fun l hl => (hg_mon l hl).2)
      hg_rec hS_spec hS_gt hm_step hgs1_poly
  have hm_pos : ∀ l ≤ s, 0 < m l := by
    intro l hl
    have hnn : 0 ≤ m l := by
      rw [← (hg_ev l hl).2]
      exact intDegree_nonneg_of_isPolyL hf₀_ne (hg_poly l hl) (hg_ev l hl).1
    cases l with
    | zero => rw [hm0]; exact_mod_cast hg₀
    | succ l' =>
      have hne0 : m (l' + 1) ≠ 0 := by
        intro h0
        have ⟨hg, _, hlt⟩ := hd_step l' (by omega)
        rw [h0, Int.natAbs_zero, Nat.gcd_zero_right] at hg
        omega
      omega
  have hd_chain : ∀ u v, u ≤ v → v ≤ s → d v ∣ d u ∧ (u < v → d v < d u) := by
    intro u v huv hv
    induction v with
    | zero =>
      have hu0 : u = 0 := by omega
      subst hu0; exact ⟨dvd_refl _, fun h => by omega⟩
    | succ v ihv =>
      by_cases heq : u = v + 1
      · subst heq; exact ⟨dvd_refl _, fun h => by omega⟩
      · obtain ⟨hdvd, hlt⟩ := ihv (by omega) (by omega)
        obtain ⟨hg, _, hstep_lt⟩ := hd_step v (by omega)
        exact ⟨(hg ▸ Nat.gcd_dvd_left _ _).trans hdvd,
          fun _ => if hu : u = v then hu ▸ hstep_lt else hstep_lt.trans (hlt (by omega))⟩
  have hd_dvd_m : ∀ l ≤ s, ∀ j ≤ l, (d l : ℤ) ∣ m j := by
    intro l hl j hj
    have hd_mj : d j ∣ (m j).natAbs := by
      cases j with
      | zero => exact hd0.1 ▸ Nat.gcd_dvd_right _ _
      | succ j' => exact (hd_step j' (by omega)).1 ▸ Nat.gcd_dvd_right _ _
    exact Int.natCast_dvd.mpr ((hd_chain j l hj hl).1.trans hd_mj)
  have hd_dvd_n : ∀ l ≤ s, d l ∣ n := fun l hl =>
    (hd_chain 0 l (Nat.zero_le _) hl).1.trans (hd0.1 ▸ Nat.gcd_dvd_left _ _)
  -- Helper: any nonzero polynomial W with IsPolyL W and W.natDegree < degRadix a (k + 1)
  -- has (evL W).intDegree = zDegStd n m a k i idx for some i ≥ 0, idx < degRadix a (k + 1)!
  have hsemigroup_of_poly : ∀ (k : ℕ) (hk : k ≤ s) (W : LPoly),
      IsPolyL W → (W = 0 ∨ W.natDegree < degRadix a (k + 1)) → evL f₀ g₀ hf₀_ne W ≠ 0 →
      ∃ (i : ℤ) (idx : ℕ), 0 ≤ i ∧ idx < degRadix a (k + 1) ∧
        (evL f₀ g₀ hf₀_ne W).intDegree = zDegStd n m a k i idx := by
    intro k hk W hW_poly hW_deg hW_ev
    obtain ⟨S, c, hSc, hSnn, hWeq⟩ := expand_in_bStd (fun l hl => ha_pos l (by omega))
      (fun l hl => (hg_mon l (by omega)).1) (fun l hl => (hg_mon l (by omega)).2) W hW_deg
    have hS_ne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hW_ev; rw [hWeq, hemp]; simp [stdSum]
    have hv_ne : ∀ x ∈ S, evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2) ≠ 0 := by
      intro x hx; rw [map_mul]
      have hC : evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x))) = algebraMap ℂ (RatFunc ℂ) (c x) := by
        simp [evL, Polynomial.coe_eval₂RingHom, lpToRF_C]
      rw [hC]
      exact mul_ne_zero (by simpa using (hSc x hx).1)
        (evL_stdMon hf₀_ne hg₀_ne (fun l hl => (hg_ev l (by omega)).1)
          (fun l hl => (hg_ev l (by omega)).2) x.1 x.2).1
    have hv_deg : ∀ x ∈ S, (evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2)).intDegree =
        zDegStd n m a k x.1 x.2 := by
      intro x hx; rw [map_mul]
      have hC : evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x))) = algebraMap ℂ (RatFunc ℂ) (c x) := by
        simp [evL, Polynomial.coe_eval₂RingHom, lpToRF_C]
      rw [hC, intDegree_C_mul (hSc x hx).1
        (evL_stdMon hf₀_ne hg₀_ne (fun l hl => (hg_ev l (by omega)).1)
          (fun l hl => (hg_ev l (by omega)).2) x.1 x.2).1,
        (evL_stdMon hf₀_ne hg₀_ne (fun l hl => (hg_ev l (by omega)).1)
          (fun l hl => (hg_ev l (by omega)).2) x.1 x.2).2]
    have hv_inj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        (evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2)).intDegree ≠
        (evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c y)) * stdMon g a k y.1 y.2)).intDegree := by
      intro x hx y hy hxy heq
      rw [hv_deg x hx, hv_deg y hy] at heq
      have hmod : (n : ℤ) ∣ zDegStd n m a k 0 x.2 - zDegStd n m a k 0 y.2 := by
        refine ⟨y.1 - x.1, ?_⟩; unfold zDegStd at heq ⊢; simp only [zero_mul, zero_add]; linarith
      have hidx := zDegStd_inj_mod_n (fun l hl => hd_pos l (by omega)) hd0
        (fun l hl => ⟨(hd_step l (by omega)).1, (hd_step l (by omega)).2.1⟩) (hSc x hx).2 (hSc y hy).2 hmod
      have hi : x.1 = y.1 := by
        unfold zDegStd at heq; rw [hidx] at heq
        have : (x.1 - y.1) * (n : ℤ) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by exact_mod_cast (by omega : n ≠ 0)))
      exact hxy (Prod.ext hi hidx)
    obtain ⟨_, _, x₀, hx₀, hdeg_eq⟩ := intDegree_sum_distinct S
      (fun x => evL f₀ g₀ hf₀_ne (Polynomial.C (LaurentPolynomial.C (c x)) * stdMon g a k x.1 x.2))
      hv_ne hv_inj hS_ne
    rw [← map_sum] at hdeg_eq
    change (evL f₀ g₀ hf₀_ne (stdSum g a k S c)).intDegree = _ at hdeg_eq
    rw [← hWeq, hv_deg x₀ hx₀] at hdeg_eq
    exact ⟨x₀.1, x₀.2, hSnn hW_poly (fun l hl => hg_poly l (by omega)) x₀ hx₀, (hSc x₀ hx₀).2, hdeg_eq⟩
  -- Step 1: 1 ∈ ℕ-span {n, m 0, ..., m s} → m s = 1 = d s!
  have hms_eq_1 : m s = 1 := by
    obtain ⟨W_rem, hW_poly, hW_lt, hW_ev⟩ := poly_rem_mod_monic hf₀_ne (hg_mon (s + 1) (le_refl _)).1
      hgs1_poly hgs1_ev (toL R) (isPolyL_toL R)
    rw [(hg_mon (s + 1) (le_refl _)).2] at hW_lt
    have hW_X : evL f₀ g₀ hf₀_ne W_rem = RatFunc.X := by
      rw [hW_ev, evL_toL, hR]; rfl
    obtain ⟨i_R, idx_R, hi_nn, _, h1_eq⟩ := hsemigroup_of_poly s (le_refl s) W_rem hW_poly hW_lt
      (by rw [hW_X]; exact RatFunc.X_ne_zero)
    rw [hW_X, RatFunc.intDegree_X] at h1_eq
    unfold zDegStd at h1_eq
    have hi0 : i_R = 0 := by
      have hn_ge2 : (2 : ℤ) ≤ (n : ℤ) := by dsimp only [n] at *; omega
      have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (s + 1), (digitRadix a idx_R l : ℤ) * m l :=
        Finset.sum_nonneg (fun l hl => mul_nonneg (Nat.cast_nonneg _)
          (le_of_lt (hm_pos l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))))
      by_contra hne0
      have hi_ge1 : (1 : ℤ) ≤ i_R := by omega
      have hmul : (n : ℤ) ≤ i_R * (n : ℤ) := by
        calc (n : ℤ) = 1 * (n : ℤ) := (one_mul _).symm
          _ ≤ i_R * (n : ℤ) := mul_le_mul_of_nonneg_right hi_ge1 (by omega)
      omega
    rw [hi0, zero_mul, zero_add] at h1_eq
    have hex_one : ∃ l ∈ Finset.range (s + 1), m l = 1 := by
      by_contra hall; push Not at hall
      have hnz : ∃ l ∈ Finset.range (s + 1), 0 < digitRadix a idx_R l := by
        by_contra h0; push Not at h0
        have hsum0 : ∑ l ∈ Finset.range (s + 1), (digitRadix a idx_R l : ℤ) * m l = 0 :=
          Finset.sum_eq_zero (fun l hl => by
            have hle0 := h0 l hl
            have hdig0 : digitRadix a idx_R l = 0 := by omega
            simp [hdig0])
        omega
      obtain ⟨l₀, hl₀, hpos₀⟩ := hnz
      have hml₀_ge2 : 2 ≤ m l₀ := by
        have h1 := hm_pos l₀ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₀))
        have h2 := hall l₀ hl₀
        omega
      have hterm_ge2 : 2 ≤ (digitRadix a idx_R l₀ : ℤ) * m l₀ := by
        have h1 : (1 : ℤ) ≤ (digitRadix a idx_R l₀ : ℤ) := by exact_mod_cast hpos₀
        calc (2 : ℤ) ≤ m l₀ := hml₀_ge2
          _ = 1 * m l₀ := (one_mul _).symm
          _ ≤ (digitRadix a idx_R l₀ : ℤ) * m l₀ := mul_le_mul_of_nonneg_right h1 (by omega)
      have hsum_ge : (digitRadix a idx_R l₀ : ℤ) * m l₀ ≤
          ∑ l ∈ Finset.range (s + 1), (digitRadix a idx_R l : ℤ) * m l :=
        Finset.single_le_sum (fun l hl => mul_nonneg (Nat.cast_nonneg _)
          (le_of_lt (hm_pos l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))))) hl₀
      omega
    obtain ⟨l₀, hl₀, hml₀⟩ := hex_one
    have hl₀_le : l₀ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₀)
    have hdl₀_1 : d l₀ = 1 := by
      have hdvd : d l₀ ∣ 1 := by
        have := Int.natCast_dvd.mp (hd_dvd_m l₀ hl₀_le l₀ le_rfl)
        rwa [hml₀] at this
      exact Nat.eq_one_of_dvd_one hdvd
    have hl₀_s : l₀ = s := by
      by_contra hne
      have hlt := (hd_chain l₀ s hl₀_le (le_refl s)).2 (by omega)
      rw [hdl₀_1, hds1] at hlt; omega
    rwa [← hl₀_s]
  -- Step 2: For every 1 ≤ k ≤ s, (a k : ℤ) * m k ∈ ℕ-span {n, m 0, ..., m (k - 1)}!
  have hak_in_span : ∀ k, 1 ≤ k → k ≤ s →
      ∃ (i : ℤ) (idx : ℕ), 0 ≤ i ∧
        (a k : ℤ) * m k = i * (n : ℤ) + ∑ l ∈ Finset.range k, (digitRadix a idx l : ℤ) * m l := by
    intro k hk1 hks
    set W : LPoly := (g k) ^ (a k) - g (k + 1)
    have hW_poly : IsPolyL W :=
      isPolyL_sub (isPolyL_pow (hg_poly k hks) (a k))
        (if hlt : k < s then hg_poly (k + 1) (by omega) else by
          have hks_eq : k = s := by omega
          subst hks_eq; exact hgs1_poly)
    have hW_deg : W = 0 ∨ W.natDegree < degRadix a (k + 1) := by
      by_cases h0 : W = 0
      · exact Or.inl h0
      · right
        have hgk_mon : ((g k) ^ (a k)).Monic := (hg_mon k (by omega)).1.pow (a k)
        have hgk_deg : ((g k) ^ (a k)).natDegree = degRadix a (k + 1) := by
          rw [(hg_mon k (by omega)).1.natDegree_pow, (hg_mon k (by omega)).2]
          change a k * degRadix a k = degRadix a k * a k; ring
        have hle : W.natDegree ≤ degRadix a (k + 1) :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (le_of_eq hgk_deg) (le_of_eq (hg_mon (k + 1) (by omega)).2))
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hlc : W.coeff (degRadix a (k + 1)) ≠ 0 := by rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
        apply hlc; dsimp only [W]
        rw [Polynomial.coeff_sub, ← hgk_deg, ← Polynomial.leadingCoeff, hgk_mon.leadingCoeff,
          hgk_deg, ← (hg_mon (k + 1) (by omega)).2, ← Polynomial.leadingCoeff, (hg_mon (k + 1) (by omega)).1.leadingCoeff,
          sub_self]
    have hW_ev_deg : evL f₀ g₀ hf₀_ne W ≠ 0 ∧ (evL f₀ g₀ hf₀_ne W).intDegree = (a k : ℤ) * m k := by
      have hpow_ne : evL f₀ g₀ hf₀_ne ((g k) ^ (a k)) ≠ 0 := by
        rw [map_pow]; exact pow_ne_zero _ (hg_ev k hks).1
      have hpow_deg : (evL f₀ g₀ hf₀_ne ((g k) ^ (a k))).intDegree = (a k : ℤ) * m k := by
        rw [map_pow, intDegree_pow (hg_ev k hks).1, (hg_ev k hks).2]
      dsimp only [W]; rw [map_sub]
      by_cases hlt : k < s
      · have hnext_deg : (evL f₀ g₀ hf₀_ne (g (k + 1))).intDegree < (a k : ℤ) * m k := by
          rw [(hg_ev (k + 1) (by omega)).2]; exact hm_step k hlt
        have hsub_ne : evL f₀ g₀ hf₀_ne ((g k) ^ (a k)) - evL f₀ g₀ hf₀_ne (g (k + 1)) ≠ 0 := fun h0 => by
          have := congrArg RatFunc.intDegree (sub_eq_zero.mp h0)
          omega
        refine ⟨hsub_ne, le_antisymm ?_ ?_⟩
        · have h1 := RatFunc.intDegree_add_le (x := evL f₀ g₀ hf₀_ne ((g k) ^ (a k)))
            (y := -evL f₀ g₀ hf₀_ne (g (k + 1))) (by rwa [← sub_eq_add_neg])
          rw [← sub_eq_add_neg, RatFunc.intDegree_neg] at h1
          omega
        · by_contra hlt2
          have h1 : evL f₀ g₀ hf₀_ne ((g k) ^ (a k)) =
              (evL f₀ g₀ hf₀_ne ((g k) ^ (a k)) - evL f₀ g₀ hf₀_ne (g (k + 1))) +
                evL f₀ g₀ hf₀_ne (g (k + 1)) := by ring
          have h2 := RatFunc.intDegree_add_le
            (x := evL f₀ g₀ hf₀_ne ((g k) ^ (a k)) - evL f₀ g₀ hf₀_ne (g (k + 1)))
            (y := evL f₀ g₀ hf₀_ne (g (k + 1))) (by rw [← h1]; exact hpow_ne)
          rw [← h1] at h2; omega
      · have heq : k = s := by omega
        subst heq; rw [hgs1_ev, sub_zero]; exact ⟨hpow_ne, hpow_deg⟩
    obtain ⟨i, idx, hi_nn, hidx_lt, hdeg_eq⟩ := hsemigroup_of_poly k hks W hW_poly hW_deg hW_ev_deg.1
    rw [hW_ev_deg.2] at hdeg_eq
    -- Show digitRadix a idx k = 0 since d (k - 1) ∣ a k * m k!
    have hdigk0 : digitRadix a idx k = 0 := by
      have ⟨hg, ha_eq, _⟩ := hd_step (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk1] at hg ha_eq
      have hdk1_dvd_ak : (d (k - 1) : ℤ) ∣ (a k : ℤ) * m k := by
        obtain ⟨c, hc⟩ := Int.natCast_dvd.mp (hd_dvd_m k hks k le_rfl)
        refine ⟨(m k / (d k : ℤ)), ?_⟩
        have hmul : (a k : ℤ) * (d k : ℤ) = (d (k - 1) : ℤ) := by
          exact_mod_cast (ha_eq ▸ Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_left _ _))
        have hdm : (d k : ℤ) ∣ m k := hd_dvd_m k hks k le_rfl
        obtain ⟨q, hq⟩ := hdm
        rw [hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast (by have := hd_pos k hks; omega : d k ≠ 0))]
        linear_combination q * hmul
      have hdk1_dvd_dig : (d (k - 1) : ℤ) ∣ (digitRadix a idx k : ℤ) * m k := by
        unfold zDegStd at hdeg_eq
        rw [Finset.sum_range_succ] at hdeg_eq
        have hsum_dvd : (d (k - 1) : ℤ) ∣ i * (n : ℤ) +
            ∑ l ∈ Finset.range k, (digitRadix a idx l : ℤ) * m l := by
          refine dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hd_dvd_n (k - 1) (by omega))) i) ?_
          apply Finset.dvd_sum; intro l hl
          exact dvd_mul_of_dvd_right (hd_dvd_m (k - 1) (by omega) l (by have := Finset.mem_range.mp hl; omega)) _
        have hdiff : (digitRadix a idx k : ℤ) * m k =
            (a k : ℤ) * m k - (i * (n : ℤ) + ∑ l ∈ Finset.range k, (digitRadix a idx l : ℤ) * m l) := by linarith
        rw [hdiff]; exact dvd_sub hdk1_dvd_ak hsum_dvd
      have hnat_dvd : d (k - 1) ∣ digitRadix a idx k * (m k).natAbs := by
        have := Int.natCast_dvd.mp hdk1_dvd_dig
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hcop : Nat.Coprime (d (k - 1) / d k) ((m k).natAbs / d k) := by
        rw [hg]; exact Nat.coprime_div_gcd_div_gcd (hg ▸ hd_pos k hks)
      have hdvd_a : a k ∣ digitRadix a idx k := by
        rw [ha_eq]
        apply hcop.dvd_of_dvd_mul_right
        obtain ⟨q, hq⟩ := hnat_dvd
        refine ⟨q, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left (hd_pos k hks)
        calc d k * (digitRadix a idx k * ((m k).natAbs / d k))
            = digitRadix a idx k * (d k * ((m k).natAbs / d k)) := by ring
          _ = digitRadix a idx k * (m k).natAbs := by rw [Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_right _ _)]
          _ = d (k - 1) * q := hq
          _ = d k * ((d (k - 1) / d k) * q) := by rw [← mul_assoc, Nat.mul_div_cancel' (hg ▸ Nat.gcd_dvd_left _ _)]
      exact Nat.eq_zero_of_dvd_of_lt hdvd_a (digitRadix_lt (ha_pos k hks) idx)
    refine ⟨i, idx, hi_nn, ?_⟩
    unfold zDegStd at hdeg_eq
    rw [Finset.sum_range_succ, hdigk0, Nat.cast_zero, zero_mul, add_zero] at hdeg_eq
    exact hdeg_eq
  -- Step 3: Reverse induction: ∀ j ≤ s, (j ≥ 1 → m j = d j) ∧ (j = 0 → n = d 0 ∨ g₀.natDegree = d 0)!
  have hrev : ∀ r ≤ s, m (s - r) = (d (s - r) : ℤ) ∨ s - r = 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      left; simp only [Nat.sub_zero]; rw [hms_eq_1, hds1]; rfl
    | succ r ih =>
      intro hr
      by_cases h0 : s - (r + 1) = 0
      · exact Or.inr h0
      · left
        set j := s - (r + 1)
        have hj1 : 1 ≤ j := by omega
        have hj_lt : j < s := by omega
        have hj_succ : s - r = j + 1 := by omega
        have hmj1 : m (j + 1) = (d (j + 1) : ℤ) := by
          rcases ih (by omega) with hm_eq | hz
          · rwa [hj_succ] at hm_eq
          · omega
        obtain ⟨i, idx, hi_nn, hspan⟩ := hak_in_span (j + 1) (by omega) (by omega)
        have ⟨hg, ha_eq, _⟩ := hd_step j hj_lt
        have hdj_eq : (d j : ℤ) = (a (j + 1) : ℤ) * m (j + 1) := by
          rw [hmj1]
          exact_mod_cast (ha_eq ▸ Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_left _ _)).symm
        rw [← hdj_eq] at hspan
        -- Since d j < d 0 ≤ n and d j < d l ≤ m l for all l < j, we must have m j = d j!
        have hdj_lt_n : (d j : ℤ) < (n : ℤ) := by
          have h1 : d j < d 0 := (hd_chain 0 j (Nat.zero_le _) (by omega)).2 (by omega)
          have h2 : d 0 ≤ n := Nat.le_of_dvd hf₀ (hd0.1 ▸ Nat.gcd_dvd_left _ _)
          omega
        have hi0 : i = 0 := by
          have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (j + 1), (digitRadix a idx l : ℤ) * m l :=
            Finset.sum_nonneg (fun l hl => mul_nonneg (Nat.cast_nonneg _)
              (le_of_lt (hm_pos l (by have := Finset.mem_range.mp hl; omega))))
          by_contra hne0
          have hi1 : (1 : ℤ) ≤ i := by omega
          have hmul : (n : ℤ) ≤ i * (n : ℤ) := by
            calc (n : ℤ) = 1 * (n : ℤ) := (one_mul _).symm
              _ ≤ i * (n : ℤ) := mul_le_mul_of_nonneg_right hi1 (by omega)
          omega
        rw [hi0, zero_mul, zero_add] at hspan
        have hdig_lt0 : ∀ l ∈ Finset.range j, digitRadix a idx l = 0 := by
          intro l hl
          have hlj : l < j := Finset.mem_range.mp hl
          have hdj_lt_ml : (d j : ℤ) < m l := by
            have h1 : d j < d l := (hd_chain l j (by omega) (by omega)).2 hlj
            have h2 : (d l : ℤ) ≤ m l := by
              have hpos := hm_pos l (by omega)
              have hdvd : d l ∣ (m l).natAbs := Int.natCast_dvd.mp (hd_dvd_m l (by omega) l le_rfl)
              have hle := Nat.le_of_dvd (by omega) hdvd
              omega
            omega
          by_contra hne
          have hterm_gt : (d j : ℤ) < (digitRadix a idx l : ℤ) * m l := by
            have h1 : (1 : ℤ) ≤ (digitRadix a idx l : ℤ) := by exact_mod_cast (by omega : 1 ≤ digitRadix a idx l)
            have hpos := hm_pos l (by omega)
            have h2 : m l ≤ (digitRadix a idx l : ℤ) * m l := by
              calc m l = 1 * m l := (one_mul _).symm
                _ ≤ (digitRadix a idx l : ℤ) * m l := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
            omega
          have hle_sum : (digitRadix a idx l : ℤ) * m l ≤
              ∑ u ∈ Finset.range (j + 1), (digitRadix a idx u : ℤ) * m u :=
            Finset.single_le_sum (fun u hu => mul_nonneg (Nat.cast_nonneg _)
              (le_of_lt (hm_pos u (by have := Finset.mem_range.mp hu; omega))))
              (Finset.mem_range.mpr (by omega))
          omega
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun l hl => by rw [hdig_lt0 l hl]; simp), zero_add] at hspan
        have hdj_le_mj : (d j : ℤ) ≤ m j := by
          have hpos := hm_pos j (by omega)
          have hdvd : d j ∣ (m j).natAbs := Int.natCast_dvd.mp (hd_dvd_m j (by omega) j le_rfl)
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        have hdigj_pos : 0 < digitRadix a idx j := by
          by_contra h0
          have hdig0 : digitRadix a idx j = 0 := by omega
          rw [hdig0, Nat.cast_zero, zero_mul] at hspan
          have := hd_pos j (by omega); omega
        have hge1 : (1 : ℤ) ≤ (digitRadix a idx j : ℤ) := by exact_mod_cast hdigj_pos
        have hle1 : m j ≤ (digitRadix a idx j : ℤ) * m j := by
          have hpos := hm_pos j (by omega)
          calc m j = 1 * m j := (one_mul _).symm
            _ ≤ (digitRadix a idx j : ℤ) * m j := mul_le_mul_of_nonneg_right hge1 (le_of_lt hpos)
        omega
  -- Step 4: Conclude n ∣ g₀.natDegree ∨ g₀.natDegree ∣ n!
  by_cases hs0 : s = 0
  · subst hs0; rw [hm0] at hms_eq_1; omega
  · have hm1 : m 1 = (d 1 : ℤ) := by
      rcases hrev (s - 1) (by omega) with hm_eq | hz
      · rwa [show s - (s - 1) = 1 by omega] at hm_eq
      · omega
    obtain ⟨i, idx, hi_nn, hspan⟩ := hak_in_span 1 (le_refl 1) (by omega)
    have ⟨hg, ha_eq, _⟩ := hd_step 0 (by omega)
    have hd0_eq : (d 0 : ℤ) = (a 1 : ℤ) * m 1 := by
      rw [hm1]
      exact_mod_cast (ha_eq ▸ Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_left _ _)).symm
    rw [← hd0_eq, Finset.range_one, Finset.sum_singleton, hm0] at hspan
    have hd0_n : d 0 ≤ n := Nat.le_of_dvd hf₀ (hd0.1 ▸ Nat.gcd_dvd_left _ _)
    have hd0_m : d 0 ≤ g₀.natDegree := Nat.le_of_dvd hg₀ (by
      have := hd0.1 ▸ Nat.gcd_dvd_right f₀.natDegree (m 0).natAbs
      rwa [hm0, Int.natAbs_natCast] at this)
    by_cases hi0 : i = 0
    · rw [hi0, zero_mul, zero_add] at hspan
      have hpos : 0 < digitRadix a idx 0 := by
        by_contra h0
        have hdig0 : digitRadix a idx 0 = 0 := by omega
        rw [hdig0, Nat.cast_zero, zero_mul] at hspan
        have := hd_pos 0 (Nat.zero_le _); omega
      have hge1 : (1 : ℤ) ≤ (digitRadix a idx 0 : ℤ) := by exact_mod_cast hpos
      have hle_m : (g₀.natDegree : ℤ) ≤ (digitRadix a idx 0 : ℤ) * (g₀.natDegree : ℤ) := by
        calc (g₀.natDegree : ℤ) = 1 * (g₀.natDegree : ℤ) := (one_mul _).symm
          _ ≤ (digitRadix a idx 0 : ℤ) * (g₀.natDegree : ℤ) :=
              mul_le_mul_of_nonneg_right hge1 (Nat.cast_nonneg _)
      have hm_eq : g₀.natDegree = d 0 := by omega
      right; rw [hm_eq]; exact hd0.1 ▸ Nat.gcd_dvd_left _ _
    · have hi1 : 1 ≤ i := by omega
      have hterm_nn : 0 ≤ (digitRadix a idx 0 : ℤ) * (g₀.natDegree : ℤ) := by positivity
      have hle_n : (n : ℤ) ≤ i * (n : ℤ) := by
        calc (n : ℤ) = 1 * (n : ℤ) := (one_mul _).symm
          _ ≤ i * (n : ℤ) := mul_le_mul_of_nonneg_right hi1 (Nat.cast_nonneg _)
      have hn_eq : n = d 0 := by omega
      left; rw [hn_eq]
      have := hd0.1 ▸ Nat.gcd_dvd_right f₀.natDegree (m 0).natAbs
      rwa [hm0, Int.natAbs_natCast] at this

/-! ### Part 7: Rectifying a Smooth Parametric Curve to `{v = 0}` via `Aut(ℂ²)` -/

private lemma inv_comp_aut {F G : Fin 2 → A} (hF : Inv F) (hG : Inv G) :
    Inv (fun i => bind₁ F (G i)) := by
  obtain ⟨Finv, hF1, hF2⟩ := hF
  obtain ⟨Ginv, hG1, hG2⟩ := hG
  refine ⟨fun i => bind₁ Ginv (Finv i), ?_, ?_⟩
  · funext i
    rw [bind₁_bind₁]
    have h1 : (fun j => bind₁ (fun k => bind₁ F (G k)) (Ginv j)) = F := by
      funext j
      rw [← bind₁_bind₁, congrFun hG1 j, bind₁_X_right]
    rw [h1]
    exact congrFun hF1 i
  · funext i
    rw [bind₁_bind₁]
    have h1 : (fun j => bind₁ (fun k => bind₁ Ginv (Finv k)) (F j)) = Ginv := by
      funext j
      rw [← bind₁_bind₁, congrFun hF2 j, bind₁_X_right]
    rw [h1]
    exact congrFun hG2 i

private lemma inv_shear (c : ℂ) (k : ℕ) : Inv ![X 0, X 1 - C c * X 0 ^ k] := by
  refine ⟨![X 0, X 1 + C c * X 0 ^ k], ?_, ?_⟩ <;>
  · funext i; fin_cases i
    · simp [bind₁_X_right]
    · simp [bind₁_X_right, bind₁_C_right, map_add, map_sub, map_mul, map_pow]

private lemma inv_swap : Inv ![X 1, X 0] := by
  refine ⟨![X 1, X 0], ?_, ?_⟩ <;>
  · funext i; fin_cases i <;> simp [bind₁_X_right]

private lemma inv_trans_y (a : ℂ) : Inv ![X 0, X 1 - C a] := by
  refine ⟨![X 0, X 1 + C a], ?_, ?_⟩ <;>
  · funext i; fin_cases i
    · simp [bind₁_X_right]
    · simp [bind₁_X_right, bind₁_C_right, map_add, map_sub]

private lemma eval₂Hom_bind₁ (f₀ g₀ : Polynomial ℂ) (F : Fin 2 → A) (P : A) :
    eval₂Hom Polynomial.C ![f₀, g₀] (bind₁ F P) =
      eval₂Hom Polynomial.C ![eval₂Hom Polynomial.C ![f₀, g₀] (F 0),
        eval₂Hom Polynomial.C ![f₀, g₀] (F 1)] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [bind₁_C_right]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp [bind₁_X_right]

private lemma rectify_epimorphism_aux :
    ∀ N : ℕ, ∀ f₀ g₀ : Polynomial ℂ, f₀.natDegree + g₀.natDegree = N →
      0 < f₀.natDegree → 0 < g₀.natDegree →
      (∃ R : A, eval₂Hom Polynomial.C ![f₀, g₀] R = Polynomial.X) →
      ∃ (Φ : Fin 2 → A) (c d : ℂ), Inv Φ ∧ c ≠ 0 ∧
        eval₂Hom Polynomial.C ![f₀, g₀] (Φ 0) = Polynomial.C c * Polynomial.X + Polynomial.C d ∧
        eval₂Hom Polynomial.C ![f₀, g₀] (Φ 1) = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro f₀ g₀ hN hf₀ hg₀ ⟨R, hR⟩
    have hf₀_ne : f₀ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hf₀; omega
    have hg₀_ne : g₀ ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hg₀; omega
    have hstep_div : ∀ (u v : Polynomial ℂ) (Ru : A),
        u.natDegree + v.natDegree = N → 0 < u.natDegree → 0 < v.natDegree →
        u.natDegree ∣ v.natDegree →
        eval₂Hom Polynomial.C ![u, v] Ru = Polynomial.X →
        ∃ (Ψ : Fin 2 → A) (c d : ℂ), Inv Ψ ∧ c ≠ 0 ∧
          eval₂Hom Polynomial.C ![u, v] (Ψ 0) = Polynomial.C c * Polynomial.X + Polynomial.C d ∧
          eval₂Hom Polynomial.C ![u, v] (Ψ 1) = 0 := by
      intro u v Ru hNuv hu hv hdiv hRu
      have hu_ne : u ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hu; omega
      have hv_ne : v ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hv; omega
      obtain ⟨k, hk⟩ := hdiv
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk; omega
      set c₀ : ℂ := v.leadingCoeff / u.leadingCoeff ^ k
      set S : Fin 2 → A := ![X 0, X 1 - C c₀ * X 0 ^ k]
      set Sinv : Fin 2 → A := ![X 0, X 1 + C c₀ * X 0 ^ k]
      set v₁ : Polynomial ℂ := v - Polynomial.C c₀ * u ^ k
      have hS_ev0 : eval₂Hom Polynomial.C ![u, v] (S 0) = u := by simp [S]
      have hS_ev1 : eval₂Hom Polynomial.C ![u, v] (S 1) = v₁ := by simp [S, v₁]
      have hRu₁ : eval₂Hom Polynomial.C ![u, v₁] (bind₁ Sinv Ru) = Polynomial.X := by
        rw [eval₂Hom_bind₁]
        have h0 : eval₂Hom Polynomial.C ![u, v₁] (Sinv 0) = u := by simp [Sinv]
        have h1 : eval₂Hom Polynomial.C ![u, v₁] (Sinv 1) = v := by simp [Sinv, v₁]
        rw [h0, h1, hRu]
      have hv₁_lt : v₁.natDegree < v.natDegree := by
        have huk_deg : (u ^ k).natDegree = v.natDegree := by rw [Polynomial.natDegree_pow, hk]; ring
        have hc₀_ne : c₀ ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hv_ne)
          (pow_ne_zero k (Polynomial.leadingCoeff_ne_zero.mpr hu_ne))
        have hcuk_deg : (Polynomial.C c₀ * u ^ k).natDegree = v.natDegree := by
          rw [Polynomial.natDegree_C_mul hc₀_ne, huk_deg]
        have hle : v₁.natDegree ≤ v.natDegree :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl (le_of_eq hcuk_deg))
        by_cases h0 : v₁ = 0
        · rw [h0, Polynomial.natDegree_zero]; exact hv
        · refine lt_of_le_of_ne hle ?_
          intro heq
          have hlc : v₁.coeff v.natDegree ≠ 0 := by rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
          apply hlc; dsimp only [v₁]
          have hv_lc : v.coeff v.natDegree = v.leadingCoeff := rfl
          have huk_lc : (u ^ k).coeff v.natDegree = u.leadingCoeff ^ k := by
            rw [← huk_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow]
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hv_lc, huk_lc]
          dsimp only [c₀]
          rw [div_mul_cancel₀ _ (pow_ne_zero k (Polynomial.leadingCoeff_ne_zero.mpr hu_ne)), sub_self]
      by_cases hv₁0 : v₁.natDegree = 0
      · set a₀ : ℂ := v₁.coeff 0
        have hv₁C : v₁ = Polynomial.C a₀ := Polynomial.eq_C_of_natDegree_eq_zero hv₁0
        set T : Fin 2 → A := ![X 0, X 1 - C a₀]
        set Φ : Fin 2 → A := fun i => bind₁ S (T i)
        have hΦ_inv : Inv Φ := inv_comp_aut (inv_shear c₀ k) (inv_trans_y a₀)
        have hΦ0 : eval₂Hom Polynomial.C ![u, v] (Φ 0) = u := by
          dsimp only [Φ]; rw [eval₂Hom_bind₁, hS_ev0, hS_ev1]; simp [T]
        have hΦ1 : eval₂Hom Polynomial.C ![u, v] (Φ 1) = 0 := by
          dsimp only [Φ]; rw [eval₂Hom_bind₁, hS_ev0, hS_ev1]; simp [T, hv₁C]
        -- Since eval₂Hom C ![u, C a₀] (bind₁ Sinv Ru) = X, u.natDegree = 1!
        have hu_deg1 : u.natDegree = 1 := by
          set q : Polynomial ℂ := eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C a₀] (bind₁ Sinv Ru)
          have hq_comp : q.comp u = Polynomial.X := by
            have hgen : ∀ P : A, (eval₂Hom Polynomial.C ![Polynomial.X, Polynomial.C a₀] P).comp u =
                eval₂Hom Polynomial.C ![u, Polynomial.C a₀] P := by
              intro P; induction P using MvPolynomial.induction_on with
              | C r => simp
              | add a b ha hb => rw [map_add, map_add, Polynomial.add_comp, ha, hb]
              | mul_X a i ha =>
                rw [map_mul, map_mul, Polynomial.mul_comp, ha]
                fin_cases i <;> simp
            rw [hgen, ← hv₁C, hRu₁]
          have hdeg_mul := congrArg Polynomial.natDegree hq_comp
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at hdeg_mul
          exact Nat.eq_one_of_mul_eq_one_left hdeg_mul
        set u1 : ℂ := u.coeff 1
        set u0 : ℂ := u.coeff 0
        have hu_lin : u = Polynomial.C u1 * Polynomial.X + Polynomial.C u0 := by
          apply Polynomial.ext; intro j
          rcases j with _ | _ | j
          · simp [u0]
          · simp [u1]
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < j + 2)]
        have hu1_ne : u1 ≠ 0 := by
          dsimp only [u1]; rw [← hu_deg1]; exact Polynomial.leadingCoeff_ne_zero.mpr hu_ne
        exact ⟨Φ, u1, u0, hΦ_inv, hu1_ne, by rw [hΦ0, hu_lin], hΦ1⟩
      · have hv₁_pos : 0 < v₁.natDegree := by omega
        obtain ⟨Φ₁, c, d, hΦ₁_inv, hc, hΦ₁0, hΦ₁1⟩ :=
          ih (u.natDegree + v₁.natDegree) (by omega) u v₁ rfl hu hv₁_pos ⟨bind₁ Sinv Ru, hRu₁⟩
        refine ⟨fun i => bind₁ S (Φ₁ i), c, d, inv_comp_aut (inv_shear c₀ k) hΦ₁_inv, hc, ?_, ?_⟩
        · rw [eval₂Hom_bind₁, hS_ev0, hS_ev1, hΦ₁0]
        · rw [eval₂Hom_bind₁, hS_ev0, hS_ev1, hΦ₁1]
    rcases ams_divisibility hf₀ hg₀ hR with hdiv | hdiv
    · exact hstep_div f₀ g₀ R hN hf₀ hg₀ hdiv hR
    · set SW : Fin 2 → A := ![X 1, X 0]
      have hR_sw : eval₂Hom Polynomial.C ![g₀, f₀] (bind₁ SW R) = Polynomial.X := by
        rw [eval₂Hom_bind₁]; simp [SW, hR]
      obtain ⟨Ψ, c, d, hΨ_inv, hc, hΨ0, hΨ1⟩ :=
        hstep_div g₀ f₀ (bind₁ SW R) (by omega) hg₀ hf₀ hdiv hR_sw
      refine ⟨fun i => bind₁ SW (Ψ i), c, d, inv_comp_aut inv_swap hΨ_inv, hc, ?_, ?_⟩
      · rw [eval₂Hom_bind₁]; simp [SW, hΨ0]
      · rw [eval₂Hom_bind₁]; simp [SW, hΨ1]

theorem rectify_smooth_curve_to_line {H : A} {f₀ g₀ : Polynomial ℂ}
    (hf₀ : 0 < f₀.natDegree) (hg₀ : 0 < g₀.natDegree)
    (hsurj : ∀ w : Plane, eval w H = 0 ↔ ∃ t : ℂ, f₀.eval t = w 0 ∧ g₀.eval t = w 1)
    {R : A} (hR : eval₂Hom Polynomial.C ![f₀, g₀] R = Polynomial.X) :
    ∃ Φ : Fin 2 → A, Inv Φ ∧ ∀ w : Plane, eval w H = 0 ↔ Ev Φ w 1 = 0 := by
  obtain ⟨Φ, c, d, hΦ_inv, hc, hΦ0, hΦ1⟩ :=
    rectify_epimorphism_aux (f₀.natDegree + g₀.natDegree) f₀ g₀ rfl hf₀ hg₀ ⟨R, hR⟩
  have hφ_ev : ∀ (P : A) (t : ℂ), (eval₂Hom Polynomial.C ![f₀, g₀] P).eval t =
      eval ![f₀.eval t, g₀.eval t] P := by
    intro P t
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, Polynomial.eval_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp
  have hEv_inj : Function.Injective (Ev Φ) := by
    intro w₁ w₂ heq
    funext i
    obtain ⟨G', hG'1, _⟩ := hΦ_inv
    have hback : ∀ w : Plane, Ev G' (Ev Φ w) = w := fun w => by
      funext j
      change eval (Ev Φ w) (G' j) = w j
      have h1 : eval (Ev Φ w) (G' j) = eval w (bind₁ Φ (G' j)) := (eval_bind₁_eq Φ (G' j) w).symm
      rw [h1, congrFun hG'1 j, eval_X]
    have h3 := congrArg (Ev G') heq
    rw [hback w₁, hback w₂] at h3
    exact congrFun h3 i
  refine ⟨Φ, hΦ_inv, fun w => ?_⟩
  rw [hsurj w]
  constructor
  · rintro ⟨t, h1, h2⟩
    have hw : ![f₀.eval t, g₀.eval t] = w := by funext i; fin_cases i <;> assumption
    change eval w (Φ 1) = 0
    rw [← hw, ← hφ_ev, hΦ1, Polynomial.eval_zero]
  · intro hΦw1
    set t : ℂ := (Ev Φ w 0 - d) / c
    have hEv_eq : Ev Φ ![f₀.eval t, g₀.eval t] = Ev Φ w := by
      funext i; fin_cases i
      · change eval ![f₀.eval t, g₀.eval t] (Φ 0) = Ev Φ w 0
        rw [← hφ_ev, hΦ0]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, t]
        rw [mul_div_cancel₀ _ hc, sub_add_cancel]
      · change eval ![f₀.eval t, g₀.eval t] (Φ 1) = Ev Φ w 1
        rw [← hφ_ev, hΦ1, Polynomial.eval_zero, hΦw1]
    have hw_eq := hEv_inj hEv_eq
    exact ⟨t, congrFun hw_eq 0, congrFun hw_eq 1⟩

end AsymCurve
