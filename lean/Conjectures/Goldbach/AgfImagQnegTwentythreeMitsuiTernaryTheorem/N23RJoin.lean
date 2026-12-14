import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23RGeom
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23RFiber
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23Moments

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGold.NP
open CMGold.Minor
variable {K : Type} [Field K] [NumberField K]

theorem class_sum_bound {ι : Type} {T W : Finset ι} {pick : ι → ι}
    (hp : ∀ i ∈ W, pick i ∈ T) (f : ι → ℂ) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ j ∈ T, (T.card : ℝ) * ‖∑ i ∈ W.filter (fun i => pick i = j), f i‖ ≤ v) :
    ‖∑ i ∈ W, f i‖ ≤ v := by
  rw [← Finset.sum_fiberwise_of_maps_to hp f]
  refine (norm_sum_le _ _).trans ?_
  rcases T.eq_empty_or_nonempty with he | hn
  · simpa [he] using hv
  have ht : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr hn
  apply le_of_mul_le_mul_left _ ht
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

theorem factor_bound_of_cover {c : ℤ} (hc : geoConst K + 1 ≤ |(c : ℝ)|) (B : ℕ)
    {d : ℕ} {T : Finset (Ideal (𝓞 K))} {pick : Ideal (𝓞 K) → Ideal (𝓞 K)}
    {g : Ideal (𝓞 K) → 𝓞 K} {L : ℝ} (hd : 0 < d) (hL : 1 ≤ L)
    (hT : ∀ J ∈ T, J ≠ 0 ∧ J ∣ spanI (d : 𝓞 K))
    (hcover : ∀ I, I ≠ 0 → pick I ∈ T ∧ spanI (g I) = I * pick I ∧
      ht (g I) ≤ L * (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) ∧
      ∀ y : 𝓞 K, (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) * ht y ≤ L * ht (g I * y)) :
    ∃ D A : ℕ, ∀ᶠ X : ℕ in atTop, ∃ M : ℕ, 1 ≤ scale D X ∧
      (∀ x ∈ box K c X, scale D X < nrm x ∧ nrm x ≤ M * scale D X) ∧
      ∀ t : Fr K, ¬ major (scale A X) X t →
        ‖vaughanTypeII (scale D X) M c X t‖ ≤ skipBound K B X := by
  obtain ⟨H, hH, hfit⟩ := fit_dilate hL hd hc
  let C := 7 + ⌈(H + 1) ^ 2⌉₊
  have hC : 7 ≤ C := Nat.le_add_right _ _
  have hHC : (H + 1) ^ 2 ≤ (C : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  obtain ⟨A₀, hA₀, hm⟩ := sum_idealDivisors_card_sq_le K
  obtain ⟨D₀, hcount⟩ := fiber_of_cover hd hL hT hcover (factor_ge K hH)
  have hweight := rightWeight_bound hC (one_le_geoConst K) (factor_ge K hH) hA₀
    nrm_le_ht hcount hm
  obtain ⟨E, A, hstep⟩ := typeII_dilate K c d T.card (B + 3) C hd
  let D := E * deg K + 1
  let N := (|(c : ℝ)| + geoConst K) ^ deg K
  have hN : 1 ≤ N := one_le_pow₀ (by linarith [one_le_geoConst K, abs_nonneg (c : ℝ)])
  have hN1 : 1 ≤ N + 1 := by linarith
  have hgrowth := scale_growth E (deg K) (C := 2 * (N + 1)) (by linarith)
  refine ⟨D, A, ?_⟩
  filter_upwards [hweight, hstep, hgrowth, scale_small D, log_ge 1, log_ge ((3 : ℝ) ^ deg K),
    log_bound (deg K) hN1, dyadic_count (deg K) hN1] with X hright hbilX hg hus hlog hlarge hlogs hdy
  let U := scale D X
  have hU : 1 ≤ U := scale_pos D hlog
  have hX : 0 < X := lt_of_le_of_lt (Nat.zero_le U) hus
  obtain ⟨M, hMlo, hMhi, hMX⟩ := exists_cut (deg_pos K) hU hus hN
  refine ⟨M, hU, ?_, ?_⟩
  · intro x hx
    obtain ⟨hlo, hhi⟩ := nrm_box_bounds hc hx
    rw [mul_pow] at hhi
    refine ⟨hus.trans_le ?_, by exact_mod_cast hhi.trans hMlo⟩
    exact (Nat.le_self_pow (deg_pos K).ne' X).trans (by exact_mod_cast hlo)

  intro t hminor
  obtain ⟨u, rfl⟩ := lift_frequency hd t
  let b : Ideal (𝓞 K) → ℂ := fun I => (vaughanCoeffA U I : ℂ)
  have hb : ∀ I, ‖b I‖ ≤ ((idealDivisors I).card : ℝ) := by
    intro I; rw [show b I = (vaughanCoeffA U I : ℂ) from rfl, Complex.norm_intCast]
    exact abs_vaughanCoeffA_le _ I
  unfold vaughanTypeII
  apply dyadic_sum (B := B) (scale_pos E hlog) (zero_lt_one.trans_le hlog) hN1 hg hMhi
    (hdy M hMX)
  · intro I hI
    obtain ⟨hI', hIu⟩ := Finset.mem_filter.mp hI
    exact ⟨hIu, (mem_idealBall.mp hI').2⟩
  intro R S hr hs hRS W hWT hw
  have hn : ∀ I ∈ W, I ≠ 0 := fun I hI => (mem_idealBall.mp (Finset.mem_filter.mp (hWT hI)).1).1
  have hWlog : ∀ I ∈ W, Real.log (Ideal.absNorm I : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by
    intro I hI
    have hn := (mem_idealBall.mp (Finset.mem_filter.mp (hWT hI)).1).2
    have hl := hlogs (Ideal.absNorm I) ((Nat.cast_le.mpr hn).trans hMX)
    linarith

  refine class_sum_bound (pick := pick) (T := T) (fun I hI => (hcover I (hn I hI)).1)
    _ (skip_nonneg _ _ _) ?_
  intro J hJ
  obtain ⟨hj,hjd⟩ := hT J hJ
  let F := idealDiv (spanI (d : 𝓞 K)) J
  have hdF : spanI (d : 𝓞 K) = J * F := (mul_idealDiv hjd).symm
  have hF : F ≠ 0 := idealDiv_ne_zero
    (spanI_eq_zero.not.mpr (Nat.cast_ne_zero.mpr hd.ne')) hjd
  let V := W.filter (fun I => pick I = J)
  let G : Ideal (𝓞 K) → Finset (𝓞 K) := fun I => scaledBox c d X (g I)
  have hVW : V ⊆ W := Finset.filter_subset _ _
  have hg' : ∀ I ∈ V, spanI (g I) = I * J := by
    intro I hI
    rw [(hcover I (hn I (hVW hI))).2.1, (Finset.mem_filter.mp hI).2]
  have hG : ∀ I ∈ V, ∀ y : 𝓞 K, y ∈ G I ↔ g I * y ∈ box K c (d * X) := by
    intro I hI y
    exact mem_scaledBox (spanI_eq_zero.not.mp (by rw [hg' I hI]; exact mul_ne_zero (hn I (hVW hI)) hj))
  have hVlog := fun I hI => hWlog I (hVW hI)
  have hfits : ∀ I ∈ V, ht (g I) ≤ H * R ∧ ∀ y : 𝓞 K, g I * y ∈ box K c (d * X) →
      ht y ≤ H * S ∧ S ^ deg K ≤ 2 * nrm y := by
    intro I hI
    have hi := hVW hI
    have hgi := (hcover I (hn I hi)).2.2
    exact hfit R S X (lt_of_lt_of_le (by exact_mod_cast scale_pos E hlog : (0:ℝ) < (scale E X : ℝ)) hr)
      (lt_of_lt_of_le (by exact_mod_cast scale_pos E hlog : (0:ℝ) < (scale E X : ℝ)) hs)
      hRS I J (g I) hjd (hg' I hI) hgi.1 hgi.2 (hw I hi).1 (hw I hi).2
  have heq :
      (∑ I ∈ V, (vm I : ℂ) *
        ∑ x ∈ (quotientBox c X I).filter (fun x => U < Ideal.absNorm (idealDiv (spanI x) I)),
          b (idealDiv (spanI x) I) * (bump c X x : ℂ) * wave (d • u) x) =
      ∑ I ∈ V, (vm I : ℂ) * ∑ y ∈ (G I).filter (fun y => U < nrm y),
        liftWeight F U b (spanI y) * (bump c (d * X) (g I * y) : ℂ) * wave u (g I * y) := by
    refine Finset.sum_congr rfl fun I hI => congrArg ((vm I : ℂ) * ·) ?_
    exact class_sum (hn I (hVW hI)) hj hF hd (hg' I hI) hdF c X U b u
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => (T.card : ℝ) * ‖z‖) heq)) ?_
  refine block_dilate (g := g) hj hd hH hC hHC (scale_pos E hlog) hX hlog hlarge u V G
    (liftWeight F U b) hg' hG hVlog hr hs hRS hfits
    (fun Y hy hyx => hright U Y hy hyx _ (liftWeight_bound hF U b hb)) ?_
  intro P Y hp hy hlen a b' ha hb'
  exact hbilX P Y hp hy hlen a b' ha hb' u hminor

end CMGold.NP
end
