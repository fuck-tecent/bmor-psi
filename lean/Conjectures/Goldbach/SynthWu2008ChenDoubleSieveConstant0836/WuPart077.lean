import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart073

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: OriginalMajorant

noncomputable section

open Finset

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8

theorem original_natAbs_fibre (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ)
    (U V : Finset ℕ) (r : ℕ) :
    (∑ p ∈ U ×ˢ V, if ((N : ℤ)-(p.1 : ℤ)*p.2).natAbs = r then
      alpha (labels N ρ k) p.1 * beta N p.2 else 0) ≤
      (fouvryTau 3 (N+r) : ℝ) + (fouvryTau 3 (N-r) : ℝ) := by
  apply fouvryG9_weighted_natAbs_fibre_le
  · intro m _
    exact ⟨alpha_nonneg _ _, (le_abs_self _).trans
      (alpha_order_two _ (labels_positive N ρ k) m)⟩
  · intro n _
    exact fouvryG9_prime_copN_beta_bounds N n

theorem original_output_support {N : ℕ} {e ρ : ℝ}
    (he : 0 < e) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    {k : ℕ × ℕ × ℕ} (hbig : 3 ≤ ρ^k.1) (hne : Occupied N e ρ k)
    {p : ℕ × ℕ} (hp : p ∈ products (labels N ρ k) ×ˢ primeSupport N ρ k) :
    ((N : ℤ)-(p.1 : ℤ)*p.2).natAbs ≤ 4*N := by
  obtain ⟨hm,hn⟩ := mem_product.mp hp
  have hm' := (products_bounds hρ hρu hm).2
  have hn' := (primeSupport_mem hρ hρu k hbig hne p.2).mp hn
  have hnup : (p.2 : ℝ) ≤ 2*((2/3 : ℝ)*ρ^k.1) := by
    have hh := hn'.2.2.1
    rw [pow_succ] at hh
    have hpow := pow_pos (show 0 < ρ by linarith) k.1
    nlinarith
  have hg := (geometry he hρ hρu hne).2.2.1
  have hprod : (p.1 : ℝ)*p.2 ≤ 4*(N : ℝ) := by
    have hh := mul_le_mul hm' hnup (Nat.cast_nonneg p.2)
      (by positivity : 0 ≤ 2*ρ^(k.2.1+k.2.2))
    nlinarith only [hh,hg]
  have hpN : p.1*p.2 ≤ 4*N := by exact_mod_cast hprod
  omega

theorem original_fibres {κ : ℝ} (hκ : 0 < κ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ)
      (U V : Finset ℕ) (r : ℕ), r ≤ 4*N →
      (∑ p ∈ U ×ˢ V, if ((N : ℤ)-(p.1 : ℤ)*p.2).natAbs = r then
        alpha (labels N ρ k) p.1*beta N p.2 else 0) ≤ 2*C₀*(5*(N : ℝ))^κ := by
  obtain ⟨C₀,hC₀,hτ⟩ := fouvryTau_le_const_rpow (k := 3) (by norm_num) hκ
  refine ⟨C₀,hC₀,?_⟩
  intro N ρ k U V r hr
  have hb : ∀ v : ℕ, v ≤ 5*N → (fouvryTau 3 v : ℝ) ≤ C₀*(5*(N : ℝ))^κ := by
    intro v hv
    by_cases hv0 : v = 0
    · subst v
      simp only [fouvryTau, ArithmeticFunction.map_zero, Nat.cast_zero]
      positivity
    · exact (hτ v (Nat.pos_of_ne_zero hv0)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg v) (by exact_mod_cast hv) hκ.le) hC₀.le)
  have h1 := hb (N+r) (by omega)
  have h2 := hb (N-r) (by omega)
  have hf := original_natAbs_fibre N ρ k U V r
  linarith

theorem original_discrepancy_majorant {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ e ρ : ℝ, 0 < e → 1 < ρ → ρ ≤ 5/4 →
      ∀ k : ℕ × ℕ × ℕ, Occupied N e ρ k → 3 ≤ ρ^k.1 →
      ∀ d : ℕ, 0 < d → d ≤ N →
      |discrepancy N ρ k d| ≤ C*(N : ℝ)^(1+κ)/(d.totient : ℝ) := by
  obtain ⟨C₀,hC₀,hfib⟩ := original_fibres hκ
  refine ⟨20*C₀*(5 : ℝ)^κ, by positivity, ?_⟩
  intro N hN e ρ he hρ hρu k hne hbig d hd hdN
  let J := 2*C₀*(5*(N : ℝ))^κ
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have h := fouvryG9RemainderMajorant_discrepancy
    (products (labels N ρ k)) (primeSupport N ρ k)
    (alpha (labels N ρ k)) (beta N) N hN J hJ
    (fun p _ => mul_nonneg (alpha_nonneg _ _) (fouvryG9_prime_copN_beta_bounds N p.2).1)
    (fun _ hp => original_output_support he hρ hρu hbig hne hp)
    (hfib N ρ k _ _) d hd hdN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change |discrepancy N ρ k d| ≤ _ at h
  convert h using 1
  dsimp [J]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hN0.le,
    Real.rpow_add hN0, Real.rpow_one]
  ring

end OriginalU8

end

end

section

-- Source: OriginalPayment

noncomputable section

open Finset Filter

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace OriginalU8

theorem exceptional_log_payment (A : ℕ) {e δ η σ : ℝ}
    (he : 0 < e) (hδ0 : 0 ≤ δ) (hδ : δ < 1/2)
    (hη : 0 < η) (hηu : η < 1/8) (hσ : 0 < σ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ ρ : ℝ, 1 < ρ → ρ ≤ 5/4 → ∀ k : ℕ × ℕ × ℕ,
      Occupied N e ρ k → ∀ P : Finset ℕ, ∀ z : ℝ,
      (∑ t ∈ outerTags true P (outerInternalLevel (level N ρ δ k) η) η z,
        |exceptional N ρ δ k P η z t|) ≤ σ*(N : ℝ)/Real.log (N : ℝ)^A := by
  obtain ⟨C,hC,hrem⟩ := original_discrepancy_majorant (g9TransportMu_pos hδ hη)
  let B : ℝ := 16*Real.exp (8*(η⁻¹)^3)*C
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (g9Transport_eventually_envelope (B/σ) A (g9TransportMu_pos hδ hη))
  obtain ⟨Ng,hg⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le 6 0 (100/1327) (by norm_num))
  obtain ⟨Nw,hw⟩ := g9WF_exists_internal_level_gate hδ0 hδ hη 0
  refine ⟨max M (max Ng Nw),?_⟩
  intro N hN ρ hρ hρu k hne P z
  have hNM : M ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hNg : Ng ≤ (N : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNw : Nw ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  obtain ⟨hN1,hlog,hpay⟩ := hM (N : ℝ) hNM
  have hNnat : 1 ≤ N := by exact_mod_cast hN1
  have hsix : 6 ≤ (N : ℝ)^(100/1327 : ℝ) := by simpa using hg N hNg
  obtain ⟨_,_,_,hlo,hhi⟩ := geometry he hρ hρu hne
  have hT : 1 ≤ (2/3 : ℝ)*ρ^k.1 := by linarith
  have hbig : 3 ≤ ρ^k.1 := by linarith
  obtain ⟨_,hQ,_,hD,hQN⟩ := hw N ((2/3 : ℝ)*ρ^k.1) hNw hT hhi
  change 1 ≤ level N ρ δ k at hQ
  change 2 ≤ outerInternalLevel (level N ρ δ k) η at hD
  change level N ρ δ k ≤ (N : ℝ) at hQN
  let H := C*(N : ℝ)^(1+g9TransportMu δ η)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hr : ∀ d ∈ Icc 1 ⌊level N ρ δ k⌋₊,
      |discrepancy N ρ k d| ≤ H/d.totient := by
    intro d hd
    obtain ⟨hd1,hdQ⟩ := mem_Icc.mp hd
    have hdN : d ≤ N := by
      exact_mod_cast ((Nat.le_floor_iff (zero_le_one.trans hQ)).mp hdQ).trans hQN
    exact hrem N hNnat e ρ he hρ hρu k hne hbig d (by omega) hdN
  have hex := exceptional_budget N ρ δ k P (z := z) hD hη hηu hH hr
  have hcard := (outerTags_card_and_wellFactorable true P z hD hη hηu).1.le
  have hfinite : (∑ t ∈ outerTags true P (outerInternalLevel (level N ρ δ k) η) η z,
      |exceptional N ρ δ k P η z t|) ≤
      Real.exp (8*(η⁻¹)^3)*H*(4/(outerInternalLevel (level N ρ δ k) η)^(η^2))*
        (1+Real.log (⌊level N ρ δ k⌋₊ : ℕ))^2 := by
    apply hex.trans
    gcongr
  have henv := g9Transport_one hN1 hlog hT hhi hδ0 hδ hη hηu hC.le
  change Real.exp (8*(η⁻¹)^3)*H*(4/(outerInternalLevel (level N ρ δ k) η)^(η^2))*
    (1+Real.log (⌊level N ρ δ k⌋₊ : ℕ))^2 ≤
      B*(N : ℝ)^(1-g9TransportMu δ η)*Real.log (N : ℝ)^2 at henv
  have hlogs : Real.log (N : ℝ)^2 ≤ Real.log (N : ℝ)^5 :=
    pow_le_pow_right₀ hlog (by norm_num)
  have hpaid : B*(N : ℝ)^(1-g9TransportMu δ η)*Real.log (N : ℝ)^5 ≤
      σ*(N : ℝ)/Real.log (N : ℝ)^A := by
    calc
      _ = σ*((B/σ)*(N : ℝ)^(1-g9TransportMu δ η)*Real.log (N : ℝ)^5) := by
        field_simp [hσ.ne']
      _ ≤ σ*((N : ℝ)/Real.log (N : ℝ)^A) := mul_le_mul_of_nonneg_left hpay hσ.le
      _ = _ := by ring
  exact (hfinite.trans henv).trans ((mul_le_mul_of_nonneg_left hlogs
    (by dsimp [B]; positivity)).trans hpaid)

theorem sieve_fixed_eta_exceptional_paid (A : ℕ) {e ε δ η σ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hεa : ε < 100/1327)
    (hεδ : ε < δ) (hδ : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8)
    (hσ : 0 < σ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ ρ : ℝ, 1 < ρ → ρ ≤ 5/4 → ∀ k : ℕ × ℕ × ℕ,
      Occupied N e ρ k → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p.Coprime N) →
      ∀ z : ℝ, (∀ p ∈ P, (p : ℝ) < z) →
      let D := outerInternalLevel (level N ρ δ k) η
      let S := outerTags true P D η z
      let x := 4*ρ^(k.2.1+k.2.2)*((2/3 : ℝ)*ρ^k.1)
      sifted N ρ k P ≤
        (∑ t ∈ S, ∑ d ∈ (P.prod id).divisors,
          outerTerm true P D η z t d * center N ρ k d) +
        (S.card : ℝ)*(x/Real.log x^A) + σ*(N : ℝ)/Real.log (N : ℝ)^A := by
  obtain ⟨N₁,hS⟩ := sieve_fixed_eta A he he1 hε hεa hεδ hδ hη hηu
  obtain ⟨N₂,hE⟩ := exceptional_log_payment A he (hε.le.trans hεδ.le) hδ hη hηu hσ
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ρ hρ hρu k hne P hP hPN z hcut
  have hs := hS N ((le_max_left _ _).trans hN) ρ hρ hρu k hne P hP hPN z hcut
  have hexc := hE N ((le_max_right _ _).trans hN) ρ hρ hρu k hne P z
  have hneg : -(∑ t ∈ outerTags true P (outerInternalLevel (level N ρ δ k) η) η z,
      exceptional N ρ δ k P η z t) ≤
      ∑ t ∈ outerTags true P (outerInternalLevel (level N ρ δ k) η) η z,
        |exceptional N ρ δ k P η z t| := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun t _ => neg_le_abs _
  dsimp only at hs ⊢
  linarith

end OriginalU8

end

end

section

-- Source: U8MeshFamily

noncomputable section

open Finset

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace U8Literal.Mesh

def familyGood (N : ℕ) (e ρ : ℝ) (P : Key → Finset ℕ) : Finset Label := by
  classical
  exact (physicalPrefix N e).filter fun x =>
    (output N x.1.1 (x.1.2*x.2)).Coprime ((P (gridKey ρ x)).prod id)

def familyBad (N : ℕ) (e ρ : ℝ) (P : Key → Finset ℕ) : Finset Label := by
  classical
  exact (physicalPrefix N e).filter fun x =>
    ¬(output N x.1.1 (x.1.2*x.2)).Coprime ((P (gridKey ρ x)).prod id)

theorem family_partition (N : ℕ) (e ρ : ℝ) (P : Key → Finset ℕ) :
    (physicalPrefix N e).card = (familyGood N e ρ P).card + (familyBad N e ρ P).card := by
  classical
  exact (card_filter_add_card_filter_not (s := physicalPrefix N e)
    (fun x => (output N x.1.1 (x.1.2*x.2)).Coprime ((P (gridKey ρ x)).prod id))).symm

theorem familyGood_partition (N : ℕ) (e ρ : ℝ) (P : Key → Finset ℕ) :
    (∑ k ∈ occupied N e ρ,
      (((familyGood N e ρ P).filter fun x => gridKey ρ x=k).card : ℝ)) =
      ((familyGood N e ρ P).card : ℝ) := by
  classical
  have h := sum_fiberwise_of_maps_to (s := familyGood N e ρ P)
    (t := occupied N e ρ) (g := gridKey ρ)
    (fun x hx => mem_image_of_mem (gridKey ρ) (mem_filter.mp hx).1) (fun _ => (1 : ℝ))
  simpa only [sum_const, nsmul_eq_mul, mul_one] using h

theorem familyBad_partition (N : ℕ) (e ρ : ℝ) (P : Key → Finset ℕ) :
    (∑ k ∈ occupied N e ρ,
      (((familyBad N e ρ P).filter fun x => gridKey ρ x=k).card : ℝ)) =
      ((familyBad N e ρ P).card : ℝ) := by
  classical
  have h := sum_fiberwise_of_maps_to (s := familyBad N e ρ P)
    (t := occupied N e ρ) (g := gridKey ρ)
    (fun x hx => mem_image_of_mem (gridKey ρ) (mem_filter.mp hx).1) (fun _ => (1 : ℝ))
  simpa only [sum_const, nsmul_eq_mul, mul_one] using h

theorem physicalSmall_family {N : ℕ} (hN : 1 ≤ N) (e : ℝ) {ρ : ℝ}
    (hρ : 1 < ρ) (P : Key → Finset ℕ) :
    ((physicalSmall N).card : ℝ) ≤
      (∑ k ∈ occupied N e ρ, OriginalU8.sifted N ρ k (P k)) +
        (familyBad N e ρ P).card + (smallPrefix N e).card := by
  classical
  have hs : ((familyGood N e ρ P).card : ℝ) ≤
      ∑ k ∈ occupied N e ρ, OriginalU8.sifted N ρ k (P k) := by
    rw [← familyGood_partition N e ρ P]
    apply sum_le_sum
    intro k _
    rw [← Join.sifted_eq]
    apply labels_le_rectangle
    intro x hx
    obtain ⟨hx,hkey⟩ := mem_filter.mp hx
    obtain ⟨hpre,hcop⟩ := mem_filter.mp hx
    have hc : x ∈ cell N e ρ k := mem_filter.mpr ⟨hpre,hkey⟩
    obtain ⟨hn,hl⟩ := cell_rectangle hN hρ hc
    have hd := physicalSmall_data (mem_filter.mp hpre).1
    rw [hkey] at hcop
    exact ⟨hn,hl,hd.1,hd.2.2.2.1,hcop⟩
  rw [physicalSmall_card_split N e, family_partition N e ρ P, Nat.cast_add, Nat.cast_add]
  exact add_le_add (add_le_add hs le_rfl) le_rfl

theorem occupied_card_nat {N : ℕ} {e ρ : ℝ} (hρ : 1 < ρ) :
    (occupied N e ρ).card ≤ (gridIndex ρ N+1)^3 := by
  classical
  let I := range (gridIndex ρ N+1)
  have hi : ∀ {t : ℕ}, 0 < t → t ≤ N → gridIndex ρ t ∈ I := by
    intro t ht htN
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast htN))
      (Real.log_pos hρ).le)
  have hsub : occupied N e ρ ⊆ I ×ˢ (I ×ˢ I) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨ha,hb,hr,_,_,_,_,_,hab,_,hbN,hrN,_,_⟩ :=
      physicalSmall_data (mem_filter.mp hx).1
    exact mem_product.mpr ⟨hi ha.pos (by omega),
      mem_product.mpr ⟨hi hb.pos (by omega), hi hr.pos (by omega)⟩⟩
  calc
    _ ≤ (I ×ˢ (I ×ˢ I)).card := card_le_card hsub
    _ = _ := by simp only [card_product, card_range, I]; ring

theorem occupied_card_log {N : ℕ} {e ρ : ℝ} (hρ : 1 < ρ)
    (hlog : 1 ≤ Real.log (N : ℝ)) :
    ((occupied N e ρ).card : ℝ) ≤
      (1/Real.log ρ+1)^3 * Real.log (N : ℝ)^3 := by
  have hf : (gridIndex ρ N : ℝ) ≤ Real.log (N : ℝ)/Real.log ρ :=
    Nat.floor_le (div_nonneg (by linarith) (Real.log_pos hρ).le)
  have hb : (gridIndex ρ N : ℝ)+1 ≤ (1/Real.log ρ+1)*Real.log (N : ℝ) := by
    calc
      _ ≤ Real.log (N : ℝ)/Real.log ρ+Real.log (N : ℝ) := add_le_add hf hlog
      _ = _ := by ring
  have hc : ((occupied N e ρ).card : ℝ) ≤ ((gridIndex ρ N : ℝ)+1)^3 := by
    exact_mod_cast (occupied_card_nat (N := N) (e := e) hρ)
  exact hc.trans ((pow_le_pow_left₀ (by positivity) hb 3).trans_eq (by ring))

theorem mesh_log_payment (A : ℕ) {ρ C σ : ℝ} (hρ : 1 < ρ)
    (hC : 0 ≤ C) (hσ : 0 < σ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ e : ℝ, ∀ E : Key → ℝ,
      (∀ k ∈ occupied N e ρ, E k ≤ C*(N : ℝ)/Real.log (N : ℝ)^(A+4)) →
      (∑ k ∈ occupied N e ρ, E k) ≤ σ*(N : ℝ)/Real.log (N : ℝ)^A := by
  let D := (1/Real.log ρ+1)^3
  let L := max 1 (D*(C/σ))
  refine ⟨Real.exp L, ?_⟩
  intro N hN e E hE
  have hn : 0 < (N : ℝ) := (Real.exp_pos L).trans_le hN
  have hL : L ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hn).mpr hN
  have hl : 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hL
  have hDC : D*(C/σ) ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hL
  calc
    _ ≤ ∑ _k ∈ occupied N e ρ, C*(N : ℝ)/Real.log (N : ℝ)^(A+4) := sum_le_sum hE
    _ = ((occupied N e ρ).card : ℝ)*(C*(N : ℝ)/Real.log (N : ℝ)^(A+4)) := by simp
    _ ≤ (D*Real.log (N : ℝ)^3)*(C*(N : ℝ)/Real.log (N : ℝ)^(A+4)) :=
      mul_le_mul_of_nonneg_right (occupied_card_log hρ hl) (by positivity)
    _ = σ*((D*Real.log (N : ℝ)^3)*((C/σ)*(N : ℝ)/Real.log (N : ℝ)^(A+4))) := by
      field_simp [hσ.ne']
    _ ≤ σ*((N : ℝ)/Real.log (N : ℝ)^A) :=
      mul_le_mul_of_nonneg_left (fouvryG9GridCost_scalar A hn.le (by linarith) hDC) hσ.le
    _ = _ := by ring

end U8Literal.Mesh

end

end

section

-- Source: U8MeshPayment

noncomputable section

open Finset

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace U8Literal.Mesh

def outerCenter (N : ℕ) (ρ δ η : ℝ) (k : Key) (P : Finset ℕ) (z : ℝ) : ℝ :=
  ∑ t ∈ outerTags true P (outerInternalLevel (OriginalU8.level N ρ δ k) η) η z,
    ∑ d ∈ (P.prod id).divisors,
      outerTerm true P (outerInternalLevel (OriginalU8.level N ρ δ k) η) η z t d *
        OriginalU8.center N ρ k d

theorem rectangles_paid (A : ℕ) {e ε δ η ρ σ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hεa : ε < 100/1327)
    (hεδ : ε < δ) (hδ : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8)
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) (hσ : 0 < σ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ P : Key → Finset ℕ, ∀ z : Key → ℝ,
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, p.Prime) →
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, p.Coprime N) →
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, (p : ℝ) < z k) →
      (∑ k ∈ occupied N e ρ, OriginalU8.sifted N ρ k (P k)) ≤
        (∑ k ∈ occupied N e ρ, outerCenter N ρ δ η k (P k) (z k)) +
          σ*(N : ℝ)/Real.log (N : ℝ)^A := by
  let c : ℝ := 4*2^(A+4)
  let C : ℝ := Real.exp (8*(η⁻¹)^3)*c+1
  let K : ℝ := 2/e
  have hK : 1 ≤ K := by dsimp [K]; apply (le_div_iff₀ he).mpr; linarith
  obtain ⟨Ns,hs⟩ := OriginalU8.sieve_fixed_eta_exceptional_paid (A+4)
    he he1 hε hεa hεδ hδ hη hηu (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Np,hp⟩ := OriginalU8.parameters he he1 hε hεa hεδ hδ.le
  obtain ⟨Ng,hg⟩ := g9WF_exists_internal_level_gate (hε.le.trans hεδ.le) hδ hη 0
  obtain ⟨Nm,hm⟩ := mesh_log_payment A hρ (show 0 ≤ C by dsimp [C,c]; positivity) hσ
  let L := max 1 (2*Real.log K)
  refine ⟨max Ns (max Np (max Ng (max Nm (Real.exp L)))), ?_⟩
  intro N hN P z hP hPN hcut
  have hNs := (le_max_left _ _).trans hN
  have hrest := (le_max_right _ _).trans hN
  have hNp := (le_max_left _ _).trans hrest
  have hrest₂ := (le_max_right _ _).trans hrest
  have hNg := (le_max_left _ _).trans hrest₂
  have hrest₃ := (le_max_right _ _).trans hrest₂
  have hNm := (le_max_left _ _).trans hrest₃
  have hNe : Real.exp L ≤ (N : ℝ) := (le_max_right _ _).trans hrest₃
  have hn : 0 < (N : ℝ) := (Real.exp_pos L).trans_le hNe
  have hL : L ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hn).mpr hNe
  have hlog : 1 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hL
  have hlarge : 2*Real.log K ≤ Real.log (N : ℝ) := (le_max_right _ _).trans hL
  have hn1 : 1 ≤ N := by
    exact_mod_cast (Real.one_le_exp (zero_le_one.trans (le_max_left _ _))).trans hNe
  have hlocal : ∀ k ∈ occupied N e ρ,
      OriginalU8.sifted N ρ k (P k) - outerCenter N ρ δ η k (P k) (z k) ≤
        C*(N : ℝ)/Real.log (N : ℝ)^(A+4) := by
    intro k hk
    have ho := Join.occupied_to_original hn1 hρ hk
    have hgeom := OriginalU8.geometry he hρ hρu ho
    have hparams := hp N hNp ρ hρ hρu k ho
    obtain ⟨_,_,_,hD,_⟩ := hg N ((2/3 : ℝ)*ρ^k.1) hNg hparams.2.2.1 hgeom.2.2.2.2
    change 2 ≤ outerInternalLevel (OriginalU8.level N ρ δ k) η at hD
    let x := 4*ρ^(k.2.1+k.2.2)*((2/3 : ℝ)*ρ^k.1)
    have hxlo : (N : ℝ)/K ≤ x := hgeom.2.1
    have hxhi : x ≤ 4*N := hgeom.2.2.1
    obtain ⟨hx0,hxl⟩ := fouvryG9GridCost_log_window hK hn hlarge hxlo
    have hxl0 : 0 < Real.log x := by linarith
    have hxq : 0 ≤ x/Real.log x^(A+4) := by positivity
    have hpoint := fouvryG9GridCost_one A hK hn hlog hlarge hxlo hxhi
      (E := x/Real.log x^(A+4)) (by rw [abs_of_nonneg hxq])
    rw [abs_of_nonneg hxq] at hpoint
    have htags := (outerTags_card_and_wellFactorable true (P k) (z k) hD hη hηu).1.le
    have hcost := mul_le_mul htags hpoint hxq (Real.exp_pos _).le
    have hpaid := hs N hNs ρ hρ hρu k ho (P k) (hP k hk) (hPN k hk) (z k) (hcut k hk)
    change OriginalU8.sifted N ρ k (P k) ≤ outerCenter N ρ δ η k (P k) (z k) +
      ((outerTags true (P k) (outerInternalLevel (OriginalU8.level N ρ δ k) η) η (z k)).card : ℝ)*
        (x/Real.log x^(A+4)) + 1*(N : ℝ)/Real.log (N : ℝ)^(A+4) at hpaid
    have heq : Real.exp (8*(η⁻¹)^3)*(c*(N : ℝ)/Real.log (N : ℝ)^(A+4)) +
        (N : ℝ)/Real.log (N : ℝ)^(A+4) = C*(N : ℝ)/Real.log (N : ℝ)^(A+4) := by
      dsimp [C]; ring
    change _ ≤ Real.exp (8*(η⁻¹)^3)*(c*(N : ℝ)/Real.log (N : ℝ)^(A+4)) at hcost
    apply (sub_le_iff_le_add).mpr
    calc
      _ ≤ outerCenter N ρ δ η k (P k) (z k) +
          Real.exp (8*(η⁻¹)^3)*(c*(N : ℝ)/Real.log (N : ℝ)^(A+4)) +
            1*(N : ℝ)/Real.log (N : ℝ)^(A+4) :=
        hpaid.trans (add_le_add (add_le_add le_rfl hcost) le_rfl)
      _ = _ := by rw [one_mul, add_assoc, heq, add_comm]
  have hsum := hm N hNm e
    (fun k => OriginalU8.sifted N ρ k (P k)-outerCenter N ρ δ η k (P k) (z k)) hlocal
  rw [sum_sub_distrib] at hsum
  linarith

theorem physicalSmall_paid (A : ℕ) {e ε δ η ρ σ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hεa : ε < 100/1327)
    (hεδ : ε < δ) (hδ : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8)
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) (hσ : 0 < σ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ P : Key → Finset ℕ, ∀ z : Key → ℝ,
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, p.Prime) →
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, p.Coprime N) →
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, (p : ℝ) < z k) →
      ((physicalSmall N).card : ℝ) ≤
        (∑ k ∈ occupied N e ρ, outerCenter N ρ δ η k (P k) (z k)) +
          σ*(N : ℝ)/Real.log (N : ℝ)^A +
            (familyBad N e ρ P).card + (smallPrefix N e).card := by
  obtain ⟨M,hM⟩ := rectangles_paid A he he1 hε hεa hεδ hδ hη hηu hρ hρu hσ
  refine ⟨max M 1, ?_⟩
  intro N hN P z hP hPN hcut
  have hn : 1 ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  exact (physicalSmall_family hn e hρ P).trans
    (add_le_add (add_le_add (hM N ((le_max_left _ _).trans hN) P z hP hPN hcut) le_rfl) le_rfl)

end U8Literal.Mesh

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9AnalyticDensity

noncomputable section

open Finset

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem g9ProgressionDensity_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 1 < K ∧
      ∀ η : ℝ, 0 < η → η < 1/8 → ∃ Q₀ : ℝ, 4 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ v : ℕ, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) → ∀ z : ℝ, 2 ≤ z → z ≤ Q^2 →
      (∀ p ∈ P, (p : ℝ) < z) →
      outerDensity true P (outerInternalLevel Q η) η z (progressionDensity v) ≤
        (∏ p ∈ P, (1-progressionDensity v p))*
          (jr1965F (Real.log Q/Real.log z)+
            C*(η+(η^8)⁻¹*Real.exp (6*K+2)*Real.log Q^(-(1/3 : ℝ)))) := by
  obtain ⟨C,hC,hupper⟩ := G9ExtendedUpper.exists_outerFamilyDensity_upper_extended
  obtain ⟨K,hK,hdim⟩ := exists_progressionOmega_dimensionOneProductBound
  refine ⟨C,hC,K,hK,?_⟩
  intro η hη hηu
  obtain ⟨Q₀,hQ₀,hQ⟩ := hupper η hη hηu
  refine ⟨Q₀,hQ₀,?_⟩
  intro Q hQN v P hP z hz hzQ hcut
  have h := hQ Q hQN P (fun p hp => (hP p hp).1) (progressionOmega v)
    (progressionOmega_isMultiplicative v)
    (fun p hp => progressionOmega_prime_nonneg_lt_one v (hP p hp).1 (hP p hp).2)
    z hz hzQ hcut K (by linarith) (hdim v P hP)
  change outerDensity true P (outerInternalLevel Q η) η z (primeDensity (progressionOmega v)) ≤
    (∏ p ∈ P, (1-primeDensity (progressionOmega v) p))*_ at h
  simpa only [primeDensity_progressionOmega] using h

theorem fouvryG9SievePrimes_odd {N : ℕ} (hEven : Even N) (z : ℝ) :
    ∀ p ∈ fouvryG9SievePrimes N z, p.Prime ∧ 2 < p := by
  intro p hp
  obtain ⟨hprime,hcop,_⟩ := (fouvryG9SievePrimes_mem N p z).mp hp
  have hpne : p ≠ 2 := by
    intro h
    subst p
    exact Nat.prime_two.coprime_iff_not_dvd.mp hcop (even_iff_two_dvd.mp hEven)
  exact ⟨hprime, by have := hprime.two_le; omega⟩

theorem g9WF_sqrt_cutoff {N T δ : ℝ} (hN : 4 ≤ N) (hT : 1 ≤ T)
    (hTu : T ≤ N^(1/10 : ℝ)) (hδ : 0 ≤ δ) (hδu : δ < 1/4) :
    2 ≤ Real.sqrt N ∧ Real.sqrt N ≤ (N^(5/9-δ)/T^(5/9 : ℝ))^2 := by
  have hN0 : 0 ≤ N := by linarith
  have hN1 : 1 ≤ N := by linarith
  obtain ⟨hlo,_⟩ := g9WF_level_window hN1 hT hTu hδ
  have hp0 : 0 ≤ N^(1/2-δ) := Real.rpow_nonneg hN0 _
  have heq : (N^(1/2-δ))^2 = N^(1-2*δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    congr 1
    ring
  constructor
  · nlinarith [Real.sq_sqrt hN0,Real.sqrt_nonneg N]
  · calc
      Real.sqrt N = N^(1/2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ N^(1-2*δ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = (N^(1/2-δ))^2 := heq.symm
      _ ≤ _ := by nlinarith

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9MainUpper

noncomputable section

open Finset Filter

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

def fouvryG9UpperFactor (N : ℕ) (Q C K η : ℝ) : ℝ :=
  jr1965F (Real.log Q/Real.log (Real.sqrt N))+
    C*(η+(η^8)⁻¹*Real.exp (6*K+2)*Real.log Q^(-(1/3 : ℝ)))

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9BaseEuler

noncomputable section

open Finset

open MathlibNt.SieveTheory

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

def fouvryG9BaseEuler (N : ℕ) (z : ℝ) : ℝ :=
  ∏ p ∈ fouvryG9SievePrimes N z, (1-1/((p : ℝ)-1))

theorem fouvryG9BaseEuler_eq_B10 (N : ℕ) (z : ℝ) :
    fouvryG9BaseEuler N z = goldbachB10PrimeProduct N z := by
  unfold fouvryG9BaseEuler goldbachB10PrimeProduct MertensTheorem.goldbachSieveProduct
  apply prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [fouvryG9SievePrimes,mem_filter,mem_range]
  constructor
  · rintro ⟨hb,hp,hc⟩
    exact ⟨hb,hp,hp.coprime_iff_not_dvd.mp hc⟩
  · rintro ⟨hb,hp,hn⟩
    exact ⟨hb,hp,hp.coprime_iff_not_dvd.mpr hn⟩

theorem fouvryG9BaseEuler_log_upper (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ z₀ : ℝ, 2 ≤ z₀ ∧ ∀ N : ℕ, 4 ≤ N → Even N → ∀ z : ℝ, z₀ ≤ z →
      fouvryG9BaseEuler N z*Real.log z ≤
        2*Real.exp (-Real.eulerMascheroniConstant)*(1+ζ)*SingularSeries.liuSingularSeries N := by
  simpa only [fouvryG9BaseEuler_eq_B10] using
    goldbachB10PrimeProduct_log_le_liuSingularSeries ζ hζ

theorem fouvryG9BaseEuler_sqrt_upper (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N →
      fouvryG9BaseEuler N (Real.sqrt N)*Real.log (N : ℝ) ≤
        4*Real.exp (-Real.eulerMascheroniConstant)*(1+ζ)*SingularSeries.liuSingularSeries N := by
  obtain ⟨z₀,hz₀,hbound⟩ := fouvryG9BaseEuler_log_upper ζ hζ
  refine ⟨max 4 (z₀^2),?_⟩
  intro N hN hEven
  have hN4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hzN : z₀^2 ≤ (N : ℝ) := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hz : z₀ ≤ Real.sqrt N := by
    nlinarith [Real.sq_sqrt hN0, Real.sqrt_nonneg (N : ℝ)]
  have h := hbound N (by exact_mod_cast hN4) hEven (Real.sqrt N) hz
  rw [Real.log_sqrt hN0] at h
  linarith

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9MainScalar

noncomputable section

open Filter Finset

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem fouvryG9MainScalar_initial {N : ℕ} {Q : ℝ}
    (hN : 1 < (N : ℝ)) (hQ : 1 < Q) (hQN : Q ≤ N) :
    jr1965F (Real.log Q / Real.log (Real.sqrt N)) =
      Real.exp Real.eulerMascheroniConstant * Real.log N / Real.log Q ∧
    Real.exp Real.eulerMascheroniConstant ≤
      jr1965F (Real.log Q / Real.log (Real.sqrt N)) := by
  have hn := Real.log_pos hN
  have hq := Real.log_pos hQ
  have hz : Real.log (Real.sqrt N) = Real.log N / 2 :=
    Real.log_sqrt (Nat.cast_nonneg N)
  have hqn := Real.log_le_log (by linarith : 0 < Q) hQN
  have hs : Real.log Q / Real.log (Real.sqrt N) ≤ 3 := by
    rw [hz]
    apply (div_le_iff₀ (by positivity : 0 < Real.log (N : ℝ) / 2)).2
    linarith
  rw [jr1965F_eq_of_le_three hs, hz]
  constructor
  · field_simp
  · apply (le_div_iff₀ (div_pos hq (by positivity))).2
    have hr : Real.log Q / (Real.log (N : ℝ) / 2) ≤ 2 :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    nlinarith [Real.exp_pos Real.eulerMascheroniConstant]

theorem fouvryG9MainScalar_normalize {N : ℕ} {Q C K η ζ A : ℝ}
    (hN : 1 < (N : ℝ)) (hQ : 1 < Q) (hQN : Q ≤ N) (hζ : 0 < ζ)
    (hV : 0 ≤ fouvryG9BaseEuler N (Real.sqrt N))
    (hbase : fouvryG9BaseEuler N (Real.sqrt N) * Real.log N ≤
      4 * Real.exp (-Real.eulerMascheroniConstant) * (1+ζ) *
        SingularSeries.liuSingularSeries N)
    (hA : 0 ≤ A) (hAu : A ≤ 1+ζ)
    (herr : C*(η+(η^8)⁻¹*Real.exp (6*K+2)*Real.log Q^(-(1/3 : ℝ))) ≤
      ζ*Real.exp Real.eulerMascheroniConstant) :
    fouvryG9BaseEuler N (Real.sqrt N)*A*fouvryG9UpperFactor N Q C K η ≤
      4*(1+ζ)^3*SingularSeries.liuSingularSeries N/Real.log Q := by
  obtain ⟨hF,hFlo⟩ := fouvryG9MainScalar_initial hN hQ hQN
  have hF0 : 0 ≤ jr1965F (Real.log Q / Real.log (Real.sqrt N)) :=
    (Real.exp_pos _).le.trans hFlo
  have hu : fouvryG9UpperFactor N Q C K η ≤
      (1+ζ)*jr1965F (Real.log Q / Real.log (Real.sqrt N)) := by
    unfold fouvryG9UpperFactor
    nlinarith [mul_le_mul_of_nonneg_left hFlo hζ.le]
  have hn := Real.log_pos hN
  have hq := Real.log_pos hQ
  have he : Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add]; simp
  calc
    _ ≤ fouvryG9BaseEuler N (Real.sqrt N)*A*
        ((1+ζ)*jr1965F (Real.log Q / Real.log (Real.sqrt N))) :=
      mul_le_mul_of_nonneg_left hu (mul_nonneg hV hA)
    _ ≤ fouvryG9BaseEuler N (Real.sqrt N)*(1+ζ)*
        ((1+ζ)*jr1965F (Real.log Q / Real.log (Real.sqrt N))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAu hV)
        (mul_nonneg (by linarith) hF0)
    _ = (fouvryG9BaseEuler N (Real.sqrt N)*Real.log N)*
        ((1+ζ)^2*Real.exp Real.eulerMascheroniConstant/Real.log Q) := by rw [hF]; ring
    _ ≤ (4*Real.exp (-Real.eulerMascheroniConstant)*(1+ζ)*
        SingularSeries.liuSingularSeries N)*
        ((1+ζ)^2*Real.exp Real.eulerMascheroniConstant/Real.log Q) :=
      mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = 4*(1+ζ)^3*SingularSeries.liuSingularSeries N*
        (Real.exp (-Real.eulerMascheroniConstant)*Real.exp Real.eulerMascheroniConstant)/Real.log Q := by ring
    _ = _ := by rw [he]; ring

theorem fouvryG9MainScalar_cube {x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ 1) :
    (1+x)^3 ≤ 1+7*x := by
  have h2 : x^2 ≤ x := by nlinarith
  have h3 : x^3 ≤ x^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr h2)]
  nlinarith

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: OriginalDensity

noncomputable section

open Finset Filter

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8

def actualCenter (N : ℕ) (ρ δ η : ℝ) (k : ℕ × ℕ × ℕ) (P : Finset ℕ) (z : ℝ) : ℝ :=
  ∑ t ∈ outerTags true P (outerInternalLevel (level N ρ δ k) η) η z,
    ∑ d ∈ (P.prod id).divisors,
      outerTerm true P (outerInternalLevel (level N ρ δ k) η) η z t d * center N ρ k d

def rectangleMass (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) : ℝ :=
  ∑ m ∈ products (labels N ρ k), ∑ n ∈ primeSupport N ρ k,
    alpha (labels N ρ k) m * beta N n

def eulerMass (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) (P : Finset ℕ) : ℝ :=
  ∑ m ∈ products (labels N ρ k), ∑ n ∈ primeSupport N ρ k,
    alpha (labels N ρ k) m * beta N n * (∏ p ∈ P, (1-progressionDensity (m*n) p))

theorem beta_nonneg (N n : ℕ) : 0 ≤ beta N n := by
  unfold beta primeSWBeta
  split_ifs <;> norm_num

theorem rectangleMass_nonneg (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) :
    0 ≤ rectangleMass N ρ k := by
  exact sum_nonneg fun m _ => sum_nonneg fun n _ =>
    mul_nonneg (alpha_nonneg _ m) (beta_nonneg N n)

theorem actualCenter_eq_density (N : ℕ) (ρ δ η : ℝ) (k : ℕ × ℕ × ℕ)
    (P : Finset ℕ) (z : ℝ) :
    actualCenter N ρ δ η k P z =
      ∑ m ∈ products (labels N ρ k), ∑ n ∈ primeSupport N ρ k,
        alpha (labels N ρ k) m * beta N n *
          outerDensity true P (outerInternalLevel (level N ρ δ k) η) η z
            (progressionDensity (m*n)) :=
  g9IntegerFibreCenter_outerDensity true P _ η z _ _ _ _

theorem eulerMass_le {N : ℕ} {e ρ : ℝ} (hN : 1 ≤ (N : ℝ))
    (he : 0 < e) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (k : ℕ × ℕ × ℕ) (hne : Occupied N e ρ k)
    (h8 : 8 ≤ (N : ℝ)^(100/1327 : ℝ))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    eulerMass N ρ k P ≤ g9BaseEuler P *
      (1+1/((N : ℝ)^(100/1327 : ℝ)/2-2))^3 * rectangleMass N ρ k := by
  obtain ⟨_,_,_,hlo,_⟩ := geometry he hρ hρu hne
  have hbig : 3 ≤ ρ^k.1 := by linarith
  apply g9_weighted_euler_three_primes_le P _ _ hP
    (alpha (labels N ρ k)) (beta N)
    (fun m _ => alpha_nonneg _ m) (fun n _ => beta_nonneg N n) (by linarith)
  · intro m hm _
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    obtain ⟨_,_,hp,hr,_,hpN,_,_,_,_,hpr⟩ := (labels_mem N ρ k q.1 q.2).mp hq
    have ha : (N : ℝ)^(100/1327 : ℝ) ≤ (N : ℝ)^(1/3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hpr' : (q.1 : ℝ) ≤ q.2 := by exact_mod_cast hpr
    exact ⟨q.1,q.2,hp,hr,rfl,by linarith,by linarith⟩
  · intro n hn hb
    have hp : n.Prime := by
      by_contra hp
      simp [beta,primeSWBeta,hp] at hb
    have hnlo := ((primeSupport_mem hρ hρu k hbig hne n).mp hn).2.1
    exact ⟨hp,by linarith⟩

theorem actualCenter_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 1 < K ∧
      ∀ δ η : ℝ, 0 ≤ δ → δ < 1/4 → 0 < η → η < 1/8 →
      ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N →
      ∀ e ρ : ℝ, 0 < e → 1 < ρ → ρ ≤ 5/4 → ∀ k : ℕ × ℕ × ℕ,
      Occupied N e ρ k →
      let Q := level N ρ δ k
      let P := fouvryG9SievePrimes N (Real.sqrt N)
      2 ≤ outerInternalLevel Q η ∧
      0 ≤ fouvryG9UpperFactor N Q C K η ∧
      actualCenter N ρ δ η k P (Real.sqrt N) ≤
        fouvryG9UpperFactor N Q C K η *
          (fouvryG9BaseEuler N (Real.sqrt N) *
            (1+1/((N : ℝ)^(100/1327 : ℝ)/2-2))^3 * rectangleMass N ρ k) := by
  obtain ⟨C,hC,K,hK,hden⟩ := g9ProgressionDensity_upper
  refine ⟨C,hC,K,hK,?_⟩
  intro δ η hδ hδu hη hηu
  obtain ⟨Q₀,hQ₀,hupper⟩ := hden η hη hηu
  obtain ⟨Nw,hw⟩ := g9WF_exists_internal_level_gate hδ (by linarith) hη Q₀
  obtain ⟨Ng,hg⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le 8 0 (100/1327) (by norm_num))
  refine ⟨max Nw (max Ng 4),?_⟩
  intro N hN hEven e ρ he hρ hρu k hne
  have hNw := (le_max_left _ _).trans hN
  have hrest := (le_max_right _ _).trans hN
  have hNg := (le_max_left _ _).trans hrest
  have hN4 : (4 : ℝ) ≤ N := (le_max_right _ _).trans hrest
  have h8 : 8 ≤ (N : ℝ)^(100/1327 : ℝ) := by simpa using hg N hNg
  let T := (2/3 : ℝ)*ρ^k.1
  let Q := level N ρ δ k
  let P := fouvryG9SievePrimes N (Real.sqrt N)
  obtain ⟨_,_,_,hlo,hhi⟩ := geometry he hρ hρu hne
  have hT : 1 ≤ T := by dsimp [T]; linarith
  obtain ⟨_,_,hQq,hD,hQN⟩ := hw N T hNw hT hhi
  have hQ4 : 4 ≤ Q := hQ₀.trans hQq
  obtain ⟨hz,hzQ⟩ := g9WF_sqrt_cutoff hN4 hT hhi hδ hδu
  have hfactor : 0 ≤ fouvryG9UpperFactor N Q C K η := by
    unfold fouvryG9UpperFactor
    have hh := (fouvryG9MainScalar_initial (by linarith : 1 < (N : ℝ))
      (by linarith : 1 < Q) hQN).2
    have hF := (Real.exp_pos _).le.trans hh
    have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
    exact add_nonneg hF (mul_nonneg hC.le (by positivity))
  refine ⟨hD,hfactor,?_⟩
  have hmain : actualCenter N ρ δ η k P (Real.sqrt N) ≤
      fouvryG9UpperFactor N Q C K η * eulerMass N ρ k P := by
    rw [actualCenter_eq_density]
    unfold eulerMass
    simp only [mul_sum]
    apply sum_le_sum
    intro m _
    apply sum_le_sum
    intro n _
    have hp := hupper Q hQq (m*n) P (fouvryG9SievePrimes_odd hEven _)
      (Real.sqrt N) hz hzQ (fun p hp => (fouvryG9SievePrimes_mem N p _ |>.mp hp).2.2)
    have hh := mul_le_mul_of_nonneg_left hp
      (mul_nonneg (alpha_nonneg (labels N ρ k) m) (beta_nonneg N n))
    exact hh.trans_eq (by unfold fouvryG9UpperFactor; ring)
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (eulerMass_le (by linarith) he hρ hρu k hne h8 P (fouvryG9SievePrimes_odd hEven _)) hfactor)

end OriginalU8

end

end

section

-- Source: OriginalScalar

noncomputable section

open Filter Finset

open MathlibNt.SieveTheory

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8

theorem scalar_payment (a C K τ : ℝ) (ha : 0 < a) (hC : 0 < C) (_hK : 1 < K)
    (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ η < 1/8 ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/4 →
      ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N →
        ∀ T : ℝ, 1 ≤ T → T ≤ (N : ℝ)^(1/10 : ℝ) →
          let Q := (N : ℝ)^(5/9-δ)/T^(5/9 : ℝ)
          fouvryG9BaseEuler N (Real.sqrt N)*
            (1+1/((N : ℝ)^a/2-2))^3*fouvryG9UpperFactor N Q C K η ≤
              4*(1+τ)*SingularSeries.liuSingularSeries N/Real.log Q := by
  let ζ : ℝ := min (τ/7) 1
  have hζ : 0 < ζ := lt_min (by positivity) (by norm_num)
  have hζ1 : ζ ≤ 1 := min_le_right _ _
  have hζτ : 7*ζ ≤ τ := by have := min_le_left (τ/7) (1 : ℝ); dsimp [ζ]; linarith
  have hbudget : (1+ζ)^3 ≤ 1+τ :=
    (fouvryG9MainScalar_cube hζ.le hζ1).trans (by linarith)
  let η : ℝ := min (1/16) (ζ*Real.exp Real.eulerMascheroniConstant/(4*C))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηu : η < 1/8 := (min_le_left _ _).trans_lt (by norm_num)
  have hηpay : C*η ≤ ζ*Real.exp Real.eulerMascheroniConstant/2 := by
    have h := (le_div_iff₀ (show 0 < 4*C by positivity)).1 (min_le_right (1/16) (ζ*Real.exp Real.eulerMascheroniConstant/(4*C)))
    change η*(4*C) ≤ ζ*Real.exp Real.eulerMascheroniConstant at h
    nlinarith [Real.exp_pos Real.eulerMascheroniConstant]
  have htail : Tendsto (fun Q : ℝ =>
      C*((η^8)⁻¹*Real.exp (6*K+2)*Real.log Q^(-(1/3 : ℝ)))) atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
      Real.tendsto_log_atTop
    simpa only [mul_zero, Function.comp_apply] using (h.const_mul ((η^8)⁻¹*Real.exp (6*K+2))).const_mul C
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp
    ((tendsto_order.1 htail).2 (ζ*Real.exp Real.eulerMascheroniConstant/2) (by positivity))
  obtain ⟨Nb,hb⟩ := fouvryG9BaseEuler_sqrt_upper ζ hζ
  obtain ⟨Nc,hc⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop ha).eventually_ge_atTop
      (2*(2+7/ζ)))
  refine ⟨η,hη,hηu,?_⟩
  intro δ hδ hδu
  obtain ⟨Nw,hw⟩ := g9WF_exists_internal_level_gate hδ (by linarith) hη (max Q₀ 4)
  refine ⟨max 4 (max Nb (max Nc Nw)),?_⟩
  intro N hN hEven T hT hTu
  have hN4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hrest := (le_max_right _ _).trans hN
  have hNb := (le_max_left _ _).trans hrest
  have hrest2 := (le_max_right _ _).trans hrest
  have hNc := (le_max_left _ _).trans hrest2
  have hNw := (le_max_right _ _).trans hrest2
  have hN1 : 1 < (N : ℝ) := by linarith
  let Q := (N : ℝ)^(5/9-δ)/T^(5/9 : ℝ)
  obtain ⟨_,_,hQQ,_,hQN⟩ := hw N T hNw hT hTu
  have hQ4 : 4 ≤ Q := (le_max_right _ _).trans hQQ
  have hQ1 : 1 < Q := by linarith
  have herr : C*(η+(η^8)⁻¹*Real.exp (6*K+2)*Real.log Q^(-(1/3 : ℝ))) ≤
      ζ*Real.exp Real.eulerMascheroniConstant := by
    have ht := hQ₀ Q ((le_max_left _ _).trans hQQ)
    linarith
  have hg := hc (N : ℝ) hNc
  have hd : 0 < (N : ℝ)^a/2-2 := by
    have : 0 < 7/ζ := by positivity
    linarith
  have hx : 0 ≤ 1/((N : ℝ)^a/2-2) := by positivity
  have hxu : 1/((N : ℝ)^a/2-2) ≤ ζ/7 := by
    apply (div_le_iff₀ hd).2
    have hg' : 7/ζ ≤ (N : ℝ)^a/2-2 := by linarith
    have hh := mul_le_mul_of_nonneg_left hg' (show 0 ≤ ζ/7 by positivity)
    field_simp at hh
    nlinarith
  have hcorr : (1+1/((N : ℝ)^a/2-2))^3 ≤ 1+ζ := by
    have hx1 : 1/((N : ℝ)^a/2-2) ≤ 1 := hxu.trans (by linarith)
    have hh := fouvryG9MainScalar_cube hx hx1
    linarith
  have hV : 0 ≤ fouvryG9BaseEuler N (Real.sqrt N) := by
    unfold fouvryG9BaseEuler
    apply prod_nonneg
    intro p hp
    have hodd := (fouvryG9SievePrimes_odd hEven (Real.sqrt N) p hp).2
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hodd
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith : 0 < (p : ℝ)-1)).2
    linarith
  have hbase := hb N hNb hEven
  have hSS : 0 ≤ SingularSeries.liuSingularSeries N := by
    have hh := (mul_nonneg hV (Real.log_pos hN1).le).trans hbase
    exact nonneg_of_mul_nonneg_right hh (by positivity)
  have hnorm := fouvryG9MainScalar_normalize hN1 hQ1 hQN hζ hV hbase
    (by positivity : 0 ≤ (1+1/((N : ℝ)^a/2-2))^3) hcorr herr
  exact hnorm.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : 4*(1+ζ)^3 ≤ 4*(1+τ)) hSS)
      (Real.log_pos hQ1).le)

end OriginalU8

end

end

section

-- Source: OriginalNormalized

noncomputable section

open Finset Filter

open MathlibNt.SieveTheory

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8

theorem actualCenter_normalized (τ : ℝ) (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ η < 1/8 ∧ ∀ δ : ℝ, 0 ≤ δ → δ < 1/4 →
      ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N →
      ∀ e ρ : ℝ, 0 < e → 1 < ρ → ρ ≤ 5/4 → ∀ k : ℕ × ℕ × ℕ,
      Occupied N e ρ k →
      actualCenter N ρ δ η k (fouvryG9SievePrimes N (Real.sqrt N)) (Real.sqrt N) ≤
        4*(1+τ)*SingularSeries.liuSingularSeries N / Real.log (level N ρ δ k) *
          rectangleMass N ρ k := by
  obtain ⟨C,hC,K,hK,hmain⟩ := actualCenter_upper
  obtain ⟨η,hη,hηu,hpay⟩ := scalar_payment (100/1327) C K τ (by norm_num) hC hK hτ
  refine ⟨η,hη,hηu,?_⟩
  intro δ hδ hδu
  obtain ⟨Nd,hd⟩ := hmain δ η hδ hδu hη hηu
  obtain ⟨Ns,hs⟩ := hpay δ hδ hδu
  obtain ⟨Ng,hg⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le 6 0 (100/1327) (by norm_num))
  refine ⟨max Nd (max Ns Ng),?_⟩
  intro N hN hEven e ρ he hρ hρu k hne
  have hNd := (le_max_left _ _).trans hN
  have hr := (le_max_right _ _).trans hN
  have hNs := (le_max_left _ _).trans hr
  have hNg := (le_max_right _ _).trans hr
  have h6 : 6 ≤ (N : ℝ)^(100/1327 : ℝ) := by simpa using hg N hNg
  obtain ⟨_,_,_,hlo,hhi⟩ := geometry he hρ hρu hne
  have hT : 1 ≤ (2/3 : ℝ)*ρ^k.1 := by linarith
  have hm := (hd N hNd hEven e ρ he hρ hρu k hne).2.2
  have hp := hs N hNs hEven ((2/3 : ℝ)*ρ^k.1) hT hhi
  calc
    _ ≤ _ := hm
    _ = (fouvryG9BaseEuler N (Real.sqrt N)*
        (1+1/((N : ℝ)^(100/1327 : ℝ)/2-2))^3 *
        fouvryG9UpperFactor N (level N ρ δ k) C K η) * rectangleMass N ρ k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (rectangleMass_nonneg N ρ k)

end OriginalU8

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9RectanglePrefixFinite

noncomputable section

open Finset

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem fouvryG9RectanglePrefix_index_unique {ρ x : ℝ} (hρ : 1 < ρ)
    {i j : ℕ} (hi : ρ^i ≤ x ∧ x < ρ^(i+1))
    (hj : ρ^j ≤ x ∧ x < ρ^(j+1)) : i = j := by
  apply le_antisymm
  · by_contra h
    have hji : j+1 ≤ i := by omega
    have hp := pow_le_pow_right₀ hρ.le hji
    exact (not_lt_of_ge (hp.trans hi.1)) hj.2
  · by_contra h
    have hij : i+1 ≤ j := by omega
    have hp := pow_le_pow_right₀ hρ.le hij
    exact (not_lt_of_ge (hp.trans hj.1)) hi.2

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9RectanglePrefixPNT

noncomputable section

open Finset Filter

open LiLiuPrereqBuchstab

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem fouvryG9RectanglePrefix_uniform_PNT {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ Y : ℝ, 3 ≤ Y ∧ ∀ y ≥ Y, ∀ x ≥ y,
      primePi x ≤ (1+ζ)*(x/Real.log x) := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (tendsto_primeErrorEnvelope.eventually (gt_mem_nhds hζ))
  refine ⟨max 3 (max primeErrorStart A), le_max_left _ _, ?_⟩
  intro y hy x hx
  have hstart : primeErrorStart ≤ y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hy)
  have henv : primeErrorEnvelope y ≤ ζ :=
    (hA y ((le_max_right _ _).trans ((le_max_right _ _).trans hy))).le
  have hx1 : 1 < x := by linarith [primeErrorStart_spec.1]
  have hm : 0 ≤ x/Real.log x := (div_pos (by linarith) (Real.log_pos hx1)).le
  have herr := (le_abs_self (primePi x-x/Real.log x)).trans
    (primePi_error_le hstart hx)
  have hmul := mul_le_mul_of_nonneg_right henv hm
  nlinarith

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9PrefixWeights

noncomputable section

open Finset

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

def fouvryG9FirstWeight (N : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  1 / (((5/9 : ℝ)*(1-Real.log (n : ℝ)/Real.log (N : ℝ))-δ)*Real.log (N : ℝ))

theorem fouvryG9FirstDenominator_pos {N n : ℕ} {δ : ℝ}
    (hN : 1 < (N : ℝ)) (hδ : δ < 1/4) (hn : 0 < n)
    (hnu : (n : ℝ) < (N : ℝ)^(1/10 : ℝ)) :
    0 < (((5/9 : ℝ)*(1-Real.log (n : ℝ)/Real.log (N : ℝ))-δ)*Real.log (N : ℝ)) := by
  have hLN := Real.log_pos hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu := Real.log_lt_log hn0 hnu
  rw [Real.log_rpow hN0] at hu
  have huv : Real.log (n : ℝ)/Real.log (N : ℝ) < 1/10 :=
    (div_lt_iff₀ hLN).mpr (by linarith)
  apply mul_pos _ hLN
  linarith

theorem fouvryG9RectanglePrefix_log_eq {N n s : ℕ} {ρ : ℝ}
    (hN : 1 < (N : ℝ)) (hρ : 0 < ρ) (hn : 0 < n) (hs : 0 < s) :
    Real.log (ρ^3*(N : ℝ)/((n : ℝ)*s)) =
      Real.log (N : ℝ)*(1+3*Real.log ρ/Real.log (N : ℝ)-
        Real.log (n : ℝ)/Real.log (N : ℝ)-Real.log (s : ℝ)/Real.log (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Real.log_div (mul_pos (pow_pos hρ 3) hN0).ne' (mul_pos hn0 hs0).ne',
    Real.log_mul (pow_pos hρ 3).ne' hN0.ne',Real.log_mul hn0.ne' hs0.ne',Real.log_pow]
  have hLN := (Real.log_pos hN).ne'
  field_simp
  ring

theorem fouvryG9RectanglePrefix_kernel_term {N n s : ℕ} {ρ : ℝ}
    (hN : 1 < (N : ℝ)) (hρ : 0 < ρ) (hn : 0 < n) (hs : 0 < s) (δ ζ : ℝ) :
    fouvryG9FirstWeight N δ n *
      ((1+ζ)*(ρ^3*(N : ℝ)/((n : ℝ)*s))/Real.log (ρ^3*(N : ℝ)/((n : ℝ)*s))) =
      ((1+ζ)*ρ^3*(N : ℝ)/Real.log (N : ℝ)^2) *
        (1/((n : ℝ)*s*(1+3*Real.log ρ/Real.log (N : ℝ)-
          Real.log (n : ℝ)/Real.log (N : ℝ)-Real.log (s : ℝ)/Real.log (N : ℝ))*
          ((5/9 : ℝ)*(1-Real.log (n : ℝ)/Real.log (N : ℝ))-δ))) := by
  rw [fouvryG9RectanglePrefix_log_eq hN hρ hn hs]
  unfold fouvryG9FirstWeight
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9RelaxedIntegral

noncomputable section

open scoped BigOperators Topology

open Filter Finset

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight

open PrimeReciprocalLogRectangle PrimeReciprocalLogScale

def fouvryG9RelaxedIntegralCorner (n : ℕ) (δ : ℝ) (q : Fin n × Fin n) : ℝ :=
  1 / ((1-goldbachB9AlphaGridPoint n (q.1+1)-goldbachB9BetaGridPoint n (q.2+1))*
    ((5/9 : ℝ)*(1-goldbachB9AlphaGridPoint n (q.1+1))-δ))

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9RelaxedIntegralFinite

noncomputable section

open scoped BigOperators Topology

open Filter Finset

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight

open PrimeReciprocalLogRectangle PrimeReciprocalLogScale

theorem fouvryG9RelaxedIntegral_corner_pos {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : δ ≤ 1/4) (q : Fin n × Fin n) :
    0 < fouvryG9RelaxedIntegralCorner n δ q := by
  have hg := goldbachB9LogGridCell_cornerGap_pos hn q
  have ha := goldbachB9AlphaGridPoint_succ_le_end hn q.1.isLt
  unfold fouvryG9RelaxedIntegralCorner
  apply one_div_pos.mpr
  exact mul_pos hg (by linarith)

theorem fouvryG9RelaxedIntegral_term_le_corner {n N : ℕ} (hn : 0 < n)
    {ρ δ : ℝ} (hN : 2 ≤ N) (hρ : 1 < ρ) (hδ : δ ≤ 1/4)
    (q : Fin n × Fin n) (rs : ℕ × ℕ)
    (hrect : LiuPairInLogRectangle N
      (goldbachB9AlphaGridPoint n q.1) (goldbachB9AlphaGridPoint n (q.1+1))
      (goldbachB9BetaGridPoint n q.2) (goldbachB9BetaGridPoint n (q.2+1)) rs)
    (hr : rs.1.Prime) (hs : rs.2.Prime) :
    1 / ((rs.1 : ℝ)*rs.2*(1+3*Real.log ρ/Real.log (N : ℝ)-
      primeLogExponent N rs.1-primeLogExponent N rs.2)*
      ((5/9 : ℝ)*(1-primeLogExponent N rs.1)-δ)) ≤
    fouvryG9RelaxedIntegralCorner n δ q * (1/((rs.1 : ℝ)*rs.2)) := by
  have hrp : (0 : ℝ) < rs.1 := by exact_mod_cast hr.pos
  have hsp : (0 : ℝ) < rs.2 := by exact_mod_cast hs.pos
  have hln : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hw : 0 ≤ 3*Real.log ρ/Real.log (N : ℝ) := by
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_pos hρ).le) hln.le
  have hg := goldbachB9LogGridCell_cornerGap_pos hn q
  have ha := goldbachB9AlphaGridPoint_succ_le_end hn q.1.isLt
  have ht : 0 < (5/9 : ℝ)*(1-goldbachB9AlphaGridPoint n (q.1+1))-δ := by linarith
  have hgap : 1-goldbachB9AlphaGridPoint n (q.1+1)-goldbachB9BetaGridPoint n (q.2+1) ≤
      1+3*Real.log ρ/Real.log (N : ℝ)-primeLogExponent N rs.1-primeLogExponent N rs.2 := by
    linarith [hrect.2.1, hrect.2.2.2]
  have hweight : (5/9 : ℝ)*(1-goldbachB9AlphaGridPoint n (q.1+1))-δ ≤
      (5/9 : ℝ)*(1-primeLogExponent N rs.1)-δ := by linarith [hrect.2.1]
  have hd := mul_le_mul hgap hweight ht.le (hg.le.trans hgap)
  calc
    _ ≤ 1 / (((rs.1 : ℝ)*rs.2)*
        ((1-goldbachB9AlphaGridPoint n (q.1+1)-goldbachB9BetaGridPoint n (q.2+1))*
        ((5/9 : ℝ)*(1-goldbachB9AlphaGridPoint n (q.1+1))-δ))) := by
      apply one_div_le_one_div_of_le (by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hd (mul_pos hrp hsp).le
    _ = _ := by
      unfold fouvryG9RelaxedIntegralCorner
      simp only [one_div, mul_inv]
      ring

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9RelaxedIntegralEventual

noncomputable section

open scoped BigOperators Topology

open Filter Finset

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight

open PrimeReciprocalLogRectangle

theorem fouvryG9RelaxedIntegral_curve_eventually (ρ h : ℝ) (hρ : 1 < ρ) (hh : 0 < h) :
    ∀ᶠ N : ℕ in atTop, 1+3*Real.log ρ/Real.log (N : ℝ) ≤ 1+h := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (3*Real.log ρ/h)),
    eventually_ge_atTop (2 : ℕ)] with N hN hN2
  have hln : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hc : 0 < 3*Real.log ρ := mul_pos (by norm_num) (Real.log_pos hρ)
  have hmul := (div_le_iff₀ hh).mp hN
  have hdiv : 3*Real.log ρ/Real.log (N : ℝ) ≤ h := (div_le_iff₀ hln).mpr (by nlinarith)
  linarith

theorem fouvryG9RelaxedIntegral_corner_delta {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1/8) (q : Fin n × Fin n) :
    fouvryG9RelaxedIntegralCorner n δ q ≤
      (1+6*δ)*fouvryG9RelaxedIntegralCorner n 0 q := by
  let g := 1-goldbachB9AlphaGridPoint n (q.1+1)-goldbachB9BetaGridPoint n (q.2+1)
  let t := (5/9 : ℝ)*(1-goldbachB9AlphaGridPoint n (q.1+1))
  have hg : 0 < g := goldbachB9LogGridCell_cornerGap_pos hn q
  have ha := goldbachB9AlphaGridPoint_succ_le_end hn q.1.isLt
  have ht : (10/27 : ℝ) ≤ t := by dsimp [t]; linarith
  have htd : 0 < t-δ := by linarith
  have htp : 0 < t := by linarith
  have haux : 0 ≤ δ*(6*t-1-6*δ) := mul_nonneg hδ0 (by linarith)
  have hbase : 1/(t-δ) ≤ (1+6*δ)/t := by
    apply (div_le_div_iff₀ htd htp).mpr
    nlinarith
  change 1/(g*(t-δ)) ≤ (1+6*δ)*(1/(g*(t-0)))
  simpa only [sub_zero, one_div, mul_inv, div_eq_mul_inv, mul_assoc, mul_left_comm,
    mul_comm, one_mul] using mul_le_mul_of_nonneg_left hbase (inv_pos.mpr hg).le

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9RelaxedIntegralContinuous

noncomputable section

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem fouvryG9RelaxedIntegral_continuous_corner_error {u v x y m : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hux : u ≤ x) (hvy : v ≤ y)
    (hx : x ≤ 1/3) (hy : y ≤ 1/2) (hm : 0 ≤ m)
    (hdx : x-u ≤ m) (hdy : y-v ≤ m) :
    1/((1-x-y)*(1-x)) ≤ 1/((1-u-v)*(1-u)) + 243*m := by
  let A := (1-x-y)*(1-x)
  let B := (1-u-v)*(1-u)
  have hga : (1/6 : ℝ) ≤ 1-x-y := by linarith
  have hta : (2/3 : ℝ) ≤ 1-x := by linarith
  have ha : (1/9 : ℝ) ≤ A := by
    have := mul_le_mul hga hta (by norm_num) (by linarith : 0 ≤ 1-x-y)
    dsimp [A]; nlinarith
  have hgab : 1-x-y ≤ 1-u-v := by linarith
  have htab : 1-x ≤ 1-u := by linarith
  have hab : A ≤ B := mul_le_mul hgab htab (by linarith) (by linarith)
  have hb : (1/9 : ℝ) ≤ B := ha.trans hab
  have hap : 0 < A := by linarith
  have hbp : 0 < B := by linarith
  have habprod : (1/81 : ℝ) ≤ A*B := by
    have := mul_le_mul ha hb (by norm_num) hap.le
    nlinarith
  have hdiff : B-A ≤ 3*m := by
    have h1 := mul_nonneg (sub_nonneg.mpr hux) (show 0 ≤ u+x+v by linarith)
    have h2 := mul_nonneg (sub_nonneg.mpr hvy) (show 0 ≤ x by linarith)
    dsimp [A, B]
    nlinarith
  have herror : (B-A)/(A*B) ≤ 243*m := by
    apply (div_le_iff₀ (mul_pos hap hbp)).mpr
    have := mul_le_mul_of_nonneg_left habprod (show 0 ≤ 243*m by positivity)
    nlinarith
  have heq : 1/A-1/B = (B-A)/(A*B) := by field_simp
  change 1/A ≤ 1/B+243*m
  rw [← heq] at herror
  linarith

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9WeightedBoundary

open MeasureTheory Set

open scoped BigOperators Interval

noncomputable section

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight PrimeReciprocalLogRectangle

set_option maxHeartbeats 800000 in

def fouvryG9WeightedIntegrand (x : ℝ × ℝ) : ℝ :=
  1 / (x.1*x.2*(1-x.1-x.2)*(1-x.1))

set_option maxHeartbeats 800000 in

theorem continuousOn_fouvryG9WeightedIntegrand :
    ContinuousOn fouvryG9WeightedIntegrand goldbachB9LogAmbientBox := by
  have hg : Continuous (fun x : ℝ × ℝ => 1 - x.1 - x.2) :=
    (continuous_const.sub continuous_fst).sub continuous_snd
  have hq : Continuous (fun x : ℝ × ℝ => 1 - x.1) :=
    continuous_const.sub continuous_fst
  have hd := ((continuous_fst.mul continuous_snd).mul hg).mul hq
  refine continuousOn_const.div hd.continuousOn fun x hx => ?_
  change x.1 * x.2 * (1 - x.1 - x.2) * (1 - x.1) ≠ 0
  have hgap := goldbachB9LogAmbientBox_gap hx
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith [hx.1.1])
    (by linarith [hx.2.1])) (by linarith)) (by linarith [hx.1.2])

set_option maxHeartbeats 800000 in

theorem integrableOn_fouvryG9WeightedIntegrand {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (hsub : s ⊆ goldbachB9LogAmbientBox) :
    IntegrableOn fouvryG9WeightedIntegrand s := by
  apply ContinuousOn.integrableOn_of_subset_isCompact continuousOn_fouvryG9WeightedIntegrand
    isCompact_goldbachB9LogAmbientBox hs hsub
  exact (lt_of_le_of_lt (measure_mono hsub)
    isCompact_goldbachB9LogAmbientBox.measure_lt_top).ne

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9WeightedBoundaryGeometry

open MeasureTheory Set

noncomputable section

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

set_option maxHeartbeats 800000 in

def fouvryG9WeightedRightStrip (n : ℕ) : Set (ℝ × ℝ) :=
  Ioc (1/10) (1/10 + goldbachB9AlphaGridStep n) ×ˢ Icc (1/4) (1/2)

set_option maxHeartbeats 800000 in

theorem measurableSet_fouvryG9WeightedRightStrip (n : ℕ) :
    MeasurableSet (fouvryG9WeightedRightStrip n) :=
  measurableSet_Ioc.prod measurableSet_Icc

set_option maxHeartbeats 800000 in

theorem volume_fouvryG9WeightedRightStrip (n : ℕ) :
    volume (fouvryG9WeightedRightStrip n) = ENNReal.ofReal ((17/240 : ℝ)/n) := by
  unfold fouvryG9WeightedRightStrip
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
  rw [add_sub_cancel_left, ← ENNReal.ofReal_mul (by
    unfold goldbachB9AlphaGridStep goldbachB9AlphaGridWidth; positivity)]
  congr 1
  unfold goldbachB9AlphaGridStep goldbachB9AlphaGridWidth
  ring

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9WeightedBoundaryKernel

open MeasureTheory Set

open scoped BigOperators Interval

noncomputable section

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight PrimeReciprocalLogRectangle

set_option maxHeartbeats 800000 in

theorem fouvryG9Weighted_kernel_bounds {x : ℝ × ℝ}
    (hx : x ∈ goldbachB9LogAmbientBox) :
    0 ≤ 1/((1-x.1-x.2)*(1-x.1)) ∧ 1/((1-x.1-x.2)*(1-x.1)) ≤ 9 := by
  have hg := goldbachB9LogAmbientBox_gap hx
  have ht : (2/3 : ℝ) ≤ 1-x.1 := by linarith [hx.1.2]
  have hp : (1/9 : ℝ) ≤ (1-x.1-x.2)*(1-x.1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr ht)]
  constructor
  · exact one_div_nonneg.mpr (by linarith)
  · rw [div_le_iff₀ (by linarith : 0 < (1-x.1-x.2)*(1-x.1))]; linarith

set_option maxHeartbeats 800000 in

theorem fouvryG9WeightedIntegrand_eq (x : ℝ × ℝ) :
    fouvryG9WeightedIntegrand x = 1/((1-x.1-x.2)*(1-x.1))*liuLogDensity x := by
  simp only [fouvryG9WeightedIntegrand, liuLogDensity, one_div, mul_inv]
  ring

set_option maxHeartbeats 800000 in

theorem fouvryG9WeightedIntegrand_bounds {x : ℝ × ℝ}
    (hx : x ∈ goldbachB9LogAmbientBox) :
    0 ≤ fouvryG9WeightedIntegrand x ∧ fouvryG9WeightedIntegrand x ≤ 720 := by
  rw [fouvryG9WeightedIntegrand_eq]
  have hk := fouvryG9Weighted_kernel_bounds hx
  have hd := goldbachB9LogDensity_bounds hx
  exact ⟨mul_nonneg hk.1 hd.1,
    (mul_le_mul hk.2 hd.2 hd.1 (by norm_num)).trans (by norm_num)⟩

set_option maxHeartbeats 800000 in

theorem fouvryG9RelaxedIntegralCorner_zero (n : ℕ) (q : Fin n × Fin n) :
    fouvryG9RelaxedIntegralCorner n 0 q = (9/5 : ℝ) *
      (1/((1-goldbachB9AlphaGridPoint n (q.1+1)-goldbachB9BetaGridPoint n (q.2+1))*
        (1-goldbachB9AlphaGridPoint n (q.1+1)))) := by
  simp only [fouvryG9RelaxedIntegralCorner, sub_zero, one_div, mul_inv]
  norm_num
  ring

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuFouvryG9SmallOutput

noncomputable section

open Finset Filter

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem g9SmallOutput_fibre_sum {ι : Type*} (S : Finset ι) (a : ι → ℕ)
    (w : ι → ℝ) (z J : ℝ)
    (hf : ∀ r ∈ range ⌈z⌉₊, (∑ x ∈ S, if a x = r then w x else 0) ≤ J) :
    (∑ x ∈ S, w x * (if (a x : ℝ) < z then 1 else 0)) ≤ (⌈z⌉₊ : ℝ)*J := by
  classical
  have heq : ∀ x ∈ S, w x * (if (a x : ℝ) < z then 1 else 0) =
      ∑ r ∈ range ⌈z⌉₊, if a x = r then w x else 0 := by
    intro x _
    by_cases h : (a x : ℝ) < z
    · rw [ite_eq_left h, mul_one]
      symm
      rw [sum_eq_single (a x)]
      · simp
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hn
        exact False.elim (hn (mem_range.mpr (Nat.lt_ceil.mpr h)))
    · rw [ite_eq_right h, mul_zero]
      symm
      apply sum_eq_zero
      intro r hr
      apply ite_eq_right
      intro ha
      apply h
      rw [ha]
      exact Nat.lt_ceil.mp (mem_range.mp hr)
  calc
    _ = ∑ x ∈ S, ∑ r ∈ range ⌈z⌉₊, if a x = r then w x else 0 := sum_congr rfl heq
    _ = ∑ r ∈ range ⌈z⌉₊, ∑ x ∈ S, if a x = r then w x else 0 := sum_comm
    _ ≤ ∑ _r ∈ range ⌈z⌉₊, J := sum_le_sum hf
    _ = _ := by simp

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

end

end

section

-- Source: U8LowOutput

noncomputable section

open Finset Filter

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace U8Literal.Mesh

def lowRectangle (N : ℕ) (ρ : ℝ) (k : Key) (z : ℝ) : ℝ :=
  ∑ m ∈ OriginalU8.products (OriginalU8.labels N ρ k),
    ∑ n ∈ OriginalU8.primeSupport N ρ k,
      OriginalU8.alpha (OriginalU8.labels N ρ k) m * OriginalU8.beta N n *
        (if (output N n m : ℝ) < z then 1 else 0)

theorem lowRectangle_labels (N : ℕ) (ρ : ℝ) (k : Key) (z : ℝ) :
    lowRectangle N ρ k z =
      ∑ n ∈ shortPrimeSupport N ρ k, ∑ t ∈ longLabels N ρ k,
        rectangleBeta N n * (if (output N n (t.1*t.2) : ℝ) < z then 1 else 0) := by
  classical
  unfold lowRectangle
  simp only [← Join.longProducts_eq, ← Join.wholeInterval_eq, ← Join.longAlpha_eq,
    ← Join.beta_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [long_sum N ρ k (fun m => rectangleBeta N n *
    (if (output N n m : ℝ) < z then 1 else 0))]
  apply sum_congr rfl
  intro m _
  exact mul_assoc _ _ _

theorem labels_le_lowRectangle {N : ℕ} {ρ : ℝ} {k : Key} {z : ℝ}
    (S : Finset Label)
    (hS : ∀ x ∈ S, x.1.1 ∈ shortPrimeSupport N ρ k ∧
      (x.1.2,x.2) ∈ longLabels N ρ k ∧ x.1.1.Prime ∧ x.1.1.Coprime N ∧
      (output N x.1.1 (x.1.2*x.2) : ℝ) < z) :
    (S.card : ℝ) ≤ lowRectangle N ρ k z := by
  classical
  rw [lowRectangle_labels]
  let f : Label → ℕ × (ℕ × ℕ) := fun x => (x.1.1,x.1.2,x.2)
  let W : ℕ × (ℕ × ℕ) → ℝ := fun t => rectangleBeta N t.1 *
    (if (output N t.1 (t.2.1*t.2.2) : ℝ) < z then 1 else 0)
  have hf : Function.Injective f := by
    intro x y h
    obtain ⟨⟨a,b⟩,c⟩ := x
    obtain ⟨⟨d,e⟩,g⟩ := y
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  have hsub : S.image f ⊆ shortPrimeSupport N ρ k ×ˢ longLabels N ρ k := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨(hS x hx).1,(hS x hx).2.1⟩
  have hw : ∀ t, 0 ≤ W t := by
    intro t
    dsimp [W, rectangleBeta]
    split_ifs <;> norm_num
  calc
    (S.card : ℝ) = ∑ x ∈ S, W (f x) := by
      calc
        _ = ∑ _x ∈ S, (1 : ℝ) := by simp
        _ = _ := ?_
      apply sum_congr rfl
      intro x hx
      obtain ⟨_,_,hp,hc,hs⟩ := hS x hx
      dsimp only [W,f]
      rw [ite_eq_left hs]
      unfold rectangleBeta
      rw [ite_eq_left hc, ite_eq_left hp]
      norm_num
    _ = ∑ t ∈ S.image f, W t := (sum_image (fun _ _ _ _ h => hf h)).symm
    _ ≤ ∑ t ∈ shortPrimeSupport N ρ k ×ˢ longLabels N ρ k, W t :=
      sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hw t)
    _ = _ := by rw [sum_product]

theorem lowRectangle_bound {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hfib : ∀ (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) (U V : Finset ℕ),
      ∀ r ≤ 4*N, (∑ p ∈ U ×ˢ V,
        if ((N : ℤ)-(p.1 : ℤ)*p.2).natAbs = r then
          OriginalU8.alpha (OriginalU8.labels N ρ k) p.1 * OriginalU8.beta N p.2 else 0)
            ≤ 2*C₀*(5*(N : ℝ))^(1/4 : ℝ))
    {N : ℕ} (hN : 1 ≤ (N : ℝ)) (ρ : ℝ) (k : ℕ × ℕ × ℕ)
    {z : ℝ} (hz : 0 ≤ z) (hzu : z ≤ Real.sqrt (N : ℝ)) :
    lowRectangle N ρ k z ≤
      (4*C₀*(5 : ℝ)^(1/4 : ℝ))*(N : ℝ)^(1-(1/4 : ℝ)) := by
  have hN0 : 0 < (N : ℝ) := by linarith
  have hs1 : 1 ≤ Real.sqrt (N : ℝ) := by
    simpa using Real.sqrt_le_sqrt hN
  have hsN : Real.sqrt (N : ℝ) ≤ N := by
    rw [Real.sqrt_eq_rpow]
    simpa using Real.rpow_le_rpow_of_exponent_le hN (show (1/2 : ℝ) ≤ 1 by norm_num)
  have hceil : (⌈z⌉₊ : ℝ) ≤ 2*Real.sqrt (N : ℝ) := by
    linarith [Nat.ceil_lt_add_one hz]
  have hf := g9SmallOutput_fibre_sum
    ((OriginalU8.products (OriginalU8.labels N ρ k)) ×ˢ (OriginalU8.primeSupport N ρ k))
    (fun p => ((N : ℤ)-(p.1 : ℤ)*p.2).natAbs)
    (fun p => OriginalU8.alpha (OriginalU8.labels N ρ k) p.1 * OriginalU8.beta N p.2)
    z (2*C₀*(5*(N : ℝ))^(1/4 : ℝ)) (by
      intro r hr
      apply hfib
      have hrz : (r : ℝ) < z := Nat.lt_ceil.mp (mem_range.mp hr)
      have hrN : (r : ℝ) ≤ 4*(N : ℝ) := by linarith
      exact_mod_cast hrN)
  rw [sum_product] at hf
  change lowRectangle N ρ k z ≤ _ at hf
  calc
    _ ≤ (⌈z⌉₊ : ℝ)*(2*C₀*(5*(N : ℝ))^(1/4 : ℝ)) := hf
    _ ≤ (2*Real.sqrt (N : ℝ))*(2*C₀*(5*(N : ℝ))^(1/4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hceil (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hN0.le]
      calc
        _ = (4*C₀*(5 : ℝ)^(1/4 : ℝ))*((N : ℝ)^(1/2 : ℝ)*(N : ℝ)^(1/4 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hN0]; norm_num

theorem familyBad_output_lt {N : ℕ} {e ρ : ℝ} {P : Key → Finset ℕ} {z : Key → ℝ}
    (hP : ∀ k ∈ occupied N e ρ, ∀ p ∈ P k, p.Prime)
    (hcut : ∀ k ∈ occupied N e ρ, ∀ p ∈ P k, (p : ℝ) < z k)
    {x : Label} (hx : x ∈ familyBad N e ρ P) :
    (output N x.1.1 (x.1.2*x.2)).Prime ∧
      (output N x.1.1 (x.1.2*x.2) : ℝ) < z (gridKey ρ x) := by
  classical
  obtain ⟨hpre,hbad⟩ := mem_filter.mp hx
  have hs := (mem_filter.mp hpre).1
  have hr : (output N x.1.1 (x.1.2*x.2)).Prime := by
    rw [output_eq_original hs]
    exact (physicalSmall_data hs).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hk : gridKey ρ x ∈ occupied N e ρ := mem_image_of_mem _ hpre
  refine ⟨hr, ?_⟩
  by_contra hz
  apply hbad
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  change (output N x.1.1 (x.1.2*x.2)).Coprime p
  rw [Nat.coprime_comm, (hP _ hk p hp).coprime_iff_not_dvd]
  intro hd
  have he := (hr.dvd_iff_eq (hP _ hk p hp).ne_one).mp hd
  have hpcut := hcut _ hk p hp
  rw [he] at hz
  exact hz hpcut

theorem familyBad_le_low {N : ℕ} (hN : 1 ≤ N) {e ρ Z : ℝ} (hρ : 1 < ρ)
    {P : Key → Finset ℕ} {z : Key → ℝ}
    (hP : ∀ k ∈ occupied N e ρ, ∀ p ∈ P k, p.Prime)
    (hcut : ∀ k ∈ occupied N e ρ, ∀ p ∈ P k, (p : ℝ) < z k)
    (hZ : ∀ k ∈ occupied N e ρ, z k ≤ Z) :
    ((familyBad N e ρ P).card : ℝ) ≤ ∑ k ∈ occupied N e ρ, lowRectangle N ρ k Z := by
  classical
  rw [← familyBad_partition N e ρ P]
  apply sum_le_sum
  intro k hk
  apply labels_le_lowRectangle
  intro x hx
  obtain ⟨hb,hkey⟩ := mem_filter.mp hx
  have hpre := (mem_filter.mp hb).1
  have hc : x ∈ cell N e ρ k := mem_filter.mpr ⟨hpre,hkey⟩
  obtain ⟨hn,hl⟩ := cell_rectangle hN hρ hc
  have hd := physicalSmall_data (mem_filter.mp hpre).1
  have hout := (familyBad_output_lt hP hcut hb).2
  rw [hkey] at hout
  exact ⟨hn,hl,hd.1,hd.2.2.2.1,hout.trans_le (hZ k hk)⟩

theorem lowRectangle_total (A : ℕ) {ρ σ : ℝ} (hρ : 1 < ρ) (hσ : 0 < σ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ e z : ℝ,
      0 ≤ z → z ≤ Real.sqrt (N : ℝ) →
      (∑ k ∈ occupied N e ρ, lowRectangle N ρ k z) ≤ σ*(N : ℝ)/Real.log (N : ℝ)^A := by
  obtain ⟨C₀,hC₀,hfib⟩ := OriginalU8.original_fibres (by norm_num : (0 : ℝ) < 1/4)
  let G : ℝ := (1/Real.log ρ+1)^3
  let B : ℝ := 4*C₀*(5 : ℝ)^(1/4 : ℝ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (g9Transport_eventually_envelope (G*B/σ) A (by norm_num : (0 : ℝ) < 1/4))
  refine ⟨M, ?_⟩
  intro N hN e z hz hzu
  obtain ⟨hN1,hlog,hpay⟩ := hM (N : ℝ) hN
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlogs : Real.log (N : ℝ)^3 ≤ Real.log (N : ℝ)^5 :=
    pow_le_pow_right₀ hlog (by norm_num)
  calc
    _ ≤ ∑ _k ∈ occupied N e ρ, B*(N : ℝ)^(1-(1/4 : ℝ)) := by
      apply sum_le_sum
      intro k _
      exact lowRectangle_bound hC₀ hfib hN1 ρ k hz hzu
    _ = ((occupied N e ρ).card : ℝ)*(B*(N : ℝ)^(1-(1/4 : ℝ))) := by simp
    _ ≤ (G*Real.log (N : ℝ)^3)*(B*(N : ℝ)^(1-(1/4 : ℝ))) :=
      mul_le_mul_of_nonneg_right (occupied_card_log hρ hlog) (by positivity)
    _ = (G*B)*(N : ℝ)^(1-(1/4 : ℝ))*Real.log (N : ℝ)^3 := by ring
    _ ≤ (G*B)*(N : ℝ)^(1-(1/4 : ℝ))*Real.log (N : ℝ)^5 :=
      mul_le_mul_of_nonneg_left hlogs (by positivity)
    _ = σ*((G*B/σ)*(N : ℝ)^(1-(1/4 : ℝ))*Real.log (N : ℝ)^5) := by
      field_simp [hσ.ne']
    _ ≤ σ*((N : ℝ)/Real.log (N : ℝ)^A) := mul_le_mul_of_nonneg_left hpay hσ.le
    _ = _ := by ring

theorem familyBad_paid (A : ℕ) {ρ σ : ℝ} (hρ : 1 < ρ) (hσ : 0 < σ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ e : ℝ,
      ∀ P : Key → Finset ℕ, ∀ z : Key → ℝ,
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, p.Prime) →
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, (p : ℝ) < z k) →
      (∀ k ∈ occupied N e ρ, z k ≤ Real.sqrt (N : ℝ)) →
      ((familyBad N e ρ P).card : ℝ) ≤ σ*(N : ℝ)/Real.log (N : ℝ)^A := by
  obtain ⟨M,hM⟩ := lowRectangle_total A hρ hσ
  refine ⟨max M 1, ?_⟩
  intro N hN e P z hP hcut hZ
  have hn : 1 ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  exact (familyBad_le_low hn hρ hP hcut hZ).trans
    (hM N ((le_max_left _ _).trans hN) e (Real.sqrt (N : ℝ)) (Real.sqrt_nonneg _) le_rfl)

theorem physicalSmall_lowPaid (A : ℕ) {e ε δ η ρ σ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hεa : ε < 100/1327)
    (hεδ : ε < δ) (hδ : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8)
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) (hσ : 0 < σ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      ∀ P : Key → Finset ℕ, ∀ z : Key → ℝ,
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, p.Prime) →
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, p.Coprime N) →
      (∀ k ∈ occupied N e ρ, ∀ p ∈ P k, (p : ℝ) < z k) →
      (∀ k ∈ occupied N e ρ, z k ≤ Real.sqrt (N : ℝ)) →
      ((physicalSmall N).card : ℝ) ≤
        (∑ k ∈ occupied N e ρ, outerCenter N ρ δ η k (P k) (z k)) +
          σ*(N : ℝ)/Real.log (N : ℝ)^A + (smallPrefix N e).card := by
  have hhalf : 0 < σ/2 := by positivity
  obtain ⟨M,hM⟩ := physicalSmall_paid A he he1 hε hεa hεδ hδ hη hηu hρ hρu hhalf
  obtain ⟨B,hB⟩ := familyBad_paid A hρ hhalf
  refine ⟨max M B, ?_⟩
  intro N hN P z hP hPN hcut hZ
  have hs := hM N ((le_max_left _ _).trans hN) P z hP hPN hcut
  have hb := hB N ((le_max_right _ _).trans hN) e P z hP hcut hZ
  calc
    _ ≤ ((∑ k ∈ occupied N e ρ, outerCenter N ρ δ η k (P k) (z k)) +
        (σ/2)*(N : ℝ)/Real.log (N : ℝ)^A) +
          (σ/2)*(N : ℝ)/Real.log (N : ℝ)^A + (smallPrefix N e).card :=
      hs.trans (add_le_add (add_le_add le_rfl hb) le_rfl)
    _ = _ := by ring

end U8Literal.Mesh

end

end

section

-- Source: MeshConsumer

noncomputable section

open Finset

namespace U8Literal.Mesh.Consumer

theorem constant_family_lowPaid (A : ℕ) {e ε δ η ρ σ : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hεa : ε < 100/1327)
    (hεδ : ε < δ) (hδ : δ < 1/2) (hη : 0 < η) (hηu : η < 1/8)
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) (hσ : 0 < σ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ P : Finset ℕ, ∀ z : ℝ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p.Coprime N) →
      (∀ p ∈ P, (p : ℝ) < z) → z ≤ Real.sqrt (N : ℝ) →
      ((physicalSmall N).card : ℝ) ≤
        (∑ k ∈ occupied N e ρ, outerCenter N ρ δ η k P z) +
          σ*(N : ℝ)/Real.log (N : ℝ)^A + (smallPrefix N e).card := by
  obtain ⟨M,hM⟩ := physicalSmall_lowPaid A he he1 hε hεa hεδ hδ hη hηu hρ hρu hσ
  refine ⟨M, ?_⟩
  intro N hN P z hP hPN hcut hZ
  exact hM N hN (fun _ => P) (fun _ => z) (fun _ _ => hP)
    (fun _ _ => hPN) (fun _ _ => hcut) (fun _ _ => hZ)

end U8Literal.Mesh.Consumer

end

end

section

-- Source: OriginalMassConsumer

noncomputable section

open Finset

open MathlibNt.SieveTheory

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8

theorem outerCenter_eq_actual (N : ℕ) (ρ δ η : ℝ)
    (k : U8Literal.Key) (P : Finset ℕ) (z : ℝ) :
    U8Literal.Mesh.outerCenter N ρ δ η k P z = actualCenter N ρ δ η k P z := rfl

theorem physicalSmall_normalized (τ : ℝ) (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ η < 1/8 ∧ ∀ (A : ℕ) (δ ε e ρ σ : ℝ),
      0 < ε → ε < 100/1327 → ε < δ → δ < 1/4 →
      0 < e → e ≤ 1 → 1 < ρ → ρ ≤ 5/4 → 0 < σ →
      ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N →
      ((U8Literal.physicalSmall N).card : ℝ) ≤
        4*(1+τ)*SingularSeries.liuSingularSeries N *
          (∑ k ∈ U8Literal.occupied N e ρ, rectangleMass N ρ k / Real.log (level N ρ δ k)) +
          σ*(N : ℝ)/Real.log (N : ℝ)^A + (U8Literal.smallPrefix N e).card := by
  obtain ⟨η,hη,hηu,hd⟩ := actualCenter_normalized τ hτ
  refine ⟨η,hη,hηu,?_⟩
  intro A δ ε e ρ σ hε hεa hεδ hδ he he1 hρ hρu hσ
  obtain ⟨Nd,hd⟩ := hd δ (hε.le.trans hεδ.le) hδ
  obtain ⟨Nm,hm⟩ := U8Literal.Mesh.Consumer.constant_family_lowPaid A
    he he1 hε hεa hεδ (by linarith) hη hηu hρ hρu hσ
  refine ⟨max 1 (max Nd Nm),?_⟩
  intro N hN hEven
  have hN1 : 1 ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have hrest := (le_max_right _ _).trans hN
  have hNd := (le_max_left _ _).trans hrest
  have hNm := (le_max_right _ _).trans hrest
  have h := hm N hNm (fouvryG9SievePrimes N (Real.sqrt N)) (Real.sqrt N)
    (fun p hp => (fouvryG9SievePrimes_mem N p _).mp hp |>.1)
    (fun p hp => (fouvryG9SievePrimes_mem N p _).mp hp |>.2.1)
    (fun p hp => (fouvryG9SievePrimes_mem N p _).mp hp |>.2.2) le_rfl
  apply h.trans
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [outerCenter_eq_actual]
  have hb := hd N hNd hEven e ρ he hρ hρu k
    (U8Literal.Join.occupied_to_original hN1 hρ hk)
  calc
    _ ≤ _ := hb
    _ = _ := by ring

end OriginalU8

end

end

section

-- Source: OriginalFiniteGeometry

noncomputable section

open Finset

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8

def shortLabels (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) : Finset ℕ :=
  (primeSupport N ρ k).filter fun n => n.Prime ∧ n.Coprime N

theorem rectangleMass_card (N : ℕ) (ρ : ℝ) (k : ℕ × ℕ × ℕ) :
    rectangleMass N ρ k = ((shortLabels N ρ k ×ˢ labels N ρ k).card : ℝ) := by
  have h := alpha_sum (labels N ρ k) (fun _ => ∑ n ∈ primeSupport N ρ k, beta N n)
  simp only [mul_sum] at h
  rw [rectangleMass, ← h]
  have hs := short_sum N ρ k (fun _ => (1 : ℝ))
  simp only [mul_one] at hs
  change (∑ _ ∈ shortLabels N ρ k, (1 : ℝ)) = _ at hs
  rw [← hs]
  simp [sum_const, card_product, Nat.cast_mul, mul_comm]

theorem original_label_unique {N : ℕ} {e ρ : ℝ} (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    {k k' : ℕ × ℕ × ℕ} (hb : 3 ≤ ρ^k.1) (hb' : 3 ≤ ρ^k'.1)
    (hk : Occupied N e ρ k) (hk' : Occupied N e ρ k')
    {n : ℕ} {z : ℕ × ℕ} (hn : n ∈ shortLabels N ρ k) (hz : z ∈ labels N ρ k)
    (hn' : n ∈ shortLabels N ρ k') (hz' : z ∈ labels N ρ k') : k = k' := by
  have a := (primeSupport_mem hρ hρu k hb hk n).mp (mem_filter.mp hn).1
  have a' := (primeSupport_mem hρ hρu k' hb' hk' n).mp (mem_filter.mp hn').1
  have b := (labels_mem N ρ k z.1 z.2).mp hz
  have b' := (labels_mem N ρ k' z.1 z.2).mp hz'
  exact Prod.ext (fouvryG9RectanglePrefix_index_unique hρ ⟨a.1,a.2.2.1⟩ ⟨a'.1,a'.2.2.1⟩)
    (Prod.ext (fouvryG9RectanglePrefix_index_unique hρ
      ⟨b.2.2.2.2.2.2.1,b.2.2.2.2.2.2.2.1⟩
      ⟨b'.2.2.2.2.2.2.1,b'.2.2.2.2.2.2.2.1⟩)
      (fouvryG9RectanglePrefix_index_unique hρ
      ⟨b.2.2.2.2.2.2.2.2.1,b.2.2.2.2.2.2.2.2.2.1⟩
      ⟨b'.2.2.2.2.2.2.2.2.1,b'.2.2.2.2.2.2.2.2.2.1⟩))

theorem original_enlarged_geometry {N : ℕ} {e ρ : ℝ}
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) {k : ℕ × ℕ × ℕ}
    (hb : 3 ≤ ρ^k.1) (hk : Occupied N e ρ k)
    {n : ℕ} {z : ℕ × ℕ} (hn : n ∈ shortLabels N ρ k) (hz : z ∈ labels N ρ k) :
    (n : ℝ)*z.1*z.2 < ρ^3*(N : ℝ) ∧ (n : ℝ)*(z.1 : ℝ)^2 ≤ ρ^3*(N : ℝ) := by
  have a := (primeSupport_mem hρ hρu k hb hk n).mp (mem_filter.mp hn).1
  obtain ⟨m,w,hw,_,_,hml,_,_,hmN⟩ := hk
  have b := (labels_mem N ρ k z.1 z.2).mp hz
  have c := (labels_mem N ρ k w.1 w.2).mp hw
  have hr : 0 < ρ := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_filter.mp hn).2.1.pos
  have hs0 : (0 : ℝ) < z.1 := by exact_mod_cast b.2.2.1.pos
  have ht0 : (0 : ℝ) < z.2 := by exact_mod_cast b.2.2.2.1.pos
  have ha : (n : ℝ) < ρ*m := by
    have hl := (max_le_iff.mp hml).1
    have hu := a.2.2.1
    rw [pow_succ] at hu
    nlinarith [mul_le_mul_of_nonneg_left hl hr.le]
  have hs : (z.1 : ℝ) < ρ*w.1 := by
    have hl := c.2.2.2.2.2.2.1
    have hu := b.2.2.2.2.2.2.2.1
    rw [pow_succ] at hu
    nlinarith [mul_le_mul_of_nonneg_left hl hr.le]
  have ht : (z.2 : ℝ) < ρ*w.2 := by
    have hl := c.2.2.2.2.2.2.2.2.1
    have hu := b.2.2.2.2.2.2.2.2.2.1
    rw [pow_succ] at hu
    nlinarith [mul_le_mul_of_nonneg_left hl hr.le]
  have hab := mul_lt_mul ha hs.le hs0 (hn0.trans ha).le
  have habc := mul_lt_mul hab ht.le ht0 ((mul_pos hn0 hs0).trans hab).le
  have hp : (n : ℝ)*z.1*z.2 < ρ^3*N := by
    calc
      _ < (ρ*m*(ρ*w.1))*(ρ*w.2) := habc
      _ = ρ^3*((m : ℝ)*(w.1*w.2 : ℕ)) := by push_cast; ring
      _ < _ := mul_lt_mul_of_pos_left hmN (pow_pos hr _)
  refine ⟨hp, ?_⟩
  have hord : (z.1 : ℝ) ≤ z.2 := by exact_mod_cast b.2.2.2.2.2.2.2.2.2.2
  have hh := mul_le_mul_of_nonneg_left hord (mul_pos hn0 hs0).le
  nlinarith only [hp,hh]

def relaxedPairs (N : ℕ) (ρ : ℝ) : Finset (ℕ × ℕ) :=
  ((range (N+1)) ×ˢ (range (N+1))).filter fun rs =>
    rs.1.Prime ∧ rs.2.Prime ∧ (N : ℝ)^(100/1327 : ℝ) ≤ rs.1 ∧
    (rs.1 : ℝ) < (N : ℝ)^(1/10 : ℝ) ∧ (N : ℝ)^(1/3 : ℝ) ≤ rs.2 ∧
    (rs.1 : ℝ)*(rs.2 : ℝ)^2 ≤ ρ^3*(N : ℝ)

theorem original_pair_prefix {N : ℕ} {e ρ : ℝ} (hN : 1 ≤ (N : ℝ))
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) {k : ℕ × ℕ × ℕ}
    (hb : 3 ≤ ρ^k.1) (hk : Occupied N e ρ k)
    {n : ℕ} {z : ℕ × ℕ} (hn : n ∈ shortLabels N ρ k) (hz : z ∈ labels N ρ k) :
    (n,z.1) ∈ relaxedPairs N ρ ∧ z.2.Prime ∧
      (z.2 : ℝ) ≤ ρ^3*(N : ℝ)/((n : ℝ)*z.1) := by
  have a := (primeSupport_mem hρ hρu k hb hk n).mp (mem_filter.mp hn).1
  have b := (labels_mem N ρ k z.1 z.2).mp hz
  have hp := (mem_filter.mp hn).2.1
  have hg := original_enlarged_geometry hρ hρu hb hk hn hz
  have hnu : n ≤ N := by
    have hpow : (N : ℝ)^(1/10 : ℝ) ≤ N := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (1/10 : ℝ) ≤ 1)
    exact_mod_cast a.2.2.2.le.trans hpow
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hnu),
    mem_range.mpr (Nat.lt_succ_of_le b.1)⟩,hp,b.2.2.1,a.2.1,a.2.2.2,b.2.2.2.2.2.1,hg.2⟩,
    b.2.2.2.1,?_⟩
  apply (le_div_iff₀ (show 0 < (n : ℝ)*z.1 by exact_mod_cast Nat.mul_pos hp.pos b.2.2.1.pos)).mpr
  nlinarith only [hg.1]

end OriginalU8

end

end

section

-- Source: OriginalFinitePrefix

noncomputable section

open Finset

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open LiLiuPrereqBuchstab

namespace OriginalU8

def thirds (N : ℕ) (ρ : ℝ) (n s : ℕ) (k : ℕ × ℕ × ℕ) : Finset ℕ :=
  (range (N+1)).filter fun t => n ∈ shortLabels N ρ k ∧ (s,t) ∈ labels N ρ k

theorem original_mass_fibres {N : ℕ} {e ρ : ℝ} (hN : 1 ≤ (N : ℝ))
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) {k : ℕ × ℕ × ℕ}
    (hb : 3 ≤ ρ^k.1) (hk : Occupied N e ρ k) :
    rectangleMass N ρ k = ∑ rs ∈ relaxedPairs N ρ, ((thirds N ρ rs.1 rs.2 k).card : ℝ) := by
  classical
  rw [rectangleMass_card]
  have hc : (shortLabels N ρ k ×ˢ labels N ρ k).card =
      ((relaxedPairs N ρ).sigma fun rs => thirds N ρ rs.1 rs.2 k).card := by
    apply card_bij (fun q _ => ⟨(q.1,q.2.1),q.2.2⟩)
    · intro q hq
      obtain ⟨hn,hz⟩ := mem_product.mp hq
      apply mem_sigma.mpr
      refine ⟨(original_pair_prefix hN hρ hρu hb hk hn hz).1,mem_filter.mpr ⟨?_,hn,hz⟩⟩
      exact mem_range.mpr (Nat.lt_succ_of_le ((labels_mem N ρ k q.2.1 q.2.2).mp hz).2.1)
    · intro q _ r _ he
      have h1 : (q.1,q.2.1) = (r.1,r.2.1) := congrArg Sigma.fst he
      have h2 : q.2.2 = r.2.2 := congrArg (fun x : (rs : ℕ × ℕ) × ℕ => x.2) he
      have hn : q.1 = r.1 := congrArg (fun p : ℕ × ℕ => p.1) h1
      have hs : q.2.1 = r.2.1 := congrArg (fun p : ℕ × ℕ => p.2) h1
      exact Prod.ext hn (Prod.ext hs h2)
    · intro q hq
      obtain ⟨_,ht⟩ := mem_sigma.mp hq
      obtain ⟨_,hn,hz⟩ := mem_filter.mp ht
      exact ⟨(q.1.1,q.1.2,q.2),mem_product.mpr ⟨hn,hz⟩,rfl⟩
  rw [hc,card_sigma,Nat.cast_sum]

theorem original_thirds_primePi {N : ℕ} {e ρ : ℝ} (hN : 1 ≤ N)
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hb : ∀ k ∈ U8Literal.occupied N e ρ, 3 ≤ ρ^k.1) (n s : ℕ) :
    ((∑ k ∈ U8Literal.occupied N e ρ, (thirds N ρ n s k).card : ℕ) : ℝ) ≤
      primePi (ρ^3*(N : ℝ)/((n : ℝ)*s)) := by
  classical
  have h : (∑ k ∈ U8Literal.occupied N e ρ, (thirds N ρ n s k).card) ≤
      ((range (⌊ρ^3*(N : ℝ)/((n : ℝ)*s)⌋₊+1)).filter Nat.Prime).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun q => q.2)
    · intro q hq
      obtain ⟨hk,ht⟩ := mem_sigma.mp hq
      obtain ⟨_,hn,hz⟩ := mem_filter.mp ht
      have hp := original_pair_prefix (by exact_mod_cast hN) hρ hρu (hb q.1 hk)
        (U8Literal.Join.occupied_to_original hN hρ hk) hn hz
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2)),hp.2.1⟩
    · intro q hq r hr he
      obtain ⟨hk,hqt⟩ := mem_sigma.mp hq
      obtain ⟨hk',hrt⟩ := mem_sigma.mp hr
      obtain ⟨_,hqn,hqz⟩ := mem_filter.mp hqt
      obtain ⟨_,hrn,hrz⟩ := mem_filter.mp hrt
      have hqz' : (s,r.2) ∈ labels N ρ q.1 := by simpa only [he] using hqz
      have hkey := original_label_unique hρ hρu (hb q.1 hk) (hb r.1 hk')
        (U8Literal.Join.occupied_to_original hN hρ hk)
        (U8Literal.Join.occupied_to_original hN hρ hk') hqn hqz' hrn hrz
      exact Sigma.ext hkey (heq_of_eq he)
  have hc : ((range (⌊ρ^3*(N : ℝ)/((n : ℝ)*s)⌋₊+1)).filter Nat.Prime).card =
      Nat.primeCounting ⌊ρ^3*(N : ℝ)/((n : ℝ)*s)⌋₊ := by
    simp [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  rw [hc] at h
  exact Nat.cast_le.mpr h

theorem original_weighted_prefix {N : ℕ} {e ρ : ℝ} (hN : 1 ≤ N)
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hb : ∀ k ∈ U8Literal.occupied N e ρ, 3 ≤ ρ^k.1)
    (W : (ℕ × ℕ × ℕ) → ℝ) (V : ℕ → ℝ)
    (hV : ∀ rs ∈ relaxedPairs N ρ, 0 ≤ V rs.1)
    (hWV : ∀ k ∈ U8Literal.occupied N e ρ, ∀ n ∈ shortLabels N ρ k, W k ≤ V n) :
    (∑ k ∈ U8Literal.occupied N e ρ, W k * rectangleMass N ρ k) ≤
      ∑ rs ∈ relaxedPairs N ρ, V rs.1 * primePi (ρ^3*(N : ℝ)/((rs.1 : ℝ)*rs.2)) := by
  classical
  calc
    _ = ∑ k ∈ U8Literal.occupied N e ρ, ∑ rs ∈ relaxedPairs N ρ,
        W k * ((thirds N ρ rs.1 rs.2 k).card : ℝ) := by
      apply sum_congr rfl
      intro k hk
      rw [original_mass_fibres (by exact_mod_cast hN) hρ hρu (hb k hk)
        (U8Literal.Join.occupied_to_original hN hρ hk),mul_sum]
    _ ≤ ∑ k ∈ U8Literal.occupied N e ρ, ∑ rs ∈ relaxedPairs N ρ,
        V rs.1 * ((thirds N ρ rs.1 rs.2 k).card : ℝ) := by
      apply sum_le_sum
      intro k hk
      apply sum_le_sum
      intro rs _
      by_cases ht : (thirds N ρ rs.1 rs.2 k).Nonempty
      · obtain ⟨t,ht⟩ := ht
        exact mul_le_mul_of_nonneg_right (hWV k hk rs.1 (mem_filter.mp ht).2.1) (Nat.cast_nonneg _)
      · rw [not_nonempty_iff_eq_empty.mp ht]
        simp
    _ = ∑ rs ∈ relaxedPairs N ρ,
        V rs.1 * ((∑ k ∈ U8Literal.occupied N e ρ, (thirds N ρ rs.1 rs.2 k).card : ℕ) : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro rs _
      rw [Nat.cast_sum,mul_sum]
    _ ≤ _ := sum_le_sum fun rs hrs =>
      mul_le_mul_of_nonneg_left (original_thirds_primePi hN hρ hρu hb rs.1 rs.2) (hV rs hrs)

end OriginalU8

end

end

section

-- Source: OriginalMassKernel

noncomputable section

open Finset Filter

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open LiLiuPrereqBuchstab

namespace OriginalU8

def relaxedPairKernel (N : ℕ) (ρ δ : ℝ) : ℝ :=
  ∑ rs ∈ relaxedPairs N ρ,
    1 / ((rs.1 : ℝ)*rs.2*(1+3*Real.log ρ/Real.log (N : ℝ)-
      Real.log (rs.1 : ℝ)/Real.log (N : ℝ)-Real.log (rs.2 : ℝ)/Real.log (N : ℝ))*
      ((5/9 : ℝ)*(1-Real.log (rs.1 : ℝ)/Real.log (N : ℝ))-δ))

theorem original_weight_nonneg {N : ℕ} {ρ δ : ℝ} (hN : 1 < (N : ℝ))
    (hδ : δ < 1/4) {rs : ℕ × ℕ} (hrs : rs ∈ relaxedPairs N ρ) :
    0 ≤ fouvryG9FirstWeight N δ rs.1 := by
  obtain ⟨_,hp,_,_,hnu,_,_⟩ := mem_filter.mp hrs
  exact (one_div_pos.mpr (fouvryG9FirstDenominator_pos hN hδ hp.pos hnu)).le

theorem original_log_weight {N : ℕ} {e ρ δ : ℝ} (hN : 1 < (N : ℝ))
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) (hδ : δ < 1/4)
    {k : ℕ × ℕ × ℕ} (hb : 3 ≤ ρ^k.1) (hk : Occupied N e ρ k)
    {n : ℕ} (hn : n ∈ shortLabels N ρ k) :
    1/Real.log (level N ρ δ k) ≤ fouvryG9FirstWeight N δ n := by
  have a := (primeSupport_mem hρ hρu k hb hk n).mp (mem_filter.mp hn).1
  have hp := (mem_filter.mp hn).2.1
  have hN0 : (0 : ℝ) < N := by linarith
  have hT0 : 0 < (2/3 : ℝ)*ρ^k.1 := mul_pos (by norm_num) (pow_pos (by linarith) _)
  have hTn : (2/3 : ℝ)*ρ^k.1 ≤ n := by nlinarith [a.1, pow_pos (by linarith : 0 < ρ) k.1]
  have hlogs := Real.log_le_log hT0 hTn
  have hD := fouvryG9FirstDenominator_pos hN hδ hp.pos a.2.2.2
  unfold fouvryG9FirstWeight
  apply one_div_le_one_div_of_le hD
  unfold level
  rw [Real.log_div (Real.rpow_pos_of_pos hN0 _).ne' (Real.rpow_pos_of_pos hT0 _).ne',
    Real.log_rpow hN0,Real.log_rpow hT0]
  have hLN := (Real.log_pos hN).ne'
  have heq : (((5/9 : ℝ)*(1-Real.log (n : ℝ)/Real.log (N : ℝ))-δ)*Real.log (N : ℝ)) =
      (5/9-δ)*Real.log (N : ℝ)-(5/9)*Real.log (n : ℝ) := by
    field_simp
    ring
  rw [heq]
  linarith

theorem original_mass_le_primePi {N : ℕ} {e ρ δ : ℝ} (hN : 1 < (N : ℝ))
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) (hδ : δ < 1/4)
    (hb : ∀ k ∈ U8Literal.occupied N e ρ, 3 ≤ ρ^k.1) :
    (∑ k ∈ U8Literal.occupied N e ρ, rectangleMass N ρ k / Real.log (level N ρ δ k)) ≤
      ∑ rs ∈ relaxedPairs N ρ, fouvryG9FirstWeight N δ rs.1 *
        primePi (ρ^3*(N : ℝ)/((rs.1 : ℝ)*rs.2)) := by
  have hn : 1 ≤ N := by exact_mod_cast hN.le
  have h := original_weighted_prefix hn hρ hρu hb
    (fun k => 1/Real.log (level N ρ δ k)) (fouvryG9FirstWeight N δ)
    (fun _ hrs => original_weight_nonneg hN hδ hrs)
    (fun k hk _ hmem => original_log_weight hN hρ hρu hδ (hb k hk)
      (U8Literal.Join.occupied_to_original hn hρ hk) hmem)
  simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using h

theorem original_pair_PNT {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ ρ δ : ℝ, 1 < ρ → δ < 1/4 →
      (∑ rs ∈ relaxedPairs N ρ, fouvryG9FirstWeight N δ rs.1 *
        primePi (ρ^3*(N : ℝ)/((rs.1 : ℝ)*rs.2))) ≤
        ((1+ζ)*ρ^3*(N : ℝ)/Real.log (N : ℝ)^2)*relaxedPairKernel N ρ δ := by
  obtain ⟨Y,_,hpnt⟩ := fouvryG9RectanglePrefix_uniform_PNT hζ
  obtain ⟨Ng,hg⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le Y 0 (1/3) (by norm_num))
  refine ⟨max 4 Ng,?_⟩
  intro N hN ρ δ hρ hδ
  have hN4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < (N : ℝ) := by linarith
  have hY : Y ≤ (N : ℝ)^(1/3 : ℝ) := by
    simpa using hg N ((le_max_right _ _).trans hN)
  unfold relaxedPairKernel
  rw [mul_sum]
  apply sum_le_sum
  intro rs hrs
  obtain ⟨_,hn,hs,_,_,hslo,hcurve⟩ := mem_filter.mp hrs
  have hn0 : (0 : ℝ) < rs.1 := by exact_mod_cast hn.pos
  have hs0 : (0 : ℝ) < rs.2 := by exact_mod_cast hs.pos
  have hx : (rs.2 : ℝ) ≤ ρ^3*(N : ℝ)/((rs.1 : ℝ)*rs.2) := by
    apply (le_div_iff₀ (mul_pos hn0 hs0)).mpr
    nlinarith only [hcurve]
  have hp := hpnt ((N : ℝ)^(1/3 : ℝ)) hY _ (hslo.trans hx)
  calc
    _ ≤ fouvryG9FirstWeight N δ rs.1 *
        ((1+ζ)*(ρ^3*(N : ℝ)/((rs.1 : ℝ)*rs.2))/
          Real.log (ρ^3*(N : ℝ)/((rs.1 : ℝ)*rs.2))) := by
      apply mul_le_mul_of_nonneg_left _ (original_weight_nonneg hN1 hδ hrs)
      simpa only [mul_div_assoc] using hp
    _ = _ := fouvryG9RectanglePrefix_kernel_term hN1 (by linarith) hn.pos hs.pos δ ζ

theorem original_rectangleMass_le_kernel {e ρ δ ζ : ℝ}
    (he : 0 < e) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) (hδ : δ < 1/4) (hζ : 0 < ζ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      (∑ k ∈ U8Literal.occupied N e ρ, rectangleMass N ρ k / Real.log (level N ρ δ k)) ≤
        ((1+ζ)*ρ^3*(N : ℝ)/Real.log (N : ℝ)^2)*relaxedPairKernel N ρ δ := by
  obtain ⟨Np,hp⟩ := original_pair_PNT hζ
  obtain ⟨Ng,hg⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le 6 0 (100/1327) (by norm_num))
  refine ⟨max Np (max Ng 4),?_⟩
  intro N hN
  have hNp := (le_max_left _ _).trans hN
  have hr := (le_max_right _ _).trans hN
  have hNg := (le_max_left _ _).trans hr
  have hN4 : (4 : ℝ) ≤ N := (le_max_right _ _).trans hr
  have hN1 : 1 < (N : ℝ) := by linarith
  have hn : 1 ≤ N := by exact_mod_cast hN1.le
  have hsix : 6 ≤ (N : ℝ)^(100/1327 : ℝ) := by simpa using hg N hNg
  have hb : ∀ k ∈ U8Literal.occupied N e ρ, 3 ≤ ρ^k.1 := by
    intro k hk
    have hgeom := geometry he hρ hρu (U8Literal.Join.occupied_to_original hn hρ hk)
    dsimp only at hgeom
    linarith [hgeom.2.2.2.1]
  exact (original_mass_le_primePi hN1 hρ hρu hδ hb).trans (hp N hNp ρ δ hρ hδ)

end OriginalU8

end

end

section

-- Source: OriginalBoundaryGrid

noncomputable section

open scoped BigOperators Topology Interval

open Filter Finset MeasureTheory Set

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight

open MathlibNt.SieveTheory.PrimeReciprocalLogRectangle

namespace OriginalU8.Weighted

def cells (a : ℝ) (n : ℕ) (h : ℝ) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun q =>
    a ≤ goldbachB9AlphaGridPoint n (q.1+1) ∧
    goldbachB9AlphaGridPoint n q.1 < (1/10 : ℝ) ∧
    (1/3 : ℝ) ≤ goldbachB9BetaGridPoint n (q.2+1) ∧
    goldbachB9AlphaGridPoint n q.1 + 2*goldbachB9BetaGridPoint n q.2 < 1+h

def grid (a : ℝ) (n N : ℕ) (h δ : ℝ) : ℝ :=
  ∑ q ∈ cells a n h, fouvryG9RelaxedIntegralCorner n δ q *
    primeReciprocalLogRectangle N
      (goldbachB9AlphaGridPoint n q.1) (goldbachB9AlphaGridPoint n (q.1+1))
      (goldbachB9BetaGridPoint n q.2) (goldbachB9BetaGridPoint n (q.2+1))

def upperSum (a : ℝ) (n : ℕ) (h δ : ℝ) : ℝ :=
  ∑ q ∈ cells a n h, fouvryG9RelaxedIntegralCorner n δ q *
    logarithmicRectangleMass
      (goldbachB9AlphaGridPoint n q.1) (goldbachB9AlphaGridPoint n (q.1+1))
      (goldbachB9BetaGridPoint n q.2) (goldbachB9BetaGridPoint n (q.2+1))

theorem fixed_grid_tendsto (a : ℝ) (n : ℕ) (hn : 0 < n) (h δ : ℝ) :
    Tendsto (fun N => grid a n N h δ) atTop (nhds (upperSum a n h δ)) := by
  unfold grid upperSum
  apply tendsto_weighted_sum_primeReciprocalLogRectangle
  · intro q _; exact goldbachB9AlphaGridPoint_pos n q.1
  · intro q _; exact goldbachB9AlphaGridPoint_lt_succ hn
  · intro q _; exact goldbachB9BetaGridPoint_pos n q.2
  · intro q _; exact goldbachB9BetaGridPoint_lt_succ hn

theorem selected_cell_geometry {a : ℝ} {n : ℕ} {h u v : ℝ}
    (q : Fin n × Fin n) (hq : q ∈ cells a n h)
    (hu : u ∈ Ioc (goldbachB9AlphaGridPoint n q.1)
      (goldbachB9AlphaGridPoint n (q.1+1)))
    (hv : v ∈ Ioc (goldbachB9BetaGridPoint n q.2)
      (goldbachB9BetaGridPoint n (q.2+1))) :
    a-goldbachB9AlphaGridStep n < u ∧
    u < 1/10+goldbachB9AlphaGridStep n ∧
    1/3-goldbachB9BetaGridStep n < v ∧
    u+2*v < 1+h+goldbachB9AlphaGridStep n+2*goldbachB9BetaGridStep n := by
  classical
  obtain ⟨_, ha, hb, hc, hd⟩ := Finset.mem_filter.mp hq
  rw [goldbachB9AlphaGridPoint_succ] at ha
  rw [goldbachB9BetaGridPoint_succ] at hc
  have huu := hu.2
  have hvv := hv.2
  rw [goldbachB9AlphaGridPoint_succ] at huu
  rw [goldbachB9BetaGridPoint_succ] at hvv
  exact ⟨by linarith [hu.1], by linarith, by linarith [hv.1], by linarith⟩

def low (a : ℝ) : ℝ :=
  ∫ u in a..(1/10 : ℝ),
    ∫ v in (1/3 : ℝ)..((1-u)/2), 1/(u*v*(1-u-v)*(1-u))

end OriginalU8.Weighted

end

end

section

-- Source: OriginalBoundaryMeasure

open MeasureTheory Set

open scoped BigOperators Interval

noncomputable section

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight

open MathlibNt.SieveTheory.PrimeReciprocalLogRectangle

namespace OriginalU8.Weighted

variable {a : ℝ}

def source (a : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Ioc a (1/10) ∧ x.2 ∈ Ioc (1/3) ((1-x.1)/2)}

def upperIntegrand (a : ℝ) (n : ℕ) (h : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑ q ∈ cells a n h,
    fouvryG9RelaxedIntegralCorner n 0 q *
      (goldbachB9LogGridCell n q).indicator liuLogDensity x

theorem measurableSet_source : MeasurableSet (source a) := by
  have htop : Measurable (fun x : ℝ × ℝ => (1 - x.1) / 2) :=
    (measurable_const.sub measurable_fst).div_const _
  change MeasurableSet (Prod.fst ⁻¹' Ioc a (1/10) ∩
    ({x : ℝ × ℝ | (1/3 : ℝ) < x.2} ∩ {x : ℝ × ℝ | x.2 ≤ (1 - x.1) / 2}))
  exact (measurableSet_Ioc.preimage measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd htop))

theorem source_subset_ambient (ha : 1/20 ≤ a) :
    (source a) ⊆ goldbachB9LogAmbientBox := by
  intro x hx
  exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
    ⟨by linarith [hx.2.1], by linarith [hx.1.1, hx.2.2]⟩⟩

theorem integrable_sourceIndicator (ha : 1/20 ≤ a) :
    Integrable ((source a).indicator fouvryG9WeightedIntegrand) :=
  integrable_indicator_of_integrableOn measurableSet_source
    (integrableOn_fouvryG9WeightedIntegrand measurableSet_source
      (source_subset_ambient ha))

theorem low_eq_iteratedSetIntegral (hab : a ≤ 1/10) :
    low a =
      ∫ u in Ioc a (1 / 10),
        ∫ v in Ioc (1 / 3) ((1 - u) / 2), fouvryG9WeightedIntegrand (u, v) := by
  unfold low
  rw [intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  change (∫ v in (1 / 3 : ℝ)..((1 - u) / 2), 1 / (u * v * (1 - u - v) * (1-u))) =
    ∫ v in Ioc (1 / 3) ((1 - u) / 2), fouvryG9WeightedIntegrand (u, v)
  rw [intervalIntegral.integral_of_le (by linarith [hu.2] : (1 / 3 : ℝ) ≤ (1 - u) / 2)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v _
  rfl

theorem sourceIndicator_integral_section (u : ℝ) :
    (∫ v, (source a).indicator fouvryG9WeightedIntegrand (u, v)) =
      (Ioc a (1 / 10)).indicator
        (fun u => ∫ v in Ioc (1 / 3) ((1 - u) / 2), fouvryG9WeightedIntegrand (u, v)) u := by
  by_cases hu : u ∈ Ioc a (1 / 10)
  · rw [indicator_of_mem hu, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with v
    have hmem : (u, v) ∈ (source a) ↔ v ∈ Ioc (1 / 3) ((1 - u) / 2) :=
      and_iff_right hu
    change (source a).indicator fouvryG9WeightedIntegrand (u, v) =
      (Ioc (1 / 3) ((1 - u) / 2)).indicator (fun v => fouvryG9WeightedIntegrand (u, v)) v
    by_cases hv : v ∈ Ioc (1 / 3) ((1 - u) / 2)
    · rw [indicator_of_mem (hmem.mpr hv), indicator_of_mem hv]
    · rw [indicator_of_notMem (fun h => hv (hmem.mp h)), indicator_of_notMem hv]
  · rw [indicator_of_notMem hu]
    apply integral_eq_zero_of_ae
    filter_upwards with v
    have hnot : (u, v) ∉ source a := fun h => hu h.1
    exact indicator_of_notMem hnot _

theorem low_eq_setIntegral (ha : 1/20 ≤ a) (hab : a ≤ 1/10) :
    low a = ∫ x in (source a), fouvryG9WeightedIntegrand x := by
  rw [low_eq_iteratedSetIntegral hab]
  let F := (source a).indicator fouvryG9WeightedIntegrand
  have hF : Integrable F := integrable_sourceIndicator ha
  have hFubini : (∫ z, F z) = ∫ u, ∫ v, F (u, v) := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hF ⊢
    exact integral_prod F hF
  calc
    _ = ∫ u, (Ioc a (1 / 10)).indicator
        (fun u => ∫ v in Ioc (1 / 3) ((1 - u) / 2), fouvryG9WeightedIntegrand (u, v)) u := by
      rw [integral_indicator measurableSet_Ioc]
    _ = ∫ u, ∫ v, F (u, v) := by
      apply integral_congr_ae
      filter_upwards with u
      exact (sourceIndicator_integral_section u).symm
    _ = ∫ z, F z := hFubini.symm
    _ = _ := integral_indicator measurableSet_source

theorem integrable_upperIntegrand (n : ℕ) (hn : 0 < n) (h : ℝ) :
    Integrable (upperIntegrand a n h) := by
  classical
  exact integrable_finsetSum _ fun q _ =>
    (integrable_indicator_of_integrableOn (measurableSet_goldbachB9LogGridCell n q)
      (integrableOn_goldbachB9LogDensity (measurableSet_goldbachB9LogGridCell n q)
        (goldbachB9LogGridCell_subset_ambientBox hn q))).const_mul _

theorem upperSum_eq_integral (n : ℕ) (hn : 0 < n) (h : ℝ) :
    upperSum a n h 0 = ∫ x, upperIntegrand a n h x := by
  classical
  unfold upperSum upperIntegrand
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q _
    rw [integral_const_mul, integral_indicator (measurableSet_goldbachB9LogGridCell n q)]
    rw [logarithmicRectangleMass_eq_setIntegral
      (goldbachB9AlphaGridPoint_pos n q.1) (goldbachB9AlphaGridPoint_lt_succ hn)
      (goldbachB9BetaGridPoint_pos n q.2) (goldbachB9BetaGridPoint_lt_succ hn)]
    rfl
  · intro q _
    exact (integrable_indicator_of_integrableOn (measurableSet_goldbachB9LogGridCell n q)
      (integrableOn_goldbachB9LogDensity (measurableSet_goldbachB9LogGridCell n q)
        (goldbachB9LogGridCell_subset_ambientBox hn q))).const_mul _

end OriginalU8.Weighted

end

end

section

-- Source: OriginalBoundaryGeometry

open MeasureTheory Set

noncomputable section

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8.Weighted

variable {a : ℝ}

def leftStrip (a : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  Ioc (a-goldbachB9AlphaGridStep n) a ×ˢ Icc (1/4) (1/2)

def bottomStrip (a : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  Icc a (1/3) ×ˢ Ioc (1/3-goldbachB9BetaGridStep n) (1/3)

theorem measurableSet_leftStrip (n : ℕ) : MeasurableSet (leftStrip a n) :=
  measurableSet_Ioc.prod measurableSet_Icc

theorem measurableSet_bottomStrip (n : ℕ) : MeasurableSet (bottomStrip a n) :=
  measurableSet_Icc.prod measurableSet_Ioc

theorem volume_leftStrip (n : ℕ) :
    volume (leftStrip a n) = ENNReal.ofReal ((17/240 : ℝ)/n) := by
  unfold leftStrip
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc]
  rw [sub_sub_cancel, ← ENNReal.ofReal_mul (by
    unfold goldbachB9AlphaGridStep goldbachB9AlphaGridWidth; positivity)]
  congr 1
  unfold goldbachB9AlphaGridStep goldbachB9AlphaGridWidth
  ring

theorem volume_bottomStrip (hab : a ≤ 1/10) (n : ℕ) :
    volume (bottomStrip a n) = ENNReal.ofReal ((1/3-a)*goldbachB9BetaGridStep n) := by
  unfold bottomStrip
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc]
  rw [sub_sub_cancel, ← ENNReal.ofReal_mul (by linarith : 0 ≤ (1/3 : ℝ)-a)]

def region (a : ℝ) (n : ℕ) (h : ℝ) : Set (ℝ × ℝ) :=
  ⋃ q ∈ cells a n h, goldbachB9LogGridCell n q

def obliqueStrip (a : ℝ) (n : ℕ) (h : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc a (1 / 3) ∧
    (1 - x.1) / 2 < x.2 ∧
    x.2 < (1 - x.1) / 2 +
      (h + goldbachB9AlphaGridStep n + 2 * goldbachB9BetaGridStep n) / 2}

theorem measurableSet_obliqueStrip (n : ℕ) (h : ℝ) :
    MeasurableSet (obliqueStrip a n h) := by
  have hlower : Measurable (fun x : ℝ × ℝ => (1 - x.1) / 2) :=
    (measurable_const.sub measurable_fst).div_const _
  change MeasurableSet (Prod.fst ⁻¹' Icc a (1 / 3) ∩
    ({x : ℝ × ℝ | (1 - x.1) / 2 < x.2} ∩
      {x : ℝ × ℝ | x.2 < (1 - x.1) / 2 +
        (h + goldbachB9AlphaGridStep n + 2 * goldbachB9BetaGridStep n) / 2}))
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_lt hlower measurable_snd).inter
      (measurableSet_lt measurable_snd (hlower.add measurable_const)))

theorem obliqueStrip_section (n : ℕ) (h : ℝ) (u : ℝ) :
    Prod.mk u ⁻¹' obliqueStrip a n h =
      if u ∈ Icc a (1 / 3) then
        Ioo ((1 - u) / 2) ((1 - u) / 2 +
          (h + goldbachB9AlphaGridStep n + 2 * goldbachB9BetaGridStep n) / 2) else ∅ := by
  classical
  ext v
  simp [obliqueStrip, and_assoc]

theorem volume_obliqueStrip (n : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    volume (obliqueStrip a n h) = ENNReal.ofReal ((1/3-a)*((h + goldbachB9AlphaGridStep n + 2*goldbachB9BetaGridStep n)/2)) := by
  classical
  rw [Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_apply (measurableSet_obliqueStrip n h)]
  have hfun : (fun u : ℝ => volume (Prod.mk u ⁻¹' obliqueStrip a n h)) =
      (Icc a (1 / 3)).indicator
        (fun _ => ENNReal.ofReal
          ((h + goldbachB9AlphaGridStep n + 2 * goldbachB9BetaGridStep n) / 2)) := by
    funext u
    rw [obliqueStrip_section]
    by_cases hu : u ∈ Icc a (1 / 3)
    · rw [ite_eq_left hu, indicator_of_mem hu, Real.volume_Ioo]
      congr 1
      ring
    · rw [ite_eq_right hu, indicator_of_notMem hu, measure_empty]
  rw [hfun, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by
      unfold goldbachB9AlphaGridStep goldbachB9BetaGridStep
        goldbachB9AlphaGridWidth goldbachB9BetaGridWidth
      positivity)]
  congr 1
  unfold goldbachB9AlphaGridStep goldbachB9BetaGridStep
    goldbachB9AlphaGridWidth goldbachB9BetaGridWidth
  ring

theorem region_subset_ambient {n : ℕ} (hn : 0 < n) (h : ℝ) :
    region a n h ⊆ goldbachB9LogAmbientBox := by
  intro x hx
  obtain ⟨q, _, hxq⟩ := Set.mem_iUnion₂.mp hx
  exact goldbachB9LogGridCell_subset_ambientBox hn q hxq

theorem region_excess_subset {n : ℕ} (hn : 0 < n) (h : ℝ) :
    region a n h \ source a ⊆
      leftStrip a n ∪ bottomStrip a n ∪
        obliqueStrip a n h ∪ fouvryG9WeightedRightStrip n := by
  intro x hx
  obtain ⟨hg, hs⟩ := hx
  obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hg
  have hb := goldbachB9LogGridCell_subset_ambientBox hn q hxq
  have ht := selected_cell_geometry q hq hxq.1 hxq.2
  by_cases hl : x.1 ≤ a
  · exact Or.inl (Or.inl (Or.inl ⟨⟨ht.1, hl⟩, hb.2⟩))
  have hl' := lt_of_not_ge hl
  by_cases hr : (1/10 : ℝ) < x.1
  · exact Or.inr ⟨⟨hr, ht.2.1.le⟩, hb.2⟩
  by_cases hd : x.2 ≤ (1/3 : ℝ)
  · exact Or.inl (Or.inl (Or.inr ⟨⟨hl'.le, hb.1.2⟩, ⟨ht.2.2.1, hd⟩⟩))
  apply Or.inl ∘ Or.inr
  have hu : (1-x.1)/2 < x.2 := by
    by_contra hh
    exact hs ⟨⟨hl', le_of_not_gt hr⟩, ⟨lt_of_not_ge hd, le_of_not_gt hh⟩⟩
  exact ⟨⟨hl'.le, hb.1.2⟩, hu, by linarith [ht.2.2.2]⟩

end OriginalU8.Weighted

end

end

section

-- Source: OriginalBoundaryUpper

open MeasureTheory Set

open scoped BigOperators Interval

noncomputable section

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight

namespace OriginalU8.Weighted

variable {a : ℝ}

theorem upperIntegrand_eq_of_mem {n : ℕ} {h : ℝ} (hn : 0 < n)
    {q : Fin n × Fin n} (hq : q ∈ cells a n h)
    {x : ℝ × ℝ} (hx : x ∈ goldbachB9LogGridCell n q) :
    upperIntegrand a n h x =
      fouvryG9RelaxedIntegralCorner n 0 q * liuLogDensity x := by
  classical
  unfold upperIntegrand
  rw [Finset.sum_eq_single q]
  · rw [indicator_of_mem hx]
  · intro r _ hrq
    have hnot : x ∉ goldbachB9LogGridCell n r := fun hxr =>
      Set.disjoint_left.mp
        (goldbachB9LogGridCell_pairwiseDisjoint hn (mem_univ q) (mem_univ r) hrq.symm)
        hx hxr
    rw [indicator_of_notMem hnot, mul_zero]
  · exact fun h => (h hq).elim

theorem upperIntegrand_eq_zero {n : ℕ} {h : ℝ} {x : ℝ × ℝ}
    (hx : x ∉ region a n h) : upperIntegrand a n h x = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro q hq
  have hnot : x ∉ goldbachB9LogGridCell n q :=
    fun h => hx (Set.mem_iUnion₂.mpr ⟨q, hq, h⟩)
  rw [indicator_of_notMem hnot, mul_zero]

theorem upperIntegrand_le {n : ℕ} (hn : 0 < n) {h : ℝ}
    {x : ℝ × ℝ} (hx : x ∈ region a n h) :
    upperIntegrand a n h x ≤ 1500 := by
  obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
  rw [upperIntegrand_eq_of_mem hn hq hxq, fouvryG9RelaxedIntegralCorner_zero]
  have hc : (goldbachB9AlphaGridPoint n (q.1+1), goldbachB9BetaGridPoint n (q.2+1)) ∈
      goldbachB9LogAmbientBox :=
    goldbachB9LogGridCell_subset_ambientBox hn q
      ⟨⟨goldbachB9AlphaGridPoint_lt_succ hn, le_rfl⟩,
        ⟨goldbachB9BetaGridPoint_lt_succ hn, le_rfl⟩⟩
  have hk := fouvryG9Weighted_kernel_bounds hc
  have hd := goldbachB9LogDensity_bounds (goldbachB9LogGridCell_subset_ambientBox hn q hxq)
  have ht := mul_le_mul hk.2 hd.2 hd.1 (by norm_num : (0 : ℝ) ≤ 9)
  dsimp at hk ht
  nlinarith

theorem upperIntegrand_le_integrand_add {n : ℕ} (hn : 0 < n) {h : ℝ}
    {x : ℝ × ℝ} (hx : x ∈ region a n h) :
    upperIntegrand a n h x ≤ (9/5 : ℝ)*fouvryG9WeightedIntegrand x + 20000/n := by
  obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
  rw [upperIntegrand_eq_of_mem hn hq hxq, fouvryG9RelaxedIntegralCorner_zero,
    fouvryG9WeightedIntegrand_eq]
  have hb := goldbachB9LogGridCell_subset_ambientBox hn q hxq
  have ha := goldbachB9AlphaGridStep_pos hn
  have hv := goldbachB9BetaGridStep_pos hn
  have hk := fouvryG9RelaxedIntegral_continuous_corner_error
    (by linarith [hb.1.1] : 0 ≤ x.1) (by linarith [hb.2.1] : 0 ≤ x.2)
    hxq.1.2 hxq.2.2 (goldbachB9AlphaGridPoint_succ_le_end hn q.1.isLt)
    (goldbachB9BetaGridPoint_succ_le_end hn q.2.isLt)
    (add_nonneg ha.le hv.le)
    (by rw [goldbachB9AlphaGridPoint_succ]; linarith [hxq.1.1] :
      goldbachB9AlphaGridPoint n (q.1+1)-x.1 ≤ goldbachB9AlphaGridStep n+goldbachB9BetaGridStep n)
    (by rw [goldbachB9BetaGridPoint_succ]; linarith [hxq.2.1] :
      goldbachB9BetaGridPoint n (q.2+1)-x.2 ≤ goldbachB9AlphaGridStep n+goldbachB9BetaGridStep n)
  have hd := goldbachB9LogDensity_bounds hb
  have hm := mul_le_mul_of_nonneg_right hk hd.1
  have he := mul_le_mul_of_nonneg_left hd.2
    (show 0 ≤ 243*(goldbachB9AlphaGridStep n+goldbachB9BetaGridStep n) by positivity)
  have herr : (9/5 : ℝ)*243*(goldbachB9AlphaGridStep n+goldbachB9BetaGridStep n)*80 ≤ 20000/n := by
    unfold goldbachB9AlphaGridStep goldbachB9BetaGridStep goldbachB9AlphaGridWidth goldbachB9BetaGridWidth
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
    norm_num
  nlinarith

end OriginalU8.Weighted

end

end
