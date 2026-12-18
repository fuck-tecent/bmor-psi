import Conjectures.Erdos.P1057.Part041

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_subset_rough_band {A B z : ℝ} (hzA : z ≤ A) :
    primeBand A B ⊆ roughBand A B z := by
  intro p hp
  obtain ⟨hpI, hpprime⟩ := mem_filter.mp hp
  apply mem_filter.mpr
  refine ⟨hpI, ?_⟩
  intro q hq
  rw [hpprime.primeFactors] at hq
  have hqp := mem_singleton.mp hq
  subst q
  have hAp : A < (p : ℝ) := Nat.lt_of_floor_lt (mem_Ioc.mp hpI).1
  exact hzA.trans_lt hAp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_prime_logarithmic_cell_upper {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp (a*L) ≤ Y →
      ((primeBand Y (Real.exp (L^(-S))*Y)).card : ℝ) ≤
        C*(Real.exp (L^(-S))*Y-Y)/L := by
  obtain ⟨K, hK, hcount⟩ := exists_real_rough_integer_interval_count
  refine ⟨40*(K+1)/a+1, by positivity, ?_⟩
  intro S
  have hb : 0 < 3*a/4 := by positivity
  filter_upwards [eventually_linear_exponential_profile_le_rpow hb hb K 0 (S+1),
    eventually_gt_atTop (0 : ℝ)] with L hprofile hL
  intro Y hY
  let len := Real.exp (L^(-S))*Y-Y
  let z := Real.exp ((a/40)*L)
  let V := ∏ p ∈ primeBand 0 z, (1-1/(p : ℝ))
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hlen : 0 ≤ len := by
    have h := logarithmic_cell_length_lower (L := L) hY0.le S
    have hp : 0 ≤ Y*L^(-S) := by positivity
    exact hp.trans h
  have hz : 1 < z := Real.one_lt_exp_iff.mpr (by positivity)
  have hzY : z ≤ Y := by
    apply le_trans _ hY
    apply Real.exp_le_exp.mpr
    nlinarith
  have hV0 : 0 ≤ V := (finite_prime_avoidance_product_pos _ (fun _ hp => (mem_filter.mp hp).2)).le
  have hVz : V ≤ 1/((a/40)*L) := full_prime_avoidance_exp_upper (by positivity)
  have hbase := hcount hY0.le (show Y ≤ Real.exp (L^(-S))*Y by linarith)
    hz (show 1 ≤ 2 by omega) (show Even 2 by decide)
  change |((roughBand Y (Real.exp (L^(-S))*Y) z).card : ℝ)-len*V| ≤
    K*(len*V*Real.exp (-2)+z^(4*(2 : ℝ)+2)) at hbase
  rw [show 4*(2 : ℝ)+2 = 10 by norm_num] at hbase
  have he2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hrough : ((roughBand Y (Real.exp (L^(-S))*Y) z).card : ℝ) ≤
      (K+1)*len*V+K*z^(10 : ℝ) := by
    have hh := (abs_le.mp hbase).2
    have he := mul_le_mul_of_nonneg_left he2 (mul_nonneg hlen hV0)
    nlinarith
  have hz10 : z^(10 : ℝ) = Real.exp ((a/4)*L) := by
    dsimp [z]
    rw [← Real.exp_mul]
    congr 1
    ring
  have herror : K*z^(10 : ℝ) ≤ len/L := by
    simp only [zero_mul, add_zero] at hprofile
    have hm := mul_le_mul_of_nonneg_left hprofile (Real.exp_pos (a*L)).le
    have heq : Real.exp (a*L)*(K*Real.exp (-(3*a/4)*L)) = K*Real.exp ((a/4)*L) := by
      calc
        _ = K*Real.exp (a*L+(-(3*a/4)*L)) := by rw [Real.exp_add]; ring
        _ = _ := by congr 2; ring
    rw [heq] at hm
    rw [hz10]
    apply hm.trans
    calc
      _ ≤ Y*L^(-(S+1)) := mul_le_mul_of_nonneg_right hY (by positivity)
      _ = (Y*L^(-S))/L := by
        rw [show -(S+1) = -S+(-1) by ring, Real.rpow_add hL, Real.rpow_neg_one]
        ring
      _ ≤ len/L := div_le_div_of_nonneg_right (logarithmic_cell_length_lower hY0.le S) hL.le
  have hmain := mul_le_mul_of_nonneg_left hVz (show 0 ≤ (K+1)*len by positivity)
  have hcard : ((primeBand Y (Real.exp (L^(-S))*Y)).card : ℝ) ≤
      ((roughBand Y (Real.exp (L^(-S))*Y) z).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card (prime_band_subset_rough_band hzY))
  calc
    _ ≤ (K+1)*len*V+K*z^(10 : ℝ) := hcard.trans hrough
    _ ≤ (K+1)*len*(1/((a/40)*L))+len/L := add_le_add hmain herror
    _ = _ := by dsimp [len]; field_simp
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_interval_mellin_power_bound {a T : ℝ} (ha : 0 < a)
    (hT : 0 ≤ T) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ ≠ 1 → (r : ℝ) ≤ L^T →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ (Ioc m n).filter (fun i : ℕ =>
          ∀ p ∈ i.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)),
            harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤ L^(-Bsave) := by
  filter_upwards [eventually_rough_interval_character_power_bound ha T (Bsave+T+1),
    eventually_ge_atTop (5 : ℝ)] with L hraw hL5
  intro Y hY r hr χ hχ hrT v hv m n hmn hYm hn
  have hL : 0 < L := by linarith
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  by_cases heq : m = n
  · subst n
    simp only [Ioc_self, filter_empty, sum_empty, norm_zero]
    positivity
  have hmn' : m < n := lt_of_le_of_ne hmn heq
  let g := fun i : ℕ => if (∀ p ∈ i.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ))
    then χ (i : ZMod r) else 0
  have hprefix : ∀ i ∈ Icc m n,
      ‖∑ j ∈ Ioc m i, g j‖ ≤ Y*L^(-(Bsave+T+1)) := by
    intro i hi
    have hh := hraw Y hY r χ hχ hrT m i (mem_Icc.mp hi).1
      ((Nat.cast_le.mpr (mem_Icc.mp hi).2).trans hn)
    simpa only [sum_filter, g] using hh
  have hh := norm_harmonic_mellin_interval_sum_le g hY0 hmn' hYm hn
    (v := v) (B := Y*L^(-(Bsave+T+1))) (by positivity) hprefix
  have hpow : 1 ≤ L^T := Real.one_le_rpow (by linarith) hT
  have hgain : 3+2*|v| ≤ L^(T+1) := by
    calc
      _ ≤ 5*L^T := by nlinarith
      _ ≤ L*L^T := mul_le_mul_of_nonneg_right hL5 (by positivity)
      _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]; ring
  calc
    _ = ‖∑ i ∈ Ioc m n, harmonicMellinWeight v i*g i‖ := by
      simp only [sum_filter, g, mul_ite, mul_zero]
    _ ≤ ((3+2*|v|)/Y)*(Y*L^(-(Bsave+T+1))) := hh
    _ = (3+2*|v|)*L^(-(Bsave+T+1)) := by field_simp
    _ ≤ L^(T+1)*L^(-(Bsave+T+1)) := mul_le_mul_of_nonneg_right hgain (by positivity)
    _ = L^(-Bsave) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_interval_mellin_power_bound (hZ : PrimitiveZeroFreeHalfPlane)
    {a T : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (r : ℕ), 0 < r → (r : ℝ) ≤ L^T →
      ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ (Ioc m n).filter Nat.Prime, harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤
          L^(-Bsave) := by
  have ha2 : 0 < a/2 := by positivity
  filter_upwards [eventually_prime_band_coprime_relative_power_bound hZ ha2 (Bsave+T+1),
    eventually_rpow_le_exp_sqrt T, eventually_ge_atTop (10 : ℝ)] with L hraw hmod hL10
  intro Y hY r hr hrT χ hχ v hv m n hmn hYm hn
  have hL : 0 < L := by linarith
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hrL : (r : ℝ) ≤ Real.exp L := hrT.trans (hmod.trans
    (Real.exp_le_exp.mpr (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))))
  have hexp : Real.exp ((a/2)*L) < Y := by
    apply lt_of_lt_of_le _ hY
    exact Real.exp_lt_exp.mpr (by nlinarith)
  by_cases heq : m = n
  · subst n
    simp only [Ioc_self, filter_empty, sum_empty, norm_zero]
    positivity
  have hmn' : m < n := lt_of_le_of_ne hmn heq
  let g := fun i : ℕ => if i.Prime then χ (i : ZMod r) else 0
  have hprefix : ∀ i ∈ Icc m n,
      ‖∑ j ∈ Ioc m i, g j‖ ≤ 2*Y*L^(-(Bsave+T+1)) := by
    intro i hi
    have hb := hraw r hr hrL χ hχ (i : ℝ) 1 (m : ℝ) (i : ℝ)
      (Nat.cast_nonneg _) zero_lt_one (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      1 (by omega) (by simpa only [Nat.cast_one] using Real.one_le_exp hL.le)
    have hset : ((primeBand (Real.exp ((a/2)*L)) (i : ℝ)).filter
        (fun p : ℕ => (m : ℝ) < 1*(p : ℝ) ∧ 1*(p : ℝ) ≤ i)).filter
        (fun p => p.Coprime 1) = (Ioc m i).filter Nat.Prime := by
      ext p
      simp only [mem_filter, mem_primeBand_iff (Real.exp_pos _).le (Nat.cast_nonneg i),
        one_mul, Nat.coprime_one_right_iff, and_true, mem_Ioc, Nat.cast_lt, Nat.cast_le]
      constructor
      · intro hp
        exact ⟨hp.2, hp.1.1⟩
      · intro hp
        have hpY : Y ≤ (p : ℝ) := hYm.trans (Nat.cast_le.mpr hp.1.1)
        exact ⟨⟨hp.2, hexp.trans_le hpY, hp.1.2⟩, hp.1⟩
    rw [hset, div_one] at hb
    have hiY : (i : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans hn
    have hb' := hb.trans (mul_le_mul_of_nonneg_right hiY (by positivity))
    simpa only [g, sum_filter] using hb'
  have hh := norm_harmonic_mellin_interval_sum_le g hY0 hmn' hYm hn
    (v := v) (B := 2*Y*L^(-(Bsave+T+1))) (by positivity) hprefix
  have hpow : 1 ≤ L^T := Real.one_le_rpow (by linarith) hT
  have hgain : 2*(3+2*|v|) ≤ L^(T+1) := by
    calc
      _ ≤ 10*L^T := by nlinarith
      _ ≤ L*L^T := mul_le_mul_of_nonneg_right hL10 (by positivity)
      _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]; ring
  calc
    _ = ‖∑ i ∈ Ioc m n, harmonicMellinWeight v i*g i‖ := by
      simp only [sum_filter, g, mul_ite, mul_zero]
    _ ≤ ((3+2*|v|)/Y)*(2*Y*L^(-(Bsave+T+1))) := hh
    _ = (2*(3+2*|v|))*L^(-(Bsave+T+1)) := by field_simp
    _ ≤ L^(T+1)*L^(-(Bsave+T+1)) := mul_le_mul_of_nonneg_right hgain (by positivity)
    _ = L^(-Bsave) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_forest_continuation_le
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Type*}
    [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (μ : ∀ g, P g → ℝ) (q ρ : ℝ) (V : G → ℝ)
    (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B)
    (sk : CoupledGhostSkeleton t B s) {m : ℕ}
    (ord : Fin m ≃ CoupledGhostSampleIndex t B s sk)
    (code : BirthForestCode m) (anchor : Fin m → Option (Sigma P))
    (η : G → ℝ) (hη : ∀ g, 0 ≤ η g) (hμ : ∀ g p, 0 ≤ μ g p)
    (hμatom : ∀ g p, μ g p ≤ η g)
    (v L : ℝ) (hv : 0 ≤ v) (hL : 0 ≤ L)
    (F : CoupledGhostSamples t B s sk → ℝ)
    (hF : ∀ births, F births ≤ L * productLengthLyapunov v
      (coupledGhostJointEventTarget t B s ((coupledGhostSkeletonEquiv t B s).symm ⟨sk, births⟩))) :
    (∑ births : CoupledGhostSamples t B s sk,
      if birthForestEqualValues code (fun j => (⟨(ord j).1, (births (ord j)).1⟩ : Sigma P)) ∧
          birthLabelsAnchored anchor (fun j => (⟨(ord j).1, (births (ord j)).1⟩ : Sigma P)) then
        |coupledGhostJointEventWeight
          (fun g => physicalGhostRetention (n g) q ρ)
          (fun g => physicalGhostTermination (n g) q ρ)
          (fun g => physicalGhostBirth (n g) q ρ (V g))
          (fun g => unrestrictedResidueWeight (μ g)) t B s
          ((coupledGhostSkeletonEquiv t B s).symm ⟨sk, births⟩)| * F births
      else 0) ≤
    coupledGhostSkeletonAbsMass
      (fun g => physicalGhostRetention (n g) q ρ)
      (fun g => physicalGhostTermination (n g) q ρ) t B s sk *
      (L * v ^ (∑ g, boundedGhostSkeletonOutputCount (t g) B (s g) (sk g).1 (sk g).2)) *
      ∏ j, match code j with
        | some _ => |(1 - q) * V (ord j).1 / ρ| * η (ord j).1
        | none => match anchor j with
          | none => |(1 - q) * V (ord j).1 / ρ| * ∑ p, μ (ord j).1 p
          | some _ => |(1 - q) * V (ord j).1 / ρ| * η (ord j).1 := by
  have hb := labeled_anchored_forest_continuation_le
    (fun i : CoupledGhostSampleIndex t B s sk => UnrestrictedResidueParticle (n i.1)) ord
    (fun i z => (⟨i.1, z.1⟩ : Sigma P))
    (fun i => physicalGhostBirthAtom (n i.1) (μ i.1) q ρ (V i.1)) code anchor
    (fun i => |(1 - q) * V i.1 / ρ| * ∑ p, μ i.1 p)
    (fun i => |(1 - q) * V i.1 / ρ| * η i.1)
    (fun i => mul_nonneg (abs_nonneg _) (sum_nonneg fun p _ => hμ i.1 p))
    (fun i => mul_nonneg (abs_nonneg _) (hη i.1))
    (fun i => physical_ghost_birth_atom_nonneg _ _ _ _ _ (hμ i.1))
    (fun i => (physical_ghost_birth_atom_total (n i.1) (μ i.1) q ρ (V i.1)).le)
    (fun i => finiteLabelMass_tagged_ghost_le i.1 (n i.1) (μ i.1) q ρ (V i.1) (hη i.1) (hμatom i.1))
    F (coupledGhostSkeletonAbsMass
      (fun g => physicalGhostRetention (n g) q ρ)
      (fun g => physicalGhostTermination (n g) q ρ) t B s sk)
    (L * v ^ (∑ g, boundedGhostSkeletonOutputCount (t g) B (s g) (sk g).1 (sk g).2))
    (coupled_ghost_skeleton_abs_mass_nonneg _ _ _ _ _ _)
    (mul_nonneg hL (pow_nonneg hv _))
    (fun births => by simpa only [productLengthLyapunov_ghost_skeleton] using hF births)
  refine le_trans ?_ (le_trans hb ?_)
  · apply le_of_eq
    apply sum_congr rfl
    intro births _
    split_ifs
    · rw [coupled_ghost_skeleton_weight_factor
        (fun g => physicalGhostRetention (n g) q ρ)
        (fun g => physicalGhostTermination (n g) q ρ)
        (fun g => physicalGhostBirth (n g) q ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g))
        (fun g (z : UnrestrictedResidueParticle (n g)) => hμ g z.1) t B s sk births]
      rfl
    · rfl
  · apply le_of_eq
    congr 1
    apply prod_congr rfl
    intro j _
    cases code j <;> cases anchor j <;> rfl
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_edge_forest_continuation_le
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Type*}
    [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
    (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n S B A Δ D s) {m : ℕ}
    (ord : Fin m ≃ FullActiveEdgeSampleIndex n S B A Δ D s sk)
    (code : BirthForestCode m) (anchor : Fin m → Option (Sigma P))
    (η : G → ℝ) (hη : ∀ g, 0 ≤ η g) (hμ : ∀ g p, 0 ≤ μ g p)
    (hμatom : ∀ g p, μ g p ≤ η g)
    (v L : ℝ) (hv : 0 ≤ v) (hL : 0 ≤ L)
    (F : FullActiveEdgeSamples n S B A Δ D s sk → ℝ)
    (hF : ∀ fresh, F fresh ≤ L * productLengthLyapunov v
      (fullActiveEdgeEventTarget n S B A Δ D s
        ((fullActiveEdgeSkeletonEquiv n S B A Δ D s).symm ⟨sk, fresh⟩))) :
    (∑ fresh : FullActiveEdgeSamples n S B A Δ D s sk,
      if birthForestEqualValues code (fun j => (⟨(ord j).1, fresh (ord j)⟩ : Sigma P)) ∧
          birthLabelsAnchored anchor (fun j => (⟨(ord j).1, fresh (ord j)⟩ : Sigma P)) then
        |fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V s
          ((fullActiveEdgeSkeletonEquiv n S B A Δ D s).symm ⟨sk, fresh⟩)| * F fresh
      else 0) ≤
    fullActiveEdgeSkeletonAbsMass n S B A Δ D ω ρ V s sk *
      (L * v ^ (∑ g, unrestrictedSkeletonOutputCount (n g)
        (Δ (productActiveMemorySplit S B s).1 sk.1 g)
        (D (productActiveMemorySplit S B s).1 sk.1 g)
        (S g)ᶜ.card B ((productActiveMemorySplit S B s).2 g) (sk.2 g))) *
      ∏ j, match code j with
        | some _ => η (ord j).1
        | none => match anchor j with
          | none => ∑ p, μ (ord j).1 p
          | some _ => η (ord j).1 := by
  have hb := labeled_anchored_forest_continuation_le
    (fun i : FullActiveEdgeSampleIndex n S B A Δ D s sk => P i.1) ord
    (fun i p => (⟨i.1, p⟩ : Sigma P)) (fun i => μ i.1) code anchor
    (fun i => ∑ p, μ i.1 p) (fun i => η i.1)
    (fun i => sum_nonneg fun p _ => hμ i.1 p) (fun i => hη i.1)
    (fun i => hμ i.1) (fun _ => le_rfl)
    (fun i => finiteLabelMass_tagged_prime_le i.1 (μ i.1) (hη i.1) (hμatom i.1))
    F (fullActiveEdgeSkeletonAbsMass n S B A Δ D ω ρ V s sk)
    (L * v ^ (∑ g, unrestrictedSkeletonOutputCount (n g)
      (Δ (productActiveMemorySplit S B s).1 sk.1 g)
      (D (productActiveMemorySplit S B s).1 sk.1 g)
      (S g)ᶜ.card B ((productActiveMemorySplit S B s).2 g) (sk.2 g)))
    (full_active_edge_skeleton_abs_mass_nonneg _ _ _ _ _ _ _ _ _ _ _)
    (mul_nonneg hL (pow_nonneg hv _))
    (fun fresh => by simpa only [productLengthLyapunov_edge_skeleton] using hF fresh)
  refine le_trans ?_ (le_trans hb ?_)
  · apply le_of_eq
    apply sum_congr rfl
    intro fresh _
    split_ifs
    · rw [full_active_edge_skeleton_weight_factor _ _ _ _ _ _ _ _ _ _ _ μ hμ]
    · rfl
  · apply le_of_eq
    congr 1
    apply prod_congr rfl
    intro j _
    cases code j <;> cases anchor j <;> rfl
end Bounty
end
section
open Finset Classical
namespace Bounty
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    [∀ g, ∀ p : ↥(P g), NeZero p.val]
    (C : Fin N → Finset (Fin J)) (k : ℤ)
    (L R : PhysicalMarkLists P J ell) (H : (g : Fin N) → Finset ↥(P g))
    (q : (g : Fin N) → BoundedOrderedTuple
      (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
    (τ : ∀ g, Equiv.Perm (Fin (q g).1.val))
    (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q))
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section Local
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
end Local
end Bounty
end
section
open Classical
namespace Bounty
section Ghost
variable {J K : Type*} {N : ℕ} {P Z : Fin N → Type*} {M : Fin N → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (j : J)
    (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P Z M B) (sk : CoupledGhostSkeleton M B s)
end Ghost
section Edge
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (k : K)
    (steps : List (Option (J ⊕ K)))
    (A : SharedActiveLabels P (S k) → Type*) (Δ D : ∀ c, A c → Fin N → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n (S k) B A Δ D s)
end Edge
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_marked_length_row_le
    {G : Type*} [Fintype G] [DecidableEq G] {P Z : G → Type*}
    (A D : ∀ g, Z g → ℝ) (hA : ∀ g z, 0 ≤ A g z)
    (ℓ ε : G → ℝ) (v : ℝ) (hℓ : ∀ g, 0 ≤ ℓ g) (hε : ∀ g, 0 ≤ ε g) (hv : 0 ≤ v)
    (hdamp : ∀ g z, A g z * v + |D g z| ≤ v)
    (t : G → ℕ) (B : ℕ) (d : G → ℕ) (s : ProductBoundedOrderedState P Z t B) :
    (∑ sk : CoupledGhostSkeleton t B s, if ∀ g, d g ≤ (sk g).1.val then
      coupledGhostSkeletonAbsMass A D t B s sk *
        v ^ (∑ g, boundedGhostSkeletonOutputCount (t g) B (s g) (sk g).1 (sk g).2) *
        ∏ g, ε g ^ d g * ℓ g ^ ((sk g).1.val - d g) else 0) ≤
      ∏ g, ((ε g * v) ^ d g * Real.exp (ℓ g * v) * v ^ (s g).2.1.val) := by
  let f := fun g (a : Fin (B + 1) × Finset (Fin (s g).2.1.val)) =>
    if d g ≤ a.1.val then boundedGhostSkeletonAbsMass (A g) (D g) (t g) B (s g) a.1 a.2 *
      v ^ boundedGhostSkeletonOutputCount (t g) B (s g) a.1 a.2 *
      ε g ^ d g * ℓ g ^ (a.1.val - d g) else 0
  have hf : ∀ g a, 0 ≤ f g a := by
    intro g a
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (mul_nonneg
        (mul_nonneg (bounded_ghost_skeleton_abs_mass_nonneg _ _ _ _ _ _ _) (pow_nonneg hv _))
        (pow_nonneg (hε g) _)) (pow_nonneg (hℓ g) _)
    · exact le_rfl
  have hrow : ∀ g, ∑ a, f g a ≤ (ε g * v) ^ d g * Real.exp (ℓ g * v) * v ^ (s g).2.1.val := by
    intro g
    simpa only [f, Fintype.sum_prod_type] using
      bounded_ghost_marked_length_row_le (A g) (D g) (hA g) (ℓ g) (ε g) v (hℓ g) (hε g) hv
        (hdamp g) (t g) B (d g) (s g)
  calc
    _ ≤ ∑ sk : CoupledGhostSkeleton t B s, ∏ g, f g (sk g) := by
      apply sum_le_sum
      intro sk _
      by_cases hm : ∀ g, d g ≤ (sk g).1.val
      · simp only [if_pos hm]
        unfold coupledGhostSkeletonAbsMass
        split_ifs
        · have he : ∀ g, f g (sk g) =
              boundedGhostSkeletonAbsMass (A g) (D g) (t g) B (s g) (sk g).1 (sk g).2 *
              v ^ boundedGhostSkeletonOutputCount (t g) B (s g) (sk g).1 (sk g).2 *
              ε g ^ d g * ℓ g ^ ((sk g).1.val - d g) := by
            intro g
            exact if_pos (hm g)
          simp only [he, prod_mul_distrib]
          rw [prod_pow_eq_pow_sum]
          exact (by ring : _ = _).le
        · simp only [zero_mul]
          exact prod_nonneg fun g _ => hf g (sk g)
      · simp only [if_neg hm]
        exact prod_nonneg fun g _ => hf g (sk g)
    _ = ∏ g, ∑ a, f g a := (Fintype.prod_sum f).symm
    _ ≤ _ := prod_le_prod₀ (fun g _ => sum_nonneg fun a _ => hf g a) (fun g _ => hrow g)
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_edge_marked_length_row_le
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Type*}
    (n : ∀ g, P g → ℕ) {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) [∀ c, Fintype (A c)]
    (Δ D : ∀ c, A c → G → ℤ) (ω : ∀ c, A c → ℝ)
    (ρ v vmin : ℝ) (V ℓ ε : G → ℝ)
    (hω : ∀ c a, 0 ≤ ω c a) (hωmass : ∀ c, ∑ a, ω c a ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hV : ∀ g, vmin ≤ V g) (hℓ : ∀ g, 0 ≤ ℓ g) (hℓ2 : ∀ g, ℓ g ≤ 2) (hε : ∀ g, 0 ≤ ε g)
    (T : ℕ) (ht : ∀ g, (S g)ᶜ.card ≤ T) (d : G → ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    (∑ sk : FullActiveEdgeSkeleton n S B A Δ D s,
      if ∀ g, d g ≤ (S g)ᶜ.card - (sk.2 g).2.1.card then
        fullActiveEdgeSkeletonAbsMass n S B A Δ D ω ρ V s sk *
          v ^ (∑ g, unrestrictedSkeletonOutputCount (n g)
            (Δ (productActiveMemorySplit S B s).1 sk.1 g)
            (D (productActiveMemorySplit S B s).1 sk.1 g)
            (S g)ᶜ.card B ((productActiveMemorySplit S B s).2 g) (sk.2 g)) *
          ∏ g, ε g ^ d g * ℓ g ^ ((S g)ᶜ.card - (sk.2 g).2.1.card - d g)
      else 0) ≤
      (∏ g, ε g ^ d g) * productLengthLyapunov v s *
        unrestrictedEdgeRowBound ρ v vmin T ^ Fintype.card G := by
  let c := (productActiveMemorySplit S B s).1
  let r := (productActiveMemorySplit S B s).2
  let f := fun (a : A c) g (sk : UnrestrictedLocalEdgeSkeleton (n g) (Δ c a g) (D c a g) (S g)ᶜ.card B (r g)) =>
    if d g ≤ (S g)ᶜ.card - sk.2.1.card then
      |unrestrictedBoundedSkeletonMass (n g) (Δ c a g) (D c a g) ρ (V g) (S g)ᶜ.card B (r g)
        sk.1 sk.2.1 sk.2.2| * v ^ unrestrictedSkeletonOutputCount (n g) (Δ c a g) (D c a g)
          (S g)ᶜ.card B (r g) sk * ε g ^ d g * ℓ g ^ ((S g)ᶜ.card - sk.2.1.card - d g) else 0
  have hf : ∀ a g sk, 0 ≤ f a g sk := by
    intro a g sk
    dsimp only [f]
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
        (pow_nonneg (zero_lt_one.trans hv).le _)) (pow_nonneg (hε g) _)) (pow_nonneg (hℓ g) _)
    · exact le_rfl
  have hrow : ∀ a g, ∑ sk, f a g sk ≤
      ε g ^ d g * v ^ (r g).2.1.val * unrestrictedEdgeRowBound ρ v vmin T := by
    intro a g
    exact unrestricted_bounded_marked_length_row_le (n g) (Δ c a g) (D c a g)
      ρ (V g) v vmin (ℓ g) (ε g) hρ0 hρ1 hv hvmin (hV g) (hℓ g) (hℓ2 g) (hε g)
      (S g)ᶜ.card B T (d g) (ht g) (r g)
  have hprod : ∀ a, (∑ sk : ∀ g, UnrestrictedLocalEdgeSkeleton (n g) (Δ c a g) (D c a g) (S g)ᶜ.card B (r g), ∏ g, f a g (sk g)) ≤
      (∏ g, ε g ^ d g) * productLengthLyapunov v s *
        unrestrictedEdgeRowBound ρ v vmin T ^ Fintype.card G := by
    intro a
    rw [← Fintype.prod_sum (f a)]
    have hh := prod_le_prod₀ (s := univ) (fun g _ => sum_nonneg fun sk _ => hf a g sk) (fun g _ => hrow a g)
    have hr : (∏ g, v ^ (r g).2.1.val) = productLengthLyapunov v s :=
      productLengthLyapunov_split S B v s
    simpa only [prod_mul_distrib, prod_const, card_univ, hr] using hh
  have hnonneg : 0 ≤ (∏ g, ε g ^ d g) * productLengthLyapunov v s *
      unrestrictedEdgeRowBound ρ v vmin T ^ Fintype.card G :=
    mul_nonneg (mul_nonneg (prod_nonneg fun g _ => pow_nonneg (hε g) _)
      (productLengthLyapunov_nonneg (zero_lt_one.trans hv).le s))
      (pow_nonneg (unrestricted_edge_row_bound_nonneg hρ1 (zero_lt_one.trans hv).le T) _)
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ a : A c, ω c a * ∑ sk : ∀ g, UnrestrictedLocalEdgeSkeleton (n g) (Δ c a g) (D c a g) (S g)ᶜ.card B (r g), ∏ g, f a g (sk g) := by
      apply sum_le_sum
      intro a _
      rw [mul_sum]
      apply sum_le_sum
      intro sk _
      by_cases hm : ∀ g, d g ≤ (S g)ᶜ.card - (sk g).2.1.card
      · simp only [if_pos hm]
        unfold fullActiveEdgeSkeletonAbsMass
        dsimp only
        rw [abs_of_nonneg (hω c a)]
        split_ifs
        · have he : ∀ g, f a g (sk g) =
              |unrestrictedBoundedSkeletonMass (n g) (Δ c a g) (D c a g) ρ (V g) (S g)ᶜ.card B (r g)
                (sk g).1 (sk g).2.1 (sk g).2.2| *
              v ^ unrestrictedSkeletonOutputCount (n g) (Δ c a g) (D c a g) (S g)ᶜ.card B (r g) (sk g) *
              ε g ^ d g * ℓ g ^ ((S g)ᶜ.card - (sk g).2.1.card - d g) := fun g => if_pos (hm g)
          simp only [he, prod_mul_distrib]
          rw [prod_pow_eq_pow_sum]
          exact (by ring : _ = _).le
        · simp only [mul_zero, zero_mul]
          exact mul_nonneg (hω c a) (prod_nonneg fun g _ => hf a g (sk g))
      · simp only [if_neg hm]
        exact mul_nonneg (hω c a) (prod_nonneg fun g _ => hf a g (sk g))
    _ ≤ (∑ a : A c, ω c a) * ((∏ g, ε g ^ d g) * productLengthLyapunov v s *
        unrestrictedEdgeRowBound ρ v vmin T ^ Fintype.card G) := by
      rw [sum_mul]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hprod a) (hω c a)
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hωmass c) hnonneg
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_restricted_birth_forest_iff {N m L : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (owner : Fin N → Fin L) (u : Fin L)
    (howner : ∀ j, owner (embed j) = u) (performed : Fin N → Prop)
    (hcover : ∀ i, performed i → owner i = u → i ∈ Set.range embed)
    (code : BirthForestCode N) (values : Fin N → α)
    (hchildren : ∀ i, owner i = u → code i ≠ none → performed i) :
    (∀ i, owner i = u → ∀ p, code i = some p →
      values i = values (birthForestParentEmbedding i p)) ↔
    birthForestEqualValues (restrictedBirthCode embed code) (values ∘ embed) ∧
      birthLabelsAnchored (restrictedBirthAnchors embed code values) (values ∘ embed) := by
  rw [← restricted_birth_forest_iff]
  constructor
  · intro h j p hp
    exact h (embed j) (howner j) p hp
  · intro h i hi p hp
    have hic : code i ≠ none := by rw [hp]; exact Option.some_ne_none _
    obtain ⟨j, rfl⟩ := hcover i (hchildren i hi hic) hi
    exact h j p hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_restricted_birth_forest_past_iff {N m L : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (hstrict : StrictMono embed)
    (owner : Fin N → Fin L) (hmono : Monotone owner) (u : Fin L)
    (howner : ∀ j, owner (embed j) = u) (performed : Fin N → Prop)
    (hcover : ∀ i, performed i → owner i = u → i ∈ Set.range embed)
    (code : BirthForestCode N) (values history : Fin N → α)
    (hchildren : ∀ i, owner i = u → code i ≠ none → performed i)
    (hparents : ∀ j p, code (embed j) = some p →
      performed (birthForestParentEmbedding (embed j) p))
    (hpast : ∀ i, owner i < u → values i = history i) :
    (∀ i, owner i = u → ∀ p, code i = some p →
      values i = values (birthForestParentEmbedding i p)) ↔
    birthForestEqualValues (restrictedBirthCode embed code) (values ∘ embed) ∧
      birthLabelsAnchored (restrictedBirthAnchors embed code history) (values ∘ embed) := by
  rw [owner_restricted_birth_forest_iff embed owner u howner performed hcover code values hchildren]
  rw [restricted_birth_anchors_past_local embed hstrict owner hmono u howner performed hcover
    code hparents values history hpast]
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_normalized_sieve_remainder {a b L S Y : ℝ}
    (hL : 0 < L) (hY : Real.exp (a*L) ≤ Y) (h : ℕ) :
    (Real.exp (b*L))^(4*(h : ℝ)+2)/logarithmicCellCountScale L S Y ≤
      L^(S+1)*Real.exp (-(a-b*(4*(h : ℝ)+2))*L) := by
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hscale := logarithmic_cell_count_scale_pos (S := S) hL hY0
  have hlow : Y*L^(-S)/L ≤ logarithmicCellCountScale L S Y :=
    div_le_div_of_nonneg_right (logarithmic_cell_length_lower hY0.le S) hL.le
  apply (div_le_iff₀ hscale).mpr
  calc
    _ = Real.exp (a*L)*Real.exp (-(a-b*(4*(h : ℝ)+2))*L) := by
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Y*Real.exp (-(a-b*(4*(h : ℝ)+2))*L) :=
      mul_le_mul_of_nonneg_right hY (Real.exp_pos _).le
    _ = (L^(S+1)*Real.exp (-(a-b*(4*(h : ℝ)+2))*L))*(Y*L^(-S)/L) := by
      have hp : L^(S+1)*L^(-S) = L := by
        rw [← Real.rpow_add hL, show S+1+-S = 1 by ring, Real.rpow_one]
      have hn : L ≠ 0 := hL.ne'
      field_simp
      nlinarith [hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_short_cell_rough_density_sieve_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b S : ℝ), 0 < a → 0 < b →
      ∀ h : ℕ, 1 ≤ h → Even h → b*(4*(h : ℝ)+2) < a →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
        normalizedRoughCellCount L S Y (Real.exp (b*L)) ≤
          (Mertens.primeProductLimitConstant/b)*(1+K*Real.exp (-(h : ℝ)))+ε := by
  obtain ⟨K, hK, hsieve⟩ := exists_real_rough_integer_interval_count
  refine ⟨K, hK, ?_⟩
  intro a b S ha hb h hh heven hlevel ε hε
  have hd : 0 < a-b*(4*(h : ℝ)+2) := by linarith
  have ht0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (S+1)
    (a-b*(4*(h : ℝ)+2)) hd
  have ht := ((exponential_prime_avoidance_product_tendsto hb).mul_const
    (1+K*Real.exp (-(h : ℝ)))).add (ht0.const_mul K)
  simp only [mul_zero, add_zero] at ht
  have hev := ht.eventually_lt_const (show
    (Mertens.primeProductLimitConstant/b)*(1+K*Real.exp (-(h : ℝ))) <
      (Mertens.primeProductLimitConstant/b)*(1+K*Real.exp (-(h : ℝ)))+ε by linarith)
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with L hmajor hL
  intro Y hY
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hscale := logarithmic_cell_count_scale_pos (S := S) hL hY0
  let len := Real.exp (L^(-S))*Y-Y
  let V := ∏ p ∈ primeBand 0 (Real.exp (b*L)), (1-1/(p : ℝ))
  have hlen : 0 < len := by
    have hl := logarithmic_cell_length_lower (L := L) hY0.le S
    exact (mul_pos hY0 (Real.rpow_pos_of_pos hL _)).trans_le hl
  have hbase := hsieve hY0.le (show Y ≤ Real.exp (L^(-S))*Y by linarith)
    (Real.one_lt_exp_iff.mpr (mul_pos hb hL)) hh heven
  have hcount : ((roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (b*L))).card : ℝ) ≤
      len*V*(1+K*Real.exp (-(h : ℝ)))+K*(Real.exp (b*L))^(4*(h : ℝ)+2) := by
    change |((roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (b*L))).card : ℝ)-len*V| ≤
      K*(len*V*Real.exp (-(h : ℝ))+(Real.exp (b*L))^(4*(h : ℝ)+2)) at hbase
    have hupper := (le_abs_self _).trans hbase
    nlinarith
  have herror := logarithmic_cell_normalized_sieve_remainder (S := S) (b := b) hL hY h
  calc
    normalizedRoughCellCount L S Y (Real.exp (b*L)) ≤
        (len*V*(1+K*Real.exp (-(h : ℝ)))+K*(Real.exp (b*L))^(4*(h : ℝ)+2))/
          logarithmicCellCountScale L S Y := div_le_div_of_nonneg_right hcount hscale.le
    _ = (L*V)*(1+K*Real.exp (-(h : ℝ)))+
        K*((Real.exp (b*L))^(4*(h : ℝ)+2)/logarithmicCellCountScale L S Y) := by
      unfold logarithmicCellCountScale
      change (len*V*(1+K*Real.exp (-(h : ℝ)))+K*(Real.exp (b*L))^(4*(h : ℝ)+2))/(len/L) =
        (L*V)*(1+K*Real.exp (-(h : ℝ)))+K*((Real.exp (b*L))^(4*(h : ℝ)+2)/(len/L))
      field_simp [hL.ne', hlen.ne'] <;> ring
    _ ≤ (L*V)*(1+K*Real.exp (-(h : ℝ)))+
        K*(L^(S+1)*Real.exp (-(a-b*(4*(h : ℝ)+2))*L)) := by gcongr
    _ ≤ _ := hmajor.le
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  {A : SharedActiveLabels P S → Type*} [∀ c, Fintype (A c)]
  (Δ D : ∀ c, A c → G → ℤ) (ω : ∀ c, A c → ℝ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  {R : Type*} [Fintype R] (τ : ∀ c, A c → R ≃ R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveStorageExternal :=
  equivExternalFiberAverage (productActiveMemorySplit S B) ω
    (fun c a => unrestrictedStorageOnlyProduct n (Δ c a) (D c a)
      μ ρ V (fun g => (S g)ᶜ.card) B) τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveReversePromotionExternal :=
  equivExternalFiberAverage (productActiveMemorySplit S B) ω
    (fun c a => unrestrictedReversePromotionOnlyProduct n (Δ c a) (D c a)
      μ ρ V (fun g => (S g)ᶜ.card) B) (fun c a => (τ c a).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_storage_aimeBeyond_pairing
    (hV : ∀ g, V g ≠ 0)
    (f g : ProductBoundedOrderedState P (fun j => UnrestrictedResidueParticle (n j)) M B → R → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r))
    (hg : ∀ r, ProductMemorySymmetric (fun x => g x r)) :
    (∑ r, ∑ s, (productMemoryWeight μ (fun j => unrestrictedResidueWeight (μ j)) s : ℂ) *
      f s r * fullActiveStorageExternal n S B Δ D ω μ ρ V τ g s r) =
    ∑ r, ∑ s, (productMemoryWeight μ (fun j => unrestrictedResidueWeight (μ j)) s : ℂ) *
      fullActiveReversePromotionExternal n S B Δ D ω μ ρ V τ f s r * g s r := by
  apply equiv_aimeBeyond_fiber_average_pairing (productActiveMemorySplit S B)
    (productMemoryWeight μ (fun j => unrestrictedResidueWeight (μ j)))
    (sharedActiveWeight S μ) (productMemoryWeight μ (fun j => unrestrictedResidueWeight (μ j)))
    (productActiveMemorySplit_weight_symm S B μ (fun j => unrestrictedResidueWeight (μ j)))
    ω (fun c a => unrestrictedStorageOnlyProduct n (Δ c a) (D c a) μ ρ V
      (fun j => (S j)ᶜ.card) B)
    (fun c a => unrestrictedReversePromotionOnlyProduct n (Δ c a) (D c a) μ ρ V
      (fun j => (S j)ᶜ.card) B) τ f g
  intro c a r q
  exact unrestricted_storage_only_product_pairing n (Δ c a) (D c a) μ ρ V
    (fun j => (S j)ᶜ.card) B hV _ _
    (productActiveMemorySlice_symmetric S B (fun x => f x r) (hf r) c)
    (productActiveMemorySlice_symmetric S B (fun x => g x q) (hg q) c)
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_full_energy_bound
    {q vs : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S G : Type) [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Type) [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
      [∀ g p, NeZero (n g p)] (J : ℕ) (M : G → ℕ)
      (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
      (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
      (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
      (kbig : SharedActiveLabels P shared → ℤ)
      (Vs : S → ℝ), (∀ s, vs ≤ Vs s) →
      ∀ (ζ : ℝ) (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
        (κ : PhysicalSharedLists Ps J → ℂ) (Hκ : ℝ),
      0 ≤ Hκ → (∀ d, ‖κ d‖ ≤ Hκ) →
      ∀ (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ (T : ℕ), (∀ g, (shared g)ᶜ.card ≤ T) →
      ∀ (Ψ : ∀ d x, PhysicalResidues Ps → PhysicalSmallBigFullEvent n shared B Δ D d x → ℂ)
        (H : ℝ), 0 ≤ H → (∀ d x r e, ‖Ψ d x r e‖ ≤ H) →
      ∀ (F : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ),
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalSmallBigAction Vs q ζ aux κ
          (PhysicalSmallBigFullEvent n shared B Δ D)
          (physicalSmallBigFullTarget n shared B Δ D)
          (physicalSmallBigFullCoefficient n shared B Δ D μ ρ V Ψ)
          (fun x => kbig (productActiveMemorySplit shared B x).1) F) ≤
        A ^ (2 * Fintype.card S) * Hκ ^ 2 *
          (H ^ 2 * unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) *
          physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_energy_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro S G _ dS _ dG
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ n _ J M shared B Δ D μ ρ V kbig Vs hVs ζ aux κ Hκ hHκ hκ
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht Ψ H hH hΨ F hF
  exact hbound S
    (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    Ps J Vs hVs ζ (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
    (productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)) aux κ
    (PhysicalSmallBigFullEvent n shared B Δ D) (physicalSmallBigFullTarget n shared B Δ D)
    (physicalSmallBigFullCoefficient n shared B Δ D μ ρ V Ψ)
    (fun x => kbig (productActiveMemorySplit shared B x).1)
    Hκ (H ^ 2 * unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) hHκ
    (mul_nonneg (sq_nonneg H) (pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _))
    hκ F (physical_small_big_conditioned_full_prefix_energy_le n shared B Δ D μ ρ V kbig Vs q
      hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht Ψ H hH hΨ F hF)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dirty_indicator {G : Type*} (p q : G → Prop) :
    (if ¬ (∀ g, p g ∧ q g) then (1 : ℂ) else 0) =
      (if ∃ g, ¬ q g then 1 else 0) +
        (if (∀ g, q g) ∧ (∃ g, ¬ p g) then 1 else 0) := by
  simp only [← not_forall, forall_and]
  by_cases hp : ∀ g, p g <;> by_cases hq : ∀ g, q g <;> simp [hp, hq]
section
variable {G : Type*} [Fintype G] [dG : DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ)
end
section
variable {A G R : Type*} [Fintype A] [Fintype G] [Fintype R] [dG : DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : A → G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ) (π : A → ℝ) (τ : A → R ≃ R)
end
end Bounty
end
section
open scoped Classical
namespace Bounty
section Edge
variable {G I : Type*} {P : G → Finset ℕ} {J ell : ℕ}
  (small : G → Prop) (patterns : Finset I) (C : I → G → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRestrictedEdge
    (a : PhysicalEdgeLabels P J ell patterns C) :
    PhysicalEdgeLabels (fun g : {g // small g} => P g.val) J ell patterns
      (fun i g => C i g.val) :=
  ⟨(fun g => a.1 g.val), (fun g => a.2.1 g.val), ⟨a.2.2.1, fun g => a.2.2.2 g.val⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_restricted_edge_pattern (a : PhysicalEdgeLabels P J ell patterns C) :
    (physicalRestrictedEdge small patterns C a).2.2.1 = a.2.2.1 := rfl
variable [Fintype G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFixedEdgeBigCoefficient (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell)
    (i : I) (Lb Rb : PhysicalMarkLists (fun g : {g // ¬small g} => P g.val) J ell)
    (ab : PhysicalAuxLabels (fun g : {g // ¬small g} => P g.val) (fun g => C i g.val)) : ℂ :=
  if hi : i = a.2.2.1.val then
    physicalCoupledBigCoefficient small (C i) (ζ i) (K i)
      (fun g => physicalPermuteLabels a.1 L g.val)
      (fun g => physicalPermuteLabels a.2.1 R g.val)
      (fun g => (hi.symm ▸ a.2.2.2) g.val) Lb Rb ab
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_edge_big_coefficient_apply (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell) :
    physicalFixedEdgeBigCoefficient small patterns C ζ K a L R a.2.2.1.val
      (fun g => physicalPermuteLabels a.1 L g.val)
      (fun g => physicalPermuteLabels a.2.1 R g.val) (fun g => a.2.2.2 g.val) =
      K a.2.2.1.val (physicalPermuteLabels a.1 L) (physicalPermuteLabels a.2.1 R) a.2.2.2 *
        physicalPhase (ζ a.2.2.1.val)
          (physicalD (fun g : {g // small g} => C a.2.2.1.val g.val)
            (fun g => physicalPermuteLabels a.1 L g.val) (fun g => a.2.2.2 g.val) *
          physicalD (fun g : {g // ¬small g} => C a.2.2.1.val g.val)
            (fun g => physicalPermuteLabels a.1 L g.val) (fun g => a.2.2.2 g.val)) := by
  simp only [physicalFixedEdgeBigCoefficient]
  exact physical_coupled_big_coefficient_restrict small (C a.2.2.1.val)
    (ζ a.2.2.1.val) (K a.2.2.1.val) a.2.2.2
    (physicalPermuteLabels a.1 L) (physicalPermuteLabels a.2.1 R)
end Edge
end Bounty
end
section
open Filter Asymptotics
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_sqrt_log_isLittleO (B : ℝ) :
    (fun x : ℝ => 2 * Real.sqrt x * Real.log x) =o[atTop]
      (fun x : ℝ => x * (Real.log x)^(-B)) := by
  have h := (isLittleO_log_rpow_rpow_atTop (B+1)
    (by norm_num : (0 : ℝ) < 1/2)).mul_isBigO
      (isBigO_refl (fun x : ℝ => x^((1 : ℝ)/2) * (Real.log x)^(-B)) atTop)
  have hl : (fun x : ℝ => (Real.log x)^(B+1) *
      (x^((1 : ℝ)/2) * (Real.log x)^(-B))) =ᶠ[atTop]
      (fun x : ℝ => Real.sqrt x * Real.log x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hp : (Real.log x)^(B+1) * (Real.log x)^(-B) = Real.log x := by
      rw [← Real.rpow_add (Real.log_pos hx)]
      rw [show B+1 + -B = (1 : ℝ) by ring, Real.rpow_one]
    rw [← Real.sqrt_eq_rpow]
    calc
      _ = Real.sqrt x * ((Real.log x)^(B+1) * (Real.log x)^(-B)) := by ring
      _ = _ := by rw [hp]
  have hr : (fun x : ℝ => x^((1 : ℝ)/2) *
      (x^((1 : ℝ)/2) * (Real.log x)^(-B))) =ᶠ[atTop]
      (fun x : ℝ => x * (Real.log x)^(-B)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← mul_assoc, ← Real.rpow_add hx]
    norm_num
  simpa only [mul_assoc] using (h.congr' hl hr).const_mul_left 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_prime_power_error_isLittleO (B : ℝ) :
    (Chebyshev.psi - Chebyshev.theta) =o[atTop]
      (fun x : ℝ => x * (Real.log x)^(-B)) := by
  have h : (Chebyshev.psi - Chebyshev.theta) =O[atTop]
      (fun x : ℝ => 2 * Real.sqrt x * Real.log x) := by
    apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
  exact h.trans_isLittleO (ordinary_sqrt_log_isLittleO B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_theta_error_isLittleO (B : ℝ) :
    (Chebyshev.theta - id) =o[atTop]
      (fun x : ℝ => x * (Real.log x)^(-B)) := by
  have heq : (Chebyshev.psi - id) - (Chebyshev.psi - Chebyshev.theta) =
      Chebyshev.theta - id := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [← heq]
  exact (ordinary_psi_error_isLittleO B).sub (ordinary_prime_power_error_isLittleO B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ordinary_theta_log_power_bound (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ x * (Real.log x)^(-B) := by
  filter_upwards [(ordinary_theta_error_isLittleO B).def (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hp : 0 ≤ x * (Real.log x)^(-B) := mul_nonneg (by linarith)
    (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, one_mul, abs_of_nonneg hp] using hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ordinary_theta_uniform_log_power_bound {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ x : ℝ, Real.exp (a*L) ≤ x →
      |Chebyshev.theta x - x| ≤ x * (Real.log x)^(-B) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ordinary_theta_log_power_bound B)
  have hlim : Tendsto (fun L : ℝ => Real.exp (a*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [hlim.eventually (eventually_ge_atTop N)] with L hL
  exact fun x hx => hN x (hL.trans hx)
end Bounty
end
section
open Filter Real Finset
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sqrt_prime_avoidance_product_tendsto :
    Tendsto (fun L : ℝ => sqrt L *
      ∏ p ∈ primeBand 0 (exp (sqrt L)), (1-1/(p : ℝ)))
      atTop (𝓝 Mertens.primeProductLimitConstant) := by
  have h := logarithmic_prime_avoidance_product_tendsto.comp
    (tendsto_exp_atTop.comp tendsto_sqrt_atTop)
  simpa only [Function.comp_def, log_exp] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_sqrt_normalized_rough_base_error {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (S : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, exp (a*L) ≤ Y →
      |normalizedRoughCellCount L S Y (exp (sqrt L))/sqrt L-
        Mertens.primeProductLimitConstant| ≤ ε := by
  have hsmall : Tendsto (fun L : ℝ => L^(-(1 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)
  have hlo := sqrt_prime_avoidance_product_tendsto.mul (hsmall.const_sub 1)
  have hhi := sqrt_prime_avoidance_product_tendsto.mul (hsmall.const_add 1)
  simp only [sub_zero, add_zero, mul_one] at hlo hhi
  filter_upwards [eventually_rough_logarithmic_cell_count ha S 1,
    hlo.eventually_const_lt (show Mertens.primeProductLimitConstant-ε <
      Mertens.primeProductLimitConstant by linarith),
    hhi.eventually_lt_const (show Mertens.primeProductLimitConstant <
      Mertens.primeProductLimitConstant+ε by linarith),
    eventually_gt_atTop (0 : ℝ)] with L hraw hlo hhi hL
  intro Y hY
  have hY0 : 0 < Y := (exp_pos _).trans_le hY
  have hs : 0 < sqrt L := sqrt_pos.2 hL
  have hscale := logarithmic_cell_count_scale_pos (S := S) hL hY0
  let D := logarithmicCellCountScale L S Y*sqrt L
  let t := sqrt L * ∏ p ∈ primeBand 0 (exp (sqrt L)), (1-1/(p : ℝ))
  have hD : 0 < D := mul_pos hscale hs
  have hm : roughLogarithmicCellMainTerm L S Y = D*t := by
    dsimp [D, t, roughLogarithmicCellMainTerm]
    calc
      _ = logarithmicCellCountScale L S Y * (sqrt L*sqrt L) *
          ∏ p ∈ primeBand 0 (exp (sqrt L)), (1-1/(p : ℝ)) := by
        rw [mul_self_sqrt hL.le]
        unfold logarithmicCellCountScale
        field_simp
      _ = _ := by ring
  have hr := hraw Y hY
  rw [hm] at hr
  have hrl := (abs_le.mp hr).1
  have hru := (abs_le.mp hr).2
  change Mertens.primeProductLimitConstant-ε < t*(1-L^(-(1 : ℝ))) at hlo
  change t*(1+L^(-(1 : ℝ))) < Mertens.primeProductLimitConstant+ε at hhi
  unfold normalizedRoughCellCount
  rw [div_div]
  change |((roughBand Y (exp (L^(-S))*Y) (exp (sqrt L))).card : ℝ)/D-
    Mertens.primeProductLimitConstant| ≤ ε
  apply abs_le.mpr
  constructor
  · have hn : D*(t*(1-L^(-(1 : ℝ)))) ≤
        ((roughBand Y (exp (L^(-S))*Y) (exp (sqrt L))).card : ℝ) := by nlinarith
    have hd : t*(1-L^(-(1 : ℝ))) ≤
        ((roughBand Y (exp (L^(-S))*Y) (exp (sqrt L))).card : ℝ)/D := by
      apply (le_div_iff₀ hD).mpr
      nlinarith
    linarith
  · have hn : ((roughBand Y (exp (L^(-S))*Y) (exp (sqrt L))).card : ℝ) ≤
        D*(t*(1+L^(-(1 : ℝ)))) := by nlinarith
    have hd : ((roughBand Y (exp (L^(-S))*Y) (exp (sqrt L))).card : ℝ)/D ≤
        t*(1+L^(-(1 : ℝ))) := by apply (div_le_iff₀ hD).mpr; nlinarith
    linarith
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_permutation_mul {S X : Type*}
    {P : S → Finset ℕ} {J ell : ℕ} (σ τ : PhysicalPermutations S J ell)
    (x : PhysicalSmallBigState P J ell X) :
    physicalSmallBigPermutation σ (physicalSmallBigPermutation τ x) =
      physicalSmallBigPermutation (τ * σ) x := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext g
      apply Function.Embedding.ext
      intro j
      rfl
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_invariant {S X : Type*}
    [Fintype S] [DecidableEq S] {P : S → Finset ℕ} {J ell : ℕ}
    (f : PhysicalSmallBigState P J ell X → ℂ) (τ : PhysicalPermutations S J ell)
    (x : PhysicalSmallBigState P J ell X) :
    physicalSmallBigAverage f (physicalSmallBigPermutation τ x) = physicalSmallBigAverage f x := by
  unfold physicalSmallBigAverage
  simp only [physical_small_big_permutation_mul]
  apply congrArg (fun z : ℂ => (Fintype.card (PhysicalPermutations S J ell) : ℂ)⁻¹ * z)
  exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => f (physicalSmallBigPermutation σ x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_energy_le
    {S X : Type*} [Fintype S] [dS : DecidableEq S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (hV : ∀ s, 0 < V s) (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (f : PhysicalSmallBigState P J ell X → ℂ) :
    physicalSmallBigEnergy V W (physicalSmallBigAverage f) ≤ physicalSmallBigEnergy V W f := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  have hc : (Fintype.card (PhysicalPermutations S J ell) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (PhysicalPermutations S J ell) ≠ 0)
  have hm : (∑ _σ : PhysicalPermutations S J ell,
      (Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹) = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc]
  have h := finite_subprobability_average_energy_le
    (fun _σ : PhysicalPermutations S J ell => (Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹)
    (physicalSmallBigMeasure V W) (by intro σ; positivity) hm.le
    (physical_small_big_measure_nonneg V hV W hW)
    (fun σ x => f (physicalSmallBigPermutation σ x))
  have he : (fun x => ∑ σ : PhysicalPermutations S J ell,
      (((Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹ : ℝ) : ℂ) *
        f (physicalSmallBigPermutation σ x)) = physicalSmallBigAverage f := by
    funext x
    simp only [physicalSmallBigAverage, Complex.ofReal_inv, Complex.ofReal_natCast, mul_sum]
  rw [he] at h
  simp_rw [physical_small_big_energy_eq, physical_small_big_permutation_energy] at h
  rw [← sum_mul, hm, one_mul] at h
  exact h
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_full_zero_above_cap
    {S G : Type*} [Fintype S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
    (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (kbig : SharedActiveLabels P shared → ℤ) (Vs : S → ℝ) (q ζ : ℝ)
    (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists Ps J → ℂ)
    (Ψ : ∀ d x, PhysicalResidues Ps → PhysicalSmallBigFullEvent n shared B Δ D d x → ℂ)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (hs : ¬ productTotalMemory s.2 ≤ B) :
    physicalSmallBigAction Vs q ζ aux κ (PhysicalSmallBigFullEvent n shared B Δ D)
      (physicalSmallBigFullTarget n shared B Δ D)
      (physicalSmallBigFullCoefficient n shared B Δ D μ ρ V Ψ)
      (fun x => kbig (productActiveMemorySplit shared B x).1) F s = 0 := by
  unfold physicalSmallBigAction
  apply sum_eq_zero
  intro e he
  simp only [physicalSmallBigEventWeight, physicalSmallBigFullCoefficient,
    fullActiveEdgeEventWeight, unrestrictedJointCutoffEventWeight,
    productActiveMemorySplit_total_memory, hs, false_and, if_false,
    mul_zero, Complex.ofReal_zero, zero_mul]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_multiplier_energy_le
    {S X : Type*} [Fintype S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (hV : ∀ s, 0 < V s) (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (g f : PhysicalSmallBigState P J ell X → ℂ) (hg : ∀ s, ‖g s‖ ≤ 1) :
    physicalSmallBigEnergy V W (fun s => g s * f s) ≤ physicalSmallBigEnergy V W f := by
  rw [← physical_small_big_energy_eq, ← physical_small_big_energy_eq]
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (physical_small_big_measure_nonneg V hV W hW s)
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    ‖g s * f s‖ = ‖g s‖ * ‖f s‖ := norm_mul _ _
    _ ≤ 1 * ‖f s‖ := mul_le_mul_of_nonneg_right (hg s) (norm_nonneg _)
    _ = _ := one_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_clean_pairing_energy_le
    {S X : Type*} [Fintype S] [dS : DecidableEq S] [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (hV : ∀ s, 0 < V s) (q : ℝ) (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (sourceGate targetGate : PhysicalSmallBigState P J ell X → ℂ)
    (hs : ∀ s, ‖sourceGate s‖ ≤ 1) (ht : ∀ s, ‖targetGate s‖ ≤ 1)
    {A M : ℝ} (hA : 0 ≤ A) (_hM : 0 ≤ M)
    (hcondition : ∀ u : PhysicalSmallBigState P J ell X → ℂ,
      physicalSmallBigConditionEnergy W (physicalSmallBigCondition V q u) ≤
        A * physicalSmallBigEnergy V W u)
    (F output : PhysicalSmallBigState P J ell X → ℂ)
    (v : PhysicalSharedLists P J → X → PhysicalResidues P → ℂ)
    (hclean : ∀ d, cleanWeightedNorm W (v d) ≤ M * cleanWeightedNorm W
      (physicalSmallBigCondition V q (fun s => targetGate s * F s) d))
    (hpair : ∀ u : PhysicalSmallBigState P J ell X → ℂ,
      (∑ s, (physicalSmallBigMeasure V W s : ℂ) * (starRingEnd ℂ) (u s) * output s) =
        ∑ d, ∑ r, ∑ x, (W x : ℂ) *
          (starRingEnd ℂ) (physicalSmallBigCondition V q (fun s => sourceGate s * u s) d x r) *
          v d x r) :
    physicalSmallBigEnergy V W output ≤ A ^ 2 * M ^ 2 * physicalSmallBigEnergy V W F := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  let Y := PhysicalSharedLists P J × (PhysicalResidues P × X)
  let ν : Y → ℝ := fun y => W y.2.2
  let C : (PhysicalSmallBigState P J ell X → ℂ) → Y → ℂ :=
    fun u y => physicalSmallBigCondition V q (fun s => sourceGate s * u s) y.1 y.2.2 y.2.1
  let w : Y → ℂ := fun y => v y.1 y.2.2 y.2.1
  have hCe (u : PhysicalSmallBigState P J ell X → ℂ) :
      finiteWeightedEnergy ν (C u) =
        physicalSmallBigConditionEnergy W
          (physicalSmallBigCondition V q (fun s => sourceGate s * u s)) := by
    simp only [ν, C, Y, finiteWeightedEnergy, Fintype.sum_prod_type, physicalSmallBigConditionEnergy]
  have hv : finiteWeightedEnergy ν w ≤ M ^ 2 * A *
      finiteWeightedEnergy (physicalSmallBigMeasure V W) F := by
    calc
      _ ≤ M ^ 2 * physicalSmallBigConditionEnergy W
          (physicalSmallBigCondition V q (fun s => targetGate s * F s)) := by
        simp only [ν, w, Y, finiteWeightedEnergy, Fintype.sum_prod_type,
          physicalSmallBigConditionEnergy, mul_sum]
        apply sum_le_sum
        intro d _
        have hd := hclean d
        rw [clean_weighted_norm_eq_aimeBeyond_energy,
          clean_weighted_norm_eq_aimeBeyond_energy] at hd
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd 2
        rw [mul_pow] at h
        simp only [finiteWeightedEnergy] at h
        rw [Real.sq_sqrt, Real.sq_sqrt] at h
        · simp only [mul_sum] at h
          convert h using 1 <;> congr 2
        all_goals exact sum_nonneg fun r _ => sum_nonneg fun x _ =>
          mul_nonneg (hW x) (sq_nonneg _)
      _ ≤ M ^ 2 * (A * physicalSmallBigEnergy V W (fun s => targetGate s * F s)) :=
        mul_le_mul_of_nonneg_left (hcondition _) (sq_nonneg _)
      _ ≤ M ^ 2 * (A * physicalSmallBigEnergy V W F) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (physical_small_big_multiplier_energy_le V hV W hW
            targetGate F ht) hA) (sq_nonneg _)
      _ = _ := by rw [physical_small_big_energy_eq]; ring
  have h := finite_conditioned_energy_le (physicalSmallBigMeasure V W) ν
    (physical_small_big_measure_nonneg V hV W hW) (fun y => hW y.2.2)
    C hA (mul_nonneg (sq_nonneg M) hA)
    (fun u => by
      rw [hCe, physical_small_big_energy_eq]
      exact (hcondition _).trans (mul_le_mul_of_nonneg_left
        (physical_small_big_multiplier_energy_le V hV W hW sourceGate u hs) hA))
    F output w hv (fun u => by
      have hp := hpair u
      simp only [ν, C, w, Y, Fintype.sum_prod_type] at hp ⊢
      convert hp using 1 <;> congr 3)
  rw [physical_small_big_energy_eq, physical_small_big_energy_eq] at h
  convert h using 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_clean_pairing_energy_bound
    {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S X : Type) [Fintype S] [DecidableEq S] [Fintype X]
      (P : S → Finset ℕ) [∀ p : PhysicalPrime P, NeZero p.2.val]
      (J : ℕ) (V : S → ℝ), (∀ s, v ≤ V s) →
      ∀ (W : X → ℝ), (∀ x, 0 ≤ W x) →
      ∀ (sourceGate targetGate : PhysicalSmallBigState P J ell X → ℂ),
      (∀ s, ‖sourceGate s‖ ≤ 1) → (∀ s, ‖targetGate s‖ ≤ 1) →
      ∀ (M : ℝ), 0 ≤ M →
      ∀ (F output : PhysicalSmallBigState P J ell X → ℂ)
        (w : PhysicalSharedLists P J → X → PhysicalResidues P → ℂ),
      (∀ d, cleanWeightedNorm W (w d) ≤ M * cleanWeightedNorm W
        (physicalSmallBigCondition V q (fun s => targetGate s * F s) d)) →
      (∀ u : PhysicalSmallBigState P J ell X → ℂ,
        (∑ s, (physicalSmallBigMeasure V W s : ℂ) * (starRingEnd ℂ) (u s) * output s) =
          ∑ d, ∑ r, ∑ x, (W x : ℂ) *
            (starRingEnd ℂ) (physicalSmallBigCondition V q (fun s => sourceGate s * u s) d x r) *
            w d x r) →
      physicalSmallBigEnergy V W output ≤
        A ^ (2 * Fintype.card S) * M ^ 2 * physicalSmallBigEnergy V W F := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_condition_energy_bound hq0 hq1 hv ell
  refine ⟨A, hA, ?_⟩
  intro S X _ dS _
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  intro P _ J V hV W hW sourceGate targetGate hs ht M hM F output w hclean hpair
  have h := physical_small_big_clean_pairing_energy_le V (fun s => hv.trans_le (hV s)) q W hW
    sourceGate targetGate hs ht (pow_nonneg (zero_le_one.trans hA) _) hM
    (hbound S X P J V hV W hW) F output w hclean hpair
  simpa only [← pow_mul, Nat.mul_comm (Fintype.card S) 2] using h
end Bounty
end
section
open Filter
open scoped Topology
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CleanMixedBigActiveInjective {S G : Type*} {Ps : S → Finset ℕ}
    {P Z : G → Type*} {J ell B : ℕ} {M : G → ℕ}
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) : Prop :=
  ∀ g, Function.Injective (s.2 g).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanMixedSourceGate {S G : Type*} {Ps : S → Finset ℕ}
    {P Z : G → Type*} {J ell B : ℕ} {M : G → ℕ}
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) : ℂ :=
  if CleanMixedBigActiveInjective s then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanMixedTargetGate {S G : Type*} {Ps : S → Finset ℕ}
    {P Z : G → Type*} {J ell B : ℕ} {M : G → ℕ}
    (Fs : ∀ g, Finset (Ps g))
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) : ℂ :=
  if CleanMixedBigActiveInjective s ∧
    (∀ g (j : Fin ell), s.1.2 g (Sum.inr j) ∉ Fs g) then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_mixed_big_active_injective_memory
    {S G : Type*} [DecidableEq G] {Ps : S → Finset ℕ}
    {P Z : G → Type*} {J ell B : ℕ} {M : G → ℕ}
    (s : PhysicalBareResidueState Ps J ell) (x : ProductBoundedOrderedState P Z M B)
    (g : G) (τ : Equiv.Perm (Fin (x g).2.1.val)) :
    CleanMixedBigActiveInjective (s, productMemoryPermuteAt x g τ) ↔
      CleanMixedBigActiveInjective (s, x) := by
  have he (j : G) : (productMemoryPermuteAt x g τ j).1 = (x j).1 := by
    by_cases hj : j = g
    · subst j
      simp only [productMemoryPermuteAt, Function.update_self]
    · simp only [productMemoryPermuteAt, Function.update_of_ne hj]
  simp only [CleanMixedBigActiveInjective, he]
section
variable
  {S G : Type*}
  {Ps : S → Finset ℕ}
  {P Z : G → Type*}
  {J ell B : ℕ}
  {M : G → ℕ}
include S G Ps P Z J ell B M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_mixed_source_gate_norm_le
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) :
    ‖cleanMixedSourceGate s‖ ≤ 1 := by
  unfold cleanMixedSourceGate
  split_ifs <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_mixed_target_gate_norm_le  (Fs : ∀ g, Finset (Ps g))
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) :
    ‖cleanMixedTargetGate Fs s‖ ≤ 1 := by
  unfold cleanMixedTargetGate
  split_ifs <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanMixedSourceGate_conj
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) :
    (starRingEnd ℂ) (cleanMixedSourceGate s) = cleanMixedSourceGate s := by
  unfold cleanMixedSourceGate
  split_ifs <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanMixedTargetGate_conj  (Fs : ∀ g, Finset (Ps g))
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) :
    (starRingEnd ℂ) (cleanMixedTargetGate Fs s) = cleanMixedTargetGate Fs s := by
  unfold cleanMixedTargetGate
  split_ifs <;> simp
end
section
variable
  {S G : Type*}
  [sharedInstance1 : DecidableEq G]
  {Ps : S → Finset ℕ}
  {P Z : G → Type*}
  {J ell B : ℕ}
  {M : G → ℕ}
include S G sharedInstance1 Ps P Z J ell B M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_mixed_source_gate_memory
    (s : PhysicalBareResidueState Ps J ell) (x : ProductBoundedOrderedState P Z M B)
    (g : G) (τ : Equiv.Perm (Fin (x g).2.1.val)) :
    cleanMixedSourceGate (s, productMemoryPermuteAt x g τ) = cleanMixedSourceGate (s, x) := by
  simp only [cleanMixedSourceGate, clean_mixed_big_active_injective_memory]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_mixed_target_gate_memory
     (Fs : ∀ g, Finset (Ps g))
    (s : PhysicalBareResidueState Ps J ell) (x : ProductBoundedOrderedState P Z M B)
    (g : G) (τ : Equiv.Perm (Fin (x g).2.1.val)) :
    cleanMixedTargetGate Fs (s, productMemoryPermuteAt x g τ) = cleanMixedTargetGate Fs (s, x) := by
  simp only [cleanMixedTargetGate, clean_mixed_big_active_injective_memory]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_mixed_target_gate_mul_memory_symmetric
     (Fs : ∀ g, Finset (Ps g))
    (f : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (hf : ∀ s, ProductMemorySymmetric (fun x => f (s, x))) :
    ∀ s, ProductMemorySymmetric (fun x => cleanMixedTargetGate Fs (s, x) * f (s, x)) := by
  intro s x g τ
  dsimp only
  rw [clean_mixed_target_gate_memory]
  exact congrArg (fun z : ℂ => cleanMixedTargetGate Fs (s, x) * z) (hf s x g τ)
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_weighted_sum
    {S X Q : Type*} [Fintype S] [dS : DecidableEq S] [Fintype Q]
    {P : S → Finset ℕ} {J ell : ℕ}
    (w : Q → ℂ) (F : Q → PhysicalSmallBigState P J ell X → ℂ) :
    physicalSmallBigAverage (fun s => ∑ a, w a * F a s) =
      fun s => ∑ a, w a * physicalSmallBigAverage (F a) s := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  funext s
  simp only [physicalSmallBigAverage, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro σ _
  ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_mass_fraction_polynomial_lower {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11 / 5 : ℝ) * (r : ℝ) * c = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, ∀ jStar : ℕ, J < jStar →
      ∀ σ : ℝ, 0 < σ → ∀ mass : ℝ → ℝ,
        (∀ᶠ L : ℝ in atTop, σ * candidateCoefficientWindowMass c L q r jStar / L ≤ mass L) →
        ∀ᶠ L : ℝ in atTop, Real.exp L * L ^ (-C) ≤ mass L := by
  obtain ⟨C, hC, J, hmass⟩ :=
    exists_candidate_coefficient_mass_polynomial_lower hc hr hq0 hq1 hcenter
  refine ⟨C + 2, by linarith, J, ?_⟩
  intro jStar hj σ hσ mass hfraction
  exact eventually_polynomial_mass_lower_transfer C hσ (hmass jStar hj) hfraction
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_centered_candidate_parameters {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, ∃ r : ℕ, 0 < c ∧ 0 < r ∧
      (11 / 5 : ℝ) * (r : ℝ) * c = 1 ∧ (6 / 5 : ℝ) * c ≤ δ := by
  obtain ⟨r, hrlarge⟩ := exists_nat_gt (max 1 (1 / δ))
  have hrone : (1 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hrlarge
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr : 0 < r := by exact_mod_cast hrpos
  have hdiv : 1 / δ < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hrlarge
  have hmul : 1 < (r : ℝ) * δ := (div_lt_iff₀ hδ).mp hdiv
  let c : ℝ := 5 / (11 * (r : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, r, hc, hr, ?_, ?_⟩
  · dsimp [c]
    field_simp
  · have heq : (6 / 5 : ℝ) * c = 6 / (11 * (r : ℝ)) := by dsimp [c]; ring
    rw [heq]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 11 * (r : ℝ))).mpr
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_shifted_prime_mass_supply_of_positive_fraction
    (hfraction : ∀ (c q : ℝ) (r : ℕ), 0 < c → 0 < r → 0 ≤ q → q < 1 →
      (11 / 5 : ℝ) * (r : ℝ) * c = 1 →
      ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∃ σ : ℝ, 0 < σ ∧
        ∀ᶠ L : ℝ in atTop, σ * candidateCoefficientWindowMass c L q r jStar / L ≤
          ∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => (2 * u + 1).Prime),
            candidateCoefficient c L q r jStar u) :
    CandidateShiftedPrimeMassSupply := by
  intro δ hδ hδsmall
  obtain ⟨c, r, hc, hr, hcenter, hsmall⟩ := exists_centered_candidate_parameters hδ
  obtain ⟨C, hC, Jbase, hbase⟩ := exists_candidate_mass_fraction_polynomial_lower
    hc hr (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1) hcenter
  obtain ⟨Jfrac, hfrac⟩ := hfraction c 0 r hc hr (by norm_num) (by norm_num) hcenter
  let jStar := max Jbase Jfrac + 1
  have hjbase : Jbase < jStar := by dsimp [jStar]; omega
  have hjfrac : Jfrac < jStar := by dsimp [jStar]; omega
  obtain ⟨σ, hσ, hmass⟩ := hfrac jStar hjfrac
  have hpoly := hbase jStar hjbase σ hσ _ hmass
  refine ⟨c, 0, C, r, jStar, hc, hr, by norm_num, by norm_num, hsmall, ?_⟩
  filter_upwards [hpoly] with L hL
  refine ⟨(arithmeticProductWindow 1 (Real.exp L)).filter (fun u => (2 * u + 1).Prime),
    filter_subset _ _, ?_, hL⟩
  intro u hu
  exact (mem_filter.mp hu).2
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  (P : G → Finset ℕ)
  (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hprime : ∀ g p, p ∈ P g → p.Prime)
  (V : G → ℝ)
  (hV : ∀ g, 0 < V g)
  (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
  (Q : Finset ℕ)
  (hQ : ∀ g, P g ⊆ Q)
  (α β γ : ℕ → ℂ)
  {A B C : ℝ}
  (hA : 0 ≤ A)
  (hB : 0 ≤ B)
  (hC : 0 ≤ C)
  (hα : ∀ m, ‖α m‖ ≤ A)
  (hβ : ∀ p, ‖β p‖ ≤ B)
  (hγ : ∀ r, ‖γ r‖ ≤ C)
  (J ell : ℕ)
  {q : ℝ}
  (hq0 : 0 ≤ q)
  (hq1 : q ≤ 1)
  (S : Finset ℤ)
  (N : ℕ)
  (hS : ∀ n ∈ S, 0 ≤ n ∧ n ≤ (N : ℤ))
  (f : ℤ → ℂ)
  (hf : ∀ n ∈ S, ‖f n‖ ≤ ‖invariantTripleEndpoint Q α β γ n.natAbs‖)
include G sharedInstance1 sharedInstance2 P hP hprime V hV hMass Q hQ α β γ A B C hA hB hC hα hβ hγ J ell q hq0 hq1 S N hS f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_invariant_endpoint_energy  :
    ‖physicalEndpointVector P V J ell q S f‖ ^ 2 ≤
      (A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15 := by
  classical
  apply physical_endpoint_energy_of_list_bounds P V hV hMass J ell hq0 hq1 S f (by positivity)
  intro L
  calc
    _ ≤ ∑ n ∈ S, if ∀ g s, ((L g s).val : ℤ) ∣ n
        then ‖invariantTripleEndpoint Q α β γ n.natAbs‖ ^ 2 else 0 := by
      apply sum_le_sum
      intro n hn
      split_ifs
      · exact pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2
      · exact le_rfl
    _ ≤ _ := invariant_triple_endpoint_list_energy P hP hprime Q hQ α β γ
      hA hB hC hα hβ hγ S N hS L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_invariant_endpoint_norm  :
    ‖physicalEndpointVector P V J ell q S f‖ ≤
      A * B * C * Real.sqrt N * (1 + Real.log N) ^ 8 := by
  have he := physical_invariant_endpoint_energy P hP hprime V hV hMass Q hQ α β γ
    hA hB hC hα hβ hγ J ell hq0 hq1 S N hS f hf
  have hp : (1 + Real.log N) ^ 15 ≤ (1 + Real.log N) ^ 16 :=
    pow_le_pow_right₀ (by linarith [Real.log_natCast_nonneg N]) (by decide)
  have hs : (A * B * C * Real.sqrt N * (1 + Real.log N) ^ 8) ^ 2 =
      (A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 16 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← pow_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hs]
  exact he.trans (mul_le_mul_of_nonneg_left hp (by positivity))
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_diagonal_divisor_fiber (E H : Finset ℕ) (w : ℕ)
    (hE : ∀ e∈E, 0<e) (hH : ∀ h∈H, 0<h) :
    (∑ v ∈ (E ×ˢ H).filter (fun v => 2*v.1*v.2=w),
      (v.2.divisors.card : ℝ)^2) ≤ (w.divisors.card : ℝ)^3 := by
  classical
  let F := (E ×ˢ H).filter (fun v => 2*v.1*v.2=w)
  by_cases hw : w=0
  · subst w
    have hF : F=∅ := by
      apply filter_eq_empty_iff.mpr
      intro v hv heq
      have he := hE v.1 (mem_product.mp hv).1
      have hh := hH v.2 (mem_product.mp hv).2
      nlinarith
    change (∑ v∈F, (v.2.divisors.card : ℝ)^2) ≤ _
    rw [hF, sum_empty]
    positivity
  have hdiv (v : ℕ×ℕ) (hv : v∈F) : v.2∣w := by
    refine ⟨2*v.1, ?_⟩
    have heq := (mem_filter.mp hv).2
    nlinarith
  have hinj : Set.InjOn (fun v : ℕ×ℕ => v.2) (↑F : Set (ℕ×ℕ)) := by
    intro v hv z hz hvz
    apply Prod.ext _ hvz
    have heqv := (mem_filter.mp hv).2
    have heqz := (mem_filter.mp hz).2
    have hh := hH v.2 (mem_product.mp (mem_filter.mp hv).1).2
    change v.2=z.2 at hvz
    nlinarith
  have hsub : F.image Prod.snd ⊆ w.divisors := by
    intro h hh
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    exact Nat.mem_divisors.mpr ⟨hdiv v hv, hw⟩
  change (∑ v∈F, (v.2.divisors.card : ℝ)^2) ≤ _
  calc
    _ = ∑ h∈F.image Prod.snd, (h.divisors.card : ℝ)^2 := (sum_image hinj).symm
    _ ≤ ∑ h∈w.divisors, (h.divisors.card : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ _h∈w.divisors, (w.divisors.card : ℝ)^2 := by
      apply sum_le_sum
      intro h hh
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hw (Nat.mem_divisors.mp hh).1)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_diagonal_shifted_fiber (E H : Finset ℕ) (v : ℕ)
    (hE : ∀ e∈E, 0<e) (hH : ∀ h∈H, 0<h) :
    (∑ z ∈ (E ×ˢ H).filter (fun z => v=2*z.1*z.2+1),
      (z.2.divisors.card : ℝ)^2) ≤ ((v-1).divisors.card : ℝ)^3 := by
  have hs : (E ×ˢ H).filter (fun z => v=2*z.1*z.2+1) ⊆
      (E ×ˢ H).filter (fun z => 2*z.1*z.2=v-1) := by
    intro z hz
    refine mem_filter.mpr ⟨(mem_filter.mp hz).1, ?_⟩
    have h := (mem_filter.mp hz).2
    omega
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
    (typeII_diagonal_divisor_fiber E H (v-1) hE hH)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_pair_sum_le_divisor_sum (M N : Finset ℕ) (X : ℕ) (f : ℕ → ℝ)
    (hM : ∀ m∈M, 0 < m) (hN : ∀ n∈N, 0 < n)
    (hX : ∀ m∈M, ∀ n∈N, m*n≤X) (hf : ∀ v, 0≤f v) :
    (∑ m∈M, ∑ n∈N, f (m*n)) ≤
      ∑ v∈Icc 1 X, (v.divisors.card : ℝ)*f v := by
  classical
  let P := M ×ˢ N
  have hmap : ∀ z∈P, z.1*z.2∈Icc 1 X := by
    intro z hz
    obtain ⟨hm,hn⟩ := mem_product.mp hz
    exact mem_Icc.mpr ⟨Nat.mul_pos (hM z.1 hm) (hN z.2 hn),hX z.1 hm z.2 hn⟩
  have hre : (∑ m∈M, ∑ n∈N, f (m*n)) = ∑ z∈P, f (z.1*z.2) := by
    simp only [P, sum_product]
  rw [hre]
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro v hv
  let F := P.filter (fun z => z.1*z.2=v)
  have hv0 : v≠0 := by have := (mem_Icc.mp hv).1; omega
  have hinj : Set.InjOn (fun z : ℕ×ℕ => z.1) (↑F : Set (ℕ×ℕ)) := by
    intro z hz w hw heq
    apply Prod.ext heq
    have hzv := (mem_filter.mp hz).2
    have hwv := (mem_filter.mp hw).2
    have hz0 := hM z.1 (mem_product.mp (mem_filter.mp hz).1).1
    apply Nat.eq_of_mul_eq_mul_left hz0
    simpa only [heq] using hzv.trans hwv.symm
  have hsub : F.image Prod.fst ⊆ v.divisors := by
    intro m hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    exact Nat.mem_divisors.mpr ⟨⟨z.2,(mem_filter.mp hz).2.symm⟩,hv0⟩
  have hc : F.card≤v.divisors.card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card hsub
  have heq : (∑ z∈F, f (z.1*z.2)) = (F.card : ℝ)*f v := by
    calc
      _ = ∑ _z∈F, f v := sum_congr rfl (fun z hz => congrArg f (mem_filter.mp hz).2)
      _ = _ := by simp only [sum_const,nsmul_eq_mul]
  change (∑ z∈F, f (z.1*z.2)) ≤ _
  rw [heq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hf v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_diagonal_divisor_moment (E H M N : Finset ℕ) (X : ℕ)
    (hE : ∀ e∈E, 0<e) (hH : ∀ h∈H, 0<h)
    (hM : ∀ m∈M, 0 < m) (hN : ∀ n∈N, 0 < n)
    (hX : ∀ m∈M, ∀ n∈N, m*n≤X) :
    (∑ m∈M, ∑ n∈N, ∑ z∈(E ×ˢ H).filter (fun z => m*n=2*z.1*z.2+1),
      (z.2.divisors.card : ℝ)^2) ≤ 2*(X : ℝ)*(1+Real.log X)^15 := by
  calc
    _ ≤ ∑ m∈M, ∑ n∈N, ((m*n-1).divisors.card : ℝ)^3 := by
      apply sum_le_sum
      intro m hm
      apply sum_le_sum
      intro n hn
      exact typeII_diagonal_shifted_fiber E H (m*n) hE hH
    _ ≤ ∑ v∈Icc 1 X, (v.divisors.card : ℝ)*((v-1).divisors.card : ℝ)^3 :=
      positive_pair_sum_le_divisor_sum M N X
        (fun v : ℕ => ((v-1).divisors.card : ℝ)^3) hM hN hX (fun _ => by positivity)
    _ ≤ _ := divisor_adjacent_cross_moment X
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_size_range_of_product_bounds {c L E B H : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hlog : 0 < log L) (hE1 : 1 ≤ E)
    {r jStar P : ℕ} (hr : 6 ≤ r) (hj : jStar ∈ candidateQIndices c L)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot)
    (htotal : exp B ≤ (P*orderedSlotProduct (candidateQSlotChoices c L r jStar) x : ℕ))
    (hretained : (P*(x (candidateRoughSlot c L r jStar (by omega) hj)).val : ℕ) ≤ exp H)
    (hE : log E ≤ B-H)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hweight : 0 < candidateAllocationWeight c L r jStar x (log E) take) :
    E/L^88 ≤ (candidateAllocatedFactor c L r jStar x take : ℝ) ∧
      (candidateAllocatedFactor c L r jStar x take : ℝ) ≤ E := by
  apply candidate_allocation_size_range hc hL hlog (zero_lt_one.trans_le hE1) hE1 hr x _ take hweight
  have hi := candidate_allocation_inventory_of_product_bounds c L r jStar P (by omega) hj x B H
    htotal hretained
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_good_tuple_range {c L E b : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hlog : 0 < log L) (hb : 0 ≤ b) (hE1 : 1 ≤ E)
    {r jStar P : ℕ} (hr : 6 ≤ r) (hj : jStar ∈ candidateQIndices c L)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot)
    (htotal : exp L ≤ (P*orderedSlotProduct (candidateQSlotChoices c L r jStar) x : ℕ))
    (hretained : (P*(x (candidateRoughSlot c L r jStar (by omega) hj)).val : ℕ) ≤ exp (b/2*L))
    (hE : log E ≤ (1-b)*L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hweight : 0 < candidateAllocationWeight c L r jStar x (log E) take) :
    E/L^88 ≤ (candidateAllocatedFactor c L r jStar x take : ℝ) ∧
      (candidateAllocatedFactor c L r jStar x take : ℝ) ≤ E := by
  apply candidate_allocation_size_range_of_product_bounds hc hL hlog hE1 hr hj x htotal hretained _ take hweight
  nlinarith [mul_nonneg hb hL.le]
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_supported_divisor_test_eq (W : ℝ) (n : ℕ) (F : ℕ → ℂ)
    (hF : ∀ m ∈ n.divisors, ¬(∀ p ∈ m.primeFactors, W ≤ (p : ℝ)) → F m = 0) :
    (∑ m ∈ n.divisors, F m) = ∑ m ∈ roughDivisors W n, F m := by
  classical
  symm
  apply sum_subset (filter_subset _ _)
  intro m hm hnot
  apply hF m hm
  intro hrough
  exact hnot (mem_filter.mpr ⟨hm,hrough⟩)
end Bounty
end
section
open Finset Classical Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_birthForest_low_rank_power_saving
    {a c C E G Cv Ca M Ch : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hM : 0 ≤ M) (hD : 0 ≤ G + Ca + M) (hgain : E + Cv + 1 ≤ G) :
    ∀ᶠ L : ℝ in atTop, ∀ N m : ℕ, L ^ a ≤ (N : ℝ) →
      ∀ b H : ℝ, L ^ c ≤ b → (m : ℝ) ≤ L ^ M → 0 ≤ H → H ≤ L ^ Ch →
        ∀ F : BirthForestCode m → ℂ,
          let r := Nat.ceil (((2 * C + E + 1) * N * Real.log L) / b)
          (∀ code, birthForestRank code < r →
            ‖F code‖ ≤ H * L ^ ((-G + Cv) * N + Cv +
              2 * birthForestRank code * (G + Ca))) →
          ‖∑ code ∈ (univ : Finset (BirthForestCode m)).filter
              (fun code => birthForestRank code < r),
            (-1 : ℂ) ^ birthForestRank code * F code‖ ≤ L ^ (-(E * N)) := by
  let D := G + Ca + M
  let ε := 1 / (4 * (D + 1))
  have hD0 : 0 ≤ D := hD
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hK : 0 ≤ 2 * C + E + 1 := by positivity
  have hratio : 2 * ε * D ≤ 1 / 2 := by
    have heq : 4 * (D + 1) * ε = 1 := by
      dsimp [ε]
      field_simp
    nlinarith
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop ha).eventually_ge_atTop (2 * (Cv + Ch + M + 1)),
    eventually_forest_rank_cutoff_small ha hc hε hK] with L hL hfixed hsmall
  intro N m hN b H hb hm hH hHb F
  dsimp only
  intro hF
  have hL0 : 0 < L := by linarith
  have hNr : (0 : ℝ) < N := (Real.rpow_pos_of_pos hL0 a).trans_le hN
  have hrr := (div_le_iff₀ hNr).mp (hsmall N hN b hb)
  apply birthForest_low_rank_power_saving F _ N
    (G := G) (Cv := Cv) (Ca := Ca) (M := M) (Ch := Ch) (E := E)
    hL hH hM hD hm hHb
  · linarith
  · have hrD := mul_le_mul_of_nonneg_right hrr hD0
    have hNratio := mul_le_mul_of_nonneg_right hratio hNr.le
    dsimp only [D] at hrD hNratio
    nlinarith
  · exact hgain
  · exact hF
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev EdgeDrawObservation (P : Type*) (t : ℕ) :=
  Σ _stores : Finset (Fin t), Σ promotions : Finset (Fin t), UnrestrictedFreshLabels P promotions
section
variable {G : Type*} [Fintype G] [dG : DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*) [∀ c, Fintype (A c)]
  (Δ D : ∀ c, A c → G → ℤ)
  (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  {R : Type*} (σ : ∀ c, A c → R ≃ R)
end
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_band_suffix_scale_sum_le {c L : ℝ} (hcL : 0 ≤ c*L) (b : ℕ) :
    (∑ j ∈ (candidateQIndices c L).filter (fun j => b ≤ j), c*L/2^j) ≤ 2*(c*L/2^b) := by
  let J := ⌊log (c*L/(20*log L))/log 2⌋₊
  have hsubset : (candidateQIndices c L).filter (fun j => b ≤ j) ⊆ Ico b (J+1) := by
    intro j hj
    obtain ⟨hjQ,hbj⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨hbj,Nat.lt_succ_of_le (mem_Icc.mp hjQ).2⟩
  have he (j : ℕ) : c*L/(2 : ℝ)^j = (c*L)*(1/2 : ℝ)^j := by
    rw [div_pow, one_pow]
    ring
  calc
    _ ≤ ∑ j ∈ Ico b (J+1), c*L/2^j :=
      sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => div_nonneg hcL (by positivity))
    _ = (c*L)*∑ j ∈ Ico b (J+1), (1/2 : ℝ)^j := by simp_rw [he]; rw [mul_sum]
    _ ≤ (c*L)*((1/2 : ℝ)^b/(1-1/2)) := mul_le_mul_of_nonneg_left
      (geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)) hcL
    _ = 2*(c*L/2^b) := by rw [he b]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_band_monotone {c L : ℝ} {r : ℕ}
    {i j : Fin ((candidateQIndices c L).card*r)} (hij : i ≤ j) :
    (candidateAllocationOrder c L r i).1.val ≤ (candidateAllocationOrder c L r j).1.val := by
  by_contra h
  have hh := candidate_allocation_band_strict (Nat.lt_of_not_ge h)
  exact (not_lt_of_ge hij) hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_suffix_scales {c L : ℝ} (hcL : 0 ≤ c*L) (r b : ℕ) :
    (∑ i : Fin ((candidateQIndices c L).card*r),
      if b ≤ (candidateAllocationOrder c L r i).1.val
      then c*L/2^(candidateAllocationOrder c L r i).1.val else 0) ≤
        2*(r : ℝ)*(c*L/2^b) := by
  classical
  calc
    _ = ∑ slot : (candidateQIndices c L) × Fin r,
        if b ≤ slot.1.val then c*L/2^slot.1.val else 0 :=
      Fintype.sum_equiv (candidateAllocationOrder c L r) _ _ (fun _ => rfl)
    _ = (r : ℝ)*∑ j : candidateQIndices c L, if b ≤ j.val then c*L/2^j.val else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_sum]
    _ = (r : ℝ)*∑ j ∈ (candidateQIndices c L).filter (fun j => b ≤ j), c*L/2^j := by
      rw [sum_filter]
      congr 1
      exact sum_coe_sort (candidateQIndices c L) (fun j => if b ≤ j then c*L/2^j else 0)
    _ ≤ (r : ℝ)*(2*(c*L/2^b)) :=
      mul_le_mul_of_nonneg_left (candidate_band_suffix_scale_sum_le hcL b) (Nat.cast_nonneg r)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_suffix_inventory_le {c L : ℝ} (hcL : 0 ≤ c*L)
    (r jStar : ℕ) (x : ∀ slot, candidateQSlotChoices c L r jStar slot)
    (i : Fin ((candidateQIndices c L).card*r)) :
    allocationSuffixInventory (fun k => log (candidateAllocationValue c L r jStar x k))
      (candidateAllocationActive c L r jStar) i ≤
        (12/5 : ℝ)*(r : ℝ)*(c*L/2^(candidateAllocationOrder c L r i).1.val) := by
  let b := (candidateAllocationOrder c L r i).1.val
  calc
    _ ≤ (6/5 : ℝ)*(∑ k : Fin ((candidateQIndices c L).card*r),
        if b ≤ (candidateAllocationOrder c L r k).1.val
        then c*L/2^(candidateAllocationOrder c L r k).1.val else 0) := by
      unfold allocationSuffixInventory
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      by_cases h : i ≤ k ∧ candidateAllocationActive c L r jStar k = true
      · rw [if_pos h, if_pos (candidate_allocation_band_monotone h.1)]
        have hv := (candidate_Q_slot_log_bounds c L r jStar (candidateAllocationOrder c L r k)
          (x _).property).2
        simpa only [candidateAllocationValue, mul_div_assoc] using hv
      · rw [if_neg h]
        positivity
    _ ≤ (6/5 : ℝ)*(2*(r : ℝ)*(c*L/2^b)) :=
      mul_le_mul_of_nonneg_left (candidate_allocation_suffix_scales hcL r b) (by norm_num)
    _ = _ := by dsimp [b]; ring
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_moment_polynomial {A : ℝ} (hA : 0 ≤ A) (M : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ p : Fin 4 → ℝ,
      (∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ M *
        ‖typeIIPulledFourier A (p 0) (p 1) (p 2) (p 3) ξ‖) ≤ C * (1 + ‖p‖) ^ d := by
  obtain ⟨R, hR, hs⟩ := typeII_pulled_support_radius A
  exact fourier_moment_polynomial_of_fixed_support
    (fun p : Fin 4 → ℝ => typeIIPulledSchwartz A (p 0) (p 1) (p 2) (p 3))
    (fun p => 1 + ‖p‖) (fun p => by linarith [norm_nonneg p]) R hR hs
    (typeII_pulled_derivative_polynomial_bound hA) M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_l1_polynomial {A : ℝ} (hA : 0 ≤ A) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ p : Fin 4 → ℝ,
      (∫ ξ : EuclideanSpace ℝ (Fin 3),
        ‖typeIIPulledFourier A (p 0) (p 1) (p 2) (p 3) ξ‖) ≤ C * (1 + ‖p‖) ^ d := by
  simpa only [pow_zero, one_mul] using typeII_pulled_fourier_moment_polynomial hA 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_tail_polynomial {A : ℝ} (hA : 0 ≤ A) (M : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ (p : Fin 4 → ℝ) (R : ℝ), 0 < R →
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | R < ‖ξ‖},
        ‖typeIIPulledFourier A (p 0) (p 1) (p 2) (p 3) ξ‖) ≤
          C * (1 + ‖p‖) ^ d * R ^ (-(M : ℝ)) := by
  obtain ⟨d, C, hC, hb⟩ := typeII_pulled_fourier_moment_polynomial hA M
  refine ⟨d, C + 1, by linarith, ?_⟩
  intro p R hR
  calc
    _ ≤ (∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖^M *
        ‖typeIIPulledFourier A (p 0) (p 1) (p 2) (p 3) ξ‖) / R^M :=
      euclidean_schwartz_norm_tail_le_moment _ M hR
    _ ≤ (C * (1 + ‖p‖)^d) / R^M := div_le_div_of_nonneg_right (hb p) (pow_nonneg hR.le M)
    _ ≤ ((C + 1) * (1 + ‖p‖)^d) / R^M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (pow_nonneg hR.le M)
    _ = _ := by rw [Real.rpow_neg hR.le, Real.rpow_natCast, div_eq_mul_inv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIPulledFourierIntegrand (A q a b c : ℝ)
    (t ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (((2 * Real.pi * inner ℝ ξ t : ℝ) : ℂ) * Complex.I) *
    typeIIPulledFourier A q a b c ξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_integrand_norm (A q a b c : ℝ)
    (t ξ : EuclideanSpace ℝ (Fin 3)) :
    ‖typeIIPulledFourierIntegrand A q a b c t ξ‖ = ‖typeIIPulledFourier A q a b c ξ‖ := by
  rw [typeIIPulledFourierIntegrand, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_integrand_integrable (A q a b c : ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) :
    Integrable (typeIIPulledFourierIntegrand A q a b c t) := by
  have hc : Continuous (typeIIPulledFourierIntegrand A q a b c t) := by
    unfold typeIIPulledFourierIntegrand
    apply Continuous.mul
    · fun_prop
    · exact (typeIIPulledFourier A q a b c).continuous
  apply (typeII_pulled_fourier_integrable A q a b c).norm.mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ξ => (typeII_pulled_fourier_integrand_norm A q a b c t ξ).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_truncation_le_tail (A q a b c R : ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) :
    ‖(typeIIPulledCutoff A q a b c t : ℂ) -
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ R},
          typeIIPulledFourierIntegrand A q a b c t ξ‖ ≤
      ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | R < ‖ξ‖},
        ‖typeIIPulledFourier A q a b c ξ‖ := by
  have hs : MeasurableSet {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ R} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have heq : {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ R}ᶜ =
      {ξ : EuclideanSpace ℝ (Fin 3) | R < ‖ξ‖} := by ext ξ; simp
  rw [typeII_pulled_fourier_inversion]
  change ‖(∫ ξ : EuclideanSpace ℝ (Fin 3), typeIIPulledFourierIntegrand A q a b c t ξ) - _‖ ≤ _
  rw [← setIntegral_compl hs (typeII_pulled_fourier_integrand_integrable A q a b c t), heq]
  apply (norm_integral_le_integral_norm _).trans
  exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall (fun ξ =>
    typeII_pulled_fourier_integrand_norm A q a b c t ξ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_truncation_polynomial {A : ℝ} (hA : 0 ≤ A) (M : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ (p : Fin 4 → ℝ) (R : ℝ), 0 < R →
      ∀ t : EuclideanSpace ℝ (Fin 3),
        ‖(typeIIPulledCutoff A (p 0) (p 1) (p 2) (p 3) t : ℂ) -
            ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ R},
              typeIIPulledFourierIntegrand A (p 0) (p 1) (p 2) (p 3) t ξ‖ ≤
          C * (1 + ‖p‖) ^ d * R ^ (-(M : ℝ)) := by
  obtain ⟨d, C, hC, hb⟩ := typeII_pulled_fourier_tail_polynomial hA M
  exact ⟨d, C, hC, fun p R hR t =>
    (typeII_pulled_fourier_truncation_le_tail A (p 0) (p 1) (p 2) (p 3) R t).trans (hb p R hR)⟩
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_divisor_test_absolute_bound {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ) (F : ℕ → ℕ → ℂ),
      (∀ u ∈ arithmeticProductWindow 1 (exp L), ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
      (∑ u ∈ arithmeticProductWindow 1 (exp L), candidateCoefficient c L q r jStar u *
        ∑ m ∈ (2*u+1).divisors, ‖F u m‖) ≤ exp L * L^C := by
  obtain ⟨K,hK,hcoef⟩ := exists_candidate_coefficient_divisor_bound hc hr hq0 hq1
  refine ⟨K+|A|+16, by positivity, ?_⟩
  filter_upwards [hcoef, eventually_arithmetic_window_divisor_cross_mass,
    eventually_ge_atTop (1 : ℝ)] with L hcoeff hmass hL
  intro jStar F hF
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hsum : (∑ u ∈ arithmeticProductWindow 1 (exp L), candidateCoefficient c L q r jStar u *
      ∑ m ∈ (2*u+1).divisors, ‖F u m‖) ≤
      L^(K+|A|) * ∑ u ∈ arithmeticProductWindow 1 (exp L),
        (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    have hu0 : u ≠ 0 := by
      have hh := ((mem_arithmeticProductWindow_iff one_ne_zero (exp L)).mp hu).1
      intro heq
      simp only [heq, mul_zero, Nat.cast_zero] at hh
      exact (exp_pos L).not_gt hh
    let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
    have hdiv : primePoolFreePart P u ∣ u :=
      ⟨primePoolPart P u, by simpa only [Nat.mul_comm] using (primePoolPart_mul_primePoolFreePart P u).symm⟩
    have hcard : ((primePoolFreePart P u).divisors.card : ℝ) ≤ (u.divisors.card : ℝ) := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hu0 hdiv)
    have hcU : candidateCoefficient c L q r jStar u ≤ L^K*(u.divisors.card : ℝ) :=
      (hcoeff jStar u).2.trans (mul_le_mul_of_nonneg_left hcard (rpow_nonneg hL0.le _))
    have hinner : (∑ m ∈ (2*u+1).divisors, ‖F u m‖) ≤
        ((2*u+1).divisors.card : ℝ)*L^|A| := by
      calc
        _ ≤ ∑ _m ∈ (2*u+1).divisors, L^|A| := sum_le_sum (fun m hm =>
          (hF u hu m hm).trans (rpow_le_rpow_of_exponent_le hL (le_abs_self A)))
        _ = _ := by simp
    calc
      _ ≤ (L^K*(u.divisors.card : ℝ))*(((2*u+1).divisors.card : ℝ)*L^|A|) :=
        mul_le_mul hcU hinner (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := by rw [rpow_add hL0]; ring
  calc
    _ ≤ L^(K+|A|) * ∑ u ∈ arithmeticProductWindow 1 (exp L),
        (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ) := hsum
    _ ≤ L^(K+|A|) * (exp L*L^(16 : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass (rpow_nonneg hL0.le _)
    _ = exp L*L^(K+|A|+16) := by rw [rpow_add hL0 (K+|A|) 16]; ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_retained_divisor_bound {c q : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ (r jStar : ℕ)
      (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
      (take : Fin ((candidateQIndices c L).card * r) → Bool)
      (_hkeep : take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar hr hj)) = false)
      (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ),
      (∀ slot p, p ∈ candidateQSlotChoices c L r jStar slot → ‖twist slot p‖ ≤ 1) →
      ∀ h : ℕ, h ≠ 0 →
        ‖candidateRetainedComplexCoefficient c L q r jStar take twist h‖ ≤
          L ^ C * (h.divisors.card : ℝ) := by
  obtain ⟨C, hC, hW⟩ := exists_candidate_marked_weight_rpow_bound hc hq0 hq1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hW, eventually_ge_atTop (0 : ℝ)] with L hW hL
  intro r jStar hr hj take hkeep twist htwist h hh
  let P := (candidatePIndices c L).biUnion (candidatePBand (c * L))
  have hres := norm_candidate_remaining_coefficient_le_divisors
    (mul_nonneg hc.le hL) hr hj take hkeep twist htwist (primePoolFreePart P h)
      (primePoolFreePart_ne_zero P hh)
  have hsub : (primePoolFreePart P h).divisors ⊆ h.divisors :=
    Nat.divisors_subset_of_dvd hh (Nat.div_dvd_of_dvd (primePoolPart_dvd P h))
  have hcard : ((primePoolFreePart P h).divisors.card : ℝ) ≤ h.divisors.card := by
    exact_mod_cast card_le_card hsub
  unfold candidateRetainedComplexCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW (h : ℤ)).1]
  exact mul_le_mul (hW (h : ℤ)).2 (hres.trans hcard) (norm_nonneg _)
    (Real.rpow_nonneg hL _)
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_boundary_scale (B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ L : ℝ in atTop,
      1 ≤ L ∧ L^(-B) ≤ 1/2 ∧ 1 ≤ exp L * L^(-B) := by
  filter_upwards [eventually_rpow_le_exp_sqrt B, eventually_ge_atTop (2 : ℝ)]
    with L hpow hL
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hsqrt : sqrt L ≤ L := sqrt_le_iff.mpr ⟨hL0.le, by nlinarith⟩
  have he : L^B ≤ exp L := hpow.trans (exp_le_exp.mpr hsqrt)
  refine ⟨hL1, ?_, ?_⟩
  · calc
      L^(-B) ≤ L^(-1 : ℝ) := rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = 1/L := by rw [rpow_neg_one, one_div]
      _ ≤ 1/2 := (div_le_div_iff₀ hL0 (by norm_num)).mpr (by linarith)
  · have hh := mul_le_mul_of_nonneg_right he (rpow_nonneg hL0.le (-B))
    rwa [← rpow_add hL0, add_neg_cancel, rpow_zero] at hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_typeII_boundary_divisor_mass (B D : ℝ)
    (hB : 1 ≤ B) (hBD : 2*D+17 ≤ B) :
    ∀ᶠ L : ℝ in atTop,
      (∑ u ∈ typeIIBoundaryWindow (exp L) (L^(-B)),
        (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ)) ≤ exp L * L^(-D) := by
  filter_upwards [eventually_boundary_scale B hB,
    eventually_ge_atTop (6 : ℝ), eventually_ge_atTop (35*(2+log 35)^15 : ℝ)]
    with L hscale hL6 hK
  have hL0 : 0 < L := by linarith [hscale.1]
  have hE : 1 ≤ exp L := one_le_exp hL0.le
  have hδ : 0 ≤ L^(-B) := rpow_nonneg hL0.le _
  let S := typeIIBoundaryWindow (exp L) (L^(-B))
  let N : ℕ := ⌊35*exp L⌋₊
  have hN0 : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNle : (N : ℝ) ≤ 35*exp L := Nat.floor_le (by positivity)
  have hlog : 1+log N ≤ (2+log 35)*L := by
    have hh := log_le_log hNpos hNle
    rw [log_mul (by norm_num : (35 : ℝ) ≠ 0) (exp_ne_zero L), log_exp] at hh
    have h35 : 0 ≤ log 35 := log_nonneg (by norm_num)
    nlinarith [hscale.1]
  have hmoment : (N : ℝ)*(1+log N)^15 ≤ exp L*L^(16 : ℝ) := by
    calc
      _ ≤ (35*exp L)*((2+log 35)*L)^15 :=
        mul_le_mul hNle (pow_le_pow_left₀ (by positivity) hlog 15)
          (by positivity) (by positivity)
      _ = (35*(2+log 35)^15)*exp L*L^15 := by rw [mul_pow]; ring
      _ ≤ L*exp L*L^15 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK (exp_pos _).le) (pow_nonneg hL0.le _)
      _ = exp L*L^(16 : ℝ) := by norm_num only [rpow_ofNat]; ring
  have hcard : (S.card : ℝ) ≤ exp L * L^(-B+1) := by
    have hc := typeII_boundary_window_card_le hE hδ hscale.2.1
    calc
      _ ≤ 4*L^(-B)*exp L+2 := hc
      _ ≤ 6*(exp L*L^(-B)) := by nlinarith [hscale.2.2]
      _ ≤ L*(exp L*L^(-B)) := mul_le_mul_of_nonneg_right hL6 (by positivity)
      _ = exp L*L^(-B+1) := by rw [rpow_add hL0, rpow_one]; ring
  have hmass := shifted_divisor_subset_concentration S N (by
    intro u hu
    have huhi := (mem_typeII_boundary_window_bounds hE hδ hscale.2.1 hu).2
    apply Nat.le_floor
    push_cast
    linarith)
  apply hmass.trans
  rw [← sqrt_mul (Nat.cast_nonneg S.card)]
  apply (sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  calc
    (S.card : ℝ)*((N : ℝ)*(1+log N)^15) ≤
        (exp L*L^(-B+1))*(exp L*L^(16 : ℝ)) :=
      mul_le_mul hcard hmoment (by positivity) (by positivity)
    _ = (exp L)^2 * L^(17-B) := by
      rw [show 17-B = (-B+1)+16 by ring, rpow_add hL0 (-B+1) 16]; ring
    _ ≤ (exp L)^2 * L^(-D+-D) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hscale.1 (by linarith)) (sq_nonneg _)
    _ = (exp L*L^(-D))^2 := by rw [rpow_add hL0]; ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_shifted_divisible_energy
    (Q : Finset ℕ) (α β γ : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (S : Finset ℤ) (δ : ℤ) (d N : ℕ) (hd : d ∈ Nat.factoredNumbers Q)
    (hδ : (d : ℤ) ∣ δ) (hdiv : ∀ n ∈ S, (d : ℤ) ∣ n)
    (hS : ∀ n ∈ S, 0 ≤ n + δ ∧ n + δ ≤ (N : ℤ)) :
    (∑ n ∈ S, ‖invariantTripleEndpoint Q α β γ (n + δ).natAbs‖ ^ 2) ≤
      (A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15 / d := by
  classical
  have h := invariant_triple_endpoint_int_divisible_energy Q α β γ hA hB hC hα hβ hγ
    (S.image (fun n => n + δ)) d N hd
    (by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      exact Int.natCast_dvd.mp (dvd_add (hdiv n hn) hδ))
    (by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      exact hS n hn)
  rw [sum_image] at h
  · exact h
  · intro a _ b _ hab
    exact add_right_cancel hab
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMellinSource (X Z v : ℝ) (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  ((X / (n : ℝ) : ℝ) : ℂ) * physicalMellinPhase (-v) ((n : ℝ) / Z) * f n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_pattern_phase_shift {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (ζ v : ℝ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (L R : PhysicalMarkLists P J ell) :
    physicalBarePatternScalar V C (ζ - v) K aux L R =
      physicalBarePatternScalar V C ζ K aux L R * physicalPhase (-v) (physicalD C L aux) := by
  classical
  unfold physicalBarePatternScalar
  split_ifs
  · rw [sub_eq_add_neg, physical_phase_add]
    ring
  · exact (zero_mul _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_source_edge {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (ζ v X Z : ℝ) (hZ : Z ≠ 0)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (L R : PhysicalMarkLists P J ell)
    (hD : physicalD C L aux ≠ 0) (f : ℤ → ℂ) (n : ℤ) (hn : n ≠ 0) :
    (starRingEnd ℂ) (physicalMellinSource X Z v f n) *
        physicalBarePatternScalar V C (ζ - v) K aux L R =
      (X : ℂ) * physicalMellinPhase v ((n : ℝ) / (Z * physicalD C L aux)) *
        ((n : ℂ)⁻¹ * (starRingEnd ℂ) (f n) *
          physicalBarePatternScalar V C ζ K aux L R) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [physicalMellinSource, map_mul, Complex.conj_ofReal,
    physical_mellin_phase_conj, neg_neg, physical_bare_pattern_phase_shift]
  calc
    _ = (X : ℂ) *
        (physicalMellinPhase v ((n : ℝ) / Z) * physicalPhase (-v) (physicalD C L aux)) *
        ((n : ℂ)⁻¹ * (starRingEnd ℂ) (f n) * physicalBarePatternScalar V C ζ K aux L R) := by
      push_cast
      ring
    _ = _ := by rw [physical_mellin_phase_ratio v (n : ℝ) Z _ hn' hZ hD]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_source_zero (X Z v : ℝ) (f : ℤ → ℂ) (n : ℤ) (hf : f n = 0) :
    physicalMellinSource X Z v f n = 0 := by
  simp only [physicalMellinSource, hf, mul_zero]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
section
variable
  {A : Type*}
  (s : Finset A)
  (ρ : ℝ → ℂ)
  (ν : ℝ → ℝ)
  (hρ : Integrable ρ)
  (hν : Continuous ν)
  (c : A → ℂ)
  (t : A → ℝ)
include A s ρ ν hρ hν c t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_mellin_sum_integrable  :
    Integrable (fun v => ρ v * ∑ a ∈ s, c a * physicalMellinPhase (ν v) (t a)) := by
  simp_rw [mul_sum]
  apply integrable_finsetSum
  intro a _
  apply ((physical_mellin_phase_integrable ρ ν hρ hν (t a)).mul_const (c a)).congr
  exact Filter.Eventually.of_forall (fun v => by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_mellin_sum_representation  (Ψ : ℝ → ℂ)
    (hΨ : ∀ a ∈ s, c a ≠ 0 → Ψ (t a) = ∫ v : ℝ, ρ v * physicalMellinPhase (ν v) (t a)) :
    (∑ a ∈ s, c a * Ψ (t a)) =
      ∫ v : ℝ, ρ v * ∑ a ∈ s, c a * physicalMellinPhase (ν v) (t a) := by
  have hi : ∀ a ∈ s, Integrable (fun v => ρ v * (c a * physicalMellinPhase (ν v) (t a))) := by
    intro a _
    apply ((physical_mellin_phase_integrable ρ ν hρ hν (t a)).mul_const (c a)).congr
    exact Filter.Eventually.of_forall (fun v => by ring)
  simp_rw [mul_sum]
  rw [integral_finsetSum s hi]
  apply sum_congr rfl
  intro a ha
  by_cases hc : c a = 0
  · simp only [hc, zero_mul, mul_zero, integral_zero]
  rw [hΨ a ha hc, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v => by ring)
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalMellinAtom {G I : Type*} [Fintype G]
    (P : G → Finset ℕ) (J ell : ℕ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (positions : Finset ℤ) :=
  Σ _x : physicalCutoff P J ell positions,
  Σ _y : physicalCutoff P J ell positions,
  Σ i : patterns, PhysicalAuxLabels P (C i.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMellinAtomCoefficient
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (f g : ℤ → ℂ)
    (a : PhysicalMellinAtom P J ell patterns C positions) : ℂ := by
  classical
  let x := a.1.val
  let y := a.2.1.val
  let i := a.2.2.1.val
  let aux := a.2.2.2
  exact if y.1 = x.1 + k i * (physicalD (C i) x.2.val aux : ℕ) then
    (x.1 : ℂ)⁻¹ * (starRingEnd ℂ) (f x.1) *
    physicalBarePatternScalar V (C i) (ζ i) (K i) aux x.2.val y.2.val * g y.1 *
    ((physicalVertexWeight x.2.val q x.1 * physicalVertexWeight y.2.val q y.1 : ℝ) : ℂ)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMellinAtomArgument
    {G I : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    {patterns : Finset I} {C : I → G → Finset (Fin J)} {positions : Finset ℤ}
    (Z : ℝ) (a : PhysicalMellinAtom P J ell patterns C positions) : ℝ :=
  (a.1.val.1 : ℝ) / (Z * physicalD (C a.2.2.1.val) a.1.val.2.val a.2.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_atom_sum
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (patterns : Finset I) (C : I → G → Finset (Fin J)) (positions : Finset ℤ)
    (F : PhysicalState P J ell → PhysicalState P J ell → ∀ i, PhysicalAuxLabels P (C i) → ℂ) :
    (∑ a : PhysicalMellinAtom P J ell patterns C positions,
      F a.1.val a.2.1.val a.2.2.1.val a.2.2.2) =
    ∑ x ∈ physicalCutoff P J ell positions, ∑ y ∈ physicalCutoff P J ell positions,
      ∑ i ∈ patterns, ∑ aux : PhysicalAuxLabels P (C i), F x y i aux := by
  classical
  simp only [Fintype.sum_sigma]
  rw [sum_coe_sort (physicalCutoff P J ell positions)
    (fun x => ∑ y : physicalCutoff P J ell positions, ∑ i : patterns,
      ∑ aux : PhysicalAuxLabels P (C i.val), F x y.val i.val aux)]
  apply sum_congr rfl
  intro x _
  rw [sum_coe_sort (physicalCutoff P J ell positions)
    (fun y => ∑ i : patterns, ∑ aux : PhysicalAuxLabels P (C i.val), F x y i.val aux)]
  apply sum_congr rfl
  intro y _
  exact sum_coe_sort patterns (fun i => ∑ aux : PhysicalAuxLabels P (C i), F x y i aux)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_atom_coefficient_zero
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (f g : ℤ → ℂ)
    (a : PhysicalMellinAtom P J ell patterns C positions) (hf : f a.1.val.1 = 0) :
    physicalMellinAtomCoefficient V patterns C q ζ k K positions f g a = 0 := by
  classical
  simp only [physicalMellinAtomCoefficient, hf, map_zero, mul_zero, zero_mul, ite_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_atom_argument_pos
    {G I : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    {patterns : Finset I} {C : I → G → Finset (Fin J)} {positions : Finset ℤ}
    {Z : ℝ} (hZ : 0 < Z) (hP : ∀ g p, p ∈ P g → 0 < p)
    (a : PhysicalMellinAtom P J ell patterns C positions) (hn : 0 < a.1.val.1) :
    0 < physicalMellinAtomArgument Z a := by
  unfold physicalMellinAtomArgument
  have hD := physical_D_pos (C a.2.2.1.val) a.1.val.2.val a.2.2.2 hP
  exact div_pos (by exact_mod_cast hn) (mul_pos hZ (by exact_mod_cast hD))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Action
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ Δ' D D' : ∀ k c, A k c → G → ℤ)
  (hΔ : ∀ k, Δ k = Δ' k)
  (hD : ∀ k c a g p, ((n g p : ℤ) ∣ D k c a g ↔ (n g p : ℤ) ∣ D' k c a g))
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_path_action (steps : List (Option (J ⊕ K)))
    (phase : ∀ x, FullPermutationMixedPath n S B A Δ D steps x → ℂ)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ) :
    fullPermutationMixedPathAction n S B A Δ D ω μ q ρ V steps phase f =
      fullPermutationMixedPathAction n S B A Δ' D' ω μ q ρ V steps
        (fun x p => phase x ((fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x).symm p)) f := by
  let _ : ∀ (tag : Option (J ⊕ K)) x, Fintype (FullPermutationMixedEvent n S B A Δ D tag x) :=
    fullPermutationMixedEventFintype n S B A Δ D
  let _ : ∀ (tag : Option (J ⊕ K)) x, Fintype (FullPermutationMixedEvent n S B A Δ' D' tag x) :=
    fullPermutationMixedEventFintype n S B A Δ' D'
  funext x
  let _ := finiteEventPathFintype (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) steps x
  let _ := finiteEventPathFintype (FullPermutationMixedEvent n S B A Δ' D')
    (fullPermutationMixedEventTarget n S B A Δ' D') steps x
  unfold fullPermutationMixedPathAction finiteEventPathAction
  rw [← (fullPermutationParameterPathEquiv n S B A Δ Δ' D D' hΔ hD steps x).sum_comp]
  apply sum_congr rfl
  intro p _
  rw [full_permutation_parameter_path_weight, full_permutation_parameter_path_terminal]
  simp only [Equiv.symm_apply_apply]
end Action
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_weighted_fiber_deficit_le (T : Finset ℕ) (fibers : ℕ → Finset ℕ)
    (bad : ℕ → Prop) [DecidablePred bad] (a d : ℕ → ℝ) (F : ℕ → ℕ → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hd : ∀ u ∈ T, 0 ≤ d u) (hda : ∀ u ∈ T, d u ≤ a u)
    (heq : ∀ u ∈ T, ¬bad u → d u = a u)
    (hF : ∀ u ∈ T, ∀ m ∈ fibers u, ‖F u m‖ ≤ M) :
    ‖(∑ u ∈ T, (a u : ℂ)*∑ m ∈ fibers u, F u m) -
        ∑ u ∈ T, (d u : ℂ)*∑ m ∈ fibers u, F u m‖ ≤
      M*(∑ u ∈ T.filter bad, a u*((fibers u).card : ℝ)) := by
  have hs : (∑ u ∈ T, (a u : ℂ)*∑ m ∈ fibers u, F u m) -
      (∑ u ∈ T, (d u : ℂ)*∑ m ∈ fibers u, F u m) =
      ∑ u ∈ T.filter bad, ((a u-d u : ℝ) : ℂ)*∑ m ∈ fibers u, F u m := by
    rw [← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro u hu
    by_cases hb : bad u
    · simp only [hb, if_true, Complex.ofReal_sub]
      ring
    · simp only [hb, if_false, heq u hu hb, sub_self]
  rw [hs]
  apply (norm_weighted_finite_fibers_le (T.filter bad) fibers (fun u => a u-d u) F M
    (fun u hu => sub_nonneg.mpr (hda u (mem_filter.mp hu).1))
    (fun u hu => hF u (mem_filter.mp hu).1)).trans
  apply mul_le_mul_of_nonneg_left _ hM
  apply sum_le_sum
  intro u hu
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (hd u (mem_filter.mp hu).1)) (Nat.cast_nonneg _)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_schwartz_tsupport_subset (r : ℝ) :
    tsupport (typeIIWindowLogSchwartz r) ⊆ tsupport typeIIWindowLogLocalizer := by
  apply (tsupport_comp_subset (g := fun x : ℝ => (x : ℂ)) (by simp)
    (typeIIWindowLogCutoff r)).trans
  exact tsupport_mul_subset_left.trans tsupport_mul_subset_left
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_support_radius :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ r : ℝ, tsupport (typeIIWindowLogSchwartz r) ⊆ Metric.closedBall 0 R := by
  obtain ⟨R, hR⟩ := typeII_window_log_localizer_hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro r
  exact (typeII_window_schwartz_tsupport_subset r).trans
    (hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_derivative_polynomial_bound (n : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ r s : ℝ,
      ‖iteratedFDeriv ℝ n (typeIIWindowLogSchwartz r) s‖ ≤ C * (1 + |r|) ^ d := by
  have hG : Function.HasTemperateGrowth (fun y : ℝ × ℝ => (typeIIWindowLogJoint y : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp typeII_window_log_joint_hasTemperateGrowth
  obtain ⟨d, C, hC, hb⟩ := hG.norm_iteratedFDeriv_le_uniform n
  obtain ⟨R, hR0, hR⟩ := typeII_window_support_radius
  refine ⟨d, C * (1 + R) ^ d, mul_nonneg hC (pow_nonneg (by linarith) _), ?_⟩
  intro r s
  by_cases hs : s ∈ Metric.closedBall 0 R
  · have hfun : (fun s : ℝ => (typeIIWindowLogJoint (r, s) : ℂ)) =
        (typeIIWindowLogSchwartz r : ℝ → ℂ) := by
      funext y
      change (typeIIWindowLogJoint (r, y) : ℂ) = (typeIIWindowLogCutoff r y : ℂ)
      rw [typeII_window_log_joint_eq]
    have hslice := norm_iteratedFDeriv_slice_le hG.1 r s n
    rw [hfun] at hslice
    have hsR : ‖s‖ ≤ R := mem_closedBall_zero_iff.mp hs
    have hbase : 1 + ‖(r, s)‖ ≤ (1 + R) * (1 + |r|) := by
      rw [Prod.norm_def, Real.norm_eq_abs]
      have hm : max |r| ‖s‖ ≤ |r| + R := max_le (by linarith) (by linarith [abs_nonneg r])
      nlinarith [abs_nonneg r]
    calc
      _ ≤ C * (1 + ‖(r, s)‖) ^ d := hslice.trans (hb n le_rfl (r, s))
      _ ≤ C * ((1 + R) * (1 + |r|)) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase d) hC
      _ = _ := by rw [mul_pow]; ring
  · have hz : iteratedFDeriv ℝ n (typeIIWindowLogSchwartz r) s = 0 := by
      apply Function.notMem_support.mp
      intro ht
      exact hs (hR r (support_iteratedFDeriv_subset n ht))
    rw [hz, norm_zero]
    positivity
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_mellin_phase {e h x : ℝ} (he : 0 < e) (hh : 0 < h) (hx : 0 < x) (ξ : ℝ) :
    Complex.exp (((2 * Real.pi * ξ * Real.log (e * h / x) : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) ^ (-((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        (e : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
          (h : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr he.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne'),
    ← Complex.ofReal_log hx.le, ← Complex.ofReal_log he.le, ← Complex.ofReal_log hh.le,
    ← Complex.exp_add, ← Complex.exp_add, Real.log_div (mul_ne_zero he.ne' hh.ne') hx.ne',
    Real.log_mul he.ne' hh.ne']
  congr 1
  push_cast
  ring
end Bounty
end
section
open Finset Filter Real
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_marked_prime_peel_error_energy
    {G : Type*} [DecidableEq G] (groups : Finset G) (P : G → Finset ℕ)
    {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v)
    (V : G → ℝ) (t : G → ℕ) (T : ℕ)
    (hV : ∀ g ∈ groups, v ≤ V g) (ht : ∀ g ∈ groups, t g ≤ T)
    (hprime : ∀ g ∈ groups, ∀ p ∈ P g, p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g : G) (hg : g ∈ groups) (k : ℕ) (htg : t g = k + 1)
    (Q : Finset ℕ) (hQ : P g ⊆ Q) (α β γ : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (S : Finset ℕ) (N : ℕ) (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N) :
    (∑ n ∈ S, ‖(markedDivisorWeight groups P q V t (n : ℤ) : ℂ) *
        invariantTripleEndpoint Q α β γ n -
      markedPrimePeel groups P q V t g k (invariantTripleEndpoint Q α β γ) n‖ ^ 2) ≤
      ((markedDivisorBound q v T) ^ groups.card * (1 + 2 * Real.log N / v)) ^ 2 *
        (((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) *
          ∑ p ∈ P g, 1 / (p : ℝ) ^ 2) := by
  have hsupport (p : ℕ) (hp : p ∈ P g) : p ∈ Nat.factoredNumbers Q := by
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (hprime g hg p hp).ne_zero
    rw [(hprime g hg p hp).primeFactors]
    exact singleton_subset_iff.mpr (hQ hp)
  have hinvariant (n p : ℕ) (hp : p ∈ P g) (hpn : p ∣ n) :
      invariantTripleEndpoint Q α β γ (n / p) = invariantTripleEndpoint Q α β γ n := by
    have he := invariant_triple_endpoint_mul_supported (hsupport p hp) α β γ (n / p)
    rw [Nat.mul_div_cancel' hpn] at he
    exact he.symm
  apply invariant_triple_endpoint_square_error_energy Q (P g) α β γ
    hA hB hC hα hβ hγ hsupport S N (fun n hn => (hS n hn).2)
  · intro n _ hsq
    exact sub_eq_zero.mpr (marked_prime_peel_exact groups P q V t hprime hdis
      g hg k htg n hsq (invariantTripleEndpoint Q α β γ) (hinvariant n))
  · intro n hn
    exact marked_prime_peel_error_norm_le groups P hq0 hq1 hv V t T hV ht g hg k
      (by omega) (hprime g hg) (invariantTripleEndpoint Q α β γ) n N
      (hS n hn).1 (hS n hn).2 (hinvariant n)
end Bounty
end
section
open Classical
namespace Bounty
section Total
end Total
end Bounty
end
end
