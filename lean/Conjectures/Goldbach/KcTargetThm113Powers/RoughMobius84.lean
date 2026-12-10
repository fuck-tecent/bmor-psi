import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcOmegaTargetModmV2PrincipalRoughBounds
import Conjectures.Goldbach.ChowlaMajorArcRoughMoebius

/-! Lemma 8.4 with the Mertens-sensitive Rankin bound for z = exp((log N)^ζ).
The final finite-sum assembly is adapted from the project's
KcOmegaTargetModmV2/PrincipalRoughBounds.lean. The powers of z in its
estimate are replaced, through the local prime products, by powers of log z. -/
namespace GoldbachPreparation.RoughMobius84
open Finset ArithmeticFunction
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalMuPhiRough
open KcOmegaTargetModmV2.PrincipalRoughBounds
open scoped BigOperators Classical ArithmeticFunction.Moebius
noncomputable section

def primeMass (z : ℕ) : ℝ := ∑ p ∈ (Icc 1 z).filter Nat.Prime, 1/(p:ℝ)
abbrev loss (z : ℕ) : ℝ := Real.exp (6*primeMass z)

lemma one_le_loss (z : ℕ) : 1 ≤ loss z := by
  apply Real.one_le_exp
  have : 0 ≤ primeMass z := Finset.sum_nonneg (by intros; positivity)
  positivity

lemma loss_log_bound : ∃ B : ℝ, 0 < B ∧ ∀ z : ℕ, 8 ≤ z → loss z ≤ B*(Real.log z)^6 := by
  obtain ⟨B,h⟩ := ChowlaMajorArcRM.cm_mertens
  refine ⟨Real.exp (6*B),Real.exp_pos _,?_⟩
  intro z hz
  have pos : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hh : 6*primeMass z ≤ 6*B+6*Real.log (Real.log z) := by
    have h' := h z hz; change primeMass z ≤ _ at h'; linarith
  apply (Real.exp_le_exp.mpr hh).trans_eq
  rw [Real.exp_add,show (6:ℝ)*Real.log (Real.log z) = ((6:ℕ):ℝ)*Real.log (Real.log z) by norm_num,
    Real.exp_nat_mul,Real.exp_log pos]

lemma prime_product_bound {z : ℕ} {s : Finset ℕ} {f : ℕ → ℝ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ z) (hf : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 1+6/(p:ℝ)) :
    ∏ p ∈ s, f p ≤ loss z := by
  calc _ ≤ ∏ p ∈ s, Real.exp (6*(1/(p:ℝ))) := by
          apply Finset.prod_le_prod₀ (fun p hp => (hf p hp).1)
          intro p hp
          apply (hf p hp).2.trans
          rw [mul_one_div,add_comm]
          exact Real.add_one_le_exp _
       _ ≤ _ := by
          rw [← Real.exp_sum,← Finset.mul_sum]
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(hs p hp).1.pos,(hs p hp).2⟩,(hs p hp).1⟩) (by intros; positivity)

lemma inv_totient_sharp {z t : ℕ} (_hz : 2 ≤ z) (ht : isSqfSmooth z t) :
    1 / (Nat.totient t:ℝ) ≤ loss z / t := by
  have htpos := Nat.pos_of_ne_zero ht.1.ne_zero
  have hp : 0 < (t.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr htpos
  have htR : (0:ℝ) < t := by exact_mod_cast htpos
  rw [div_le_div_iff₀ hp htR,one_mul,← div_le_iff₀ hp]
  have ha : (t:ℝ) = ∏ p ∈ t.primeFactors, (p:ℝ) := by
    conv_lhs => rw [squarefree_eq_prod_primeFactors ht.1]
    exact Nat.cast_prod _ _
  have hb : (t.totient:ℝ) = ∏ p ∈ t.primeFactors, ((p:ℝ)-1) := by
    conv_lhs => rw [totient_eq_prod_primeFactors_sub_one ht.1]
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
  rw [ha,hb,← Finset.prod_div_distrib]
  apply prime_product_bound (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,ht.2 p hp⟩)
  intro p hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  refine ⟨div_nonneg (by linarith) (by linarith),?_⟩
  rw [div_le_iff₀ (by linarith)]
  field_simp
  nlinarith

lemma inv_sub_two_sharp {z t : ℕ} (_hz : 3 ≤ z) (ht : isSqfSmooth z t) (hodd : ¬ 2 ∣ t) :
    ∏ p ∈ t.primeFactors, 1 / ((p:ℝ)-2) ≤ (loss z)^2 / t := by
  have htpos := Nat.pos_of_ne_zero ht.1.ne_zero
  have ha : (t:ℝ) = ∏ p ∈ t.primeFactors, (p:ℝ) := by
    conv_lhs => rw [squarefree_eq_prod_primeFactors ht.1]
    exact Nat.cast_prod _ _
  rw [le_div_iff₀ (by exact_mod_cast htpos),ha,← Finset.prod_mul_distrib]
  apply le_trans _ (le_self_pow₀ (one_le_loss z) (by decide : 2 ≠ 0))
  apply prime_product_bound (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,ht.2 p hp⟩)
  intro p hp
  have pprime := Nat.prime_of_mem_primeFactors hp
  have pbig : 2 < p := lt_of_le_of_ne pprime.two_le (fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hp))
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast pbig
  have pos : (0:ℝ) < p := by linarith
  have den : (0:ℝ) < p-2 := by linarith
  refine ⟨by positivity,?_⟩
  rw [one_div,inv_mul_eq_div,div_le_iff₀ den]
  field_simp
  nlinarith

lemma rankin {z T W : ℕ} (hz : 8 ≤ z) (hT : 1 ≤ T) :
    ∑ a ∈ (Ioc T W).filter (GoldbachQuasiRh.q3i z), 1/(a:ℝ) ≤
      64*Real.exp 6*(loss z)^6*(T:ℝ)^(-(1/Real.log (z:ℝ))) := by
  apply (ChowlaMajorArcRM.cm_qiz hz hT (primeMass z) le_rfl).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hpow := le_self_pow₀ (one_le_loss z) (by decide : 6 ≠ 0)
  change 64*loss z ≤ _
  have hexp : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
  calc _ ≤ 64 * (loss z)^6 := by gcongr
       _ ≤ _ := by gcongr; linarith

lemma sum_smooth_Ioc_inv_le {z T W : ℕ} (hz : 8 ≤ z) (hT : 1 ≤ T) :
    ∑ t ∈ (Finset.Ioc T W).filter (fun t => isSqfSmooth z t), (1 : ℝ) / (t : ℝ) ≤
      64 * Real.exp 6 * (loss z) ^ 6 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans
    (rankin (z := z) (T := T) (W := W) hz hT)
  intro t ht
  rcases Finset.mem_filter.mp ht with ⟨htI, ht_sqf, ht_sm⟩
  rcases Finset.mem_Ioc.mp htI with ⟨htT, htW⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨htT, htW⟩, ht_sqf.ne_zero, ht_sm⟩

/-- Smooth reciprocal tail bound over subsets of `P1 z M` whose product exceeds `T`. -/
lemma sum_powerset_smooth_tail_inv_le {z M T : ℕ} (hz : 8 ≤ z) (hT : 1 ≤ T) :
    ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
      (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
      64 * Real.exp 6 * (loss z) ^ 6 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by
  set U := ∏ p ∈ P1 z M, p
  have h1 : ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
      (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
      ∑ t ∈ (Finset.Ioc T U).filter (GoldbachQuasiRh.q3i z), (1 : ℝ) / (t : ℝ) := by
    have hinj : ∀ s₁ ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
        ∀ s₂ ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
        ∏ p ∈ s₁, p = ∏ p ∈ s₂, p → s₁ = s₂ := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hpr₁ : ∀ p ∈ s₁, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₁).1 hp)).2.1
      have hpr₂ : ∀ p ∈ s₂, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₂).1 hp)).2.1
      have h1 := primeFactors_prod_primes hpr₁
      have h2 := primeFactors_prod_primes hpr₂
      rw [heq] at h1; exact h1.symm.trans h2
    have himg : ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
          (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) =
        ∑ t ∈ ((P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p)).image (fun s => ∏ p ∈ s, p),
          (1 : ℝ) / (t : ℝ) :=
      (Finset.sum_image (f := fun t : ℕ => (1 : ℝ) / (t : ℝ)) hinj).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rcases Finset.mem_filter.mp hs with ⟨hsp, hTlt⟩
    have hsub := Finset.mem_powerset.mp hsp
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hsub hp)).2.1
    have hUpos : 0 < U := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
    have hleU : ∏ p ∈ s, p ≤ U := Nat.le_of_dvd hUpos (Finset.prod_dvd_prod_of_subset s (P1 z M) id hsub)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hTlt, hleU⟩,
      (squarefree_prod_primes hpr).ne_zero, fun p hp => ?_⟩
    rw [primeFactors_prod_primes hpr] at hp
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hp)).1).2
  exact h1.trans (rankin (z := z) (T := T) (W := U) hz hT)

private lemma rough_main_term_tail_bound {z M W : ℕ} (hz : 8 ≤ z) (hM : 2 ≤ M)
    (hMeven : Even M) (hW : 16 ≤ W) :
    let T : ℕ := ⌊(W : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let T_set := (Finset.Icc 1 W).filter (fun t => isSqfSmooth z t ∧ t.Coprime M)
    |(∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) * S0 (M * t)) - S0 M / E1 z M| ≤
      64 * Real.exp 6 * S0 M * (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by
  intro T T_set
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg hW1
  have hT_pos : 1 ≤ T := Nat.le_floor (Real.one_le_rpow hW1 (by norm_num))
  have hT_le_W : T ≤ W := by
    have h1 : (T : ℝ) ≤ (W : ℝ) := (Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast h1
  have hS0_nn : 0 ≤ S0 M := by
    unfold S0
    refine mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  have hM_bij : (∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) * S0 (M * t)) =
      ∑ s ∈ (P1 z M).powerset.filter (fun s => ∏ p ∈ s, p ≤ T),
        (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p) := by
    symm
    refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsp, hleT⟩
      have hsub := Finset.mem_powerset.mp hsp
      have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hsub hp)).2.1
      have ht1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hpr p hp).one_le
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, hleT.trans hT_le_W⟩,
        ⟨squarefree_prod_primes hpr, fun p hp => by
          rw [primeFactors_prod_primes hpr] at hp
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hp)).1).2⟩,
        Nat.Coprime.prod_left fun p hp => (Finset.mem_filter.mp (hsub hp)).2.2⟩, hleT⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have hpr₁ : ∀ p ∈ s₁, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₁).1 hp)).2.1
      have hpr₂ : ∀ p ∈ s₂, Nat.Prime p := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hs₂).1 hp)).2.1
      have h1 := primeFactors_prod_primes hpr₁
      have h2 := primeFactors_prod_primes hpr₂
      rw [heq] at h1; exact h1.symm.trans h2
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, htT⟩
      rcases Finset.mem_filter.mp htS with ⟨_, ⟨ht_sqf, ht_sm⟩, htM⟩
      refine ⟨t.primeFactors, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, ?_⟩,
        (squarefree_eq_prod_primeFactors ht_sqf).symm⟩
      · have hpr := Nat.prime_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, ht_sm p hp⟩, hpr,
          htM.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩
      · rw [← squarefree_eq_prod_primeFactors ht_sqf]; exact htT
    · intro _ _; rfl
  have htot_split := (Finset.sum_filter_add_sum_filter_not (P1 z M).powerset
    (fun s => ∏ p ∈ s, p ≤ T)
    (fun s => (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p))).symm
  rw [sum_smooth_inv_totient_S0_eq hM hMeven, ← hM_bij] at htot_split
  have hdiff_eq : (∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) * S0 (M * t)) - S0 M / E1 z M =
      -(∑ s ∈ (P1 z M).powerset.filter (fun s => ¬ ∏ p ∈ s, p ≤ T),
        (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p)) := by linarith
  rw [hdiff_eq, abs_neg]
  have hfilt_eq : (P1 z M).powerset.filter (fun s => ¬ ∏ p ∈ s, p ≤ T) =
      (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p) := by
    ext s; simp only [Finset.mem_filter, not_le]
  rw [hfilt_eq]
  have hterm_le : ∀ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
      (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p) ≤
        S0 M * (loss z) ^ 2 * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := by
    intro s hs
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hsub hp)).2.1
    set t := ∏ p ∈ s, p
    have ht1 : 1 ≤ t := Finset.one_le_prod fun p hp => (hpr p hp).one_le
    have ht_cop : t.Coprime M := Nat.Coprime.prod_left fun p hp => (Finset.mem_filter.mp (hsub hp)).2.2
    have ht_sqf : Squarefree t := squarefree_prod_primes hpr
    have ht_pf : t.primeFactors = s := primeFactors_prod_primes hpr
    have ht_sm : isSqfSmooth z t := ⟨ht_sqf, fun p hp => by
      rw [ht_pf] at hp; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hp)).1).2⟩
    have ht_odd : ¬ 2 ∣ t := by
      intro h2t
      have h2M : 2 ∣ M := even_iff_two_dvd.mp hMeven
      have h21 : 2 ∣ 1 := ht_cop ▸ Nat.dvd_gcd h2t h2M
      omega
    have hrew : (1 / (Nat.totient t : ℝ)) * S0 (M * t) =
        S0 M * ∏ p ∈ t.primeFactors, ((1 : ℝ) / ((p : ℝ) - 2)) := by
      rw [S0_mul_coprime hM hMeven ht1 ht_cop, totient_eq_prod_primeFactors_sub_one ht_sqf,
        Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      have hm : (∏ p ∈ t.primeFactors, (((p - 1 : ℕ) : ℝ))⁻¹) *
          (S0 M * ∏ p ∈ t.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - 2))) =
          S0 M * ∏ p ∈ t.primeFactors, ((((p - 1 : ℕ) : ℝ))⁻¹ * (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
        rw [Finset.prod_mul_distrib]; ring
      rw [hm]; congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprp := Nat.prime_of_mem_primeFactors hp
      have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hprp.one_le, Nat.cast_one]
      have hne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprp.two_le
        linarith
      rw [hp_sub]; field_simp [hne]
    rw [hrew]
    have hbd := inv_sub_two_sharp (by omega) ht_sm ht_odd
    calc S0 M * ∏ p ∈ t.primeFactors, ((1 : ℝ) / ((p : ℝ) - 2))
        ≤ S0 M * ((loss z) ^ 2 / (t : ℝ)) := mul_le_mul_of_nonneg_left hbd hS0_nn
      _ = S0 M * (loss z) ^ 2 * ((1 : ℝ) / (t : ℝ)) := by ring
  have hnonneg : 0 ≤ ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
      (1 / (Nat.totient (∏ p ∈ s, p) : ℝ)) * S0 (M * ∏ p ∈ s, p) := by
    refine Finset.sum_nonneg fun s hs => mul_nonneg (by positivity) ?_
    unfold S0
    refine mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  rw [abs_of_nonneg hnonneg]
  calc _ ≤ ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
          S0 M * (loss z) ^ 2 * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := Finset.sum_le_sum hterm_le
    _ = (S0 M * (loss z) ^ 2) * ∑ s ∈ (P1 z M).powerset.filter (fun s => T < ∏ p ∈ s, p),
          ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (S0 M * (loss z) ^ 2) * (64 * Real.exp 6 * (loss z) ^ 6 * (T : ℝ) ^ (-(1 / Real.log ↑z))) :=
        mul_le_mul_of_nonneg_left (sum_powerset_smooth_tail_inv_le hz hT_pos) (by positivity)
    _ = 64 * Real.exp 6 * S0 M * (loss z) ^ 8 * 1 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by ring
    _ ≤ 64 * Real.exp 6 * S0 M * (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by
        have h1 : (1 : ℝ) ≤ (1 + Real.log (W : ℝ)) ^ 2 := by nlinarith
        have hnn : 0 ≤ 64 * Real.exp 6 * S0 M * (loss z) ^ 8 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by positivity
        nlinarith

/-- Per-`t` head exponent bound for `1 ≤ t ≤ ⌊W^(1/4)⌋₊`. -/
private lemma rough_head_factor {M W t : ℕ} (hW : 16 ≤ W) (ht1 : 1 ≤ t)
    (htT : t ≤ ⌊(W : ℝ) ^ (1 / 4 : ℝ)⌋₊) :
    ((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      2 * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_le_W14 : ((⌊(W : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have ht_le_W : t ≤ W := htT.trans (by
    exact_mod_cast hT_le_W14.trans
      ((Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
  have hWt_pos : 1 ≤ W / t := Nat.div_pos ht_le_W (by omega)
  have hWt_lo : (1 / 2 : ℝ) * (W : ℝ) ^ (3 / 4 : ℝ) ≤ ((W / t : ℕ) : ℝ) := by
    have hdiv_gt : W < (W / t + 1) * t := by
      have := Nat.lt_div_mul_add (a := W) (by omega : 0 < t); linarith
    have h2Wt : W ≤ 2 * (W / t) * t := by
      have : W / t + 1 ≤ 2 * (W / t) := by omega
      nlinarith
    have h2WtR : (W : ℝ) ≤ 2 * ((W / t : ℕ) : ℝ) * (t : ℝ) := by exact_mod_cast h2Wt
    have ht_le_W14 : (t : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) := (Nat.cast_le.mpr htT).trans hT_le_W14
    have hW_split : (W : ℝ) = (W : ℝ) ^ (3 / 4 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hW_pos]; norm_num
    have h1 : (W : ℝ) ^ (3 / 4 : ℝ) * (t : ℝ) ≤ 2 * ((W / t : ℕ) : ℝ) * (t : ℝ) := by
      calc (W : ℝ) ^ (3 / 4 : ℝ) * (t : ℝ)
          ≤ (W : ℝ) ^ (3 / 4 : ℝ) * (W : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left ht_le_W14 (by positivity)
        _ = (W : ℝ) := hW_split.symm
        _ ≤ 2 * ((W / t : ℕ) : ℝ) * (t : ℝ) := h2WtR
    have h2 : (W : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * ((W / t : ℕ) : ℝ) := le_of_mul_le_mul_right h1 ht_pos
    linarith
  have hWt_rpow : ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 * (W : ℝ) ^ (-(3 / 32 : ℝ)) := by
    have h1 : ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ((1 / 2 : ℝ) * (W : ℝ) ^ (3 / 4 : ℝ)) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hWt_lo (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hW_pos.le] at h1
    have h2p : (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : -(-(1 / 8 : ℝ)) ≤ 1)).trans_eq (Real.rpow_one 2)
    have hmul : (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) * (W : ℝ) ^ ((3 / 4 : ℝ) * -(1 / 8 : ℝ)) ≤
        2 * (W : ℝ) ^ (-(3 / 32 : ℝ)) := by
      convert mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hW_pos.le (-(3 / 32 : ℝ))) using 2
      norm_num
    exact h1.trans hmul
  have hMt_rpow : ((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) ≤
      (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (1 / 40000 : ℝ) := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg t)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ht_le_W14 : (t : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) := (Nat.cast_le.mpr htT).trans hT_le_W14
    calc (t : ℝ) ^ (1 / 10000 : ℝ) ≤ ((W : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 10000 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg t) ht_le_W14 (by norm_num)
      _ = (W : ℝ) ^ (1 / 40000 : ℝ) := by rw [← Real.rpow_mul hW_pos.le]; norm_num
  have hW_comb : (W : ℝ) ^ (1 / 40000 : ℝ) * (W : ℝ) ^ (-(3 / 32 : ℝ)) ≤ (W : ℝ) ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hW_pos]
    exact Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num)
  calc ((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))
      ≤ ((M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (1 / 40000 : ℝ)) * (2 * (W : ℝ) ^ (-(3 / 32 : ℝ))) :=
        mul_le_mul hMt_rpow hWt_rpow (by positivity) (by positivity)
    _ = 2 * (M : ℝ) ^ (1 / 10000 : ℝ) * ((W : ℝ) ^ (1 / 40000 : ℝ) * (W : ℝ) ^ (-(3 / 32 : ℝ))) := by ring
    _ ≤ 2 * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hW_comb (by positivity)

/-- Weighted `z`-smooth convolution bound for `∑_{t ∈ T_set} (w t / φ(t)) * ∑_{k ≤ W/t, k ⊥ M*t} μ(k) / φ(k)`. -/
private lemma rough_weighted_mu_bound {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hMain1 : ∀ (K X : ℕ), 1 ≤ K → 1 ≤ X →
      |∑ k ∈ Finset.Icc 1 X, if k.Coprime K then (μ k : ℝ) / (Nat.totient k : ℝ) else 0| ≤
        C₀ * (K : ℝ) ^ (1 / 10000 : ℝ) * (X : ℝ) ^ (-(1 / 8 : ℝ)) * (1 + Real.log (X : ℝ)))
    {z M W : ℕ} (hz : 8 ≤ z) (hM : 2 ≤ M) (hW : 16 ≤ W)
    {w : ℕ → ℝ} {W_max : ℝ} (hWmax_nn : 0 ≤ W_max) (hw : ∀ t ∈ Finset.Icc 1 W, |w t| ≤ W_max) :
    let T : ℕ := ⌊(W : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let T_set := (Finset.Icc 1 W).filter (fun t => isSqfSmooth z t ∧ t.Coprime M)
    |∑ t ∈ T_set, (w t / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          (μ k : ℝ) / (Nat.totient k : ℝ)| ≤
      W_max * (2 * C₀ * (loss z) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2 +
        24 * 64 * Real.exp 6 * (loss z) ^ 7 * (1 + Real.log (W : ℝ)) * (T : ℝ) ^ (-(1 / Real.log ↑z))) := by
  intro T T_set
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg hW1
  have hT_pos : 1 ≤ T := Nat.le_floor (Real.one_le_rpow hW1 (by norm_num))
  have hT_le_W : T ≤ W := by
    exact_mod_cast (Nat.floor_le (by positivity) : (T : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ)).trans
      ((Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hsum_inv_phi_head : ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (Nat.totient t : ℝ) ≤
      (loss z) * (1 + Real.log (W : ℝ)) := by
    calc _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T), (loss z) / (t : ℝ) :=
          Finset.sum_le_sum fun t ht =>
            inv_totient_sharp (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
      _ = (loss z) * ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (t : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (loss z) * ∑ t ∈ Finset.Icc 1 W, (1 : ℝ) / (t : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1) (fun _ _ _ => by positivity))
            (Real.exp_pos _).le
      _ ≤ (loss z) * (1 + Real.log (W : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          simpa only [Nat.max_eq_right (by omega : 1 ≤ W)] using sum_Icc_inv_le W
  rw [← Finset.sum_filter_add_sum_filter_not T_set (fun t => t ≤ T)]
  have hhead : |∑ t ∈ T_set.filter (fun t => t ≤ T), (w t / (Nat.totient t : ℝ)) *
      ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
        (μ k : ℝ) / (Nat.totient k : ℝ)| ≤
      W_max * (2 * C₀ * (loss z) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) *
        (1 + Real.log (W : ℝ)) ^ 2) := by
    calc _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T),
          |(w t / (Nat.totient t : ℝ)) *
            ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
              (μ k : ℝ) / (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T),
          ((1 : ℝ) / (Nat.totient t : ℝ)) *
            (W_max * (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)))) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rcases Finset.mem_filter.mp ht with ⟨htT_set, htT⟩
          have htI := (Finset.mem_filter.mp htT_set).1
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp htI).1
          have hWt1 : 1 ≤ W / t := Nat.div_pos (htT.trans hT_le_W) (by omega)
          have hinner := hMain1 (M * t) (W / t) (Nat.mul_pos (by omega) (by omega)) hWt1
          rw [Finset.sum_filter]
          have hlog_le : 1 + Real.log ((W / t : ℕ) : ℝ) ≤ 1 + Real.log (W : ℝ) := by
            have hle : ((W / t : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.div_le_self W t
            linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < W / t)) hle]
          have hinner2 : |∑ k ∈ Finset.Icc 1 (W / t), if k.Coprime (M * t) then (μ k : ℝ) / (Nat.totient k : ℝ) else 0| ≤
              2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) := by
            calc _ ≤ C₀ * (((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) *
                    (1 + Real.log ((W / t : ℕ) : ℝ)) := by convert hinner using 1; ring
              _ ≤ C₀ * (2 * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ))) *
                    (1 + Real.log (W : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (rough_head_factor hW ht1 htT) hC₀.le) hlog_le
                    (by linarith [Real.log_nonneg (by exact_mod_cast hWt1 : (1 : ℝ) ≤ ((W / t : ℕ) : ℝ))])
                    (by positivity)
              _ = _ := by ring
          rw [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient t : ℝ) by positivity)]
          have hwt : |w t| / (Nat.totient t : ℝ) ≤ ((1 : ℝ) / (Nat.totient t : ℝ)) * W_max := by
            rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (hw t htI) (Nat.cast_nonneg _)
          calc (|w t| / (Nat.totient t : ℝ)) * _
              ≤ (((1 : ℝ) / (Nat.totient t : ℝ)) * W_max) *
                  (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ))) :=
                mul_le_mul hwt hinner2 (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = (∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (Nat.totient t : ℝ)) *
            (W_max * (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((loss z) * (1 + Real.log (W : ℝ))) *
            (W_max * (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)))) :=
          mul_le_mul_of_nonneg_right hsum_inv_phi_head (by positivity)
      _ = _ := by ring
  have htail : |∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (w t / (Nat.totient t : ℝ)) *
      ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
        (μ k : ℝ) / (Nat.totient k : ℝ)| ≤
      W_max * (24 * 64 * Real.exp 6 * (loss z) ^ 7 * (1 + Real.log (W : ℝ)) * (T : ℝ) ^ (-(1 / Real.log ↑z))) := by
    calc _ ≤ ∑ t ∈ T_set.filter (fun t => ¬ t ≤ T),
          |(w t / (Nat.totient t : ℝ)) *
            ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
              (μ k : ℝ) / (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ T_set.filter (fun t => ¬ t ≤ T),
          ((1 : ℝ) / (t : ℝ)) * (W_max * (loss z) * (24 * (1 + Real.log (W : ℝ)))) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htT_set := (Finset.mem_filter.mp ht).1
          have htI := (Finset.mem_filter.mp htT_set).1
          have ht_sm := (Finset.mem_filter.mp htT_set).2.1
          have hphi : (1 : ℝ) / (Nat.totient t : ℝ) ≤ (loss z) / (t : ℝ) := inv_totient_sharp (by omega) ht_sm
          have hinner : |∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
              (μ k : ℝ) / (Nat.totient k : ℝ)| ≤ 24 * (1 + Real.log (W : ℝ)) := by
            calc _ ≤ ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
                    |(μ k : ℝ) / (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k ∈ Finset.Icc 1 W, |(μ k : ℝ)| / (Nat.totient k : ℝ) := by
                  refine (Finset.sum_le_sum fun k _ => by
                    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient k : ℝ) by positivity)]).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
                  intro k hk
                  exact Finset.Icc_subset_Icc_right (Nat.div_le_self W t) (Finset.mem_filter.mp hk).1
              _ ≤ 24 * (1 + Real.log (W : ℝ)) := sum_Icc_abs_moebius_div_totient_le (by omega)
          rw [abs_mul, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient t : ℝ) by positivity)]
          have hwt : |w t| / (Nat.totient t : ℝ) ≤ ((1 : ℝ) / (t : ℝ)) * (W_max * (loss z)) := by
            calc |w t| / (Nat.totient t : ℝ) ≤ W_max * ((1 : ℝ) / (Nat.totient t : ℝ)) := by
                  rw [mul_one_div]; exact div_le_div_of_nonneg_right (hw t htI) (Nat.cast_nonneg _)
              _ ≤ W_max * ((loss z) / (t : ℝ)) := mul_le_mul_of_nonneg_left hphi hWmax_nn
              _ = ((1 : ℝ) / (t : ℝ)) * (W_max * (loss z)) := by ring
          calc _ ≤ (((1 : ℝ) / (t : ℝ)) * (W_max * (loss z))) * (24 * (1 + Real.log (W : ℝ))) :=
                mul_le_mul hwt hinner (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ = (∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (1 : ℝ) / (t : ℝ)) *
            (W_max * (loss z) * (24 * (1 + Real.log (W : ℝ)))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ t ∈ (Finset.Ioc T W).filter (fun t => isSqfSmooth z t), (1 : ℝ) / (t : ℝ)) *
            (W_max * (loss z) * (24 * (1 + Real.log (W : ℝ)))) := by
          refine mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by positivity)
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htS, hnt⟩
          rcases Finset.mem_filter.mp htS with ⟨htI, ht_sm, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp htI).2⟩, ht_sm⟩
      _ ≤ (64 * Real.exp 6 * (loss z) ^ 6 * (T : ℝ) ^ (-(1 / Real.log ↑z))) *
            (W_max * (loss z) * (24 * (1 + Real.log (W : ℝ)))) :=
          mul_le_mul_of_nonneg_right (sum_smooth_Ioc_inv_le hz hT_pos) (by positivity)
      _ = _ := by ring
  exact (abs_add_le _ _).trans ((add_le_add hhead htail).trans_eq (by ring))

/-- Under GRH, quantitative `z`-rough bounds for `∑_{d ≤ W, d ⊥ M, z-rough d} μ(d) / φ(d)` and
`∑_{d ≤ W, d ⊥ M, z-rough d} -μ(d) log d / φ(d) - S0 M / E1 z M` for even `M ≥ 2`, `z ≥ 8`, `W ≥ 16`. -/
theorem z_rough_moebius_totient_bounds (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z M W : ℕ), 8 ≤ z → 2 ≤ M → Even M → 16 ≤ W →
      let T : ℕ := ⌊(W : ℝ) ^ (1 / 4 : ℝ)⌋₊
      let Err : ℝ :=
        (loss z) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3 +
        (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z))
      |∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ C * Err ∧
      |(∑ d ∈ (Finset.Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)) - S0 M / E1 z M| ≤
        C * (1 + S0 M) * Err := by
  obtain ⟨C₀, hC₀, hMain⟩ := sum_moebius_div_totient_coprime_bounds hGRH
  let C_tot : ℝ := 10 * C₀ + 5000 * Real.exp 6
  refine ⟨C_tot, by positivity, fun z M W hz hM hMeven hW => ?_⟩
  intro T Err
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
  have hlogW_nn : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg hW1
  have hlogW1 : 1 ≤ 1 + Real.log (W : ℝ) := by linarith
  have hz1 : (1 : ℝ) ≤ (loss z) := one_le_loss z
  have hT_ge2 : 2 ≤ T := by
    refine Nat.le_floor ?_
    have h16 : (2 : ℝ) ^ (4 : ℝ) ≤ (W : ℝ) := by
      have : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      rw [this]; exact_mod_cast hW
    have hpow := Real.rpow_le_rpow (by positivity) h16 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at hpow
    norm_num at hpow
    exact hpow
  have hT_pos : 1 ≤ T := by omega
  have hT_le_W14 : (T : ℝ) ≤ (W : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hT_le_W : T ≤ W := by
    have h1 : (T : ℝ) ≤ (W : ℝ) := hT_le_W14.trans (by
      calc (W : ℝ) ^ (1 / 4 : ℝ) ≤ (W : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num)
        _ = (W : ℝ) := Real.rpow_one _)
    exact_mod_cast h1
  have hT_rpow_nn : 0 ≤ (T : ℝ) ^ (-(1 / Real.log ↑z)) := Real.rpow_nonneg (Nat.cast_nonneg T) _
  have hhead_factor : ∀ t : ℕ, 1 ≤ t → t ≤ T →
      ((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) ≤
        2 * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) := fun t ht1 htT =>
    rough_head_factor hW ht1 htT
  set T_set := (Finset.Icc 1 W).filter (fun t => isSqfSmooth z t ∧ t.Coprime M)
  have hsum_inv_phi_head : ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (Nat.totient t : ℝ) ≤
      (loss z) * (1 + Real.log (W : ℝ)) := by
    calc _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T), (loss z) / (t : ℝ) :=
          Finset.sum_le_sum fun t ht =>
            inv_totient_sharp (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1
      _ = (loss z) * ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (t : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (loss z) * ∑ t ∈ Finset.Icc 1 W, (1 : ℝ) / (t : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1) (fun _ _ _ => by positivity))
            (Real.exp_pos _).le
      _ ≤ (loss z) * (1 + Real.log (W : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          simpa only [Nat.max_eq_right (by omega : 1 ≤ W)] using sum_Icc_inv_le W
  have hweighted_mu : ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
      (∀ t ∈ Finset.Icc 1 W, |w t| ≤ W_max) →
      |∑ t ∈ T_set, (w t / (Nat.totient t : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
            (μ k : ℝ) / (Nat.totient k : ℝ)| ≤
        W_max * (2 * C₀ * (loss z) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2 +
          24 * 64 * Real.exp 6 * (loss z) ^ 7 * (1 + Real.log (W : ℝ)) * (T : ℝ) ^ (-(1 / Real.log ↑z))) :=
    fun w W_max hWmax_nn hw => rough_weighted_mu_bound hC₀ (fun K X hK hX => (hMain K X hK hX).1) hz hM hW hWmax_nn hw
  have hz7_le_z8 : (loss z) ^ 7 ≤ (loss z) ^ 8 := by
    have : (loss z) ^ 7 * 1 ≤ (loss z) ^ 7 * (loss z) := mul_le_mul_of_nonneg_left hz1 (by positivity)
    linarith [show (loss z) ^ 7 * (loss z) = (loss z) ^ 8 by ring]
  have hL_le_L2 : 1 + Real.log (W : ℝ) ≤ (1 + Real.log (W : ℝ)) ^ 2 := by nlinarith
  have hL2_le_L3 : (1 + Real.log (W : ℝ)) ^ 2 ≤ (1 + Real.log (W : ℝ)) ^ 3 := by nlinarith
  have hS0_nn : 0 ≤ S0 M := by
    unfold S0
    refine mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    exact div_nonneg (by linarith) (by linarith)
  constructor
  · -- Part 1: `|∑_{d ≤ W, d ⊥ M, isRoughZ z d} μ(d) / φ(d)| ≤ C_tot * Err`
    rw [rough_moebius_div_totient_eq z M W]
    have h1 := hweighted_mu (fun _ => 1) 1 zero_le_one (fun _ _ => by norm_num)
    rw [one_mul] at h1
    have hA : (loss z) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2 ≤
        (loss z) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_left hL2_le_L3 (by positivity)
    have hB : (loss z) ^ 7 * (1 + Real.log (W : ℝ)) * (T : ℝ) ^ (-(1 / Real.log ↑z)) ≤
        (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz7_le_z8 hL_le_L2 (by positivity) (by positivity)) hT_rpow_nn
    refine h1.trans ?_
    dsimp only [C_tot, Err]
    have h1nn : 0 ≤ (loss z) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3 := by positivity
    have h2nn : 0 ≤ (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by positivity
    have hexp : 0 < Real.exp 6 := Real.exp_pos 6
    nlinarith
  · -- Part 2: `|(-∑_{d ≤ W, d ⊥ M, isRoughZ z d} μ(d) log d / φ(d)) - S0 M / E1 z M| ≤ C_tot * (1 + S0 M) * Err`
    rw [rough_moebius_log_div_totient_eq z M W]
    have hP1 : |∑ t ∈ T_set, (-Real.log (t : ℝ) / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          (μ k : ℝ) / (Nat.totient k : ℝ)| ≤
        2 * C₀ * (loss z) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3 +
        24 * 64 * Real.exp 6 * (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by
      have h1 := hweighted_mu (fun t => -Real.log (t : ℝ)) (1 + Real.log (W : ℝ)) (by linarith) fun t ht => by
        rw [abs_neg, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp ht).1))]
        have htW : (t : ℝ) ≤ (W : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).2
        linarith [Real.log_le_log (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp ht).1; omega)) htW]
      refine h1.trans ?_
      have hB : (loss z) ^ 7 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) ≤
          (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz7_le_z8 (by positivity)) hT_rpow_nn
      have hexp : 0 < Real.exp 6 := Real.exp_pos 6
      nlinarith
    -- Split second sum `P2` at `t ≤ T`
    set P2 := ∑ t ∈ T_set, (1 / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)
    set M_head := ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) * S0 (M * t)
    have hP2_split : P2 =
        (∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
            -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)) +
        (∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (1 / (Nat.totient t : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
            -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not T_set (fun t => t ≤ T) _).symm
    have hP2_head : |(∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
            -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)) - M_head| ≤
        2 * C₀ * (loss z) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3 := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T),
            |(1 / (Nat.totient t : ℝ)) *
              ((∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
                  -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)) - S0 (M * t))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ => by ring))
        _ ≤ ∑ t ∈ T_set.filter (fun t => t ≤ T),
            ((1 : ℝ) / (Nat.totient t : ℝ)) *
              (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rcases Finset.mem_filter.mp ht with ⟨htS, htT⟩
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp htS).1).1
            have hWt1 : 1 ≤ W / t := Nat.div_pos (htT.trans hT_le_W) (by omega)
            have hMt2 : 2 ≤ M * t := by nlinarith
            have hMt_even : Even (M * t) := hMeven.mul_right t
            have hinner := (hMain (M * t) (W / t) (by omega) hWt1).2 hMt2 hMt_even
            rw [Finset.sum_filter, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient t : ℝ))]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hlog_le : (1 + Real.log ((W / t : ℕ) : ℝ)) ^ 2 ≤ (1 + Real.log (W : ℝ)) ^ 2 := by
              have h1 : 1 + Real.log ((W / t : ℕ) : ℝ) ≤ 1 + Real.log (W : ℝ) := by
                have hle : ((W / t : ℕ) : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.div_le_self W t
                linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < W / t)) hle]
              have h0 : 0 ≤ 1 + Real.log ((W / t : ℕ) : ℝ) := by
                linarith [Real.log_nonneg (by exact_mod_cast hWt1 : (1 : ℝ) ≤ ((W / t : ℕ) : ℝ))]
              nlinarith
            calc _ ≤ C₀ * (((M * t : ℕ) : ℝ) ^ (1 / 10000 : ℝ) * ((W / t : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) *
                    (1 + Real.log ((W / t : ℕ) : ℝ)) ^ 2 := by convert hinner using 1; ring
              _ ≤ C₀ * (2 * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ))) *
                    (1 + Real.log (W : ℝ)) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hhead_factor t ht1 htT) hC₀.le) hlog_le (by positivity) (by positivity)
              _ = _ := by ring
        _ = (∑ t ∈ T_set.filter (fun t => t ≤ T), (1 : ℝ) / (Nat.totient t : ℝ)) *
              (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((loss z) * (1 + Real.log (W : ℝ))) *
              (2 * C₀ * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hsum_inv_phi_head (by positivity)
        _ = _ := by ring
    have hP2_tail : |∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (1 / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)| ≤
        24 * 64 * Real.exp 6 * (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by
      calc _ ≤ ∑ t ∈ T_set.filter (fun t => ¬ t ≤ T),
            |(1 / (Nat.totient t : ℝ)) *
              ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
                -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ T_set.filter (fun t => ¬ t ≤ T),
            ((1 : ℝ) / (t : ℝ)) * ((loss z) * (24 * (1 + Real.log (W : ℝ)) ^ 2)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have htS := (Finset.mem_filter.mp ht).1
            have hphi := inv_totient_sharp (by omega) (Finset.mem_filter.mp htS).2.1
            have hinner : |∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
                -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)| ≤ 24 * (1 + Real.log (W : ℝ)) ^ 2 := by
              calc _ ≤ ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
                      |-(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ k ∈ Finset.Icc 1 W, (1 + Real.log (W : ℝ)) * (|(μ k : ℝ)| / (Nat.totient k : ℝ)) := by
                    refine (Finset.sum_le_sum fun k hk => ?_).trans
                      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk =>
                        Finset.Icc_subset_Icc_right (Nat.div_le_self W t) (Finset.mem_filter.mp hk).1)
                        (fun _ _ _ => by positivity))
                    have hkI := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
                    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkI.1
                    have hkW : (k : ℝ) ≤ (W : ℝ) := by exact_mod_cast hkI.2.trans (Nat.div_le_self W t)
                    rw [abs_div, abs_mul, abs_neg, abs_of_nonneg (Real.log_nonneg hk1),
                      abs_of_nonneg (show (0 : ℝ) ≤ (Nat.totient k : ℝ) by positivity), mul_div_assoc]
                    have hlogk : Real.log (k : ℝ) ≤ 1 + Real.log (W : ℝ) := by
                      linarith [Real.log_le_log (by linarith) hkW]
                    calc |(μ k : ℝ)| * (Real.log (k : ℝ) / (Nat.totient k : ℝ))
                        ≤ |(μ k : ℝ)| * ((1 + Real.log (W : ℝ)) / (Nat.totient k : ℝ)) :=
                          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogk (Nat.cast_nonneg _)) (abs_nonneg _)
                      _ = _ := by ring
                _ = (1 + Real.log (W : ℝ)) * ∑ k ∈ Finset.Icc 1 W, |(μ k : ℝ)| / (Nat.totient k : ℝ) :=
                    (Finset.mul_sum _ _ _).symm
                _ ≤ (1 + Real.log (W : ℝ)) * (24 * (1 + Real.log (W : ℝ))) :=
                    mul_le_mul_of_nonneg_left (sum_Icc_abs_moebius_div_totient_le (by omega)) (by linarith)
                _ = 24 * (1 + Real.log (W : ℝ)) ^ 2 := by ring
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Nat.totient t : ℝ))]
            calc _ ≤ ((loss z) / (t : ℝ)) * (24 * (1 + Real.log (W : ℝ)) ^ 2) :=
                  mul_le_mul hphi hinner (abs_nonneg _) (by positivity)
              _ = _ := by ring
        _ = (∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (1 : ℝ) / (t : ℝ)) *
              ((loss z) * (24 * (1 + Real.log (W : ℝ)) ^ 2)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ t ∈ (Finset.Ioc T W).filter (fun t => isSqfSmooth z t), (1 : ℝ) / (t : ℝ)) *
              ((loss z) * (24 * (1 + Real.log (W : ℝ)) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) (by positivity)
            intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htS, hnt⟩
            rcases Finset.mem_filter.mp htS with ⟨htI, ht_sm, _⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, (Finset.mem_Icc.mp htI).2⟩, ht_sm⟩
        _ ≤ (64 * Real.exp 6 * (loss z) ^ 6 * (T : ℝ) ^ (-(1 / Real.log ↑z))) *
              ((loss z) * (24 * (1 + Real.log (W : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_right (sum_smooth_Ioc_inv_le hz hT_pos) (by positivity)
        _ ≤ 24 * 64 * Real.exp 6 * (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by
            have hexp : 0 < Real.exp 6 := Real.exp_pos 6
            have h1 : (loss z) ^ 7 ≤ (loss z) ^ 8 := hz7_le_z8
            have hnn : 0 ≤ 24 * 64 * Real.exp 6 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) := by positivity
            calc _ = (loss z) ^ 7 * (24 * 64 * Real.exp 6 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z))) := by ring
              _ ≤ (loss z) ^ 8 * (24 * 64 * Real.exp 6 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z))) :=
                  mul_le_mul_of_nonneg_right h1 hnn
              _ = _ := by ring
    -- Main-term tail: `|M_head - S0 M / E1 z M| ≤ 64 * exp 6 * S0 M * z^8 * (1 + log W)^2 * T^(-1 / log z)`
    have hM_diff : |M_head - S0 M / E1 z M| ≤
        64 * Real.exp 6 * S0 M * (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z)) :=
      rough_main_term_tail_bound hz hM hMeven hW
    -- Combine `hP1`, `hP2_head`, `hP2_tail`, `hM_diff`
    set P1_val := ∑ t ∈ T_set, (-Real.log (t : ℝ) / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          (μ k : ℝ) / (Nat.totient k : ℝ)
    set P2_h := ∑ t ∈ T_set.filter (fun t => t ≤ T), (1 / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)
    set P2_t := ∑ t ∈ T_set.filter (fun t => ¬ t ≤ T), (1 / (Nat.totient t : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 (W / t)).filter (fun k => k.Coprime (M * t)),
          -(μ k : ℝ) * Real.log (k : ℝ) / (Nat.totient k : ℝ)
    change |P1_val + P2 - S0 M / E1 z M| ≤ C_tot * (1 + S0 M) * Err
    have hrew : P1_val + P2 - S0 M / E1 z M = P1_val + (P2_h - M_head) + P2_t + (M_head - S0 M / E1 z M) := by
      rw [hP2_split]; ring
    rw [hrew]
    have htri : |P1_val + (P2_h - M_head) + P2_t + (M_head - S0 M / E1 z M)| ≤
        |P1_val| + |P2_h - M_head| + |P2_t| + |M_head - S0 M / E1 z M| := by
      have h1 := abs_add_le (P1_val + (P2_h - M_head) + P2_t) (M_head - S0 M / E1 z M)
      have h2 := abs_add_le (P1_val + (P2_h - M_head)) P2_t
      have h3 := abs_add_le P1_val (P2_h - M_head)
      linarith
    set A1 : ℝ := (loss z) * (M : ℝ) ^ (1 / 10000 : ℝ) * (W : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (W : ℝ)) ^ 3
    set A2 : ℝ := (loss z) ^ 8 * (1 + Real.log (W : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log ↑z))
    have h1nn : 0 ≤ A1 := by dsimp only [A1]; positivity
    have h2nn : 0 ≤ A2 := by dsimp only [A2]; positivity
    have hexp : 0 < Real.exp 6 := Real.exp_pos 6
    have hb1 : |P1_val| ≤ 2 * C₀ * A1 + 24 * 64 * Real.exp 6 * A2 := by
      calc |P1_val| ≤ _ := hP1
        _ = 2 * C₀ * A1 + 24 * 64 * Real.exp 6 * A2 := by dsimp only [A1, A2]; ring
    have hb2 : |P2_h - M_head| ≤ 2 * C₀ * A1 := by
      calc |P2_h - M_head| ≤ _ := hP2_head
        _ = 2 * C₀ * A1 := by dsimp only [A1]; ring
    have hb3 : |P2_t| ≤ 24 * 64 * Real.exp 6 * A2 := by
      calc |P2_t| ≤ _ := hP2_tail
        _ = 24 * 64 * Real.exp 6 * A2 := by dsimp only [A2]; ring
    have hb4 : |M_head - S0 M / E1 z M| ≤ 64 * Real.exp 6 * S0 M * A2 := by
      calc |M_head - S0 M / E1 z M| ≤ _ := hM_diff
        _ = 64 * Real.exp 6 * S0 M * A2 := by dsimp only [A2]; ring
    have hsum_le : |P1_val| + |P2_h - M_head| + |P2_t| + |M_head - S0 M / E1 z M| ≤
        (4 * C₀) * A1 + (48 * 64 * Real.exp 6 + 64 * Real.exp 6 * S0 M) * A2 := by
      linarith only [hb1, hb2, hb3, hb4]
    refine htri.trans (hsum_le.trans ?_)
    have hE_eq : Err = A1 + A2 := rfl
    rw [hE_eq]
    dsimp only [C_tot]
    have h1 : 4 * C₀ * A1 ≤ (10 * C₀ + 5000 * Real.exp 6) * (1 + S0 M) * A1 := by
      refine mul_le_mul_of_nonneg_right ?_ h1nn
      nlinarith only [hC₀, hS0_nn, hexp]
    have h2 : (48 * 64 * Real.exp 6 + 64 * Real.exp 6 * S0 M) * A2 ≤
        (10 * C₀ + 5000 * Real.exp 6) * (1 + S0 M) * A2 := by
      refine mul_le_mul_of_nonneg_right ?_ h2nn
      nlinarith only [hC₀, hS0_nn, hexp]
    linarith only [h1, h2]
end
end GoldbachPreparation.RoughMobius84

namespace GoldbachPreparation.RoughMobiusScale
open Filter

theorem exp_absorbs_log_powers (A k θ b : ℝ) (hA : 0 < A) (hk : 0 ≤ k)
    (hθ : 0 < θ) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, L^k * Real.exp (-(b*L^θ)) ≤ L^(-A) := by
  have tiny := (isLittleO_log_rpow_atTop hθ).bound
    (show 0 < b/(A+k) by positivity)
  filter_upwards [tiny, eventually_ge_atTop (2:ℝ)] with L h hL
  have lp : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg hlog,abs_of_pos (Real.rpow_pos_of_pos lp _)] at h
  have h' : (A+k)*Real.log L ≤ b*L^θ := by
    have hh : Real.log L ≤ b*L^θ/(A+k) := by convert h using 1; ring
    linarith [(le_div_iff₀ (by positivity : 0 < A+k)).mp hh]
  rw [Real.rpow_def_of_pos lp k,Real.rpow_def_of_pos lp (-A),← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The Rankin exponent retains a power of log N at the cutoff L^ζ, for every
ζ<1. The floor defining T=floor W^(1/4) is included. -/
theorem rankin_exponent {L ζ : ℝ} {W z : ℕ} (hL : 1 ≤ L)
    (hz : 8 ≤ z) (hzw : Real.log z ≤ L^ζ) (hW : 0 < W)
    (hWy : (3/100:ℝ)*L ≤ Real.log W) (hWbig : 2 ≤ (W:ℝ)^(1/8:ℝ)) :
    let T := ⌊(W:ℝ)^(1/4:ℝ)⌋₊
    (T:ℝ)^(-(1/Real.log (z:ℝ))) ≤ Real.exp (-(3/800*L^(1-ζ))) := by
  intro T
  have wp : (0:ℝ) < W := by exact_mod_cast hW
  have zp : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have lp : 0 < L := by linarith
  have ht : (W:ℝ)^(1/8:ℝ) ≤ T := by
    have hh := Nat.lt_floor_add_one ((W:ℝ)^(1/4:ℝ))
    change (W:ℝ)^(1/4:ℝ) < (T:ℝ)+1 at hh
    have sqr : ((W:ℝ)^(1/8:ℝ))^2 = (W:ℝ)^(1/4:ℝ) := by
      rw [← Real.rpow_two,← Real.rpow_mul wp.le]; norm_num
    nlinarith [sq_nonneg ((W:ℝ)^(1/8:ℝ) - 2)]
  have tp := (Real.rpow_pos_of_pos wp (1/8:ℝ)).trans_le ht
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos wp (1/8:ℝ)) ht
  rw [Real.log_rpow wp] at hlog
  have heq : L^(1-ζ) * L^ζ = L := by rw [← Real.rpow_add lp]; simp
  have hpos : 0 < L^ζ := Real.rpow_pos_of_pos lp _
  have hkey : 3/800*L^(1-ζ) ≤ Real.log (T:ℝ) / Real.log (z:ℝ) := by
    apply (le_div_iff₀ zp).mpr
    calc _ ≤ (3/800*L^(1-ζ))*L^ζ := by gcongr
         _ = (3/800:ℝ)*L := by rw [mul_assoc,heq]
         _ ≤ _ := by linarith
  rw [Real.rpow_def_of_pos tp]
  apply Real.exp_le_exp.mpr
  simp only [div_eq_mul_inv, one_mul] at hkey ⊢
  linarith

/-- Input y ∈ [N^(.03),N] and M ≤ N² allow M=N and M=Np₁ whenever p₁≤y.
All polynomial factors in the local prime mass are included. -/
theorem eventually_error (A ζ : ℝ) (hA : 0 < A) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (M W z : ℕ) (G : ℝ), 0 < M → 0 < W → 8 ≤ z →
      3/100*L ≤ Real.log W → Real.log W ≤ L → Real.log M ≤ 2*L →
      Real.log z ≤ L^ζ → 0 ≤ G → G ≤ L^7 →
      let T := ⌊(W:ℝ)^(1/4:ℝ)⌋₊
      G*(M:ℝ)^(1/10000:ℝ)*(W:ℝ)^(-(1/12:ℝ))*(1+Real.log W)^3 +
        G^8*(1+Real.log W)^2*(T:ℝ)^(-(1/Real.log z)) ≤ 12*L^(-A) := by
  filter_upwards [exp_absorbs_log_powers A 10 1 (1/1000) hA (by norm_num) (by norm_num) (by norm_num),
    exp_absorbs_log_powers A 58 (1-ζ) (3/800) hA (by norm_num) (by linarith) (by norm_num),
    eventually_ge_atTop (1000:ℝ)] with L h1 h2 hL M W z G hM hW hz hWy hy hMup hzw hG hGup T
  have wp : (0:ℝ) < W := by exact_mod_cast hW
  have mp : (0:ℝ) < M := by exact_mod_cast hM
  have lp : 0 < L := by linarith
  have lw := Real.log_nonneg (by exact_mod_cast hW : (1:ℝ) ≤ W)
  have hWbig : 2 ≤ (W:ℝ)^(1/8:ℝ) := by
    rw [Real.rpow_def_of_pos wp]
    linarith [Real.add_one_le_exp (Real.log (W:ℝ)*(1/8))]
  have ht := rankin_exponent (by linarith : 1 ≤ L) hz hzw hW hWy hWbig
  change (T:ℝ)^(-(1/Real.log (z:ℝ))) ≤ _ at ht
  have product : (M:ℝ)^(1/10000:ℝ)*(W:ℝ)^(-(1/12:ℝ)) ≤ Real.exp (-(1/1000*L)) := by
    rw [Real.rpow_def_of_pos mp,Real.rpow_def_of_pos wp,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlog : 1+Real.log W ≤ 2*L := by linarith
  rw [Real.rpow_one] at h1
  have e1 : L^10 * Real.exp (-(1/1000*L)) ≤ L^(-A) := by convert h1 using 1; norm_cast
  have e2 : L^58 * Real.exp (-(3/800*L^(1-ζ))) ≤ L^(-A) := by convert h2 using 1; norm_cast
  have first : G*(M:ℝ)^(1/10000:ℝ)*(W:ℝ)^(-(1/12:ℝ))*(1+Real.log W)^3 ≤ 8*L^(-A) := by
    rw [mul_assoc G]
    calc _ ≤ L^7 * Real.exp (-(1/1000*L)) * (2*L)^3 := by gcongr
         _ = 8*(L^10 * Real.exp (-(1/1000*L))) := by ring
         _ ≤ _ := by gcongr
  have second : G^8*(1+Real.log W)^2*(T:ℝ)^(-(1/Real.log z)) ≤ 4*L^(-A) := by
    calc _ ≤ (L^7)^8 * (2*L)^2 * Real.exp (-(3/800*L^(1-ζ))) := by gcongr
         _ = 4 * (L^58 * Real.exp (-(3/800*L^(1-ζ)))) := by ring
         _ ≤ _ := by gcongr
  linarith

end GoldbachPreparation.RoughMobiusScale

namespace GoldbachPreparation.RoughMobius84
open Finset Filter ArithmeticFunction
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalMuPhiRough
open KcOmegaTargetModmV2.PrincipalRoughBounds
open scoped BigOperators Classical ArithmeticFunction.Moebius

lemma singular_upper {M X : ℕ} (hM : 0 < M) (h : M ≤ X) : S0 M ≤ 2*C2*loss X := by
  unfold S0
  apply mul_le_mul_of_nonneg_left _ (by positivity [C2_pos])
  apply prime_product_bound
  · intro p hp
    have hd := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors hd, (Nat.le_of_dvd hM (Nat.dvd_of_mem_primeFactors hd)).trans h⟩
  · intro p hp
    have pbig : 2 < p := (Finset.mem_filter.mp hp).2
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast pbig
    have den : (0:ℝ) < p-2 := by linarith
    have pos : (0:ℝ) < p := by linarith
    refine ⟨div_nonneg (by linarith) den.le,?_⟩
    rw [div_le_iff₀ den]
    field_simp
    nlinarith

/-- Multiplying Lemma 8.4's derivative constant by the local sieve density
of a marked multiplier gives precisely its Hardy--Littlewood singular series. -/
theorem marked_main_term {N a z : ℕ} (hN : 2 ≤ N) (he : Even N) (ha : 1 ≤ a)
    (hcop : a.Coprime N) (hsmall : ∀ p ∈ a.primeFactors, p ≤ z) :
    E1 z (N*a) * (S0 N / E1 z N) = S0 (N*a) := by
  classical
  have hev : Even (N*a) := he.mul_right a
  have sub : a.primeFactors ⊆ P1 z N := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pp.pos,hsmall p hp⟩,
      pp,hcop.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩
  have diff : P1 z (N*a) = P1 z N \ a.primeFactors := by
    ext p
    simp only [P1,Finset.mem_sdiff,Finset.mem_filter, Nat.coprime_mul_iff_right,Nat.mem_primeFactors]
    constructor
    · rintro ⟨hr,pp,hn,hpa⟩
      exact ⟨⟨hr,pp,hn⟩,fun h => (pp.coprime_iff_not_dvd.mp hpa) h.2.1⟩
    · rintro ⟨⟨hr,pp,hn⟩,h⟩
      exact ⟨hr,pp,hn,pp.coprime_iff_not_dvd.mpr (fun d => h ⟨pp,d,by omega⟩)⟩
  have fac : (∏ p ∈ a.primeFactors, (1+1/((p:ℝ)-2))) =
        ∏ p ∈ a.primeFactors, ((p:ℝ)-1)/((p:ℝ)-2) := by
    apply Finset.prod_congr rfl
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have pn := (Finset.mem_filter.mp (sub hp)).2.2
    have neq : p ≠ 2 := fun eq => (pp.coprime_iff_not_dvd.mp pn) (eq ▸ even_iff_two_dvd.mp he)
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (lt_of_le_of_ne pp.two_le neq.symm)
    field_simp [show (p:ℝ)-2 ≠ 0 by linarith]; ring
  have inv : (E1 z N)⁻¹ = (E1 z (N*a))⁻¹ *
      ∏ p ∈ a.primeFactors, ((p:ℝ)-1)/((p:ℝ)-2) := by
    rw [E1_inv_eq_prod he,E1_inv_eq_prod hev,diff,← fac,Finset.prod_sdiff sub]
  rw [S0_mul_coprime hN he ha hcop,div_eq_mul_inv,inv]
  have nz := (E1_pos (z := z) hev).ne'
  field_simp

/-- Uniform form of Lemma 8.4 at the shorter cutoff of Lemma 16.9(ii).
M may be N, or N times a prime p₁≤y. The second choice implements the
additional coprimality constraint appearing in the unweighted estimate. -/
theorem lemma84 (ζ A : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N:ℝ)
      let z := ⌊Real.exp (L^ζ)⌋₊
      ∀ M W : ℕ, 2 ≤ M → Even M → M ≤ N^2 → (N:ℝ)^(3/100:ℝ) ≤ W → W ≤ N →
        let D := (Icc 1 W).filter (fun d => d.Coprime M ∧ isRoughZ z d)
        |∑ d ∈ D, (μ d:ℝ) / (d.totient:ℝ)| ≤ C*L^(-A) ∧
        |(∑ d ∈ D, -(μ d:ℝ)*Real.log d / (d.totient:ℝ)) - S0 M / E1 z M| ≤ C*L^(-A) := by
  obtain ⟨C,hC,annual⟩ := GoldbachPreparation.RoughMobius84.z_rough_moebius_totient_bounds ChowlaMajorArcRM.cm_q7f
  obtain ⟨B,hB,hg⟩ := loss_log_bound
  let K : ℝ := 1 + 2*C2*B*64
  have cpos := C2_pos
  have hK : 1 ≤ K := by dsimp [K]; linarith [mul_pos cpos hB]
  refine ⟨12*C*K,by positivity,?_⟩
  have tL := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tz := (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hζ)).comp tL
  have tw := (tendsto_rpow_atTop (by norm_num : 0 < (3/100:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (8:ℕ), tL.eventually_ge_atTop (max 2 B),
    tz.eventually_ge_atTop 8, tw.eventually_ge_atTop 16, tL.eventually
      (GoldbachPreparation.RoughMobiusScale.eventually_error (A+6) ζ (by linarith) hζ hζ1)]
    with N hN hL h8 h16 he
  dsimp only
  intro M W hM hEven hMN hWy hWN
  let n : ℝ := N
  let L := Real.log (N:ℝ)
  let z := ⌊Real.exp (L^ζ)⌋₊
  have hz : 8 ≤ z := Nat.le_floor (show 8 ≤ Real.exp (L^ζ) from h8)
  have w16 : 16 ≤ W := by exact_mod_cast (show (16:ℝ) ≤ W from (show 16 ≤ n^(3/100:ℝ) from h16).trans hWy)
  have l2 : 2 ≤ L := (le_max_left ..).trans hL
  have lp : 0 < L := by linarith
  have npos : 0 < n := by dsimp [n]; exact_mod_cast (by omega : 0 < N)
  have wp : (0:ℝ) < W := by exact_mod_cast (by omega : 0 < W)
  have mp : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hzpos : (0:ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hzu : Real.log z ≤ L^ζ := by
    exact (Real.log_le_log hzpos (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have lz : Real.log z ≤ L := hzu.trans (Real.rpow_le_self_of_one_le (by linarith) hζ1.le)
  have lgz := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z) : (1:ℝ) ≤ z)
  have gup : loss z ≤ L^7 := calc
    _ ≤ B*(Real.log z)^6 := hg z hz
    _ ≤ L*L^6 := mul_le_mul ((le_max_right ..).trans hL) (pow_le_pow_left₀ lgz lz 6) (by positivity) lp.le
    _ = _ := by ring
  have wlo := Real.log_le_log (Real.rpow_pos_of_pos npos (3/100:ℝ)) hWy
  rw [Real.log_rpow npos] at wlo
  have whi := Real.log_le_log wp (show (W:ℝ) ≤ n by dsimp [n]; exact_mod_cast hWN)
  have mhi := Real.log_le_log mp (show (M:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast hMN)
  rw [Real.log_pow] at mhi
  have hErr := he M W z (loss z) (by omega) (by omega) hz wlo whi mhi hzu (Real.exp_pos _).le gup
  have hEst := annual z M W hz hM hEven w16
  dsimp only at hErr hEst
  have hSix : 1 ≤ L^6 := one_le_pow₀ (by linarith) 
  have sup : 1+S0 M ≤ K*L^6 := by
    have ns : 8 ≤ N^2 := by nlinarith
    have hprod := (singular_upper (by omega : 0 < M) hMN).trans (mul_le_mul_of_nonneg_left
      (hg (N^2) ns) (by positivity : 0 ≤ 2*C2))
    rw [Nat.cast_pow,Real.log_pow] at hprod
    change S0 M ≤ 2*C2*(B*((2:ℝ)*L)^6) at hprod
    dsimp [K]; nlinarith
  have powEq : L^6 * L^(-(A+6)) = L^(-A) := by
    rw [← Real.rpow_natCast,← Real.rpow_add lp]; congr 1; norm_num
  have negA : 0 ≤ L^(-(A+6)) := by positivity
  have s0 : 0 ≤ S0 M := by
    unfold S0
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg (fun p hp => by
      have h3 : (3:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith))
  constructor
  · apply hEst.1.trans
    calc _ ≤ C*(12*L^(-(A+6))) := mul_le_mul_of_nonneg_left hErr hC.le
         _ ≤ 12*C*K*(L^6*L^(-(A+6))) := by
           nlinarith [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hK hSix) (mul_nonneg hC.le negA)]
         _ = _ := by rw [powEq]
  · apply hEst.2.trans
    calc _ ≤ C*(1+S0 M)*(12*L^(-(A+6))) := mul_le_mul_of_nonneg_left hErr (by positivity)
         _ ≤ C*(K*L^6)*(12*L^(-(A+6))) := by gcongr
         _ = 12*C*K*(L^6*L^(-(A+6))) := by ring
         _ = _ := by rw [powEq]

/-- The same unweighted estimate holds uniformly for every additional excluded
prime. If p₁>W the filter is unchanged, including for arbitrarily large p₁. -/
theorem lemma84_extra_prime (ζ A : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N:ℝ)
      let z := ⌊Real.exp (L^ζ)⌋₊
      ∀ W p : ℕ, Even N → p.Prime → (N:ℝ)^(3/100:ℝ) ≤ W → W ≤ N →
        |∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime N ∧ d.Coprime p ∧ isRoughZ z d),
          (μ d:ℝ) / (d.totient:ℝ)| ≤ C*L^(-A) := by
  obtain ⟨C,hC,est⟩ := lemma84 ζ A hζ hζ1 hA
  refine ⟨C,hC,?_⟩
  filter_upwards [est,eventually_ge_atTop (2:ℕ)] with N hb hN
  dsimp only at hb ⊢
  intro W p he hp hWy hWN
  by_cases small : p ≤ W
  · have bound := (hb (N*p) W (by nlinarith [hp.two_le]) (he.mul_right p)
      (by rw [sq]; exact Nat.mul_le_mul_left N (small.trans hWN)) hWy hWN).1
    simpa only [Nat.coprime_mul_iff_right,and_assoc] using bound
  · have bound := (hb N W hN he (by nlinarith) hWy hWN).1
    convert bound using 3
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · tauto
    · rintro ⟨hd,hn,hr⟩
      have cop : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun dvd =>
        small ((Nat.le_of_dvd hd.1 dvd).trans hd.2))
      exact ⟨hd,hn,cop.symm,hr⟩

end GoldbachPreparation.RoughMobius84
