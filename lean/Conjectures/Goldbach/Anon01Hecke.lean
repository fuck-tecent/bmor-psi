import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
open Function Filter ModularForm SlashInvariantForm
open UpperHalfPlane hiding I
open scoped MatrixGroups Real Topology Manifold
noncomputable section
namespace DeltaProof
abbrev D := ModularForm.discriminant
variable {p : ℕ} [Fact p.Prime]
lemma pp (p : ℕ) [Fact p.Prime] : 0 < p := (Fact.out : p.Prime).pos
def up (p : ℕ) [Fact p.Prime] (z : ℍ) : ℍ :=
  ⟨p * (z : ℂ), by simp [Complex.mul_im]; exact mul_pos (by exact_mod_cast pp p) z.im_pos⟩
def dn (j : ZMod p) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + j.val) / p, by
    have hp : (0:ℝ) < p := by exact_mod_cast pp p
    rw [← Complex.ofReal_natCast p, Complex.div_ofReal_im]
    simpa [-ZMod.natCast_val] using div_pos z.im_pos hp⟩
def H (p : ℕ) [Fact p.Prime] (z : ℍ) : ℂ :=
  (p : ℂ)^12 * D (up p z) + ∑ j : ZMod p, D (dn j z)

lemma transD (a b c d : ℤ) (h : a*d-b*c=1) (z w : ℍ)
    (hw : (w : ℂ) = (a*(z : ℂ)+b)/(c*(z : ℂ)+d)) :
    D w = (c*(z : ℂ)+d)^12 * D z := by
  let g : SL(2,ℤ) := ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two] using h⟩
  have hwg : w = g • z := by
    apply UpperHalfPlane.ext
    rw [hw, ModularGroup.sl_moeb, coe_smul_of_det_pos (by simp)]
    simp [num, denom, g]
    rfl
  rw [hwg]
  have hg := (slash_action_eq'_iff 12 D g z).mp
    (congrFun (slash_action_generators_SL2Z discriminant_S_invariant discriminant_T_invariant g) z)
  simpa [g] using hg

lemma Dplus {z w : ℍ} (n : ℤ) (h : (w : ℂ) = (z : ℂ) + n) : D w = D z := by
  simpa using transD 1 n 0 1 (by ring) z w (by simpa using h)
lemma DS (z : ℍ) : D (ModularGroup.S • z) = (z:ℂ)^12 * D z := by
  simpa [ModularGroup.S] using
    (slash_action_eq'_iff 12 D ModularGroup.S z).mp (congrFun discriminant_S_invariant z)

lemma Tinv (p : ℕ) [Fact p.Prime] : (H p ∣[(12:ℤ)] ModularGroup.T) = H p := by
  funext z
  apply (slash_action_eq'_iff ..).mpr
  simp only [show ModularGroup.T 1 0 = 0 from rfl, show ModularGroup.T 1 1 = 1 from rfl,
    Int.cast_zero, Int.cast_one, zero_mul, zero_add, one_zpow, one_mul, H]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply congrArg ((p:ℂ)^12 * ·)
    apply Dplus p
    rw [modular_T_smul]
    simp [up]
    ring
  · refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun j ↦ ?_
    simp only [Equiv.coe_addRight]
    have hd : (p:ℤ) ∣ (1 + (j.val:ℤ) - (j+1).val) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [add_comm]
    obtain ⟨b,hb⟩ := hd
    apply Dplus b
    have hb' : (1:ℂ) + j.val - (j+1).val = p * (b:ℂ) := by exact_mod_cast hb
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (pp p).ne'
    rw [modular_T_smul]
    simp [dn, -ZMod.natCast_val]
    field_simp
    linear_combination hb'

lemma Snz (j : ZMod p) (hj : j ≠ 0) (z : ℍ) :
    D (dn j (ModularGroup.S • z)) = (z:ℂ)^12 * D (dn (-j⁻¹) z) := by
  let k := -j⁻¹
  have hd : (p:ℤ) ∣ -(j.val:ℤ)*k.val - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [k, hj]
  obtain ⟨b,hb⟩ := hd
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (pp p).ne'
  have hc : (p:ℂ)*(dn k z : ℂ) + ((( -(k.val:ℤ)) : ℤ) : ℂ) = z := by
    simp [dn, mul_div_cancel₀ _ hp]
  have hb' : -(j.val:ℂ)*k.val - 1 = p * (b:ℂ) := by exact_mod_cast hb
  convert transD j.val b p (- (k.val:ℤ)) (by nlinarith) (dn k z) (dn j (ModularGroup.S • z)) ?_ using 2
  · rw [Int.cast_natCast p, hc]
  · rw [Int.cast_natCast p, hc]
    rw [modular_S_smul]
    simp only [dn, Int.cast_natCast]
    field_simp [z.ne_zero]
    linear_combination hb'

lemma Sinv (p : ℕ) [Fact p.Prime] : (H p ∣[(12:ℤ)] ModularGroup.S) = H p := by
  funext z
  apply (slash_action_eq'_iff ..).mpr
  simp only [show ModularGroup.S 1 0 = 1 from rfl, show ModularGroup.S 1 1 = 0 from rfl,
    Int.cast_zero, Int.cast_one, one_mul, add_zero, zpow_ofNat, H]
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (pp p).ne'
  have h1 : up p (ModularGroup.S • z) = ModularGroup.S • dn (0 : ZMod p) z := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul, modular_S_smul]
    simp [up, dn, div_eq_mul_inv]
  have h2 : dn (0 : ZMod p) (ModularGroup.S • z) = ModularGroup.S • up p z := by
    apply UpperHalfPlane.ext
    rw [modular_S_smul, modular_S_smul]
    simp [up, dn, div_eq_mul_inv, mul_comm]
  let s := Finset.univ.erase (0 : ZMod p)
  have hsum : (∑ j ∈ s, D (dn j (ModularGroup.S • z))) =
      (z:ℂ)^12 * ∑ j ∈ s, D (dn j z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun j => -j⁻¹) (fun j => -j⁻¹) ?_ ?_ ?_ ?_ ?_
    · simp [s]
    · simp [s]
    · simp
    · simp
    · exact fun j hj => Snz j (Finset.mem_erase.mp hj).1 z
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:ZMod p)),
    ← Finset.add_sum_erase _ (fun j => D (dn j z)) (Finset.mem_univ (0:ZMod p)),
    hsum, h1, h2, DS, DS]
  simp only [dn, up, ZMod.val_zero, Nat.cast_zero, add_zero, div_pow, mul_pow]
  field_simp
  ring

lemma Hzero (p : ℕ) [Fact p.Prime] : IsZeroAtImInfty (H p) := by
  have hp : (0:ℝ) < p := by exact_mod_cast pp p
  have hi : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hu : Tendsto (up p) atImInfty atImInfty := by
    apply tendsto_comap_iff.mpr
    simpa [comp_def, up, Complex.mul_im] using hi.const_mul_atTop hp
  have hv (j : ZMod p) : Tendsto (dn j) atImInfty atImInfty := by
    apply tendsto_comap_iff.mpr
    have he : UpperHalfPlane.im ∘ dn j = fun z : ℍ => z.im / p := by
      funext z
      change (((z : ℂ) + j.val) / p).im = _
      rw [← Complex.ofReal_natCast p, Complex.div_ofReal_im]
      simp [-ZMod.natCast_val]
    rw [he]
    simp_rw [div_eq_mul_inv]
    exact hi.atTop_mul_const (inv_pos.mpr hp)
  have hd : Tendsto D atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have hs := tendsto_finsetSum (f := fun j z => D (dn j z)) (a := fun _ => 0)
    Finset.univ (fun (j : ZMod p) _ => hd.comp (hv j))
  unfold H
  simpa! [comp_def, H, IsZeroAtImInfty, ZeroAtFilter] using
    ((hd.comp hu).const_mul ((p:ℂ)^12)).add hs

lemma Hholo (p : ℕ) [Fact p.Prime] : MDiff (H p) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hm : ∀ z : ℍ, 0 < (f z).im) :
      DifferentiableOn ℂ (fun z => eta (f z)^24) {z : ℂ | 0 < z.im} :=
    fun z hz => (((differentiableAt_eta_of_mem_upperHalfPlaneSet (hm ⟨z,hz⟩)).comp
      z (hf z)).pow 24).differentiableWithinAt
  have hu := h (fun z => p * z) (by fun_prop) (fun z => (up p z).2)
  have hv (j : ZMod p) := h (fun z => (z + j.val)/p) (by fun_prop) (fun z => (dn j z).2)
  refine (((differentiableOn_const (c := (p:ℂ)^12)).mul hu).add (DifferentiableOn.fun_sum
    (u := Finset.univ) (fun j _ => hv j))).congr ?_
  intro z hz
  simp [H, D, ModularForm.discriminant, dn, up, ofComplex_apply_of_im_pos hz]

def form (p : ℕ) [Fact p.Prime] : CuspForm 𝒮ℒ 12 where
  toFun := H p
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z (Sinv p) (Tinv p) A
  holo' := Hholo p
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (Sinv p) (Tinv p)]
    exact Hzero p

def t (n : ℕ) := (qExpansion 1 D).coeff n

lemma tsumD (z : ℍ) : HasSum (fun n => t n * Periodic.qParam 1 z ^ n) (D z) :=
  ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL z

def dil (r n : ℕ) : ℂ := if r ∣ n then t (n/r) else 0

lemma dil_series {r : ℕ} (hr : 0 < r) (q : ℂ) (z : ℍ)
    (hq : Periodic.qParam 1 z = q ^ r) :
    HasSum (fun n => dil r n * q^n) (D z) := by
  have hi : Injective (fun n : ℕ => r*n) := fun a b hab => Nat.eq_of_mul_eq_mul_left hr hab
  apply (hi.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, dil, ite_true, dvd_mul_right,
      Nat.mul_div_cancel_left _ hr, pow_mul, hq] using tsumD z
  · intro n hn
    have h : ¬ r ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    simp [dil, h]

def root (j : ZMod p) := Periodic.qParam 1 ((j.val:ℂ)/p)

lemma qup (p : ℕ) [Fact p.Prime] (z : ℍ) :
    Periodic.qParam 1 (up p z) = Periodic.qParam 1 z ^ p := by
  simp only [up, Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma qdn (j : ZMod p) (z : ℍ) :
    Periodic.qParam 1 (dn j (up p z)) = root j * Periodic.qParam 1 z := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (pp p).ne'
  simp only [root, up, dn, Periodic.qParam, ← Complex.exp_add]
  congr 1
  field_simp
  ring

lemma rootp (j : ZMod p) : root j ^ p = 1 := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (pp p).ne'
  simp only [root, Periodic.qParam, ← Complex.exp_nat_mul]
  convert Complex.exp_int_mul_two_pi_mul_I (j.val:ℤ) using 2
  push_cast
  field_simp

def seq (p : ℕ) [Fact p.Prime] (c : ℂ) (n : ℕ) :=
  (p:ℂ)^12 * dil (p*p) n + (∑ j : ZMod p, t n * root j ^ n) - c * dil p n

lemma fullsum (c : ℂ) (hc : ∀ z, H p z = c * D z) (z : ℍ) :
      HasSum (fun m => (seq p c m + t m) • Periodic.qParam 1 z ^ m) (D z) := by
    let q := Periodic.qParam 1 z
    have h1 := dil_series (pp p) q (up p z) (qup p z)
    have h2 := dil_series (mul_pos (pp p) (pp p)) q (up p (up p z))
      (by rw [qup, qup, pow_mul])
    have h3 (j : ZMod p) : HasSum (fun m => t m * root j ^ m * q ^ m)
        (D (dn j (up p z))) := by
      simpa only [qdn, mul_pow, mul_assoc, q] using tsumD (dn j (up p z))
    have ht := ((((h2.mul_left ((p:ℂ)^12)).add (hasSum_sum (s := Finset.univ)
        (f := fun (j : ZMod p) m => t m * root j ^ m * q ^ m)
        (a := fun j => D (dn j (up p z)))
        (fun j _ => h3 j))).sub (h1.mul_left c)).add (tsumD z))
    have he := hc (up p z)
    unfold H at he
    rw [he, sub_self, zero_add] at ht
    simpa only [seq, smul_eq_mul, add_mul, sub_mul, Finset.sum_mul, mul_assoc, q] using ht

lemma uniqD (u : ℕ → ℂ)
    (hu : ∀ z : ℍ, HasSum (fun m => u m • Periodic.qParam 1 z ^ m) (D z))
    (n : ℕ) : u n = t n := by
  unfold D at hu
  unfold t D
  rw [← CuspForm.coe_discriminant] at hu ⊢
  exact ModularFormClass.qExpansion_coeff_unique (f := CuspForm.discriminant)
    (c := u) one_pos one_mem_strictPeriods_SL hu n

lemma coeffeq (c : ℂ) (hc : ∀ z, H p z = c * D z) (n : ℕ) : seq p c n = 0 := by
  have hh := uniqD (fun m => seq p c m + t m) (fullsum c hc) n
  exact add_right_cancel (hh.trans (zero_add _).symm)

lemma relation (c : ℂ) (hc : ∀ z, H p z = c * D z) (m : ℕ) :
    (p:ℂ)^12 * dil p m + p * t (p*m) = c * t m := by
  have h := coeffeq c hc (p*m)
  have he : dil (p*p) (p*m) = dil p m := by
    simp only [dil, Nat.mul_dvd_mul_iff_left (pp p), ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (pp p)]
  have hf : dil p (p*m) = t m := by simp [dil, Nat.mul_div_cancel_left _ (pp p)]
  unfold seq at h
  rw [he,hf] at h
  simpa [pow_mul, rootp, ZMod.card] using sub_eq_zero.mp h

lemma mult (m n : ℕ) (hm : 0 < m) (h : m.Coprime n) : t (m*n) = t m * t n := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h1 : m = 1
    · rw [h1, one_mul, show t 1 = 1 from discriminant_qExpansion_coeff_one, one_mul]
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd h1
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨c,hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (form p)
    have hh (z : ℍ) : H p z = c * D z :=
      DFunLike.congr_fun hc.symm z
    have hk : 0 < k := Nat.pos_of_mul_pos_left hm
    have hlt : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
    have hkn := Nat.Coprime.of_dvd_left (dvd_mul_left k p) h
    have hpn := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (dvd_mul_right p k) h)
    have hd : dil p (k*n) = dil p k * t n := by
      by_cases hd : p ∣ k
      · have hr := ih (k/p) (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)
          (Nat.div_pos (Nat.le_of_dvd hk hd) hp.pos)
          (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hd) hkn)
        simp only [dil, hd, dvd_mul_of_dvd_left hd n, ite_true,
          Nat.mul_div_right_comm hd, hr]
      · simp [dil, hp.dvd_mul, hd, hpn]
    have h2 := relation c hh (k*n)
    rw [hd, ih k hlt hk hkn] at h2
    rw [mul_assoc]
    apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linear_combination h2 - t n * relation c hh k

open Polynomial

def poly (N : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.Icc 1 N, (1 - X^j)^24

def P (N : ℕ) := (X * poly N).map (Int.castRingHom ℂ)

lemma coeff_stable (n N : ℕ) (hn : n ≤ N) :
    (poly N).coeff n = (poly n).coeff n := by
  induction N, hn using Nat.le_induction with
  | base => rfl
  | succ N hn ih =>
    rw [show poly (N+1) = poly N * (1 - X^(N+1))^24 from
      Finset.prod_Icc_succ_top (by omega) _]
    suffices ∀ r : ℕ, (poly N * (1-X^(N+1))^r).coeff n = (poly N).coeff n by
      rw [this, ih]
    intro r
    induction r with
    | zero => simp
    | succ r hr =>
      rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow',
        if_neg (by omega), sub_zero, hr]

lemma peval (N : ℕ) (q : ℂ) : (P N).eval q =
    q * (∏ j ∈ Finset.range N, (1 - q^(j+1)))^24 := by
  unfold P poly
  rw [← Finset.prod_pow]
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N+1) by ext; simp, Finset.prod_Ico_eq_prod_range]
  simp [Polynomial.map_prod, Polynomial.eval_prod, add_comm]

def disk := Metric.ball (0 : ℂ) 1

lemma locally (f : ℂ → ℂ) :
    TendstoLocallyUniformlyOn (fun _ : ℕ => f) f atTop disk :=
  fun _ hu _ _ => ⟨Set.univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

def prodF (N : ℕ) (q : ℂ) := ∏ j ∈ Finset.range N, (1 - q^(j+1))
def prodInf (q : ℂ) := ∏' j : ℕ, (1 - q^(j+1))

lemma localPow (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N q => prodF N q ^ k) (fun q => prodInf q ^ k) atTop disk := by
  have h : TendstoLocallyUniformlyOn prodF prodInf atTop disk :=
    multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hc : ContinuousOn prodInf disk := differentiableOn_tprod_one_sub_pow.continuousOn
  induction k with
  | zero => simpa using locally (fun _ => 1)
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul₀ h (hc.pow k) hc

lemma localF :
    TendstoLocallyUniformlyOn (fun N q => q * prodF N q ^ 24)
      (fun q => q * prodInf q ^ 24) atTop disk := by
  have hc : ContinuousOn prodInf disk := differentiableOn_tprod_one_sub_pow.continuousOn
  exact (locally id).mul₀ (localPow 24) continuousOn_id (hc.pow 24)

lemma prodEqPow (q : ℂ) (hq : q ∈ disk) (k : ℕ) :
    q * prodInf q ^ k = q * ∏' j : ℕ, (1 - q^(j+1)) ^ k := by
  have hq' : ‖q‖ < 1 := by simpa [disk] using hq
  unfold prodInf
  rw [(multipliable_one_sub_pow hq').tprod_pow]

lemma prodEq (q : ℂ) (hq : q ∈ disk) : q * prodInf q ^ 24 = cuspFunction 1 D q := by
  unfold D
  rw [prodEqPow q hq]
  exact (discriminant_cuspFunction_eqOn hq).symm

lemma localP :
    TendstoLocallyUniformlyOn (fun N q => (P N).eval q) (cuspFunction 1 D) atTop disk := by
  refine (localF.congr_right (fun q hq => prodEq q hq)).congr ?_
  exact fun N q _ => (peval N q).symm

lemma localDer (m : ℕ) :
    TendstoLocallyUniformlyOn (fun N => iteratedDeriv m (fun q => (P N).eval q))
      (iteratedDeriv m (cuspFunction 1 D)) atTop disk := by
  have hdiff (N k : ℕ) :
      DifferentiableOn ℂ (iteratedDeriv k (fun q => (P N).eval q)) disk := by
    induction k with
    | zero => simpa using (P N).differentiable.differentiableOn (s := disk)
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv Metric.isOpen_ball
  induction m with
  | zero => simpa using localP
  | succ m ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Eventually.of_forall fun N => hdiff N m) Metric.isOpen_ball

lemma derEval (p : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun q => p.eval q) 0 = (n.factorial:ℂ) * p.coeff n := by
  have he (k : ℕ) : iteratedDeriv k (fun q => p.eval q) =
      fun x => (derivative^[k] p).eval x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, iterate_succ_apply']
      funext x
      exact Polynomial.deriv _
  rw [he]
  dsimp only
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul]

lemma tpoly (n : ℕ) (hn : 0 < n) : t n = ((poly n).coeff (n-1) : ℂ) := by
  have ht := (localDer n).tendsto_at (show (0 : ℂ) ∈ disk from Metric.mem_ball_self one_pos)
  have ht' : Tendsto (fun N => iteratedDeriv n (fun q => (P N).eval q) 0) atTop
      (𝓝 ((n.factorial:ℂ) * ((poly n).coeff (n-1) : ℂ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [derEval, P, coeff_map]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [coeff_X_mul, Nat.succ_sub_one, coeff_stable m N (by omega), coeff_stable m (m+1) (by omega)]
    rfl
  rw [t, qExpansion_coeff, tendsto_nhds_unique ht ht', inv_mul_cancel_left₀]
  exact_mod_cast Nat.factorial_ne_zero n

lemma raw (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) :
    (poly (m*n)).coeff (m*n-1) = (poly m).coeff (m-1) * (poly n).coeff (n-1) := by
  have h := mult m n hm hc
  rw [tpoly m hm, tpoly n hn, tpoly (m*n) (mul_pos hm hn)] at h
  exact_mod_cast h

end DeltaProof
end

theorem Conjectures.Goldbach.Anon01Hecke : (by
  classical
  exact
    let τ := fun n : ℕ => (∏ j ∈ Finset.Icc 1 n, (1 - (Polynomial.X : Polynomial ℤ)^j)^24).coeff (n-1)
    let a := fun n : ℕ => (τ n : ℝ) / (n : ℝ) ^ (11/2 : ℝ)
    ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → a (m*n) = a m * a n) := by
  dsimp only
  intro m n hm hn hc
  change ((DeltaProof.poly (m*n)).coeff (m*n-1) : ℝ) / ((m*n:ℕ):ℝ) ^ (11/2:ℝ) =
    ((DeltaProof.poly m).coeff (m-1) : ℝ) / (m:ℝ) ^ (11/2:ℝ) *
    (((DeltaProof.poly n).coeff (n-1) : ℝ) / (n:ℝ) ^ (11/2:ℝ))
  rw [DeltaProof.raw m n hm hn hc, Int.cast_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_mul_div_comm]
