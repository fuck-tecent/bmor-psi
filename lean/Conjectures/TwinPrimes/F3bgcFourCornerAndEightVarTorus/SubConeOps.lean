import Mathlib
import Conjectures.Goldbach.TgfqtShort.ToricWeight

/-
Subadditive cone Dwork operators, Frobenius trace formula, and face projection.
Generalizes the shift/eta/theta/Frobenius/trace/face steps of TgfqtShort from
additive linear degrees to subadditive positively homogeneous weights, reusing
WeightedC0, Grid, Model, lift_tower, and char_orthogonal from TgfqtShort.
-/

noncomputable section

namespace F3bgcFourCorner

open Finset Dwork Filter Module
open scoped Classical Topology BigOperators
open TgfqtShortProof.Toric TgfqtShortProof.HilbertStep

section SubConeDef

structure SubCone (I S : Type) [Fintype I] where
  cone : AddSubmonoid (I → ℤ)
  w : cone → ℕ
  w_zero : w 0 = 0
  w_add : ∀ x y, w (x + y) ≤ w x + w y
  w_nsmul : ∀ (n : ℕ) (x : cone), w (n • x) = n * w x
  w_eq_zero : ∀ x, w x = 0 → x = 0
  ray : S → I → ℤ
  ray_mem : ∀ e, ray e ∈ cone
  w_ray : ∀ e, w ⟨ray e, ray_mem e⟩ = 1
  sublevel : ∀ n, Finite {m : cone // w m ≤ n}
  sat : ∀ {x : I → ℤ} {n : ℕ}, 0 < n → n • x ∈ cone → x ∈ cone

namespace SubCone

variable {I S : Type} [Fintype I] (C : SubCone I S)

def point (e : S) : C.cone := ⟨C.ray e, C.ray_mem e⟩

lemma w_point (e : S) : C.w (C.point e) = 1 := C.w_ray e

def coord (i : I) : C.cone →+ ℤ where
  toFun m := m.val i
  map_zero' := rfl
  map_add' _ _ := rfl

lemma mul_inj {n : ℕ} (hn : 0 < n) : Function.Injective (fun x : C.cone => n • x) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hi : n • (x.val i) = n • (y.val i) := congrFun (congrArg Subtype.val h) i
  rw [nsmul_eq_mul, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by positivity) hi

lemma div_add {n : ℕ} (hn : 0 < n) {x y z : C.cone} (h : n • x + y = n • z) :
    ∃ u : C.cone, n • u = y := by
  have e : n • (z.val - x.val) = y.val := by
    rw [smul_sub, sub_eq_iff_eq_add, add_comm]
    exact congrArg Subtype.val h.symm
  have hh : n • (z.val - x.val) ∈ C.cone := e.symm ▸ y.property
  exact ⟨⟨z.val - x.val, C.sat hn hh⟩, Subtype.ext e⟩

lemma cofinal : Tendsto C.w cofinite atTop := by
  refine tendsto_atTop.2 fun n => ?_
  have h : Set.Finite {m : C.cone | C.w m ≤ n} := Set.finite_coe_iff.mp (C.sublevel n)
  filter_upwards [h.compl_mem_cofinite] with m hm
  exact (not_le.mp hm).le

lemma tile_finite (n : ℕ) : Finite (tile C.w n) := by
  have := C.sublevel n
  exact Finite.of_injective (fun m : tile C.w n => (⟨m.val, m.property.le⟩ : {m : C.cone // C.w m ≤ n}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {m : C.cone // C.w m ≤ n} => x.val) h))

end SubCone

end SubConeDef

section SubOps

variable {p : ℕ} [Fact p.Prime] {I S : Type} [Fintype I]

namespace SubCone

variable (C : SubCone I S)

abbrev SMoves (p : ℕ) [Fact p.Prime] (R : PosReal) :=
  CW p R C.w →L[ℂ_[p]] CW p R C.w

lemma mainR_gt (p : ℕ) [Fact p.Prime] : 1 < (mainR p).val :=
  (auxR_gt p).trans (radii_lt p)

def sShift (p : ℕ) [Fact p.Prime] (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) :
    C.SMoves p R :=
  WeightedC0.mkCLM (fun m => pt _ (a + m)) (R.val ^ C.w a) (pow_nonneg R.property.le _)
    (fun m => by
      rw [pt_norm]
      simp only [weights, PosReal.pow_val, ← pow_add]
      exact pow_le_pow_right₀ hR (C.w_add a m))

lemma sShift_pt (R : PosReal) (hR : 1 ≤ R.val) (a m : C.cone) :
    C.sShift p R hR a (pt _ m) = pt _ (a + m) := by
  unfold sShift; apply mk_points

lemma sShift_norm (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) :
    ‖C.sShift p R hR a‖ ≤ R.val ^ C.w a := by
  unfold sShift; apply WeightedC0.norm_mkCLM_le

lemma sShift_add (R : PosReal) (hR : 1 ≤ R.val) (a b : C.cone) :
    C.sShift p R hR (a + b) = C.sShift p R hR a * C.sShift p R hR b := by
  apply eq_points; intro i
  change _ = C.sShift p R hR a (C.sShift p R hR b _)
  rw [sShift_pt, sShift_pt, sShift_pt, add_assoc]

lemma sShift_zero (R : PosReal) (hR : 1 ≤ R.val) :
    C.sShift p R hR 0 = 1 := by
  apply eq_points; intro i
  rw [sShift_pt, zero_add, one_apply_eq_self]

lemma sShift_comm (R : PosReal) (hR : 1 ≤ R.val) (a b : C.cone) :
    Commute (C.sShift p R hR a) (C.sShift p R hR b) := by
  change _ * _ = _ * _
  rw [← sShift_add, ← sShift_add, add_comm]

lemma sShift_pow (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) (n : ℕ) :
    C.sShift p R hR (n • a) = C.sShift p R hR a ^ n := by
  induction n with
  | zero => rw [zero_smul, sShift_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, sShift_add, ih, pow_succ]

def sEuler (p : ℕ) [Fact p.Prime] (R : PosReal) (f : C.cone →+ ℤ) : C.SMoves p R :=
  WeightedC0.diagCLM (fun m => (f m : ℂ_[p])) 1 zero_le_one
    (fun _ => norm_intCast_padicComplex_le_one _)

lemma sEuler_norm (R : PosReal) (f : C.cone →+ ℤ) : ‖C.sEuler p R f‖ ≤ 1 := by
  unfold sEuler; apply WeightedC0.norm_diagCLM_le

lemma sEuler_pt (R : PosReal) (f : C.cone →+ ℤ) (m : C.cone) :
    C.sEuler p R f (pt _ m) = (f m : ℂ_[p]) • pt _ m := by
  apply WeightedC0.ext; intro j
  rw [WeightedC0.smul_apply]
  change (f j : ℂ_[p]) * pt _ m j = _
  rw [pt_apply]
  split
  · next h => rw [h]
  · rw [mul_zero, mul_zero]

lemma sEuler_comm (R : PosReal) (f g : C.cone →+ ℤ) :
    C.sEuler p R f * C.sEuler p R g = C.sEuler p R g * C.sEuler p R f := by
  apply eq_points; intro j
  change C.sEuler p R f (C.sEuler p R g _) = C.sEuler p R g (C.sEuler p R f _)
  rw [sEuler_pt, sEuler_pt, map_smul, map_smul, sEuler_pt, sEuler_pt, smul_comm]

lemma sEuler_shift (R : PosReal) (hR : 1 ≤ R.val) (f : C.cone →+ ℤ) (a : C.cone) :
    C.sEuler p R f * C.sShift p R hR a =
      C.sShift p R hR a * C.sEuler p R f + (f a : ℂ_[p]) • C.sShift p R hR a := by
  apply eq_points; intro j
  change C.sEuler p R f (C.sShift p R hR a _) =
    C.sShift p R hR a (C.sEuler p R f _) + (f a : ℂ_[p]) • C.sShift p R hR a _
  rw [sShift_pt, sEuler_pt, sEuler_pt, map_smul, sShift_pt, map_add, Int.cast_add, add_smul, add_comm]

def sTerm (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) (c : padicValSubring p) (n : ℕ) :
    C.SMoves p R :=
  ((c : ℂ_[p]) ^ n) • C.sShift p R hR (n • a)

lemma sTerm_norm (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) (c : padicValSubring p)
    (ha : C.w a = 1) (n : ℕ) : ‖C.sTerm R hR a c n‖ ≤ R.val ^ n := by
  rw [sTerm, norm_smul, norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) c.property)).trans ?_
  simpa [C.w_nsmul, ha] using C.sShift_norm R hR (n • a)

lemma sTerm_mul (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) (c : padicValSubring p) (i j : ℕ) :
    C.sTerm R hR a c i * C.sTerm R hR a c j = C.sTerm R hR a c (i + j) := by
  rw [sTerm, sTerm, sTerm, smul_mul_assoc, mul_smul_comm, smul_smul, pow_add, add_smul, sShift_add]

lemma sTerm_comm (R : PosReal) (hR : 1 ≤ R.val) (a b : C.cone) (c l : padicValSubring p) (s n : ℕ) :
    Commute (C.sTerm R hR a c s) (C.sTerm R hR b l n) :=
  ((C.sShift_comm R hR _ _).smul_left _).smul_right _

lemma sEuler_term (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) (c : padicValSubring p)
    (f : C.cone →+ ℤ) (n : ℕ) :
    C.sEuler p R f * C.sTerm R hR a c n - C.sTerm R hR a c n * C.sEuler p R f =
      ((n : ℂ_[p]) * f a) • C.sTerm R hR a c n := by
  rw [sTerm, mul_smul_comm, smul_mul_assoc, ← smul_sub, sEuler_shift, add_sub_cancel_left,
    map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, smul_comm]

def sEtaTerm (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) (c : padicValSubring p) (m : ℕ) :
    C.SMoves p R :=
  dworkEtaCoeff p m • C.sTerm R hR a c (p ^ m)

def sEta (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) (c : padicValSubring p) : C.SMoves p R :=
  ∑' m : ℕ, C.sEtaTerm R hR a c m

lemma sEta_norm (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) (c : padicValSubring p)
    (ha : C.w a = 1) (hr : R.val ≤ (mainR p).val) (m : ℕ) :
    ‖C.sEtaTerm R hR a c m‖ ≤ ‖dworkEtaCoeff p m‖ * (p : ℝ) ^ (dworkB p * (p ^ m : ℝ)) := by
  rw [sEtaTerm, norm_smul]
  refine mul_le_mul_of_nonneg_left ((C.sTerm_norm R hR a c ha _).trans ?_) (norm_nonneg _)
  refine (pow_le_pow_left₀ R.property.le hr _).trans_eq ?_
  change ((p : ℝ) ^ dworkB p) ^ (p ^ m : ℕ) = _
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_pow]

lemma sEta_summable (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) (c : padicValSubring p)
    (ha : C.w a = 1) (hr : R.val ≤ (mainR p).val) : Summable (C.sEtaTerm R hR a c) := by
  have hp := prime_gt_one p
  have hp0 := zero_lt_one.trans hp
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
  let t := (p : ℝ) ^ (-(3 : ℝ) / 4)
  have ht : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)
  have ht0 : 0 ≤ t := (Real.rpow_pos_of_pos hp0 _).le
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht).const_mul (p : ℝ)
  rw [mul_zero] at hg
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hg
  refine ((C.sEta_norm R hR a c ha hr n).trans (norm_dworkEtaCoeff_mul_rpow_le n)).trans ?_
  have hn : (n : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  unfold t
  rw [← Real.rpow_mul_natCast hp0.le]
  conv_rhs => lhs; rw [← Real.rpow_one (p : ℝ)]
  rw [← Real.rpow_add hp0]
  exact Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)

lemma sEta_remainder (a : C.cone) (c : padicValSubring p) (ha : C.w a = 1) :
    ‖C.sEta (mainR p) (mainR_gt p).le a c -
      dworkGamma p • ((c : ℂ_[p]) • C.sShift p (mainR p) (mainR_gt p).le a)‖ ≤ 1 := by
  have h0 : C.sEtaTerm (mainR p) (mainR_gt p).le a c 0 =
      dworkGamma p • ((c : ℂ_[p]) • C.sShift p (mainR p) (mainR_gt p).le a) := by
    rw [sEtaTerm, sTerm, dworkEtaCoeff_zero, pow_zero, pow_one, one_smul]
  rw [← h0, sEta, (C.sEta_summable _ _ _ _ ha le_rfl).tsum_eq_zero_add, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun i => ?_
  exact ((C.sEta_norm _ _ a c ha le_rfl (i + 1)).trans
    (norm_dworkEtaCoeff_tail (Nat.succ_pos i))).trans
    (Real.rpow_lt_one_of_one_lt_of_neg (prime_gt_one _) (by norm_num)).le

lemma sEta_comm (R : PosReal) (hR : 1 ≤ R.val) (a b : C.cone) (c l : padicValSubring p) :
    Commute (C.sEta R hR a c) (C.sEta R hR b l) := by
  unfold sEta
  exact Commute.tsum_left _ fun i => Commute.tsum_right _ fun j =>
    ((C.sTerm_comm R hR _ _ _ _ _ _).smul_left _).smul_right _

def sDiff (R : PosReal) (f : C.cone →+ ℤ) (T : C.SMoves p R) :=
  C.sEuler p R f * T - T * C.sEuler p R f

lemma sDiff_smul (R : PosReal) (f : C.cone →+ ℤ) (s : ℂ_[p]) (T : C.SMoves p R) :
    C.sDiff R f (s • T) = s • C.sDiff R f T := by
  rw [sDiff, mul_smul_comm, smul_mul_assoc, ← smul_sub, sDiff]

lemma sDiff_sum {J : Type} [Fintype J] (R : PosReal) (f : C.cone →+ ℤ) (T : J → C.SMoves p R) :
    C.sDiff R f (∑ j, T j) = ∑ j, C.sDiff R f (T j) := by
  simp only [sDiff, mul_sum, sum_mul, sum_sub_distrib]

lemma sDiff_tsum {J : Type} (R : PosReal) (f : C.cone →+ ℤ) {T : J → C.SMoves p R} (h : Summable T) :
    C.sDiff R f (∑' j, T j) = ∑' j, C.sDiff R f (T j) := by
  simp only [sDiff]
  rw [(h.mul_left _).tsum_sub (h.mul_right _), h.tsum_mul_left, h.tsum_mul_right]

lemma sCross_diff (R : PosReal) (hR : 1 ≤ R.val) (a : C.cone) (c : padicValSubring p)
    (f g : C.cone →+ ℤ) (ha : C.w a = 1) (hr : R.val ≤ (mainR p).val) :
    C.sDiff R f ((g a : ℂ_[p]) • C.sEta R hR a c) =
      C.sDiff R g ((f a : ℂ_[p]) • C.sEta R hR a c) := by
  have hs := C.sEta_summable R hR a c ha hr
  rw [sEta, ← hs.tsum_const_smul, ← hs.tsum_const_smul,
    C.sDiff_tsum R f (hs.const_smul _), C.sDiff_tsum R g (hs.const_smul _)]
  refine tsum_congr fun m => ?_
  simp only [sDiff_smul, sEtaTerm]
  unfold sDiff
  rw [sEuler_term, sEuler_term]
  simp only [smul_smul]
  congr 1; ring

def sLeadShift (p : ℕ) [Fact p.Prime] (a : C.cone) : C.SMoves p (mainR p) :=
  WeightedC0.mkCLM
    (fun m => if C.w (a + m) = C.w a + C.w m then pt _ (a + m) else 0)
    ((mainR p).val ^ C.w a) (pow_nonneg (mainR p).property.le _)
    (fun m => by
      split_ifs with h
      · rw [pt_norm]; simp [weights, h, pow_add]
      · rw [norm_zero]
        exact mul_nonneg (pow_nonneg (mainR p).property.le _) (weights (mainR p) C.w m).property.le)

lemma sLeadShift_pt (a m : C.cone) :
    C.sLeadShift p a (pt _ m) = if C.w (a + m) = C.w a + C.w m then pt _ (a + m) else 0 := by
  unfold sLeadShift; apply mk_points

lemma sLeadShift_norm (a : C.cone) :
    ‖C.sLeadShift p a‖ ≤ (mainR p).val ^ C.w a := by
  unfold sLeadShift; apply WeightedC0.norm_mkCLM_le

lemma sLeadShift_comm (a b : C.cone) :
    Commute (C.sLeadShift p a) (C.sLeadShift p b) := by
  apply eq_points; intro m
  change C.sLeadShift p a (C.sLeadShift p b (pt _ m)) =
    C.sLeadShift p b (C.sLeadShift p a (pt _ m))
  rw [sLeadShift_pt, sLeadShift_pt]
  have h1 : (if C.w (b + m) = C.w b + C.w m then C.sLeadShift p a (pt _ (b + m)) else 0) =
      if C.w (a + b + m) = C.w a + C.w b + C.w m then pt _ (a + b + m) else 0 := by
    split_ifs with hbm habm
    · rw [sLeadShift_pt, ← add_assoc, if_pos (by omega)]
    · rw [sLeadShift_pt, ← add_assoc, if_neg (by omega)]
    · exfalso; apply hbm
      have hle1 := C.w_add a (b + m)
      have hle2 := C.w_add b m
      rw [← add_assoc] at hle1; omega
    · rfl
  have h2 : (if C.w (a + m) = C.w a + C.w m then C.sLeadShift p b (pt _ (a + m)) else 0) =
      if C.w (b + a + m) = C.w b + C.w a + C.w m then pt _ (b + a + m) else 0 := by
    split_ifs with ham hbam
    · rw [sLeadShift_pt, ← add_assoc, if_pos (by omega)]
    · rw [sLeadShift_pt, ← add_assoc, if_neg (by omega)]
    · exfalso; apply ham
      have hle1 := C.w_add b (a + m)
      have hle2 := C.w_add a m
      rw [← add_assoc] at hle1; omega
    · rfl
  have hL : C.sLeadShift p a (if C.w (b + m) = C.w b + C.w m then pt _ (b + m) else 0) =
      if C.w (b + m) = C.w b + C.w m then C.sLeadShift p a (pt _ (b + m)) else 0 := by
    split_ifs <;> simp
  have hR : C.sLeadShift p b (if C.w (a + m) = C.w a + C.w m then pt _ (a + m) else 0) =
      if C.w (a + m) = C.w a + C.w m then C.sLeadShift p b (pt _ (a + m)) else 0 := by
    split_ifs <;> simp
  rw [hL, hR, h1, h2, add_comm a b, Nat.add_comm (C.w a) (C.w b)]

lemma sShift_sub_lead_norm (a : C.cone) (ha : C.w a = 1) :
    ‖C.sShift p (mainR p) (mainR_gt p).le a - C.sLeadShift p a‖ ≤ 1 := by
  apply bound_on_pt _ zero_le_one
  intro m
  rw [ContinuousLinearMap.sub_apply, sShift_pt, sLeadShift_pt, one_mul]
  split_ifs with h
  · rw [sub_self, norm_zero]; exact (weights (mainR p) C.w m).property.le
  · rw [sub_zero, pt_norm]
    have hle : C.w (a + m) ≤ C.w m := by
      have := C.w_add a m
      omega
    exact pow_le_pow_right₀ (mainR_gt p).le hle

variable [Fintype S]

def sRawLead (c : S → padicValSubring p) (f : C.cone →+ ℤ) : C.SMoves p (mainR p) :=
  ∑ e, ((f (C.point e) : ℂ_[p]) * (c e : ℂ_[p])) • C.sShift p (mainR p) (mainR_gt p).le (C.point e)

def sLeading (c : S → padicValSubring p) (f : C.cone →+ ℤ) : C.SMoves p (mainR p) :=
  ∑ e, ((f (C.point e) : ℂ_[p]) * (c e : ℂ_[p])) • C.sLeadShift p (C.point e)

def sCorrector (R : PosReal) (hR : 1 ≤ R.val) (c : S → padicValSubring p) (f : C.cone →+ ℤ) :
    C.SMoves p R :=
  ∑ e, (f (C.point e) : ℂ_[p]) • C.sEta R hR (C.point e) (c e)

def sTwisted (R : PosReal) (hR : 1 ≤ R.val) (c : S → padicValSubring p) (f : C.cone →+ ℤ) :
    C.SMoves p R :=
  C.sEuler p R f + C.sCorrector R hR c f

def sConnection (R : PosReal) (hR : 1 ≤ R.val) (c : S → padicValSubring p) (f : C.cone →+ ℤ) :
    C.SMoves p R :=
  (dworkGamma p)⁻¹ • C.sTwisted R hR c f

lemma sLeading_comm (c : S → padicValSubring p) (f g : C.cone →+ ℤ) :
    Commute (C.sLeading c f) (C.sLeading c g) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    ((C.sLeadShift_comm _ _).smul_left _).smul_right _

lemma sCorrector_comm (R : PosReal) (hR : 1 ≤ R.val) (c : S → padicValSubring p)
    (f g : C.cone →+ ℤ) :
    Commute (C.sCorrector R hR c f) (C.sCorrector R hR c g) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    ((C.sEta_comm R hR _ _ _ _).smul_left _).smul_right _

lemma sConnection_comm (R : PosReal) (hR : 1 ≤ R.val) (hr : R.val ≤ (mainR p).val)
    (c : S → padicValSubring p) (f g : C.cone →+ ℤ) :
    Commute (C.sConnection R hR c f) (C.sConnection R hR c g) := by
  suffices h : Commute (C.sTwisted R hR c f) (C.sTwisted R hR c g) from (h.smul_left _).smul_right _
  have h : C.sDiff R f (C.sCorrector R hR c g) = C.sDiff R g (C.sCorrector R hR c f) := by
    rw [sCorrector, sCorrector, sDiff_sum, sDiff_sum]
    exact sum_congr rfl fun e _ => C.sCross_diff R hR _ _ _ _ (C.w_point e) hr
  unfold sDiff at h
  change _ * _ = _ * _
  rw [sTwisted, sTwisted, add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, sEuler_comm,
    (C.sCorrector_comm R hR c f g).eq]
  rw [sub_eq_sub_iff_add_eq_add] at h
  linear_combination (norm := abel) h

def D (c : S → padicValSubring p) : Action p I (mainR p) C.w where
  act i := C.sConnection (mainR p) (mainR_gt p).le c (C.coord i)
  comm _ _ := C.sConnection_comm (mainR p) (mainR_gt p).le le_rfl c _ _

def L (c : S → padicValSubring p) : Action p I (mainR p) C.w where
  act i := C.sLeading c (C.coord i)
  comm _ _ := C.sLeading_comm c _ _

lemma L_limited (c : S → padicValSubring p) : Limited (C.L c) := by
  intro i
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mainR p).property.le fun e _ => ?_
  rw [norm_smul, norm_mul]
  have h := C.sLeadShift_norm (p := p) (C.point e)
  rw [C.w_point, pow_one] at h
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_padicComplex_le_one _)).trans (c e).property)).trans h

lemma rawLead_sub_lead (c : S → padicValSubring p) (f : C.cone →+ ℤ) :
    ‖C.sRawLead c f - C.sLeading c f‖ ≤ 1 := by
  rw [sRawLead, sLeading, ← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun e _ => ?_
  rw [← smul_sub, norm_smul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_padicComplex_le_one _)).trans (c e).property)).trans ?_
  exact C.sShift_sub_lead_norm (C.point e) (C.w_point e)

lemma conn_sub_rawLead (c : S → padicValSubring p) (f : C.cone →+ ℤ) :
    ‖C.sConnection (mainR p) (mainR_gt p).le c f - C.sRawLead c f‖ ≤ ‖dworkGamma p‖⁻¹ := by
  have hcorr : ‖C.sCorrector (mainR p) (mainR_gt p).le c f - dworkGamma p • C.sRawLead c f‖ ≤ 1 := by
    rw [sCorrector, sRawLead, Finset.smul_sum, ← sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun e _ => ?_
    rw [← smul_smul, smul_comm (dworkGamma p), ← smul_sub, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_padicComplex_le_one _)).trans
      (C.sEta_remainder (p := p) (C.point e) (c e) (C.w_point e))
  have h : C.sConnection (mainR p) (mainR_gt p).le c f - C.sRawLead c f = (dworkGamma p)⁻¹ •
      (C.sEuler p (mainR p) f +
        (C.sCorrector (mainR p) (mainR_gt p).le c f - dworkGamma p • C.sRawLead c f)) := by
    rw [← add_sub_assoc, smul_sub, inv_smul_smul₀ (gamma_ne p)]
    rfl
  rw [h, norm_smul, norm_inv]
  refine mul_le_of_le_one_right (by positivity) ?_
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (C.sEuler_norm _ _) hcorr)

lemma D_distance (c : S → padicValSubring p) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∀ i,
      ‖(C.D c).act i - (C.L c).act i‖ ≤ t * (mainR p).val := by
  have hr := (mainR p).property
  have hgamma_lt : ‖dworkGamma p‖ < 1 :=
    (le_mul_of_one_le_right (norm_nonneg _) (auxR_gt p).le).trans_lt (gamma_aux p)
  have hone_le : (1 : ℝ) ≤ ‖dworkGamma p‖⁻¹ := (one_le_inv₀ (gamma_pos p)).mpr hgamma_lt.le
  refine ⟨‖dworkGamma p‖⁻¹ / (mainR p).val, by positivity, ?_, fun i => ?_⟩
  · rw [div_lt_iff₀ hr, one_mul, inv_lt_iff_one_lt_mul₀ (gamma_pos p), mul_comm]
    exact gamma_main p
  · rw [div_mul_cancel₀ _ hr.ne']
    have hsplit : (C.D c).act i - (C.L c).act i =
        (C.sConnection (mainR p) (mainR_gt p).le c (C.coord i) - C.sRawLead c (C.coord i)) +
        (C.sRawLead c (C.coord i) - C.sLeading c (C.coord i)) := by
      change C.sConnection _ _ _ _ - C.sLeading _ _ = _; abel
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (C.conn_sub_rawLead c _) ((C.rawLead_sub_lead c _).trans hone_le))

lemma D_limited (c : S → padicValSubring p) : Limited (C.D c) := by
  obtain ⟨t, _, ht, h⟩ := C.D_distance c
  intro i
  have he : (C.D c).act i = ((C.D c).act i - (C.L c).act i) + (C.L c).act i :=
    (sub_add_cancel _ _).symm
  rw [he]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((h i).trans (mul_le_of_le_one_left (mainR p).property.le ht.le)) (C.L_limited c i))

end SubCone

end SubOps

section SubFrob

variable {p : ℕ} [Fact p.Prime] {I S : Type} [Fintype I]

namespace SubCone

variable (C : SubCone I S)

def sThTerm (a : C.cone) (c : padicValSubring p) (k : ℕ) : C.SMoves p (auxR p) :=
  thCoeff p k • C.sTerm (auxR p) (auxR_gt p).le a c k

def sGaTerm (a : C.cone) (c : padicValSubring p) (k : ℕ) : C.SMoves p (auxR p) :=
  gaCoeff p k • C.sTerm (auxR p) (auxR_gt p).le a c k

def sTheta (a : C.cone) (c : padicValSubring p) : C.SMoves p (auxR p) :=
  ∑' k, C.sThTerm a c k

def sDelta (a : C.cone) (c : padicValSubring p) : C.SMoves p (auxR p) :=
  ∑' k, C.sGaTerm a c k

lemma sWeighted_series (a : C.cone) (c : padicValSubring p) (ha : C.w a = 1)
    (u : ℕ → ℂ_[p]) (hu : ∀ k, ‖u k‖ ≤ ‖dworkGamma p‖ ^ k) :
    Summable fun k => ‖u k • C.sTerm (auxR p) (auxR_gt p).le a c k‖ := by
  have hs := summable_geometric_of_lt_one (mul_nonneg (norm_nonneg _) (auxR p).property.le)
    (gamma_aux p)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
  rw [norm_smul, mul_pow]
  exact mul_le_mul (hu k) (C.sTerm_norm _ _ a c ha k) (norm_nonneg _) (by positivity)

lemma sTh_series (a : C.cone) (c : padicValSubring p) (ha : C.w a = 1) :
    Summable fun k => ‖C.sThTerm a c k‖ := C.sWeighted_series a c ha _ th_norm

lemma sGa_series (a : C.cone) (c : padicValSubring p) (ha : C.w a = 1) :
    Summable fun k => ‖C.sGaTerm a c k‖ := C.sWeighted_series a c ha _ ga_norm

lemma sDiff_th (a : C.cone) (c : padicValSubring p) (f : C.cone →+ ℤ) (ha : C.w a = 1) :
    C.sDiff (auxR p) f (C.sTheta a c) = (f a : ℂ_[p]) • (C.sDelta a c * C.sTheta a c) := by
  have hg := C.sGa_series a c ha
  have ht := C.sTh_series a c ha
  rw [sTheta, sDelta, C.sDiff_tsum _ _ ht.of_norm, ← smul_mul_assoc,
    ← hg.of_norm.tsum_const_smul,
    (hg.of_norm.const_smul _).tsum_mul_tsum_eq_tsum_sum_antidiagonal ht.of_norm
      ((hg.mul_norm ht).of_norm.const_smul _ |>.congr (fun i => (smul_mul_assoc _ _ _).symm))]
  refine tsum_congr fun k => ?_
  rw [sThTerm, sDiff_smul, sDiff, sEuler_term]
  simp only [smul_mul_assoc, ← Finset.smul_sum]
  simp only [sGaTerm, sThTerm, smul_mul_assoc, mul_smul_comm, sTerm_mul, smul_smul,
    mul_comm (thCoeff p _) (gaCoeff p _)]
  have e : ∀ x ∈ antidiagonal k, (gaCoeff p x.1 * thCoeff p x.2) •
      C.sTerm (auxR p) (auxR_gt p).le a c (x.1 + x.2) =
      (gaCoeff p x.1 * thCoeff p x.2) • C.sTerm (auxR p) (auxR_gt p).le a c k :=
    fun x hx => by rw [mem_antidiagonal.mp hx]
  rw [sum_congr rfl e, ← sum_smul, ← th_cast, smul_smul]
  congr 1; ring

lemma sDelta_reindex (a : C.cone) (c : padicValSubring p) :
    C.sDelta a c = ∑' k : ℕ, dworkGamma p ^ (p ^ k) • C.sTerm (auxR p) (auxR_gt p).le a c (p ^ k) := by
  have hi : Function.Injective (fun k : ℕ => p ^ k) :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  unfold sDelta
  rw [← hi.tsum_eq (f := C.sGaTerm a c) (fun ⦃n⦄ hn => ?_)]
  · exact tsum_congr fun k => by simp only [sGaTerm, ga_pow]
  · by_contra h
    apply hn
    have hn' : ¬(n ≠ 0 ∧ p ^ Nat.log p n = n) := fun z => h ⟨_, z.2⟩
    simp only [sGaTerm, gaCoeff, coeff_primePowIndicator, ite_eq_right hn',
      Rat.cast_zero, zero_mul, zero_smul]

def sTailTerm (a : C.cone) (c : padicValSubring p) (k : ℕ) : C.SMoves p (auxR p) :=
  ((p : ℂ_[p]) * dworkEtaCoeff p k) • C.sTerm (auxR p) (auxR_gt p).le a c (p ^ (k + 1))

lemma sEta_delta (a : C.cone) (c : padicValSubring p) (ha : C.w a = 1) :
    HasSum (C.sTailTerm a c) (C.sEta (auxR p) (auxR_gt p).le a c - C.sDelta a c) := by
  have hi : Function.Injective (fun k : ℕ => p ^ k) :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  have hs := (C.sGa_series a c ha).of_norm.comp_injective hi
  change Summable (fun k : ℕ => C.sGaTerm a c (p ^ k)) at hs
  simp only [sGaTerm, ga_pow] at hs
  have he := C.sEta_summable (auxR p) (auxR_gt p).le a c ha (radii_lt p).le
  have hh := he.sub hs
  rw [sDelta_reindex, sEta, ← he.tsum_sub hs, hh.tsum_eq_zero_add]
  change HasSum _ ((C.sEtaTerm _ _ a c 0 -
    dworkGamma p ^ (p ^ 0) • C.sTerm (auxR p) (auxR_gt p).le a c (p ^ 0)) + _)
  rw [sEtaTerm, dworkEtaCoeff_zero, pow_zero, pow_one, sub_self, zero_add]
  have h : (fun k : ℕ => (C.sEtaTerm (auxR p) (auxR_gt p).le a c (k + 1) -
      dworkGamma p ^ (p ^ (k + 1)) • C.sTerm (auxR p) (auxR_gt p).le a c (p ^ (k + 1)))) =
      C.sTailTerm a c := by
    funext k
    rw [sTailTerm, sEtaTerm, ← sub_smul, ← dworkEtaCoeff_sub, sub_sub_cancel]
  have ht := (summable_nat_add_iff 1).mpr hh
  simp only [h] at ht ⊢
  exact ht.hasSum

def sMultiplier (c : S → padicValSubring p) (L : List S) : C.SMoves p (auxR p) :=
  (L.map fun e => C.sTheta (C.point e) (c e)).prod

def sDeriv (c : S → padicValSubring p) (f : C.cone →+ ℤ) (e : S) : C.SMoves p (auxR p) :=
  (f (C.point e) : ℂ_[p]) • C.sDelta (C.point e) (c e)

lemma sTh_delta (c : S → padicValSubring p) (e u : S) :
    Commute (C.sTheta (C.point e) (c e)) (C.sDelta (C.point u) (c u)) := by
  unfold sTheta sDelta
  exact Commute.tsum_left _ fun i => Commute.tsum_right _ fun j =>
    ((C.sTerm_comm _ _ _ _ _ _ _ _).smul_left _).smul_right _

lemma sTh_eta (c : S → padicValSubring p) (e u : S) :
    Commute (C.sTheta (C.point e) (c e)) (C.sEta (auxR p) (auxR_gt p).le (C.point u) (c u)) := by
  unfold sTheta sEta
  exact Commute.tsum_left _ fun i => Commute.tsum_right _ fun j =>
    ((C.sTerm_comm _ _ _ _ _ _ _ _).smul_left _).smul_right _

lemma sTh_comm (c : S → padicValSubring p) (e u : S) :
    Commute (C.sTheta (C.point e) (c e)) (C.sTheta (C.point u) (c u)) := by
  unfold sTheta
  exact Commute.tsum_left _ fun i => Commute.tsum_right _ fun j =>
    ((C.sTerm_comm _ _ _ _ _ _ _ _).smul_left _).smul_right _

lemma sMultiplier_perm (c : S → padicValSubring p) {L₁ L₂ : List S} (h : L₁.Perm L₂) :
    C.sMultiplier c L₁ = C.sMultiplier c L₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sMultiplier, List.map_cons, List.prod_cons] at ih ⊢; rw [ih]
  | swap x y L =>
    simp only [sMultiplier, List.map_cons, List.prod_cons, ← mul_assoc, (C.sTh_comm c x y).eq]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma sDeriv_product (c : S → padicValSubring p) (L : List S) (f : C.cone →+ ℤ) :
    C.sDiff (auxR p) f (C.sMultiplier c L) =
      (L.map (C.sDeriv c f)).sum * C.sMultiplier c L := by
  induction L with
  | nil => simp [sMultiplier, sDiff]
  | cons e L ih =>
    have hc : Commute (C.sTheta (C.point e) (c e)) (L.map (C.sDeriv c f)).sum := by
      apply Commute.list_sum_right
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact (C.sTh_delta c e i).smul_right _
    have h := C.sDiff_th (C.point e) (c e) f (C.w_point e)
    rw [← smul_mul_assoc] at h
    unfold sDiff at *
    simp only [sMultiplier, List.map_cons, List.sum_cons, List.prod_cons, sDeriv] at *
    rw [← mul_assoc, sub_eq_iff_eq_add.mp h, add_mul, mul_assoc _ (C.sEuler _ _ _),
      sub_eq_iff_eq_add.mp ih, mul_add, ← mul_assoc _ (List.map _ L).sum, hc.eq,
      ← mul_assoc, add_mul, mul_assoc, mul_assoc, mul_assoc]
    abel

def shrink (p : ℕ) [Fact p.Prime] : CW p (mainR p) C.w →L[ℂ_[p]] CW p (auxR p) C.w :=
  pull id Function.injective_id (fun _ => pow_le_pow_left₀ (auxR p).property.le (radii_lt p).le _)

lemma shrink_pt (x : C.cone) : C.shrink p (pt _ x) = pt _ x := pull_pt _ _ _ _

lemma aux_weight (x : C.cone) :
    (weights (mainR p) C.w x).val ≤ (weights (auxR p) C.w (p • x)).val := by
  change (mainR p).val ^ C.w x ≤ (auxR p).val ^ C.w (p • x)
  rw [C.w_nsmul, pow_mul]
  exact pow_le_pow_left₀ (mainR p).property.le (gapR p).le _

def extract (p : ℕ) [Fact p.Prime] : CW p (auxR p) C.w →L[ℂ_[p]] CW p (mainR p) C.w :=
  pull (fun x => p • x) (C.mul_inj (Fact.out : p.Prime).pos) (C.aux_weight)

lemma extract_coord (v : CW p (auxR p) C.w) (x : C.cone) :
    C.extract p v x = v (p • x) := rfl

lemma extract_pt (x : C.cone) : C.extract p (pt _ (p • x)) = pt _ x := pull_pt _ _ _ _

lemma extract_miss {x : C.cone} (hx : ¬ ∃ z, p • z = x) :
    C.extract p (pt _ x) = 0 := pull_miss _ _ _ hx

lemma nuclear_extract : IsNuclear (C.extract p) := by
  let t := (mainR p).val / (auxR p).val ^ p
  have h0 : 0 ≤ t := div_nonneg (mainR p).property.le (pow_nonneg (auxR p).property.le _)
  have ht : t < 1 := (div_lt_one (pow_pos (auxR p).property _)).mpr (gapR p)
  refine IsNuclear.of_tendsto_row_bound (b := fun i => t ^ C.w i)
    (fun i => pow_nonneg h0 _) (fun i j => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 ht).comp C.cofinal)
  change ‖C.extract p (pt _ j) i‖ * ((mainR p).val ^ C.w i / (auxR p).val ^ C.w j) ≤ _
  rw [C.extract_coord, pt_apply]
  split
  · next h =>
    rw [← h, norm_one, one_mul, C.w_nsmul, pow_mul]
    exact (div_pow (mainR p).val ((auxR p).val ^ p) (C.w i)).symm.le
  · rw [norm_zero, zero_mul]; exact pow_nonneg h0 _

lemma extract_shift (a : C.cone) :
    (C.extract p).comp (C.sShift p (auxR p) (auxR_gt p).le (p • a)) =
      (C.sShift p (mainR p) (mainR_gt p).le a).comp (C.extract p) := by
  apply eq_points; intro x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sShift_pt]
  by_cases hx : ∃ z, p • z = x
  · obtain ⟨z, rfl⟩ := hx
    rw [← smul_add, extract_pt, extract_pt, sShift_pt]
  · rw [extract_miss _ hx, map_zero, extract_miss]
    rintro ⟨z, h⟩
    exact hx (C.div_add (Fact.out : p.Prime).pos h.symm)

lemma extract_euler (f : C.cone →+ ℤ) :
    (C.extract p).comp (C.sEuler p (auxR p) f) =
      (p : ℂ_[p]) • (C.sEuler p (mainR p) f).comp (C.extract p) := by
  apply eq_points; intro x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, sEuler_pt, map_smul]
  by_cases hx : ∃ z, p • z = x
  · obtain ⟨z, rfl⟩ := hx
    rw [extract_pt, sEuler_pt, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, smul_smul]
  · rw [extract_miss _ hx, map_zero, smul_zero, smul_zero]

lemma carry_sTerm {J S' : Type} [Fintype J] {C' : SubCone J S'} {R V : PosReal}
    (hR : 1 ≤ R.val) (hV : 1 ≤ V.val)
    (L : CW p R C.w →L[ℂ_[p]] CW p V C'.w) {a : C.cone} {z : C'.cone} (c : padicValSubring p)
    (h : ∀ x, L (C.sShift p R hR a x) = C'.sShift p V hV z (L x)) (n : ℕ) (x) :
    L (C.sTerm R hR a c n x) = C'.sTerm V hV z c n (L x) := by
  simp only [sTerm, ContinuousLinearMap.smul_apply, map_smul, sShift_pow]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change L (C.sShift p R hR a ((C.sShift p R hR a ^ n) x)) =
      C'.sShift p V hV z ((C'.sShift p V hV z ^ n) (L x))
    rw [h, ih]

lemma carry_sEta {J S' : Type} [Fintype J] {C' : SubCone J S'} {R V : PosReal}
    (hR : 1 ≤ R.val) (hV : 1 ≤ V.val)
    (L : CW p R C.w →L[ℂ_[p]] CW p V C'.w) {a : C.cone} {z : C'.cone}
    (ha : C.w a = 1) (hz : C'.w z = 1)
    (hr : R.val ≤ (mainR p).val) (hv : V.val ≤ (mainR p).val) (c : padicValSubring p)
    (h : ∀ x, L (C.sShift p R hR a x) = C'.sShift p V hV z (L x)) (x) :
    L (C.sEta R hR a c x) = C'.sEta V hV z c (L x) := by
  have e := carry_series L (C.sEta_summable R hR a c ha hr).hasSum
    (C'.sEta_summable V hV z c hz hv).hasSum 1
    (fun n y => by simp only [sEtaTerm, ContinuousLinearMap.smul_apply, map_smul, one_smul,
      C.carry_sTerm hR hV L c h]) x
  rwa [one_smul] at e

lemma carry_sTheta {J S' : Type} [Fintype J] {C' : SubCone J S'}
    (L : CW p (auxR p) C.w →L[ℂ_[p]] CW p (auxR p) C'.w) {a : C.cone} {z : C'.cone}
    (ha : C.w a = 1) (hz : C'.w z = 1) (c : padicValSubring p)
    (h : ∀ x, L (C.sShift p (auxR p) (auxR_gt p).le a x) =
      C'.sShift p (auxR p) (auxR_gt p).le z (L x)) (x) :
    L (C.sTheta a c x) = C'.sTheta z c (L x) := by
  have e := carry_series L (C.sTh_series a c ha).of_norm.hasSum
    (C'.sTh_series z c hz).of_norm.hasSum 1
    (fun n y => by simp only [sThTerm, ContinuousLinearMap.smul_apply, map_smul, one_smul,
      C.carry_sTerm (auxR_gt p).le (auxR_gt p).le L c h]) x
  rwa [one_smul] at e

lemma extract_tail (a : C.cone) (c : padicValSubring p) (k : ℕ) (x) :
    C.extract p (C.sTailTerm a c k x) =
      (p : ℂ_[p]) • C.sEtaTerm (mainR p) (mainR_gt p).le a (c ^ p) k (C.extract p x) := by
  have e := DFunLike.congr_fun (C.extract_shift ((p ^ k) • a)) x
  simp only [ContinuousLinearMap.comp_apply] at e
  simp only [sTailTerm, sEtaTerm, sTerm, ContinuousLinearMap.smul_apply, map_smul,
    Subring.coe_pow, pow_succ' p k, mul_smul, ← pow_mul, e]

lemma extract_eta (a : C.cone) (ha : C.w a = 1) (c : padicValSubring p) (x) :
    C.extract p ((C.sEta (auxR p) (auxR_gt p).le a c - C.sDelta a c) x) =
      (p : ℂ_[p]) • C.sEta (mainR p) (mainR_gt p).le a (c ^ p) (C.extract p x) :=
  carry_series (C.extract p) (C.sEta_delta a c ha)
    (C.sEta_summable (mainR p) (mainR_gt p).le a (c ^ p) ha le_rfl).hasSum _
    (C.extract_tail a c) x

variable [Fintype S]

def sSplitOp (c : S → padicValSubring p) : C.SMoves p (auxR p) :=
  C.sMultiplier c univ.toList

def sTailCorr (c : S → padicValSubring p) (f : C.cone →+ ℤ) : C.SMoves p (auxR p) :=
  ∑ e, (f (C.point e) : ℂ_[p]) • (C.sEta (auxR p) (auxR_gt p).le (C.point e) (c e) -
    C.sDelta (C.point e) (c e))

lemma sSplit_rule (c : S → padicValSubring p) (f : C.cone →+ ℤ) :
    C.sSplitOp c * C.sTwisted (auxR p) (auxR_gt p).le c f =
      (C.sEuler p (auxR p) f + C.sTailCorr c f) * C.sSplitOp c := by
  have h := C.sDeriv_product c univ.toList f
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset] at h
  have h' : Commute (C.sSplitOp c) (C.sCorrector (auxR p) (auxR_gt p).le c f) := by
    apply Commute.list_prod_left
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Commute.sum_right _ _ _ fun j _ => (C.sTh_eta c i j).smul_right _
  have e : C.sTailCorr c f = C.sCorrector (auxR p) (auxR_gt p).le c f - ∑ i, C.sDeriv c f i := by
    simp only [sTailCorr, sCorrector, sDeriv, smul_sub, sum_sub_distrib]
  rw [sTwisted, mul_add, h'.eq, e, add_mul, sub_mul, ← add_sub_assoc, add_sub_right_comm]
  rw [sDiff] at h
  rw [sSplitOp, ← h]
  abel

lemma shrink_pass (c : S → padicValSubring p) (f : C.cone →+ ℤ) (x) :
    C.shrink p (C.sTwisted (mainR p) (mainR_gt p).le c f x) =
      C.sTwisted (auxR p) (auxR_gt p).le c f (C.shrink p x) := by
  have heu : C.shrink p (C.sEuler p (mainR p) f x) = C.sEuler p (auxR p) f (C.shrink p x) := by
    apply carry_pt; intro j; rw [sEuler_pt, map_smul, shrink_pt, sEuler_pt]
  simp only [sTwisted, sCorrector, ContinuousLinearMap.add_apply, map_add, heu,
    ContinuousLinearMap.sum_apply, map_sum, ContinuousLinearMap.smul_apply, map_smul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [C.carry_sEta (mainR_gt p).le (auxR_gt p).le (C.shrink p) (C.w_point i) (C.w_point i)
    le_rfl (radii_lt p).le (c i)
    (carry_pt (C.shrink p) _ _ fun m => by rw [sShift_pt, shrink_pt, shrink_pt, sShift_pt])]

lemma extract_pass (c : S → padicValSubring p) (f : C.cone →+ ℤ) (x) :
    C.extract p ((C.sEuler p (auxR p) f + C.sTailCorr c f) x) =
      (p : ℂ_[p]) • C.sTwisted (mainR p) (mainR_gt p).le (c ^ p) f (C.extract p x) := by
  have e := DFunLike.congr_fun (C.extract_euler f) x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply] at e
  simp only [sTwisted, sCorrector, sTailCorr, ContinuousLinearMap.add_apply, map_add, e, smul_add,
    ContinuousLinearMap.sum_apply, map_sum, ContinuousLinearMap.smul_apply, map_smul, smul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [C.extract_eta _ (C.w_point i), smul_comm, Pi.pow_apply]

def alpha (c : S → padicValSubring p) : C.SMoves p (mainR p) :=
  (C.extract p).comp ((C.sSplitOp c).comp (C.shrink p))

lemma alpha_nuclear (c : S → padicValSubring p) : IsNuclear (C.alpha c) :=
  C.nuclear_extract.comp_right _

lemma alpha_D (c : S → padicValSubring p) (i : I) (x) :
    C.alpha c ((C.D c).act i x) =
      (p : ℂ_[p]) • (C.D (c ^ p)).act i (C.alpha c x) := by
  simp only [D, sConnection, ContinuousLinearMap.smul_apply, map_smul]
  rw [smul_comm]
  congr 1
  have h := DFunLike.congr_fun (C.sSplit_rule c (C.coord i)) (C.shrink p x)
  simp only [alpha, ContinuousLinearMap.comp_apply, shrink_pass]
  exact (congrArg (C.extract p) h).trans (C.extract_pass c (C.coord i) _)

def iterate (c : S → padicValSubring p) : ℕ → C.SMoves p (mainR p)
  | 0 => 1
  | d + 1 => C.alpha (c ^ (p ^ d)) * iterate c d

lemma iter_add (c : S → padicValSubring p) (d e : ℕ) :
    C.iterate c (d + e) = C.iterate (c ^ (p ^ d)) e * C.iterate c d := by
  induction e with
  | zero => rw [Nat.add_zero, iterate, one_mul]
  | succ e ih => rw [← Nat.add_assoc, iterate, ih, iterate, ← mul_assoc, ← pow_mul, pow_add]

lemma iter_pow (c : S → padicValSubring p) {d : ℕ} (hc : c ^ (p ^ d) = c) (s : ℕ) :
    C.iterate c d ^ s = C.iterate c (d * s) := by
  induction s with
  | zero => rw [Nat.mul_zero, pow_zero, iterate]
  | succ s ih =>
    rw [Nat.mul_succ, C.iter_add, pow_succ', ih]
    have hpow : c ^ (p ^ (d * s)) = c := by
      clear ih
      induction s with
      | zero => simp
      | succ s ihs => rw [Nat.mul_succ, pow_add, pow_mul, ihs, hc]
    rw [hpow]

lemma iter_nuclear (c : S → padicValSubring p) {d : ℕ} (hd : 1 ≤ d) :
    IsNuclear (C.iterate c d) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [iterate]
  exact (C.alpha_nuclear _).comp_right _

lemma iter_transports (c : S → padicValSubring p) {d : ℕ} (hc : c ^ (p ^ d) = c) :
    transports (C.D c) (C.iterate c d) ((p : ℂ_[p]) ^ d • (1 : End ℂ_[p] (I → ℂ_[p]))) := by
  have hiter : ∀ k i x, C.iterate c k ((C.D c).act i x) =
      (p : ℂ_[p]) ^ k • (C.D (c ^ (p ^ k))).act i (C.iterate c k x) := by
    intro k
    induction k with
    | zero => intro i x; simp [iterate]
    | succ k ih =>
      intro i x
      rw [iterate]
      change C.alpha _ (C.iterate c k _) = _ • (C.D _).act i (C.alpha _ (C.iterate c k x))
      rw [ih, map_smul, alpha_D, smul_smul, ← pow_mul, ← pow_succ, ← pow_succ]
  intro a x
  simp only [along, Fintype.linearCombination_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, map_sum, map_smul, LinearMap.smul_apply, one_apply_eq_self,
    Pi.smul_apply, smul_eq_mul, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hiter d i x, hc, smul_comm]

end SubCone

end SubFrob

section SubTrace

variable {p : ℕ} [Fact p.Prime] {I S : Type} [Fintype I]

namespace SubCone

variable (C : SubCone I S)

def pre (r : ℕ) := Function.invFun (fun k : C.cone => r • k)

lemma balance {r q : ℕ} (hr : 0 < r) (i j a b k : C.cone) :
    q • i = k + a ∧ r • k = j + b ↔
      C.pre r (j + b) = k ∧ (r * q) • i = j + (r • a + b) := by
  have hp (m : C.cone) : C.pre r (r • m) = m := Function.leftInverse_invFun (C.mul_inj hr) m
  rw [mul_smul]
  constructor
  · rintro ⟨h, h'⟩
    rw [h, ← h', hp, smul_add]
    exact ⟨rfl, by rw [h']; ac_rfl⟩
  · rintro ⟨rfl, h⟩
    have hh : r • a + (j + b) = r • q • i := by rw [h]; ac_rfl
    obtain ⟨m, hm⟩ := C.div_add hr hh
    rw [← hm, hp]
    refine ⟨C.mul_inj hr ?_, rfl⟩
    change r • q • i = r • (m + a)
    rw [← hh, smul_add, hm, add_comm]

lemma entry_product (A B : Grid p C.cone) {r q : ℕ} (hr : 0 < r) (i j : C.cone) :
    ((A.stretch r).mul B).entry (r * q) i j =
      ∑' k : C.cone, A.entry q i k * B.entry r k j := by
  let w := (A.stretch r).mul B
  let f := fun u : A.I × B.I => C.pre r (j + B.v u.2)
  have h := (w.summable_entry (r * q) i j).of_norm
  rw [Grid.entry, ← tsum_by_key h f]
  refine tsum_congr fun k => ?_
  rw [Grid.entry, Grid.entry, tsum_mul_tsum_of_summable_norm (A.summable_entry q i k) (B.summable_entry r k j)]
  refine tsum_congr fun (u : A.I × B.I) => ?_
  convert Grid.two_tests (C.balance (q := q) hr i j (A.v u.1) (B.v u.2) k)
    (A.a u.1) (B.a u.2) using 1 <;> congr!

def dataLink {R : PosReal} (T : C.SMoves p R) (A : Grid p C.cone) (q : ℕ) : Prop :=
  ∀ i j, matrixEntry T i j = A.entry q i j

lemma data_mul {R : PosReal} {T U : C.SMoves p R} {A B : Grid p C.cone} {q r : ℕ}
    (h : C.dataLink T A q) (g : C.dataLink U B r) (hr : 0 < r) :
    C.dataLink (T * U) ((A.stretch r).mul B) (r * q) := by
  intro i j
  change matrixEntry (T.comp U) i j = _
  rw [matrixEntry_comp, C.entry_product _ _ hr]
  exact tsum_congr fun k => by rw [h, g]

lemma data_one (R : PosReal) :
    C.dataLink (1 : C.SMoves p R) (Grid.unit p C.cone) 1 := by
  intro i j
  change pt _ j i = _
  rw [pt_apply, Grid.entry_unit]
  congr!

lemma th_entry (a : C.cone) (ha : C.w a = 1) (c : padicValSubring p) :
    C.dataLink (C.sTheta a c) (singleGrid a c) 1 := by
  intro i j
  have h := applied_sum (C.sTh_series a c ha).of_norm.hasSum (pt _ j)
  have e := h.map (WeightedC0.coordCLM i) (WeightedC0.coordCLM i).continuous
  refine e.tsum_eq.symm.trans ?_
  rw [Grid.entry, one_smul]
  refine tsum_congr fun k => ?_
  change C.sThTerm a c k (pt _ j) i =
    @ite _ (i = j + k • a) (Classical.propDecidable _) (thCoeff p k * (c : ℂ_[p]) ^ k) 0
  simp only [sThTerm, sTerm, ContinuousLinearMap.smul_apply, sShift_pt,
    WeightedC0.smul_apply, pt_apply, add_comm _ j]
  split_ifs <;> simp_all

def parts (c : S → padicValSubring p) : List S → Grid p C.cone
  | [] => Grid.unit p C.cone
  | e :: L => ((singleGrid (C.point e) (c e)).stretch 1).mul (parts c L)

lemma data_parts (c : S → padicValSubring p) (L : List S) :
    C.dataLink (C.sMultiplier c L) (C.parts c L) 1 := by
  induction L with
  | nil => rw [parts, sMultiplier, List.map_nil, List.prod_nil]; exact C.data_one _
  | cons e L ih =>
    have h := C.data_mul (C.th_entry (C.point e) (C.w_point e) (c e)) ih (by decide)
    simp only [sMultiplier, List.map_cons, List.prod_cons, parts, one_mul] at h ⊢
    exact h

variable [Fintype S]

def block (c : S → padicValSubring p) := C.parts c univ.toList

lemma data_alpha (c : S → padicValSubring p) :
    C.dataLink (C.alpha c) (C.block c) p := by
  intro i j
  rw [matrixEntry_def, alpha, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change C.extract p (C.sSplitOp c (C.shrink p (pt _ j))) i = _
  rw [extract_coord, shrink_pt]
  have h := C.data_parts c univ.toList (p • i) j
  rw [block, Grid.entry]
  rw [Grid.entry, one_smul] at h
  exact h

def grid (c : S → padicValSubring p) : ℕ → Grid p C.cone
  | 0 => Grid.unit p C.cone
  | d + 1 => ((C.block (c ^ (p ^ d))).stretch (p ^ d)).mul (grid c d)

lemma data_iterate (c : S → padicValSubring p) (d : ℕ) :
    C.dataLink (C.iterate c d) (C.grid c d) (p ^ d) := by
  induction d with
  | zero => rw [iterate, grid, pow_zero]; exact C.data_one _
  | succ d ih =>
    rw [iterate, grid, pow_succ]
    exact C.data_mul (C.data_alpha _) ih (pow_pos (Fact.out : p.Prime).pos _)

lemma eval_parts (c : S → padicValSubring p) (z : AddChar C.cone ℂ_[p])
    (hz : ∀ j, ‖z j‖ = 1) (L : List S) :
    (C.parts c L).eval z =
      (L.map fun e => dworkTheta p ((c e : ℂ_[p]) * z (C.point e))).prod := by
  induction L with
  | nil => rw [parts, Grid.eval_unit, List.map_nil, List.prod_nil]
  | cons i L ih =>
    rw [parts, Grid.eval_mul _ _ _ hz, Grid.eval_stretch, pow_one, Grid.eval_one, ih,
      List.map_cons, List.prod_cons]

lemma eval_grid (c : S → padicValSubring p) (z : AddChar C.cone ℂ_[p])
    (hz : ∀ j, ‖z j‖ = 1) (d : ℕ) :
    (C.grid c d).eval z = ∏ i ∈ range d, ∏ e,
      dworkTheta p (((c e : ℂ_[p]) * z (C.point e)) ^ (p ^ i)) := by
  induction d with
  | zero => rw [grid, Grid.eval_unit, range_zero, prod_empty]
  | succ d ih =>
    rw [grid, Grid.eval_mul _ _ _ hz, Grid.eval_stretch, ih, prod_range_succ, mul_comm]
    congr 1
    rw [block, C.eval_parts _ _ (fun j => by rw [pow_apply, norm_pow, hz, one_pow]),
      ← List.prod_toFinset _ (nodup_toList _), toList_toFinset]
    refine prod_congr rfl fun e _ => ?_
    simp only [Pi.pow_apply, Subring.coe_pow, pow_apply, mul_pow]

lemma tor_sum_orth {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) (v : C.cone) :
    (∑ x : Tor I p d s, teichLift p (torChar x v.val)) =
      if ∃ m : I → ℤ, (p ^ (d * s) - 1) • m = v.val then
        (((p ^ (d * s) - 1) ^ Fintype.card I : ℕ) : ℂ_[p])
      else 0 := by
  let q := p ^ (d * s)
  have hq1 : 1 < q := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.mul_pos hd hs).ne'
  have hcard : Fintype.card (Ext p d s) = q := card_fqSubfield p d s hd hs
  have hcu : Fintype.card (Ext p d s)ˣ = q - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  have hprod : (∑ x : Tor I p d s, teichLift p (torChar x v.val)) =
      ∏ i : I, ∑ u : (Ext p d s)ˣ, teichLift p ((u : Ext p d s).val ^ v.val i) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    have htc : torChar x v.val = ∏ i : I, ((x i : Ext p d s).val) ^ v.val i := by
      change (FqSubfield p d s).subtype (∏ i : I, (x i : Ext p d s) ^ v.val i) = _
      rw [map_prod]
      refine prod_congr rfl fun i _ => ?_
      exact map_zpow₀ (FqSubfield p d s).subtype (x i : Ext p d s) (v.val i)
    rw [htc, teichLift_prod]
  rw [hprod]
  have hone : ∀ i : I, (∑ u : (Ext p d s)ˣ, teichLift p ((u : Ext p d s).val ^ v.val i)) =
      if ((q - 1 : ℕ) : ℤ) ∣ v.val i then ((q - 1 : ℕ) : ℂ_[p]) else 0 := by
    intro i
    let φ : (Ext p d s)ˣ →* ℂ_[p] :=
      { toFun := fun u => teichLift p ((u : Ext p d s).val ^ v.val i)
        map_one' := by simp
        map_mul' := fun a b => by
          change teichLift p (((FqSubfield p d s).subtype ((a : Ext p d s) * (b : Ext p d s))) ^ v.val i) = _
          rw [map_mul, mul_zpow, teichLift_mul]; rfl }
    by_cases hdiv : ((q - 1 : ℕ) : ℤ) ∣ v.val i
    · rw [if_pos hdiv]
      obtain ⟨k, hk⟩ := hdiv
      have h1 : ∀ u : (Ext p d s)ˣ, teichLift p ((u : Ext p d s).val ^ v.val i) = 1 := by
        intro u
        rw [hk, zpow_mul, zpow_natCast]
        have hu : (u : Ext p d s) ^ (q - 1) = 1 := by
          have := pow_card_eq_one (x := u)
          rw [hcu] at this
          exact Units.ext_iff.mp this
        have hu' : ((u : Ext p d s).val) ^ (q - 1) = 1 := by
          exact_mod_cast congrArg Subtype.val hu
        rw [hu', one_zpow, teich_one]
      simp only [h1, sum_const, card_univ, hcu, nsmul_eq_mul, mul_one]
    · rw [if_neg hdiv]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (Ext p d s)ˣ)
      have hord : orderOf g = q - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcu]
      have hgne : φ g ≠ 1 := by
        intro h1
        have hgv : ((g : Ext p d s).val) ^ v.val i = 1 :=
          teichLift_injective (h1.trans (teich_one p).symm)
        have hgu : g ^ v.val i = 1 := by
          apply Units.ext
          apply Subtype.ext
          rw [Units.val_zpow_eq_zpow_val, Units.val_one]
          exact (map_zpow₀ (FqSubfield p d s).subtype (g : Ext p d s) (v.val i)).symm.trans hgv
        have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hgu
        rw [hord] at hdvd
        exact hdiv hdvd
      have hshift : φ g * ∑ u : (Ext p d s)ˣ, φ u = ∑ u : (Ext p d s)ˣ, φ u := by
        rw [mul_sum]
        refine (sum_congr rfl fun u _ => (map_mul φ g u).symm).trans ?_
        exact Equiv.sum_comp (Equiv.mulLeft g) φ
      have hsub : (φ g - 1) * ∑ u : (Ext p d s)ˣ, φ u = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgne)
  simp_rw [hone]
  by_cases hex : ∃ m : I → ℤ, (q - 1) • m = v.val
  · rw [if_pos hex]
    obtain ⟨m, hm⟩ := hex
    have hall : ∀ i : I, ((q - 1 : ℕ) : ℤ) ∣ v.val i := fun i =>
      ⟨m i, by have := congrFun hm i; simpa [nsmul_eq_mul] using this.symm⟩
    simp only [hall, ite_true, prod_const, card_univ, ← Nat.cast_pow]
    rfl
  · rw [if_neg hex]
    have hnot : ∃ i : I, ¬ (((q - 1 : ℕ) : ℤ) ∣ v.val i) := by
      by_contra! hall
      choose m hm using hall
      exact hex ⟨m, funext fun i => by simpa [nsmul_eq_mul] using (hm i).symm⟩
    obtain ⟨i, hi⟩ := hnot
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma neutral_trace {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s)
    (b : S → Bar p) (hb : ∀ e, b e ^ (p ^ d) = b e)
    {B : Type} [Fintype B] (N : Model (C.D (ink b)) B)
    (f : Tor I p d s → Ext p d s)
    (hf : ∀ x, (f x).val = ∑ e, b e * torChar x (C.ray e)) :
    LinearMap.trace ℂ_[p] _ (N.induced (C.iterate (ink b) d) ^ s) =
      (-1 : ℂ_[p]) ^ Fintype.card I * ∑ x : Tor I p d s, phaseChar p d s (f x) := by
  have hcb : (ink b) ^ (p ^ d) = ink b := by
    funext e
    apply Subtype.ext
    change ((ink b e) ^ (p ^ d) : padicValSubring p).val = _
    rw [Subring.coe_pow]
    exact (teichLift_pow (b e) (p ^ d)).symm.trans (congrArg (teichLift p) (hb e))
  have hcb_ds : ∀ k : ℕ, (ink b) ^ (p ^ (d * k)) = ink b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hcb]
  have htr_pow : N.induced (C.iterate (ink b) d) ^ s = N.induced (C.iterate (ink b) (d * s)) := by
    rw [← N.power (C.iter_transports (ink b) hcb), C.iter_pow (ink b) hcb s]
  rw [htr_pow]
  have htr := N.trace (C.iter_nuclear (ink b) (Nat.mul_pos hd hs)) (by decide : 0 < 1)
    (pow_one _) ((p : ℂ_[p]) ^ (d * s)) (norm_p_power (Nat.mul_pos hd hs))
    (C.iter_transports (ink b) (hcb_ds s))
  rw [htr]
  let q := p ^ (d * s)
  have hq1 : 1 < q := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.mul_pos hd hs).ne'
  have hdet : LinearMap.det (1 - ((p : ℂ_[p]) ^ (d * s)) • (1 : End ℂ_[p] (I → ℂ_[p]))) =
      (-1 : ℂ_[p]) ^ Fintype.card I * (((q - 1) ^ Fintype.card I : ℕ) : ℂ_[p]) := by
    have he : (1 - ((p : ℂ_[p]) ^ (d * s)) • (1 : End ℂ_[p] (I → ℂ_[p]))) =
        ((1 - (q : ℂ_[p])) • (1 : End ℂ_[p] (I → ℂ_[p]))) := by
      ext v i
      simp [q]
      ring
    rw [he, LinearMap.det_smul, map_one, mul_one, Module.finrank_pi,
      show (((q - 1) ^ Fintype.card I : ℕ) : ℂ_[p]) = ((q - 1 : ℕ) : ℂ_[p]) ^ Fintype.card I from
        Nat.cast_pow _ _, ← mul_pow]
    congr 1
    rw [Nat.cast_sub hq1.le, Nat.cast_one]
    simp only [q, Nat.cast_pow]
    ring
  rw [hdet, mul_assoc]
  congr 1
  have hdiag : nuclearTrace (C.iterate (ink b) (d * s)) =
      ∑' j : C.cone, (C.grid (ink b) (d * s)).entry q j j := by
    rw [nuclearTrace]
    exact tsum_congr fun j => C.data_iterate (ink b) (d * s) j j
  rw [hdiag]
  let A := C.grid (ink b) (d * s)
  have hsum_eval : (∑ x : Tor I p d s, phaseChar p d s (f x)) =
      ∑ x : Tor I p d s, A.eval ((liftedChar (torChar x)).compAddMonoidHom C.cone.subtype) := by
    refine sum_congr rfl fun x _ => ?_
    have hz : ∀ j : C.cone, ‖((liftedChar (torChar x)).compAddMonoidHom C.cone.subtype) j‖ = 1 :=
      fun j => norm_teichLift_eq_one (char_nz (torChar x) j.val)
    rw [C.eval_grid (ink b) _ hz (d * s)]
    have hfix : ∀ e : S, b e * torChar x (C.ray e) = (b e * torChar x (C.ray e)) ^ (p ^ (d * s)) := by
      intro e
      rw [mul_pow]
      have hbe : b e ^ (p ^ (d * s)) = b e := by
        have h1 := congrFun (hcb_ds s) e
        have h2 : (teichLift p (b e)) ^ (p ^ (d * s)) = teichLift p (b e) := by
          simpa [ink, Pi.pow_apply, Subring.coe_pow] using congrArg Subtype.val h1
        exact teichLift_injective ((teichLift_pow (b e) (p ^ (d * s))).trans h2)
      have htc : torChar x (C.ray e) ^ (p ^ (d * s)) = torChar x (C.ray e) :=
        (mem_fqSubfield_of_pos hd hs).mp (monom x (C.ray e)).property
      rw [hbe, htc]
    have horb := orbit_sum (p := p) (1 : Equiv.Perm S) (fun e => b e * torChar x (C.ray e))
      (fun e => hfix e) hd hs (f x) (hf x)
    rw [← horb]
    refine prod_congr rfl fun k _ => prod_congr rfl fun e _ => ?_
    rw [teichLift_mul]; rfl
  rw [hsum_eval]
  have hs_eval : ∀ x : Tor I p d s, x ∈ univ →
      Summable (fun u => A.a u * ((liftedChar (torChar x)).compAddMonoidHom C.cone.subtype) (A.v u)) :=
    fun x _ => (A.eval_summable _ (fun j => norm_teichLift_eq_one (char_nz (torChar x) j.val))).of_norm
  simp only [Grid.eval]
  rw [← Summable.tsum_finsetSum hs_eval]
  have hdiag2 : (∑' j : C.cone, A.entry q j j) =
      ∑' u : A.I, if ∃ m : I → ℤ, (q - 1) • m = (A.v u).val then A.a u else 0 := by
    have hs_if : Summable (fun u : A.I =>
        if ∃ m : I → ℤ, (q - 1) • m = (A.v u).val then A.a u else 0) :=
      Summable.of_norm_bounded A.sumNorm fun u => by split <;> simp
    have hkey : ∀ (j v : C.cone), q • j = j + v ↔
        C.pre (q - 1) v = j ∧ ∃ m : I → ℤ, (q - 1) • m = v.val := by
      intro j v
      have hsub : q • j = j + v ↔ (q - 1) • j = v := by
        constructor
        · intro h
          have h1 : (q - 1) • j + j = j + v := by
            rw [← succ_nsmul, Nat.sub_add_cancel hq1.le]; exact h
          exact add_left_cancel (add_comm _ j ▸ h1)
        · intro h
          rw [← h, add_comm, ← succ_nsmul, Nat.sub_add_cancel hq1.le]
      rw [hsub]
      constructor
      · intro h
        have hp := Function.leftInverse_invFun (C.mul_inj (Nat.sub_pos_of_lt hq1)) j
        refine ⟨?_, j.val, congrArg Subtype.val h⟩
        change Function.invFun (fun k : C.cone => (q - 1) • k) v = j
        rw [← h]; exact hp
      · rintro ⟨rfl, m, hm⟩
        have hmC : m ∈ C.cone := C.sat (Nat.sub_pos_of_lt hq1) (hm.symm ▸ v.property)
        have hm_eq : (q - 1) • (⟨m, hmC⟩ : C.cone) = v := Subtype.ext hm
        have hp := Function.leftInverse_invFun (C.mul_inj (Nat.sub_pos_of_lt hq1)) ⟨m, hmC⟩
        change (q - 1) • Function.invFun (fun k : C.cone => (q - 1) • k) v = v
        rw [← hm_eq, hp]
    rw [← tsum_by_key hs_if (fun u => C.pre (q - 1) (A.v u))]
    refine tsum_congr fun j => ?_
    rw [Grid.entry]
    refine tsum_congr fun u => ?_
    simp only [← ite_and]
    congr 1
    exact propext (hkey j (A.v u))
  rw [hdiag2, ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [← Finset.mul_sum]
  symm
  have horth := C.tor_sum_orth (p := p) hd hs (A.v u)
  change (A.a u) * (∑ x : Tor I p d s, teichLift p (torChar x (A.v u).val)) = _
  rw [horth]
  split_ifs <;> ring

end SubCone

end SubTrace

section SubFaceDef

variable {p : ℕ} [Fact p.Prime] {I J S T : Type} [Fintype I] [Fintype J]

structure SubFace (C : SubCone I S) (H : SubCone J (S ⊕ T)) where
  ins : C.cone →+ H.cone
  inj : Function.Injective ins
  level : ∀ x, H.w (ins x) = C.w x
  enter : ∀ e, H.point (.inl e) = ins (C.point e)
  edge : H.cone →+ ℕ
  low : ∀ x, edge x = 0 ↔ x ∈ Set.range ins
  high : ∀ t, 0 < edge (H.point (.inr t))
  axis : ∀ j, (∀ m, H.coord j (ins m) = 0) ∨ ∃ i, ∀ m, H.coord j (ins m) = C.coord i m

namespace SubFace

variable {C : SubCone I S} {H : SubCone J (S ⊕ T)} (F : SubFace C H)

def project (p : ℕ) [Fact p.Prime] (r : PosReal) :
    CW p r H.w →L[ℂ_[p]] CW p r C.w :=
  pull F.ins F.inj (fun m => by rw [weights, weights, F.level])

lemma project_pt (r : PosReal) (x : C.cone) :
    F.project p r (pt _ (F.ins x)) = pt _ x := pull_pt _ _ _ _

lemma project_zero (r : PosReal) {x : H.cone} (hx : F.edge x ≠ 0) :
    F.project p r (pt _ x) = 0 := pull_miss _ _ _ (fun h => hx ((F.low x).mpr h))

lemma surj (p : ℕ) [Fact p.Prime] (r : PosReal) : Function.Surjective (F.project p r) := by
  let f (x : C.cone) := pt (p := p) (weights r H.w) (F.ins x)
  have h (x : C.cone) : ‖f x‖ ≤ 1 * (weights r C.w x).val := by
    unfold f; rw [one_mul, pt_norm, weights, weights, F.level]
  let L := WeightedC0.mkCLM f 1 zero_le_one h
  have he : (F.project p r).comp L = ContinuousLinearMap.id ℂ_[p] (CW p r C.w) := by
    apply eq_points; intro i
    rw [ContinuousLinearMap.comp_apply, mk_points]
    exact F.project_pt _ _
  exact fun x => ⟨L x, DFunLike.congr_fun he x⟩

lemma shift_keep (r : PosReal) (hr : 1 ≤ r.val) (e : S) (x) :
    F.project p r (H.sShift p r hr (H.point (.inl e)) x) =
      C.sShift p r hr (C.point e) (F.project p r x) := by
  apply carry_pt; intro j
  rw [SubCone.sShift_pt, F.enter]
  by_cases hj : F.edge j = 0
  · obtain ⟨m, rfl⟩ := (F.low j).mp hj
    rw [← map_add, project_pt, project_pt, SubCone.sShift_pt]
  · rw [F.project_zero r hj, map_zero, F.project_zero]
    rw [map_add]
    exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero hj))

lemma term_drop (t : T) (c : padicValSubring p) (r : PosReal) (hr : 1 ≤ r.val)
    {n : ℕ} (hn : 0 < n) (x) :
    F.project p r (H.sTerm r hr (H.point (.inr t)) c n x) = 0 := by
  have he : (F.project p r).comp (H.sTerm r hr (H.point (.inr t)) c n) = 0 := by
    apply eq_points; intro j
    rw [ContinuousLinearMap.comp_apply, SubCone.sTerm, ContinuousLinearMap.smul_apply,
      map_smul, SubCone.sShift_pt, F.project_zero, smul_zero]
    · rfl
    · rw [map_add, map_nsmul, smul_eq_mul]
      exact Nat.ne_of_gt (Nat.add_pos_left (Nat.mul_pos hn (F.high t)) _)
  exact DFunLike.congr_fun he x

lemma eta_drop (t : T) (c : padicValSubring p) (x) :
    F.project p (mainR p) (H.sEta (mainR p) (SubCone.mainR_gt p).le (H.point (.inr t)) c x) = 0 := by
  have h := applied_sum (H.sEta_summable (mainR p) (SubCone.mainR_gt p).le _ c
    (H.w_point (.inr t)) le_rfl).hasSum x
  have g := h.map (F.project p (mainR p)) (F.project p _).continuous
  refine g.tsum_eq.symm.trans ?_
  refine (tsum_congr (g := fun _ => 0) ?_).trans tsum_zero
  intro k
  simp only [Function.comp_apply, SubCone.sEtaTerm, ContinuousLinearMap.smul_apply, map_smul,
    F.term_drop t c _ _ (pow_pos (Fact.out : p.Prime).pos k), smul_zero]

lemma th_drop (t : T) (c : padicValSubring p) (x) :
    F.project p (auxR p) (H.sTheta (H.point (.inr t)) c x) = F.project p (auxR p) x := by
  have h := applied_sum (H.sTh_series _ c (H.w_point (.inr t))).of_norm.hasSum x
  have g := h.map (F.project p (auxR p)) (F.project p _).continuous
  refine g.tsum_eq.symm.trans ?_
  rw [tsum_eq_single 0]
  · simp only [Function.comp_apply, SubCone.sThTerm, ContinuousLinearMap.smul_apply, thCoeff,
      SubCone.sTerm, artinHasseCoeff_zero, Rat.cast_one, pow_zero, one_mul, zero_smul,
      SubCone.sShift_zero, one_apply_eq_self, one_smul]
  · intro k hk
    simp only [Function.comp_apply, SubCone.sThTerm, ContinuousLinearMap.smul_apply, map_smul,
      F.term_drop t c _ _ (Nat.pos_of_ne_zero hk), smul_zero]

lemma product_drop (c : S ⊕ T → padicValSubring p) (L : List T) (x) :
    F.project p (auxR p) (H.sMultiplier c (L.map Sum.inr) x) = F.project p (auxR p) x := by
  induction L with
  | nil => simp [SubCone.sMultiplier]
  | cons t L ih =>
    simp only [SubCone.sMultiplier, List.map_cons, List.prod_cons, mul_apply_eq_comp] at ih ⊢
    rw [F.th_drop, ih]

lemma product_keep (c : S ⊕ T → padicValSubring p) (L : List S) (x) :
    F.project p (auxR p) (H.sMultiplier c (L.map Sum.inl) x) =
      C.sMultiplier (c ∘ Sum.inl) L (F.project p (auxR p) x) := by
  induction L with
  | nil => simp [SubCone.sMultiplier]
  | cons e L ih =>
    simp only [SubCone.sMultiplier, List.map_cons, List.prod_cons, mul_apply_eq_comp] at ih ⊢
    rw [H.carry_sTheta (F.project p _) (H.w_point (.inl e)) (C.w_point e)
      (c (.inl e)) (F.shift_keep _ (auxR_gt p).le e), ih]
    rfl

variable [Fintype S] [Fintype T]

lemma split_project (c : S ⊕ T → padicValSubring p) (x) :
    F.project p (auxR p) (H.sSplitOp c x) =
      C.sSplitOp (c ∘ Sum.inl) (F.project p (auxR p) x) := by
  rw [SubCone.sSplitOp, ← H.sMultiplier_perm c Face.listed, SubCone.sMultiplier,
    List.map_append, List.prod_append, mul_apply_eq_comp]
  exact (F.product_keep c _ _).trans (congrArg (C.sSplitOp _) (F.product_drop c _ x))

lemma euler_project (r : PosReal) (f : H.cone →+ ℤ) (x) :
    F.project p r (H.sEuler p r f x) = C.sEuler p r (f.comp F.ins) (F.project p r x) := by
  apply carry_pt; intro j
  rw [SubCone.sEuler_pt, map_smul]
  by_cases hj : F.edge j = 0
  · obtain ⟨m, rfl⟩ := (F.low j).mp hj
    rw [F.project_pt, SubCone.sEuler_pt, AddMonoidHom.comp_apply]
  · rw [F.project_zero r hj, map_zero, smul_zero]

lemma connection_pass (c : S ⊕ T → padicValSubring p) (f : H.cone →+ ℤ) (x) :
    F.project p (mainR p) (H.sConnection (mainR p) (SubCone.mainR_gt p).le c f x) =
      C.sConnection (mainR p) (SubCone.mainR_gt p).le (c ∘ Sum.inl) (f.comp F.ins)
        (F.project p (mainR p) x) := by
  simp only [SubCone.sConnection, SubCone.sTwisted, SubCone.sCorrector,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    map_smul, map_add, map_sum, F.euler_project]
  rw [Fintype.sum_sum_type]
  simp only [F.eta_drop, smul_zero, sum_const_zero, add_zero]
  congr 2
  refine sum_congr rfl fun e _ => ?_
  rw [H.carry_sEta (SubCone.mainR_gt p).le (SubCone.mainR_gt p).le (F.project p _)
    (H.w_point _) (C.w_point e) le_rfl le_rfl (c (.inl e))
    (F.shift_keep _ (SubCone.mainR_gt p).le e), F.enter, AddMonoidHom.comp_apply,
    Function.comp_apply]

lemma kill (c : S ⊕ T → padicValSubring p) {A : Type} (Q : Model (C.D (c ∘ Sum.inl)) A) (j : J) (x) :
    Q.project (F.project p (mainR p) ((H.D c).act j x)) = 0 := by
  change Q.project (F.project p (mainR p)
    (H.sConnection (mainR p) (SubCone.mainR_gt p).le c (H.coord j) x)) = 0
  rw [F.connection_pass]
  rcases F.axis j with h | ⟨i, hi⟩
  · have he : (H.coord j).comp F.ins = 0 := AddMonoidHom.ext h
    have h0 : C.sConnection (mainR p) (SubCone.mainR_gt p).le (c ∘ Sum.inl) 0
        (F.project p (mainR p) x) = 0 := by
      have heu : C.sEuler p (mainR p) 0 = 0 := by
        apply eq_points; intro m
        rw [SubCone.sEuler_pt, AddMonoidHom.zero_apply, Int.cast_zero, zero_smul]; rfl
      simp [SubCone.sConnection, SubCone.sTwisted, SubCone.sCorrector, heu]
    rw [he, h0, map_zero]
  · have he : (H.coord j).comp F.ins = C.coord i := AddMonoidHom.ext hi
    rw [he]
    exact Q.kill i _

lemma alpha_pass (c : S ⊕ T → padicValSubring p) (x) :
    F.project p (mainR p) (H.alpha c x) =
      C.alpha (c ∘ Sum.inl) (F.project p (mainR p) x) := by
  apply WeightedC0.ext; intro m
  have h := DFunLike.congr_fun (F.split_project c (H.shrink p x)) (p • m)
  have e : F.project p (auxR p) (H.shrink p x) = C.shrink p (F.project p (mainR p) x) := by
    apply WeightedC0.ext; intro i; rfl
  rw [e] at h
  change H.sSplitOp c (H.shrink p x) (F.ins (p • m)) = _ at h
  rw [map_nsmul] at h
  exact h

lemma iterate_pass (c : S ⊕ T → padicValSubring p) (d : ℕ) (x) :
    F.project p (mainR p) (H.iterate c d x) =
      C.iterate (c ∘ Sum.inl) d (F.project p (mainR p) x) := by
  induction d with
  | zero => rw [SubCone.iterate, SubCone.iterate, one_apply_eq_self, one_apply_eq_self]
  | succ d ih =>
    rw [SubCone.iterate, SubCone.iterate, mul_apply_eq_comp, mul_apply_eq_comp, alpha_pass, ih]
    rfl

theorem trace_projection (F : SubFace C H) (c : S ⊕ T → padicValSubring p) {d : ℕ}
    (hc : c ^ (p ^ d) = c) {A B : Type} [Fintype A] [Fintype B]
    (N : Model (H.D c) B) (Q : Model (C.D (c ∘ Sum.inl)) A) :
    ∃ π : (B → ℂ_[p]) →ₗ[ℂ_[p]] (A → ℂ_[p]), Function.Surjective π ∧
      ∀ x, π (N.induced (H.iterate c d) x) =
        Q.induced (C.iterate (c ∘ Sum.inl) d) (π x) := by
  have hc' : (c ∘ Sum.inl) ^ (p ^ d) = c ∘ Sum.inl := by
    funext e; exact congrFun hc (.inl e)
  exact N.trace_cover Q (F.project p (mainR p))
    (H.iter_transports c hc) (C.iter_transports (c ∘ Sum.inl) hc')
    (F.kill c Q) (F.surj p (mainR p)) (F.iterate_pass c d)

end SubFace

end SubFaceDef

end F3bgcFourCorner
