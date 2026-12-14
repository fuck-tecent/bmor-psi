import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsToricBasis
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkFrobeniusOp

/- Descent and the Dwork trace formula on the cone. Passing through the
logarithmic operators leaves the signed power traces of one finite matrix
for every extension degree. -/

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open Filter Topology

variable {ι J : Type} [Fintype J] {p m : ℕ} [Fact p.Prime] {e : J → Lat ι} {r t : ℝ}

def cut (h : t ≤ r) : Tor p e r →L[ℂ_[p]] Tor p e t :=
  weightInclusionCLM (C:=1) zero_le_one fun x => by
    rw [one_mul]
    exact rad_le h _

lemma cut_ket (h : t ≤ r) (x : sat e) : cut (p:=p) h (ket x) = ket x :=
  WeightedC0.ext fun _ => rfl

lemma cut_nuclear [Fintype ι] (h : t < r) : IsNuclear (cut (p:=p) (e:=e) h.le) := by
  apply isNuclear_weightInclusionCLM
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have ht : Tendsto (fun x : sat e => ((p:ℝ)^(t-r))^(height x)) cofinite (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg hp (sub_neg.mpr h))).comp (tendsto_height e)
  refine ht.congr fun x => ?_
  rw [weight, weight, dworkRadius_val, dworkRadius_val, ← Real.rpow_natCast,
    ← Real.rpow_mul hp0.le, ← Real.rpow_sub hp0]
  congr 1
  ring

lemma multiple_inj (hm : 0 < m) : Function.Injective (fun x : sat e => m • x) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hh : m • x.val i = m • y.val i := congrArg (fun z : sat e => z.val i) h
  rw [nsmul_eq_mul, nsmul_eq_mul] at hh
  exact mul_left_cancel₀ (by positivity : (m:ℤ) ≠ 0) hh

lemma pick_weight (hm : 0 < m) (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r) (x : sat e) :
    rad p t (height x) ≤ rad p r m * rad p r (height (m • x)) := by
  apply (rad_le ht _).trans
  rw [← rad_mul, ← rad_add, add_comm m]
  exact rad_mono hr (height_lower hm x)

def pickFun (hm : 0 < m) (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r) (f : Tor p e r) :
    Tor p e t :=
        { toFun := fun x => f (m • x)
          tendsto_zero := by
            have h : Tendsto (fun x : sat e => rad p r m * (‖f (m • x)‖ *
                rad p r (height (m • x)))) cofinite (𝓝 0) := by
              have he := (f.tendsto_zero.comp
                (multiple_inj hm).tendsto_cofinite).const_mul (rad p r m)
              rw [mul_zero] at he
              exact he
            refine squeeze_zero (fun x => mul_nonneg (norm_nonneg _) (rad_pos _ _ _).le)
              (fun x => ?_) h
            exact (mul_le_mul_of_nonneg_left (pick_weight hm hr ht x)
              (norm_nonneg _)).trans_eq (mul_left_comm _ _ _) }

def pickLin (hm : 0 < m) (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r) :
    Tor p e r →ₗ[ℂ_[p]] Tor p e t where
  toFun := pickFun hm hr ht
  map_add' _ _ := WeightedC0.ext fun _ => rfl
  map_smul' _ _ := WeightedC0.ext fun _ => rfl

def pick (hm : 0 < m) (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r) :
    Tor p e r →L[ℂ_[p]] Tor p e t :=
  (pickLin hm hr ht).mkContinuous
    (rad p r m) (fun f => by
      apply (WeightedC0.norm_le_iff (mul_nonneg (rad_pos _ _ _).le (norm_nonneg _))).mpr
      intro x
      change ‖f (m • x)‖ * rad p t (height x) ≤ _
      rw [mul_comm (rad p r m)]
      apply (mul_le_mul_of_nonneg_left (pick_weight hm hr ht x) (norm_nonneg _)).trans
      rw [mul_comm (rad p r m), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (WeightedC0.term_le_norm f _) (rad_pos _ _ _).le)

lemma pick_at (hm : 0 < m) (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r)
    (f : Tor p e r) (x : sat e) : pick hm hr ht f x = f (m • x) := rfl


lemma pick_ket (hm : 0 < m) (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r)
    (x : sat e) : pick (p:=p) hm hr ht (ket (m • x)) = ket x := by
  classical
  apply WeightedC0.ext
  intro y
  rw [pick_at, ket_apply, ket_apply]
  exact if_congr (multiple_inj hm).eq_iff rfl rfl

lemma pick_zero (hm : 0 < m) (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r)
    (x : sat e) (hx : ¬ ∃ y, m • y = x) :
    pick (p:=p) hm hr ht (ket x) = 0 := by
  classical
  apply WeightedC0.ext
  intro y
  rw [pick_at, ket_apply, ite_eq_right (show m • y ≠ x from fun he => hx ⟨y,he⟩)]
  rfl

lemma divide_sum (hm : 0 < m) {x y z : sat e} (h : m • y = m • x + z) :
    ∃ w, m • w = z := by
  have he : m • (y.val - x.val) = z.val := by
    rw [smul_sub]
    exact sub_eq_iff_eq_add'.mpr (congrArg Subtype.val h)
  have hw : y.val - x.val ∈ sat e :=
    sat_down hm (he.symm ▸ z.property)
  exact ⟨⟨_,hw⟩,Subtype.ext he⟩

lemma pick_trans (hm : 0 < m) (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r) (ht0 : 0 ≤ t)
    (x : sat e) (f : Tor p e r) :
    pick hm hr ht (transOp hr (m • x) f) = transOp ht0 x (pick hm hr ht f) := by
  suffices h : (pick (p:=p) hm hr ht).comp (transOp hr (m • x)) =
      (transOp ht0 x).comp (pick hm hr ht) from DFunLike.congr_fun h f
  apply by_ket
  intro z
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, transOp_ket]
  by_cases hz : ∃ y, m • y = z
  · obtain ⟨y,rfl⟩ := hz
    rw [← smul_add, pick_ket, pick_ket, transOp_ket]
  rw [pick_zero _ _ _ z hz, map_zero, pick_zero]
  rintro ⟨y,hy⟩
  exact hz (divide_sum hm hy)

lemma pick_euler (hm : 0 < m) (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r)
    (i : ι) (f : Tor p e r) :
    pick hm hr ht (euler i f) = (m:ℂ_[p]) • euler i (pick hm hr ht f) := by
  apply WeightedC0.ext
  intro x
  rw [pick_at, euler_coeff, WeightedC0.smul_apply, euler_coeff, pick_at,
    show (m • x).val i = m • x.val i from rfl, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
    mul_assoc]

lemma cut_euler (h : t ≤ r) (i : ι) (f : Tor p e r) : cut h (euler i f) = euler i (cut h f) :=
  WeightedC0.ext fun _ => rfl
end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace

variable {ι J : Type} [Fintype J] {p n m : ℕ} [Fact p.Prime] {e : J → Lat ι} {r t : ℝ}

lemma cut_trans (hr : 0 ≤ r) (ht : 0 ≤ t) (h : t ≤ r)
    (x : sat e) (f : Tor p e r) :
    cut h (transOp hr x f) = transOp ht x (cut h f) := by
  suffices he : (cut (p:=p) h).comp (transOp hr x) = (transOp ht x).comp (cut h) from
    DFunLike.congr_fun he f
  apply by_ket
  intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, transOp_ket, cut_ket,
    cut_ket, transOp_ket]

def atSeries (f : Tor p e r) : EndTor p e r →L[ℂ_[p]] Tor p e r :=
  ContinuousLinearMap.apply ℂ_[p] _ f

lemma cut_subst (τ : Fin n ≃ J) (c : J → padicValSubring p) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : t ≤ r) (F : DworkSpace p n r) (f : Tor p e r) :
    cut h (substOp e τ c hr F f) = substOp e τ c ht (restrict h F) (cut h f) := by
  suffices he : (cut h).comp ((atSeries f).comp (substOp e τ c hr)) =
      (atSeries (cut h f)).comp ((substOp e τ c ht).comp (restrictCLM h)) from
    DFunLike.congr_fun he F
  apply clm_eq_of_monomial
  intro v
  change cut h (substOp e τ c hr (monomial v 1) f) =
    substOp e τ c ht (restrict h (monomial v 1)) (cut h f)
  rw [restrict_monomial, substOp_unit, substOp_unit, smul_apply, smul_apply, map_smul, cut_trans]

def rawFrob (hm : 0 < m) :
    DworkSpace p n ((m:ℝ)*r) →L[ℂ_[p]] DworkSpace p n r :=
  (dworkFrob m hm).toLinearMap.mkContinuous 1 fun f => by
    rw [one_mul]
    exact (norm_dworkFrob m hm f).le

lemma rawFrob_monomial (hm : 0 < m) (a : Fin n → ℕ) :
    dworkFrob m hm (monomial a 1) = (monomial (m • a) 1 : DworkSpace p n r) := by
  apply DworkSpace.ext
  intro b
  rw [coeff_dworkFrob, coeff_monomial, coeff_monomial]
  by_cases h : b = m • a
  · subst b
    simp only [Pi.smul_apply, smul_eq_mul, Nat.dvd_mul_right, implies_true, Nat.mul_div_cancel_left _ hm,
      ite_true]
  rw [ite_eq_right h]
  split_ifs with hb ht
  · exfalso
    apply h
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← congrFun ht i]
    exact (Nat.mul_div_cancel' (hb i)).symm
  all_goals rfl

def cPower (c : J → padicValSubring p) (m : ℕ) : J → padicValSubring p :=
  fun j => c j ^ m

omit [Fintype J] in
lemma powers_coeffLift (τ : Fin n ≃ J) (c : J → padicValSubring p) (v : Fin n → ℕ) (m : ℕ) :
    powers (coeffLift c ∘ τ) (m • v) = powers (coeffLift (cPower c m) ∘ τ) v := by
  rw [powers_scale]
  simp only [coeffLift, Function.comp_def, cPower, map_pow]

lemma pick_subst (τ : Fin n ≃ J) (c : J → padicValSubring p) (hm : 0 < m)
    (hr : 0 ≤ r) (ht : t ≤ (m:ℝ)*r) (ht0 : 0 ≤ t)
    (F : DworkSpace p n ((m:ℝ)*r)) (f : Tor p e r) :
    pick hm hr ht (substOp e τ c hr (dworkFrob m hm F) f) =
      substOp e τ (cPower c m) ht0 (restrict ht F) (pick hm hr ht f) := by
  suffices he : (pick hm hr ht).comp
      ((atSeries f).comp ((substOp e τ c hr).comp (rawFrob hm))) =
      (atSeries (pick hm hr ht f)).comp
        ((substOp e τ (cPower c m) ht0).comp (restrictCLM ht)) from DFunLike.congr_fun he F
  apply clm_eq_of_monomial
  intro v
  change pick hm hr ht (substOp e τ c hr (dworkFrob m hm (monomial v 1)) f) =
    substOp e τ (cPower c m) ht0 (restrict ht (monomial v 1)) (pick hm hr ht f)
  rw [rawFrob_monomial, restrict_monomial, substOp_unit, substOp_unit, smul_apply, smul_apply,
    map_smul, powers_coeffLift, shiftIdx_scale, pick_trans]

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace

variable {ι J : Type} [Fintype J] {p n d : ℕ} [Fact p.Prime] {e : J → Lat ι}

lemma small_big : dworkC p < bigR p :=
  lt_mul_of_one_lt_left dworkC_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma radQ (p d : ℕ) [Fact p.Prime] : dworkCQ p d < bigR p :=
  (dworkCQ_le_dworkC p d).trans_lt small_big

lemma powQ (p : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    bigR p ≤ (↑(p^d) : ℝ) * dworkCQ p d := (pow_mul_dworkCQ p hd).symm.le

lemma pow_pos_p (p d : ℕ) [Fact p.Prime] : 0 < p^d := Nat.pow_pos (Fact.out : p.Prime).pos

def descent (e : J → Lat ι) (τ : Fin n ≃ J) (c : J → padicValSubring p)
    (hd : 1 ≤ d) (F : DworkSpace p n (dworkCQ p d)) : EndTor p e (bigR p) :=
  (pick (pow_pos_p p d) (dworkCQ_pos p d).le (powQ p hd)).comp
    ((substOp e τ c (dworkCQ_pos p d).le F).comp (cut (radQ p d).le))

def phiOp (e : J → Lat ι) (τ : Fin n ≃ J) (c : J → padicValSubring p) (hd : 1 ≤ d) :
    EndTor p e (bigR p) :=
  descent e τ c hd (dworkThetaSeriesQ p n 1 d)

variable (e) (τ : Fin n ≃ J) (c : J → padicValSubring p)

lemma descent_nuclear [Fintype ι] (hd : 1 ≤ d) (F : DworkSpace p n (dworkCQ p d)) :
    IsNuclear (descent e τ c hd F) :=
  ((cut_nuclear (radQ p d)).comp_left _).comp_left _

lemma phi_nuclear [Fintype ι] (hd : 1 ≤ d) : IsNuclear (phiOp e τ c hd) :=
  descent_nuclear e τ c hd _

lemma descent_apply (hd : 1 ≤ d) (F : DworkSpace p n (dworkCQ p d)) (x : Room p e) :
    descent e τ c hd F x =
      pick (pow_pos_p p d) (dworkCQ_pos p d).le (powQ p hd)
        (substOp e τ c (dworkCQ_pos p d).le F (cut (radQ p d).le x)) := rfl

lemma phi_one (x : Room p e) :
    phiOp e τ c (le_refl 1) x = pick (Fact.out : p.Prime).pos dworkC_pos.le
        (le_refl (bigR p)) (substOp e τ c dworkC_pos.le
          (dworkThetaSeries dworkC_lt_inv_sub_one 1) (cut small_big.le x)) := by
  apply WeightedC0.ext
  intro i
  rw [phiOp, descent_apply, pick_at, pow_one]
  rfl

lemma restrict_back {s t : ℝ} (hs : s ≤ t) (ht : t ≤ s)
    (F : DworkSpace p n s) : restrict hs (restrict ht F) = F := DworkSpace.ext fun _ => rfl

lemma split_pick (hd : 1 ≤ d) (f : Tor p e (dworkCQ p (d+1))) :
    pick (pow_pos_p p (d+1)) (dworkCQ_pos p (d+1)).le (powQ p (Nat.succ_pos _)) f =
    pick (pow_pos_p p d) (dworkCQ_pos p d).le (powQ p hd)
      (pick (Fact.out : p.Prime).pos (dworkCQ_pos p (d+1)).le
        (p_mul_dworkCQ_succ p hd).symm.le f) := by
  apply WeightedC0.ext
  intro i
  rw [pick_at, pick_at, pick_at, pow_succ', mul_smul]

lemma phi_succ (hd : 1 ≤ d) (x : Room p e) :
    phiOp e τ c (Nat.succ_pos d) x =
      phiOp e τ (cPower c p) hd (phiOp e τ c (le_refl 1) x) := by
  rw [phiOp, descent_apply, dworkThetaSeriesQ_succ p n 1 hd, substOp_mul, mul_apply_eq_comp,
    split_pick _ hd, pick_subst _ _ _ _ _ (dworkCQ_pos p d).le, restrict_back,
    phi_one, phiOp, descent_apply]
  have ht : cut (radQ p (d+1)).le x =
      cut (dworkCQ_le_dworkC p (d+1)) (cut small_big.le x) := WeightedC0.ext fun _ => rfl
  rw [ht, ← cut_subst τ c dworkC_pos.le]
  rfl


lemma phi_succ_mul (hd : 1 ≤ d) :
    phiOp e τ c (Nat.succ_pos d) = phiOp e τ (cPower c p) hd * phiOp e τ c (le_refl 1) :=
  ContinuousLinearMap.ext (phi_succ e τ c hd)

omit [Fintype J] in
lemma cPower_iter (a b : ℕ) : cPower (cPower c a) b = cPower c (a*b) := by
  funext i
  rw [cPower, cPower, cPower, pow_mul]

lemma phi_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    phiOp e τ c (show 1 ≤ a+b by omega) =
      phiOp e τ (cPower c (p^b)) ha * phiOp e τ c hb := by
  induction b,hb using Nat.le_induction generalizing c with
  | base => rw [pow_one]; exact phi_succ_mul e τ c ha
  | succ b hb ih =>
    rw [phi_succ_mul _ _ _ (show 1 ≤ a+b by omega), ih, phi_succ_mul _ _ _ hb,
      cPower_iter, pow_succ', mul_assoc]

lemma phi_iterate (hd : 1 ≤ d) (hc : cPower c (p^d) = c) {k : ℕ} (hk : 1 ≤ k) :
    phiOp e τ c hd ^ k = phiOp e τ c (show 1 ≤ d*k from Nat.mul_pos hd hk) := by
  induction k,hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ, ih]
    have he := phi_add e τ c (show 1 ≤ d*k from Nat.mul_pos hd hk) hd
    rw [hc] at he
    rw [← he]
end KmsFkm.Toric

end
end

section
open Finset hiding sum_apply
open Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace

variable {ι J : Type} [Fintype J] {p n d : ℕ} [Fact p.Prime] {r t : ℝ}
  (e : J → Lat ι) (τ : Fin n ≃ J)

def thetaP (p n : ℕ) [Fact p.Prime] : DworkSpace p n (dworkC p) :=
  dworkThetaSeries dworkC_lt_inv_sub_one 1

lemma little_lt : dworkC p < (p:ℝ)/((p:ℝ)-1) := small_big.trans big_lt

omit [Fintype J] in
lemma etaVec_restrict (h : t ≤ r) (hr : r < (p:ℝ)/((p:ℝ)-1)) (i : ι) :
    restrict h (etaVec e τ hr i) = etaVec e τ (h.trans_lt hr) i := by
  rw [etaVec, etaVec, map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, restrict_etaElem]

omit [Fintype J] in
lemma delta_theta (i : ι) :
    deltaOp e τ i (thetaP p n) =
      (etaVec e τ little_lt i - (p:ℂ_[p]) •
        dworkFrob p (Fact.out : p.Prime).pos (etaVec e τ p_mul_dworkC_lt i)) * thetaP p n := by
  rw [deltaOp, sum_apply, etaVec, etaVec, map_sum, smul_sum,
    ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [smul_apply, thetaP, eulerOp_dworkThetaSeries, Units.val_one, Int.cast_one, one_smul,
    map_smul, smul_comm (p:ℂ_[p]), ← smul_sub, smul_mul_assoc]

variable (c : J → padicValSubring p)

lemma twist_theta (i : ι) (x : Tor p e (dworkC p)) :
    substOp e τ c dworkC_pos.le (thetaP p n) (twist e τ c dworkC_pos.le little_lt i x) =
      euler i (substOp e τ c dworkC_pos.le (thetaP p n) x) +
      (p:ℂ_[p]) • substOp e τ c dworkC_pos.le
        (dworkFrob p (Fact.out : p.Prime).pos (etaVec e τ p_mul_dworkC_lt i))
        (substOp e τ c dworkC_pos.le (thetaP p n) x) := by
  have he := euler_subst e τ c dworkC_pos.le i (thetaP p n)
  rw [delta_theta, substOp_mul, map_sub, map_smul, sub_mul, smul_mul_assoc] at he
  let S := substOp e τ c (dworkC_pos (p:=p)).le
  have hh : S (thetaP p n) * twist e τ c dworkC_pos.le little_lt i =
      euler i * S (thetaP p n) + (p:ℂ_[p]) •
        (S (dworkFrob p (Fact.out : p.Prime).pos (etaVec e τ p_mul_dworkC_lt i)) * S (thetaP p n)) := by
    dsimp only [S]
    rw [twist, mul_add, he, (substOp_comm e τ c dworkC_pos.le (thetaP p n) _).eq]
    abel
  exact DFunLike.congr_fun hh x

lemma cut_twist (h : t ≤ r) (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : r < (p:ℝ)/((p:ℝ)-1))
    (i : ι) (x : Tor p e r) :
    cut h (twist e τ c hr hu i x) = twist e τ c ht (h.trans_lt hu) i (cut h x) := by
  rw [twist, twist, add_apply, map_add, cut_euler, cut_subst _ _ _ ht, etaVec_restrict, add_apply]


lemma pick_twist_theta (i : ι) (x : Tor p e (dworkC p)) :
    pick (Fact.out : p.Prime).pos dworkC_pos.le (le_refl ((p:ℝ)*dworkC p))
        (substOp e τ c dworkC_pos.le (thetaP p n) (twist e τ c dworkC_pos.le little_lt i x)) =
      (p:ℂ_[p]) • twist e τ (cPower c p) big_pos.le big_lt i
        (pick (Fact.out : p.Prime).pos dworkC_pos.le (le_refl ((p:ℝ)*dworkC p))
          (substOp e τ c dworkC_pos.le (thetaP p n) x)) := by
  rw [twist_theta, map_add, map_smul, pick_euler,
    pick_subst _ _ _ _ _ (show 0 ≤ (p:ℝ)*dworkC p from big_pos.le), etaVec_restrict,
    ← smul_add]
  rfl

lemma phi_one_twist (i : ι) (x : Room p e) :
    phiOp e τ c (le_refl 1) (twist e τ c big_pos.le big_lt i x) =
      (p:ℂ_[p]) • twist e τ (cPower c p) big_pos.le big_lt i
        (phiOp e τ c (le_refl 1) x) := by
  rw [phi_one, phi_one, cut_twist _ _ _ _ dworkC_pos.le]
  exact pick_twist_theta e τ c i (cut small_big.le x)

lemma phi_one_diff (i : ι) (x : Room p e) :
    phiOp e τ c (le_refl 1) (diffOp e τ c i x) =
      (p:ℂ_[p]) • diffOp e τ (cPower c p) i (phiOp e τ c (le_refl 1) x) := by
  rw [diffOp, smul_apply, map_smul, phi_one_twist, diffOp, smul_apply, smul_comm]

lemma phi_diff (hd : 1 ≤ d) (i : ι) (x : Room p e) :
    phiOp e τ c hd (diffOp e τ c i x) =
      (p:ℂ_[p])^d • diffOp e τ (cPower c (p^d)) i (phiOp e τ c hd x) := by
  induction d,hd using Nat.le_induction generalizing c x with
  | base => rw [pow_one, pow_one, phi_one_diff]
  | succ d hd ih =>
    rw [phi_succ _ _ _ hd, phi_one_diff, map_smul, ih, cPower_iter, phi_succ _ _ _ hd,
      smul_smul, pow_succ', pow_succ']
end KmsFkm.Toric

end
end

section
open Finset hiding sum_apply
open Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open WeightedC0 hiding sum_apply

variable {ι J S : Type} [Fintype J] [Fintype ι] {p : ℕ} [Fact p.Prime]
  {e : J → Lat ι} {v : S → sat (cols e)}

abbrev Chart (p : ℕ) [Fact p.Prime] (v : S → sat (cols e)) :=
  Frame p v (bigR p) ≃L[ℂ_[p]] Room p e

def top (E : Chart p v) (x : Room p e) (s : S) : ℂ_[p] := E.symm x (s,0)

def topCoord (E : Chart p v) (s : S) : Room p e →L[ℂ_[p]] ℂ_[p] :=
  (coordCLM (s,0)).comp E.symm.toContinuousLinearMap

lemma top_ket (E : Chart p v) [DecidableEq S] (s t : S) :
    top E (E (ket (s,0))) t = if t = s then 1 else 0 := by
  classical
  rw [top, E.symm_apply_apply, ket_apply]
  simp

lemma top_onto [Fintype S] (E : Chart p v) : Function.Surjective (top E) := by
  classical
  intro f
  refine ⟨E (∑ s, f s • ket (s,0)),funext fun i => ?_⟩
  rw [top, E.symm_apply_apply, WeightedC0.sum_apply, sum_eq_single_of_mem i (mem_univ i),
    WeightedC0.smul_apply, ket, single_apply_same, mul_one]
  exact fun j _ hj => by
    rw [WeightedC0.smul_apply, ket, single_apply_ne
      (show (i,(0:ι → ℕ)) ≠ (j,0) by simp [Ne.symm hj]), mul_zero]

variable [DecidableEq ι] {D : ι → EndTor p e (bigR p)} {E : Chart p v}

omit [Fintype ι] in
lemma unit_nonzero (i : ι) (a : ι → ℕ) : Pi.single i 1 + a ≠ 0 := by
  intro h
  have := congrFun h i
  rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
  omega

lemma Ladder.lower (h : Ladder v D E) (i : ι) (x : Room p e) (s : S) (a : ι → ℕ) :
    E.symm (D i x) (s,Pi.single i 1 + a) = E.symm x (s,a) := by
  classical
  suffices he : (coordCLM (s,Pi.single i 1 + a)).comp
      (E.symm.toContinuousLinearMap.comp ((D i).comp E.toContinuousLinearMap)) =
      (coordCLM (s,a) : Frame p v (bigR p) →L[ℂ_[p]] ℂ_[p]) by
    have hh := DFunLike.congr_fun he (E.symm x)
    change E.symm (D i (E (E.symm x))) (s,Pi.single i 1 + a) = _ at hh
    rw [E.apply_symm_apply] at hh
    exact hh
  apply by_ket
  rintro ⟨t,b⟩
  change E.symm (D i (E (ket (t,b)))) (s,Pi.single i 1 + a) =
    (ket (dx:=ord v) (p:=p) (r:=bigR p) (t,b)) (s,a)
  rw [← h i t b, E.symm_apply_apply, ket_apply, ket_apply]
  simp

lemma Ladder.top_zero (h : Ladder v D E) (i : ι) (x : Room p e) (s : S) :
    top E (D i x) s = 0 := by
  classical
  suffices he : (topCoord E s).comp ((D i).comp E.toContinuousLinearMap) = 0 by
    have hh := DFunLike.congr_fun he (E.symm x)
    change top E (D i (E (E.symm x))) s = 0 at hh
    rwa [E.apply_symm_apply] at hh
  apply by_ket
  rintro ⟨t,b⟩
  change top E (D i (E (ket (t,b)))) s = 0
  rw [← h i t b, top, E.symm_apply_apply, ket, single_apply_ne]
  exact fun he => unit_nonzero i b (congrArg Prod.snd he.symm)

lemma Ladder.factor [Fintype S] (h : Ladder v D E) (L : Room p e →L[ℂ_[p]] ℂ_[p])
    (hL : ∀ i x, L (D i x) = 0) (x : Room p e) :
    L x = ∑ s, L (E (ket (s,0))) * top E x s := by
  classical
  let F : Room p e →L[ℂ_[p]] ℂ_[p] := ∑ s, L (E (ket (s,0))) • topCoord E s
  suffices he : L.comp E.toContinuousLinearMap = F.comp E.toContinuousLinearMap by
    have hh := DFunLike.congr_fun he (E.symm x)
    change L (E (E.symm x)) = F (E (E.symm x)) at hh
    rw [E.apply_symm_apply] at hh
    rw [hh]
    exact sum_apply _ _ _
  apply by_ket
  rintro ⟨t,b⟩
  change L (E (ket (t,b))) = F (E (ket (t,b)))
  rw [show F = _ from rfl, sum_apply]
  by_cases hb : b = 0
  · subst b
    change _ = ∑ s, L (E (ket (s,0))) * top E (E (ket (t,0))) s
    simp [top_ket]
  obtain ⟨i,a,rfl⟩ := step_cases hb
  rw [h, hL]
  symm
  apply sum_eq_zero
  intro s _
  change _ * top E _ s = 0
  rw [h.top_zero, mul_zero]

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open Matrix

variable {ι J S κ H T' : Type} [Fintype J] [Fintype ι] [Fintype H] [Fintype κ]
  {p : ℕ} [Fact p.Prime] {e : J → Lat ι} {v : S → sat (cols e)}
  {g : H → Lat κ} {w : T' → sat (cols g)}

def induce (E : Chart p v) (F : Chart p w) (A : Room p e →L[ℂ_[p]] Room p g) :
    Matrix T' S ℂ_[p] :=
  Matrix.of fun i j => top F (A (E (ket (j,0)))) i

def Scales (D : ι → EndTor p e (bigR p)) (A : EndTor p e (bigR p)) (q : ℂ_[p]) : Prop :=
  ∀ i x, A (D i x) = q • D i (A x)

variable [Fintype S] [DecidableEq ι] {D : ι → EndTor p e (bigR p)} {E : Chart p v}
  {A : EndTor p e (bigR p)} {q : ℂ_[p]}

lemma Ladder.descend (h : Ladder v D E) (F : Chart p w)
    (B : Room p e →L[ℂ_[p]] Room p g)
    (hB : ∀ i x t, top F (B (D i x)) t = 0) (x : Room p e) :
    top F (B x) = induce E F B *ᵥ top E x := by
  funext t
  exact h.factor ((topCoord F t).comp B) (fun i z => hB i z t) x

lemma Ladder.induce_apply (h : Ladder v D E) (ha : Scales D A q) (x : Room p e) :
    top E (A x) = induce E E A *ᵥ top E x := by
  apply h.descend
  intro i z t
  rw [ha]
  change topCoord E t _ = 0
  rw [map_smul, show topCoord E t (D i (A z)) = 0 from h.top_zero i _ t,smul_zero]

lemma Ladder.induce_pow [DecidableEq S] (h : Ladder v D E) (ha : Scales D A q)
    (x : Room p e) (k : ℕ) :
    top E ((A^k) x) = (induce E E A)^k *ᵥ top E x := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_mulVec]
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, h.induce_apply ha, ih, mulVec_mulVec]

omit [Fintype S] in
lemma Ladder.diag (h : Ladder v D E) (ha : Scales D A q) (s : S) (a : ι → ℕ) :
    E.symm (A (E (ket (s,a)))) (s,a) = q^mass a * induce E E A s s := by
  induction a using multi_induction with
  | zero =>
    rw [mass_zero, pow_zero, one_mul]
    rfl
  | step i a ih =>
    rw [h, ha, map_smul, WeightedC0.smul_apply, h.lower, ih,
      mass_add, mass_single, pow_add, pow_one, mul_assoc]

omit [Fintype ι] [Fintype S] [DecidableEq ι] in
lemma Scales.pow (ha : Scales D A q) (k : ℕ) : Scales D (A^k) (q^k) := by
  intro i x
  induction k with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self, one_smul]
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, map_smul, ha,
      smul_smul, mul_comm]

lemma Ladder.induce_matrix_pow [DecidableEq S] (h : Ladder v D E)
    (ha : Scales D A q) (k : ℕ) :
    induce E E (A^k) = (induce E E A)^k := by
  apply Matrix.ext
  intro i j
  have he : top E (E (ket (j,0))) = Pi.single j 1 := by
    funext t
    rw [top_ket, Pi.single_apply]
  have hh := h.induce_pow ha (E (ket (j,0))) k
  rw [he, mulVec_single_one] at hh
  exact congrFun hh i

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open Matrix Filter Topology

variable {ι S : Type} [Fintype S] [Fintype ι] [DecidableEq ι]
  {p : ℕ} [Fact p.Prime]

def cubes (S ι : Type) [Fintype S] [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Finset (S × (ι → ℕ)) := univ ×ˢ Fintype.piFinset (fun _ => range n)

lemma cubes_top (S ι : Type) [Fintype S] [Fintype ι] [DecidableEq ι] :
    Tendsto (cubes S ι) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro i j hij x hx
    simp only [cubes, mem_product, mem_univ, true_and, Fintype.mem_piFinset, mem_range] at hx ⊢
    exact fun k => (hx k).trans_le hij
  rintro ⟨s,a⟩
  refine ⟨univ.sup a+1,?_⟩
  simp only [cubes, mem_product, mem_univ, true_and, Fintype.mem_piFinset, mem_range]
  exact fun i => Nat.lt_succ_of_le (le_sup (f:=a) (mem_univ i))

lemma geom_trace {f : S × (ι → ℕ) → ℂ_[p]} {q : ℂ_[p]} (hq : ‖q‖ < 1)
    (b : S → ℂ_[p]) (hf : Summable f)
    (he : ∀ s a, f (s,a) = q^mass a * b s) :
    ∑' i, f i = (1-q)⁻¹ ^ Fintype.card ι * ∑ s, b s := by
  have h := hf.hasSum.comp (cubes_top S ι)
  have hg := ((hasSum_geometric_of_norm_lt_one hq).tendsto_sum_nat.pow
    (Fintype.card ι)).mul_const (∑ s, b s)
  apply tendsto_nhds_unique h
  refine hg.congr fun n => ?_
  change (∑ i ∈ range n, q^i) ^ Fintype.card ι * _ = ∑ i ∈ cubes S ι n, f i
  have heq := prod_univ_sum (fun _ : ι => range n) (fun _ i => q^i)
  simp only [prod_const, card_univ, prod_pow_eq_pow_sum] at heq
  rw [heq, mul_sum, cubes, sum_product]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  exact sum_congr rfl fun a _ => (he i a).symm

variable {J : Type} [Fintype J] {e : J → Lat ι} {v : S → sat (cols e)}
  {D : ι → EndTor p e (bigR p)} {E : Chart p v}
  {A : EndTor p e (bigR p)} {q : ℂ_[p]}

lemma Ladder.finite_trace (h : Ladder v D E) (ha : Scales D A q)
    (hu : IsNuclear A) (hq : ‖q‖ < 1) :
    nuclearTrace A = (1-q)⁻¹ ^ Fintype.card ι * (induce E E A).trace := by
  let B := E.symm.toContinuousLinearMap.comp A
  have hb : IsNuclear B := hu.comp_left _
  have he : E.toContinuousLinearMap.comp B = A :=
    ContinuousLinearMap.ext fun x => E.apply_symm_apply (A x)
  have ht := nuclearTrace_comp_comm hb E.toContinuousLinearMap
  rw [he] at ht
  rw [← ht, nuclearTrace_def]
  exact geom_trace hq (fun s => induce E E A s s)
    (hb.comp_right E.toContinuousLinearMap).summable_diag (h.diag ha)

lemma Ladder.finite_pow_trace [DecidableEq S] (h : Ladder v D E) (ha : Scales D A q)
    (hu : IsNuclear A) (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (q^k - 1) ^ Fintype.card ι * nuclearTrace (A^k) =
      (-1:ℂ_[p]) ^ Fintype.card ι * ((induce E E A)^k).trace := by
  have hk' : ‖q^k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have hn : 1-q^k ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [← he, norm_one] at hk'
    exact lt_irrefl _ hk')
  rw [h.finite_trace (ha.pow k) (hu.pow hk) hk', h.induce_matrix_pow ha, ← mul_assoc,
    ← mul_pow, show q^k - 1 = -1 * (1-q^k) by ring, mul_assoc, mul_inv_cancel₀ hn, mul_one]

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {ι J K : Type} [Field K] {p d m : ℕ} [Fact p.Prime]

def teichMap (p : ℕ) [Fact p.Prime] : AlgebraicClosure (ZMod p) →*₀ ℂ_[p] where
  toFun := teichLift p
  map_mul' := teichLift_mul
  map_one' := teichLift_one
  map_zero' := teichLift_zero

def rootAt {p d m : ℕ} [Fact p.Prime] (x : (FqSubfield p d m)ˣ) : ℂ_[p] :=
  teichLift p (x : FqSubfield p d m).val

lemma rootAt_unit (x : (FqSubfield p d m)ˣ) : ‖rootAt x‖ = 1 :=
  norm_teichLift_eq_one (fun h => x.ne_zero (Subtype.ext h))

lemma zpow_swap (x : K) (a : ℤ) (k : ℕ) : (x^k)^a = (x^a)^k := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

lemma rootAt_sum (hd : 1 ≤ d) (hm : 1 ≤ m) (a : ℤ) :
    ∑ x : (FqSubfield p d m)ˣ, rootAt x ^ a =
      if (↑(p^(d*m)-1 : ℕ) : ℤ) ∣ a then (↑(p^(d*m)-1 : ℕ) : ℂ_[p]) else 0 := by
  let N := p^(d*m)-1
  have hN : 1 ≤ N := by
    have := one_lt_pow₀ (Fact.out : p.Prime).one_lt (Nat.mul_pos hd hm).ne'
    unfold N
    omega
  obtain ⟨ζ,hζ⟩ := exists_isPrimitiveRoot_padicComplex (p:=p) hN
  obtain ⟨u,hu⟩ := exists_teichLift_units_equiv hd hm hζ
  have he (x : (FqSubfield p d m)ˣ) : rootAt x ^ a = (ζ^a)^(u x).val := by
    rw [rootAt, hu, zpow_swap]
  simp_rw [he]
  rw [u.sum_comp (fun i => (ζ^a)^i.val), Fin.sum_univ_eq_sum_range]
  split_ifs with h
  · rw [(hζ.zpow_eq_one_iff_dvd a).mpr h]
    simp
  have h0 : ζ^a ≠ 1 := mt (hζ.zpow_eq_one_iff_dvd a).mp h
  have hz := geom_sum_mul (ζ^a) N
  rw [← zpow_swap, hζ.pow_eq_one, one_zpow, sub_self] at hz
  exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h0)

variable [Fintype ι]

def monVal (v : Lat ι) (x : ι → K) : K := ∏ i, x i ^ v i

def laurent (v : Lat ι) (x : ι → Kˣ) : K := monVal v (fun i => (x i : K))

lemma monVal_add (v w : Lat ι) (x : ι → K) (hx : ∀ i, x i ≠ 0) :
    monVal (v+w) x = monVal v x * monVal w x := by
  simp only [monVal, Pi.add_apply, zpow_add₀ (hx _), prod_mul_distrib]

lemma monVal_scale (k : ℕ) (v : Lat ι) (x : ι → K) :
    monVal (k • v) x = monVal v x ^ k := by
  simp only [monVal, Pi.smul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast, zpow_swap, prod_pow]

lemma monVal_sum [Fintype J] (v : J → Lat ι) (x : ι → K) (hx : ∀ i, x i ≠ 0) :
    monVal (∑ j, v j) x = ∏ j, monVal (v j) x := by
  classical
  induction (univ : Finset J) using Finset.induction_on with
  | empty => simp [monVal]
  | @insert j s hj ih => rw [sum_insert hj, prod_insert hj, monVal_add _ _ _ hx, ih]

lemma rootAt_orthog [DecidableEq ι] (hd : 1 ≤ d) (hm : 1 ≤ m) (v : Lat ι) :
    ∑ x : ι → (FqSubfield p d m)ˣ, monVal v (rootAt ∘ x) =
      if ∀ i, (↑(p^(d*m)-1 : ℕ) : ℤ) ∣ v i then
        (↑(p^(d*m)-1 : ℕ) : ℂ_[p]) ^ Fintype.card ι else 0 := by
  simp only [monVal,Function.comp_apply]
  rw [← Fintype.prod_sum (fun i (x : (FqSubfield p d m)ˣ) => rootAt x ^ v i)]
  split_ifs with h
  · simp only [rootAt_sum hd hm, h, ite_true, prod_const, card_univ]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact prod_eq_zero (mem_univ i) (by rw [rootAt_sum hd hm, ite_eq_right hi])

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace

variable {ι J : Type} [Fintype J] {p n d m : ℕ} [Fact p.Prime] {e : J → Lat ι}

lemma scale_in_sat (hm : 0 < m) (z : sat e) :
    (∃ x : sat e, m • x = z) ↔ ∀ i, (m:ℤ) ∣ z.val i := by
  constructor
  · rintro ⟨x,rfl⟩ i
    exact ⟨x.val i,nsmul_eq_mul _ _⟩
  intro h
  choose x hx using h
  have he : m • x = z.val := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ← hx]
  have hs : x ∈ sat e := sat_down hm (he.symm ▸ z.property)
  exact ⟨⟨x,hs⟩,Subtype.ext he⟩

variable (e) (τ : Fin n ≃ J) (c : J → padicValSubring p)

open scoped Classical in
lemma descent_diag (hd : 1 ≤ d) (v : Fin n → ℕ) (x : sat e) :
    matrixEntry (descent e τ c hd (monomial v 1)) x x =
      if (p^d-1) • x = shiftIdx e τ v then powers (coeffLift c ∘ τ) v else 0 := by
  classical
  change descent e τ c hd (monomial v 1) (ket x) x = _
  rw [descent_apply, pick_at, cut_ket, substOp_unit, smul_apply,
    WeightedC0.smul_apply, transOp_ket, ket_apply]
  have h : p^d • x = shiftIdx e τ v + x ↔ (p^d-1) • x = shiftIdx e τ v := by
    have he : p^d • x = (p^d-1) • x + x := by
      rw [← succ_nsmul, Nat.sub_add_cancel (pow_pos_p _ _)]
    rw [he, add_left_inj]
  simp only [h, mul_ite, mul_one, mul_zero]

lemma descent_monomial [Fintype ι] (hd : 1 ≤ d) (v : Fin n → ℕ) :
    nuclearTrace (descent e τ c hd (monomial v 1)) =
    if ∀ i, (↑(p^d-1 : ℕ) : ℤ) ∣ (shiftIdx e τ v).val i then powers (coeffLift c ∘ τ) v
      else 0 := by
  classical
  have hp : 0 < p^d - 1 := by
    have := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega : d ≠ 0)
    omega
  rw [nuclearTrace_def]
  split_ifs with h
  · obtain ⟨x,hx⟩ := (scale_in_sat hp _).mpr h
    rw [tsum_eq_single x, descent_diag, ite_eq_left hx]
    intro y hy
    rw [descent_diag, ite_eq_right]
    exact fun he => hy (multiple_inj hp (he.trans hx.symm))
  have hz (x : sat e) : matrixEntry (descent e τ c hd (monomial v 1)) x x = 0 := by
    rw [descent_diag, ite_eq_right]
    exact fun he => h ((scale_in_sat hp _).mp ⟨x,he⟩)
  simp only [hz, tsum_zero]

variable [Fintype ι]

def traceFunctional (hd : 1 ≤ d) : DworkSpace p n (dworkCQ p d) →L[ℂ_[p]] ℂ_[p] :=
  let P := pick (e:=e) (p:=p) (pow_pos_p p d) (dworkCQ_pos p d).le (powQ p hd)
  let I := cut (p:=p) (e:=e) (radQ p d).le
  LinearMap.mkContinuous
    { toFun := fun f => nuclearTrace (descent e τ c hd f)
      map_add' := fun f g => by
        rw [← nuclearTrace_add (descent_nuclear e τ c hd f) (descent_nuclear e τ c hd g)]
        congr 1
        apply ContinuousLinearMap.ext
        intro x
        rw [descent_apply, map_add, add_apply, map_add, add_apply, descent_apply, descent_apply]
      map_smul' := fun k f => by
        rw [RingHom.id_apply, smul_eq_mul, ← nuclearTrace_smul]
        congr 1
        apply ContinuousLinearMap.ext
        intro x
        rw [descent_apply, map_smul, smul_apply, map_smul, smul_apply, descent_apply] }
    (‖P‖*‖I‖) (fun f => by
      let G := substOp e τ c (dworkCQ_pos p d).le f
      refine (norm_nuclearTrace_le _).trans ((P.opNorm_comp_le (G.comp I)).trans ?_)
      rw [mul_assoc, mul_comm ‖I‖]
      exact mul_le_mul_of_nonneg_left ((G.opNorm_comp_le I).trans
        (mul_le_mul_of_nonneg_right (substOp_norm _ _ _ _ _) (norm_nonneg _))) (norm_nonneg _))

end KmsFkm.Toric

end
end

section
open Finset hiding sum_apply
open Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace

variable {ι J : Type} [Fintype ι] [Fintype J] {p n d m : ℕ} [Fact p.Prime]
  (e : J → Lat ι) (τ : Fin n ≃ J) (c : J → padicValSubring p)

def sample (x : ι → (FqSubfield p d m)ˣ) (j : Fin n) :=
  coeffLift c (τ j) * monVal (e (τ j)) (rootAt ∘ x)

omit [Fintype J] in
lemma sample_bound (x : ι → (FqSubfield p d m)ˣ) (j : Fin n) :
    ‖sample e τ c x j‖ ≤ (p:ℝ)^dworkCQ p (d*m) := by
  rw [sample, norm_mul]
  have h : ‖monVal (e (τ j)) (rootAt ∘ x)‖ = 1 := by
    simp only [monVal, norm_prod, norm_zpow, Function.comp_apply, rootAt_unit, one_zpow,
      prod_const_one]
  rw [h, mul_one]
  exact le_trans (show ‖coeffLift c (τ j)‖ ≤ 1 from (c _).property)
    (Real.one_le_rpow (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (dworkCQ_pos _ _).le)

lemma sample_pow (x : ι → (FqSubfield p d m)ˣ) (a : Fin n → ℕ) :
    ∏ j, sample e τ c x j ^ a j =
    powers (coeffLift c ∘ τ) a * monVal (shiftIdx e τ a).val (rootAt ∘ x) := by
  have he : (shiftIdx e τ a).val = ∑ j, a j • e (τ j) := by
    change (sat e).subtype _ = _
    rw [shiftIdx, map_sum]
    exact sum_congr rfl fun _ _ => rfl
  have hx : ∀ i, (rootAt ∘ x) i ≠ 0 := fun i => norm_ne_zero_iff.mp
    ((rootAt_unit (x i)).trans_ne one_ne_zero)
  rw [he, monVal_sum _ _ hx, powers, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by rw [sample, mul_pow, monVal_scale]; rfl

lemma average_eval [DecidableEq ι] (hd : 1 ≤ d) (hm : 1 ≤ m)
    (F : DworkSpace p n (dworkCQ p (d*m))) :
    ∑ x : ι → (FqSubfield p d m)ˣ,
      eval (sample e τ c x) (sample_bound e τ c x) F =
      ((p:ℂ_[p])^(d*m) - 1)^Fintype.card ι *
        nuclearTrace (descent e τ c (Nat.mul_pos hd hm) F) := by
  let L := ∑ x : ι → (FqSubfield p d m)ˣ,
    evalCLM (sample e τ c x) (sample_bound e τ c x)
  let R := (((p:ℂ_[p])^(d*m) - 1)^Fintype.card ι) •
    traceFunctional e τ c (Nat.mul_pos hd hm)
  suffices he : L = R by
    have hh := DFunLike.congr_fun he F
    dsimp only [L] at hh
    rw [sum_apply] at hh
    exact hh
  apply clm_eq_of_monomial
  intro a
  dsimp only [L, R]
  rw [sum_apply, smul_apply, smul_eq_mul]
  simp only [evalCLM_apply, eval_monomial, one_mul, sample_pow]
  rw [← mul_sum, rootAt_orthog hd hm]
  change _ = _ * nuclearTrace (descent e τ c (Nat.mul_pos hd hm) (monomial a 1))
  rw [descent_monomial]
  split_ifs
  · rw [Nat.cast_sub (pow_pos_p p (d*m)), Nat.cast_pow, Nat.cast_one, mul_comm]
  simp

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open DworkSpace

variable {ι J K L : Type} [Fintype ι] [Fintype J] [Field K] [Field L]
  {p n d m : ℕ} [Fact p.Prime]

def phase (e : J → Lat ι) (c : J → K) (x : ι → Kˣ) := ∑ j, c j * laurent (e j) x

def torusSum [Fintype Kˣ] [DecidableEq ι] (e : J → Lat ι) (c : J → K) (ψ : AddChar K L) :=
  ∑ x : ι → Kˣ, ψ (phase e c x)

omit [Fintype J] in
lemma char_sum (ψ : AddChar K L) (s : Finset J) (f : J → K) :
    ψ (∑ j ∈ s, f j) = ∏ j ∈ s, ψ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty, AddChar.map_zero_eq_one]
  | @insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]

def overlineCoeff (c : J → FqSubfield p d m) : J → AlgebraicClosure (ZMod p) := fun j => (c j).val

def lifted (c : J → FqSubfield p d m) : J → padicValSubring p := liftTeich p ∘ overlineCoeff c

def padicChar (p d m : ℕ) [Fact p.Prime] :=
  canonicalAddChar p d m (dworkTheta p 1) dworkTheta_one_pow_p

def sumChar (p d m : ℕ) [Fact p.Prime] :=
  canonicalAddChar p d m (expTwoPiI p) (expTwoPiI_pow (Fact.out : p.Prime).ne_zero)

lemma lifted_laurent (z : Lat ι) (x : ι → (FqSubfield p d m)ˣ) :
    teichLift p (laurent z x).val = monVal z (rootAt ∘ x) := by
  change teichMap p ((FqSubfield p d m).subtype (∏ i, ↑(x i) ^ z i : FqSubfield p d m)) =
    ∏ i, (teichMap p ((FqSubfield p d m).subtype (x i))) ^ z i
  simp only [map_prod, map_zpow₀]

variable (e : J → Lat ι) (τ : Fin n ≃ J) (c : J → FqSubfield p d m)

omit [Fintype J] in
lemma sample_teich (x : ι → (FqSubfield p d m)ˣ) (i : Fin n) :
    sample e τ (lifted c) x i = teichLift p (c (τ i) * laurent (e (τ i)) x).val := by
  rw [sample, Subfield.coe_mul, teichLift_mul, lifted_laurent]
  rfl

lemma eval_split (hd : 1 ≤ d) (hm : 1 ≤ m) (x : ι → (FqSubfield p d m)ˣ) :
    eval (sample e τ (lifted c) x) (sample_bound e τ (lifted c) x)
        (dworkThetaSeriesQ p n 1 (d*m)) = padicChar p d m (phase e c x) := by
  rw [eval_dworkThetaSeriesQ, Finset.prod_comm, phase, char_sum]
  apply Fintype.prod_equiv τ
  intro i
  simp only [sample_teich, dworkThetaSigned_one]
  exact prod_dworkTheta_teichLift_eq_canonicalAddChar hd hm _

theorem sum_is_trace [DecidableEq ι] (hd : 1 ≤ d) (hm : 1 ≤ m) :
    torusSum e c (padicChar p d m) =
      ((p:ℂ_[p])^(d*m) - 1)^Fintype.card ι *
        nuclearTrace (phiOp e τ (lifted c) (Nat.mul_pos hd hm)) := by
  rw [torusSum, phiOp, ← average_eval _ _ _ hd hm]
  exact sum_congr rfl fun x _ => (eval_split e τ c hd hm x).symm

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
  {p n d m k b : ℕ} [Fact p.Prime]

abbrev FF (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

def DefinedOver (c : J → FF p) (b : ℕ) := ∀ j, c j ^ (p^b) = c j

structure Model (e : J → Lat ι) (τ : Fin n ≃ J) (c : J → FF p) where
  S : Type
  finite : Fintype S
  dec : DecidableEq S
  v : S → sat (cols e)
  chart : Chart p v
  ladder : Ladder v (diffOp e τ (liftTeich p ∘ c)) chart
  bound : ∀ D : ℕ, (∀ j i, |e j i| ≤ D) → Fintype.card S ≤ dimCap ι D

variable {e : J → Lat ι} {c : J → FF p} {τ : Fin n ≃ J}

instance (R : Model e τ c) : Fintype R.S := R.finite

instance (R : Model e τ c) : DecidableEq R.S := R.dec

lemma model_exists (τ : Fin n ≃ J) (hi : FullRank e)
    (hn : Nondeg e (padicResidueLift p ∘ c)) : Nonempty (Model e τ c) := by
  classical
  obtain ⟨S,_,v,hb,E,hE⟩ := ladder_exists τ hi hn
  exact ⟨⟨S,‹_›,inferInstance,v,E,hE,hb⟩⟩

def Model.mat (R : Model e τ c) (hb : 1 ≤ b) : Matrix R.S R.S ℂ_[p] :=
  induce R.chart R.chart (phiOp e τ (liftTeich p ∘ c) hb)

omit [Fintype J] in
lemma DefinedOver.fixed (hc : DefinedOver c b) (hb : 1 ≤ b) :
    cPower (liftTeich p ∘ c) (p^b) = liftTeich p ∘ c := by
  funext i
  apply Subtype.ext
  rw [cPower, Subring.coe_pow]
  exact teichLift_pow_eq_self hb (hc i)

omit [Fintype ι] [DecidableEq ι] in
lemma scales_phi (τ : Fin n ≃ J) (hb : 1 ≤ b) (hc : DefinedOver c b) :
    Scales (diffOp e τ (liftTeich p ∘ c)) (phiOp e τ (liftTeich p ∘ c) hb) ((p:ℂ_[p])^b) := by
  intro i x
  rw [phi_diff, hc.fixed hb]

lemma Model.sum_trace (R : Model e τ c) (hb : 1 ≤ b) (hc : DefinedOver c b)
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hk : 1 ≤ k) (he : d*m = b*k)
    (z : J → FqSubfield p d m) (hz : overlineCoeff z = c) :
    torusSum e z (padicChar p d m) =
      (-1:ℂ_[p]) ^ Fintype.card ι * (R.mat hb ^ k).trace := by
  have hp : ‖(p:ℂ_[p])^b‖ < 1 := by
    rw [norm_pow, teich_norm_p]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀
      (by exact_mod_cast (Fact.out : p.Prime).one_lt)) (by omega)
  have hh := R.ladder.finite_pow_trace (scales_phi τ hb hc) (phi_nuclear _ _ _ _) hp hk
  rw [phi_iterate _ _ _ hb (hc.fixed hb) hk, ← pow_mul] at hh
  rw [sum_is_trace _ τ _ hd hm, lifted, hz]
  have huu : phiOp e τ (liftTeich p ∘ c) (Nat.mul_pos hd hm) =
      phiOp e τ (liftTeich p ∘ c) (Nat.mul_pos hb hk) := by
    congr 1
  rw [huu, he]
  exact hh

end KmsFkm.Toric

end
end
