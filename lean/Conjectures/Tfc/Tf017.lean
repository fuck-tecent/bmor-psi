import Mathlib
import Conjectures.Tfc.Tf012
-- We use our TF012 for the closed endpoint and weighted compactness,
-- with TF000's original variational problem and kamyururi's TF015 representatives.
-- The right-hand question is discussed in the project's informal note 058.
-- Here we pass minimality directly by moving each real competitor with the exponent.
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000 N12 N12.D
open scoped BoundedContinuousFunction ENNReal
namespace N17
variable {N : ℕ} {d : D N} {p q : ℝ} {z : E} {r : X N → ℝ}

structure Setup (d : D N) (p : ℝ) : Prop where
  A : Parameters.IsAdmissible ⟨N,d.a,p,2*p⟩
  upper : p < 2
  expo : d.u = 2/p-1
  unit : d.v = 1

def back (p : ℝ) (r : X N → ℝ) : X N → ℝ := fun x => r x ^ p⁻¹

structure State (d : D N) (p q : ℝ) (z : E) (r : X N → ℝ) : Prop where
  range : 2*p ≤ q
  ground : IsGroundState ⟨N,d.a,p,q⟩ (back p r)
  pos : ∀ x, 0 < r x
  cont : Continuous r
  radial : rad r
  falls : down r
  even : ev z
  conv : d.R r = d.V z
  eqn : ∀ x, r x ^ d.u + r x ^ (q/p-1) = d.V z x
  decreasing : down (d.V z)

lemma Setup.pp (H : Setup d p) : 0 < p := H.A.p_pos
lemma Setup.adm (H : Setup d p) (l : 2*p ≤ q) :
    Parameters.IsAdmissible ⟨N,d.a,p,q⟩ :=
  ⟨H.A.1,H.A.2.1,H.A.2.2.1,H.A.2.2.2.1,H.A.2.2.2.2.trans_le l⟩
lemma Setup.one (H : Setup d p) (l : 2*p ≤ q) : 1 ≤ q/p-1 := by
  rw [le_sub_iff_add_le,le_div_iff₀ H.pp]
  linarith
lemma Setup.left (_H : Setup d p) : d.m 0 = d.u := by simp [D.m]
lemma Setup.right (H : Setup d p) : d.n 0 = 1 := by simp [D.n,H.unit]

lemma enter (H : Setup d p) (l : 2*p ≤ q) {f : X N → ℝ}
    (F : IsGroundState ⟨N,d.a,p,q⟩ f) :
    ∃ z r, State d p q z r ∧ ∃ b, ∀ᵐ x ∂volume, f x = back p r (x-b) := by
  obtain ⟨g,G,⟨b,B⟩,⟨w⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness F
  obtain ⟨u,v,h,e⟩ := Slide015.positive_rep G H.upper w
  obtain ⟨z,Z,he⟩ := d.pack12 F.isAdmissible h
  have hp := H.pp
  have P (x : X N) := h.pos ‖x‖ (norm_nonneg x)
  let r := fun x : X N => u ‖x‖ ^ p
  have hr : back p r = fun x => u ‖x‖ := by
    funext x
    exact Real.rpow_rpow_inv (P x).le hp.ne'
  have hG : IsGroundState ⟨N,d.a,p,q⟩ (back p r) := by
    rw [hr]
    exact (isGroundState_congr_ae e).mp G
  refine ⟨z,r,⟨l,hG,fun x => Real.rpow_pos_of_pos (P x) _,?_,?_,?_,Z,?_,?_,?_⟩,b,?_⟩
  · exact ((N11.ucont F.isAdmissible H.upper h).comp_continuous continuous_norm
      (fun x => norm_nonneg x)).rpow_const fun x => Or.inr hp.le
  · intro x y hxy
    simp only [r,hxy]
  · intro x y hxy
    exact Real.rpow_lt_rpow (P y).le (h.anti (norm_nonneg x) (norm_nonneg y) hxy) hp
  · rw [he]
    funext x
    exact (h.potential x).symm
  · intro x
    rw [he]
    change (u ‖x‖ ^ p) ^ d.u + (u ‖x‖ ^ p) ^ (q/p-1) = v ‖x‖
    rw [← Real.rpow_mul (P x).le,← Real.rpow_mul (P x).le,H.expo,
      show p*(2/p-1)=2-p by field_simp, show p*(q/p-1)=q-p by field_simp]
    exact (h.law _ (norm_nonneg x)).symm
  · rw [he]
    exact fun x y L => h.vanti (norm_nonneg x) (norm_nonneg y) L
  rw [hr]
  have h' : ∀ᵐ x ∂volume, f x = g (x-b) := B
  filter_upwards [h',(measurePreserving_sub_right volume b).quasiMeasurePreserving.ae e]
    with x hx Y
  exact hx.trans Y

lemma State.lo (a : State d p q z r) (x : X N) : r x ^ d.u ≤ d.V z x :=
  (le_add_of_nonneg_right (Real.rpow_pos_of_pos (a.pos x) (q/p-1)).le).trans_eq (a.eqn x)
lemma State.vp (a : State d p q z r) (x : X N) : 0 < d.V z x :=
  (Real.rpow_pos_of_pos (a.pos x) _).trans_le (a.lo x)
lemma State.nz (a : State d p q z r) : 0 < ‖z‖ :=
  (a.vp 0).trans_le ((le_abs_self _).trans (d.Vsmall _ _))
lemma State.leV (a : State d p q z r) (H : Setup d p) (x : X N) : r x ≤ d.V z x := by
  rcases le_total (r x) 1 with h|h
  · exact (Real.rpow_one _).symm.le.trans
      ((Real.rpow_le_rpow_of_exponent_ge (a.pos x) h d.u1.le).trans (a.lo x))
  rw [← a.eqn]
  exact le_add_of_nonneg_of_le (Real.rpow_pos_of_pos (a.pos x) _).le
    ((Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le h (H.one a.range)))
lemma State.dom (a : State d p q z r) {M : ℝ} (j : ‖z‖ ≤ M) :
    Dom d.b (M^(1/d.u)) r := by
  have U := d.hu
  refine ⟨a.cont.aestronglyMeasurable,fun x => ?_⟩
  have L := Real.rpow_le_rpow (Real.rpow_pos_of_pos (a.pos x) d.u).le
    ((a.lo x).trans (le_abs_self _)) (show 0 ≤ 1/d.u by positivity)
  rw [← Real.rpow_mul (a.pos x).le, mul_one_div_cancel U.ne', Real.rpow_one] at L
  rw [abs_of_pos (a.pos x)]
  apply (L.trans (d.rpowV z x _ (by positivity))).trans
  simp only [b,coat,mul_one_div,neg_div]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) j (by positivity)) (by positivity)

lemma potentialCost {f : X N → ℝ} {β C : ℝ} (hb : (N:ℝ) < β)
    (c : 0 ≤ C) (a : Dom β C f) (Z : ev z) (v : d.R f = d.V z)
    {K : ℝ} (hk : 0 < K) (J : ∀ x, d.w' x * d.R (coat N β) x ≤ K) :
    ‖z‖ ≤ K*C := by
  apply d.test z Z (by positivity)
  intro x
  rw [← v]
  refine (mul_le_mul_of_nonneg_left (d.major hb c a x) (d.wpos x).le).trans ?_
  rw [mul_left_comm,mul_comm K]
  exact mul_le_mul_of_nonneg_left (J x) c

lemma State.fixedBox (a : State d p q z r) : d.box (d.R r) = z := by
  have U := d.hu
  exact d.det (d.evb _) a.even
    ((d.boxR (by positivity) (a.dom le_rfl) a.radial).trans a.conv)

-- Comparison with arbitrary real competitors after spatial restoration.
section
def cutTest (p q : ℝ) (w : X N → ℝ) (x : X N) :=
  min |w x| (|w x| ^ (2*p/q))

lemma lpOfInt {f : X N → ℝ} (m : AEStronglyMeasurable f (lebesgue N))
    (a : 0 < q) (i : Integrable (absPow q f) (lebesgue N)) :
    MemLp f (ENNReal.ofReal q) (lebesgue N) := by
  apply (integrable_norm_rpow_iff m (ENNReal.ofReal_ne_zero_iff.mpr a) ENNReal.ofReal_ne_top).mp
  unfold absPow at i
  simpa only [ENNReal.toReal_ofReal a.le,Real.norm_eq_abs] using i

lemma cutLo (p q : ℝ) (w : X N → ℝ) (x : X N) : 0 ≤ cutTest p q w x :=
  le_min (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
lemma cutLe (p q : ℝ) (w : X N → ℝ) (x : X N) : |cutTest p q w x| ≤ |w x| := by
  rw [abs_of_nonneg (cutLo ..)]
  exact min_le_left _ _
lemma cutPow (p : ℝ) (a : 0 < q) (w : X N → ℝ) (x : X N) :
    absPow q (cutTest p q w) x ≤ absPow (2*p) w x := by
  unfold absPow
  rw [abs_of_nonneg (cutLo ..)]
  apply (Real.rpow_le_rpow (cutLo p q w x) (min_le_right _ _) a.le).trans_eq
  rw [← Real.rpow_mul (abs_nonneg _),div_mul_cancel₀ _ a.ne']

lemma cutAdmissible (H : Setup d p) (l : 2*p ≤ q) {w : X N → ℝ}
    (a : AdmissibleFunction ⟨N,d.a,p,2*p⟩ w) (n : NonzeroAE w) :
    AdmissibleFunction ⟨N,d.a,p,q⟩ (cutTest p q w) ∧ NonzeroAE (cutTest p q w) := by
  have hp := H.pp
  have t : 0 < 2*p := by positivity
  have hq := t.trans_le l
  have m : AEStronglyMeasurable (cutTest p q w) (lebesgue N) := by
    have h : Continuous (fun s : ℝ => min |s| (|s|^(2*p/q))) :=
      continuous_id.abs.min (continuous_id.abs.rpow_const fun _ => Or.inr (by positivity))
    exact h.comp_aestronglyMeasurable a.1.aestronglyMeasurable
  refine ⟨⟨a.1.mono m (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]; exact cutLe ..),lpOfInt m hq ?_⟩,?_⟩
  · apply (a.localLq_integrable t).mono'
    · exact (Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable m)
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ absPow q (cutTest p q w) x from
          Real.rpow_nonneg (abs_nonneg _) _)]
        exact cutPow _ hq _ _
  · intro h
    apply n
    filter_upwards [h] with x e
    change w x = 0
    by_contra nx
    have u := abs_pos.mpr nx
    exact (lt_min u (Real.rpow_pos_of_pos u (2*p/q))).ne' e

variable {Q : ℕ → ℝ} {Z : ℕ → E} {F : ℕ → X N → ℝ}

-- Moving tests recover the endpoint costs of every real competitor in the limit.
-- The original integrable two-variable kernel dominates the product integrals.
lemma comparison (H : Setup d p) (a : ∀ i, State d p (Q i) (Z i) (F i))
    (A : Tendsto Q atTop (𝓝 (2*p))) {w : X N → ℝ}
    (W : AdmissibleFunction ⟨N,d.a,p,2*p⟩ w) (n : NonzeroAE w) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (Restoration.restoredEnergy N d.a p
      (localEnergy ⟨N,d.a,p,2*p⟩ w) (interaction ⟨N,d.a,p,2*p⟩ w))) ∧
      ∀ i, TfcTf000.energy ⟨N,d.a,p,Q i⟩ (back p (F i)) ≤ b i := by
  have hp := H.pp
  have h : 0 < 2*p := by positivity
  let f := fun i => cutTest p (Q i) w
  have hi (i) := h.trans_le (a i).range
  have v (i) : AdmissibleFunction ⟨N,d.a,p,Q i⟩ (f i) ∧ NonzeroAE (f i) :=
    cutAdmissible H (a i).range W n
  have c (x) : Tendsto (fun i => |f i x|) atTop (𝓝 |w x|) := by
    have e := (tendsto_const_nhds (x:=2*p)).div A h.ne'
    rw [div_self h.ne'] at e
    have j := (tendsto_const_nhds (x:=|w x|)).rpow e (Or.inr one_pos)
    rw [Real.rpow_one] at j
    simpa only [min_self] using
      ((tendsto_const_nhds (x:=|w x|)).min j).congr
        (f₂:=fun i => |f i x|) (fun i => (abs_of_nonneg (cutLo p (Q i) w x)).symm)
  have L2 : Tendsto (fun i => massL2 (f i)) atTop (𝓝 (massL2 w)) := by
    unfold massL2
    refine tendsto_integral_of_dominated_convergence _
      (fun i => (v i).1.massL2_integrable.aestronglyMeasurable) W.massL2_integrable
      (fun i => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => (c x).pow 2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (cutLe _ _ _ _) _
  have Lq : Tendsto (fun i => localLq (Q i) (f i)) atTop (𝓝 (localLq (2*p) w)) := by
    unfold localLq
    refine tendsto_integral_of_dominated_convergence _
      (fun i => ((v i).1.localLq_integrable (hi i)).aestronglyMeasurable)
      (W.localLq_integrable h) (fun i => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (c x).rpow A (Or.inr h))
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ absPow (Q i) (f i) x from
      Real.rpow_nonneg (abs_nonneg _) _)]
    exact cutPow _ (hi i) _ _
  have Lc : Tendsto (fun i => localEnergy ⟨N,d.a,p,Q i⟩ (f i)) atTop
      (𝓝 (localEnergy ⟨N,d.a,p,2*p⟩ w)) :=
    (L2.div_const _).add (Lq.div A h.ne')
  have Ld : Tendsto (fun i => interaction ⟨N,d.a,p,Q i⟩ (f i)) atTop
      (𝓝 (interaction ⟨N,d.a,p,2*p⟩ w)) := by
    simp_rw [W.interaction_eq_coulomb H.A,fun i =>
      (v i).1.interaction_eq_coulomb (H.adm (a i).range)]
    refine tendsto_integral_of_dominated_convergence _
      (fun i => ((v i).1.coulomb_integrable (H.adm (a i).range)).aestronglyMeasurable)
      (W.coulomb_integrable H.A) (fun i => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · have K := rieszKernel_nonneg d.ha d.small (x.1-x.2)
      change ‖|f i x.1|^p * (rieszKernel N d.a (x.1-x.2) * |f i x.2|^p)‖ ≤
        |w x.1|^p * (rieszKernel N d.a (x.1-x.2)*|w x.2|^p)
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) (cutLe _ _ _ _) hp.le)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (cutLe _ _ _ _) hp.le) K)
        (by positivity) (by positivity)
    · have t (x) := (c x).rpow_const (p:=p) (Or.inr hp.le)
      exact (t x.1).mul ((t x.2).const_mul _)
  refine ⟨fun i => Restoration.restoredEnergy N d.a p (localEnergy ⟨N,d.a,p,Q i⟩ (f i))
    (interaction ⟨N,d.a,p,Q i⟩ (f i)),?_,
    fun i => (a i).ground.le_restored_energy (v i).1 (v i).2⟩
  have U := d.zeroP
  have P := d.ha
  have D0 : 0 < interaction ⟨N,d.a,p,2*p⟩ w := W.interaction_pos H.A n
  exact (Lc.const_mul _).mul (((Lc.const_mul _).div (Ld.const_mul _) (by positivity)).rpow_const
    (Or.inr (by positivity)))

lemma boundMass (H : Setup d p) (a : ∀ i, State d p (Q i) (Z i) (F i))
    (A : Tendsto Q atTop (𝓝 (2*p))) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, massL2 (back p (F i)) ≤ M := by
  have T : AdmissibleFunction ⟨N,d.a,p,2*p⟩ (ballIndicator N 1) :=
    ⟨ballIndicator_memLp _ _ _,ballIndicator_memLp _ _ _⟩
  have n : NonzeroAE (ballIndicator N 1) := by
    intro e
    apply (Metric.measure_ball_pos volume (0 : X N) one_pos).ne'
    refine measure_mono_null ?_ (ae_iff.mp e)
    intro x hh
    change ballIndicator N 1 x ≠ 0
    simp [ballIndicator,hh]
  obtain ⟨b,hB,g⟩ := comparison H a A T n
  obtain ⟨C,c⟩ := hB.bddAbove_range
  have hN := d.zeroP
  have ha := d.ha
  let k := d.a / (N+d.a)
  have pk : 0 < k := by unfold k; positivity
  refine ⟨2*(|C|+1)/k,by positivity,fun i => ?_⟩
  have q := (H.adm (a i).range).q_pos
  have Z0 := (a i).ground.isPohozaevCompetitor.energy_eq_local (H.adm (a i).range)
  have J := ((g i).trans (c (mem_range_self i))).trans (le_abs_self C)
  rw [Z0] at J
  change k * (massL2 (back p (F i))/2 + localLq (Q i) (back p (F i))/Q i) ≤ |C| at J
  have nn : 0 ≤ localLq (Q i) (back p (F i)) / Q i :=
    div_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)) q.le
  rw [le_div_iff₀ pk]
  linarith only [J,mul_nonneg pk.le nn]
end

-- Uniform weighted estimates from a centered mass bound.
section
open Slide015 (quarter quarter_pos quarter_at)

lemma sqBack (H : Setup d p) (x : ℝ) (h : 0 ≤ x) :
    |x^p⁻¹|^2 = x^(d.u+1) := by
  rw [abs_of_nonneg (Real.rpow_nonneg h _),← Real.rpow_mul_natCast h,H.expo]
  congr 1
  push_cast
  ring

lemma radialMass (H : Setup d p) (a : State d p q z r) (x : X N) (hx : 0 < ‖x‖) :
    ‖x‖^(N:ℝ)*r x^(d.u+1) ≤ massL2 (back p r) / quarter N := by
  have i := a.ground.isSolution.1.massL2_integrable
  have p0 := a.pos x
  have u := d.hu
  have h : (∫ _y in Metric.ball (0:X N) ‖x‖, r x^(d.u+1)) ≤ massL2 (back p r) := by
    refine le_trans (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      i.integrableOn measurableSet_ball (fun y Y => ?_))
      (setIntegral_le_integral i (Eventually.of_forall fun _ => sq_nonneg _))
    change r x^(d.u+1) ≤ |r y^p⁻¹|^2
    rw [sqBack H _ (a.pos y).le]
    exact Real.rpow_le_rpow p0.le
      (a.falls y x (by simpa only [Metric.mem_ball,dist_zero_right] using Y)).le (by positivity)
  rw [setIntegral_const,smul_eq_mul,quarter_at _ hx] at h
  rw [le_div_iff₀ (quarter_pos _),mul_right_comm]
  exact h

def theta (d : D N) := (1-d.u)/(d.u+1)
def beta (d : D N) := (N:ℝ)*theta d+d.s
lemma thetaPos (d : D N) : 0 < theta d :=
  div_pos (sub_pos.mpr d.u1) (add_pos d.hu one_pos)
lemma betaBig (d : D N) : (N:ℝ) < beta d := by
  have h := d.hu
  unfold beta theta
  field_simp
  linarith [d.hs]

-- Dividing by the unknown norm permits the weaker exponent beta in this step.
lemma weakDom (H : Setup d p) (a : State d p q z r) {M : ℝ} (m : 0 < M)
    (B : massL2 (back p r) ≤ M) :
    Dom (beta d) (max (2^beta d) ((2^(N:ℝ)*(M/quarter N))^theta d))
      (fun x => r x / ‖z‖) := by
  have b := d.zeroP.trans (betaBig d)
  have e := thetaPos d
  have u := d.hu
  have n := a.nz
  have t := quarter_pos N
  refine ⟨(a.cont.div_const _).aestronglyMeasurable,fun x => ?_⟩
  let y := 1 + ‖x‖
  have Y : 0 < y := by unfold y; positivity
  have R := a.pos x
  rw [abs_of_pos (by positivity), coat,Real.rpow_neg Y.le,← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < y ^ beta d)]
  rcases le_total y 2 with h|h
  · apply le_max_of_le_left
    have w : r x ≤ ‖z‖ := (a.leV H x).trans ((le_abs_self _).trans (d.Vsmall _ _))
    exact (mul_le_of_le_one_left (by positivity) ((div_le_one n).mpr w)).trans
      (Real.rpow_le_rpow Y.le h b.le)
  apply le_max_of_le_right
  have hx : 0 < ‖x‖ := by unfold y at h; linarith
  have E : y^(N:ℝ)*r x^(d.u+1) ≤ 2^(N:ℝ)*(M/quarter N) := by
    have j := (radialMass H a x hx).trans (div_le_div_of_nonneg_right B t.le)
    have h2 : y ≤ 2*‖x‖ := by unfold y at *; linarith
    apply (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow Y.le h2 (Nat.cast_nonneg N : 0 ≤ (N:ℝ))) (by positivity)).trans
    rw [Real.mul_rpow (by norm_num) hx.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left j (by positivity)
  have L : r x^d.u ≤ ‖z‖ * y^(-d.s) :=
    (a.lo _).trans ((le_abs_self _).trans (d.Vbound _ _))
  change r x / ‖z‖ * y^(beta d) ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ n]
  calc
    _ = (y^(N:ℝ)*r x^(d.u+1))^(theta d) * r x^d.u * y^d.s := by
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul Y.le,
        ← Real.rpow_mul R.le,mul_assoc _ _ (r x^d.u),← Real.rpow_add R,
        show (d.u+1)*theta d+d.u=1 by unfold theta; field_simp; ring,
        Real.rpow_one,mul_comm _ (r x),mul_assoc,← Real.rpow_add Y]
      rfl
    _ ≤ (2^(N:ℝ)*(M/quarter N))^theta d * (‖z‖ * y^(-d.s)) * y^d.s :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (Real.rpow_le_rpow (by positivity) E e.le) L (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [mul_assoc,mul_assoc,← Real.rpow_add Y,neg_add_cancel,Real.rpow_zero,mul_one]

variable {Q : ℕ → ℝ} {Z : ℕ → E} {F : ℕ → X N → ℝ}

lemma boundedV (H : Setup d p) (a : ∀ i, State d p (Q i) (Z i) (F i))
    (A : Tendsto Q atTop (𝓝 (2*p))) :
    ∃ M : ℝ, ∀ i, ‖Z i‖ ≤ M := by
  obtain ⟨M,m,B⟩ := boundMass H a A
  by_contra! unbounded
  choose k hk using fun i : ℕ => unbounded (i:ℝ)
  let S := fun i => ‖Z (k i)‖
  have P (i) : 0 < S i := (a _).nz
  have J : Tendsto S atTop atTop :=
    tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (fun i => (hk i).le) tendsto_natCast_atTop_atTop
  let L := max (2^beta d) ((2^(N:ℝ)*(M/quarter N))^theta d)
  let f := fun i x => F (k i) x / S i
  have t := quarter_pos N
  have l : 0 < L := by unfold L; positivity
  have D0 (i) : Dom (beta d) L (f i) := weakDom H (a _) m (B _)
  have b := betaBig d
  have E0 (i x) : d.R (f i) x = d.V (Z (k i)) x / S i := by
    rw [← (a (k i)).conv,D.R,D.R,← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only [f,← mul_div_assoc])
  have c (x : X N) (hx : x ≠ 0) : Tendsto (fun i => f i x) atTop (𝓝 0) := by
    have g := norm_pos_iff.mpr hx
    let T := M/quarter N/‖x‖^(N:ℝ)
    have T0 : 0 < T := by unfold T; positivity
    refine squeeze_zero (fun i => (div_pos ((a _).pos _) (P _)).le) (fun i => ?_)
      ((tendsto_const_nhds (x:=max 1 T)).div_atTop J)
    apply div_le_div_of_nonneg_right _ (P i).le
    rcases le_total (F (k i) x) 1 with h|h
    · exact le_max_of_le_left h
    apply le_max_of_le_right
    have U := (radialMass H (a (k i)) x g).trans (div_le_div_of_nonneg_right (B _) t.le)
    apply (Real.self_le_rpow_of_one_le h (le_add_of_nonneg_left d.hu.le)).trans
    unfold T
    rw [le_div_iff₀ (by positivity : 0 < ‖x‖^(N:ℝ)),mul_comm]
    exact U
  have cv : Tendsto (fun i => d.R (f i) 0) atTop (𝓝 0) := by
    have : Nonempty (Fin N) := ⟨⟨0,d.hn⟩⟩
    rw [← integral_zero (μ:=volume) (G:=ℝ) (α:=X N)]
    refine tendsto_integral_of_dominated_convergence _
      (fun i => (d.row b l.le (D0 i) 0).aestronglyMeasurable)
      ((d.row b zero_le_one (coatD _) 0).const_mul L) ?_ ?_
    · intro i
      refine Eventually.of_forall fun x => ?_
      have hn := rieszKernel_nonneg d.ha d.small (0-x)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn,mul_left_comm L]
      exact mul_le_mul_of_nonneg_left ((D0 i).2 x) hn
    · filter_upwards [volume.ae_ne (0 : X N)] with x hx
      simpa using (c x hx).const_mul (rieszKernel N d.a (0-x))
  have T0 : Tendsto (fun x => L * (d.w' x * d.R (coat N (beta d)) x))
      (cocompact (X N)) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto _ _ _ from d.coatF b).const_mul L
  obtain ⟨R,hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    (T0.eventually (ge_mem_nhds (show (0:ℝ)<1/2 by norm_num))) (0 : X N)
  have Y : Tendsto (fun i => (1+|R|)^d.s*d.R (f i) 0) atTop (𝓝 0) := by
    simpa only [mul_zero] using cv.const_mul ((1+|R|)^d.s)
  obtain ⟨i,hi⟩ := (Y.eventually (ge_mem_nhds (show (0:ℝ)<1/2 by norm_num))).exists
  have pi := P i
  have h : S i ≤ 1/2*S i := by
    refine d.test _ (a (k i)).even (by positivity) fun x => ?_
    rw [abs_of_pos ((a _).vp x),← div_le_iff₀ pi,mul_div_assoc,← E0]
    by_cases w : x ∈ Metric.closedBall (0:X N) R
    · have hr : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using w
      have G : d.V (Z (k i)) x ≤ d.V (Z (k i)) 0 := by
        by_cases hx : x = 0
        · exact hx ▸ le_rfl
        exact ((a (k i)).decreasing 0 x (by simpa using norm_pos_iff.mpr hx)).le
      change (1+‖x‖)^d.s * _ ≤ _
      apply le_trans _ hi
      rw [E0,E0]
      exact mul_le_mul
        (Real.rpow_le_rpow (by positivity) (by linarith [le_abs_self R]) d.base.2.2.1.le)
        (div_le_div_of_nonneg_right G pi.le) (div_pos ((a _).vp x) pi).le (by positivity)
    apply le_trans _ (show L * (d.w' x * d.R (coat N (beta d)) x) ≤ 1/2 from hR w)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (d.major b l.le (D0 i) x)) (d.wpos x).le
  linarith
end

-- Weighted compactness, nonvanishing and identification of the center.
section
variable {Q : ℕ → ℝ} {Z : ℕ → E} {F : ℕ → X N → ℝ}

lemma compactV (a : ∀ i, State d p (Q i) (Z i) (F i)) {M : ℝ}
    (B : ∀ i, ‖Z i‖ ≤ M) :
    ∃ y : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Z ∘ φ) atTop (𝓝 y) := by
  have h := (a 0).nz.trans_le (B 0)
  obtain ⟨S,K,R⟩ := d.compBox (C:=M^(1/d.u)) (by positivity)
  have u (i) : Z i ∈ S := (a i).fixedBox ▸ R _ ((a i).dom (B i))
  obtain ⟨y,_,v⟩ := K.tendsto_subseq u
  exact ⟨y,v⟩

lemma exponent (H : Setup d p) (A : Tendsto Q atTop (𝓝 (2*p))) :
    Tendsto (fun i => Q i / p - 1) atTop (𝓝 1) := by
  have v := (A.div_const p).sub_const 1
  rw [mul_div_cancel_right₀ _ H.pp.ne',show (2:ℝ)-1=1 by norm_num] at v
  exact v

lemma densityCv (H : Setup d p) (a : ∀ i, State d p (Q i) (Z i) (F i))
    (A : Tendsto Q atTop (𝓝 (2*p))) (B : Tendsto Z atTop (𝓝 z)) (x : X N) :
    Tendsto (fun i => F i x) atTop (𝓝 (d.ρ 0 z x)) := by
  obtain ⟨M,m⟩ := B.norm.bddAbove_range
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  have h (i) : F (φ i) x ∈ Icc 0 M :=
    ⟨((a _).pos _).le,((a _).leV H _).trans
      (((le_abs_self _).trans (d.Vsmall _ _)).trans (m (mem_range_self _)))⟩
  obtain ⟨u,⟨u0,_⟩,ψ,P,Y⟩ := isCompact_Icc.tendsto_subseq h
  refine ⟨ψ,?_⟩
  have e := hφ.comp P.tendsto_atTop
  have L := (Y.rpow (tendsto_const_nhds (x:=d.u)) (Or.inr d.hu)).add
    (Y.rpow ((exponent H A).comp e) (Or.inr one_pos))
  have E : u^d.u + u^(1:ℝ) = d.V z x :=
    tendsto_nhds_unique L (((d.Vlim B x).comp e).congr fun j => ((a _).eqn x).symm)
  suffices d.A 0 (d.V z x) = u by
    rw [D.ρ,this]
    exact Y
  rw [← E,← H.left,← H.right]
  change d.A 0 (d.L 0 u) = u
  rcases u0.eq_or_lt with h|h
  · subst u
    rw [d.Lzero (by norm_num : (0 : T).val < 1)]
    simp [D.A]
  exact d.Aout (by norm_num) h

lemma seqDom (a : ∀ i, State d p (Q i) (Z i) (F i)) (B : Tendsto Z atTop (𝓝 z)) :
    ∃ C : ℝ, 0 < C ∧ (∀ i, Dom d.b C (F i)) ∧ Dom d.b C (d.ρ 0 z) := by
  obtain ⟨M,m⟩ := B.norm.bddAbove_range
  have b (i) : ‖Z i‖ ≤ M := m (mem_range_self i)
  have c : ‖z‖ ≤ M := le_of_tendsto B.norm (Eventually.of_forall b)
  have P := (a 0).nz.trans_le (b 0)
  have u := d.hu
  refine ⟨M^(1/d.u),by positivity,fun i => (a i).dom (b i),
    (d.rc _ _).aestronglyMeasurable,fun x => (d.radb _ _ x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) c (by positivity)) (by unfold dec; positivity)

lemma solLimit (H : Setup d p) (a : ∀ i, State d p (Q i) (Z i) (F i))
    (A : Tendsto Q atTop (𝓝 (2*p))) (B : Tendsto Z atTop (𝓝 z)) :
    d.Sol 0 z := by
  obtain ⟨C,c,Y,X⟩ := seqDom a B
  have k : d.K 0 z = z := tendsto_nhds_unique
    (d.boxcv c.le Y X (Eventually.of_forall (densityCv H a A B)))
    (B.congr (fun i => (a i).fixedBox.symm))
  have e : ev z := by rw [← k]; exact d.evb _
  have f : d.R (d.ρ 0 z) = d.V z := (d.VK _ _).symm.trans (congrArg d.V k)
  have v : ∃ x, 0 < d.V z x := by
    by_contra! p
    have n : z = 0 := d.det e (fun _ => rfl) (by
      funext x
      rw [le_antisymm (p x) (d.Vnn12 f x)]
      simp [D.V,D.P])
    obtain ⟨K,hK,J⟩ := d.majorK d.base.2.2.2
    have w : 1 ≤ K * ‖z‖^(1/d.u-1) := by
      apply ge_of_tendsto (((Real.continuous_rpow_const d.up.le).tendsto ‖z‖).comp B.norm
        |>.const_mul K)
      refine Eventually.of_forall fun i => ?_
      have P := (a i).nz
      change 1 ≤ K * ‖Z i‖^(1/d.u-1)
      rw [Real.rpow_sub_one P.ne', ← mul_div_assoc, le_div_iff₀ P, one_mul]
      exact potentialCost d.base.2.2.2 (by positivity) ((a i).dom le_rfl)
        (a i).even (a i).conv hK J
    rw [n,norm_zero,Real.zero_rpow d.up.ne',mul_zero] at w
    exact one_pos.not_ge w
  exact ⟨e,f,d.slide (Or.inl (by norm_num)) f v⟩

lemma center (H : Setup d p) (S : d.Sol 0 z)
    (G : IsGroundState ⟨N,d.a,p,2*p⟩ (back p (d.ρ 0 z))) :
    d.Good 0 z := by
  have hp := H.pp
  have v : d.v = 2*p/p-1 := by
    rw [H.unit,mul_div_cancel_right₀ _ hp.ne']
    norm_num
  obtain ⟨y,Y,b,h⟩ := d.first p (2*p) H.expo v H.upper _ G
  have U : ∀ᵐ x ∂volume, d.V z x = d.V y (x-b) := by
    filter_upwards [h] with x e
    have i := d.elaw (by norm_num) S x
    have j := d.elaw (by norm_num) Y.1 (x-b)
    have f := congrArg (fun a : ℝ => a^p) e
    change ((d.ρ 0 z x)^p⁻¹)^p = ((d.ρ 0 y (x-b))^p⁻¹)^p at f
    rw [Real.rpow_inv_rpow i.1.le hp.ne',Real.rpow_inv_rpow j.1.le hp.ne'] at f
    rw [← i.2,← j.2,f]
  have J : d.V z = fun x => d.V y (x-b) :=
    Measure.eq_of_ae_eq U (d.Vc z) ((d.Vc y).comp (continuous_id.sub continuous_const))
  have b0 : b = 0 := by
    by_contra nb
    have q := S.2.2.1 0 b (by simpa using norm_pos_iff.mpr nb)
    rw [J] at q
    simp only [sub_self,zero_sub] at q
    exact (Y.1.2.2.1 0 (-b) (by simpa using norm_pos_iff.mpr nb)).not_gt q
  have e : z = y := d.det S.1 Y.1.1 (by simpa [b0] using J)
  exact e.symm ▸ Y
end

-- Passage to the original equation and the full minimum at the endpoint.
section
variable {Q : ℕ → ℝ} {Z : ℕ → E} {F : ℕ → X N → ℝ}

lemma powerDom (d : D N) {C t K : ℝ} (c : 0 < C)
    (P : ∀ x, 0 < r x) (m : Continuous r) (a : Dom d.b C r)
    (u : 1 ≤ t) (l : t ≤ K) :
    Dom d.b ((1+C)^(K-1)*C) (fun x => r x ^ t) := by
  have hp := d.zeroP.trans d.base.2.2.2
  refine ⟨(m.rpow_const (fun x => Or.inl (P x).ne')).aestronglyMeasurable,fun x => ?_⟩
  have h := P x
  have b : r x ≤ C * coat N d.b x := (le_abs_self _).trans (a.2 _)
  have e : r x ≤ 1+C := (b.trans (mul_le_of_le_one_right c.le
    (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr hp.le)))).trans
      (le_add_of_nonneg_left zero_le_one)
  have j : r x^(t-1) ≤ (1+C)^(K-1) :=
    (Real.rpow_le_rpow h.le e (sub_nonneg.mpr u)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  rw [abs_of_pos (Real.rpow_pos_of_pos h _),mul_assoc]
  exact le_trans (le_of_eq (by rw [Real.rpow_sub_one h.ne',div_mul_cancel₀ _ h.ne']))
    (mul_le_mul j b h.le (by positivity))

lemma powerLimit (H : Setup d p) (a : ∀ i, State d p (Q i) (Z i) (F i))
    (A : Tendsto Q atTop (𝓝 (2*p))) (B : Tendsto Z atTop (𝓝 z))
    {s : ℕ → ℝ} {t : ℝ} (T : Tendsto s atTop (𝓝 t)) (U : ∀ i, 1 ≤ s i) :
    Integrable (fun x => d.ρ 0 z x ^ t) volume ∧
    Tendsto (fun i => ∫ x, F i x ^ s i) atTop (𝓝 (∫ x, d.ρ 0 z x ^ t)) := by
  obtain ⟨C,c,V,W⟩ := seqDom a B
  obtain ⟨K,k⟩ := T.bddAbove_range
  have M (i) : s i ≤ K := k ⟨i,rfl⟩
  have y : 1 ≤ t := ge_of_tendsto T (Eventually.of_forall U)
  have P (x) := (d.elaw (by norm_num) (solLimit H a A B) x).1
  have e := powerDom d c P (d.rc _ _) W y (le_of_tendsto T (Eventually.of_forall M))
  have I := (TfcTf023.integrable_one_add_norm_neg d.base.2.2.2).const_mul ((1+C)^(K-1)*C)
  have D0 (i) := powerDom d c (a i).pos (a i).cont (V i) (U i) (M i)
  refine ⟨I.mono' e.1 (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact e.2 _),
    tendsto_integral_of_dominated_convergence _ (fun i => (D0 i).1) I
      (fun i => Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (D0 i).2 _)
      (Eventually.of_forall fun x => ?_)⟩
  exact (densityCv H a A B x).rpow T (Or.inl (P _).ne')

lemma qBack (_H : Setup d p) (P : ∀ x, 0 < r x) (q : ℝ) :
    absPow q (back p r) = fun x => r x ^ (q/p) := by
  funext x
  rw [absPow,back,abs_of_pos (Real.rpow_pos_of_pos (P x) _),← Real.rpow_mul (P x).le,
    div_eq_inv_mul]

lemma massBack (H : Setup d p) (P : ∀ x, 0 < r x) :
    massL2 (back p r) = ∫ x, r x^(d.u+1) :=
  integral_congr_ae (Eventually.of_forall fun x => sqBack H _ (P x).le)

lemma limitEquation (H : Setup d p) (S : d.Sol 0 z) :
    SatisfiesEquation ⟨N,d.a,p,2*p⟩ (back p (d.ρ 0 z)) := by
  have hp := H.pp
  let r := d.ρ 0 z
  let f := back p r
  have h (x) : 0 < r x := (d.elaw (by norm_num) S x).1
  have P (x) : 0 < f x := Real.rpow_pos_of_pos (h x) _
  have R (x) : absPow p f x = r x := by
    rw [absPow,abs_of_pos (P x)]
    exact Real.rpow_inv_rpow (h x).le hp.ne'
  have v : potential ⟨N,d.a,p,2*p⟩ f = d.V z := by
    rw [← S.2.1]
    funext x
    exact integral_congr_ae (Eventually.of_forall fun y =>
      congrArg (rieszKernel N d.a (x-y) * ·) (R y))
  apply Eventually.of_forall
  intro x
  have E : r x^d.u + r x^(1:ℝ) = d.V z x := by
    simpa only [D.L,H.left,H.right] using (d.elaw (by norm_num) S x).2
  change f x + (f x)^(2*p-1) = potential ⟨N,d.a,p,2*p⟩ f x * (f x)^(p-1)
  rw [v,← E,add_mul]
  change r x^p⁻¹ + (r x^p⁻¹)^(2*p-1) =
    r x^d.u*(r x^p⁻¹)^(p-1)+r x^(1:ℝ)*(r x^p⁻¹)^(p-1)
  rw [← Real.rpow_mul (h x).le,← Real.rpow_mul (h x).le,
    ← Real.rpow_add (h x),← Real.rpow_add (h x),H.expo]
  congr 2 <;> field_simp <;> ring

lemma limitGround (H : Setup d p) (a : ∀ i, State d p (Q i) (Z i) (F i))
    (A : Tendsto Q atTop (𝓝 (2*p))) (B : Tendsto Z atTop (𝓝 z)) :
    IsGroundState ⟨N,d.a,p,2*p⟩ (back p (d.ρ 0 z)) := by
  have S := solLimit H a A B
  have hp := H.pp
  let r := d.ρ 0 z
  let f := back p r
  let g := fun i => back p (F i)
  have h (x) : 0 < r x := (d.elaw (by norm_num) S x).1
  have P (x) : 0 < f x := Real.rpow_pos_of_pos (h x) _
  have m : Continuous f := (d.rc _ _).rpow_const fun x => Or.inl (h x).ne'
  have nz : NonzeroAE f := by
    intro e
    have j := Measure.eq_of_ae_eq (μ:=volume) e m continuous_zero
    exact (P 0).ne' (congrFun j 0)
  obtain ⟨i₂,m₂⟩ := powerLimit H a A B (tendsto_const_nhds (x:=d.u+1))
    (fun _ => le_add_of_nonneg_left d.hu.le)
  obtain ⟨iq,mq⟩ := powerLimit H a A B (A.div_const p)
    (fun i => (H.one (a i).range).trans (sub_le_self _ zero_le_one))
  have ad : AdmissibleFunction ⟨N,d.a,p,2*p⟩ f := by
    constructor
    · refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr ?_
      apply i₂.congr
      exact Eventually.of_forall fun x => by
        change r x^(d.u+1) = f x ^ 2
        rw [← sqBack H (r x) (h x).le,sq_abs]
        rfl
    · apply lpOfInt m.aestronglyMeasurable (by change 0 < 2*p; positivity)
      change Integrable (absPow (2*p) (back p r)) _
      rw [qBack H h]
      exact iq
  have sol : IsSolution ⟨N,d.a,p,2*p⟩ f :=
    ⟨ad,Eventually.of_forall (fun x => (P x).le),nz,limitEquation H S⟩
  have v₂ : Tendsto (fun i => massL2 (g i)) atTop (𝓝 (massL2 f)) := by
    simp_rw [show f = back p r from rfl,massBack H h,show g = fun i => back p (F i) from rfl,
      fun i => massBack H (a i).pos]
    exact m₂
  have vq : Tendsto (fun i => localLq (Q i) (g i)) atTop (𝓝 (localLq (2*p) f)) := by
    unfold localLq g f
    simp_rw [qBack H h,fun i => qBack H (a i).pos]
    exact mq
  let P0 : Parameters := ⟨N,d.a,p,2*p⟩
  let Pj := fun i => (⟨N,d.a,p,Q i⟩ : Parameters)
  have vC : Tendsto (fun i => localEnergy (Pj i) (g i)) atTop (𝓝 (localEnergy P0 f)) :=
    (v₂.div_const _).add (vq.div A (by positivity))
  have vD : Tendsto (fun i => interaction (Pj i) (g i)) atTop (𝓝 (interaction P0 f)) := by
    rw [sol.nehari H.A]
    exact (v₂.add vq).congr fun i =>
      ((a i).ground.isSolution.nehari (H.adm (a i).range)).symm
  have comp : IsPohozaevCompetitor P0 f := by
    refine ⟨ad,nz,?_⟩
    rw [pohozaev_eq_localEnergy]
    apply sub_eq_zero.mpr
    exact tendsto_nhds_unique (vC.const_mul (N:ℝ))
      (((vD.const_mul ((N:ℝ)+d.a)).div_const (2*p)).congr fun i =>
        (a i).ground.isPohozaevCompetitor.cost_balance.symm)
  have vE : Tendsto (fun i => TfcTf000.energy (Pj i) (g i)) atTop (𝓝 (TfcTf000.energy P0 f)) :=
    vC.sub (vD.div_const _)
  refine ⟨H.A,sol,comp,?_⟩
  intro w W
  obtain ⟨b,hb,J⟩ := comparison H a A W.1 W.2.1
  rw [← W.restoredEnergy_eq_energy H.A]
  exact le_of_tendsto_of_tendsto vE hb (Eventually.of_forall J)

lemma goodLimit (H : Setup d p) (a : ∀ i, State d p (Q i) (Z i) (F i))
    (A : Tendsto Q atTop (𝓝 (2*p))) (B : Tendsto Z atTop (𝓝 z)) :
    d.Good 0 z :=
  center H (solLimit H a A B) (limitGround H a A B)
end

-- Injectivity by compactness of normalized secants.
section
-- A pointwise secant for the inverse of a sum of powers. Its point of
-- application need not be measurable. Only differences enter the integral.
def invSlope (m n x : ℝ) := x / (m*x^m+n*x^n)
lemma secant {m n x y : ℝ} (M : 0 < m) (A : 0 < n) (X : 0 < x) (Y : 0 < y) :
    ∃ c ∈ uIcc x y, x-y = invSlope m n c * (x^m+x^n-(y^m+y^n)) := by
  let f := fun t : ℝ => t^m+t^n
  let g := fun t : ℝ => m*t^(m-1)+n*t^(n-1)
  have B : ∃ c ∈ uIcc x y, f x - f y = g c * (x-y) := by
    simpa [segment_eq_uIcc,uIcc_comm,mul_comm] using
      domain_mvt (f:=f) (s:=Ioi 0)
        (fun t h => (show HasDerivAt f (g t) t from
          (Real.hasDerivAt_rpow_const (Or.inl (show 0 < t from h).ne')).add
          (Real.hasDerivAt_rpow_const (Or.inl (show 0 < t from h).ne'))).hasFDerivAt.hasFDerivWithinAt)
        (convex_Ioi _) (mem_Ioi.mpr Y) (mem_Ioi.mpr X)
  obtain ⟨c,h,e⟩ := B
  have C : 0 < c := (lt_min X Y).trans_le h.1
  refine ⟨c,h,?_⟩
  have P : 0 < m*c^m+n*c^n := by positivity
  change x-y = _ * (f x - f y)
  rw [e,← mul_assoc]
  suffices invSlope m n c * g c = 1 by rw [this,one_mul]
  unfold invSlope g
  rw [Real.rpow_sub_one C.ne',Real.rpow_sub_one C.ne']
  field_simp

lemma slopeBound {m n c L : ℝ} (M : 0 < m) (mu : m < 1) (A : 0 < n)
    (C : 0 < c) (h : c ≤ L) :
    |invSlope m n c| ≤ m⁻¹ * L^(1-m) := by
  unfold invSlope
  rw [abs_of_pos (by positivity)]
  calc
    _ ≤ c / (m*c^m) := div_le_div_of_nonneg_left C.le (by positivity)
      (le_add_of_nonneg_right (by positivity))
    _ = m⁻¹ * c^(1-m) := by rw [Real.rpow_sub C,Real.rpow_one]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow C.le h (by linarith)) (by positivity)

lemma slopeCv {m : ℝ} {a n : ℕ → ℝ} {x : ℝ} (M : 0 < m) (X : 0 < x)
    (A : Tendsto a atTop (𝓝 x)) (B : Tendsto n atTop (𝓝 1)) :
    Tendsto (fun i => invSlope m (n i) (a i)) atTop (𝓝 (invSlope m 1 x)) := by
  exact A.div (((A.rpow_const (Or.inl X.ne')).const_mul m).add
    (B.mul (A.rpow B (Or.inl X.ne')))) (by positivity)

def unitDiff (x y : E) : E := ‖x-y‖⁻¹ • (x-y)
def densDiff (x y : E) (f g : X N → ℝ) : X N → ℝ :=
  fun t => (f t - g t) / ‖x-y‖
lemma unitV (d : D N) (x y : E) (t : X N) :
    d.V (unitDiff x y) t = (d.V x t - d.V y t) / ‖x-y‖ := by
  simp [unitDiff,D.V,D.P,div_eq_mul_inv]
  ring
lemma unitNorm {x y : E} (e : x ≠ y) : ‖unitDiff x y‖ = 1 := by
  rw [unitDiff,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr e))]
variable {y : E} {g : X N → ℝ}

lemma response (H : Setup d p) (a : State d p q z r) (b : State d p q y g) (t : X N) :
    ∃ c ∈ uIcc (r t) (g t),
      densDiff z y r g t = invSlope d.u (q/p-1) c * d.V (unitDiff z y) t := by
  obtain ⟨c,h,e⟩ := secant d.hu (one_pos.trans_le (H.one a.range)) (a.pos t) (b.pos t)
  refine ⟨c,h,?_⟩
  rw [a.eqn,b.eqn] at e
  rw [densDiff,e,unitV,mul_div_assoc]

lemma diffDom (H : Setup d p) (a : State d p q z r) (b : State d p q y g) (e : z ≠ y)
    {C : ℝ} (hc : 0 < C) (f : Dom d.b C r) (h : Dom d.b C g) :
    Dom d.b (d.u⁻¹*C^(1-d.u)) (densDiff z y r g) := by
  refine ⟨((a.cont.sub b.cont).div_const _).aestronglyMeasurable,fun x => ?_⟩
  obtain ⟨c,hc',eq⟩ := response H a b x
  have c0 : 0 < c := (lt_min (a.pos x) (b.pos x)).trans_le hc'.1
  have l : c ≤ C*coat N d.b x := hc'.2.trans
    (max_le ((le_abs_self _).trans (f.2 x)) ((le_abs_self _).trans (h.2 x)))
  have T := slopeBound d.hu d.u1 (one_pos.trans_le (H.one a.range)) c0 l
  rw [Real.mul_rpow hc.le (by unfold coat; positivity),← mul_assoc,coat,
    ← Real.rpow_mul (by positivity),show -d.b*(1-d.u) = -(d.b-d.s) by
      have U := d.hu
      unfold D.b;field_simp] at T
  rw [eq]
  simpa only [unitNorm e,mul_one,dec,coat] using d.prod (unitDiff z y) x T

lemma diffEq (a : State d p q z r) (b : State d p q y g) :
    d.box (d.R (densDiff z y r g)) = unitDiff z y := by
  have U := d.hu
  have P := a.nz
  have L := b.nz
  have i := d.row d.base.2.2.2 (by positivity) (a.dom le_rfl)
  have j := d.row d.base.2.2.2 (by positivity) (b.dom le_rfl)
  have R : d.R (densDiff z y r g) = d.V (unitDiff z y) := by
    funext x
    rw [unitV,← a.conv,← b.conv,D.R,D.R,D.R,
      ← integral_sub (i x) (j x),← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      simp only [densDiff,← mul_div_assoc,mul_sub])
  have e : ev (unitDiff z y) := fun t => by simp [unitDiff,a.even t,b.even t]
  rw [R]
  apply d.det (d.evb _) e
  exact d.packed (d.Vc _) (d.vr _) (by
    have B := (a.dom le_rfl)
    have h := d.far d.base.2.2.2 (by positivity) B
    have k := d.far d.base.2.2.2 (by positivity) (b.dom le_rfl)
    rw [a.conv] at h
    rw [b.conv] at k
    unfold Far at *
    simp only [unitV,mul_div_assoc',mul_sub]
    simpa using (h.sub k).div_const ‖z-y‖)

variable {Q : ℕ → ℝ} {Z Y : ℕ → E} {F G : ℕ → X N → ℝ}

lemma secCv (H : Setup d p) (a : ∀ i, State d p (Q i) (Z i) (F i))
    (b : ∀ i, State d p (Q i) (Y i) (G i))
    (A : Tendsto Q atTop (𝓝 (2*p))) (B : Tendsto Z atTop (𝓝 z))
    (L : Tendsto Y atTop (𝓝 z)) (x : X N) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 (d.W 0 z x)) ∧
      ∀ i, densDiff (Z i) (Y i) (F i) (G i) x = c i * d.V (unitDiff (Z i) (Y i)) x := by
  choose r hr e using fun i => response H (a i) (b i) x
  have s := solLimit H a A B
  have k : Tendsto r atTop (𝓝 (d.ρ 0 z x)) :=
    ((densityCv H a A B x).uIcc (densityCv H b A L x)).of_smallSets (Eventually.of_forall hr)
  refine ⟨fun i => invSlope d.u (Q i/p-1) (r i),?_,e⟩
  have v := slopeCv d.hu (d.elaw (by norm_num) s x).1 k (exponent H A)
  simpa only [D.W,D.B,H.left,H.right,invSlope,D.ρ] using v

lemma apart (H : Setup d p) (a : ∀ i, State d p (Q i) (Z i) (F i))
    (b : ∀ i, State d p (Q i) (Y i) (G i)) (n : ∀ i, Z i ≠ Y i)
    (A : Tendsto Q atTop (𝓝 (2*p))) (B : Tendsto Z atTop (𝓝 z))
    (L : Tendsto Y atTop (𝓝 z)) (h : d.Good 0 z) : False := by
  obtain ⟨M,m⟩ := (B.norm.max L.norm).bddAbove_range
  have mm (i) : ‖Z i‖ ≤ M ∧ ‖Y i‖ ≤ M := max_le_iff.mp (m ⟨i,rfl⟩)
  have mp := (a 0).nz.trans_le (mm 0).1
  have u := d.hu
  let C := d.u⁻¹ * (M^(1/d.u))^(1-d.u)
  have cp : 0 ≤ C := by unfold C; positivity
  let r := fun i => densDiff (Z i) (Y i) (F i) (G i)
  let f := fun i => unitDiff (Z i) (Y i)
  have D0 (i) : Dom d.b C (r i) :=
    diffDom H (a i) (b i) (n i) (by positivity) ((a i).dom (mm i).1) ((b i).dom (mm i).2)
  have E0 (i) : d.box (d.R (r i)) = f i := diffEq (a i) (b i)
  obtain ⟨S,K,R⟩ := d.compBox cp
  obtain ⟨g,_,φ,φs,J⟩ := K.tendsto_subseq (x:=f) (fun i => E0 i ▸ R _ (D0 i))
  have gn : ‖g‖ = 1 := tendsto_nhds_unique J.norm
    (tendsto_const_nhds.congr (fun i => (unitNorm (n (φ i))).symm))
  let r0 := fun x => d.W 0 z x * d.V g x
  have pt (x) : Tendsto (fun i => r (φ i) x) atTop (𝓝 (r0 x)) := by
    obtain ⟨c,t,e⟩ := secCv H a b A B L x
    exact ((t.comp φs.tendsto_atTop).mul (d.Vlim J x)).congr fun i => (e _).symm
  have D1 : Dom d.b C r0 :=
    ⟨((d.Wm _ _).mul (d.Vc _).measurable).aestronglyMeasurable,fun x =>
      le_of_tendsto (pt x).abs (Eventually.of_forall fun i => (D0 (φ i)).2 x)⟩
  have E1 : d.box (d.R r0) = g := tendsto_nhds_unique
    (d.boxcv cp (fun i => D0 (φ i)) D1 (Eventually.of_forall pt))
    (J.congr fun i => (E0 _).symm)
  have vc := d.boxR cp D1 (fun x y e => by simp only [r0,W,V,e])
  have gv : ev g := by rw [← E1]; exact d.evb _
  rw [E1] at vc
  have nul := d.nozero h g ⟨gv,vc.symm⟩
  exact norm_ne_zero_iff.mp (gn.trans_ne one_ne_zero) nul
end

-- A common strip for all original ground states.
section
lemma sameDensity (H : Setup d p) {g : X N → ℝ} (a : State d p q z r)
    (b : State d p q z g) : r = g := by
  funext x
  obtain ⟨c,_,e⟩ := secant d.hu (one_pos.trans_le (H.one a.range)) (a.pos x) (b.pos x)
  rw [a.eqn,b.eqn,sub_self,mul_zero] at e
  exact sub_eq_zero.mp e

-- If the strip failed, the two sequences would have the same limit. The
-- normalized secant then produces a nonzero vector in the endpoint kernel.
lemma strip (H : Setup d p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q, 2*p < q → q < 2*p+δ →
      ∀ (z y : E) (r g : X N → ℝ), State d p q z r → State d p q y g → z = y := by
  by_contra! bad
  obtain ⟨ε,_,pos,cv⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose Q lo hi Z Y F G a b n using fun i => bad (ε i) (pos i)
  have A : Tendsto Q atTop (𝓝 (2*p)) := by
    have v := cv.const_add (2*p)
    rw [add_zero] at v
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
      (fun i => (lo i).le) (fun i => (hi i).le)
  obtain ⟨C,hC⟩ := boundedV H a A
  obtain ⟨z,φ,m,u⟩ := compactV a hC
  have A' := A.comp m.tendsto_atTop
  have x := goodLimit H (fun i => a (φ i)) A' u
  obtain ⟨D,hD⟩ := boundedV H (fun i => b (φ i)) A'
  obtain ⟨y,ψ,k,v⟩ := compactV (fun i => b (φ i)) hD
  have A'' := A'.comp k.tendsto_atTop
  have y' := goodLimit H (fun i => b (φ (ψ i))) A'' v
  obtain rfl := d.uniq 0 x y'
  exact apart H (fun i => a (φ (ψ i))) (fun i => b (φ (ψ i))) (fun i => n (φ (ψ i)))
    A'' (u.comp k.tendsto_atTop) v x

lemma main (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) (hb : a < min 2 (N:ℝ))
    (hp : 1+a/N < p) (hp' : p < 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q, 2*p < q → q < 2*p+δ →
      ∀ f g : X N → ℝ, IsGroundState ⟨N,a,p,q⟩ f → IsGroundState ⟨N,a,p,q⟩ g →
      TranslationEquivalent f g := by
  have hn : 0 < (N:ℝ) := by positivity
  have pp : 0 < p := (by positivity : 0 < 1+a/N).trans hp
  have A : Parameters.IsAdmissible ⟨N,a,p,2*p⟩ := by
    refine ⟨hN,ha,hb.trans_le (min_le_right ..),?_,?_⟩
    · change ((N:ℝ)+a)/N < p
      rw [add_div,div_self hn.ne']
      exact hp
    · change 2*(N:ℝ)*p/((N:ℝ)+a) < 2*p
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [mul_pos ha pp]
  obtain ⟨d,rfl,h₁,h₂⟩ := D.ctx A hb hp' le_rfl
  have H : Setup d p := ⟨A,hp',h₁,by rw [h₂,mul_div_cancel_right₀ _ pp.ne']; norm_num⟩
  obtain ⟨δ,j,J⟩ := strip H
  refine ⟨δ,j,fun q l k f g U V => ?_⟩
  obtain ⟨z,r,Z,b,B⟩ := enter H l.le U
  obtain ⟨y,s,Y,c,C⟩ := enter H l.le V
  obtain rfl := J q l k _ _ _ _ Z Y
  obtain rfl := sameDensity H Z Y
  refine ⟨b-c,?_⟩
  filter_upwards [B,(measurePreserving_add_right volume (-(b-c))).quasiMeasurePreserving.ae C]
    with x h1 h2
  change g (x+ -(b-c)) = back p r (x+ -(b-c)-c) at h2
  rw [show x+ -(b-c)-c = x-b by abel] at h2
  exact h1.trans h2.symm
end

end N17
end

open TfcTf000

theorem Conjectures.Tfc.Tf017 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    ∀ (N : ℕ) (α p : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 1 + α/(N : ℝ) < p → p < 2 → ∃ d : ℝ, 0 < d ∧ ∀ q : ℝ, 2*p < q → q < 2*p+d → target N α p q) := by
  intro target N a p hN ha hb hp hp'
  obtain ⟨δ,j,J⟩ := N17.main hN ha hb hp hp'
  refine ⟨δ,j,?_⟩
  intro q l k u v U V
  have hn : 0 < (N : ℝ) := by positivity
  have pp : 0 < p := (by positivity : 0 < 1+a/N).trans hp
  have A : Parameters.IsAdmissible ⟨N,a,p,q⟩ := by
    refine ⟨hN,ha,hb.trans_le (min_le_right ..),?_,?_⟩
    · change ((N:ℝ)+a)/N < p
      rw [add_div,div_self hn.ne']
      exact hp
    · change 2*(N:ℝ)*p/((N:ℝ)+a) < q
      apply lt_trans _ l
      rw [div_lt_iff₀ (by positivity)]
      nlinarith only [mul_pos ha pp]
  exact J q l k u v (Slide015.raw_to_ground A U) (Slide015.raw_to_ground A V)
