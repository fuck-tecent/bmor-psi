import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveMono

/-! Weighted triangularity of the differential relations and the first
two product constraints. The weight of a variable is p^(1/6). After
normalization by the splitting parameter, an Euler derivative costs
at most the weight of a variable. -/

noncomputable section
namespace Dwork.FKM

variable {p : ℕ} [Fact p.Prime] {τ : Type} {T : τ → ℂ_[p]}
  {large e : Bool} {P : τ → EndW p}

namespace Pivot

lemma rad_ge (p : ℕ) [Fact p.Prime] : 1 ≤ rad p :=
  Real.one_le_rpow (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by norm_num)

lemma rad_pos (p : ℕ) [Fact p.Prime] : 0 < rad p := zero_lt_one.trans_le (rad_ge _)

lemma inv_gamma (hp : 101 < p) : ‖(dworkGamma p)⁻¹‖ ≤ rad p := by
  have hp' : (101:ℝ) < p := by exact_mod_cast hp
  rw [norm_inv, norm_dworkGamma, ← Real.rpow_neg (by positivity : 0 ≤ (p:ℝ))]
  unfold rad
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  rw [← neg_div, neg_neg, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma inv_int (hp : 101 < p) (z : ℤ) :
    ‖(dworkGamma p)⁻¹ * (z:ℂ_[p])‖ ≤ rad p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_padicComplex_le_one z)).trans
    (inv_gamma hp)

lemma norm_cx (hp : 101 < p) (e : Bool) (v : Idx) : ‖(cx e v : ℂ_[p])‖ ≤ rad p := by
  cases e
  · simpa [cx] using inv_int hp ((v 3 : ℤ) + v 5 - v 0)
  · simpa [cx] using inv_int hp ((v 3 : ℤ) + v 5 + 1 - v 0)

lemma norm_cy (hp : 101 < p) (large e : Bool) (v : Idx) : ‖(cy large e v : ℂ_[p])‖ ≤ rad p := by
  cases large
  · simpa [cy] using inv_int hp ((v 5 : ℤ) - v 1)
  · cases e
    · simpa [cy] using inv_int hp ((v 4 : ℤ) + v 5 - v 1)
    · simpa [cy] using inv_int hp ((v 4 : ℤ) + v 5 + 1 - v 1)

lemma norm_cz (hp : 101 < p) (v : Idx) : ‖(cz v : ℂ_[p])‖ ≤ rad p := by
  simpa [cz] using inv_int hp ((v 5 : ℤ) - v 2)

def deg (v : Idx) : ℕ := ∑ i, v i

lemma weight_deg (p : ℕ) [Fact p.Prime] (v : Idx) :
    (dworkWeight p 6 (1/6) v).1 = rad p ^ deg v := by
  unfold rad deg
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (p:ℝ)), Nat.cast_sum]
  rfl

lemma deg_add (v : Idx) (j : Fin 6) : deg (v + oneAt j) = deg v + 1 := by
  simp [deg, Pi.add_apply, oneAt, Finset.sum_add_distrib, Pi.single_apply]

lemma twoAt (v : Idx) (j : Fin 6) : v + Pi.single j 2 = v + oneAt j + oneAt j := by
  rw [add_assoc]
  exact congrArg (v + ·) (Pi.single_add j 1 1)

lemma threeAt (v : Idx) (j : Fin 6) :
    v + Pi.single j 3 = v + oneAt j + oneAt j + oneAt j := by
  rw [← twoAt, add_assoc]
  exact congrArg (v + ·) (Pi.single_add j 1 2)

variable {S : Idx → Prop} {j : Fin 6} {v w : Idx} {c : ℂ_[p]}

lemma term (d : ℕ) (hc : ‖c‖ ≤ rad p ^ d) (hs : S w) (ha : deg w + d ≤ deg v)
    (hd : deg w < deg v ∨ w j < v j) : Lower (p := p) S j v (c • mk w) := by
  refine Lower.atom _ _ hs ?_ ?_
  · change deg w < deg v ∨ (deg w = deg v ∧ w j < v j)
    omega
  · rw [weight_deg, weight_deg]
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg (rad_pos p).le _)).trans ?_
    rw [← pow_add, add_comm d]
    exact pow_le_pow_right₀ (rad_ge p) ha

lemma normal (hs : S w) (ha : deg w ≤ deg v)
    (hd : deg w < deg v ∨ w j < v j) : Lower S j v (mk w : W p) := by
  simpa only [one_smul] using term (j := j) (c := (1:ℂ_[p])) 0
    (by rw [norm_one, pow_zero]) hs ha hd

lemma short (d : ℕ) (hd : 0 < d) (hc : ‖c‖ ≤ rad p ^ d)
    (hs : S w) (ha : deg w + d ≤ deg v) : Lower (p := p) S j v (c • mk w) :=
  term d hc hs ha (Or.inl (by omega))

lemma linear (hc : ‖c‖ ≤ rad p) (hs : S w) (ha : deg w < deg v) :
    Lower (p := p) S j v (c • mk w) :=
  short 1 (by decide) (by rwa [pow_one]) hs ha

lemma scale {f : W p} (hc : ‖c‖ ≤ 1) (hf : Lower S j v f) : Lower S j v (c • f) := by
  induction hf with
  | zero => rw [smul_zero]; exact .zero
  | atom w b hw hd hb =>
    rw [smul_smul]
    refine .atom _ _ hw hd ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hc)
      (dworkWeight _ _ _ _).2.le).trans hb
  | add _ _ ha hb => rw [smul_add]; exact .add ha hb
  | sub _ _ ha hb => rw [smul_sub]; exact .sub ha hb

lemma basic {a b c d : W p} (hb : Lower S j v b) (hc : Lower S j v c) (hd : Lower S j v d) :
    Lower S j v (a - b - c - d - a) := by
  rw [show a-b-c-d-a = 0-b-c-d by abel]
  exact .sub (.sub (.sub .zero hb) hc) hd

lemma basic' {a b c : W p} (hb : Lower S j v b) (hc : Lower S j v c) :
    Lower S j v (a - b - c - a) := by
  rw [show a-b-c-a = 0-b-c by abel]
  exact .sub (.sub .zero hb) hc

lemma quadratic {a b c d : W p} (hb : Lower S j v b) (hc : Lower S j v c)
    (hd : Lower S j v d) : Lower S j v (a + b + c - d - a) := by
  rw [show a+b+c-d-a = b+c-d by abel]
  exact .sub (.add hb hc) hd

end Pivot
open Pivot

theorem pivot_ex (hp : 101 < p) (e : Bool) (hP : ∀ t, Proj S0 (P t)) :
    UniformPivot S0 0 1 (fun t => (P t).comp (ex e)) := by
  intro v hv
  refine ⟨1, norm_one, fun t => ?_⟩
  have h (w : Idx) := (hP t).on w trivial
  simp only [ContinuousLinearMap.comp_apply, ex_mk, map_sub, map_smul, h, one_smul]
  change Lower S0 0 (v + oneAt 0) (_ - mk (v + oneAt 0))
  refine basic (normal trivial ?_ ?_) (normal trivial ?_ ?_)
    (linear (norm_cx hp _ _) hv ?_)
  all_goals simp [deg_add, oneAt]

theorem pivot_ey (hp : 101 < p) (large e : Bool) (hP : ∀ t, Proj S1 (P t)) :
    UniformPivot S1 1 1 (fun t => (P t).comp (ey large e)) := by
  intro v hv
  refine ⟨1, norm_one, fun t => ?_⟩
  have hh (j : Fin 6) (hj : 0 ≠ j) : S1 (v + oneAt j) := by
    simpa [S1, S0, oneAt, hj] using hv
  have h1 := hh 1 (by decide)
  have h4 := hh 4 (by decide)
  have h5 := hh 5 (by decide)
  cases large
  · rw [ContinuousLinearMap.comp_apply, ey_mk_small, map_sub, map_sub, map_smul,
      (hP t).on _ h1, (hP t).on _ h5, (hP t).on _ hv, one_smul]
    refine basic' (normal h5 ?_ ?_) (linear (norm_cy hp _ _ _) hv ?_)
    all_goals simp [deg_add, oneAt]
  · rw [ContinuousLinearMap.comp_apply, ey_mk_big, map_sub, map_sub, map_sub, map_smul,
      (hP t).on _ h1, (hP t).on _ h4, (hP t).on _ h5, (hP t).on _ hv, one_smul]
    refine basic (normal h4 ?_ ?_) (normal h5 ?_ ?_) (linear (norm_cy hp _ _ _) hv ?_)
    all_goals simp [deg_add, oneAt]

theorem pivot_ez (hp : 101 < p) (hP : ∀ t, Proj S2 (P t)) :
    UniformPivot S2 2 1 (fun t => (P t).comp ez) := by
  intro v hv
  refine ⟨1, norm_one, fun t => ?_⟩
  have h2 : S2 (v + oneAt 2) := by simpa [S2, S1, S0, oneAt] using hv
  have h5 : S2 (v + oneAt 5) := by simpa [S2, S1, S0, oneAt] using hv
  rw [ContinuousLinearMap.comp_apply, ez_mk, map_sub, map_sub, map_smul,
    (hP t).on _ h2, (hP t).on _ h5, (hP t).on _ hv, one_smul]
  refine basic' (normal h5 ?_ ?_) (linear (norm_cz hp _) hv ?_)
  all_goals simp [deg_add, oneAt]

theorem pivot_R1 (hp : 101 < p) (A : Params large T) (hP : ∀ t, Proj S3 (P t))
    (hx : ∀ t f, P t (dxe e f) = 0) :
    UniformPivot S3 3 2 (fun t => (P t).comp (R1 (A.a t))) := by
  intro v hv
  refine ⟨1, norm_one, fun t => ?_⟩
  have h3 : S3 (v + oneAt 3) := by simpa [S3, S2, S1, S0, oneAt] using hv
  have h33 : S3 (v + oneAt 3 + oneAt 3) := by simpa [S3, S2, S1, S0, oneAt] using hv
  have h35 : S3 (v + oneAt 3 + oneAt 5) := by simpa [S3, S2, S1, S0, oneAt] using hv
  rw [ContinuousLinearMap.comp_apply, R1_mk, map_sub, proj_x (hx t), map_smul,
    (hP t).on _ h33, (hP t).on _ h35, (hP t).on _ h3, (hP t).on _ hv, one_smul, twoAt]
  refine quadratic (normal h35 ?_ ?_) (linear (norm_cx hp _ _) h3 ?_)
    (short 2 (by decide) (A.ha t) hv ?_)
  all_goals simp [deg_add, oneAt]

theorem pivot_R2 (hp : 101 < p) (A : Params large T) (hP : ∀ t, Proj S4 (P t))
    (hy : ∀ t f, P t (dye large e f) = 0) :
    UniformPivot S4 4 (if large then 2 else 1) (fun t => (P t).comp (R2 large (A.b t))) := by
  intro v hv
  refine ⟨1, norm_one, fun t => ?_⟩
  have h4 : S4 (v + oneAt 4) := by simpa [S4, S3, S2, S1, S0, oneAt] using hv
  cases large
  · rw [ContinuousLinearMap.comp_apply, R2_mk_small, A.small rfl, map_sub,
      one_smul, (hP t).on _ h4, (hP t).on _ hv, one_smul]
    change Lower S4 4 (v + oneAt 4) (mk (v + oneAt 4) - mk v - mk (v + oneAt 4) : W p)
    rw [show (mk (v + oneAt 4) - mk v - mk (v + oneAt 4) : W p) = 0 - mk v by abel]
    exact .sub .zero (normal hv (by simp [deg_add]) (Or.inl (by simp [deg_add])))
  · have h44 : S4 (v + oneAt 4 + oneAt 4) := by simpa [S4, S3, S2, S1, S0, oneAt] using hv
    have h45 : S4 (v + oneAt 4 + oneAt 5) := by simpa [S4, S3, S2, S1, S0, oneAt] using hv
    simp only [ite_true, ContinuousLinearMap.comp_apply, R2_mk_big, map_sub,
      proj_y_big (hy t), map_smul, (hP t).on _ h44, (hP t).on _ h45,
      (hP t).on _ h4, (hP t).on _ hv, one_smul, twoAt]
    refine quadratic (normal h45 ?_ ?_) (linear (norm_cy hp _ _ _) h4 ?_)
      (short 2 (by decide) (A.hb t) hv ?_)
    all_goals simp [deg_add, oneAt]

end Dwork.FKM
