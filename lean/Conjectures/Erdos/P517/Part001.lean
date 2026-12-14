import Conjectures.Erdos.P517.Part000

-- Erdős 517. Fabry gaps and entire functions.
-- Based on the mathematics of Liam Price and Jordan Rippon.
-- See the main theorem file for attribution and references.

-- A reciprocal Blaschke factor has exactly unit modulus on the outer circle.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped ComplexConjugate

def reflector (D : ℝ) (c z : ℂ) := ((D:ℂ)^2 - conj c*z) / (D*(z-c))

variable {D a r : ℝ} {z c : ℂ}

lemma reflector_diff (D : ℝ) (c z : ℂ) (hd : 0 < D) (hz : z ≠ c) :
    DifferentiableAt ℂ (reflector D c) z := by
  have hd' : (D:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hi : DifferentiableAt ℂ (fun x : ℂ => x) z := differentiableAt_id
  have hg : (D:ℂ)*(z-c) ≠ 0 := mul_ne_zero hd' (sub_ne_zero.mpr hz)
  exact ((hi.const_mul (conj c)).const_sub ((D:ℂ)^2)).fun_div
    ((hi.sub_const c).const_mul (D:ℂ)) hg

lemma reflector_eq (hd : 0 < D) (hc : ‖c‖ ≤ 1) (h1 : 1 < D) (hz : ‖z‖ = D) :
    ‖reflector D c z‖ = 1 := by
  have he : (D:ℂ)^2 = z*conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,Complex.ofReal_pow]
  have nz : z ≠ c := fun e => by rw [e] at hz; linarith
  rw [reflector,norm_div,he,mul_comm (conj c),←mul_sub,←map_sub,norm_mul,
    Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le,hz,
    div_self (mul_ne_zero hd.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr nz)))]

lemma reflector_inside (hd : 1 ≤ D) (hd' : D ≤ 2) (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ D)
    (hr : 0 < r) (he : ‖z-c‖ = r) : ‖reflector D c z‖ ≤ 6/r := by
  have hp : 0 < D := by linarith
  rw [reflector,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,he]
  apply div_le_div₀ (by norm_num) _ hr (le_mul_of_one_le_left hr.le hd)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hp.le,norm_mul,Complex.norm_conj]
  nlinarith only [hd,hd',mul_le_mul hc hz (norm_nonneg z) zero_le_one]

lemma reflector_origin (hd : 0 < D) (hc : 0 < ‖c‖) (hc' : ‖c‖ ≤ 1) :
    D ≤ ‖reflector D c 0‖ := by
  simp only [reflector,mul_zero,sub_zero,zero_sub,norm_div,norm_pow,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hd.le,norm_neg]
  rw [le_div_iff₀ (mul_pos hd hc),←mul_assoc,sq]
  exact mul_le_of_le_one_right (by positivity) hc'

end FabryGap
end

-- Propagation from an off-centre disk by the maximum modulus principle.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {D r M m : ℝ} {c : ℂ} {F : ℂ → ℂ}

theorem two_circles (hf : Entire F) (hd : 1 < D) (hd' : D ≤ 2)
    (hr : 0 < r) (hc : r < ‖c‖) (hc' : ‖c‖ ≤ 1)
    (ho : ∀ z, ‖z‖ ≤ D → ‖F z‖ ≤ M)
    (hi : ∀ z, ‖z-c‖ ≤ r → ‖F z‖ ≤ m)
    (k : ℕ) (hk : m * (6/r)^k ≤ M) :
    ‖F 0‖ * D^k ≤ M := by
  let U : Set ℂ := {z | ‖z‖ < D} ∩ {z | r < ‖z-c‖}
  have op : IsOpen U := (isOpen_lt continuous_id.norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  have bd : Bornology.IsBounded U := (isBounded_ball (x := (0:ℂ)) (r := D)).subset
    (fun z hz => by simpa using hz.1)
  have closed : closure U ⊆ {z | ‖z‖ ≤ D} ∩ {z | r ≤ ‖z-c‖} :=
    closure_minimal (fun z h => ⟨(show ‖z‖ < D from h.1).le,(show r < ‖z-c‖ from h.2).le⟩)
      ((isClosed_le continuous_id.norm continuous_const).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
  have hd0 : 0 < D := by linarith
  let G := fun z => F z * (reflector D c z)^k
  have hdif : DifferentiableOn ℂ G (closure U) := by
    intro z hz
    have ne : z ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le (closed hz).2))
    exact ((hf z).mul ((reflector_diff D c z hd0 ne).pow _)).differentiableWithinAt
  have on_edge : ∀ z ∈ frontier U, ‖G z‖ ≤ M := by
    intro z hz
    rw [frontier,op.interior_eq] at hz
    obtain ⟨hz₁,hz₂⟩ := closed hz.1
    change ‖z‖ ≤ D at hz₁
    change r ≤ ‖z-c‖ at hz₂
    unfold G
    rw [norm_mul,norm_pow]
    rcases hz₁.eq_or_lt with e | e
    · rw [reflector_eq hd0 hc' hd e,one_pow,mul_one]
      exact ho _ hz₁
    have he : ‖z-c‖ = r := le_antisymm (not_lt.mp fun h => hz.2 ⟨e,h⟩) hz₂
    refine le_trans ?_ hk
    exact mul_le_mul (hi _ he.le) (pow_le_pow_left₀ (norm_nonneg _)
      (reflector_inside hd.le hd' hc' hz₁ hr he) _) (by positivity) ((norm_nonneg _).trans (hi _ he.le))
  have hmem : (0:ℂ) ∈ U := ⟨by simpa using hd0,by simpa using hc⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le bd hdif.diffContOnCl
    on_edge (subset_closure hmem)
  unfold G at h
  rw [norm_mul,norm_pow] at h
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0.le
    (reflector_origin hd0 (hr.trans hc) hc') _) (norm_nonneg _)) h

end FabryGap
end

-- Working radii for the normalized derivative matrices.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {a b c x y L : ℝ}

lemma merge (h1 : a+1 ≤ c) (h2 : b+1 ≤ c) : exp a + exp b ≤ exp c :=
  exp_sum le_rfl le_rfl h1 h2

lemma merge_lt (h1 : a+1 < c) (h2 : b+1 < c) : exp a + exp b < exp c := by
  obtain ⟨d,hd,he⟩ := exists_between (max_lt h1 h2)
  exact (merge (le_max_left _ _ |>.trans hd.le) (le_max_right _ _ |>.trans hd.le)).trans_lt
    (exp_lt_exp.mpr he)

lemma exp_tiny (ha : a ≤ -2) : exp a < 1/2 := by
  rw [show a = - -a by ring,exp_neg,inv_eq_one_div,one_div_lt_one_div (exp_pos _) (by norm_num : (0:ℝ)<2)]
  linarith only [ha,add_one_le_exp (-a)]

lemma exp_at_most_two (ha : a ≤ 1/2) : exp a ≤ 2 := by
  rw [←log_le_log_iff (exp_pos _) (by norm_num : (0:ℝ) < 2),log_exp]
  linarith only [ha,log_two_gt_d9]

lemma exp_close (ha : a ≤ -2) : exp (exp a) ≤ 2 := exp_at_most_two (exp_tiny ha).le

lemma Grand.factor (hl : Grand L) {C : ℝ} (hC : C ≤ 1000000) :
    C*L ≤ exp (2*log L) := by
  convert (mul_le_mul_of_nonneg_right (hC.trans hl.large) hl.pos.le) using 1
  rw [two_mul,exp_add,exp_log hl.pos]

def jetOuter (L : ℝ) := exp (exp (-(10*log L)))
def core (L : ℝ) := exp (-(7*L))
def micro (L : ℝ) := exp (-(8*L))

lemma jetOuter_pos (L : ℝ) : 1 < jetOuter L := one_lt_exp_iff.mpr (exp_pos _)
lemma jetOuter_le (hl : Grand L) : jetOuter L ≤ 2 :=
  exp_close (by linarith only [hl.logs])
lemma core_pos (L : ℝ) : 0 < core L := exp_pos _
lemma micro_pos (L : ℝ) : 0 < micro L := exp_pos _

lemma inner_cost (hl : Grand L) : 6/core L ≤ exp (8*L) := by
  rw [div_le_iff₀ (core_pos _),core,←exp_add]
  exact exp_lift (by norm_num) (by linarith only [hl.large])

end FabryGap
end

-- Transfer double exponential decay from the microscopic disk to zero.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {L e : ℝ} {F : ℂ → ℂ} {c : ℂ}

theorem propagate (hl : Grand L) (he : L/20 ≤ e) (hf : Entire F)
    (hc : core L < ‖c‖) (hc' : ‖c‖ ≤ 1)
    (big : ∀ z, ‖z‖ ≤ jetOuter L → ‖F z‖ ≤ exp (exp (e - 50*log L)))
    (small : ∀ z, ‖z-c‖ ≤ core L → ‖F z‖ ≤ exp (-exp (e - 2*log L))) :
    ‖F 0‖ ≤ exp (-exp (e - 16*log L)) := by
  let k := ⌈exp (e - 5*log L)⌉₊
  have hc1 : 0 ≤ e - 5*log L := by linarith only [he,hl.logroom,hl.large]
  have upper : (k:ℝ)*(8*L) ≤ exp (e - 2*log L) := exp_mul_to (ceil_exp hc1)
    (hl.factor (by norm_num : (8:ℝ) ≤ 1000000)) (by linarith only [hl.large])
    (by linarith only [hl.logs])
  have inner : exp (-exp (e - 2*log L)) * (6/core L)^k ≤ exp (exp (e - 50*log L)) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (by norm_num) (core_pos _).le) (inner_cost hl) k) (exp_pos _).le).trans ?_
    rw [←exp_nat_mul,←exp_add,exp_le_exp]
    linarith only [upper,exp_pos (e - 50*log L)]
  have hp := two_circles hf (jetOuter_pos _) (jetOuter_le hl)
    (core_pos _) hc hc' big small k inner
  have lo : exp (e - 15*log L) ≤ (k:ℝ)*exp (-(10*log L)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    linarith
  have total : exp (e-50*log L) + exp (e-16*log L) ≤ (k:ℝ)*exp (-(10*log L)) :=
    (merge (by linarith only [hl.logs]) (by linarith only [hl.logs])).trans lo
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans (jetOuter_pos L)) k)
  apply hp.trans
  rw [jetOuter,←exp_nat_mul,←exp_add,exp_le_exp]
  linarith only [total]

end FabryGap
end

-- Entrywise error bounds for determinants.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Matrix Real
open scoped Classical
variable {ι : Type} {B δ : ℝ}

lemma product_change [Fintype ι] (x y : ι → ℂ) (s : Finset ι) (hb : 1 ≤ B)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B) (hd : 0 ≤ δ)
    (he : ∀ i, ‖x i-y i‖ ≤ δ) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ (s.card:ℝ)*B^s.card*δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hp : 0 ≤ B := zero_le_one.trans hb
    rw [Finset.card_insert_of_notMem hj,Finset.prod_insert hj,Finset.prod_insert hj]
    have eq (a b : ℂ) : x j*a - y j*b = x j*(a-b)+(x j-y j)*b := by ring
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hx _) ih (norm_nonneg _) hp)
      (mul_le_mul (he _) (product_cost _ y (fun _ _ => hy _)) (norm_nonneg _) hd)).trans ?_
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg hd (pow_nonneg hp s.card))]

lemma det_change [Fintype ι] [DecidableEq ι] (A E : Matrix ι ι ℂ) (hb : 1 ≤ B)
    (hx : ∀ i j, ‖A i j‖ ≤ B) (hy : ∀ i j, ‖E i j‖ ≤ B)
    (hd : 0 ≤ δ) (he : ∀ i j, ‖A i j-E i j‖ ≤ δ) :
    ‖A.det-E.det‖ ≤ (Fintype.card ι).factorial *
      ((Fintype.card ι:ℝ)*B^(Fintype.card ι)*δ) := by
  rw [det_apply',det_apply',←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have step (σ : Equiv.Perm ι) : ‖((σ.sign:ℤ):ℂ)*(∏ i, A (σ i) i) -
      ((σ.sign:ℤ):ℂ)*(∏ i, E (σ i) i)‖ ≤ (Fintype.card ι:ℝ)*B^(Fintype.card ι)*δ := by
    rw [←mul_sub,norm_mul,det_sign,one_mul]
    exact product_change _ _ Finset.univ hb (fun _ => hx _ _) (fun _ => hy _ _) hd (fun _ => he _ _)
  simpa [Fintype.card_perm] using Finset.sum_le_card_nsmul Finset.univ
    (fun σ : Equiv.Perm ι => ‖((σ.sign:ℤ):ℂ)*(∏ i, A (σ i) i) -
      ((σ.sign:ℤ):ℂ)*(∏ i, E (σ i) i)‖) _ (fun σ _ => step σ)

end FabryGap
end

-- A matrix whose rows approach a fixed lower dimensional space has small determinant.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Matrix Module
variable {I : Finset ℂ} {m : ℕ} {B D : ℝ}

lemma det_close (A : Matrix (Fin m) (Fin m) ℂ)
    (V : Submodule ℂ (Vec I)) (hm : finrank ℂ V < m)
    (T : Vec I →ₗ[ℂ] (Fin m → ℂ))
    (hb : 0 ≤ B) (hd : 0 ≤ D)
    (ha : ∀ i j, ‖A i j‖ ≤ exp B)
    (h : ∀ i, ∃ v ∈ V, ∀ j, ‖A i j - T v j‖ ≤ exp (-D)) :
    ‖A.det‖ ≤ m.factorial * ((m:ℝ)*exp ((m:ℝ)*(B+1))*exp (-D)) := by
  choose v hv err using h
  let E : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i => T (v i)
  have hz : E.det = 0 := by
    apply det_eq_zero_of_not_linearIndependent_rows
    intro hli
    have hspan : Submodule.span ℂ (Set.range E.row) ≤ V.map T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨v i,hv i,rfl⟩
    have bad := (Submodule.finrank_mono hspan).trans (Submodule.finrank_map_le T V)
    rw [finrank_span_eq_card hli,Fintype.card_fin] at bad
    exact hm.not_ge bad
  have hu (i j) : ‖E i j‖ ≤ exp (B+1) := by
    calc
      _ = ‖A i j - (A i j - T (v i) j)‖ := by rw [sub_sub_cancel]; rfl
      _ ≤ _ := (norm_sub_le _ _).trans (exp_sum (ha i j) (err i j) le_rfl (by linarith))
  have hh := det_change A E (one_le_exp_iff.mpr (show 0 ≤ B+1 by linarith))
    (fun i j => (ha i j).trans (exp_le_exp.mpr (by linarith)))
    hu (exp_pos (-D)).le err
  rw [hz,sub_zero,Fintype.card_fin,←exp_nat_mul] at hh
  exact hh

end FabryGap
end

-- Logarithmic scale estimates for the upper determinant bound.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Matrix Module
structure Level (L e : ℝ) (m : ℕ) : Prop where
  g : Grand L
  lo : L/20 ≤ e
  count : (m:ℝ) ≤ L^3

namespace Level
variable {L e : ℝ} {m : ℕ} (q : Level L e m)

include q

lemma early {d : ℝ} (hd : d ≤ 1000) : L/100 + 10 ≤ e - d*log L := by
  linarith only [q.lo,q.g.large,q.g.logroom,mul_le_mul_of_nonneg_right hd q.g.lp.le]

lemma mid {d : ℝ} (hd : d ≤ 1000) : toll L ≤ exp (e-d*log L) :=
  exp_le_exp.mpr (by linarith only [q.early hd])

lemma piece {d : ℝ} (hd : d ≤ 1000) : 1 ≤ exp (e-d*log L) :=
  (toll_one q.g).trans (q.mid hd)

lemma m_toll : (m:ℝ) ≤ toll L := q.count.trans (poly_toll q.g (by decide))

lemma factorial : (m.factorial:ℝ) ≤ exp (toll L) := fact_small q.g q.count

lemma log_m : (m:ℝ) ≤ exp (3*log L) := by
  have h := q.count
  rw [q.g.lpow] at h
  simpa using h

lemma order_cost {n : ℕ} (hn : (n:ℝ) ≤ exp (e-100*log L)) :
    n*(8*L) ≤ exp (e - 98*log L) :=
  exp_mul_to hn (q.g.factor (by norm_num)) (by linarith only [q.g.large]) (by linarith)

lemma mc : (m:ℝ)*(exp (e-90*log L)+1) ≤ exp (e-86*log L) := by
  apply exp_mul_to q.log_m (exp_sum_one le_rfl (b := e-89*log L)
    (by linarith only [q.g.logs]) (by linarith only [q.early (by norm_num : (89:ℝ) ≤ 1000),q.g.large]))
    (by positivity)
  linarith

lemma det_bound (A : Matrix (Fin m) (Fin m) ℂ) (ha : ∀ i j, ‖A i j‖ ≤ exp (exp (e-90*log L))) :
    ‖A.det‖ ≤ exp (exp (e-50*log L)) := by
  have hu := det_cost A ha
  rw [Fintype.card_fin,←exp_nat_mul] at hu
  have h := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (show (0:ℝ) ≤ 1 by norm_num)) (Nat.cast_nonneg m)).trans q.mc
  refine hu.trans (exp_mul_to q.factorial le_rfl (exp_pos _).le ?_)
  exact exp_sum (q.mid (by norm_num : (86:ℝ) ≤ 1000)) h
    (by linarith only [q.g.logs]) (by linarith only [q.g.logs])
end Level

end FabryGap
end

-- A rank deficit forces a determinant saving larger than all arithmetic losses.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Matrix Module
namespace Level
variable {L e : ℝ} {m : ℕ} (q : Level L e m)
include q

lemma gain : toll L + (3*log L + exp (e-86*log L)) ≤ exp (e-80*log L) := by
  have h : 3*log L ≤ toll L := le_trans
    (show 3*log L ≤ L/100 by linarith only [q.g.logs,q.g.logroom])
    (by unfold toll; linarith only [add_one_le_exp (L/100)])
  exact exp_sum (q.mid (by norm_num : (86:ℝ) ≤ 1000))
    (exp_sum (h.trans (q.mid (by norm_num : (86:ℝ) ≤ 1000))) le_rfl
      (c := e-85*log L) (by linarith only [q.g.logs]) (by linarith only [q.g.logs]))
    (by linarith only [q.g.logs]) (by linarith only [q.g.logs])

lemma det_low {I : Finset ℂ} (A : Matrix (Fin m) (Fin m) ℂ)
    (V : Submodule ℂ (Vec I)) (hm : finrank ℂ V < m)
    (T : Vec I →ₗ[ℂ] (Fin m → ℂ))
    (ha : ∀ i j, ‖A i j‖ ≤ exp (exp (e-90*log L)))
    (h : ∀ i, ∃ v ∈ V, ∀ j, ‖A i j - T v j‖ ≤ exp (-exp (e-log L))) :
    ‖A.det‖ ≤ exp (-exp (e-2*log L)) := by
  refine (det_close A V hm T (exp_pos _).le (exp_pos _).le ha h).trans ?_
  have hp := exp_mul_le q.log_m (exp_le_exp.mpr q.mc) (exp_pos _).le
  have hn := exp_mul_le hp (le_refl (exp (-exp (e-log L)))) (exp_pos _).le
  refine exp_mul_to q.factorial hn (by positivity) ?_
  have hcost : exp (e-80*log L) + exp (e-2*log L) ≤ exp (e-log L) :=
    merge (by linarith only [q.g.logs]) (by linarith only [q.g.logs])
  linarith only [hcost,q.gain]

lemma avoid : exp (e - 16*log L) > (m:ℝ)*exp (e-90*log L) + toll L := by
  have h := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (show (0:ℝ) ≤ 1 by norm_num)) (Nat.cast_nonneg m)).trans q.mc
  exact (add_le_add h (q.mid (by norm_num : (86:ℝ) ≤ 1000))).trans_lt
    (merge_lt (by linarith only [q.g.logs]) (by linarith only [q.g.logs]))
end Level

end FabryGap
end

-- Normalized Taylor rows commute with projections and quotient maps.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

def derivRow (n : ℕ) (f : ℂ → V) (z : ℂ) : V :=
  ((n.factorial:ℂ)⁻¹) • iteratedDeriv n f z

variable [CompleteSpace V] [CompleteSpace W] {f : ℂ → V}

lemma hol_iter (hf : Differentiable ℂ f) (n : ℕ) : Differentiable ℂ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma hol_row (hf : Differentiable ℂ f) (n : ℕ) : Differentiable ℂ (derivRow n f) :=
  (hol_iter hf n).const_smul _

lemma apply_iter (hf : Differentiable ℂ f) (T : V →L[ℂ] W) (n : ℕ) :
    iteratedDeriv n (T ∘ f) = T ∘ iteratedDeriv n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ (f := f)]
    funext z
    exact (T.hasFDerivAt.comp_hasDerivAt z ((hol_iter hf n) z).hasDerivAt).deriv

lemma apply_row (hf : Differentiable ℂ f) (T : V →L[ℂ] W) (n : ℕ) (z : ℂ) :
    T (derivRow n f z) = derivRow n (T ∘ f) z := by
  rw [derivRow,derivRow,map_smul,apply_iter hf T]
  rfl

lemma row_scalar (f : ℂ → ℂ) (n : ℕ) : derivRow n f 0 = cf f n := by
  rw [derivRow,smul_eq_mul,cf,div_eq_mul_inv,mul_comm]

lemma row_bound (hf : Differentiable ℂ f) {z : ℂ} {R C : ℝ} (hr : 0 < R)
    (h : ∀ w, ‖w-z‖ = R → ‖f w‖ ≤ C) (n : ℕ) :
    ‖derivRow n f z‖ ≤ C / R^n := by
  have b := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf.diffContOnCl
    (fun w hw => h w (by simpa [dist_eq_norm] using hw))
  have pos : 0 < (n.factorial:ℝ) := by positivity
  rw [derivRow,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ pos,←mul_div_assoc]
  exact b

lemma row_log (hf : Differentiable ℂ f) {z : ℂ} {R C : ℝ}
    (h : ∀ w, ‖w-z‖ = exp (-R) → ‖f w‖ ≤ exp C) (n : ℕ) :
    ‖derivRow n f z‖ ≤ exp (C+n*R) := by
  have b := row_bound hf (exp_pos _) h n
  rwa [←exp_nat_mul,←exp_sub,mul_neg,sub_neg_eq_add] at b

end FabryGap
end

-- Differentiate the original rotated functions before scaling the columns.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Polynomial Real Matrix
variable {I : Finset ℂ} {m : ℕ} {P : ℂ[X]} {g F : ℂ → ℂ} {r : ℝ}

def wave (I : Finset ℂ) (F : ℂ → ℂ) (r : ℝ) (z : ℂ) : Vec I :=
  fun i => F (i.val * (exp r * z))

lemma wave_hol (h : Entire F) (I : Finset ℂ) (r : ℝ) : Differentiable ℂ (wave I F r) := by
  intro z
  rw [differentiableAt_pi]
  intro i
  exact ((h.comp (differentiable_const _ |>.mul (differentiable_const _ |>.mul
    differentiable_id))) z)

lemma wave_row (h : Entire F) (r : ℝ) (n : ℕ) (z : ℂ) (i : ↥I) :
    derivRow n (wave I F r) z i = derivRow n (fun w => F (i.val*(exp r*w))) z :=
  apply_row (wave_hol h I r) (ContinuousLinearMap.proj i) n z

lemma wave_zero (h : Entire F) (r : ℝ) (n : ℕ) (i : ↥I) :
    derivRow n (wave I F r) 0 i = (cf F n * (exp r : ℂ)^n) * i.val^n := by
  rw [wave_row h,row_scalar,(((expand h).rescale i.val).rescale (exp r)).coeffs]
  ring

def rescaleCols (b : Fin m → ↥I) (w : Vec I) : Vec I →ₗ[ℂ] (Fin m → ℂ) where
  toFun v j := Complex.exp (-w (b j)) * v (b j)
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

def table (P : ℂ[X]) (g : ℂ → ℂ) (r : ℝ) (a : Fin m → ℕ) (b : Fin m → ↥I)
    (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i => rescaleCols b (wave I g r z)
    (derivRow (a i) (wave I (pe P g) r) z)

lemma table_eq (P : ℂ[X]) (g : ℂ → ℂ) (r : ℝ) (a : Fin m → ℕ) (b : Fin m → ↥I)
    (z : ℂ) (i j) : table P g r a b z i j =
      Complex.exp (-wave I g r z (b j)) * derivRow (a i) (wave I (pe P g) r) z (b j) := rfl

lemma holo_det {M : ℂ → Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ i j, Entire (fun z => M z i j)) : Entire (fun z => (M z).det) := by
  simp only [det_apply']
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.fun_mul (differentiable_const _)
  exact Differentiable.fun_finsetProd fun i _ => h _ _

lemma table_hol (hg : Entire g) (P : ℂ[X]) (r : ℝ) (a : Fin m → ℕ) (b : Fin m → ↥I) :
    Entire (fun z => (table P g r a b z).det) := by
  apply holo_det
  intro i j
  simp only [table_eq]
  apply Differentiable.fun_mul
  · exact fun z => ((differentiableAt_pi.mp (wave_hol hg I r z) (b j)).neg).cexp
  exact fun z => differentiableAt_pi.mp (hol_row (wave_hol (entire_pe P hg) I r) (a i) z) (b j)

end FabryGap
end

-- At zero a selected determinant is an explicitly weighted Fourier minor.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial Matrix
variable {I : Finset ℂ} {m n h : ℕ} {P : ℂ[X]} {g : ℂ → ℂ} {s r L e : ℝ}

def cut (L e : ℝ) := e-100*log L

lemma tag_facts (hn : n ∈ tagged P g s (cut L e)) :
    (n:ℝ) ≤ exp (e-100*log L) ∧
    exp (-exp (e-100*log L)) ≤ mass (pe P g) (exp s) n :=
  (mem_marked (exp_pos _).le).mp hn

lemma mass_rescale (F : ℂ → ℂ) (r s : ℝ) (n : ℕ) :
    mass F (exp s) n * exp (n*(r-s)) = mass F (exp r) n := by
  rw [mass,mass,mul_assoc,←exp_nat_mul,←exp_add,←exp_nat_mul]
  ring_nf

lemma visible_row (f : Frame P g s L) (q : Level L e m) (hr : 0 ≤ r)
    (hn : n ∈ tagged P g s (cut L e)) :
    exp (-exp (e-90*log L)) ≤ ‖cf (pe P g) n*(exp r:ℂ)^n‖ := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  change _ ≤ mass (pe P g) (exp r) n
  obtain ⟨ho,hm⟩ := tag_facts hn
  rw [←mass_rescale _ _ s]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
  rw [←exp_add,exp_le_exp]
  have hcost : (n:ℝ)*(s-r) ≤ exp (e-98*log L) := by
    refine le_trans ?_ (q.order_cost ho)
    exact mul_le_mul_of_nonneg_left (by linarith only [f.top,hr,f.large.large]) (Nat.cast_nonneg _)
  have hs : exp (e-100*log L) + exp (e-98*log L) ≤ exp (e-90*log L) :=
    merge (by linarith only [q.g.logs]) (by linarith only [q.g.logs])
  linarith only [hcost,hs]

lemma table_lower (f : Frame P g s L) (o : Orbit I h L) (q : Level L e m) (hr : 0 ≤ r)
    (a : Fin m → ↥(tagged P g s (cut L e))) (b : Fin m → ↥I)
    (hn : ((samples I (tagged P g s (cut L e))).submatrix a b).det ≠ 0) :
    exp (-exp (e-16*log L)) < ‖(table P g r (fun i => (a i).val) b 0).det‖ := by
  let M := (samples I (tagged P g s (cut L e))).submatrix a b
  let v := fun i => cf (pe P g) (a i).val * (exp r:ℂ)^(a i).val
  have he : table P g r (fun i => (a i).val) b 0 = Matrix.of fun i j => v i * M i j := by
    ext i j
    rw [table_eq,wave_zero (entire_pe P f.hol)]
    simp [wave,f.vanish,v,M,samples]
  rw [he,det_mul_column,norm_mul,norm_prod]
  have hu (i j) : M i j ^ h = 1 := by
    change ((b j).val^(a i).val)^h = 1
    rw [←pow_mul,mul_comm,pow_mul,o.roots _ (b j).prop,one_pow]
  have hdet := minor_size q.g (by simpa using q.count) o.bound o.pos M hu hn
  have hrow : (∏ _ : Fin m, exp (-exp (e-90*log L))) ≤ ∏ i, ‖v i‖ :=
    Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => visible_row f q hr (a i).prop
  refine lt_of_lt_of_le ?_ (mul_le_mul hrow hdet (exp_pos _).le (by positivity))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←exp_nat_mul,←exp_add,exp_lt_exp]
  linarith only [q.avoid]

end FabryGap
end

-- Circle derivative and variation estimates used at all three scales.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {F : ℂ → ℂ} {R B D : ℝ} {z c w : ℂ}

lemma norm_jump (x y : ℂ) : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
  simpa using norm_add_le (x-y) y

lemma norm_triangle (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa using norm_add_le (x-y) (y-z)

lemma local_deriv (hf : DifferentiableOn ℂ F (closedBall c (D+R))) (hr : 0 < R)
    (h : ∀ v, ‖v-c‖ ≤ D+R → ‖F v‖ ≤ B) (hz : ‖z-c‖ ≤ D) :
    ‖deriv F z‖ ≤ B / R := by
  have sub : closure (ball z R) ⊆ closedBall c (D+R) := by
    rw [closure_ball _ hr.ne']
    intro v hv
    rw [mem_closedBall,dist_eq_norm] at hv ⊢
    linarith only [norm_triangle v z c,hv,hz]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hf.mono sub).diffContOnCl
  intro v hv
  rw [mem_sphere,dist_eq_norm] at hv
  exact h _ (by linarith only [hv,hz,norm_triangle v z c])

lemma local_change (hf : DifferentiableOn ℂ F (closedBall c (D+R))) (hr : 0 < R)
    (h : ∀ v, ‖v-c‖ ≤ D+R → ‖F v‖ ≤ B) (hz : ‖z-c‖ ≤ D) (hw : ‖w-c‖ ≤ D) :
    ‖F w-F z‖ ≤ B / R * ‖w-z‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall c D)
    ?_ ?_ (convex_closedBall _ _) (by rwa [mem_closedBall,dist_eq_norm])
    (by rwa [mem_closedBall,dist_eq_norm])
  · intro v hv
    apply hf.differentiableAt
    apply closedBall_mem_nhds_of_mem
    exact mem_ball.mpr ((mem_closedBall.mp hv).trans_lt (lt_add_of_pos_right _ hr))
  · intro v hv
    exact local_deriv hf hr h (by rwa [mem_closedBall,dist_eq_norm] at hv)

lemma disc_change (hf : Entire F) (hr : 0 < R)
    (h : ∀ v, ‖v‖ ≤ D+R → ‖F v‖ ≤ B) (hz : ‖z‖ ≤ D) (hw : ‖w‖ ≤ D) :
    ‖F w-F z‖ ≤ B / R * ‖w-z‖ := by
  exact local_change (c := 0) hf.differentiableOn hr
    (D := D) (fun v hv => h _ (by simpa using hv)) (by simpa) (by simpa)

lemma exp_spacing {x y d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (he : x+d ≤ y) :
    exp x + d ≤ exp y := by
  refine le_trans ?_ (exp_le_exp.mpr he)
  rw [exp_add]
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp d) (exp_pos x).le
  have h := one_le_exp_iff.mpr hx
  nlinarith only [b,h,hd]

end FabryGap
end

-- Control changes of every exponent uniformly on the supporting disks.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {L e s r : ℝ} {P : ℂ[X]} {g : ℂ → ℂ} {I : Finset ℂ} {z w : ℂ}

lemma margin (hl : Grand L) :
    jetOuter L + exp (-(4*L)) + exp (-(5*log L)) ≤ exp (exp (-(3*log L))) := by
  rw [add_assoc]
  apply exp_spacing (exp_pos _).le (by positivity)
  have hu : exp (-(4*L)) + exp (-(5*log L)) ≤ exp (-(4*log L)) :=
    merge (by linarith only [hl.logroom,hl.large]) (by linarith only [hl.logs])
  exact exp_sum le_rfl hu (by linarith only [hl.logs]) (by linarith only [hl.logs])

lemma orbit_norm {x : ℂ} (hx : ‖x‖ = 1) (r : ℝ) (v : ℂ) :
    ‖x * (exp r * v)‖ = exp r * ‖v‖ := by
  rw [norm_mul,hx,one_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]

lemma Frame.ray (f : Frame P g s L) {x : ℂ} (hx : ‖x‖ = 1) (hr : r ≤ s)
    (hz : ‖z‖ ≤ exp (exp (-(3*log L)))) : ‖g (x * (exp r * z))‖ ≤ exp (2*L) := by
  apply f.up
  rw [orbit_norm hx,exp_add]
  exact mul_le_mul (exp_le_exp.mpr hr) hz (norm_nonneg _) (exp_pos _).le

lemma Frame.poly (f : Frame P g s L) {x : ℂ} (hx : ‖x‖ = 1) (hr : r ≤ s)
    (hz : ‖z‖ ≤ exp (exp (-(3*log L)))) : ‖P.eval (x * (exp r * z))‖ ≤ exp (L^3) := by
  apply f.pol
  rw [orbit_norm hx]
  refine exp_mul_to le_rfl hz (norm_nonneg _) ?_
  have he : exp (-(3*log L)) ≤ 1 := exp_le_one_iff.mpr (by linarith only [f.large.logs])
  linarith only [hr,f.top,he,f.large.large]

lemma Frame.change (f : Frame P g s L) (hi : phases I) (hr : r ≤ s)
    (hz : ‖z‖ ≤ jetOuter L) (hw : ‖w-z‖ ≤ exp (-(4*L))) (i : ↥I) :
    ‖wave I g r w i - wave I g r z i‖ ≤ 1 := by
  let F := fun v => g (i.val * (exp r * v))
  have hf : Entire F := (((expand f.hol).rescale i.val).rescale _).hol
  have h : ‖w‖ ≤ jetOuter L + exp (-(4*L)) :=
    (norm_jump w z).trans (by linarith only [hw,hz])
  refine (disc_change hf (exp_pos (-(5*log L)))
    (B := exp (2*L)) (fun v hv => f.ray (hi i.val i.prop) hr (hv.trans (margin f.large)))
    (hz.trans (le_add_of_nonneg_right (exp_pos _).le)) h).trans ?_
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  rw [←exp_sub,←exp_add,exp_le_one_iff]
  linarith only [f.large.logroom,f.large.large]

end FabryGap
end

-- The normalized entries lose little even when exponents are large.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {I : Finset ℂ} {P : ℂ[X]} {g : ℂ → ℂ} {s r L e : ℝ} {m n : ℕ} {z w : ℂ}

lemma real_diff {x y : ℂ} {a : ℝ} (h : ‖x-y‖ ≤ a) : x.re ≤ y.re + a := by
  have he := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re] at he
  linarith

lemma micro_le (hl : Grand L) : micro L ≤ exp (-(4*L)) :=
  exp_le_exp.mpr (by linarith only [hl.large])

lemma local_factor (f : Frame P g s L) (hi : phases I) (hr : r ≤ s)
    (hz : ‖z‖ ≤ jetOuter L) (hw : ‖w-z‖ ≤ exp (-(4*L))) (i : ↥I) :
    ‖pe P g (i.val*(exp r*w))‖ ≤ exp (L^3 + ((wave I g r z i).re + 1)) := by
  have hh := f.change hi hr hz hw i
  have hu : ‖w‖ ≤ exp (exp (-(3*log L))) :=
    (norm_jump w z).trans (le_trans (by linarith only [hz,hw,exp_pos (-(5*log L))])
      (margin f.large))
  rw [pe,norm_mul,Complex.norm_exp]
  exact exp_mul_le (f.poly (hi _ i.prop) hr hu) (exp_le_exp.mpr (real_diff hh)) (exp_pos _).le

lemma table_bound (f : Frame P g s L) (hi : phases I) (hr : r ≤ s)
    (hz : ‖z‖ ≤ jetOuter L) (q : Level L e m)
    (a : Fin m → ℕ) (b : Fin m → ↥I) (ha : ∀ i, (a i:ℝ) ≤ exp (cut L e)) (i j : Fin m) :
    ‖table P g r a b z i j‖ ≤ exp (exp (e-90*log L)) := by
  let u := (wave I g r z (b j)).re
  have h : Entire (fun w => pe P g ((b j).val*(exp r*w))) :=
    (((expand (entire_pe P f.hol)).rescale _).rescale _).hol
  have hb := row_log h (C := L^3+(u+1)) (R := 8*L) (z := z)
    (fun w hw => local_factor f hi hr hz (hw.le.trans (micro_le q.g)) (b j)) (a i)
  rw [table_eq,wave_row (entire_pe P f.hol),norm_mul,Complex.norm_exp,Complex.neg_re]
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]
  have b1 : L^3 + 1 ≤ exp (e-97*log L) :=
    exp_sum_one (poly_toll q.g (by decide))
      (by linarith only [q.early (by norm_num : (97:ℝ) ≤ 1000)])
      (by linarith only [q.early (by norm_num : (97:ℝ) ≤ 1000),q.g.large])
  have b2 : exp (e-97*log L) + exp (e-98*log L) ≤ exp (e-90*log L) :=
    merge (by linarith only [q.g.logs]) (by linarith only [q.g.logs])
  dsimp [u]
  linarith only [b1,b2,q.order_cost (ha i)]

end FabryGap
end

-- Apply Cauchy in the quotient to approximate all Taylor rows in one subspace.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {I : Finset ℂ} {P : ℂ[X]} {g : ℂ → ℂ} {s r L e : ℝ} {m n : ℕ} {z c : ℂ}

structure Patch (P : ℂ[X]) (g : ℂ → ℂ) (V : Submodule ℂ (Vec I)) (r L e : ℝ) (c : ℂ) : Prop where
  base : core L < ‖c‖
  edge : ‖c‖ ≤ 1
  inside : ∀ z, ‖z-c‖ ≤ core L → ‖z‖ ≤ 1
  near : ∀ w, ‖w-c‖ ≤ core L + micro L → ∀ i : ↥I,
    Near V (wave I (pe P g) r w) (exp ((wave I g r w i).re - exp e))

lemma quotient_ready (q : Level L e m) (hn : (n:ℝ) ≤ exp (cut L e)) :
    1 + n*(8*L) + exp (e-log L) < exp e := by
  have h1 : 1 + n*(8*L) ≤ exp (e-97*log L) :=
    exp_sum (le_of_eq exp_zero.symm) (q.order_cost hn)
      (by linarith only [q.early (by norm_num : (97:ℝ) ≤ 1000),q.g.large])
      (by linarith only [q.g.logs])
  exact (add_le_add_left h1 _).trans_lt
    (merge_lt (by linarith only [q.g.logs]) (by linarith only [q.g.logs]))

lemma patch_row {V : Submodule ℂ (Vec I)}
    (f : Frame P g s L) (hi : phases I) (hr : r ≤ s) (p : Patch P g V r L e c)
    (hz : ‖z-c‖ ≤ core L) (q : Level L e m) (hn : (n:ℝ) ≤ exp (cut L e)) (i : ↥I) :
    Near V (derivRow n (wave I (pe P g) r) z)
      (exp ((wave I g r z i).re - exp (e-log L))) := by
  letI : IsClosed (V : Set (Vec I)) := V.closed_of_finiteDimensional
  let u := (wave I g r z i).re
  let F := wave I (pe P g) r
  have hf : Differentiable ℂ F := wave_hol (entire_pe P f.hol) _ _
  have hb (w : ℂ) (hw : ‖w-z‖ = exp (-(8*L))) : ‖(V.mkQL ∘ F) w‖ ≤ exp ((u+1)-exp e) := by
    have hw' : ‖w-z‖ ≤ micro L := hw.le
    have hp := p.near w (by linarith only [norm_triangle w z c,hw',hz]) i
    have hu := f.change hi hr ((p.inside z hz).trans (jetOuter_pos _).le)
      (hw'.trans (micro_le q.g)) i
    exact hp.quot.trans (exp_le_exp.mpr (sub_le_sub (real_diff hu) le_rfl))
  refine near_of_quot (B := exp (((u+1)-exp e)+n*(8*L))) ?_ ?_
  · rw [apply_row (W := Vec I ⧸ V) (wave_hol (entire_pe P f.hol) I r) V.mkQL]
    exact row_log (V.mkQL.differentiable.comp hf) hb n
  rw [exp_lt_exp]
  dsimp [u]
  linarith only [quotient_ready q hn]

end FabryGap
end

-- A local approximation at one boundary point bounds the global rank of visible rows.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial Module
variable {I : Finset ℂ} {P : ℂ[X]} {g : ℂ → ℂ} {s r L e : ℝ} {m h : ℕ} {z c : ℂ}
  {V : Submodule ℂ (Vec I)}

lemma patch_det (f : Frame P g s L) (o : Orbit I h L) (hr : r ≤ s) (p : Patch P g V r L e c)
    (q : Level L e m) (hm : finrank ℂ V < m)
    (a : Fin m → ℕ) (b : Fin m → ↥I) (ha : ∀ i, (a i:ℝ) ≤ exp (cut L e)) (hz : ‖z-c‖ ≤ core L) :
    ‖(table P g r a b z).det‖ ≤ exp (-exp (e-2*log L)) := by
  refine q.det_low _ V hm (rescaleCols b (wave I g r z))
    (table_bound f o.units hr ((p.inside z hz).trans (jetOuter_pos _).le) q a b ha) ?_
  have ne : (Finset.univ : Finset (↥I)).Nonempty := by
    obtain ⟨x,hx⟩ := o.inhabit
    exact ⟨⟨x,hx⟩,Finset.mem_univ _⟩
  obtain ⟨k,_,hmin⟩ := Finset.exists_min_image Finset.univ
    (fun j => (wave I g r z j).re) ne
  intro i
  obtain ⟨v,hv,err⟩ := patch_row f o.units hr p hz q (ha i) k
  refine ⟨v,hv,fun j => ?_⟩
  let u := wave I g r z
  let w := derivRow (a i) (wave I (pe P g) r) z
  change ‖Complex.exp (-u (b j))*w (b j) - Complex.exp (-u (b j))*v (b j)‖ ≤ _
  rw [←mul_sub,norm_mul,Complex.norm_exp,Complex.neg_re]
  have he : ‖w (b j)-v (b j)‖ ≤ _ := (norm_le_pi_norm (w-v) (b j)).trans err
  have hle : (u k).re ≤ (u (b j)).re := hmin _ (Finset.mem_univ _)
  refine exp_mul_to le_rfl he (norm_nonneg _) ?_
  unfold u at *
  linarith only [hle]

theorem patch_rank (f : Frame P g s L) (o : Orbit I h L) (hr₀ : 0 ≤ r) (hr : r ≤ s)
    (p : Patch P g V r L e c) (he : L/20 ≤ e) :
    dimFreq I (tagged P g s (cut L e)) ≤ finrank ℂ V := by
  let A := tagged P g s (cut L e)
  let m := dimFreq I A
  have q : Level L e m := ⟨f.large,he,(Nat.cast_le.mpr (df_le I A)).trans o.size⟩
  apply le_of_not_gt
  intro hm
  obtain ⟨a,b,hn⟩ := minor_rows I A m rfl
  let u := fun i => (a i).val
  have ha (i) : (u i:ℝ) ≤ exp (cut L e) :=
    (tag_facts (P := P) (g := g) (s := s) (L := L) (e := e) (n := (a i).val) (a i).prop).1
  have hi := table_lower f o q hr₀ a b hn
  have hhu (z : ℂ) (hz : ‖z‖ ≤ jetOuter L) :
      ‖(table P g r u b z).det‖ ≤ exp (exp (e - 50*log L)) :=
    q.det_bound (table P g r u b z) (table_bound f o.units hr hz q u b ha)
  have hsm (z : ℂ) (hz : ‖z-c‖ ≤ core L) :
      ‖(table P g r u b z).det‖ ≤ exp (-exp (e - 2*log L)) :=
    patch_det f o hr p q hm u b ha hz
  have upper := propagate (F := fun z => (table P g r u b z).det)
    f.large he (table_hol f.hol P r u b) p.base p.edge hhu hsm
  exact hi.not_ge upper

end FabryGap
end

-- A boundary estimate implies the required subspace approximation on an interior disk.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial Module
variable {I : Finset ℂ} {h : ℕ} {P : ℂ[X]} {g : ℂ → ℂ} {s r L e : ℝ} {z : ℂ}

lemma center_exists (hl : Grand L) (hz : ‖z‖ = 1) :
    ∃ c : ℂ, core L < ‖c‖ ∧ ‖c‖ ≤ 1 ∧
      ∀ w, ‖w-c‖ ≤ core L + micro L → ‖w‖ ≤ 1 ∧ ‖w-z‖ ≤ exp (-(4*L)) := by
  have mic : micro L ≤ core L := exp_le_exp.mpr (by linarith only [hl.large])
  have sm : 5 * core L ≤ exp (-(4*L)) := exp_mul_to
    (exp_lift (by norm_num : (0:ℝ) ≤ 5) le_rfl) le_rfl
      (core_pos _).le (by linarith only [hl.large])
  have h : 5 * core L < 1 := sm.trans_lt (exp_lt_one_iff.mpr (by linarith only [hl.large]))
  let c := ((1-3*core L:ℝ):ℂ)*z
  have hc : ‖c‖ = 1-3*core L := by
    unfold c
    rw [norm_mul,hz,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have hc' : ‖c-z‖ = 3*core L := by
    have he : c-z = -(((3*core L:ℝ):ℂ)*z) := by unfold c; push_cast; ring
    rw [he,norm_neg,norm_mul,hz,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (by have := core_pos L; positivity)]
  refine ⟨c,by linarith,by linarith only [hc,core_pos L],fun w hw => ?_⟩
  exact ⟨by linarith only [hw,hc,norm_jump w c,mic,core_pos L],
    by linarith only [hw,hc',norm_triangle w c z,mic,sm]⟩

lemma boundary_rank (f : Frame P g s L) (o : Orbit I h L) (hr₀ : 0 ≤ r) (hr : r ≤ s)
    (V : Submodule ℂ (Vec I)) (he : L/20 ≤ e) (hz : ‖z‖ = 1)
    (hp : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖w-z‖ ≤ exp (-(4*L)) → ∀ i : ↥I,
      Near V (wave I (pe P g) r w) (exp ((wave I g r z i).re - exp e - 1))) :
    dimFreq I (tagged P g s (cut L e)) ≤ finrank ℂ V := by
  obtain ⟨c,hc,hc',h⟩ := center_exists f.large hz
  refine patch_rank f o hr₀ hr (c := c) ?_ he
  refine ⟨hc,hc',fun w hw => (h _ (hw.trans
    (le_add_of_nonneg_right (micro_pos _).le))).1,fun w hw i => ?_⟩
  obtain ⟨h₁,h₂⟩ := h w hw
  have ev := f.change o.units hr (hz.le.trans (jetOuter_pos _).le) h₂ i
  exact (hp w h₁ h₂ i).weaken (exp_le_exp.mpr
    (by linarith only [real_diff ((norm_sub_rev _ _).le.trans ev)]))

end FabryGap
end

-- The maximum of the logarithmic rotation differences is convex, even with zero differences.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {I : Finset ℂ} {g : ℂ → ℂ} {x y t : ℝ}

lemma zero_if_empty (hg : Entire g) (hn : ¬ ∃ j, cf g j ≠ 0) :
    height g = fun _ => 0 := by
  push Not at hn
  have u (z) : g z = 0 := by rw [←(expand hg z).tsum_eq]; simp [hn]
  funext t
  obtain ⟨z,_,he,_⟩ := on_circle hg (exp_pos t).le
  rw [height,←he,u,norm_zero,log_zero]

lemma weak_height (hg : Entire g) :
    Monotone (height g) ∧ ConvexOn ℝ Set.univ (height g) := by
  by_cases h : ∃ j, cf g j ≠ 0
  · exact ⟨height_mono hg h,convex_height hg h⟩
  rw [zero_if_empty hg h]
  exact ⟨monotone_const,convexOn_const _ convex_univ⟩

def spread (g : ℂ → ℂ) (I : Finset ℂ) (s : ℝ) :=
  ⨆ i : ↥I × ↥I, height (diff g i.1 i.2) s

lemma spread_ge (g : ℂ → ℂ) (t : ℝ) {u v : ℂ} (hu : u ∈ I) (hv : v ∈ I) :
    height (diff g u v) t ≤ spread g I t :=
  Finite.le_ciSup (fun i : ↥I × ↥I => height (diff g i.1 i.2) t) (⟨u,hu⟩,⟨v,hv⟩)

lemma spread_le (hI : I.Nonempty) (h : ∀ u ∈ I, ∀ v ∈ I, height (diff g u v) t ≤ x) :
    spread g I t ≤ x := by
  obtain ⟨u,hu⟩ := hI
  letI : Nonempty (↥I) := ⟨⟨u,hu⟩⟩
  exact ciSup_le (fun i : ↥I × ↥I => h _ i.1.prop _ i.2.prop)

lemma spread_attained (hI : I.Nonempty) (g : ℂ → ℂ) (t : ℝ) :
    ∃ i j : ↥I, spread g I t = height (diff g i j) t := by
  obtain ⟨u,hu⟩ := hI
  letI : Nonempty (↥I) := ⟨⟨u,hu⟩⟩
  obtain ⟨p,hp⟩ := Finite.exists_max (fun i : ↥I × ↥I => height (diff g i.1 i.2) t)
  exact ⟨p.1,p.2,le_antisymm (spread_le ⟨u,hu⟩ (fun _ hx _ hy => hp (⟨_,hx⟩,⟨_,hy⟩)))
    (spread_ge _ _ p.1.prop p.2.prop)⟩

lemma spread_mono (hI : I.Nonempty) (hg : Entire g) : Monotone (spread g I) := by
  intro x y h
  obtain ⟨i,j,he⟩ := spread_attained hI g x
  rw [he]
  exact ((weak_height (diff_hol hg _ _)).1 h).trans (spread_ge _ _ i.prop j.prop)

lemma spread_convex (hI : I.Nonempty) (hg : Entire g) : ConvexOn ℝ univ (spread g I) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨i,j,he⟩ := spread_attained hI g (a • x + b • y)
  rw [he]
  exact (((weak_height (diff_hol hg _ _)).2).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left (spread_ge g x i.prop j.prop) ha)
      (mul_le_mul_of_nonneg_left (spread_ge g y i.prop j.prop) hb))

end FabryGap
end

-- Initial and outer bounds for the spread.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {I : Finset ℂ} {g : ℂ → ℂ} {P : ℂ[X]} {L t s x : ℝ}

lemma spread_small (hg : Entire g) (h : spread g I t ≤ x) :
    closeOrbit g I (exp t) (exp x) := by
  intro u hu v hv
  exact (Real.le_exp_log _).trans (exp_le_exp.mpr ((spread_ge _ _ hu hv).trans h))

lemma spread_peak (hg : Entire g) (hI : I.Nonempty) (hp : 0 < spread g I t) :
    ∃ i j : ↥I, ∃ z, ‖z‖ = exp t ∧ ‖diff g i j z‖ = exp (spread g I t) := by
  obtain ⟨i,j,he⟩ := spread_attained hI g t
  obtain ⟨z,hz,hm,_⟩ := on_circle (diff_hol hg i j) (exp_pos t).le
  exact ⟨i,j,z,hz,hm.trans (le_antisymm (spread_small hg le_rfl _ i.prop _ j.prop)
    (peak_of_height (diff_hol hg i j) he.le hp))⟩

lemma spread_limit (hg : Entire g) (hi : phases I) (hI : I.Nonempty) (hx : 0 ≤ x)
    (hm : 2 * peak g (exp t) ≤ exp x) : spread g I t ≤ x := by
  refine spread_le hI fun i hi' j hj' => height_of_peak (diff_hol hg _ _) ?_ hx
  apply peak_le (diff_hol hg i j) (exp_pos t).le
  intro z hz
  refine (norm_sub_le _ _).trans ?_
  have h₁ := peak_sphere hg (z := i*z) (show ‖i*z‖ = exp t by rw [norm_mul,hi _ hi',one_mul,hz])
  have h₂ := peak_sphere hg (z := j*z) (show ‖j*z‖ = exp t by rw [norm_mul,hi _ hj',one_mul,hz])
  linarith only [hm,h₁,h₂]

lemma spread_zero (f : Frame P g s L) (hi : phases I) (hI : I.Nonempty) :
    spread g I 0 ≤ L/100 := by
  apply spread_limit f.hol hi hI (by linarith only [f.large.large])
  rw [exp_zero]
  have h : peak g 1 ≤ sizeOne g := by
    simpa [sizeOne,mass] using peak_by_mass f.hol (by norm_num : (0:ℝ) ≤ 1)
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans f.small

lemma spread_outer (f : Frame P g s L) (hi : phases I) (hI : I.Nonempty) :
    spread g I (s+exp (-(3*log L))) ≤ 3*L := by
  apply spread_limit f.hol hi hI (by linarith only [f.large.large])
  rw [two_mul]
  have h := (le_exp_log _).trans (exp_le_exp.mpr f.outer)
  exact exp_reduce h h (by linarith only [f.large.large])

end FabryGap
end

-- Compare to a nearby circle and quantify the curvature of the logarithmic penalty.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
namespace Split
variable {F : ℝ → ℝ} {L s x a r u : ℝ}

lemma probe (hl : Grand L) (hf : ConvexOn ℝ univ F) (ha : a ≤ s)
    (ha' : 0 ≤ F a) (ht : F (s+exp (-(3*log L))) ≤ 3*L) :
    F a - 1 ≤ F (a-exp (-(5*log L))) := by
  let d := exp (-(5*log L))
  let b := s + exp (-(3*log L))
  have ha₀ : a-d < a := sub_lt_self _ (exp_pos _)
  have ha₁ : a < b := ha.trans_lt (lt_add_of_pos_right _ (exp_pos _))
  have slope := hf.slope_mono_adjacent (Set.mem_univ (a-d)) (Set.mem_univ b) ha₀ ha₁
  rw [sub_sub_cancel,div_le_div_iff₀ (exp_pos _) (sub_pos.mpr ha₁)] at slope
  have h₂ : (3*L)*d ≤ b-a := by
    have hw : (3*L)*d ≤ exp (-(3*log L)) :=
      exp_mul_to (hl.factor (by norm_num)) le_rfl (exp_pos _).le (by linarith)
    dsimp [b]
    linarith only [hw,ha]
  have h₃ : (F b-F a)*d ≤ 3*L*d :=
    mul_le_mul_of_nonneg_right (by dsimp [b]; linarith only [ha',ht]) (exp_pos _).le
  have hh : F a - F (a-d) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ha₁)
    rw [one_mul]
    exact slope.trans (h₃.trans h₂)
  exact sub_le_comm.mp hh

def force : ℝ := 10^9
lemma force_pos : 0 < force := by norm_num [force]

lemma penalty_error (hu : |u| ≤ 1000) :
    force * log (force / (force - u)) ≤ u + 1 := by
  have hl := abs_le.mp hu
  have hp : 0 < force-u := by unfold force; linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos force_pos hp)) force_pos.le) ?_
  rw [mul_sub,mul_one,←mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hp]
  unfold force
  nlinarith only [hl.1,hl.2]

lemma barrier_step (hd : 0 < a-r) (hu : |u| ≤ 1000)
    (h : F (r+u/(force/(a-r))) + force*log (a-(r+u/(force/(a-r)))) ≤ F r + force*log (a-r)) :
    F (r+u/(force/(a-r))) ≤ F r + u + 1 := by
  have hk := force_pos
  have hl : 0 < force-u := by unfold force; linarith [abs_le.mp hu]
  have eq : a-(r+u/(force/(a-r))) = (a-r) / (force / (force-u)) := by field_simp; ring
  rw [eq,log_div hd.ne' (div_pos hk hl).ne'] at h
  linarith only [h,penalty_error hu]

end Split

end FabryGap
end

-- One logarithmic barrier replaces a search for a long interval of almost constant slope.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
namespace Split
variable {F : ℝ → ℝ} {L s x a r : ℝ}

structure Contact (F : ℝ → ℝ) (L a r : ℝ) : Prop where
  left : 0 ≤ r
  margin : 2*exp (-(6*log L)) ≤ a-r
  loss : F a - 10^11 * log L ≤ F r
  best : ∀ y ∈ Icc (-L) (a-exp (-(6*log L))),
    F y + force*log (a-y) ≤ F r + force*log (a-r)

lemma choose_contact (hl : Grand L) (hf : ConvexOn ℝ univ F) (hm : Monotone F)
    (hs : s ≤ L) (ha : a ≤ s) (ha₀ : 0 ≤ a) (ha' : L/15 ≤ F a)
    (ht : F (s+exp (-(3*log L))) ≤ 3*L) (h0 : F 0 ≤ L/100) :
    ∃ r, Contact F L a r := by
  let δ := exp (-(6*log L))
  let d := exp (-(5*log L))
  have hδ : 0 < δ := exp_pos _
  have hsmall : δ ≤ d := exp_le_exp.mpr (by linarith only [hl.logs])
  have hone : d ≤ 1 := exp_le_one_iff.mpr (by linarith only [hl.logs])
  have near : a-d ∈ Icc (-L) (a-δ) := ⟨by linarith only [ha₀,hone,hl.large],
    sub_le_sub_left hsmall a⟩
  have cont : Continuous F := by simpa [continuousOn_univ] using hf.continuousOn_interior
  have hc : ContinuousOn (fun r => F r + force*log (a-r)) (Icc (-L) (a-δ)) := by
    refine cont.continuousOn.add (continuousOn_const.mul
      ((continuous_const.sub continuous_id).continuousOn.log ?_))
    intro y hy
    exact ne_of_gt (show 0 < a-y by linarith only [hδ,hy.2])
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_,near⟩ hc
  have htop : F (a-d)+force*log (a-(a-d)) ≤ F r+force*log (a-r) := hmax near
  rw [sub_sub_cancel,show d = exp (-(5*log L)) from rfl,log_exp] at htop
  have lo : 0 < a-r := by linarith only [hr.2,hδ]
  have hi : log (a-r) ≤ 2*log L := (log_le_iff_le_exp lo).mpr
    (le_trans (by linarith only [hr.1,hs,ha]) (hl.factor (by norm_num : (2:ℝ) ≤ 1000000)))
  have hprobe := probe hl hf ha (by linarith only [ha',hl.large]) ht
  change F a-1 ≤ F (a-d) at hprobe
  have fr := hm (show r ≤ a by linarith only [lo])
  unfold force at htop
  have hbot : F a-10^11*log L ≤ F r := by linarith only [hprobe,htop,hi,hl.logs]
  have hlg : -(6*log L)+1 ≤ log (a-r) := by linarith only [hprobe,htop,fr,hl.logs]
  refine ⟨r,?_,?_,hbot,fun y hy => hmax hy⟩
  · by_contra! hneg
    linarith only [hm hneg.le,hbot,h0,ha',hl.logroom,hl.large]
  · rw [two_mul]
    exact (exp_chop hlg).trans_eq (exp_log lo)
end Split

end FabryGap
end

-- Find a regular inner circle at logarithmic cost in the rank threshold.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
namespace Split
variable {F : ℝ → ℝ} {L s x a r : ℝ}

lemma Contact.rate (h : Contact F L a r) (hl : Grand L) (ha : a ≤ L) :
    ∃ p : ℝ, 0 < p ∧ p ≤ exp (7*log L) ∧
      ∀ u : ℝ, |u| ≤ 1000 → F (r+u/p) ≤ F r + u + 1 := by
  have hd := h.margin
  have hp : 0 < a-r := lt_of_lt_of_le (by positivity) hd
  refine ⟨force/(a-r),div_pos force_pos hp,?_,fun u hu => barrier_step hp hu (h.best _ ?_)⟩
  · rw [div_le_iff₀ hp]
    have low : exp (-(6*log L)) ≤ a-r := by linarith only [hd,exp_pos (-(6*log L))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left low (exp_pos _).le)
    rw [←exp_add,show 7*log L + -(6*log L) = log L by ring,exp_log hl.pos]
    unfold force
    linarith only [hl.logs,hl.logroom]
  · rw [div_div_eq_mul_div]
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    have he : |u*(a-r)/force| ≤ (a-r)/2 := by
      rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos force_pos,div_le_div_iff₀ force_pos
        (by norm_num : (0:ℝ)<2)]
      unfold force
      nlinarith only [mul_le_mul_of_nonneg_right hu hp.le,hp]
    exact ⟨by linarith only [(abs_le.mp he).1,ha,h.left,hl.large],
      by linarith only [(abs_le.mp he).2,hd]⟩

structure Ridge (g : ℂ → ℂ) (I : Finset ℂ) (L s x r d p : ℝ) : Prop where
  left : 0 ≤ r
  right : r ≤ s
  low : x - 10^12*log L ≤ d
  high : d ≤ x - 200*log L
  peak : spread g I r = d
  rate : 0 < p
  cost : p ≤ exp (7*log L)
  growth : ∀ u : ℝ, |u| ≤ 1000 → spread g I (r + u/p) ≤ d + u + 1

theorem find_ridge {I : Finset ℂ} {h : ℕ} {P : ℂ[X]} {g : ℂ → ℂ}
    (f : Frame P g s L) (o : Orbit I h L) (hx : L/10 ≤ x)
    (hn : ¬closeOrbit g I (exp s) (exp (x-100*log L))) :
    ∃ r d p, Ridge g I L s x r d p := by
  have hl := f.large
  have hf := spread_convex o.inhabit f.hol
  have hm := spread_mono o.inhabit f.hol
  have hc : Continuous (spread g I) := by simpa [continuousOn_univ] using hf.continuousOn_interior
  have h0 := spread_zero f o.units o.inhabit
  have hbig : x-100*log L < spread g I s := lt_of_not_ge (fun he => hn (spread_small f.hol he))
  have hu : L/15 ≤ x-200*log L := by linarith only [hx,hl.logroom,hl.large]
  have mark : x-200*log L ∈ Icc (spread g I 0) (spread g I s) :=
    ⟨by linarith only [hu,h0,hl.large],by linarith only [hbig,hl.logs]⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc f.spos hc.continuousOn mark
  obtain ⟨r,hr⟩ := choose_contact hl hf hm f.top ha.2 ha.1 (hu.trans_eq he.symm)
    (spread_outer f o.units o.inhabit) h0
  obtain ⟨p,hp,hcost,hinc⟩ := hr.rate hl (ha.2.trans f.top)
  have hra : r ≤ a := by linarith only [hr.margin,exp_pos (-(6*log L))]
  exact ⟨r,_,p,hr.left,hra.trans ha.2,by linarith only [hr.loss,he,hl.logs],
    (hm hra).trans_eq he,rfl,hp,hcost,hinc⟩
end Split

end FabryGap
end

-- Use a compensated logarithmic coordinate for angular rotation.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
def turn (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
def dilate (z : ℂ) (p : ℝ) (w : ℂ) := z * Complex.exp (w/p)
def modulate (F : ℂ → ℂ) (z : ℂ) (p : ℝ) (w : ℂ) :=
  F (dilate z p w) * Complex.exp (-w)

lemma turn_norm (θ : ℝ) : ‖turn θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma turn_add (θ φ : ℝ) : turn (θ+φ) = turn θ * turn φ := by
  simp only [turn,Complex.ofReal_add,add_mul,Complex.exp_add]
lemma turn_zero : turn 0 = 1 := by simp [turn]
lemma turn_plus_pi (θ : ℝ) : turn (θ+π) = -turn θ := by
  rw [turn_add,show turn π = -1 from Complex.exp_pi_mul_I,mul_neg_one]
lemma turn_pow (θ : ℝ) (n : ℕ) : turn θ ^ n = turn (n*θ) := by
  rw [turn,turn,←Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

lemma orient (v : ℂ) : ∃ θ : ℝ, |θ| ≤ π ∧ turn θ * v = ‖v‖ := by
  refine ⟨-v.arg,?_,?_⟩
  · rw [abs_neg]
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg v).le,Complex.arg_le_pi v⟩
  have e : turn v.arg * ‖v‖ = v := by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I _
  calc
    _ = turn (-v.arg) * (turn v.arg * ‖v‖) := by rw [e]
    _ = _ := by rw [←mul_assoc,←turn_add,neg_add_cancel,turn_zero,one_mul]

lemma dilate_norm (z w : ℂ) (p : ℝ) :
    ‖dilate z p w‖ = ‖z‖ * exp (w.re/p) := by
  rw [dilate,norm_mul,Complex.norm_exp,Complex.div_ofReal_re]

lemma dilate_turn (z : ℂ) (p θ : ℝ) :
    dilate z p (θ*Complex.I) = z * turn (θ/p) := by
  rw [dilate,turn,Complex.ofReal_div,mul_div_right_comm]

lemma dilate_hol (z : ℂ) (p : ℝ) : Entire (dilate z p) := by
  unfold Entire dilate
  fun_prop

lemma modulate_hol {F : ℂ → ℂ} (hf : Entire F) (z : ℂ) (p : ℝ) :
    Entire (modulate F z p) :=
  (hf.comp (dilate_hol z p)).mul differentiable_id.neg.cexp

lemma modulate_norm (F : ℂ → ℂ) (z w : ℂ) (p : ℝ) :
    ‖modulate F z p w‖ = ‖F (dilate z p w)‖ * exp (-w.re) := by
  rw [modulate,norm_mul,Complex.norm_exp,Complex.neg_re]

lemma modulate_zero (F : ℂ → ℂ) (z : ℂ) (p : ℝ) : modulate F z p 0 = F z := by
  simp [modulate,dilate]

end FabryGap
end

-- All pairwise differences turn almost rigidly on a short arc.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {F : ℂ → ℂ} {z : ℂ} {p d θ : ℝ}

lemma approx_turn (hf : Entire F)
    (hb : ∀ w, ‖w‖ ≤ 1000 → ‖modulate F z p w‖ ≤ exp (d+1))
    (hθ : |θ| ≤ 8) :
    ‖F (z*turn (θ/p)) - turn θ * F z‖ ≤ exp d / 16 := by
  let w : ℂ := θ*Complex.I
  have hw : ‖w‖ ≤ 8 := by
    rw [show w = θ*Complex.I from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,mul_one]
    exact hθ
  have v := disc_change (modulate_hol hf z p) (show (0:ℝ)<992 by norm_num) (D := 8)
    (B := exp (d+1)) (fun w h => hb _ (by linarith)) (z := 0) (by simp) hw
  rw [modulate_zero,sub_zero] at v
  have id : F (z*turn (θ/p)) = turn θ * modulate F z p w := by
    unfold modulate w
    rw [dilate_turn,←mul_assoc,mul_comm (turn θ),mul_assoc]
    change _ = _ * (Complex.exp _ * Complex.exp _)
    rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
  rw [id,←mul_sub,norm_mul,turn_norm,one_mul]
  refine v.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_)
  rw [exp_add]
  linarith only [mul_lt_mul_of_pos_left exp_one_lt_d9 (exp_pos d),exp_pos d]

namespace Split
variable {I : Finset ℂ} {g : ℂ → ℂ} {s x r L : ℝ}

lemma Ridge.turn (a : Ridge g I L s x r d p) (hg : Entire g) (hz : ‖z‖ = exp r)
    (hθ : |θ| ≤ 8) (i j : ↥I) :
    ‖diff g i j (z*FabryGap.turn (θ/p)) - FabryGap.turn θ * diff g i j z‖ ≤ exp d / 16 := by
  refine approx_turn (diff_hol hg _ _) (fun w hw => ?_) hθ
  rw [modulate_norm]
  have he : ‖dilate z p w‖ = exp (r + w.re/p) := by rw [dilate_norm,hz,exp_add]
  have hh := a.growth w.re ((Complex.abs_re_le_norm _).trans hw)
  have h := (peak_sphere (diff_hol hg i j) he).trans (spread_small hg hh i i.prop j j.prop)
  exact exp_mul_to h le_rfl (exp_pos _).le (by linarith)
end Split

end FabryGap
end

-- At opposite compensated angles the two sets of high coordinates are disjoint.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {I : Finset ℂ} {g : ℂ → ℂ} {r d p L s x : ℝ}

def leaders (I : Finset ℂ) (v : ℂ → ℝ) (e : ℝ) :=
  I.filter fun i => ∀ j ∈ I, v j ≤ v i + e

def rating (g : ℂ → ℂ) (w : ℂ) (i : ℂ) := (g (i*w)).re

lemma leaders_sub (I : Finset ℂ) (v : ℂ → ℝ) (e : ℝ) : leaders I v e ⊆ I :=
  Finset.filter_subset _ _

namespace Split

lemma small_side (a : Ridge g I L s x r d p) (hg : Entire g) (hI : I.Nonempty) (hd : 0 < d) :
    ∃ z : ℂ, ‖z‖ = exp r ∧ 2*(leaders I (rating g z) (exp d/4)).card ≤ I.card := by
  obtain ⟨u,v,z,hz,h⟩ := spread_peak hg hI (hd.trans_eq a.peak.symm)
  rw [a.peak] at h
  obtain ⟨θ,ht,he⟩ := orient (diff g u v z)
  rw [h] at he
  let z₁ := z*turn (θ/p)
  let z₂ := z*turn ((θ+π)/p)
  let A := leaders I (rating g z₁) (exp d/4)
  let B := leaders I (rating g z₂) (exp d/4)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨hi₀,h₁⟩ := Finset.mem_filter.mp hi
    have h₂ := (Finset.mem_filter.mp hi').2 v v.prop
    have h₁' := h₁ u u.prop
    have ht₁ : |θ| ≤ 8 := by linarith only [ht,pi_le_four]
    have ht₂ : |θ+π| ≤ 8 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos pi_pos]
      linarith only [ht,pi_le_four]
    have h₃ := a.turn hg hz ht₁ u ⟨i,hi₀⟩
    have h₄ := a.turn hg hz ht₂ v ⟨i,hi₀⟩
    have eq : turn θ * diff g u i z + turn (θ+π)*diff g v i z = exp d := by
      rw [turn_plus_pi,neg_mul,←sub_eq_add_neg,←mul_sub,←he]
      simp [diff]
    have hu := real_diff ((norm_sub_rev _ _).le.trans h₃)
    have hv := real_diff ((norm_sub_rev _ _).le.trans h₄)
    have ht' := congrArg Complex.re eq
    change (turn θ * diff g u i z).re ≤ (diff g u i z₁).re + _ at hu
    change (turn (θ+π) * diff g v i z).re ≤ (diff g v i z₂).re + _ at hv
    rw [Complex.add_re,Complex.ofReal_re] at ht'
    unfold rating at h₁' h₂
    simp only [diff,Complex.sub_re] at hu hv ht'
    linarith only [hu,hv,ht',h₁',h₂,exp_pos d]
  have hc : A.card + B.card ≤ I.card := by
    rw [←Finset.card_union_of_disjoint dis]
    exact Finset.card_le_card (Finset.union_subset (leaders_sub ..) (leaders_sub ..))
  by_cases hA : 2*A.card ≤ I.card
  · exact ⟨z₁,by rw [show z₁ = z*turn (θ/p) from rfl,norm_mul,turn_norm,mul_one,hz],hA⟩
  exact ⟨z₂,by unfold z₂; rw [norm_mul,turn_norm,mul_one,hz],show 2*B.card ≤ I.card by omega⟩
end Split

end FabryGap
end

-- Successively enlarge a set of leaders until one full increment adds no coordinate.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {I : Finset ℂ} {v : ℂ → ℝ} {D L d : ℝ}

lemma leaders_mono {a b : ℝ} (h : a ≤ b) : leaders I v a ⊆ leaders I v b := by
  intro i hi
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h1,fun j hj => (h2 j hj).trans (add_le_add_right h _)⟩

lemma leaders_nonempty (hI : I.Nonempty) (v : ℂ → ℝ) (h : 0 ≤ D) :
    (leaders I v D).Nonempty := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image I v hI
  exact ⟨_,Finset.mem_filter.mpr ⟨hi,fun j hj => (hm j hj).trans (le_add_of_nonneg_right h)⟩⟩

lemma leaders_cost (hl : Grand L) {k : ℕ} (hk : (k:ℝ) ≤ L^3) (d : ℝ) :
    (k:ℝ)*exp (d-10*log L) ≤ exp d/4 := by
  have h₁ : (k:ℝ) ≤ exp (3*log L) := by rw [hl.lpow] at hk; simpa
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  exact exp_mul_to (exp_mul_le h₁ le_rfl (exp_pos _).le)
    (exp_lift (by norm_num : (0:ℝ) ≤ 4) le_rfl) (by norm_num) (by linarith only [hl.logs])

theorem select_leaders (hI : I.Nonempty) (hl : Grand L)
    (hc : ((leaders I v (exp d/4)).card:ℝ) ≤ L^3) :
    ∃ J : Finset ℂ, J ⊆ leaders I v (exp d/4) ∧ J.Nonempty ∧
      ∀ i ∈ J, ∀ j ∈ I, j ∉ J → v j + exp (d-10*log L) ≤ v i := by
  let A := leaders I v (exp d/4)
  let w := exp (d-10*log L)
  let U := fun k : ℕ => leaders I v (k*w)
  have ne (k) : (U k).Nonempty := leaders_nonempty hI v (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)
  have sub (k : ℕ) (hk : k ≤ A.card) : U k ⊆ A :=
    leaders_mono (leaders_cost hl ((Nat.cast_le.mpr hk).trans hc) d)
  by_contra fail
  have growth (k : ℕ) (hk : k ≤ A.card) : k < (U k).card := by
    induction k with
    | zero => exact Finset.card_pos.mpr (ne _)
    | succ k ih =>
      have hs := sub k (by omega)
      have step : U k ⊆ U (k+1) := leaders_mono
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (exp_pos _).le)
      have strict : U k ≠ U (k+1) := by
        intro eq
        apply fail
        refine ⟨U k,hs,ne _,fun i hi j hj hj' => ?_⟩
        by_contra! hlt
        have hi' := (Finset.mem_filter.mp hi).2
        apply hj'
        rw [eq]
        apply Finset.mem_filter.mpr
        refine ⟨hj,fun u hu => ?_⟩
        rw [Nat.cast_succ]
        change v i < v j + w at hlt
        linarith only [hi' u hu,hlt]
      exact Nat.lt_of_le_of_lt (ih (by omega)) (Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨step,strict⟩))
  exact (growth _ le_rfl).not_ge (Finset.card_le_card (sub _ le_rfl))

end FabryGap
end

-- Interpolate quotient norms radially instead of multiplying two long Taylor expansions.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {I : Finset ℂ} {F : ℂ → ℂ}

def select (F : ℂ → ℂ) (A : Finset ℕ) := mask F (fun n => n ∈ A)
def leftover (F : ℂ → ℂ) (A : Finset ℕ) (z : ℂ) := F z - select F A z

lemma select_mem (F : ℂ → ℂ) (A : Finset ℕ) (I : Finset ℂ) (r : ℝ) (z : ℂ) :
    wave I (select F A) r z ∈ freqSpace I A := by
  have he : wave I (select F A) r z =
      ∑ n ∈ A, (cf F n * (exp r * z)^n) • pureTone I n := by
    funext i
    rw [Finset.sum_apply]
    unfold wave select mask
    rw [tsum_eq_sum (s := A) (by intro n hn; simp [hn])]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [if_pos hn,mul_pow,Pi.smul_apply,smul_eq_mul,pureTone]
    ring
  rw [he]
  exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (tone_mem I hn)

lemma leftover_power (hf : Entire F) (A : Finset ℕ) :
    power (leftover F A) (fun n => cf F n - if n ∈ A then cf F n else 0) := by
  have h := (expand hf).minus (power_mask hf (fun n => n ∈ A))
  intro z
  refine (h z).congr_fun fun n => ?_
  by_cases hn : n ∈ A <;> simp [hn]

lemma wave_near (A : Finset ℕ) (hi : phases I) (r : ℝ) (z : ℂ) {T B : ℝ}
    (hb : 0 ≤ B) (hz : exp r * ‖z‖ ≤ T) (h : ∀ v, ‖v‖ ≤ T → ‖leftover F A v‖ ≤ B) :
    Near (freqSpace I A) (wave I F r z) B := by
  refine ⟨_,select_mem F A I r z,(pi_norm_le_iff_of_nonneg hb).mpr fun i => ?_⟩
  exact h (i.val * (exp r*z)) ((orbit_norm (hi _ i.prop) r z).le.trans hz)

open Complex.HadamardThreeLines
lemma radial_interp {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℂ → V} (hf : Differentiable ℂ f) {l u a b : ℝ} (hl : 0 < l) (hu : 0 < u)
    (h₁ : ∀ z, ‖z‖ ≤ exp (-l) → ‖f z‖ ≤ exp a)
    (h₂ : ∀ z, ‖z‖ ≤ exp u → ‖f z‖ ≤ exp b)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f z‖ ≤ exp ((a*u+b*l)/(u+l)) := by
  let G := fun w : ℂ => f (Complex.exp w * z)
  have hg : Differentiable ℂ G := hf.comp (Complex.differentiable_exp.mul (differentiable_const z))
  have top (w : ℂ) : ‖Complex.exp w * z‖ ≤ exp w.re := by
    rw [norm_mul,Complex.norm_exp]
    exact mul_le_of_le_one_right (exp_pos _).le hz
  have bd : BddAbove (norm ∘ G '' verticalClosedStrip (-l) u) := by
    refine ⟨exp b,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact h₂ _ ((top w).trans (exp_le_exp.mpr hw.2))
  have edge (t : ℝ) (w : ℂ) (hw : w ∈ Complex.re ⁻¹' {t}) : ‖Complex.exp w*z‖ ≤ exp t :=
    (top w).trans_eq (congrArg exp (show w.re = t from hw))
  have hz₀ : (0:ℂ) ∈ verticalClosedStrip (-l) u := ⟨neg_nonpos.mpr hl.le,hu.le⟩
  have e := norm_le_interp_of_mem_verticalClosedStrip' (by linarith : -l < u)
    hz₀ hg.diffContOnCl bd (fun w hw => h₁ _ (edge _ w hw)) (fun w hw => h₂ _ (edge _ w hw))
  simp only [G,Complex.exp_zero,one_mul,Complex.zero_re,sub_neg_eq_add,zero_add,
    rpow_def_of_pos (exp_pos _),log_exp,←exp_add] at e
  apply e.trans_eq
  congr 1
  have pos := add_pos hu hl
  field_simp
  ring

end FabryGap
end

-- After strong radial contraction every omitted term has a uniform geometric majorant.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
variable {P : ℂ[X]} {g : ℂ → ℂ} {L s x : ℝ}

lemma Frame.tiny (f : Frame P g s L) {z : ℂ} (hz : ‖z‖ ≤ exp (s-4*L)) :
    ‖g z‖ ≤ 1 := by
  have ht : height g s ≤ 2*L := f.below (le_add_of_nonneg_right (exp_pos _).le)
  have hb := mass_contract f.hol f.vanish (by linarith only [f.large.large]) ht
  rw [show (2:ℝ)*(2*L) = 4*L by ring] at hb
  exact (by_mass f.hol hz).trans hb

lemma Frame.cost (f : Frame P g s L) :
    height (pe P g) (s-4*L) ≤ L^3 + 1 := by
  have lp := f.large.pos
  apply height_of_peak (entire_pe P f.hol) _ (by positivity)
  apply peak_le (entire_pe P f.hol) (exp_pos _).le
  intro z hz
  rw [pe,norm_mul,Complex.norm_exp]
  have hp := f.pol z (hz.le.trans (exp_le_exp.mpr (by linarith only [f.top,lp])))
  exact exp_mul_le hp (exp_le_exp.mpr ((Complex.re_le_norm _).trans (f.tiny hz.le))) (exp_pos _).le

lemma Frame.thin (f : Frame P g s L) (hx : L/10 ≤ x) (n : ℕ) :
    mass (leftover (pe P g) (tagged P g s x)) (exp (s-8*L)) n ≤ exp (-exp x - n*1) := by
  have hg := entire_pe P f.hol
  have hp := (leftover_power hg (tagged P g s x)).coeffs
  rw [mass,hp]
  by_cases hn : n ∈ tagged P g s x
  · simp [hn,(exp_pos _).le]
  simp only [if_neg hn,sub_zero]
  change mass (pe P g) (exp (s-8*L)) n ≤ _
  have hl := f.large
  rcases le_or_gt (n:ℝ) (exp x) with hs | hs
  · have hm : mass (pe P g) (exp s) n < exp (-exp x) :=
      lt_of_not_ge (fun h => hn ((mem_marked (exp_pos x).le).mpr ⟨hs,h⟩))
    rw [←mass_rescale _ _ s]
    exact exp_mul_to hm.le le_rfl (exp_pos _).le
      (by nlinarith only [hl.large,Nat.cast_nonneg (α := ℝ) n])
  have ht : L^3 ≤ exp x := (poly_toll hl (by decide)).trans
    (exp_le_exp.mpr (by linarith only [hx,hl.large]))
  have h1 : 1 ≤ exp x := one_le_exp_iff.mpr (by linarith only [hx,hl.large])
  apply (mass_bound hg _ (s-4*L) n).trans
  apply exp_le_exp.mpr
  linarith only [ht,h1,hs,f.cost,mul_le_mul_of_nonneg_right hl.large (Nat.cast_nonneg (α := ℝ) n)]

lemma Frame.tiny_error (f : Frame P g s L) (hx : L/10 ≤ x)
    {z : ℂ} (hz : ‖z‖ ≤ exp (s-8*L)) :
    ‖leftover (pe P g) (tagged P g s x) z‖ ≤ exp (-exp x + 1) := by
  have hf := (leftover_power (entire_pe P f.hol) (tagged P g s x)).hol
  have tail := exp_tail (mass_summable hf (exp_pos _).le) zero_lt_one 0 (f.thin hx)
  simp only [Nat.add_zero,Nat.cast_zero,zero_mul,sub_zero,div_one] at tail
  rw [exp_add]
  exact (by_mass hf hz).trans (tail.trans (mul_le_mul_of_nonneg_left
    (add_one_le_exp 1) (exp_pos _).le))

end FabryGap
end

-- Remove one common exponential before taking the strip bound.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
namespace Split
variable {P : ℂ[X]} {I : Finset ℂ} {g : ℂ → ℂ} {L s x r d p : ℝ} {z : ℂ}

def damp (P : ℂ[X]) (g : ℂ → ℂ) (r : ℝ) (j : ↥I) (z : ℂ) : Vec I :=
  Complex.exp (-wave I g r z j) • wave I (pe P g) r z

lemma damp_hol (P : ℂ[X]) (hg : Entire g) (r : ℝ) (j : ↥I) :
    Differentiable ℂ (damp P g r j) := by
  have h : Entire (fun z => wave I g r z j) := fun z => differentiableAt_pi.mp
    (wave_hol hg I r z) j
  exact h.neg.cexp.smul (wave_hol (entire_pe P hg) _ _)

lemma damp_formula (P : ℂ[X]) (g : ℂ → ℂ) (r : ℝ) (j i : ↥I) (z : ℂ) :
    damp P g r j z i = P.eval (i.val*(exp r*z)) *
      Complex.exp (diff g i j (exp r*z)) := by
  simp only [damp,Pi.smul_apply,smul_eq_mul,wave,pe,diff,sub_eq_add_neg,Complex.exp_add]
  ring

lemma damp_small (f : Frame P g s L) (hi : phases I) (hr : r ≤ s) (hx : L/10 ≤ x)
    (j : ↥I) (hz : ‖z‖ ≤ exp (-(8*L))) :
    ‖(freqSpace I (tagged P g s x)).mkQL (damp P g r j z)‖ ≤ exp (-exp x+2) := by
  have hs : exp r * ‖z‖ ≤ exp (s-8*L) :=
    exp_mul_to le_rfl hz (norm_nonneg _) (by linarith only [hr])
  have hw := wave_near (tagged P g s x) hi r z (exp_pos _).le hs
    (fun v hv => f.tiny_error hx hv)
  have hj : ‖wave I g r z j‖ ≤ 1 := by
    apply f.tiny
    rw [orbit_norm (hi _ j.prop)]
    exact hs.trans (exp_le_exp.mpr (by linarith only [f.large.large]))
  have he : (-wave I g r z j).re ≤ 1 :=
    (Complex.re_le_norm _).trans ((norm_neg _).le.trans hj)
  rw [damp,map_smul,norm_smul,Complex.norm_exp]
  exact exp_mul_to (exp_le_exp.mpr he) hw.quot (norm_nonneg _) (by linarith)

lemma Ridge.upper (a : Ridge g I L s x r d p) (hl : Grand L) :
    spread g I (r + exp (-(9*log L))) ≤ d + 2 := by
  let v := exp (-(9*log L))*p
  have vp : 0 ≤ v := mul_nonneg (exp_pos _).le a.rate.le
  have vs : v ≤ 1 := (exp_mul_le le_rfl a.cost a.rate.le).trans
    (exp_le_one_iff.mpr (by linarith only [hl.logs]))
  have h := a.growth v (by rw [abs_of_nonneg vp]; linarith)
  have he : v / p = exp (-(9*log L)) := mul_div_cancel_right₀ _ a.rate.ne'
  rw [he] at h
  linarith
end Split

end FabryGap
end

-- On the outer circle the normalized vector costs at most the diameter plus the polynomial growth.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
namespace Split
variable {P : ℂ[X]} {I : Finset ℂ} {g : ℂ → ℂ} {L s x r d p : ℝ} {z : ℂ}

lemma damp_large (f : Frame P g s L) (hi : phases I) (a : Ridge g I L s x r d p)
    (hx : L/10 ≤ x) (j : ↥I) (hz : ‖z‖ ≤ exp (exp (-(9*log L)))) :
    ‖(freqSpace I (tagged P g s x)).mkQL (damp P g r j z)‖ ≤ exp (exp (x-180*log L)) := by
  have hl := f.large
  apply le_trans (Submodule.Quotient.norm_mk_le _ _)
  refine (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun i => ?_
  have up := f.poly (hi i.val i.prop) a.right
    (hz.trans (exp_le_exp.mpr (exp_le_exp.mpr (by linarith only [hl.logs]))))
  have h₀ : ‖(exp r:ℂ)*z‖ ≤ exp (r+exp (-(9*log L))) := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact exp_mul_le le_rfl hz (norm_nonneg _)
  have h := (peak_disc (diff_hol f.hol i j) (exp_pos _) h₀).trans
    (spread_small f.hol (a.upper hl) i i.prop j j.prop)
  rw [damp_formula,norm_mul,Complex.norm_exp]
  refine exp_mul_to up le_rfl (exp_pos _).le ?_
  exact exp_sum (poly_toll hl (by decide)) ((Complex.re_le_norm _).trans h)
    (by linarith only [hx,hl.logroom,hl.large]) (by linarith only [a.high,hl.logs])

lemma strip_cost (hl : Grand L) (hx : L/10 ≤ x) :
    ((-exp x + 2)*exp (-(9*log L)) + exp (x - 180*log L)*(8*L)) /
      (exp (-(9*log L))+8*L) ≤ -exp (x - 15*log L) := by
  have hL := hl.large
  let u := exp (-(9*log L))
  have hu : u ≤ 1 := exp_le_one_iff.mpr (by linarith only [hl.logs])
  have lu : 0 < u := exp_pos _
  have l₈ : 0 < 8*L := by linarith
  have hi : u + 8*L ≤ exp (2*log L) :=
    le_trans (show u+8*L ≤ 9*L by linarith) (hl.factor (by norm_num))
  have v₁ : 2*u ≤ exp (x-14*log L) :=
    exp_lift (by positivity) (by linarith only [hu,hx,hL,hl.logroom])
  have v₂ : exp (x-180*log L)*(8*L) ≤ exp (x-14*log L) :=
    exp_mul_to le_rfl (hl.factor (by norm_num)) l₈.le (by linarith only [hl.logs])
  have v₃ : exp (x-15*log L)*(u+8*L) ≤ exp (x-13*log L) :=
    exp_mul_to le_rfl hi (by positivity) (by linarith)
  have v₄ : 2*u + exp (x-180*log L)*(8*L) ≤ exp (x-13*log L) :=
    exp_sum v₁ v₂ (by linarith only [hl.logs]) (by linarith only [hl.logs])
  have v₅ : exp (x-13*log L) + exp (x-13*log L) ≤ exp x * u := by
    dsimp [u]
    rw [←exp_add]
    exact exp_chop (by linarith only [hl.logs])
  rw [div_le_iff₀ (add_pos lu l₈)]
  dsimp [u] at *
  linarith only [v₃,v₄,v₅]
end Split

end FabryGap
end

-- Damp each time at the chosen retained coordinate and apply three lines in the quotient.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial
namespace Split
variable {P : ℂ[X]} {I : Finset ℂ} {g : ℂ → ℂ} {L s x r d p : ℝ} {z : ℂ}

theorem near_peak (f : Frame P g s L) (hi : phases I) (a : Ridge g I L s x r d p)
    (hx : L/10 ≤ x) (j : ↥I) (hz : ‖z‖ ≤ 1) :
    Near (freqSpace I (tagged P g s x)) (wave I (pe P g) r z)
      (exp ((wave I g r z j).re - exp (x-15*log L) + 1)) := by
  let V := freqSpace I (tagged P g s x)
  letI : IsClosed (V : Set (Vec I)) := V.closed_of_finiteDimensional
  let H := V.mkQL ∘ damp P g r j
  have hh : Differentiable ℂ H := V.mkQL.differentiable.comp (damp_hol P f.hol r j)
  have lo : 0 < 8*L := by linarith only [f.large.large]
  have hb := radial_interp hh lo (exp_pos (-(9*log L)))
    (fun _ hw => damp_small f hi a.right hx j hw) (fun _ hw => damp_large f hi a hx j hw) hz
  have he : ‖V.mkQL (damp P g r j z)‖ ≤ exp (-exp (x-15*log L)) :=
    hb.trans (exp_le_exp.mpr (strip_cost f.large hx))
  let v := wave I (pe P g) r z
  let t := wave I g r z j
  have eq : v = Complex.exp t • damp P g r j z := by
    change v = Complex.exp t • Complex.exp (-t) • v
    rw [smul_smul,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_smul]
  have e : ‖V.mkQL v‖ ≤ exp (t.re-exp (x-15*log L)) := by
    rw [eq,map_smul,norm_smul,Complex.norm_exp,sub_eq_add_neg]
    exact exp_mul_le le_rfl he (norm_nonneg _)
  exact near_of_quot e (exp_lt_exp.mpr (lt_add_one _))

lemma Ridge.band (a : Ridge g I L s x r d p) (hl : Grand L) (hx : L/10 ≤ x) :
    L/20 ≤ d-20*log L := by linarith only [a.low,hx,hl.logroom,hl.large]

lemma grant (hl : Grand L) (h : L/20 ≤ d-20*log L) :
    10*toll L + exp (d-20*log L) ≤ exp (d-10*log L) := by
  have ht : 10*toll L ≤ exp (10 + L/100) := exp_mul_le
    (exp_lift (by norm_num) le_rfl) le_rfl (toll_pos _).le
  exact exp_sum ht le_rfl (by linarith only [h,hl.logs,hl.large]) (by linarith only [hl.logs])
end Split

end FabryGap
end

-- At either side of a split the retained chart inherits the supported dimension.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial Module
open scoped Classical
namespace Split
variable {P : ℂ[X]} {I J : Finset ℂ} {h : ℕ} {g : ℂ → ℂ} {L s x r d p : ℝ} {z : ℂ}

theorem rank_half (f : Frame P g s L) (o : Orbit I h L) (a : Ridge g I L s x r d p)
    (hx : L/10 ≤ x) (hz : ‖z‖ = 1) (hj : J ⊆ I) (hne : J.Nonempty)
    (gap : ∀ i ∈ J, ∀ j ∈ I, j ∉ J →
      rating g (exp r*z) j + exp (d-10*log L) ≤ rating g (exp r*z) i) :
    dimFreq J (tagged P g s (cut L (d-20*log L))) ≤
      finrank ℂ (supported hj (tagged P g s x)) := by
  have hl := f.large
  have ho := a.band hl hx
  have ht := grant hl ho
  have h₁ := toll_one hl
  have h₂ := poly_toll hl (by decide : 3 ≤ 1000000)
  have h₃ : exp (d-10*log L) ≤ exp (x-15*log L) :=
    exp_le_exp.mpr (by linarith only [a.high,hl.logs])
  apply boundary_rank f (o.sub hj hne) a.left a.right _ ho hz
  intro w hw hw' i
  let j : ↥I := ⟨i.val,hj i.prop⟩
  let b := (wave I g r z j).re - exp (d-20*log L) - 1 - 5*toll L
  have hr : Near (freqSpace I (tagged P g s x)) (wave I (pe P g) r w) (exp b) := by
    have hh := real_diff (f.change o.units a.right (hz.le.trans (jetOuter_pos _).le) hw' j)
    apply (near_peak f o.units a hx j hw).weaken
    unfold b
    exact exp_le_exp.mpr (by linarith only [ht,h₃,h₁,hh])
  have hd (k : ↥I) (hk : k.val ∉ J) : ‖wave I (pe P g) r w k‖ ≤ exp b := by
    have he : (wave I g r z k).re + exp (d-10*log L) ≤ (wave I g r z j).re :=
      gap i i.prop k k.prop hk
    apply (local_factor f o.units a.right (hz.le.trans (jetOuter_pos _).le) hw' k).trans
    unfold b
    exact exp_le_exp.mpr (by linarith only [he,ht,h₁,h₂])
  have e := supported_near hl o hj hr hd
  change Near _ (restrict hj (wave I (pe P g) r w))
    (exp ((wave I g r z j).re - exp (d-20*log L) - 1))
  exact e.weaken (exp_le_exp.mpr (by unfold b; linarith))

end Split

end FabryGap
end

-- Every nonterminal stage has a smaller one at controlled cost.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial Split
open scoped Classical

lemma unit_scale {z : ℂ} {r : ℝ} (hz : ‖z‖ = exp r) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ exp r * u = z := by
  have he := Complex.ofReal_ne_zero.mpr (exp_pos r).ne'
  exact ⟨z / exp r,by rw [norm_div,hz,Complex.norm_real,Real.norm_of_nonneg
    (exp_pos _).le,div_self (exp_pos _).ne'],mul_div_cancel₀ _ he⟩

theorem fracture : Fracture := by
  intro P g s L f I h o x hx _ hn
  obtain ⟨r,d,p,a⟩ := find_ridge f o hx hn
  have hl := f.large
  have hd : 0 < d := by linarith only [a.band hl hx,hl.large,hl.logs]
  obtain ⟨z,hz,hc⟩ := small_side a f.hol o.inhabit hd
  have hm : ((leaders I (rating g z) (exp d/4)).card:ℝ) ≤ L^3 :=
    (Nat.cast_le.mpr (Finset.card_le_card (leaders_sub ..))).trans o.size
  obtain ⟨J,hj,hne,gap⟩ := select_leaders o.inhabit hl hm
  have hji := hj.trans (leaders_sub ..)
  have half := (Nat.mul_le_mul_left 2 (Finset.card_le_card hj)).trans hc
  obtain ⟨u,hu,he⟩ := unit_scale hz
  refine ⟨J,cut L (d-20*log L),hji,hne,half,?_,?_,?_⟩
  · unfold cut
    linarith only [a.low,hl.logs]
  · unfold cut
    linarith only [a.high,hl.logs]
  · exact rank_half f o a hx hu hji hne (he.symm ▸ gap)

lemma tag_mono {P : ℂ[X]} {g : ℂ → ℂ} {s x y : ℝ} (h : x ≤ y) :
    tagged P g s x ⊆ tagged P g s y := by
  intro n hn
  obtain ⟨h₁,h₂⟩ := (mem_marked (exp_pos x).le).mp hn
  have he := exp_le_exp.mpr h
  exact (mem_marked (exp_pos y).le).mpr ⟨h₁.trans he,(exp_le_exp.mpr (neg_le_neg he)).trans h₂⟩

end FabryGap
end

-- Root sets and residue projections.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open scoped Classical

def root (h : ℕ) := Complex.exp (2*Real.pi*Complex.I/h)
def wheel (h : ℕ) := (Finset.range h).image (fun j => root h ^ j)
def part (F : ℂ → ℂ) {h : ℕ} (a : ZMod h) := mask F (fun i => (i : ZMod h) = a)

variable {h : ℕ} {z : ℂ}

lemma primitive (hh : 0 < h) : IsPrimitiveRoot (root h) h := Complex.isPrimitiveRoot_exp _ hh.ne'

lemma root_inj (hh : 0 < h) : Set.InjOn (fun j => root h ^ j) (Finset.range h : Set ℕ) :=
  fun _ hi _ hj => (primitive hh).pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

lemma wheel_count (hh : 0 < h) : (wheel h).card = h := by
  rw [wheel,Finset.card_image_of_injOn (root_inj hh),Finset.card_range]

lemma wheel_one (hh : 0 < h) : 1 ∈ wheel h :=
  Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hh,pow_zero _⟩

lemma on_wheel (hh : 0 < h) (hz : z ∈ wheel h) : z^h = 1 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  rw [←pow_mul,mul_comm,pow_mul,(primitive hh).pow_eq_one,one_pow]

lemma wheel_phases (hh : 0 < h) : phases (wheel h) :=
  fun _ hz => Complex.norm_eq_one_of_pow_eq_one (on_wheel hh hz) hh.ne'

lemma wheel_sum (hh : 0 < h) (n : ℕ) :
    (∑ v ∈ wheel h, v^n) = if h ∣ n then (h:ℂ) else 0 := by
  rw [wheel,Finset.sum_image (root_inj hh)]
  have eq : (∑ j ∈ Finset.range h, (root h^j)^n) = ∑ j ∈ Finset.range h, (root h^n)^j :=
    Finset.sum_congr rfl fun _ _ => by rw [←pow_mul,mul_comm, pow_mul]
  rw [eq]
  split
  next hd => simp [((primitive hh).pow_eq_one_iff_dvd n).mpr hd]
  next hd =>
    have ne := mt ((primitive hh).pow_eq_one_iff_dvd n).mp hd
    have hw := geom_sum_mul (root h ^ n) h
    rw [←pow_mul,mul_comm n,pow_mul,(primitive hh).pow_eq_one,one_pow,sub_self] at hw
    exact (mul_eq_zero.mp hw).resolve_right (sub_ne_zero.mpr ne)

lemma part_hol {F : ℂ → ℂ} (hf : Entire F) (a : ZMod h) : Entire (part F a) :=
  (power_mask hf _).hol

lemma part_coeff {F : ℂ → ℂ} (hf : Entire F) (a : ZMod h) (i : ℕ) :
    cf (part F a) i = if (i:ZMod h) = a then cf F i else 0 := by
  unfold part
  rw [(power_mask hf _).coeffs]
  by_cases eq : (i:ZMod h) = a <;> simp [eq]

end FabryGap
end

-- Fourier projection is the moment of the full orbit.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Matrix
open scoped Classical
variable {h : ℕ} {F : ℂ → ℂ}

theorem part_sum (hh : 0 < h) (hf : Entire F) (n : ℕ) (z : ℂ) :
    (∑ v ∈ wheel h, v^n * F (v*z)) = h * part F (-(n:ZMod h)) z := by
  let f : ℂ → ℕ → ℂ := fun v k => v^n * (cf F k * (v*z)^k)
  have hs (v : ℂ) (_ : v ∈ wheel h) : HasSum (f v) (v^n * F (v*z)) :=
    (expand hf _).mul_left _
  have hu := (expand (part_hol hf (-(n:ZMod h))) z).mul_left (h:ℂ)
  refine (hasSum_sum hs).unique (hu.congr_fun fun k => ?_)
  have e : (∑ v ∈ wheel h, f v k) = (∑ v ∈ wheel h, v^(n+k)) * (cf F k * z^k) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
    unfold f
    rw [mul_pow]
    ring
  have hk : h ∣ n+k ↔ (k:ZMod h) = -(n:ZMod h) := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,add_comm,eq_neg_iff_add_eq_zero]
  rw [e,wheel_sum hh,part_coeff hf]
  by_cases hd : h ∣ n+k
  · rw [if_pos hd,if_pos (hk.mp hd)]
  · simp [hd,mt hk.mpr hd]

lemma partial_moment {I : Finset ℂ} {B : Finset (ZMod h)} (F : ℂ → ℂ)
    (s : ℝ) (z : ℂ) (n : ↥(constraints B)) :
    (samples I (constraints B)).mulVec (wave I F s z) n =
      ∑ v ∈ I, v^n.val * F (v*(exp s*z)) := by
  unfold mulVec dotProduct
  exact Finset.sum_coe_sort I (fun v => v^n.val*F (v*(exp s*z)))

lemma finite_mean {A : Finset ℂ} {C : ℝ} {f : ℂ → ℂ} (h : ∀ v ∈ A, ‖f v‖ ≤ C) :
    ‖∑ v ∈ A, f v‖ ≤ A.card * C := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul A (fun i => ‖f i‖) C h

end FabryGap
end

-- A bound for discarded rotations and for the full moments suffices to approximate the kernel.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial Matrix
open scoped Classical

def edgeLog (L : ℝ) := 2*L/5
structure Projection (P : ℂ[X]) (g : ℂ → ℂ) (s L ε : ℝ) (v : ℂ)
    {h : ℕ} (B : Finset (ZMod h)) : Prop where
  pos : 0 < h
  period : (h:ℝ) ≤ exp (L/1000)
  size : (B.card:ℝ) ≤ ε*h
  radius : ‖v‖ = exp s
  count : ((leaders (wheel h) (rating g v) (exp (edgeLog L)/4)).card:ℝ) ≤ L^3
  estimate : ∀ a : ZMod h, a ∉ B → ∀ z, ‖z‖ ≤ exp s →
    ‖part (pe P g) a z‖ ≤ exp ((g v).re - exp (L/2))

variable {P : ℂ[X]} {I : Finset ℂ} {g F : ℂ → ℂ} {h : ℕ} {B : Finset (ZMod h)}
  {L s ε C : ℝ} {v z : ℂ}

lemma wheel_cost (hl : Grand L) (hh : (h:ℝ) ≤ exp (L/1000)) : (h:ℝ) ≤ exp (toll L) := by
  exact hh.trans (exp_le_exp.mpr (by unfold toll; linarith only [hl.large,add_one_le_exp (L/100)]))

theorem projection_near (hl : Grand L) (o : Orbit I h L) (sub : I ⊆ wheel h) (hf : Entire F)
    (h₁ : ∀ a : ZMod h, a ∉ B → ‖part F a (exp s*z)‖ ≤ exp C)
    (h₂ : ∀ i ∈ wheel h, i ∉ I → ‖F (i*(exp s*z))‖ ≤ exp C) :
    Near (silence I B) (wave I F s z) (exp (C+5*toll L)) := by
  have hc0 := wheel_cost hl o.bound
  have hi := wheel_phases o.pos
  have he : C + 2*toll L + 3*toll L = C + 5*toll L := by ring
  rw [←he]
  apply silence_near hl o
  intro n
  let H := fun i : ℂ => i^n.val * F (i*(exp s*z))
  have hb : ‖∑ i ∈ wheel h, H i‖ ≤ exp (toll L + C) := by
    unfold H
    rw [part_sum o.pos hf,norm_mul,Complex.norm_natCast]
    exact exp_mul_le hc0 (h₁ _ (Finset.mem_filter.mp n.prop).2) (norm_nonneg _)
  have hc : ‖∑ i ∈ wheel h \ I, H i‖ ≤ exp (toll L + C) := by
    have hcard : ((wheel h \ I).card:ℝ) ≤ exp (toll L) := by
      apply le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
      rw [wheel_count o.pos]
      exact hc0
    refine (finite_mean (C := exp C) ?_).trans (exp_mul_le hcard le_rfl (exp_pos _).le)
    intro i hh
    obtain ⟨hw,hn⟩ := Finset.mem_sdiff.mp hh
    rw [show H i = i^n.val * F (i*(exp s*z)) from rfl,norm_mul,norm_pow,hi _ hw,one_pow,one_mul]
    exact h₂ i hw hn
  rw [partial_moment]
  change ‖∑ i ∈ I, H i‖ ≤ _
  rw [show (∑ i ∈ I, H i) = (∑ i ∈ wheel h, H i) - (∑ i ∈ wheel h \ I, H i) by
    rw [Finset.sum_sdiff_eq_sub sub,sub_sub_cancel]]
  exact (norm_sub_le _ _).trans (exp_reduce hb hc (by linarith only [toll_one hl]))

end FabryGap
end

-- Apply the boundary estimate near a maximizing direction of the real part.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial Module
open scoped Classical
variable {P : ℂ[X]} {I : Finset ℂ} {g : ℂ → ℂ} {h : ℕ} {B : Finset (ZMod h)}
  {L s ε : ℝ} {v : ℂ}

lemma edge_range (hl : Grand L) : L/20 ≤ edgeLog L - 20*log L ∧
    L/8 ≤ cut L (edgeLog L - 20*log L) := by
  unfold edgeLog cut
  constructor <;> linarith only [hl.large,hl.logroom]

lemma edge_budget (hl : Grand L) :
    exp (edgeLog L)/4 + exp (edgeLog L-10*log L) ≤ exp (L/2) := by
  have h : edgeLog L+1 ≤ L/2 := by unfold edgeLog; linarith only [hl.large]
  exact exp_sum (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 4)) le_rfl h
    (by linarith only [hl.logs,h])

theorem initial_rank (f : Frame P g s L) (p : Projection P g s L ε v B)
    (o : Orbit I h L) (hI : I ⊆ leaders (wheel h) (rating g v) (exp (edgeLog L)/4))
    (gap : ∀ i ∈ I, ∀ j ∈ wheel h, j ∉ I →
      rating g v j + exp (edgeLog L-10*log L) ≤ rating g v i) :
    dimFreq I (tagged P g s (L/8)) ≤ finrank ℂ (silence I B) := by
  obtain ⟨u,hu,rfl⟩ := unit_scale p.radius
  have hl := f.large
  have budget := Split.grant hl (edge_range hl).1
  have h₁ := toll_one hl
  have h₂ := poly_toll hl (by decide : 3 ≤ 1000000)
  have hloss := edge_budget hl
  refine (dimFreq_mono _ (tag_mono (edge_range hl).2)).trans ?_
  refine boundary_rank f o f.spos le_rfl (silence I B) (edge_range hl).1 hu ?_
  intro w hw hw' i
  let b := (wave I g s u i).re - exp (edgeLog L-20*log L) - 1 - 5*toll L
  have hv : (g (exp s*u)).re ≤ (wave I g s u i).re + exp (edgeLog L)/4 := by
    have hh := (Finset.mem_filter.mp (hI i.prop)).2 1 (wheel_one p.pos)
    simpa [rating,wave] using hh
  have hp (a : ZMod h) (ha : a ∉ B) : ‖part (pe P g) a (exp s*w)‖ ≤ exp b := by
    have hc : ‖(exp s:ℂ)*w‖ ≤ exp s := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (exp_pos _).le hw
    apply (p.estimate a ha _ hc).trans
    unfold b
    exact exp_le_exp.mpr (by linarith only [hv,hloss,h₁,budget])
  have hd (j : ℂ) (hj : j ∈ wheel h) (hn : j ∉ I) :
      ‖pe P g (j*(exp s*w))‖ ≤ exp b := by
    have he : (wave (wheel h) g s u ⟨j,hj⟩).re + exp (edgeLog L-10*log L) ≤
        (wave I g s u i).re := gap _ i.prop _ hj hn
    apply (local_factor f (wheel_phases p.pos) le_rfl
      (hu.le.trans (jetOuter_pos _).le) hw' ⟨j,hj⟩).trans
    unfold b
    exact exp_le_exp.mpr (by linarith only [he,budget,h₁,h₂])
  have e := projection_near hl o (hI.trans (leaders_sub ..)) (entire_pe P f.hol) hp hd
  exact e.weaken (exp_le_exp.mpr (by unfold b; linarith))

end FabryGap
end

-- The remaining task is to produce a circle with uniform projection bounds.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real Polynomial Module SupportCircle
open scoped Classical
variable {P : ℂ[X]} {g : ℂ → ℂ} {h M : ℕ} {B : Finset (ZMod h)}
  {L s a X δ ε : ℝ} {v : ℂ}

theorem from_projection (f : Frame P g s L) (p : Projection P g s L ε v B)
    (hsa : s ≤ a) (hB : exp L ≤ X) (hδε : δ ≤ ε)
    (hs : sparseUpTo (pe P g) (exp a) X δ M) : Reduced P g s L ε M := by
  letI : NeZero h := ⟨p.pos.ne'⟩
  obtain ⟨I,hI,hne,gap⟩ := select_leaders ⟨1,wheel_one p.pos⟩ f.large p.count
  have hw := hI.trans (leaders_sub ..)
  have o : Orbit I h L :=
    ⟨hne,(wheel_phases p.pos).of_subset hw,p.pos,p.period,fun _ hh => on_wheel p.pos (hw hh),
      (Nat.cast_le.mpr (Finset.card_le_card hI)).trans p.count⟩
  have hm := silence_bound o.units hne o.common B
  have hd := initial_rank f p o hI gap
  apply reduce_rank fracture f o hsa hB hδε hs
  apply le_trans (Nat.cast_le.mpr hd)
  have hc := Nat.cast_le (α := ℝ) |>.mpr hm
  rw [Nat.cast_mul,Nat.cast_mul] at hc
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr p.pos)
  exact (hc.trans (mul_le_mul_of_nonneg_left p.size (Nat.cast_nonneg _))).trans_eq (by ring)

def Produce : Prop :=
  ∀ P : ℂ[X], P ≠ 0 → ∀ S : ℝ, 0 ≤ S →
  ∃ w₀ : ℝ, 1000 ≤ w₀ ∧ ∀ M : ℕ, ∃ L₀ : ℝ, 1 ≤ L₀ ∧
  ∀ g : ℂ → ℂ, Entire g → g 0 = 0 → sizeOne g ≤ S →
  ∀ t L w a X δ : ℝ, Band g t L w → w₀ ≤ w → L₀ ≤ L →
    1 ≤ t → a ≤ L → a - t = 1 / w → 0 < δ → δ ≤ 1/4 →
    exp (height g a) * height g a ^ 20 ≤ X →
    sparseUpTo (pe P g) (exp a) X δ M →
    ∃ (s : ℝ) (v : ℂ) (h : ℕ) (B : Finset (ZMod h)),
      t ≤ s ∧ s ≤ a ∧ exp L ≤ X ∧ Frame P g s L ∧ Projection P g s L (δ*(1+1/w)) v B

theorem transfer_of_produce (p : Produce) : Transfer := by
  intro P hp S hs
  obtain ⟨w₀,hw₀,pp⟩ := p P hp S hs
  refine ⟨w₀,hw₀,fun M => ?_⟩
  obtain ⟨L₀,hL₀,hh⟩ := pp M
  refine ⟨L₀,hL₀,?_⟩
  intro g hg hz hc t L w a X δ h hw hL ht ha he hd hd' hB hc'
  obtain ⟨s,v,n,A,lo,hi,lim,f,pr⟩ := hh g hg hz hc t L w a X δ h hw hL ht ha he hd hd' hB hc'
  have pos : 0 < w := by linarith
  have inc : δ ≤ δ*(1+1/w) := le_mul_of_one_le_right hd.le (le_add_of_nonneg_right (by positivity))
  obtain ⟨d,Y,h₁,h₂,h₃,h₄⟩ := from_projection f pr hi lim inc hc'
  exact ⟨s,d,Y,lo,hi,h₁,h₂,h₃,h₄⟩

end FabryGap
end

-- Analytic divided differences keep a small bound at all remaining separated nodes.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {R r δ B ε : ℝ} {x y : ℂ} {f : ℂ → ℂ}

lemma dslope_at (hd : 0 < δ) (hx : ‖f x‖ ≤ ε) (hy : ‖f y‖ ≤ ε)
    (h : δ ≤ ‖y-x‖) : ‖dslope f x y‖ ≤ 2*ε/δ := by
  have e := congrArg norm (sub_smul_dslope f x y)
  rw [norm_smul] at e
  rw [le_div_iff₀ hd,mul_comm]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
    (e.le.trans (by linarith only [norm_sub_le (f y) (f x),hx,hy]))

lemma dslope_disk (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h : r < R) (hx : ‖x‖ ≤ r)
    (hb : ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ B) (hy : ‖y‖ ≤ R) :
    ‖dslope f x y‖ ≤ 2*B/(R-r) := by
  have hp : 0 < R := (norm_nonneg x).trans_lt (hx.trans_lt h)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) R) isBounded_ball
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hp.ne']
    exact (hf.dslope x).differentiableOn
  · intro z hz
    rw [frontier_ball _ hp.ne',mem_sphere,dist_zero_right] at hz
    exact dslope_at (sub_pos.mpr h) (hb _ (hx.trans h.le)) (hb _ hz.le)
      (by linarith only [hz,hx,norm_jump z x])
  rw [closure_ball _ hp.ne',mem_closedBall,dist_zero_right]
  exact hy

lemma interpolation_step (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (h : ‖f x‖ ≤ ε)
    (hd : ‖dslope f x y‖ ≤ B) : ‖f y‖ ≤ ε+2*r*B := by
  have e := congrArg norm (sub_smul_dslope f x y)
  rw [norm_smul] at e
  have hu : ‖y-x‖ ≤ 2*r := by linarith only [norm_sub_le y x,hy,hx]
  have he := mul_le_mul hu hd (norm_nonneg _) ((norm_nonneg _).trans hu)
  linarith only [norm_jump (f y) (f x),e,h,he]

end FabryGap
end

-- A single interpolation inequality handles both angles and residue classes.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {R r δ B ε : ℝ} {y : ℂ} {f : ℂ → ℂ}

theorem interpolate {α : Type} (S : Finset α) (u : α → ℂ)
    (hr : 0 < r) (h : r < R) (hd : 0 < δ) (hn : 0 ≤ ε) (hb : 0 ≤ B)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (big : ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (small : ∀ i ∈ S, ‖f (u i)‖ ≤ ε)
    (loc : ∀ i ∈ S, ‖u i‖ ≤ r)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ ‖u i-u j‖) (hy : ‖y‖ ≤ r) :
    ‖f y‖ ≤ ε*(1+4*r/δ)^S.card + B*(4*r/(R-r))^S.card := by
  induction S using Finset.induction_on generalizing ε B f with
  | empty =>
    rw [Finset.card_empty,pow_zero,pow_zero,mul_one,mul_one]
    exact (big _ (hy.trans h.le)).trans (le_add_of_nonneg_left hn)
  | @insert i S hi ih =>
    have hi' := Finset.mem_insert_self i S
    have keep {j} (hj : j ∈ S) : j ∈ insert i S := Finset.mem_insert_of_mem hj
    have here := loc i hi'
    have w := small i hi'
    have hp := sub_pos.mpr h
    have hs (j) (hj : j ∈ S) : ‖dslope f (u i) (u j)‖ ≤ 2*ε/δ :=
      dslope_at hd w (small j (keep hj))
        (sep j (keep hj) i hi' (fun he => hi (he ▸ hj)))
    have ht := ih (ε := 2*ε/δ) (B := 2*B/(R-r)) (by positivity) (by positivity)
      (hf.dslope (u i)) (fun _ hz => dslope_disk hf h here big hz) hs
      (fun _ hj => loc _ (keep hj)) (fun _ hj _ hk => sep _ (keep hj) _ (keep hk))
    refine (interpolation_step here hy w ht).trans ?_
    rw [Finset.card_insert_of_notMem hi,pow_succ,pow_succ]
    have paid : ε ≤ ε*(1+4*r/δ)^S.card :=
      le_mul_of_one_le_right hn (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    conv_lhs => rhs; rw [mul_add]
    calc
      _ ≤ ε*(1+4*r/δ)^S.card +
          (2*r*(2*ε/δ*(1+4*r/δ)^S.card) + 2*r*(2*B/(R-r)*(4*r/(R-r))^S.card)) :=
        (add_le_add_left paid _)
      _ = _ := by ring

end FabryGap
end

-- The exponent form separates the small values cost from the remainder.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {r R δ M a b d S : ℝ} {y : ℂ} {f : ℂ → ℂ}

lemma interpolation_ratio (hr : 0 < r) :
    4*r/(20*r-r) ≤ exp (-1) := by
  rw [exp_neg,←one_div,div_le_div_iff₀ (by linarith) (exp_pos _)]
  linarith only [mul_lt_mul_of_pos_right exp_one_lt_d9 hr,hr]

lemma node_factor (hr : r ≤ exp a) (hd : exp (-b) ≤ δ) (hp : 0 ≤ r) (hc : 0 ≤ a+b) :
    1+4*r/δ ≤ exp (a+b+5) := by
  have pd := (exp_pos _).trans_le hd
  have hw : 4*r/δ ≤ exp (4+a+b) := by
    rw [div_le_iff₀ pd]
    refine (exp_mul_le (exp_lift (by norm_num : (0:ℝ) ≤ 4) le_rfl) hr hp).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
    rw [←exp_add,exp_le_exp]
    linarith
  rw [add_comm]
  exact exp_sum_one hw (by linarith) (by linarith)

theorem interpolate_log {α : Type} (T : Finset α) (u : α → ℂ)
    (hr : 0 < r) (hu : r ≤ exp a) (hc : 0 ≤ a+b)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (20*r)))
    (big : ∀ z, ‖z‖ ≤ 20*r → ‖f z‖ ≤ exp M)
    (small : ∀ i ∈ T, ‖f (u i)‖ ≤ exp d)
    (loc : ∀ i ∈ T, ‖u i‖ ≤ r)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → exp (-b) ≤ ‖u i-u j‖)
    (hy : ‖y‖ ≤ r)
    (h1 : d + T.card*(a+b+5) + 1 ≤ S) (h2 : M-T.card+1 ≤ S) :
    ‖f y‖ ≤ exp S := by
  have h := interpolate T u hr (by linarith) (exp_pos _) (exp_pos _).le (exp_pos _).le
    hf big small loc sep hy
  have hd := sub_pos.mpr (show r < 20*r by linarith)
  apply h.trans
  rw [show M-(T.card:ℝ) = M+T.card*(-1) by ring] at h2
  apply exp_sum _ _ h1 h2
  · rw [exp_add,exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (node_factor hu le_rfl hr.le hc) _) (exp_pos _).le
  rw [exp_add,exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (interpolation_ratio hr) _) (exp_pos _).le

end FabryGap
end

-- Discrete sampling on a fine regular polygon recovers the Taylor coefficients with a uniform tail.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {N n : ℕ} {f g : ℂ → ℂ} {B : ℝ}

def average (N : ℕ) (f : ℂ → ℂ) := (∑ i ∈ wheel N, f i) / (N:ℂ)

lemma mean_sub (N : ℕ) (f g : ℂ → ℂ) :
    average N f - average N g = average N (fun z => f z-g z) := by
  rw [average,average,average,Finset.sum_sub_distrib,sub_div]

lemma mean_bound (hn : 0 < N) (h : ∀ v ∈ wheel N, ‖f v‖ ≤ B) : ‖average N f‖ ≤ B := by
  rw [average,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  simpa only [wheel_count hn] using finite_mean h

lemma mean_hol (N : ℕ) (F : ℂ → ℂ → ℂ) (h : ∀ v ∈ wheel N, Entire (F v)) :
    Entire (fun z => average N (fun v => F v z)) :=
  (Differentiable.fun_sum h).div_const _

lemma mean_extract (hf : Entire f) (hn : n < N) (z : ℂ) :
    average N (fun v => (v^n)⁻¹ * f (v*z)) = part f (n:ZMod N) z := by
  have hp := Nat.zero_lt_of_lt hn
  have he (v : ℂ) (hv : v ∈ wheel N) : (v^n)⁻¹ = v^(N-n) := by
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_add,Nat.add_sub_of_le hn.le,on_wheel hp hv]
  have hc : -((N-n:ℕ):ZMod N) = n := by
    rw [Nat.cast_sub hn.le,ZMod.natCast_self,zero_sub,neg_neg]
  have h0 : (N:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [average,Finset.sum_congr rfl (g := fun v => v^(N-n) * f (v*z))
    (fun i hi => by rw [he i hi]),part_sum hp hf,hc,mul_div_cancel_left₀ _ h0]

lemma single_part (hf : Entire f) (hn : n < N) (z : ℂ) :
    ‖part f (n:ZMod N) z - cf f n*z^n‖ ≤ ∑' k, mass f ‖z‖ (k+N) := by
  let F := part f (n:ZMod N)
  have hs := expand (part_hol hf (n:ZMod N)) z
  have head : ∑ i ∈ Finset.range N, cf F i * z^i = cf f n*z^n := by
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
    · rw [show F = part f (n:ZMod N) from rfl,part_coeff hf,if_pos rfl]
    intro i hi ne
    have h : (i:ZMod N) ≠ n := fun e => ne
      (((ZMod.natCast_eq_natCast_iff _ _ _).mp e).eq_of_lt_of_lt (Finset.mem_range.mp hi) hn)
    rw [show F = part f (n:ZMod N) from rfl,part_coeff hf,if_neg h,zero_mul]
  have split := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq,head] at split
  rw [←split,add_sub_cancel_left]
  have ht := (summable_nat_add_iff N).mpr hs.summable
  apply (norm_tsum_le_tsum_norm ht.norm).trans
  apply Summable.tsum_le_tsum _ ht.norm ((summable_nat_add_iff N).mpr (mass_summable hf (norm_nonneg z)))
  intro i
  rw [norm_mul,norm_pow,mass,part_coeff hf]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  split <;> simp

end FabryGap
end

-- Interpolate along one residue class using the logarithm of a near-identity rotation.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {h m n : ℕ} {v t : ℂ}

def offset (h m n : ℕ) := ((n:ℂ)-m)/h

lemma offset_norm (h m n : ℕ) : ‖offset h m n‖ = |(n:ℝ)-m|/h := by
  rw [offset,norm_div,Complex.norm_natCast,←Complex.ofReal_natCast,←Complex.ofReal_natCast,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

lemma offset_sep (hh : 0 < h) (k : ℕ) (hm : m ≠ n) :
    1/(h:ℝ) ≤ ‖offset h k m-offset h k n‖ := by
  rw [offset,offset,←sub_div,sub_sub_sub_cancel_right]
  change _ ≤ ‖offset h n m‖
  rw [offset_norm]
  have he : (1:ℝ) ≤ |(m:ℝ)-n| := by
    apply le_abs.mpr
    rcases lt_or_gt_of_ne hm with h|h
    · right
      have : (m:ℝ)+1 ≤ n := by exact_mod_cast h
      linarith
    · left
      have : (n:ℝ)+1 ≤ m := by exact_mod_cast h
      linarith
  exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)

lemma offset_exp (hh : 0 < h) (hv : ‖v‖ = 1) (ht : Complex.exp t = v^h)
    (hn : (n:ZMod h) = m) : v^m * Complex.exp (offset h m n * t) = v^n := by
  have nz : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have h0 : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff m n h).mp hn.symm)
  have he : offset h m n = (k:ℂ) := by
    rw [offset,div_eq_iff h0,mul_comm]
    exact_mod_cast hk
  rw [he,Complex.exp_int_mul,ht,←zpow_natCast v h,←zpow_mul]
  rw [←hk,zpow_sub₀ nz,zpow_natCast,zpow_natCast,mul_div_cancel₀ _ (pow_ne_zero _ nz)]

lemma offset_sample (hh : 0 < h) (hv : ‖v‖ = 1) (ht : Complex.exp t = v^h)
    (hn : (n:ZMod h) = m) (c : ℂ) :
    (v^m)⁻¹ * c * Complex.exp (-(offset h m n*t)) = (v^n)⁻¹*c := by
  rw [Complex.exp_neg,mul_right_comm,←mul_inv,offset_exp hh hv ht hn]

end FabryGap
end

-- On a good arc, logarithmic weights are entire in the interpolating variable.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

structure Arcs (F : ℂ → ℂ) (s A a τ : ℝ) (h : ℕ) : Prop where
  pos : 0 < h
  tol : 0 ≤ τ
  top : ∀ v : ℂ, ‖v‖ = 1 → ‖F (v*exp s)‖ ≤ exp A
  align : ∀ v : ℂ, ‖v‖ = 1 → ‖F (v*exp s)‖ ≤ exp a ∨
    ∃ t : ℂ, Complex.exp t = v^h ∧ ‖t‖ ≤ τ

variable {F : ℂ → ℂ} {s A a τ : ℝ} {h : ℕ}

def sample (F : ℂ → ℂ) (s : ℝ) (n : ℕ) (v : ℂ) := (v^n)⁻¹ * F (v*exp s)

lemma sample_norm (F : ℂ → ℂ) (s : ℝ) (n : ℕ) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖sample F s n v‖ = ‖F (v*exp s)‖ := by
  rw [sample,norm_mul,norm_inv,norm_pow,hv,one_pow,inv_one,one_mul]

lemma Arcs.single (p : Arcs F s A a τ h) (m : ℕ) (v : ℂ) :
    ∃ f : ℂ → ℂ, Entire f ∧ ∀ _ : ‖v‖ = 1,
      (∀ z : ℂ, ‖f z‖ ≤ exp (A+‖z‖*τ)) ∧
      ∀ n : ℕ, (n:ZMod h) = m → ‖f (offset h m n) - sample F s n v‖ ≤ exp a := by
  by_cases hv : ‖v‖ = 1
  · rcases p.align v hv with low|⟨t,ht,hw⟩
    · refine ⟨fun _ => 0,differentiable_const _,fun _ => ⟨fun z => by simp [(exp_pos _).le],
        fun n _ => ?_⟩⟩
      rwa [zero_sub,norm_neg,sample_norm _ _ _ hv]
    refine ⟨fun z => sample F s m v * Complex.exp (-(z*t)),?_,
      fun _ => ⟨fun z => ?_,fun n hn => ?_⟩⟩
    · unfold Entire
      fun_prop
    · rw [norm_mul,sample_norm _ _ _ hv,Complex.norm_exp]
      exact exp_mul_le (p.top _ hv) (exp_le_exp.mpr ((Complex.re_le_norm _).trans
        (by rw [norm_neg,norm_mul]; exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)))) (exp_pos _).le
    · simp only [sample,offset_sample p.pos hv ht hn,sub_self,norm_zero]
      exact (exp_pos _).le
  exact ⟨fun _ => 0,differentiable_const _,fun he => False.elim (hv he)⟩

end FabryGap
end

-- One finite polygon approximates every coefficient needed for interpolation.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {F : ℂ → ℂ} {s A a τ : ℝ} {h : ℕ}

theorem Arcs.approx (p : Arcs F s A a τ h) (hf : Entire F) (m M : ℕ) :
    ∃ f : ℂ → ℂ, Entire f ∧ (∀ z : ℂ, ‖f z‖ ≤ exp (A + ‖z‖*τ)) ∧
      ∀ n : ℕ, n ≤ M → (n:ZMod h) = m →
        ‖f (offset h m n) - cf F n * (exp s:ℂ)^n‖ ≤ exp (a+1) := by
  choose H hh he using p.single m
  obtain ⟨N,hn,hN⟩ := ((eventually_gt_atTop M).and ((tendsto_sum_nat_add
    (mass F (exp s))).eventually (gt_mem_nhds (exp_pos a)))).exists
  have hn0 := Nat.zero_lt_of_lt hn
  let f := fun z => average N (fun v => H v z)
  have hp := wheel_phases hn0
  refine ⟨f,mean_hol _ H (fun _ _ => hh _),fun z => mean_bound hn0
    (fun _ hv => (he _ (hp _ hv)).1 z),fun n hn' eq => ?_⟩
  have h1 : ‖f (offset h m n)-average N (sample F s n)‖ ≤ exp a := by
    unfold f
    rw [mean_sub]
    exact mean_bound hn0 fun _ hv => (he _ (hp _ hv)).2 n eq
  have h2 : ‖average N (sample F s n) - cf F n * (exp s:ℂ)^n‖ ≤ exp a := by
    have hlt := hn'.trans_lt hn
    unfold sample
    rw [mean_extract hf hlt]
    refine (single_part hf hlt _).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact le_of_lt hN
  exact (norm_triangle _ (average N (sample F s n)) _).trans (exp_reduce h1 h2 le_rfl)

lemma mass_scalar (F : ℂ → ℂ) (s : ℝ) (n : ℕ) :
    ‖cf F n * (exp s:ℂ)^n‖ = mass F (exp s) n := by
  rw [mass,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]

end FabryGap
end

-- Sufficiently many small coefficients suppress every coefficient in the same class nearby.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
variable {F : ℂ → ℂ} {s A a τ R b c Y : ℝ} {h : ℕ}

theorem Arcs.interpolate (p : Arcs F s A a τ h) (hf : Entire F) (m M : ℕ)
    (hm : m ≤ M) (T : Finset ℕ)
    (hr : 0 < R) (hu : R ≤ exp b) (hh : (h:ℝ) ≤ exp c) (hbc : 0 ≤ b+c)
    (nodes : ∀ n ∈ T, n ≤ M ∧ (n:ZMod h) = m ∧ ‖offset h m n‖ ≤ R ∧ mass F (exp s) n ≤ exp a)
    (h1 : a+2+T.card*(b+c+5)+2 ≤ Y) (h2 : A+20*R*τ-T.card+2 ≤ Y) (h3 : a+2 ≤ Y) :
    mass F (exp s) m ≤ exp Y := by
  obtain ⟨f,hf',top,close⟩ := p.approx hf m M
  have hb (z) (hz : ‖z‖ ≤ 20*R) : ‖f z‖ ≤ exp (A+20*R*τ) :=
    (top _).trans (exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right hz p.tol) _))
  have hs (n) (hn : n ∈ T) : ‖f (offset h m n)‖ ≤ exp (a+2) := by
    obtain ⟨hn₀,he,_,hn'⟩ := nodes n hn
    apply (norm_jump _ (cf F n * (exp s:ℂ)^n)).trans
    exact exp_sum (close n hn₀ he) ((mass_scalar _ _ _).le.trans hn')
      (by linarith) (by linarith)
  have sep (i) (_ : i ∈ T) (j) (_ : j ∈ T) (ne : i ≠ j) :
      exp (-c) ≤ ‖offset h m i-offset h m j‖ := by
    rw [exp_neg,inv_eq_one_div]
    exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr p.pos) hh).trans (offset_sep p.pos _ ne)
  have hu' : AnalyticOnNhd ℂ f univ := hf'.differentiableOn.analyticOnNhd isOpen_univ
  have hzero : offset h m m = 0 := by simp [offset]
  have est : ‖f 0‖ ≤ exp (Y-1) := interpolate_log T (offset h m) hr hu hbc
    (hu'.mono (subset_univ _)) hb hs (fun n hn => (nodes n hn).2.2.1) sep (by simpa using hr.le)
    (by linarith only [h1]) (by linarith only [h2])
  have near := close m hm rfl
  rw [hzero,norm_sub_rev] at near
  rw [←mass_scalar]
  exact (norm_jump _ (f 0)).trans (exp_sum near est (by linarith only [h3]) (by linarith))

end FabryGap
end

-- An interval contains a complete block in every residue for each full period.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical

def within (n W : ℝ) (A : Finset ℕ) := A.filter fun j : ℕ => |(j:ℝ)-n| ≤ W
def zone (n W : ℝ) := within n W (Finset.range (⌊n+W⌋₊+1))
def slice {h : ℕ} (A : Finset ℕ) (a : ZMod h) := A.filter fun j : ℕ => (j:ZMod h) = a

variable {n W : ℝ} {h i : ℕ} {A : Finset ℕ} {a : ZMod h}

lemma in_zone : i ∈ zone n W ↔ |(i:ℝ)-n| ≤ W := by
  simp only [zone,within,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  constructor
  · exact And.right
  intro he
  exact ⟨Nat.le_floor (by linarith only [(abs_le.mp he).2]),he⟩

lemma in_slice : i ∈ slice A a ↔ i ∈ A ∧ (i:ZMod h) = a := Finset.mem_filter

lemma zone_size {i j : ℕ} (hi : i ∈ zone n W) (hj : j ∈ zone n W) :
    |(i:ℝ)-j| ≤ 2*W := by
  obtain ⟨a,b⟩ := abs_le.mp (in_zone.mp hi)
  obtain ⟨c,d⟩ := abs_le.mp (in_zone.mp hj)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma class_lower [NeZero h] (a : ZMod h) (hn : W ≤ n) :
    ⌊(2*W-1)/h⌋₊ ≤ (slice (zone n W) a).card := by
  let k := ⌊(2*W-1)/h⌋₊
  let b := ⌈n-W⌉₊
  let j := (a-(b:ZMod h)).val
  let f := fun t : ℕ => b + (j+t*h)
  have hp := NeZero.pos h
  change k ≤ _
  rw [←Finset.card_range k]
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    have hj : j < h := ZMod.val_lt _
    have hu := (Nat.le_floor_iff' (Nat.succ_ne_zero t)).mp ht'
    push_cast at hu
    have hc : ((t:ℝ)+1)*h ≤ 2*W-1 :=
      (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp hu
    have hℓ : (j:ℝ) < h := by exact_mod_cast hj
    have hlo : n-W ≤ b := Nat.le_ceil _
    have hhi : (b:ℝ) < n-W+1 := Nat.ceil_lt_add_one (sub_nonneg.mpr hn)
    apply in_slice.mpr
    constructor
    · rw [in_zone]
      unfold f
      push_cast
      have hnn : 0 ≤ (j:ℝ)+t*h := by positivity
      exact abs_le.mpr ⟨by linarith only [hlo,hnn],by linarith only [hhi,hℓ,hc]⟩
    · simp [f,j,ZMod.natCast_self]
  · intro i _ j' _ hij
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel (Nat.add_left_cancel hij))

end FabryGap
end

-- Dense classes carry a proportional share of the visible coefficients.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
open scoped Classical
variable {h : ℕ} {n W u D δ : ℝ} {A : Finset ℕ}

def heavy (h : ℕ) [NeZero h] (A : Finset ℕ) (D : ℝ) : Finset (ZMod h) :=
  Finset.univ.filter fun a => D ≤ ((slice A a).card:ℝ)

lemma heavy_cost [NeZero h] (A : Finset ℕ) (D : ℝ) :
    ((heavy h A D).card:ℝ)*D ≤ A.card := by
  let S := heavy h A D
  have hc : ∑ i ∈ S, (slice A i).card ≤ A.card := by
    unfold slice
    rw [Finset.sum_card_fiberwise_eq_card_filter A S (fun i : ℕ => (i : ZMod h))]
    exact Finset.card_filter_le _ _
  have ub : ∑ i ∈ S, ((slice A i).card:ℝ) ≤ A.card := by exact_mod_cast hc
  refine le_trans ?_ ub
  rw [←nsmul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun _ hh => (Finset.mem_filter.mp hh).2

lemma many_omitted [NeZero h] (hn : W ≤ n) {a : ZMod h}
    (ha : a ∉ heavy h (within n W A) D) :
    2*W/h - 2 - D ≤ (((slice (zone n W) a) \ A).card:ℝ) := by
  have hp : (1:ℝ) ≤ h := by exact_mod_cast (NeZero.pos h : 1 ≤ h)
  have hc := Nat.lt_succ_floor ((2*W-1)/h)
  rw [Nat.cast_succ] at hc
  have hc' := Nat.cast_le (α := ℝ) |>.mpr (class_lower a hn)
  have hh : ((slice (within n W A) a).card:ℝ) < D :=
    lt_of_not_ge (fun e => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
  have eq : slice (zone n W) a ∩ A = slice (within n W A) a := by
    ext i
    simp only [Finset.mem_inter,in_slice,in_zone,within,Finset.mem_filter]
    tauto
  have c := Finset.card_sdiff_add_card_inter (slice (zone n W) a) A
  rw [eq] at c
  have e := congrArg (Nat.cast (R := ℝ)) c
  rw [Nat.cast_add] at e
  rw [sub_div] at hc hc'
  have h₁ : (1:ℝ)/h ≤ 1 := div_le_one_of_le₀ hp (by positivity)
  linarith only [e,h₁,hc,hc',hh]

lemma zone_upper (hn : W ≤ n) (hw : 0 ≤ W) : ((zone n W).card:ℝ) ≤ 2*W+1 := by
  let b := ⌈n-W⌉₊
  have hb (i) (hi : i ∈ zone n W) : b ≤ i :=
    Nat.ceil_le.mpr (by linarith only [(abs_le.mp (in_zone.mp hi)).1])
  have ub : (zone n W).card ≤ (Finset.range (⌊2*W⌋₊+1)).card := by
    apply Finset.card_le_card_of_injOn (fun i => i-b)
    · intro i hi
      rw [Finset.mem_coe,Finset.mem_range,Nat.lt_succ_iff]
      apply Nat.le_floor
      rw [Nat.cast_sub (hb i hi)]
      have hlo : n-W ≤ b := Nat.le_ceil _
      linarith only [hlo,(abs_le.mp (in_zone.mp hi)).2]
    intro i hi j hj he
    change i-b = j-b at he
    have h1 := hb i hi
    have h2 := hb j hj
    omega
  rw [Finset.card_range] at ub
  refine (Nat.cast_le.mpr ub).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (by positivity)) _

end FabryGap
end

-- Logarithmic parameters for the grid and the density budget.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real

structure Scale (L u : ℝ) : Prop where
  base : Grand L
  wide : 1000000 ≤ u
  coupled : 98*u ≤ log L

namespace Scale
variable {L u : ℝ} (b : Scale L u)

include b
lemma pos : 0 < u := by linarith only [b.wide]
lemma pay : 10^26*u ≤ L := by linarith only [b.coupled,b.base.logroom,b.wide]
lemma little : exp (-u) ≤ 1/2 := (exp_tiny (by linarith only [b.wide])).le
lemma wide_loss : 1 + exp (-(3*u)) ≤ (1 + exp (-u))*(1-exp (-(3*u))) := by
  have ht : 3*exp (-(3*u)) ≤ exp (-u) :=
    exp_mul_to (exp_lift (by norm_num) le_rfl) le_rfl (exp_pos _).le (by linarith only [b.wide])
  have hb := mul_le_mul_of_nonneg_right b.little (exp_pos (-(3*u))).le
  linarith only [ht,hb,exp_pos (-(3*u))]

lemma fee {t : ℝ} (ht : 0 < t) (ht' : 1 ≤ t) : exp (-(t*u)) ≤ 1/2 :=
  (exp_le_exp.mpr (by nlinarith only [ht',b.pos])).trans b.little

lemma loss_pos : 0 < 1-exp (-(3*u)) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [b.pos]))

lemma width : exp (4*L/5) ≤ exp (9*L/10) :=
  exp_le_exp.mpr (by linarith only [b.base.large])

lemma small_class_count {h : ℕ} [NeZero h] {W δ : ℝ} (A : Finset ℕ)
    (hw : 0 < W) (hd : 0 ≤ δ) (hA : (A.card:ℝ) ≤ 2*W*δ*(1+exp (-(3*u)))) :
    ((heavy h A (2*W/h*(1-exp (-(3*u))))).card:ℝ) ≤ δ*(1+exp (-u))*h := by
  let d := 2*W/h*(1-exp (-(3*u)))
  have hp : (0:ℝ) < h := Nat.cast_pos.mpr (NeZero.pos _)
  have he : 0 < d := mul_pos (by positivity) b.loss_pos
  apply le_of_mul_le_mul_right _ he
  refine ((heavy_cost A d).trans hA).trans ?_
  refine (mul_le_mul_of_nonneg_left b.wide_loss (by positivity : 0 ≤ 2*W*δ)).trans_eq ?_
  unfold d
  field_simp

end Scale

end FabryGap
end

-- Numerical room for interpolation in every ordinary residue.
noncomputable section
namespace FabryGap
open Filter Set Metric
open scoped Topology

open Real
def window (L : ℝ) := exp (4*L/5)
def stride (L : ℝ) (h : ℕ) := 2*window L/h
def dense (L u : ℝ) (h : ℕ) := stride L h * (1-exp (-(3*u)))

namespace Scale
variable {L u n D : ℝ} {h : ℕ} (b : Scale L u)
include b

lemma zone_size_ub (hn : window L ≤ n) :
    ((zone n (window L)).card:ℝ) ≤ exp (81*L/100) := by
  refine (zone_upper hn (exp_pos _).le).trans ?_
  unfold window
  exact exp_sum_one (exp_mul_le (exp_lift (by norm_num : (0:ℝ) ≤ 2) le_rfl)
    le_rfl (exp_pos _).le) (by linarith only [b.base.large]) (by linarith only [b.base.large])

lemma stride_top (hp : 0 < h) : stride L h ≤ exp L := by
  have hl : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h from hp)
  apply (div_le_self (by unfold window; positivity) hl).trans
  exact exp_mul_to (exp_lift (by norm_num : (0:ℝ) ≤ 2) le_rfl) le_rfl (exp_pos _).le
    (by linarith only [b.base.large])

lemma stride_floor (hp : 0 < h) (hh : (h:ℝ) ≤ exp (L/1000)) :
    exp (79*L/100) ≤ stride L h := by
  rw [stride,le_div_iff₀ (Nat.cast_pos.mpr hp)]
  apply le_trans _ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2))
  exact exp_mul_to le_rfl hh (Nat.cast_nonneg _) (by linarith only [b.base.large])

lemma enough_nodes (hd : exp (79*L/100) ≤ D) :
    L^3 + 20*D*exp (-(20*u)) + exp (7*L/10) + 2 ≤ D - 2 - D*(1-exp (-(3*u))) := by
  have hc : 20*D*exp (-(20*u)) ≤ D*exp (-(3*u+1)) := by
    rw [mul_comm 20,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ((exp_pos _).le.trans hd)
    exact exp_mul_to (exp_lift (by norm_num : (0:ℝ) ≤ 20) le_rfl) le_rfl (exp_pos _).le
      (by linarith only [b.wide])
  have hi : L^3 + exp (7*L/10) + 4 ≤ D*exp (-(3*u+1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
    rw [←exp_add]
    exact exp_sum (exp_sum (poly_toll b.base (by decide)) le_rfl (c := 71*L/100)
      (by linarith only [b.base.large]) (by linarith only [b.base.large]))
      (exp_lift (by norm_num : (0:ℝ) ≤ 4) le_rfl)
      (by linarith only [b.pay,b.base.large]) (by linarith only [b.pay,b.base.large])
  have hsum := mul_le_mul_of_nonneg_left
    (exp_chop (by linarith : -(3*u+1)+1 ≤ -(3*u))) ((exp_pos _).le.trans hd)
  linarith only [hc,hi,hsum]
end Scale

end FabryGap
end

