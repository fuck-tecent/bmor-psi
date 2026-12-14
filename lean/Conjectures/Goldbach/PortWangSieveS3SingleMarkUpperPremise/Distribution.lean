import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Transform
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Window
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Tiles
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Spectrum

section

/-!
Dyadic exponents for the shifted harmonic square.  The conversion of
the ceiling to a power estimate adapts Part019 of
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7.Block
open Finset Goldbach.Dyadic2k.HighModulus WangS3.Geo

variable {x : Block} {j P k : ℕ}

def auxiliaryExp (x : Block) : ℝ :=
  if x.X = 1 ∧ x.Y = 1 ∧ 4399/10000 ≤ r6Log x.H x.N then 4*r6η else 0

theorem retained_spec (hq : Quiet j P 1 k x.H) (hr : Ready hybridShape j P k x) :
    Odd x.retained ∧ (x.retained = 1 ∨ x.retained.Prime) := by
  let : R6Large x.H := hq.large
  have hE : 2 ≤ r4E x.H := by
    have h2 : (2:ℝ) ≤ ((r4E x.H):ℝ) := by
      refine le_trans ?_ (Nat.le_ceil ((x.H:ℝ)^(4/1000000:ℝ)))
      exact (show (2:ℝ) ≤ 64 by norm_num).trans (hq.large.small.trans
        (r6_mono (by norm_num [r6ι])))
    exact_mod_cast h2
  unfold retained
  split
  · exact ⟨r6_aux_odd hE hr.aux,r6_aux_prime hr.aux⟩
  · exact ⟨odd_one,Or.inl rfl⟩

theorem retained_bounds [R6Large x.H] (hr : Ready hybridShape j P k x) :
    (x.H:ℝ)^x.auxiliaryExp ≤ x.retained ∧ R6Up x.H x.retained (x.auxiliaryExp+2*r6ι) := by
  have h1 : (x.H:ℝ)^(0:ℝ) ≤ (1:ℕ) ∧ R6Up x.H (1:ℕ) (0+2*r6ι) := by
    rw [Nat.cast_one,Real.rpow_zero]
    exact ⟨le_rfl,(r6_unit _).raise (by linarith [r6_ιpos])⟩
  by_cases h : x.X = 1 ∧ x.Y = 1
  · rw [retained,ite_eq_left h]
    by_cases ht : r6Log x.H x.N < 4399/10000
    · have he := hr.aux
      rw [r4Aux,← show r6Log x.H x.N = Real.log x.N / Real.log x.H from rfl,ite_eq_left ht,mem_singleton] at he
      rw [auxiliaryExp,ite_eq_right (fun ht' => ht.not_ge ht'.2.2),he]
      exact h1
    rw [auxiliaryExp,ite_eq_left ⟨h.1,h.2,le_of_not_gt ht⟩]
    have hv := r4_zero_aux_mem hr.aux
    rw [r4ZeroE,← show r6Log x.H x.N = Real.log x.N / Real.log x.H from rfl,ite_eq_right ht,r4E] at hv
    rw [show 4*r6η=4/1000000 by norm_num [r6η]]
    have hu := ((r6_exact x.H (4/1000000)).plus (r6_unit _) le_rfl (by norm_num)).of_le
      (Nat.cast_nonneg (α:=ℝ) ⌈(x.H:ℝ)^(4/1000000:ℝ)⌉₊)
      (Nat.ceil_lt_add_one (by positivity)).le
    have he := (r6_cst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hu
    exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr hv.1),
      (he.of_le (Nat.cast_nonneg _) (by exact_mod_cast hv.2)).raise (by linarith)⟩
  rw [retained,ite_eq_right h,auxiliaryExp,ite_eq_right (fun ht => h ⟨ht.1,ht.2.1⟩)]
  exact h1

theorem maxF_bound [R6Large x.H] (hr : Ready hybridShape j P k x) :
    R6Up x.H x.maxF (r6Log x.H x.N-r6Log x.H x.Q-x.auxiliaryExp) := by
  have hu := (r6_up hr.pos.N).over (r6_lower_mul (r6_log_eq hr.pos.Q).le (retained_bounds hr).1)
  unfold maxF
  refine (hu.of_le (Nat.cast_nonneg _) ?_).raise (by linarith)
  rw [← Nat.cast_mul]
  exact Nat.cast_div_le

theorem M_lower (hq : Quiet j P 1 k x.H) (hr : Ready hybridShape j P k x) :
    (x.H:ℝ)^(1-r6Log x.H x.N-r6ι) ≤ x.M := by
  let : R6Large x.H := hq.large
  obtain ⟨_,hp⟩ := hr.physical
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos (r6_pos (H:=x.H)) (r6Log x.H x.N+r6ι))
  rw [← Real.rpow_add r6_pos,show 1-r6Log x.H x.N-r6ι+(r6Log x.H x.N+r6ι)=1 by ring,
    Real.rpow_one,Real.rpow_add r6_pos,r6_log_eq hr.pos.N]
  refine hp.lower.trans ?_
  calc
    _ = (x.M:ℝ)*(x.N*(4*(Real.log x.H)^P)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 8)
        (pow_nonneg (Real.log_natCast_nonneg _) _)).trans hq.boost

theorem order_bound (hq : Quiet j P 1 k x.H) (hr : Ready hybridShape j P k x) :
    R6Up x.H x.order (orderExp (r6Log x.H x.N) (r6Log x.H x.Q)
      (r6Log x.H x.X) (r6Log x.H x.Y) (r6Log x.H x.Z)) := by
  let : R6Large x.H := hq.large
  have hR := ((r6_cst (H:=x.H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).times
    (r6_up hr.pos.X)).times ((r6_up hr.pos.Y).times (r6_up hr.pos.Z))
  have hR' := hR.of_le (Nat.cast_nonneg (α:=ℝ) x.R) (by exact_mod_cast hr.cover)
  have hq' := (r6_cst (H:=x.H) (by norm_num : (0:ℝ) ≤ 32) (by norm_num)).times (r6_up hr.pos.Q)
  have hv := (r6_exact x.H r6η).times
    ((((hq'.times (r6_unit x.H)).times hR').times hR').over (M_lower hq hr))
  unfold orderExp order r6DispB r5LengthCap r6BoxU
  rw [Nat.cast_one]
  refine (hv.plus (r6_unit x.H) ?_ ?_).of_le (Nat.cast_nonneg _) (Nat.ceil_lt_add_one hv.nn).le
  · exact le_trans (by linarith only [r6_ιpos]) (le_max_right _ _)
  · exact le_max_left _ _

end WangS7.Block
end

end

section

/-!
Conversion of a live convolution block to the spectral square frame.
The inequalities apply to the left endpoints of the dyadic intervals.
-/
noncomputable section
namespace WangS7.Block
open Finset Goldbach.Dyadic2k.HighModulus WangS3.Geo

variable {x : Block} {j P k : ℕ}

theorem frame_lower [R6Large x.H] (hr : Ready hybridShape j P k x) :
    499989/1000000 ≤ r6Log x.H x.Q + r6Log x.H x.X +
      r6Log x.H x.Y + r6Log x.H x.Z := by
  have hh := ((r6_cst (H:=x.H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).times
    (r6_up hr.pos.X)).times ((r6_up hr.pos.Y).times (r6_up hr.pos.Z))
  have hR := hh.of_le (Nat.cast_nonneg (α:=ℝ) x.R) (by exact_mod_cast hr.cover)
  have hv := (((r6_cst (H:=x.H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).times
    (r6_up hr.pos.Q)).times (r6_unit x.H)).times hR
  have hl := hr.scale.lower
  rw [Nat.cast_one] at hl
  have ht := r6_exp_le (hl.le.trans hv.le)
  unfold r6ι at ht
  linarith only [ht]

theorem frame_span [R6Large x.H] (hr : Ready hybridShape j P k x) :
    r6Log x.H x.N + r6Log x.H x.X + r6Log x.H x.Y + r6Log x.H x.Z ≤
      58318/100000 := by
  have hR : R6Up x.H x.R (limit - r4X x.H x.N) := ⟨by positivity,hr.scale.rmax⟩
  have hu := (r6_cst (H:=x.H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times hR
  have hl := r6_lower_mul (r6_log_eq (H:=x.H) hr.pos.X).le
    (r6_lower_mul (r6_log_eq hr.pos.Y).le (r6_log_eq hr.pos.Z).le)
  have ht := r6_exp_le (hl.trans ((show (x.X:ℝ)*(x.Y*x.Z) ≤ 2*(x.R:ℝ) by
    exact_mod_cast hr.lead).trans hu.le))
  unfold limit r4X hbSplit r6ι at ht
  unfold r6Log
  split at ht <;> unfold r6Log at ht <;> linarith only [ht]

set_option maxHeartbeats 1500000 in
theorem frame_ratios [R6Large x.H] (hr : Ready hybridShape j P k x) :
    Ratios (r6Log x.H x.N) (r6Log x.H x.Q) (r6Log x.H x.X)
      (r6Log x.H x.Y) (r6Log x.H x.Z) x.auxiliaryExp := by
  obtain ⟨_,hp⟩ := hr.physical
  obtain ⟨α,hw,q,hα,hq,_⟩ := hr.plan
  obtain ⟨⟨v,p⟩,hv⟩ := hr.active
  obtain ⟨hv,hp'⟩ := (dom_iff.mp (mem_filter.mp hv).1).1
  obtain ⟨⟨_,_,_,hvu,_⟩,_⟩ := left_iff.mp hv
  obtain ⟨a,b,ha,hb,_⟩ := pair_nonzero (a:=x.W) (b:=x.T) (slice_info hvu).2.2.2
  have hc : x.U p.1 ≠ 0 := (slice_info (right_iff.mp hp').1.1).2.2.2
  have hh : hybridShape x.H (r6Log x.H x.N) α x.W x.T x.U := hw.shape_ok
  have h := hh q a b p.1 hα ha hb hc
  
  obtain ⟨hmain,hcost,htop⟩ := h
  have mono {A a : ℕ} (hA : 0 < A) (ha : A ≤ a) : r6Log x.H A ≤ r6Log x.H a :=
    r6_exp_le (H:=x.H) (by rw [r6_log_eq hA,r6_log_eq (hA.trans_le ha)];exact_mod_cast ha)
  have hQ := mono hr.pos.Q hq
  have hx := mono hr.pos.X (x.boxW _ ha).1
  have hy := mono hr.pos.Y (x.boxT _ hb).1
  have hz := mono hr.pos.Z (x.boxU _ hc).1
  have hN : 333/1000 ≤ r6Log x.H x.N ∧ r6Log x.H x.N ≤ 1/2 := hp.exponent
  refine ⟨hN.1,hN.2,?_,r6_log_nn hr.pos.X,r6_log_nn hr.pos.Y,r6_log_nn hr.pos.Z,?_,
    frame_lower hr,by linarith only [htop,hQ,hx,hy,hz],frame_span hr,?_,?_⟩
  · have hi := r6_exp_le ((r6_log_eq hr.pos.Q).le.trans hr.scale.qmax)
    unfold r4X hbSplit at hi
    unfold r6Log
    split at hi <;> unfold r6Log at hi <;> linarith only [hi]
  · unfold auxiliaryExp
    split <;> simp
  · rcases hmain with h|⟨rfl,rfl⟩
    · exact Or.inl (by linarith only [h,hx,hy])
    have hX : x.X = 1 := Nat.le_antisymm (x.boxW _ ha).1 hr.pos.X
    have hY : x.Y = 1 := Nat.le_antisymm (x.boxT _ hb).1 hr.pos.Y
    have hu : r6Log x.H x.X = 0 := by simp [hX,r6Log]
    have hv : r6Log x.H x.Y = 0 := by simp [hY,r6Log]
    by_cases ht : 4399/10000 ≤ r6Log x.H x.N
    · have hi := r6_exp_le ((r6_log_eq hr.pos.Q).le.trans hr.scale.qmax)
      rw [r4X,hbSplit,← show r6Log x.H x.N = Real.log x.N / Real.log x.H from rfl,ite_eq_right (not_lt.mpr ht)] at hi
      exact Or.inr ⟨hu,hv,ite_eq_left ⟨hX,hY,ht⟩,hi⟩
    exact Or.inl (by linarith only [hu,hv,ht])
  · rcases hcost with h|⟨h₁,h₂⟩
    · exact Or.inl (by linarith only [h,hy,hz])
    exact Or.inr ⟨by linarith only [h₁,hy,hz],by linarith only [h₂,hQ,hx,hy,hz]⟩

theorem frame (hq : Quiet j P 1 k x.H) (hr : Ready hybridShape j P k x) :
    ∃ n c r t a f b : ℝ, Frame x.H x.bigN x.bigC x.Z (x.Y*x.Z) x.retained x.maxF x.order
      n c r t a f b := by
  let : R6Large x.H := hq.large
  have hE := retained_bounds hr
  refine ⟨_,_,_,_,_,_,_,(frame_ratios hr).room,?_,?_,r6_log_eq hr.pos.Z,?_,
    hE.1,hE.2,maxF_bound hr,order_bound hq hr⟩
  · rw [Real.rpow_add r6_pos,Real.rpow_add r6_pos,r6_log_eq hr.pos.N,r6_log_eq hr.pos.X,
      r6_log_eq hr.pos.Y,bigN,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  · rw [Real.rpow_add r6_pos,r6_log_eq hr.pos.N,r6_log_eq hr.pos.X,bigC,Nat.cast_mul]
  · rw [Real.rpow_add r6_pos,r6_log_eq hr.pos.Y,r6_log_eq hr.pos.Z,Nat.cast_mul]

end WangS7.Block
end

end

section

/-! Return the bound to the original variables, including the auxiliary modulus. -/
noncomputable section
namespace WangS7.Block
open Finset Goldbach.Dyadic2k.HighModulus WangS3.Geo

variable {x : Block} {j P k : ℕ}

theorem spec_rows (x : Block) : Rows x.L x.Z (x.Y*x.Z) x.retained x.right := by
  constructor
  · intro p hp
    obtain ⟨⟨hr,ht⟩,_⟩ := right_iff.mp hp
    have ha := rs_box hr
    have hb := ts_box ht
    exact ⟨mem_Icc.mpr ⟨ha.1,ha.2.le⟩,mem_Icc.mpr ⟨hb.1,hb.2.le⟩⟩
  · intro p hp
    obtain ⟨⟨hr,ht⟩,he₁,he₂,hc⟩ := right_iff.mp hp
    have ha := slice_info hr
    have hb := slice_info ht
    have hd : x.retained ∣ x.e := ⟨x.omitted, (retained_mul x).symm⟩
    exact ⟨ha.2.1,hb.2.1,he₁.coprime_dvd_right hd,he₂.coprime_dvd_right hd,
      ha.2.2.1,hb.2.2.1,hc⟩

theorem frame_square (hq : Quiet j P 1 k x.H) (hr : Ready hybridShape j P k x)
    (hc : Claim x.H) (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ i ∈ r3SignedFrequencies x.order, ∀ p ∈ x.right, ‖ξ i p‖ ≤ 1) :
    physical x.L x.bigN x.bigC x.retained x.maxF x.order x.right ξ ≤
      (x.bigN:ℝ)*x.bigC*(x.Z:ℝ)^2*((x.Y*x.Z:ℕ):ℝ)^2*x.retained /
        (x.H:ℝ)^(21/2*r6η) := by
  let : R6Large x.H := hq.large
  obtain ⟨n,c,r,t,a,f,b,h⟩ := frame hq hr
  obtain ⟨he,he'⟩ := retained_spec hq hr
  refine (hc hr.lo hr.hi he he' h (spec_rows x) ξ hξ).trans ?_
  rw [price,WangS3.Geo.saving,show n+c+2*r+2*t-(21/2*r6η-a) =
    n+c+(r+r)+(t+t)+a-21/2*r6η by ring]
  rw [Real.rpow_sub r6_pos,Real.rpow_add r6_pos,Real.rpow_add r6_pos,
    Real.rpow_add r6_pos,Real.rpow_add r6_pos,Real.rpow_add r6_pos,Real.rpow_add r6_pos,
    h.hn,h.hc,h.hr,h.ht,← sq,← sq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.el (by positivity)) (by positivity)

end WangS7.Block
end

end

section

/-!
The completed square test and its uniform progression consequence.
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

theorem hybrid_square_of_input (hg : WeakChenS1.Geo.wide_CompleteInput) :
    SquareTest hybridShape := by
  intro j P
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  obtain ⟨i,hi⟩ := r6_rapid 9 (by unfold r6η; norm_num : 0 < r6η)
  obtain ⟨m,hm⟩ := r6_rapid 2 (by unfold r6η; norm_num : 0 < r6η)
  filter_upwards [Block.quiet_eventual j P 1,ht.eventually hi,ht.eventually hm,
    ht.eventually hg,ht.eventually_ge_atTop 64] with k hq ht' hm' hg' hH
  intro x hr
  rw [← hr.large] at hq ht' hm' hg' hH
  let : R6Large x.H := hq.large
  have hc : WangS3.Geo.Claim x.H := WangS3.Geo.claim hr.large hq.slow hH hg' hm'
  refine Block.conclusion hq hr ht' ?_
  exact fun ξ hξ => Block.frame_square hq hr hc ξ fun u _ => hξ u

theorem hybrid_of_single (h : WeakChenS1.Geo.wide_SingleInput) :
    SquareTest hybridShape :=
  hybrid_square_of_input (WeakChenS1.Geo.wide_complete_of_single h)

end WangS7
end

end

section

/-!
Distribution at level 0.58250 on the hybrid factor regions,
including the reduced level estimates for the stopped branches.
The spectral estimate uses WeakChenLi2026S1SieveLower,
Goldbach-Proofs contributors (Apache-2.0).
-/
noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

theorem hybrid_square : SquareTest hybridShape :=
  hybrid_of_single WeakChenS1.Geo.wide_single_input

theorem hybrid_uniform (hgrh : DirichletGRH) (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, UniformAt (FourChoice hybridShape) J k :=
  uniform_of_square hgrh hybrid_square hybrid_stable J

theorem hybrid_lower (hgrh : DirichletGRH) (J : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, LowerAt (FourChoice hybridShape) J k δ :=
  uniform_lower_of_square hgrh hybrid_square hybrid_stable J δ hδ

end WangS7
end

end
