import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.BrunPiece
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Envelope
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.DualScale

/-!
Control of the small-prime truncation error on the original cell.
The lattice and Selberg estimates are adapted from @zhengjieji,
seventh cyclotomic proof (108bb05fa). Apache License 2.0,
https://www.apache.org/licenses/LICENSE-2.0
-/

open Seven NumberField CMGold Filter Real Finset
open scoped Classical BigOperators
namespace Twenty
noncomputable section
namespace ConeSelection
open Twenty.WedgeGrid Twenty.BoxMoment

variable {A J : Finset (Ideal O)} {S : Finset (Finset (Ideal O))}
  {b : Finset (Ideal O) → ℝ} {m T h d l r n : ℕ} {z : O}
  {ε δ c C t : ℝ} {S₀ : Finset ℕ}

private lemma brun_envelope_mono (h : J ⊆ A) (x : O) :
    selEnvelope J (factors J x) ≤ selEnvelope A (factors A x) := by
  have hh : selEnvelope J (factors J x) = selEnvelope J (factors A x) :=
    prod_congr rfl fun P hP => by simp [selAtom,factors,hP,h hP]
  rw [hh]
  exact prod_le_prod_of_subset_of_one_le₀ h
    (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (abs_nonneg _))

theorem brun_error_sq (hp : ∀ P ∈ J, Prime P) (hdis : Disjoint J A)
    (hS : S ⊆ A.powerset) {L : ℝ} (hb : ∀ d ∈ S, |b d| ≤ L^16 * 8^d.card)
    (k : ℕ) (y x : O) :
    ‖dualMasked J A S b y x - dualPiece (J ∪ A) (brunSupport J k S)
      (brunCoeff J A b) y x‖^2 ≤
      (((2:ℝ)^k)⁻¹ * L^16)^2 * selEnvelope (J ∪ A) (factors (J ∪ A) (x+y))^20 := by
  let U := selEnvelope (J ∪ A) (factors (J ∪ A) (x+y))
  have hu : 0 ≤ U := zero_le_one.trans (selEnvelope_ge_one _ _)
  have h₁ := brunPiece_error hp hdis hS k b (x+y)
  have h₂ : |selPiece S b (A.filter fun P => x+y ∈ P)| ≤ L^16 * U^8 := by
    apply (selPiece_abs_envelope8 hS hb (by positivity) _).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (zero_le_one.trans (selEnvelope_ge_one A (factors A (x+y))))
      (brun_envelope_mono subset_union_right (x+y)) 8) (by positivity)
  have h₃ : selEnvelope J (J.filter fun P => x+y ∈ P)^2 ≤ U^2 :=
    pow_le_pow_left₀ (zero_le_one.trans (selEnvelope_ge_one J (factors J (x+y))))
      (brun_envelope_mono subset_union_left (x+y)) 2
  rw [Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (h₁.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left h₃ (by positivity)) h₂ (abs_nonneg _) (by positivity))) 2).trans_eq ?_
  change (((2:ℝ)^k)⁻¹ * U^2 * (L^16 * U^8))^2 = (((2:ℝ)^k)⁻¹ * L^16)^2 * U^20
  ring

theorem dualLift_sq (q : ConeSelection m z ε δ c C T h S₀) [Fintype (Γ n)]
    (hn : h + 2*d < n) (f : O → ℝ) :
    (∑ x, ‖q.dualLift n f x‖^2) =
      ∑ x ∈ q.cell.filter (· ∈ q.lattice), ‖f x‖^2 := by
  have hh (x : Γ n) : ‖q.dualLift n f x‖^2 = q.dualLift n f x * q.dualLift n f x := by
    rw [Real.norm_eq_abs,sq_abs,sq]
  simp_rw [hh]
  unfold dualLift
  conv_lhs => arg 2; ext x; lhs; unfold liftWeights
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_ite_eq,ite_eq_left (mem_univ _),Real.norm_eq_abs,sq_abs,sq]
  exact congrArg (f x * ·) (q.dualLift_val hn _ (mem_filter.mp hx).1 (mem_filter.mp hx).2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem brun_box :
    ∀ᶠ t : ℝ in atTop, 0 < inner t ∧ 0 < smooth t ∧
      ∀ {m z ε δ c C} (q : FiberShell m z ε δ c C t) (A : Finset (Ideal O)),
        (∀ P ∈ A, Prime P) → Disjoint A q.selFixed → q.BoxCRT A (inner t) (smooth t) draws := by
  let w : Margin := ⟨1/1000,by norm_num,le_rfl⟩
  filter_upwards [scaleT_log,w.shell_bound,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    (tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ)<0.0001))).eventually (eventually_ge_atTop (geoConst K))]
    with t ht hshell ht' hK
  obtain ⟨hd,hl,hgeo,hη⟩ := smooth_crt t ht' hK
  refine ⟨hd,hl,?_⟩
  intro m z ε δ c C q A hp hdis s hs
  obtain ⟨hs,hn⟩ := mem_filter.mp hs
  have hs' := mem_powerset.mp hs
  refine q.selCRT (fun P hP => hp P (hs' hP)) (hdis.mono_left hs') hd hl hgeo ?_
    (hη.trans (exp_le_one_iff.mpr (by linarith)))
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc]
  have h₁ : ((∏ P ∈ s, P.absNorm:ℕ):ℝ) ≤ exp (t^100) :=
    (Nat.cast_le.mpr hn).trans (Nat.floor_le (exp_pos _).le)
  have h₂ : exp (0.9*t^100) ≤ (baseBox t:ℝ) := slide_floor (by linarith) (by linarith)
  change shellBudget (scaleT t) ≤ exp (1/1000*t^100) at hshell
  refine lt_of_le_of_lt (mul_le_mul h₁ ((fixed_level q).trans hshell)
    (by positivity) (by positivity)) ?_
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le h₂ 8)
  rw [← exp_add,← exp_nat_mul,exp_lt_exp]
  push_cast
  linarith only [ht']

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem brun_numerical (A R : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ L : ℝ, 0 ≤ L → L ≤ t^101 →
      (((2:ℝ)^⌊t⌋₊)⁻¹ * L^16)^2 * L^A * t^R * t^101 * t^101 ≤ 1 := by
  let B := 101*(32+A) + R + 101 + 101
  filter_upwards [tails (B+1),eventually_ge_atTop (2:ℝ)] with t ht h L hL hL'
  have ht' : 1 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hh : ((2:ℝ)^⌊t⌋₊)⁻¹ ≤ 1/t^B := by
    have hh : 1/(2:ℝ)^⌊t⌋₊ ≤ 2/t^(B+1) := (le_add_of_nonneg_left (exp_pos _).le).trans ht
    rw [← one_div]
    refine hh.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ,one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hi : ((2:ℝ)^⌊t⌋₊)⁻¹ ≤ 1 :=
    hh.trans (div_le_self zero_le_one (one_le_pow₀ ht'))
  have hpow : (((2:ℝ)^⌊t⌋₊)⁻¹)^2 ≤ 1/t^B := by
    rw [sq]
    exact (mul_le_of_le_one_right (by positivity) hi).trans hh
  rw [mul_pow,← pow_mul,show (16:ℕ)*2=32 by decide,mul_assoc _ _ (L^A),← pow_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul hpow (pow_le_pow_left₀ hL hL' (32+A))
      (by positivity) (by positivity)) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  rw [← pow_mul,mul_assoc _ _ (t^R),← pow_add,mul_assoc _ _ (t^101),← pow_add,
    mul_assoc,← pow_add,one_div,inv_mul_cancel₀ (by positivity)]

set_option maxRecDepth 4096 in
private theorem brun_finish {p V K Y L t : ℝ} {B R : ℕ}
    (hV : 0 ≤ V) (_hK : 0 ≤ K) (hL : 0 ≤ L) (ht : 0 < t)
    (hmain : Y ≤ (((2:ℝ)^⌊t⌋₊)⁻¹ * L^16)^2 * (K * L^B))
    (hvol : K ≤ V * t^101) (hden : 1 ≤ p * t^101)
    (hn : (((2:ℝ)^⌊t⌋₊)⁻¹ * L^16)^2 * L^B * t^R * t^101 * t^101 ≤ 1) :
    Y * t^R ≤ p * V := by
  apply le_of_mul_le_mul_right _ (show 0 < t^101 by positivity)
  calc
    _ ≤ ((((2:ℝ)^⌊t⌋₊)⁻¹ * L^16)^2 * ((V * t^101) * L^B)) * t^R * t^101 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hmain.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hvol (by positivity)) (by positivity))
    _ = V * ((((2:ℝ)^⌊t⌋₊)⁻¹ * L^16)^2 * L^B * t^R * t^101 * t^101) := by ring
    _ ≤ V * (p * t^101) := mul_le_mul_of_nonneg_left (hn.trans hden) hV
    _ = p * V * t^101 := by ring

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem brun_cell_tail (m : ℕ) (hz : z ≠ 0) (hd : 0 < δ) (he : 0 < ε)
    (he' : ε ≤ 1/1000) (hc : 0 < c) (hC : 0 < C) (R : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t)
      (g : UnitGridChoice q) [Fintype (Γ g.n)] (j : Fin 4)
      {A J : Finset (Ideal O)} {S : Finset (Finset (Ideal O))} {b : Finset (Ideal O) → ℝ},
      (∀ P ∈ J ∪ A, Prime P) →
      (∀ P ∈ J ∪ A, (P.absNorm:ℝ) ≤ (scaleT t:ℝ)^10) →
      Disjoint (J ∪ A) q.selFixed → Disjoint J A →
      S ⊆ A.powerset → (∀ d ∈ S, |b d| ≤ (10*log (scaleT t:ℝ))^16 * 8^d.card) →
      (∑ x, ‖q.dualLift g.n (fun y =>
        dualMasked J A S b (shiftedPosition z q.b₀ j) y -
        dualPiece (J ∪ A) (brunSupport J ⌊t⌋₊ S) (brunCoeff J A b)
          (shiftedPosition z q.b₀ j) y) x‖^2) * t^R ≤ q.density * totalMass (q.F g.n) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp scaleT_atTop
  have hl := (tendsto_log_atTop.comp ht).const_mul_atTop (by norm_num : (0:ℝ)<10)
  filter_upwards [brun_numerical (fee 20) R,brun_box,grid_volume hd,density_floor m hz,
    scaleT_log,eventually_ge_atTop (10:ℝ),hl.eventually prime_reciprocal_le,
    hl.eventually (eventually_ge_atTop 2),((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht).eventually
      (eventually_ge_atTop ((C*8)^8))]
    with t hn hbox hvol hdens hs ht' hprime hL hsize q g inst j A J S b hp hN hdis hd' hS hb
  let L := 10 * log (scaleT t:ℝ)
  have h₀ : 0 < (scaleT t:ℝ) := Nat.cast_pos.mpr hs.1
  have ht₀ : 0 < t := by linarith
  change 2 ≤ L at hL
  have hL' : L ≤ t^101 := by
    rw [show 101 = 100+1 by rfl,pow_succ]
    exact (mul_le_mul_of_nonneg_left hs.2.2 (by norm_num : (0:ℝ) ≤ 10)).trans
      ((mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ t^100)).trans_eq (mul_comm _ _))
  have hr : (∑ P ∈ J ∪ A, 1/(P.absNorm:ℝ)) ≤ 2*log L := by
    refine hprime _ hp fun P hP => (hN P hP).trans_eq ?_
    change (scaleT t:ℝ)^10 = exp L
    unfold L
    rw [show (10:ℝ)=((10:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log h₀]
  have hq := q.cell_envelope hp (hbox.2.2 q _ hp hdis) hbox.1 hbox.2.1 20 j hL hr
    hs.1 hc hC hsize
  have hgrid : gridSide δ (scaleT t) + 2*0 < g.n := by
    rw [mul_zero,add_zero]
    exact Nat.cast_lt (α:=ℝ) |>.mp ((le_add_of_nonneg_right (by positivity)).trans_lt g.lo)
  have h₁ := q.selPrice_mass hs.1 he he' g.level g.size
    (hvol ((le_add_of_nonneg_right (by positivity)).trans g.lo.le)) ht₀ (hdens q)
  have h₂ := q.selPrice_pos (l:=smooth t) (r:=draws) hbox.1
  have hV := nonneg_of_mul_nonneg_left (h₂.le.trans h₁) (by positivity)
  rw [q.dualLift_sq hgrid]
  refine brun_finish hV h₂.le (by linarith : 0 ≤ L) ht₀ ?_ h₁ (hdens q) (hn L (by linarith) hL')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun x _ => brun_error_sq (fun P hP => hp P (mem_union_left _ hP))
    hd' hS hb _ _ _

end ConeSelection
end
end Twenty
