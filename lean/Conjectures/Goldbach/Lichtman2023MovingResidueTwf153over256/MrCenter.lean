import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPartDefs
import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCenterOne

/-!
Smooth Gram expansion and the zero frequency on an arbitrary set of positive moduli.
Adapted from Goldbach-Proofs, Apache-2.0, revision
64cc7901a8629e7d3865e45143b165b6924d9e6c:
PortWangSieveSbbSameBandPairLowerPremise.MoveFinal (MoveExpansion, MoveFinal),
Dyadic2kLitHighModulusGhClosure.Part012 and Part017,
PortWangSieveS1BaseCountLowerPremise.MotionEstimates.
Original dispersion estimates by logtrusoul.
The coefficients of the right sum can vary with the outer modulus.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open FIGold (RightUnits)
open JointTenth.Variance (Scale Budget)
open BB.Move (gram meanTerm goodJJ badJJ mixedTerm ppErr moveSmoothBlock mass mass_nonneg)
open scoped Classical
namespace MR
namespace Center

private theorem expand_block (H J M N R b d e : ℕ) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hc : (b*d).Coprime e) (α : ℕ → ℝ) (ell : Right)
    (hl : Nat.Coprime J (b*d)) (hright : RightUnits J ell) :
    let F := r5Pairs H N R b d e α ell
    moveSmoothBlock H J M N R b d e α ell - mass * M *
      ((r4ZeroPair (b*d) e (Ioc N (2*N)) (r4ZeroU H R ell (fun n => (α n:ℂ)) b d e)).re /
        ((b:ℝ)*d)) =
    (F (goodJJ J M (b*d))).re + (F (badJJ J M (b*d))).re +
      2 * (F (fun x _ => mixedTerm J M (b*d) x)).re +
      (F (fun _ _ => (ppErr M (b*d):ℂ))).re := by
  let F := r5Pairs H N R b d e α ell
  let G := mixedTerm J M (b*d)
  have hEq : F (gram J M (b*d)) - F (meanTerm M (b*d)) =
      F (goodJJ J M (b*d)) + F (badJJ J M (b*d)) +
      F (fun x _ => G x) + star (F (fun x _ => G x)) +
      F (fun _ _ => (ppErr M (b*d):ℂ)) := by
    dsimp only [F,G]
    rw [r5_pairs_sub,← r5_pairs_adj]
    simp only [BB.Move.identity (Nat.mul_pos hb hd),r5_pairs_add]
  unfold F at hEq
  rw [← BB.Move.move_gram H J M N R b d e he α ell hl hright,
    ← BB.Move.mean_pair H M N R b d e hc] at hEq
  have ha := congrArg Complex.re hEq
  rw [← Complex.ofReal_natCast M,← Complex.ofReal_natCast b,← Complex.ofReal_natCast d,
    ← Complex.ofReal_mul,← Complex.ofReal_mul] at ha
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.add_re,Complex.star_def,
    Complex.conj_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofReal_re] at ha
  dsimp only [G] at ha
  dsimp only [F,G]
  linarith only [ha]

def zero (H N R : ℕ) (α : ℕ → ℝ) (S : Finset ℕ) (w : Rows) : ℝ :=
  ∑ b ∈ S, (r4ZeroPair b 1 (Ioc N (2*N))
    (r4ZeroU H R (w b) (fun n => (α n:ℂ)) b 1 1)).re / (b:ℝ)

theorem expansion {H N Q R : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}
    (hQ : 0 < Q) (hw : Family H Q R x S w) (M : ℕ) (α : ℕ → ℝ) :
    smoothCost H M N R x α S w - mass * M * zero H N R α S w =
      part H N R α S w (goodJJ x.J M) +
      (part H N R α S w (badSK x.J M) - part H N R α S w (badZK x.J M)) +
      2 * part H N R α S w (mixK x.J M) + part H N R α S w (ppK x.J M) := by
  simp only [smoothCost,zero,part,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun b hb => ?_
  have hbp := hQ.trans_le (mem_Ico.mp (hw.band b hb)).1
  have ha := expand_block H x.J M N R b 1 1 hbp Nat.one_pos Nat.one_pos
    (Nat.coprime_one_right _) α (w b) (by simpa using hw.unit b hb) (hw.right b hb)
  have he : badJJ x.J M b = fun y z => badSK x.J M b y z - badZK x.J M b y z := by
    funext y z
    unfold badJJ BB.Move.jj badSK badZK
    split <;> simp
  simp only [Nat.cast_one,mul_one,he,← r5_pairs_sub,Complex.sub_re] at ha
  exact ha

private theorem bdh {H N Q R p : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}
    {α : ℕ → ℝ} (hs : Scale H N Q 1 R) (hw : Family H Q R x S w)
    (hα : Budget 1 p H N α) {r : ℕ} (hr : r ∈ r4Rs H R) :
    (∑ b ∈ S, hbClassVar b (Ioc N (2*N)) (hbMasked r (fun n => (α n:ℂ)))) ≤
      (N:ℝ)^2/(Real.log H)^r4ZeroBudget 1 p := by
  have hband (b : ℕ) (hb : b ∈ S) : Q ≤ b ∧ b ≤ 8*Q := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hw.band b hb)
    exact ⟨hl,by omega⟩
  have hwidth : (Q:ℝ)*(H:ℝ)^(1/1000000:ℝ) ≤ N := by
    simpa only [r4ZeroE,ite_eq_left hs.smallE,mul_one] using hs.width
  obtain ⟨hp,_,hu⟩ := r4_zero_r_range hr
  refine le_trans ?_ (hα Q r hs.qpos hwidth hp (hu.trans hs.cap) S hband)
  refine sum_le_sum fun b hb => le_mul_of_one_le_left (r4_hb_variance_nonneg _ _ _) ?_
  have hbp := hs.qpos.trans_le (hband b hb).1
  have hcard : 1 ≤ b.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hbp.ne'⟩
  exact one_le_pow₀ (by exact_mod_cast hcard)

private theorem unweighted {H N Q R p : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}
    {α : ℕ → ℝ} (hs : Scale H N Q 1 R) (hw : Family H Q R x S w)
    (hα : Budget 1 p H N α) :
    (∑ b ∈ S, hbClassVar b (Ioc N (2*N))
      (r4ZeroU H R (w b) (fun n => (α n:ℂ)) b 1 1)) ≤
      4*(1+Real.log H)^r4ZeroLoss 1 * ((N:ℝ)^2/(Real.log H)^r4ZeroBudget 1 p) := by
  let V := r4Rs H R
  let C := 2*(1+Real.log H)^r4ZeroLoss 1/R
  let a := fun n => (α n:ℂ)
  let f (r b : ℕ) := hbClassVar b (Ioc N (2*N)) (hbMasked r a)
  let Z := (N:ℝ)^2/(Real.log H)^r4ZeroBudget 1 p
  have hL := Real.log_natCast_nonneg H
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hR := hs.rpos
  have hd := center_one ((Nat.mul_pos (by decide : 0 < 2) hR).trans_le hs.cap)
  have h₁ (b : ℕ) (hb : b ∈ S) :
      hbClassVar b (Ioc N (2*N)) (r4ZeroU H R (w b) a b 1 1) ≤
      C * ∑ r ∈ V, f r b := by
    have h₀ : 0 < b*1*1 := by
      simpa only [mul_one] using hs.qpos.trans_le (mem_Ico.mp (hw.band b hb)).1
    have hc := r4_zero_cauchy (H := H) (R := R) h₀ (Ioc N (2*N)) (w b) a
    simp only [mul_one] at hc
    refine hc.trans (mul_le_mul_of_nonneg_right ?_
      (sum_nonneg fun _ _ => r4_hb_variance_nonneg _ _ _))
    simpa [C] using r4_lambda_mass (hw.lambda hb) hR hs.cap hd
  have h₂ (r : ℕ) (hr : r ∈ V) : (∑ b ∈ S, f r b) ≤ Z := bdh hs hw hα hr
  have hc : (V.card:ℝ) ≤ 2*(R:ℝ) := by
    have hk := card_le_card (r4_zero_r_sub H R)
    rw [Nat.card_Ioc,Nat.sub_zero] at hk
    exact_mod_cast hk
  refine (sum_le_sum h₁).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h₂) hC).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hZ) hC).trans_eq ?_
  change 2*(1+Real.log H)^r4ZeroLoss 1/R*(2*R*Z) = 4*(1+Real.log H)^r4ZeroLoss 1*Z
  field_simp
  ring

theorem zero_le {H N Q R p : ℕ} {x : Shell} {S : Finset ℕ} {w : Rows}
    {α : ℕ → ℝ} (hL : 2 ≤ Real.log H) (hs : Scale H N Q 1 R)
    (hw : Family H Q R x S w) (hα : Budget 1 p H N α) :
    zero H N R α S w ≤ (N:ℝ)^2 / ((Q:ℝ)*(Real.log H)^p) := by
  have hQ := hs.qpos
  have hp : 0 < Real.log H := by linarith
  refine le_trans ?_ ((div_le_div_of_nonneg_right (unweighted hs hw hα)
    (Nat.cast_nonneg (α := ℝ) Q)).trans ?_)
  · unfold zero
    rw [sum_div]
    refine sum_le_sum fun b hb => ?_
    have hqb := (mem_Ico.mp (hw.band b hb)).1
    have hbp := hQ.trans_le hqb
    have hc := r4_zero_pair_le hbp Nat.one_pos (Nat.coprime_one_right _) (Ioc N (2*N))
      (r4ZeroU H R (w b) (fun n => (α n:ℂ)) b 1 1)
    rw [mul_one] at hc
    refine (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (r4_hb_variance_nonneg _ _ _)
      (by positivity) (by exact_mod_cast hqb)
  · have hL₂ : 1+Real.log H ≤ (Real.log H)^2 := by nlinarith
    have h₁ : 4*(1+Real.log H)^r4ZeroLoss 1 ≤ (Real.log H)^(3+2*r4ZeroLoss 1) := by
      rw [pow_add,pow_mul (Real.log H)]
      exact mul_le_mul (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 3])
        (pow_le_pow_left₀ (by positivity) hL₂ _) (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity)).trans_eq ?_
    rw [r4ZeroBudget, Nat.add_assoc p 3, pow_add (Real.log H) p]
    field_simp

end Center

theorem smooth_of_parts {ε : ℝ} (hg : GoodBound ε) (hs : PartBound ε badSK)
    (hz : PartBound ε badZK) (hm : PartBound ε mixK) (hp : PartBound ε ppK) : SmoothBound ε := by
  intro p
  refine ⟨p+1, ?_⟩
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hg (p+1), hs (p+1), hz (p+1), hm (p+1), hp (p+1),
    hlog.eventually_ge_atTop (mass+6)] with k h₁ h₂ h₃ h₄ h₅ hl
  dsimp only
  intro x hx M N B α hr hα Q R A K hq S w hw hsel
  have hL : mass + 6 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have hL₂ : 2 ≤ Real.log ((2^k:ℕ):ℝ) := by linarith only [mass_nonneg,hL]
  have h₀ := Center.zero_le hL₂ hq.scale hw hα
  have hzero : mass * M * Center.zero (2^k) N R α S w ≤
      mass * r4V0 (2^k) M N Q 1 (p+1) := by
    refine (mul_le_mul_of_nonneg_left h₀ (mul_nonneg mass_nonneg (Nat.cast_nonneg _))).trans_eq ?_
    unfold r4V0
    rw [Nat.cast_one,mul_one]
    ring
  have he := Center.expansion (N := N) hq.scale.qpos hw M α
  have hg' := h₁ x hx M N B α hr Q R A K hq S w hw hsel
  have hs' := (abs_le.mp (h₂ x hx M N B α hr Q R A K hq S w hw)).2
  have hz' := (abs_le.mp (h₃ x hx M N B α hr Q R A K hq S w hw)).1
  have hm' := (abs_le.mp (h₄ x hx M N B α hr Q R A K hq S w hw)).2
  have hp' := (abs_le.mp (h₅ x hx M N B α hr Q R A K hq S w hw)).2
  have hpay := r5_pay M N Q 1 p hL (by linarith only [hL₂])
  linarith only [he,hzero,hg',hs',hz',hm',hp',hpay]

end MR
end
