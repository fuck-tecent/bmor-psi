import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SourceBV
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SourceLimit
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.PriceStrips
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.DivisorLimit
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Normalization

/-! Correlations at a nonzero shift. The two admissible orientations share
the same scale, fixed modulus and survival probability. We remove repeated
factors on complete sums and use the boundary estimate only after the sieve. -/
open Finset Filter Topology Real
open scoped Classical
noncomputable section
namespace Disc35
open Transfer Pricing Sieve

namespace Correlation

variable {X b : ℕ} {B ε : ℝ} {z : R} {H : Idl} {r s : (O ⧸ H)ˣ}

/-- The opposite weight is W in the signed comparison and V in the
quadratic comparison. -/
def other (aux : Bool) (d : Signed.Data) := if aux then d.V else d.W

def divisor (aux : Bool) := if aux then Divisor.V else Divisor.W

def term (X : ℕ) (z : R) (k : Channel) (aux : Bool) (x : R) :=
  k.read (data_of_element X x) * other aux (data_of_element X (z-x))

def direct (X : ℕ) (z : R) (r : (O ⧸ H)ˣ) (k : Channel) (aux : Bool) :=
  ∑ x ∈ region X r, term X z k aux x

def reflected (X : ℕ) (z : R) (r : (O ⧸ H)ˣ) (k : Channel) (aux : Bool) :=
  ∑ x ∈ region X r, term X z k aux (z-x)

theorem read_abs (k : Channel) (d : Signed.Data) : |k.read d| ≤ dataSize d := by
  rw [abs_of_nonneg (k.nonneg _)]
  exact k.le_size _

theorem other_abs (aux : Bool) (d : Signed.Data) : |other aux d| ≤ dataSize d := by
  obtain ⟨_,_,_,h₁,_,h₂⟩ := dataSize_bounds (le_refl (dataSize d))
  cases aux
  · exact h₂
  exact h₁

theorem term_bound {C : ℝ} {x : R} (k : Channel) (aux : Bool)
    (hx : dataSize (data_of_element X x) ≤ C) (hy : dataSize (data_of_element X (z-x)) ≤ C) :
    |term X z k aux x| ≤ C*C := by
  rw [term,abs_mul]
  exact mul_le_mul ((read_abs k _).trans hx) ((other_abs aux _).trans hy)
    (abs_nonneg _) ((abs_nonneg _).trans ((read_abs k _).trans hx))

theorem reflect_error (hH : Fixed B H) (h : Admissible z b H r s)
    (he : 0 < ε) (k : Channel) (aux : Bool) :
    ∀ᶠ X : ℕ in atTop, |reflected X z r k aux - direct X z s k aux| ≤
      normalizer B H X * ε := by
  obtain ⟨C,hc,hc'⟩ := bounded_data
  have hc₀ := zero_lt_one.trans_le hc
  filter_upwards [hc' z,normalization_reflect hH z (C*C) (by positivity) he] with X hx hh
  have heq : region X r = (annulus X).filter fun x => red H (z-x) = ↑s :=
    filter_congr (fun x _ => (h.reflect x).symm)
  rw [reflected,heq]
  apply hh (term X z k aux) (fun x => red H x = ↑s)
  intro x h'
  obtain ⟨h₁,h₂⟩ := hx x h'
  exact ⟨term_bound k aux h₁ h₂,term_bound k aux h₂ (by rwa [sub_sub_cancel])⟩

theorem transfer_error (hH : Fixed B H) (z : R) (r : (O ⧸ H)ˣ)
    (he : 0 < ε) (k : Channel) (aux : Bool) :
    ∀ᶠ X : ℕ in atTop, |direct X z r k aux - response X (source X k r) z (divisor aux)| ≤
      normalizer B H X * ε := by
  obtain ⟨C,hc,hc'⟩ := bounded_data
  obtain ⟨D,hd,hd'⟩ := bounded_divisors
  have hc₀ := zero_lt_one.trans_le hc
  have hd₀ := zero_lt_one.trans_le hd
  filter_upwards [eventually_gt_atTop 1,hc' z,shifted_near z,
    normalization_repeats hH z (C*(C+D)) (by positivity) he] with X hx hc' hnear hrep
  let f := term X z k aux
  let g (x : R) := Tuple.ordered X k (prin x) * divisor aux X (prin (z-x))
  refine hrep (region X r) (filter_subset ..) f g ?_ ?_
  · intro x h'
    have hm := (mem_filter.mp h').1
    obtain ⟨h₁,h₂⟩ := hc' x hm
    have ho := Tuple.ordered_bounds hx hm k
    have ht : |Tuple.ordered X k (prin x)| ≤ C := by
      rw [abs_of_nonneg ho.1]
      exact ho.2.trans ((k.le_size _).trans h₁)
    have hu : |divisor aux X (prin (z-x))| ≤ D := by
      obtain ⟨h₃,h₄⟩ := hd' X hx _ (hnear x hm).2.2
      cases aux
      · exact h₃
      exact h₄
    refine ⟨(term_bound k aux h₁ h₂).trans (by gcongr; linarith),?_⟩
    unfold g
    rw [abs_mul]
    exact mul_le_mul ht (hu.trans (by linarith)) (abs_nonneg _) hc₀.le
  intro x h' hx₁ hx₂
  obtain ⟨hw,hv⟩ := distinct_divisor_identity hx hx₂
  unfold f g term
  rw [ordered_source_identity hx (mem_filter.mp h').1 hx₁]
  cases aux
  · exact congrArg (_ * ·) hw
  exact congrArg (_ * ·) hv

def cost (aux q : Bool) : ℕ → ℝ :=
  if aux then Divisor.priceV else fun X => Divisor.priceW X q

def limitPrice (aux q : Bool) := if aux then Model.auxPrice else Model.price q

def charge (aux : Bool) := if aux then chargeV else chargeW

theorem charge_nn (aux : Bool) : 0 ≤ charge aux := by
  cases aux
  · exact chargeW_nn
  exact chargeV_nn

theorem limit_cost (aux q : Bool) :
    Tendsto (cost aux q) atTop (𝓝 (limitPrice aux q)) := by
  unfold cost limitPrice
  by_cases ha : aux = true
  · rw [ite_eq_left ha,ite_eq_left ha]
    exact aux_price_limit
  rw [ite_eq_right ha,ite_eq_right ha]
  exact signed_price_limit q

theorem sift_error (hb : Base B) (hH : Fixed B H) (h : Admissible z b H r s)
    (he : 0 < ε) (k : Channel) (aux q : Bool) (hq : aux = true → q = true) :
    ∀ᶠ X : ℕ in atTop, dir q * (response X (source X k r) z (divisor aux) -
        mean X k H * survival B X * cost aux q X) ≤ normalizer B H X * ε := by
  filter_upwards [eventually_gt_atTop 1,logScale_top.eventually (eventually_ge_atTop (B/3)),
    source_bv hH h k,normalizer_bv hH (charge aux) he] with X hx hX hv hz
  have hc := residual_cost hb hx (by unfold cutoff; linarith only [hX])
    (source_clean hH h X k) (mean_nn X k H)
  apply le_trans _ ((mul_le_mul_of_nonneg_left hv (charge_nn aux)).trans hz)
  cases aux
  · exact hc.1 q
  rw [hq rfl,show dir true = 1 from rfl,one_mul]
  exact hc.2

theorem scaled_limit (hH : Fixed B H) (he : 0 < ε)
    {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    ∀ᶠ X : ℕ in atTop, |normalizer B H X * f X - normalizer B H X * c| ≤
      normalizer B H X * ε := by
  filter_upwards [eventually_gt_atTop 1,Metric.tendsto_nhds.mp hf ε he] with X hx h
  rw [Real.dist_eq] at h
  rw [← mul_sub,abs_mul,abs_of_pos (normalizer_pos hH hx)]
  exact mul_le_mul_of_nonneg_left h.le (normalizer_pos hH hx).le

theorem main_error (hH : Fixed B H) (he : 0 < ε) (k : Channel) (aux q : Bool) :
    ∀ᶠ X : ℕ in atTop, |mean X k H * survival B X * cost aux q X -
      normalizer B H X * (limitPrice aux q * sourceMass k)| ≤ normalizer B H X * ε := by
  filter_upwards [eventually_gt_atTop 1,
    scaled_limit hH he ((limit_cost aux q).mul (source_mass_limit k))] with X hx h
  rw [mean,mul_comm (Tuple.raw X k * density H * survival B X) (cost aux q X),
    ← normalizer_cancels hH hx,mul_left_comm]
  exact h

theorem combine_errors {x y v m Z : ℝ} {q : Bool}
    (hx : |x-y| ≤ Z*(ε/3)) (hy : dir q * (y-v) ≤ Z*(ε/3))
    (hv : |v-m| ≤ Z*(ε/3)) : dir q * (x-m) ≤ Z*ε := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  cases q <;> norm_num [dir] at hy ⊢ <;> linarith only [h₁,h₂,h₃,h₄,hy]

/-- One orientation, with the same normalizer for either unit residue.
A true direction gives an upper bound. The auxiliary channel only uses
this direction. -/
theorem oriented (hb : Base B) (hH : Fixed B H) (h : Admissible z b H r s)
    (he : 0 < ε) (k : Channel) (aux q : Bool) (hq : aux = true → q = true) :
    ∀ᶠ X : ℕ in atTop, dir q * (direct X z r k aux -
      normalizer B H X * (limitPrice aux q * sourceMass k)) ≤ normalizer B H X * ε := by
  have hp : 0 < ε/3 := by positivity
  filter_upwards [transfer_error hH z r hp k aux,sift_error hb hH h hp k aux q hq,
    main_error hH hp k aux q] with X h₁ h₂ h₃
  exact combine_errors h₁ h₂ h₃

theorem lower_ineq {Z x L F : ℝ} (hZ : 0 < Z) (he : 0 < ε)
    (h : dir false * (x - Z * (L*F)) ≤ Z * (ε/3)) :
    Z * (L*F - ε) ≤ x := by
  norm_num [dir] at h
  linarith only [h,mul_pos hZ he]

theorem upper_ineq {Z p n p' U P N M : ℝ} (hm : P + N = M)
    (hp : dir true * (p - Z * (U*P)) ≤ Z * (ε/3))
    (hn : dir true * (n - Z * (U*N)) ≤ Z * (ε/3))
    (hr : |p'-p| ≤ Z * (ε/3)) : p' + n ≤ Z * (U*M + ε) := by
  rw [← hm]
  norm_num [dir] at hp hn
  linarith only [hp,hn,(abs_le.mp hr).2]

theorem aux_ineq {Z j k k' D J : ℝ} (hZ : 0 < Z) (he : 0 < ε)
    (hj : dir true * (j - Z * (D*J)) ≤ Z * (ε/3))
    (hk : dir true * (k - Z * (D*J)) ≤ Z * (ε/3))
    (hr : |k'-k| ≤ Z * (ε/3)) : (j + k') / 2 ≤ Z * (D*J + ε) := by
  norm_num [dir] at hj hk
  linarith only [hj,hk,(abs_le.mp hr).2,mul_pos hZ he]

theorem upper_sum (X : ℕ) (z : R) (r : (O ⧸ H)ˣ) :
    (∑ x ∈ region X r, ((data_of_element X x).W * (data_of_element X (z-x)).P +
      (data_of_element X x).N * (data_of_element X (z-x)).W)) =
      reflected X z r .P false + direct X z r .N false := by
  rw [sum_add_distrib]
  refine congrArg₂ (·+·) (sum_congr rfl fun x _ => ?_) rfl
  rw [term,sub_sub_cancel]
  exact mul_comm _ _

theorem aux_sum (X : ℕ) (z : R) (r : (O ⧸ H)ˣ) :
    (∑ x ∈ region X r, ((data_of_element X x).J * (data_of_element X (z-x)).V +
      (data_of_element X x).V * (data_of_element X (z-x)).J)/2) =
      (direct X z r .J true + reflected X z r .J true)/2 := by
  rw [← sum_div,sum_add_distrib]
  refine congrArg (· / (2:ℝ)) (congrArg₂ (·+·) rfl (sum_congr rfl fun x _ => ?_))
  rw [term,sub_sub_cancel]
  exact mul_comm _ _

/-- Three comparisons on one finite set. The second and third use both
orientations of the shift. -/
def Estimates (X : ℕ) (z : R) (t : Finset R) (Z ε : ℝ) : Prop :=
  0 < Z ∧
  Z * (Model.price false * Model.goodMass - ε) ≤
    ∑ x ∈ t, (data_of_element X x).F * (data_of_element X (z-x)).W ∧
  (∑ x ∈ t, ((data_of_element X x).W * (data_of_element X (z-x)).P +
    (data_of_element X x).N * (data_of_element X (z-x)).W)) ≤
      Z * (Model.price true * Model.badMass + ε) ∧
  (∑ x ∈ t, ((data_of_element X x).J * (data_of_element X (z-x)).V +
    (data_of_element X x).V * (data_of_element X (z-x)).J)/2) ≤
      Z * (Model.auxPrice * Model.squareMass + ε)

/-- Only the reflected P and J sums require an annular boundary estimate.
The error in the P and N comparison is split three ways between both
oriented estimates and the boundary. -/
theorem eventual (hb : Base B) (hH : Fixed B H) (h : Admissible z b H r s)
    (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Estimates X z (region X r) (normalizer B H X) ε := by
  have hp : 0 < ε/3 := by positivity
  filter_upwards [eventually_gt_atTop 1,oriented hb hH h hp .F false false (by simp),
    oriented hb hH h.swap hp .P false true (by simp),oriented hb hH h hp .N false true (by simp),
    oriented hb hH h hp .J true true (by simp),oriented hb hH h.swap hp .J true true (by simp),
    reflect_error hH h hp .P false,reflect_error hH h hp .J true] with X hx hF hP hN hJ hJ' hrP hrJ
  have hZ := normalizer_pos hH hx
  simp only [limitPrice,Bool.false_eq_true,↓reduceIte,sourceMass_F,sourceMass_J] at hF hP hN hJ hJ'
  refine ⟨hZ,lower_ineq hZ he hF,?_,?_⟩
  · rw [upper_sum]
    exact upper_ineq source_mass_add hP hN hrP
  rw [aux_sum]
  exact aux_ineq hZ he hJ hJ' hrJ

end Correlation

/-- At any nonzero shift, all three estimates hold simultaneously at the
tolerance required for the signed comparison. -/
theorem correlation_bounds {z : R} (hz : z ≠ 0) :
    ∃ (X : ℕ) (t : Finset R) (Z : ℝ), 0 < Z ∧
    Z * (Model.price false * Model.goodMass - 1/400) ≤
      ∑ x ∈ t, (data_of_element X x).F * (data_of_element X (z-x)).W ∧
    (∑ x ∈ t, ((data_of_element X x).W * (data_of_element X (z-x)).P +
      (data_of_element X x).N * (data_of_element X (z-x)).W)) ≤
        Z * (Model.price true * Model.badMass + 1/400) ∧
    (∑ x ∈ t, ((data_of_element X x).J * (data_of_element X (z-x)).V +
      (data_of_element X x).V * (data_of_element X (z-x)).J)/2) ≤
        Z * (Model.auxPrice * Model.squareMass + 1/400) := by
  obtain ⟨b,H,r,s,hb,hH,h⟩ := choose_base hz
  obtain ⟨X,hX⟩ := (Correlation.eventual hb hH h (by norm_num : (0:ℝ) < 1/400)).exists
  exact ⟨X,region X r,normalizer (log b) H X,hX⟩

end Disc35
end
