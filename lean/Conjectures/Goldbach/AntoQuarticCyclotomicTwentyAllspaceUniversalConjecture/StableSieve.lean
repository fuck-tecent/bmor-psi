import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part031
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Base

/- Adapted from @zhengjieji, Part017 and Part028 (108bb05fa).
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Degree-one bands in the field of conductor 20. -/

open NumberField CMGold
open scoped Classical
open Seven (oneDegreePrimes mem_oneDegreePrimes oneDegreeBand mem_oneDegreeBand
  mertens_oneDegree mertens_oneDegreeBand prime_of_prime_norm weighted_nohit)

namespace Twenty
noncomputable section
def primeDensity (A : Finset (Ideal O)) : ℝ :=
  ∏ P ∈ A, (1-1/(Ideal.absNorm P:ℝ))

lemma primeDensity_pos {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    0 < primeDensity A := by
  apply Finset.prod_pos
  intro P h
  have h₂ : (1:ℝ) < Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime (hp P h)
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ) < Ideal.absNorm P)).mpr (by linarith))
end
end Twenty
-- SelbergFourth
section
/-!
# Uniform upper sieve and fourth moments of the actual unit averages

On a logarithmic half-band the forbidden mass is bounded, independently
of the frozen level. Spend one more multiple of the truncation depth on
each successive lower band. This keeps the total log modulus bounded by
a fixed multiple of the largest log norm.
-/

open Finset NumberField CMGold Filter
open scoped Classical BigOperators
namespace Twenty
noncomputable section

namespace Fourth

structure Budget (a : ℕ) (R₀ : ℝ) : Prop where
  pos : 0 < a
  large : 2 ≤ R₀
  band : ∀ R : ℝ, R₀ < R → ∀ s ⊆ oneDegreeBand K (R/2) R,
    2 * Real.exp (24 * ∑ P ∈ s,1/(Ideal.absNorm P:ℝ)) ≤ (2:ℝ)^a

theorem exists_budget : ∃ a R₀, Budget a R₀ := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  obtain ⟨a,ha,ha'⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop (2 * Real.exp (24*(Real.log 2 + C)))))).exists
  refine ⟨a,max 2 (2*r),ha,le_max_left _ _,?_⟩
  intro R hR s hs
  have h₁ : 0 < R := lt_trans zero_lt_two ((le_max_left _ _).trans_lt hR)
  have h₂ : r ≤ R/2 := by linarith [(le_max_right _ _).trans_lt hR]
  have hh := (abs_le.mp (hr (R/2) h₂ R (by linarith))).2
  rw [show R/(R/2)=2 by field_simp] at hh
  exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
      (fun P _ _ => by positivity)).trans (by linarith :
      (∑ P ∈ oneDegreeBand K (R/2) R,1/(Ideal.absNorm P:ℝ)) ≤ Real.log 2 + C)) (by norm_num)))
      (by norm_num : (0:ℝ)≤2)) ha'

def logCost (s : Finset (Ideal O)) := ∑ P ∈ s,Real.log (Ideal.absNorm P)
def logCap (a i : ℕ) (R : ℝ) := 2 * a * ((i:ℝ)+2) * R

variable {a i : ℕ} {R R₀ : ℝ} {A : Finset (Ideal O)} {p : Ideal O → ℝ}

private lemma band_product (hb : Budget a R₀) (hR : R₀ < R)
    (hA : A ⊆ oneDegreeBand K (R/2) R)
    (hp : ∀ P ∈ A, p P ∈ Set.Icc (0:ℝ) (1/2) ∧ p P ≤ 4/(Ideal.absNorm P:ℝ)) :
    2 * (∏ P ∈ A, (1 + 2*p P)) ≤ (2:ℝ)^a * ∏ P ∈ A,(1-p P) := by
  have h₁ (P) (h : P ∈ A) := (hp P h).1.1
  have h₂ (P) (h : P ∈ A) : 0 ≤ 1-p P := by linarith [(hp P h).1.2]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hb.band R hR A hA)
    (prod_nonneg h₂))
  rw [mul_assoc,mul_sum,Real.exp_sum,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply prod_le_prod₀ (fun P h => by have := h₁ P h; positivity)
  intro P h
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (h₂ P h))
  have hh : 6*p P ≤ 24*(1/(Ideal.absNorm P:ℝ)) := by
    rw [mul_one_div]
    exact (mul_le_mul_of_nonneg_left (hp P h).2 (by norm_num : (0:ℝ)≤6)).trans_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add_left hh 1) (h₂ P h))
  nlinarith [mul_le_mul_of_nonneg_left (hp P h).1.2 (h₁ P h),h₁ P h]

private lemma spend_bound {d e : Finset (Ideal O)} (hR : 0 < R)
    (hd : d.card ≤ a*(i+1)) (hd' : ∀ P ∈ d, Real.log (Ideal.absNorm P) ≤ R)
    (hde : Disjoint d e) (he : logCost e ≤ logCap a (i+1) (R/2)) :
    logCost (d ∪ e) ≤ logCap a i R := by
  have h₁ := sum_le_sum hd'
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd : (d.card:ℝ) ≤ _) hR.le
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h₂
  rw [logCost,sum_union hde,logCap]
  rw [logCost,logCap,Nat.cast_add,Nat.cast_one] at he
  linarith

variable {Ω : Type*} {S : Finset Ω} {w : Ω → ℝ} {M ε : ℝ}

private lemma sieve_step (hb : Budget a R₀) (hR : R₀ < R)
    (hA : A ⊆ oneDegreeBand K (R/2) R)
    (hp : ∀ P ∈ A, p P ∈ Set.Icc (0:ℝ) (1/2) ∧ p P ≤ 4/(Ideal.absNorm P:ℝ))
    (g : Ideal O → Ω → ℝ) (hg : ∀ P ∈ A, ∀ x ∈ S, g P x ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ x ∈ S,0 ≤ w x) (hM : 0 ≤ M)
    (h : ∀ d ⊆ A,d.card ≤ a*(i+1) →
      |(∑ x ∈ S,w x * ∏ P ∈ d,g P x) - M * ∏ P ∈ d,p P| ≤
        1/(2:ℝ)^(a*(i+1)) * (M * ∏ P ∈ d,p P)) :
    |(∑ x ∈ S,w x * ∏ P ∈ A,(1-g P x)) - M * ∏ P ∈ A,(1-p P)| ≤
      1/(2:ℝ)^(a*i) * (M * ∏ P ∈ A,(1-p P)) := by
  have hu (P) (h : P ∈ A) : p P ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hp P h).1.1,by linarith [(hp P h).1.2]⟩
  apply (weighted_nohit A g p hg hu (by positivity) hM hw h).trans
  rw [Nat.mul_add,Nat.mul_one,pow_add]
  have h₁ := mul_le_mul_of_nonneg_left (band_product hb hR hA hp) hM
  field_simp
  linarith

private lemma sieve_aux (hb : Budget a R₀) (hR : 1 ≤ R)
    (hA : A ⊆ oneDegreeBand K R₀ R)
    (hp : ∀ P ∈ A, p P ∈ Set.Icc (0:ℝ) (1/2) ∧ p P ≤ 4/(Ideal.absNorm P:ℝ))
    (g : Ideal O → Ω → ℝ) (hg : ∀ P ∈ A, ∀ x ∈ S, g P x ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ x ∈ S,0 ≤ w x) (hM : 0 ≤ M)
    (hε : ε ≤ 1 / ((2:ℝ)^i*R)^a) {j : ℕ} (hj : R ≤ (2:ℝ)^j * R₀)
    (h : ∀ d ⊆ A,logCost d ≤ logCap a i R →
      |(∑ x ∈ S,w x * ∏ P ∈ d,g P x) - M * ∏ P ∈ d,p P| ≤
        ε * (M * ∏ P ∈ d,p P)) :
    |(∑ x ∈ S,w x * ∏ P ∈ A,(1-g P x)) - M * ∏ P ∈ A,(1-p P)| ≤
      1/(2:ℝ)^(a*i) * (M * ∏ P ∈ A,(1-p P)) := by
  induction j generalizing i R A w M
  all_goals
    by_cases hR' : R₀ < R
    case neg =>
      have ha : A = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP => by
        obtain ⟨_,h₁,h₂⟩ := (mem_oneDegreeBand K).mp (hA hP)
        exact hR' (Real.exp_lt_exp.mp (h₁.trans_le h₂))
      subst A
      have hh := h ∅ (by simp) (by simp [logCost,logCap]; positivity)
      simp only [prod_empty,mul_one] at hh ⊢
      apply hh.trans
      apply mul_le_mul_of_nonneg_right _ hM
      apply hε.trans
      rw [Nat.mul_comm a i,pow_mul]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) hR) _)
  · exact (not_le_of_gt hR' (by simpa using hj)).elim
  · rename_i j ih
    let b (P : Ideal O) := Real.exp (R/2) < (Ideal.absNorm P:ℝ)
    let U := A.filter b
    let L := A.filter (fun P => ¬ b P)
    have hU : U ⊆ oneDegreeBand K (R/2) R := by
      intro P hP
      obtain ⟨hP,hP'⟩ := mem_filter.mp hP
      obtain ⟨hp,_,hu⟩ := (mem_oneDegreeBand K).mp (hA hP)
      exact (mem_oneDegreeBand K).mpr ⟨hp,hP',hu⟩
    have hL : L ⊆ oneDegreeBand K R₀ (R/2) := by
      intro P hP
      obtain ⟨hP,hP'⟩ := mem_filter.mp hP
      obtain ⟨hp,hl,_⟩ := (mem_oneDegreeBand K).mp (hA hP)
      exact (mem_oneDegreeBand K).mpr ⟨hp,hl,not_lt.mp hP'⟩
    have hd : Disjoint U L := disjoint_filter_filter_not _ _ _
    have hu : U ∪ L = A := filter_union_filter_not_eq _ _
    have h₁ (x) (hx : x ∈ S) : 0 ≤ w x * ∏ P ∈ L,(1-g P x) :=
      mul_nonneg (hw x hx) (prod_nonneg fun P hP =>
        sub_nonneg.mpr (hg P (mem_filter.mp hP).1 x hx).2)
    have h₂ : 0 ≤ M * ∏ P ∈ L,(1-p P) :=
      mul_nonneg hM (prod_nonneg fun P hP =>
        sub_nonneg.mpr ((hp P (mem_filter.mp hP).1).1.2.trans (by norm_num)))
    have hrec : ∀ d ⊆ U,d.card ≤ a*(i+1) →
        |(∑ x ∈ S,(w x * ∏ P ∈ L,(1-g P x)) * ∏ P ∈ d,g P x) -
          (M * ∏ P ∈ L,(1-p P)) * ∏ P ∈ d,p P| ≤
        1/(2:ℝ)^(a*(i+1)) * ((M * ∏ P ∈ L,(1-p P)) * ∏ P ∈ d,p P) := by
      intro d hd' hcard
      have hdA : d ⊆ A := hd'.trans (filter_subset _ _)
      have h₃ (x) (hx : x ∈ S) : 0 ≤ w x * ∏ P ∈ d,g P x :=
        mul_nonneg (hw x hx) (prod_nonneg fun P hP => (hg P (hdA hP) x hx).1)
      have h₄ : 0 ≤ M * ∏ P ∈ d,p P :=
        mul_nonneg hM (prod_nonneg fun P hP => (hp P (hdA hP)).1.1)
      have h₅ (P) (hP : P ∈ d) : Real.log (Ideal.absNorm P) ≤ R := by
        obtain ⟨hh,_,hu⟩ := (mem_oneDegreeBand K).mp (hA (hdA hP))
        exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hh.pos)).mpr hu
      have h₆ : ε ≤ 1 / ((2:ℝ)^(i+1)*(R/2))^a := by
        rw [pow_succ,show (2:ℝ)^i * 2 * (R/2) = 2^i * R by ring]
        exact hε
      have h₇ : R/2 ≤ (2:ℝ)^j * R₀ := by rw [pow_succ] at hj; linarith
      have h₈ := ih (by linarith [hb.large] : 1 ≤ R/2) hL
        (fun P hP => hp P (mem_filter.mp hP).1) (fun P hP => hg P (mem_filter.mp hP).1)
        h₃ h₄ h₆ h₇ (by
          intro e he hc
          have hde := Disjoint.mono hd' he hd
          have h' := h (d ∪ e) (union_subset hdA (he.trans (filter_subset _ _)))
            (spend_bound (by linarith : 0 < R) hcard h₅ hde hc)
          simpa only [prod_union hde,mul_assoc] using h')
      simpa only [mul_right_comm (w _),mul_right_comm M] using h₈
    have hh := sieve_step hb hR' hU (fun P hP => hp P (mem_filter.mp hP).1) g
      (fun P hP => hg P (mem_filter.mp hP).1) h₁ h₂ hrec
    have h' : L ∪ U = A := (union_comm _ _).trans hu
    rw [← h']
    simpa only [prod_union hd.symm,mul_assoc] using hh

theorem sieve (hb : Budget a R₀) (hR : 1 ≤ R) (hA : A ⊆ oneDegreeBand K R₀ R)
    (hp : ∀ P ∈ A, p P ∈ Set.Icc (0:ℝ) (1/2) ∧ p P ≤ 4/(Ideal.absNorm P:ℝ))
    (g : Ideal O → Ω → ℝ) (hg : ∀ P ∈ A, ∀ x ∈ S, g P x ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ x ∈ S,0 ≤ w x) (hε : ε ≤ 1/R^a)
    (h : ∀ d ⊆ A,logCost d ≤ 4*a*R →
      |(∑ x ∈ S,w x * ∏ P ∈ d,g P x) - ∏ P ∈ d,p P| ≤ ε * ∏ P ∈ d,p P) :
    (∑ x ∈ S,w x * ∏ P ∈ A,(1-g P x)) ≤ 2 * ∏ P ∈ A,(1-p P) := by
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const
    (show 0 < R₀ by linarith [hb.large]) |>.eventually (eventually_ge_atTop R)).exists
  have ht := sieve_aux (i := 0) hb hR hA hp g hg hw zero_le_one (by simpa using hε)
    (j := j) hj (fun d hd hcost => by
      have hc : logCost d ≤ 4*a*R := by
        rw [logCap,Nat.cast_zero] at hcost
        linarith
      simpa using h d hd hc)
  simp only [one_mul,mul_zero,pow_zero,div_one] at ht
  linarith [(abs_le.mp ht).2]

lemma oneDegree_density : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
    primeDensity (oneDegreePrimes K R) * R ≤ C := by
  obtain ⟨c,_,hc⟩ := mertens_oneDegree K
  refine ⟨Real.exp c,Real.exp_pos _,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with R hr hR
  have he : primeDensity (oneDegreePrimes K R) ≤ Real.exp
      (∑ P ∈ oneDegreePrimes K R,-(1/(Ideal.absNorm P:ℝ))) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro P hP
      have ht : (1:ℝ) < P.absNorm := by
        exact_mod_cast ((mem_oneDegreePrimes K).mp hP).1.one_lt
      exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one ht.le |>.trans (by simp))
    · intro P _
      rw [sub_eq_add_neg,add_comm]
      exact Real.add_one_le_exp _
  apply (mul_le_mul_of_nonneg_right he hR.le).trans
  rw [sum_neg_distrib,← Real.exp_log hR,← Real.exp_add,Real.exp_log hR,Real.exp_le_exp]
  linarith [(abs_le.mp hr).1]

lemma density_bound (hp : ∀ P ∈ A,Prime P) : primeDensity A ≤ 1 := by
  apply prod_le_one₀
  · intro P hP
    have ht : (1:ℝ) < P.absNorm := by exact_mod_cast two_le_absNorm_of_prime (hp P hP)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one ht.le |>.trans (by simp))
  · exact fun _ _ => sub_le_self _ (by positivity)

lemma density_anti {B : Finset (Ideal O)} (hp : ∀ P ∈ B,Prime P) (h : A ⊆ B) :
    primeDensity B ≤ primeDensity A := by
  have h₁ : primeDensity B = primeDensity (B \ A) * primeDensity A :=
    (prod_sdiff h).symm
  rw [h₁]
  exact mul_le_of_le_one_left (primeDensity_pos (fun P hP => hp P (h hP))).le
    (density_bound (fun P hP => hp P (mem_sdiff.mp hP).1))

end Fourth
end
end Twenty
end
