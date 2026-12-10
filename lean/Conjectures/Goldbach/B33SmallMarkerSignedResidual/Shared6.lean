import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared5
import Mathlib

section

namespace B33ZeroAssembly

open Finset Filter ArithmeticFunction B33Kernel B33RHKernelMain B33ZeroCompatibility
open ZMod B33TaggedRowTransform
open scoped Classical
noncomputable section

private def triples (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  S.product (S.product S)

private theorem sum_triples (S : Finset ℕ) (w : ℕ × ℕ × ℕ → ℝ) :
    (∑ t ∈ triples S,w t) = ∑ e ∈ S,∑ f ∈ S,∑ g ∈ S,w (e,f,g) := by
  calc
    _ = ∑ e ∈ S,∑ z ∈ S.product S,w (e,z) := Finset.sum_product S (S.product S) w
    _ = _ := Finset.sum_congr rfl (fun e _ => Finset.sum_product S S (fun t => w (e,t)))

private def tagWeight (N : ℤ) (p q G d e f g : ℕ) (k : ℤ) : ℝ :=
  if closeTags G d e f g ∧ compatible N p q d e f g k then
    (moebius e:ℝ)*(moebius f:ℝ)*(moebius g:ℝ)
  else 0

private theorem tagWeight_bound (N : ℤ) (p q G d e f g : ℕ) (k : ℤ) :
    |tagWeight N p q G d e f g k| ≤ 1 := by
  unfold tagWeight
  split_ifs
  · rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (moebius_abs_le e) (moebius_abs_le f)
      (abs_nonneg _) zero_le_one) (moebius_abs_le g) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · norm_num

def coefficient (N : ℤ) (p q U G : ℕ) (k : ℤ) : ℝ :=
  ∑ e ∈ Icc 1 U,∑ f ∈ Icc 1 U,∑ g ∈ Icc 1 U,∑ d ∈ Icc 1 U,
    tagWeight N p q G d e f g k*((moebius d:ℝ)/(d.lcm (labels e f g):ℝ))

private def kernelWeight (N : ℤ) (p q U G : ℕ) (k : ℤ) (R e f g r : ℕ) : ℝ :=
  if (e,(f,g)) ∈ triples (Icc 1 U) ∧ labels e f g=R then
    tagWeight N p q G r e f g k
  else 0

private theorem kernelWeight_bound (N : ℤ) (p q U G : ℕ) (k : ℤ) (R e f g r : ℕ) :
    |kernelWeight N p q U G k R e f g r| ≤ 1 := by
  unfold kernelWeight
  split_ifs
  · exact tagWeight_bound _ _ _ _ _ _ _ _ _
  · norm_num

private theorem inner_cofactor {N k : ℤ} {p q U G e f g : ℕ}
    (hR : 0 < labels e f g) (hqu : ∀ d ∈ Icc 1 U, q.Coprime d) :
    let R := labels e f g
    (∑ d ∈ Icc 1 U, tagWeight N p q G d e f g k*((moebius d:ℝ)/(d.lcm R:ℝ))) =
      ∑ r ∈ R.divisors, if r ≤ G^3 then
        tagWeight N p q G r e f g k*(((moebius r:ℝ)/(R:ℝ))*cofactorMean R (U/r)) else 0 := by
  dsimp only
  let R := labels e f g
  let weight := fun r => if r ≤ G^3 then tagWeight N p q G r e f g k else 0
  trans ∑ d ∈ Icc 1 U, weight (d.gcd R)*((moebius d:ℝ)/(d.lcm R:ℝ))
  · apply sum_congr rfl
    intro d hd
    by_cases hs : Squarefree d
    · have hc := closeTags_cofactor G d e f g
      have h := compatible_cofactor (N := N) (p := p) (e := e) (f := f) (g := g) (k := k) hs (hqu d hd)
      by_cases hsmall : closeTags G d e f g
      · have hcap : d.gcd R ≤ G^3 := shared_factor_le (mem_Icc.mp hd).1 hsmall
        simp [weight,hcap,tagWeight,R,← hc,hsmall,← h]
      · simp [weight,tagWeight,R,← hc,hsmall]
    · simp [moebius_eq_zero_of_not_squarefree hs]
  · rw [B33SharedZero.cofactor_sum hR U weight]
    apply sum_congr rfl
    intro r _
    simp only [weight,ite_mul,zero_mul]

theorem coefficient_eq_kernel {N k : ℤ} {p q U G : ℕ}
    (hqu : ∀ d ∈ Icc 1 U, q.Coprime d) :
    coefficient N p q U G k =
      B33SharedZero.kernel (U^3) U (G^3) (kernelWeight N p q U G k) := by
  classical
  let S := triples (Icc 1 U)
  let index := fun t : ℕ × ℕ × ℕ => labels t.1 t.2.1 t.2.2
  let term := fun (R : ℕ) (t : ℕ × ℕ × ℕ) r =>
    if r ≤ G^3 then tagWeight N p q G r t.1 t.2.1 t.2.2 k *
      (((moebius r:ℝ)/(R:ℝ))*cofactorMean R (U/r)) else 0
  have hcoords {t : ℕ × ℕ × ℕ} (ht : t ∈ S) :
      t.1 ∈ Icc 1 U ∧ t.2.1 ∈ Icc 1 U ∧ t.2.2 ∈ Icc 1 U := by
    have ht' := Finset.mem_product.mp ht
    exact ⟨ht'.1,Finset.mem_product.mp ht'.2⟩
  have hmap (t : ℕ × ℕ × ℕ) (ht : t ∈ S) : index t ∈ Ioc 0 (U^3) := by
    obtain ⟨he,hf,hg⟩ := hcoords ht
    obtain ⟨he₀,he₁⟩ := mem_Icc.mp he
    obtain ⟨hf₀,hf₁⟩ := mem_Icc.mp hf
    obtain ⟨hg₀,hg₁⟩ := mem_Icc.mp hg
    exact mem_Ioc.mpr ⟨labels_pos he₀ hf₀ hg₀,labels_le he₁ hf₁ hg₁⟩
  calc
    coefficient N p q U G k = ∑ t ∈ S,∑ r ∈ (index t).divisors,term (index t) t r := by
      rw [coefficient, sum_triples]
      apply sum_congr rfl
      intro e he
      apply sum_congr rfl
      intro f hf
      apply sum_congr rfl
      intro g hg
      exact inner_cofactor (labels_pos (mem_Icc.mp he).1 (mem_Icc.mp hf).1 (mem_Icc.mp hg).1) hqu
    _ = ∑ R ∈ Ioc 0 (U^3),∑ t ∈ S.filter (fun t => index t=R),
        ∑ r ∈ R.divisors,term R t r := by
      rw [← sum_fiberwise_of_maps_to hmap (fun t => ∑ r ∈ (index t).divisors,term (index t) t r)]
      apply sum_congr rfl
      intro R _
      apply sum_congr rfl
      intro t ht
      rw [(mem_filter.mp ht).2]
    _ = _ := by
      unfold B33SharedZero.kernel
      apply sum_congr rfl
      intro R hR
      let V := triples R.divisors
      have hV : S.filter (fun t => index t=R) ⊆ V := by
        intro t ht
        have heq := (mem_filter.mp ht).2
        obtain ⟨he,hf,hg⟩ := dvd_labels t.1 t.2.1 t.2.2
        have hn := (mem_Ioc.mp hR).1.ne'
        exact Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨heq ▸ he,hn⟩,
            Finset.mem_product.mpr
              ⟨Nat.mem_divisors.mpr ⟨heq ▸ hf,hn⟩,Nat.mem_divisors.mpr ⟨heq ▸ hg,hn⟩⟩⟩
      have hset : S.filter (fun t => index t=R) =
          V.filter (fun t => t ∈ S ∧ index t=R) := by
        ext t
        simp only [mem_filter]
        exact ⟨fun ht => ⟨hV (mem_filter.mpr ht),ht⟩,And.right⟩
      rw [hset,sum_filter]
      have hprod (f : (ℕ × ℕ × ℕ) → ℕ → ℝ) :
          (∑ z ∈ R.divisors.product (R.divisors.product (R.divisors.product R.divisors)),
            f (z.1,z.2.1,z.2.2.1) z.2.2.2) = ∑ t ∈ V,∑ r ∈ R.divisors,f t r := by
        rw [sum_triples]
        calc
          _ = ∑ e ∈ R.divisors, ∑ z ∈ R.divisors.product (R.divisors.product R.divisors),
              f (e,z.1,z.2.1) z.2.2 := Finset.sum_product _ _ _
          _ = _ := by
            apply sum_congr rfl
            intro e _
            calc
              _ = ∑ f₀ ∈ R.divisors,∑ z ∈ R.divisors.product R.divisors,
                f (e,f₀,z.1) z.2 := Finset.sum_product _ _ _
              _ = _ := Finset.sum_congr rfl (fun f₀ _ => Finset.sum_product _ _ _)
      rw [hprod (fun t r => if r ≤ G^3 then
        kernelWeight N p q U G k R t.1 t.2.1 t.2.2 r*
          (((moebius r:ℝ)/(R:ℝ))*cofactorMean R (U/r)) else 0)]
      apply sum_congr rfl
      intro t _
      by_cases ht : t ∈ S ∧ index t=R
      · simp only [ite_eq_left ht]
        apply sum_congr rfl
        intro r _
        have ht' : (t.1,t.2.1,t.2.2) ∈ triples (Icc 1 U) ∧ labels t.1 t.2.1 t.2.2=R := ht
        simp [kernelWeight,term,ht']
      · simp only [ite_eq_right ht]
        have ht' : ¬ ((t.1,t.2.1,t.2.2) ∈ triples (Icc 1 U) ∧ labels t.1 t.2.1 t.2.2=R) := ht
        simp [kernelWeight,ht']

theorem coefficient_all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q G : ℕ, ∀ k : ℤ,
      ((G^3:ℕ):ℝ) ≤ (n:ℝ)^(1/64:ℝ) → (∀ d ∈ Icc 1 (U n), q.Coprime d) →
      |coefficient n p q (U n) G k| ≤ 3^16/(L n)^A := by
  filter_upwards [B33SharedZero.all_log_rates hRH A] with n h
  intro p q G k hG hqu
  rw [coefficient_eq_kernel hqu]
  exact h (G^3) hG _ (kernelWeight_bound n p q (U n) G k)

def signedZeroMode (N : ℤ) (p q U G len : ℕ) (k : ℤ) : ℝ :=
  ∑ e ∈ Icc 1 U,∑ f ∈ Icc 1 U,∑ g ∈ Icc 1 U,∑ d ∈ Icc 1 U,
    ((moebius d:ℝ)*tagWeight N p q G d e f g k) *
      ((len:ℝ)/((q*(d.lcm (labels e f g)):ℕ):ℝ))

theorem signedZeroMode_eq (N : ℤ) (p q U G len : ℕ) (k : ℤ) :
    signedZeroMode N p q U G len k = (len:ℝ)/q*coefficient N p q U G k := by
  unfold signedZeroMode coefficient
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro d _
  push_cast
  rw [div_eq_mul_inv, mul_inv_rev]
  ring

theorem signedZeroMode_all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q G len : ℕ, ∀ k : ℤ,
      ((G^3:ℕ):ℝ) ≤ (n:ℝ)^(1/64:ℝ) → (∀ d ∈ Icc 1 (U n), q.Coprime d) →
      |signedZeroMode n p q (U n) G len k| ≤ ((len:ℝ)/q)*(3^16/(L n)^A) := by
  filter_upwards [coefficient_all_log_rates hRH A] with n h
  intro p q G len k hG hq
  rw [signedZeroMode_eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (len:ℝ)/q)]
  exact mul_le_mul_of_nonneg_left (h p q G k hG hq) (by positivity)

def signedSmoothed (N : ℤ) (p q U G : ℕ) (k : ℤ) (A : Finset ℤ) (W K : ℕ) : ℂ :=
  ∑ e ∈ Icc 1 U,∑ f ∈ Icc 1 U,∑ g ∈ Icc 1 U,∑ d ∈ Icc 1 U,
    (((moebius d:ℝ)*tagWeight N p q G d e f g k:ℝ):ℂ) *
      smoothRow N p q d e f g k A W K

def nonzeroFrequencies (N : ℤ) (p q d e f g : ℕ) (k : ℤ)
    (A : Finset ℤ) (W K : ℕ) : ℂ :=
  let c := q*(d.lcm (labels e f g))
  if hx : compatible N p q d e f g k then
    if hc : c ≠ 0 then
      letI : NeZero c := ⟨hc⟩
      let x := Classical.choose hx
      (c:ℂ)⁻¹*∑ h ∈ (univ : Finset (ZMod c)).erase 0,
        stdAddChar (-(x.1:ZMod c)*h)*B33FiniteWindow.transform A (fun _ => 1) h*
          B33WindowSmoothing.uniform c W h^K
    else 0
  else 0

def signedNonzero (N : ℤ) (p q U G : ℕ) (k : ℤ) (A : Finset ℤ) (W K : ℕ) : ℂ :=
  ∑ e ∈ Icc 1 U,∑ f ∈ Icc 1 U,∑ g ∈ Icc 1 U,∑ d ∈ Icc 1 U,
    (((moebius d:ℝ)*tagWeight N p q G d e f g k:ℝ):ℂ) *
      nonzeroFrequencies N p q d e f g k A W K

theorem signedNonzero_tags (N : ℤ) (p q U G : ℕ) (k : ℤ) (A : Finset ℤ) (W K : ℕ) :
    signedNonzero N p q U G k A W K =
      ∑ e ∈ Icc 1 U,∑ f ∈ Icc 1 U,∑ g ∈ Icc 1 U,∑ d ∈ Icc 1 U,
        (if closeTags G d e f g then (moebius d:ℂ)*((moebius e:ℂ)*(moebius f:ℂ)*(moebius g:ℂ)) else 0) *
          nonzeroFrequencies N p q d e f g k A W K := by
  unfold signedNonzero
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro d _
  by_cases ht : closeTags G d e f g
  · by_cases hx : compatible N p q d e f g k
    · simp [tagWeight,ht,hx]
    · simp [tagWeight,ht,hx,nonzeroFrequencies]
  · simp [tagWeight,ht]

theorem signedSmoothed_split {N k : ℤ} {p q U G : ℕ}
    (A : Finset ℤ) (W K : ℕ) (hW : 0 < W) (hq : 0 < q) (hpq : p.Coprime q)
    (hpN : p.Coprime N.natAbs) (hqu : ∀ d ∈ Icc 1 U, q.Coprime d) :
    signedSmoothed N p q U G k A W K =
      (signedZeroMode N p q U G A.card k:ℂ) + signedNonzero N p q U G k A W K := by
  unfold signedSmoothed signedZeroMode signedNonzero
  push_cast
  simp_rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro f hf
  apply sum_congr rfl
  intro g hg
  apply sum_congr rfl
  intro d hd
  by_cases hx : compatible N p q d e f g k
  · let c := q*(d.lcm (labels e f g))
    have hd₀ : 0 < d := (mem_Icc.mp hd).1
    have hc : c ≠ 0 := Nat.mul_ne_zero hq.ne' (Nat.lcm_ne_zero hd₀.ne'
      (labels_pos (mem_Icc.mp he).1 (mem_Icc.mp hf).1 (mem_Icc.mp hg).1).ne')
    letI : NeZero (q*(d.lcm (labels e f g))) := ⟨hc⟩
    have hc' : q*(d.lcm (labels e f g)) ≠ 0 := hc
    have hs := Classical.choose_spec hx
    have hr := smoothRow_split A W K hW hq hpq (hqu d hd) (hqu f hf) hpN hs.1 hs.2
    have hF : smoothRow N p q d e f g k A W K =
        (A.card:ℂ)/c + nonzeroFrequencies N p q d e f g k A W K := by
      simpa only [nonzeroFrequencies,dite_eq_left hx,dite_eq_left hc'] using hr
    rw [hF,mul_add]
    simp only [c,Nat.cast_mul]
  · simp [tagWeight,hx]

def pointWith (cut : ℕ → ℕ → ℕ → ℕ → Prop) (N : ℤ) (p q U : ℕ) (k a : ℤ) : ℂ :=
  ∑ e ∈ Icc 1 U,∑ f ∈ Icc 1 U,∑ g ∈ Icc 1 U,∑ d ∈ Icc 1 U,
    if cut d e f g ∧ onRow N p q d e f g k a then
      (moebius d:ℂ)*((moebius e:ℂ)*(moebius f:ℂ)*(moebius g:ℂ))
    else 0

def signedPoint (N : ℤ) (p q U G : ℕ) (k a : ℤ) : ℂ :=
  pointWith (closeTags G) N p q U k a

theorem signedSmoothed_average (N : ℤ) (p q U G : ℕ) (k : ℤ) (A : Finset ℤ) (W K : ℕ) :
    signedSmoothed N p q U G k A W K =
      (∑ t : Fin K → Fin W, ∑ a ∈ A,
        signedPoint N p q U G k (a+∑ i,((t i).val:ℤ)))/(W:ℂ)^K := by
  have term (d e f g : ℕ) (a : ℤ) :
      (((moebius d:ℝ)*tagWeight N p q G d e f g k:ℝ):ℂ) *
        (if onRow N p q d e f g k a then 1 else 0) =
      (if closeTags G d e f g ∧ onRow N p q d e f g k a then
        (moebius d:ℂ)*((moebius e:ℂ)*(moebius f:ℂ)*(moebius g:ℂ)) else 0) := by
    by_cases ha : onRow N p q d e f g k a
    · obtain ⟨b,hb,ht⟩ := ha
      have hor : onRow N p q d e f g k a := ⟨b,hb,ht⟩
      have hc : compatible N p q d e f g k := ⟨(a,b),hb,ht⟩
      by_cases hg : closeTags G d e f g
      · simp [tagWeight,hor,hc,hg]
      · simp [tagWeight,hor,hg]
    · simp [ha]
  unfold signedSmoothed smoothRow signedPoint pointWith
  simp_rw [← mul_div_assoc,Finset.mul_sum,term,← Finset.sum_div]
  congr 1
  simp_rw [sum_comm (s := Icc 1 U) (t := (univ : Finset (Fin K → Fin W))),
    sum_comm (s := Icc 1 U) (t := A)]

end
end B33ZeroAssembly

end

section

namespace B33RawPointBudget

open Finset ArithmeticFunction B33ZeroAssembly B33TaggedRowTransform
open B33ZeroCompatibility B33WindowTranslate
open scoped Classical
noncomputable section

private theorem row_congruence {N a b : ℤ} {p q : ℕ} (hpq : p.Coprime q)
    (hrow : (p:ℤ)*a+q*b=N) :
    a ≡ Nat.gcdA p q*N [ZMOD (q:ℤ)] := by
  have hg := Nat.gcd_eq_gcd_ab p q
  rw [hpq.gcd_eq_one,Nat.cast_one] at hg
  rw [Int.modEq_iff_dvd]
  refine ⟨Nat.gcdA p q*b-Nat.gcdB p q*a,?_⟩
  linear_combination -(Nat.gcdA p q)*hrow-a*hg

theorem signedPoint_supported {N a k : ℤ} {p q U G : ℕ} (hpq : p.Coprime q)
    (ha : ¬ a ≡ Nat.gcdA p q*N [ZMOD (q:ℤ)]) :
    signedPoint N p q U G k a = 0 := by
  have hz (d e f g : ℕ) : ¬ onRow N p q d e f g k a := fun h => by
    obtain ⟨b,hb,_⟩ := h
    exact ha (row_congruence hpq hb)
  simp [signedPoint,pointWith,hz]

theorem pointWith_off_row (cut : ℕ → ℕ → ℕ → ℕ → Prop) {N a k : ℤ} {p q U : ℕ}
    (ha : ¬ ∃ b : ℤ, (p:ℤ)*a+q*b=N) : pointWith cut N p q U k a = 0 := by
  have hz (d e f g : ℕ) : ¬ onRow N p q d e f g k a := fun h => by
    obtain ⟨b,hb,_⟩ := h
    exact ha ⟨b,hb⟩
  simp [pointWith,hz]

theorem signedPoint_off_row {N a k : ℤ} {p q U G : ℕ}
    (ha : ¬ ∃ b : ℤ, (p:ℤ)*a+q*b=N) : signedPoint N p q U G k a = 0 :=
  pointWith_off_row _ ha

private def tags (U : ℕ) (v : ℤ) : Finset ℕ := (Icc 1 U).filter (fun d => (d:ℤ) ∣ v)

private theorem tag_card {U : ℕ} {v : ℤ} (hv : v ≠ 0) : (tags U v).card ≤ v.natAbs.divisors.card := by
  apply card_le_card
  intro d hd
  have h := (mem_filter.mp hd).2
  exact Nat.mem_divisors.mpr ⟨by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h,
    fun he => hv (Int.natAbs_eq_zero.mp he)⟩

private theorem sum_dvd {U : ℕ} {v : ℤ} {F : ℕ → ℂ}
    (hf : ∀ d ∈ Icc 1 U, ¬ (d:ℤ) ∣ v → F d = 0) :
    (∑ d ∈ Icc 1 U,F d) = ∑ d ∈ tags U v,F d := by
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hdt
  exact hf d hd (fun h => hdt (mem_filter.mpr ⟨hd,h⟩))

private theorem moebius_norm_le (d : ℕ) : ‖(moebius d:ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_intCast,Int.cast_abs] using B33Kernel.moebius_abs_le d

theorem pointWith_norm (cut : ℕ → ℕ → ℕ → ℕ → Prop) {N a b k : ℤ} {p q U : ℕ} (hq : 0 < q)
    (hrow : (p:ℤ)*a+q*b=N)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a+q*k ≠ 0) (hd : b-p*k ≠ 0) :
    ‖pointWith cut N p q U k a‖ ≤
      (b.natAbs.divisors.card:ℝ)*((a+q*k).natAbs.divisors.card:ℝ)*
        ((b-p*k).natAbs.divisors.card:ℝ)*(a.natAbs.divisors.card:ℝ) := by
  have he (d e f g : ℕ) : onRow N p q d e f g k a ↔ tagged p q d e f g (a,b) k := by
    constructor
    · rintro ⟨y,hy,ht⟩
      have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
      have heq : y=b := mul_left_cancel₀ hq' (by linear_combination hy-hrow)
      simpa only [heq] using ht
    · exact fun h => ⟨b,hrow,h⟩
  let w := fun d e f g =>
    if cut d e f g ∧ tagged p q d e f g (a,b) k then
      (moebius d:ℂ)*((moebius e:ℂ)*(moebius f:ℂ)*(moebius g:ℂ))
    else 0
  have hrestrict : pointWith cut N p q U k a =
      ∑ e ∈ tags U b,∑ f ∈ tags U (a+q*k),∑ g ∈ tags U (b-p*k),∑ d ∈ tags U a,w d e f g := by
    simp_rw [pointWith,he]
    change (∑ e ∈ Icc 1 U,∑ f ∈ Icc 1 U,∑ g ∈ Icc 1 U,∑ d ∈ Icc 1 U,w d e f g) = _
    rw [sum_dvd (v := b) (fun e _ h => by simp [w,tagged,h])]
    apply sum_congr rfl
    intro e _
    rw [sum_dvd (v := a+q*k) (fun f _ h => by simp [w,tagged,h])]
    apply sum_congr rfl
    intro f _
    rw [sum_dvd (v := b-p*k) (fun g _ h => by simp [w,tagged,h])]
    apply sum_congr rfl
    intro g _
    exact sum_dvd (fun d _ h => by simp [w,tagged,h])
  have hW (d e f g : ℕ) : ‖w d e f g‖ ≤ 1 := by
    dsimp only [w]
    split_ifs
    · simp only [norm_mul]
      calc
        _ ≤ (1:ℝ)*((1*1)*1) := by gcongr <;> exact moebius_norm_le _
        _ = _ := by norm_num
    · simp
  rw [hrestrict]
  calc
    _ ≤ ∑ e ∈ tags U b,∑ f ∈ tags U (a+q*k),∑ g ∈ tags U (b-p*k),∑ d ∈ tags U a, (1:ℝ) := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun e _ => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun f _ => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun g _ => (norm_sum_le _ _).trans ?_
      exact sum_le_sum (fun d _ => hW d e f g)
    _ = ((tags U b).card:ℝ)*((tags U (a+q*k)).card:ℝ)*
        ((tags U (b-p*k)).card:ℝ)*((tags U a).card:ℝ) := by simp [mul_assoc]
    _ ≤ _ := by
      have H₁ : ((tags U b).card:ℝ) ≤ b.natAbs.divisors.card := by exact_mod_cast tag_card (U := U) hb
      have H₂ : ((tags U (a+q*k)).card:ℝ) ≤ (a+q*k).natAbs.divisors.card := by
        exact_mod_cast tag_card (U := U) hc
      have H₃ : ((tags U (b-p*k)).card:ℝ) ≤ (b-p*k).natAbs.divisors.card := by
        exact_mod_cast tag_card (U := U) hd
      have H₄ : ((tags U a).card:ℝ) ≤ a.natAbs.divisors.card := by exact_mod_cast tag_card (U := U) ha
      gcongr

theorem signedPoint_norm {N a b k : ℤ} {p q U G : ℕ} (hq : 0 < q)
    (hrow : (p:ℤ)*a+q*b=N)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : a+q*k ≠ 0) (hd : b-p*k ≠ 0) :
    ‖signedPoint N p q U G k a‖ ≤
      (b.natAbs.divisors.card:ℝ)*((a+q*k).natAbs.divisors.card:ℝ)*
        ((b-p*k).natAbs.divisors.card:ℝ)*(a.natAbs.divisors.card:ℝ) :=
  pointWith_norm _ hq hrow ha hb hc hd

end
end B33RawPointBudget

end

section

namespace B33MovingRow

open Finset

def lower (N q lo hi p : ℕ) : ℕ := max (lo+1) ((N-q*hi-1)/p+1)

def upper (N q lo hi p : ℕ) : ℕ := min (hi+1) ((N-q*(lo+1))/p+1)

theorem box_iff {N p q a b lo hi : ℕ} (hp : 0 < p) (hq : 0 < q) (hline : p*a+q*b=N) :
    (lo < a ∧ a ≤ hi ∧ lo < b ∧ b ≤ hi) ↔
      a ∈ Ico (lower N q lo hi p) (upper N q lo hi p) := by
  have hlow (ha : 0 < a) :
      (N-q*hi-1)/p+1 ≤ a ↔ b ≤ hi := by
    rw [show (N-q*hi-1)/p+1 ≤ a ↔ (N-q*hi-1)/p < a by omega,
      Nat.div_lt_iff_lt_mul hp, Nat.mul_comm a p]
    have hpa : 0 < p*a := Nat.mul_pos hp ha
    constructor
    · intro h
      exact Nat.le_of_mul_le_mul_left (show q*b ≤ q*hi by omega) hq
    · intro h
      have hb := Nat.mul_le_mul_left q h
      omega
  have hhi (ha : 0 < a) :
      a < (N-q*(lo+1))/p+1 ↔ lo < b := by
    rw [show a < (N-q*(lo+1))/p+1 ↔ a ≤ (N-q*(lo+1))/p by omega,
      Nat.le_div_iff_mul_le hp, Nat.mul_comm a p]
    have hpa : 0 < p*a := Nat.mul_pos hp ha
    constructor
    · intro h
      exact Nat.le_of_mul_le_mul_left (show q*(lo+1) ≤ q*b by omega) hq
    · intro h
      have hb := Nat.mul_le_mul_left q (show lo+1 ≤ b by omega)
      omega
  simp only [mem_Ico,lower,upper,max_le_iff,lt_min_iff]
  constructor
  · rintro ⟨hlo,ha,hl,hb⟩
    exact ⟨⟨by omega,(hlow (by omega)).mpr hb⟩,⟨by omega,(hhi (by omega)).mpr hl⟩⟩
  · rintro ⟨⟨hlo,h₁⟩,⟨ha,h₂⟩⟩
    exact ⟨by omega,by omega,(hhi (by omega)).mp h₂,(hlow (by omega)).mp h₁⟩

private theorem div_antitone (P n : ℕ) (hP : 0 < P) :
    Antitone (fun j : ℕ => n/(P+j)) := by
  intro a b hab
  apply (Nat.le_div_iff_mul_le (by omega : 0 < P+a)).mpr
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left hab P)).trans (Nat.div_mul_le_self n _)

theorem lower_antitone (N q lo hi P : ℕ) (hP : 0 < P) :
    Antitone (fun j : ℕ => lower N q lo hi (P+j)) := by
  intro a b hab
  exact max_le_max le_rfl (Nat.add_le_add_right (div_antitone P _ hP hab) 1)

theorem upper_antitone (N q lo hi P : ℕ) (hP : 0 < P) :
    Antitone (fun j : ℕ => upper N q lo hi (P+j)) := by
  intro a b hab
  exact min_le_min le_rfl (Nat.add_le_add_right (div_antitone P _ hP hab) 1)

theorem window_budget (N q lo hi P L : ℕ) (hP : 0 < P) (hlo : lo ≤ N/P)
    (z : ℕ → ℂ) (hz : ∀ a, ‖z a‖ ≤ 1) :
    let l := fun p : ℕ => lower N q lo hi (P+p)
    let u := fun p : ℕ => upper N q lo hi (P+p)
    let w := fun p : ℕ => ∑ a ∈ Ico (l p) (u p), z a
    ‖w L‖+(∑ i ∈ range L,‖w (i+1)-w i‖) ≤ 3*((N/P:ℕ):ℝ)+3 := by
  dsimp only
  let l := fun p : ℕ => lower N q lo hi (P+p)
  let u := fun p : ℕ => upper N q lo hi (P+p)
  let X := N/P+1
  have hlX : l 0 ≤ X := by
    simp only [l,lower,Nat.add_zero,X,max_le_iff]
    exact ⟨Nat.add_le_add_right hlo _,Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _⟩
  have huX : u 0 ≤ X := by
    simp only [u,upper,Nat.add_zero,X]
    exact (min_le_right _ _).trans
      (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) _)
  have hul : u L ≤ X := (upper_antitone N q lo hi P hP (Nat.zero_le L)).trans huX
  have hw : ‖∑ a ∈ Ico (l L) (u L),z a‖ ≤ (X:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ Ico (l L) (u L),(1:ℝ) := sum_le_sum fun a _ => hz a
      _ ≤ X := by simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]; exact_mod_cast
                    (Nat.sub_le (u L) (l L)).trans hul
  have hv := B33MovingWindow.interval_variation z hz l u
    (lower_antitone N q lo hi P hP) (upper_antitone N q lo hi P hP) L
  dsimp only at hv
  have h₁ : (l 0:ℝ) ≤ X := by exact_mod_cast hlX
  have h₂ : (max (l 0) (u 0):ℝ) ≤ X := by exact_mod_cast max_le hlX huX
  have h₃ : 0 ≤ (l L:ℝ) := by positivity
  have h₄ : 0 ≤ (max (l L) (u L):ℝ) := by positivity
  change ‖∑ a ∈ Ico (l L) (u L),z a‖ +
    (∑ i ∈ range L,‖(∑ a ∈ Ico (l (i+1)) (u (i+1)),z a)-(∑ a ∈ Ico (l i) (u i),z a)‖)
      ≤ _
  suffices h : ‖∑ a ∈ Ico (l L) (u L),z a‖+
      (∑ i ∈ range L,‖(∑ a ∈ Ico (l (i+1)) (u (i+1)),z a)-(∑ a ∈ Ico (l i) (u i),z a)‖)
      ≤ 3*(X:ℝ) by
    simpa only [X,Nat.cast_add,Nat.cast_one,mul_add,mul_one] using h
  linarith

end B33MovingRow

end

section

namespace B33ZeroWindow

open Finset Filter Real ArithmeticFunction B33RHKernelMain
noncomputable section

def cutoff (n : ℕ) : ℕ := ⌈(n:ℝ)^(1/8192:ℝ)⌉₊

theorem cutoff_bound :
    ∀ᶠ n : ℕ in atTop, ((cutoff n^3:ℕ):ℝ) ≤ (n:ℝ)^(1/64:ℝ) := by
  have ht : ∀ᶠ x : ℝ in atTop, 8 ≤ x^((1/64:ℝ)-3/8192) :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/64:ℝ)-3/8192)).eventually_ge_atTop 8
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ht,
    eventually_ge_atTop (1:ℕ)] with n hn hn₁
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₁ : 1 ≤ (n:ℝ)^(1/8192:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn₁) (by norm_num)
  have hc : (cutoff n:ℝ) ≤ 2*(n:ℝ)^(1/8192:ℝ) := by
    have h := Nat.ceil_lt_add_one (a := (n:ℝ)^(1/8192:ℝ)) (by positivity)
    change (cutoff n:ℝ) < _ at h
    linarith
  calc
    _ = (cutoff n:ℝ)^3 := Nat.cast_pow _ _
    _ ≤ (2*(n:ℝ)^(1/8192:ℝ))^3 := pow_le_pow_left₀ (by positivity) hc 3
    _ = 8*(n:ℝ)^(3/8192:ℝ) := by
      rw [mul_pow,← Real.rpow_mul_natCast hp.le]
      norm_num
    _ ≤ (n:ℝ)^((1/64:ℝ)-3/8192)*(n:ℝ)^(3/8192:ℝ) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

def signedShiftZero (n p q len J : ℕ) : ℝ :=
  ∑ k ∈ Ico 1 J, ((J-k:ℕ):ℝ) *
    B33ZeroAssembly.signedZeroMode n p q (U n) (cutoff n) len (k:ℤ)

theorem signedShiftZero_all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p q len J : ℕ, q.Prime → U n < q →
      |signedShiftZero n p q len J| ≤ (J:ℝ)^2 * (((len:ℝ)/q)*(3^16/(L n)^A)) := by
  filter_upwards [B33ZeroAssembly.signedZeroMode_all_log_rates hRH A,cutoff_bound,
    eventually_ge_atTop (1:ℕ)] with n h hG hn
  intro p q len J hq hqU
  let E := ((len:ℝ)/q)*(3^16/(L n)^A)
  have hqu (d : ℕ) (hd : d ∈ Icc 1 (U n)) : q.Coprime d := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hdiv
    have hle := Nat.le_of_dvd (mem_Icc.mp hd).1 hdiv
    exact (not_le_of_gt hqU) (hle.trans (mem_Icc.mp hd).2)
  have hlog := Real.log_natCast_nonneg n
  have hEn : 0 ≤ E := by unfold E L; positivity
  unfold signedShiftZero
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k ∈ Ico 1 J, (J:ℝ)*E := by
      apply sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((J-k:ℕ):ℝ))]
      exact mul_le_mul (by exact_mod_cast Nat.sub_le J k) (h p q _ len (k:ℤ) hG hqu)
        (abs_nonneg _) (by positivity)
    _ = ((Ico 1 J).card:ℝ)*((J:ℝ)*E) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hcard : ((Ico 1 J).card:ℝ) ≤ J := by
        rw [Nat.card_Ico]
        exact_mod_cast Nat.sub_le J 1
      exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

theorem weighted_signedShiftZero_all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (S : Finset (ℕ × ℕ)) (len : ℕ × ℕ → ℕ)
    (w : ℕ × ℕ → ℝ) (J : ℕ),
      (∀ j ∈ S,j.2.Prime ∧ U n < j.2) → (∀ j ∈ S,0 ≤ w j) →
      |∑ j ∈ S,w j*signedShiftZero n j.1 j.2 (len j) J| ≤
        ((J:ℝ)^2*(3^16/(L n)^A))*(∑ j ∈ S,w j*((len j:ℝ)/j.2)) := by
  filter_upwards [signedShiftZero_all_log_rates hRH A] with n h
  intro S len w J hS hw
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ S,((J:ℝ)^2*(3^16/(L n)^A))*(w j*((len j:ℝ)/j.2)) := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (hw j hj)]
      exact (mul_le_mul_of_nonneg_left
        (h j.1 j.2 (len j) J (hS j hj).1 (hS j hj).2) (hw j hj)).trans_eq (by ring)
    _ = _ := (mul_sum ..).symm

def rowLength (n lo hi : ℕ) (j : ℕ × ℕ) : ℕ :=
  B33MovingRow.upper n j.2 lo hi j.1 - B33MovingRow.lower n j.2 lo hi j.1

private theorem rowLength_le {n lo hi P : ℕ} {j : ℕ × ℕ} (hP : 0 < P) (hp : P ≤ j.1) :
    rowLength n lo hi j ≤ n/P+1 := by
  apply (Nat.sub_le _ _).trans
  unfold B33MovingRow.upper
  apply (min_le_right _ _).trans
  apply Nat.add_le_add_right _ 1
  apply (Nat.div_le_div_right (Nat.sub_le _ _)).trans
  apply (Nat.le_div_iff_mul_le hP).mpr
  exact (Nat.mul_le_mul_left _ hp).trans (Nat.div_mul_le_self _ _)

private theorem marker_length_weight {n lo hi P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (hPn : P ≤ n) (S : Finset (ℕ × ℕ))
    (hS : S ⊆ (Ico P (P+P)).product (Ico Q (Q+Q))) (hq : ∀ j ∈ S,j.2 ≤ n) :
    (∑ j ∈ S,vonMangoldt j.2*((rowLength n lo hi j:ℝ)/j.2)) ≤ 2*(n:ℝ)*L n := by
  have hPr : (0:ℝ) < P := by exact_mod_cast hP
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  let K := L n*(((n:ℝ)/P+1)/Q)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsCard : (S.card:ℝ) ≤ (P:ℝ)*Q := by
    exact_mod_cast (card_le_card hS).trans_eq
      ((Finset.card_product (Ico P (P+P)) (Ico Q (Q+Q))).trans (by simp [Nat.card_Ico]))
  calc
    _ ≤ ∑ _j ∈ S,K := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hp₁,hq₁⟩ := Finset.mem_product.mp (hS hj)
      have hp := (mem_Ico.mp hp₁).1
      have hjQ := (mem_Ico.mp hq₁).1
      have hjq : 0 < j.2 := hQ.trans_le hjQ
      have hjpos : (0:ℝ) < j.2 := by exact_mod_cast hjq
      have hjn : (j.2:ℝ) ≤ n := by exact_mod_cast hq j hj
      have hlog : vonMangoldt j.2 ≤ L n :=
        (vonMangoldt_le_log.trans (Real.log_le_log hjpos hjn)).trans (by unfold L; linarith)
      have hlen : (rowLength n lo hi j:ℝ) ≤ (n:ℝ)/P+1 := by
        calc
          _ ≤ ((n/P:ℕ):ℝ)+1 := by exact_mod_cast rowLength_le hP hp
          _ ≤ _ := add_le_add Nat.cast_div_le le_rfl
      have hqR : (Q:ℝ) ≤ j.2 := by exact_mod_cast hjQ
      exact mul_le_mul hlog
        ((div_le_div_of_nonneg_right hlen (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hQr hqR)) (by positivity) hL
    _ = (S.card:ℝ)*K := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((P:ℝ)*Q)*K := mul_le_mul_of_nonneg_right hsCard hK
    _ = ((n:ℝ)+P)*L n := by dsimp [K]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by
        have hp : (P:ℝ) ≤ n := by exact_mod_cast hPn
        linarith) hL

theorem dyadic_signedShiftZero_all_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q lo hi J : ℕ) (S : Finset (ℕ × ℕ)),
      0 < P → 0 < Q → P ≤ n → S ⊆ (Ico P (P+P)).product (Ico Q (Q+Q)) →
      (∀ j ∈ S,j.2.Prime ∧ U n < j.2) → (∀ j ∈ S,j.2 ≤ n) →
      |∑ j ∈ S,vonMangoldt j.2*signedShiftZero n j.1 j.2 (rowLength n lo hi j) J| ≤
        ((2*3^16:ℝ)*(J:ℝ)^2*n)/(L n)^A := by
  filter_upwards [weighted_signedShiftZero_all_log_rates hRH (A+1),eventually_ge_atTop (1:ℕ)]
    with n h _
  intro P Q lo hi J S hP hQ hPn hbox hS hq
  have hlog := Real.log_natCast_nonneg n
  have hLn : 0 < L n := by unfold L; linarith
  apply (h S (rowLength n lo hi) (fun j => vonMangoldt j.2) J hS
    (fun j _ => vonMangoldt_nonneg)).trans
  apply (mul_le_mul_of_nonneg_left (marker_length_weight hP hQ hPn S hbox hq) (by positivity)).trans_eq
  rw [pow_succ]
  field_simp
  ring

def rowBox (n lo hi : ℕ) (j : ℕ × ℕ) : Finset ℤ :=
  (Ico (B33MovingRow.lower n j.2 lo hi j.1) (B33MovingRow.upper n j.2 lo hi j.1)).image
    (fun a : ℕ => (a:ℤ))

theorem rowBox_card (n lo hi : ℕ) (j : ℕ × ℕ) : (rowBox n lo hi j).card = rowLength n lo hi j := by
  rw [rowBox,card_image_of_injOn (fun _ _ _ _ h => Int.ofNat_inj.mp h),Nat.card_Ico]
  rfl

def weightedWindow (S : Finset (ℕ × ℕ)) (J : ℕ) (f : ℕ × ℕ → ℕ → ℂ) : ℂ :=
  ∑ j ∈ S, (vonMangoldt j.2:ℂ) * ∑ k ∈ Ico 1 J, ((J-k:ℕ):ℂ)*f j k

def smoothedWindow (n lo hi J K : ℕ) (S : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℕ) : ℂ :=
  weightedWindow S J (fun j k =>
    B33ZeroAssembly.signedSmoothed n j.1 j.2 (U n) (cutoff n) k (rowBox n lo hi j) (W j) K)

def nonzeroWindow (n lo hi J K : ℕ) (S : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℕ) : ℂ :=
  weightedWindow S J (fun j k =>
    B33ZeroAssembly.signedNonzero n j.1 j.2 (U n) (cutoff n) k (rowBox n lo hi j) (W j) K)

theorem smoothedWindow_split (n lo hi J K : ℕ) (S : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℕ)
    (hS : ∀ j ∈ S, j.2.Prime ∧ U n < j.2 ∧ j.1.Coprime j.2 ∧ j.1.Coprime n)
    (hW : ∀ j ∈ S,0 < W j) :
    smoothedWindow n lo hi J K S W =
      ((∑ j ∈ S,vonMangoldt j.2*signedShiftZero n j.1 j.2 (rowLength n lo hi j) J : ℝ):ℂ) +
        nonzeroWindow n lo hi J K S W := by
  unfold smoothedWindow nonzeroWindow weightedWindow signedShiftZero
  push_cast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [← mul_add,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← mul_add, ← rowBox_card]
  obtain ⟨hp,hU,hpq,hpn⟩ := hS j hj
  have hqu (d : ℕ) (hd : d ∈ Icc 1 (U n)) : j.2.Coprime d := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hdiv
    have hle := Nat.le_of_dvd (mem_Icc.mp hd).1 hdiv
    exact (not_le_of_gt hU) (hle.trans (mem_Icc.mp hd).2)
  rw [B33ZeroAssembly.signedSmoothed_split (rowBox n lo hi j) (W j) K (hW j hj)
    hp.pos hpq (by simpa only [Int.natAbs_natCast] using hpn) hqu]

theorem smoothedWindow_sub_nonzero (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P Q lo hi J K : ℕ) (S : Finset (ℕ × ℕ)) (W : ℕ × ℕ → ℕ),
      0 < P → 0 < Q → P ≤ n → S ⊆ (Ico P (P+P)).product (Ico Q (Q+Q)) →
      (∀ j ∈ S,j.2.Prime ∧ U n < j.2 ∧ j.1.Coprime j.2 ∧ j.1.Coprime n) →
      (∀ j ∈ S,j.2 ≤ n) → (∀ j ∈ S,0 < W j) →
      ‖smoothedWindow n lo hi J K S W-nonzeroWindow n lo hi J K S W‖ ≤
        ((2*3^16:ℝ)*(J:ℝ)^2*n)/(L n)^A := by
  filter_upwards [dyadic_signedShiftZero_all_log_rates hRH A] with n h
  intro P Q lo hi J K S W hP hQ hPn hbox hS hq hW
  rw [smoothedWindow_split n lo hi J K S W hS hW,add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs]
  exact h P Q lo hi J S hP hQ hPn hbox (fun j hj => ⟨(hS j hj).1,(hS j hj).2.1⟩) hq

end
end B33ZeroWindow

end

section

namespace B33ScaleLoss

open Finset Real B33RHKernelMain
noncomputable section

def divisorFactor (D : ℝ) (n : ℕ) : ℝ :=
  4*D^2*(n:ℝ)^(4/65536:ℝ)*L n

def lossConstant (D : ℝ) : ℝ := 8*(4097:ℝ)^3*D^5

theorem divisor_root_constant (K : ℕ) (hK : 0 < K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℕ, 0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^(1/(K:ℝ)) := by
  obtain ⟨C,hC,hdiv⟩ := B33Input.HalfW.divisorPower K hK
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hE : 0 ≤ 1/(K:ℝ) := by positivity
  refine ⟨C^(1/(K:ℝ)),Real.one_le_rpow hC hE,?_⟩
  intro t ht
  have h := Real.rpow_le_rpow (by positivity) (hdiv t ht) hE
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity),
    show (K:ℝ)*(1/(K:ℝ))=1 by field_simp,Real.rpow_one] at h
  exact h

theorem divisor_power_constant :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ t : ℕ, 0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^(1/65536:ℝ) := by
  simpa only [Nat.cast_ofNat] using divisor_root_constant 65536 (by decide)

theorem U_bound {n : ℕ} : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)

theorem U_le {n : ℕ} (hn : 1 ≤ n) : U n ≤ n := by
  exact_mod_cast (U_bound (n := n)).trans
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

theorem factor_nonneg (D : ℝ) (n : ℕ) : 0 ≤ divisorFactor D n := by
  unfold divisorFactor L
  have := Real.log_natCast_nonneg n
  positivity

theorem factor_bound {D : ℝ} (hD : 1 ≤ D)
    (hτ : ∀ t : ℕ,0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^(1/65536:ℝ))
    {n q e g : ℕ} (hn : 1 ≤ n) (hq : 0 < q) (hqn : q ≤ n)
    (he : e ∈ Icc 1 (U n)) (hg : g ∈ Icc 1 (U n)) :
    let c := q*(e.lcm g)
    (3+2*Real.log c)*(c.divisors.card:ℝ)^2 ≤ divisorFactor D n := by
  dsimp only
  let c := q*(e.lcm g)
  let x := (n:ℝ)
  have hx₀ : 0 < x := by
    dsimp [x]
    exact_mod_cast (show 0 < n by omega)
  have hx₁ : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast hn
  have hd₀ : 0 ≤ D := (by norm_num : (0:ℝ) ≤ 1).trans hD
  have hc₀ : 0 < c := Nat.mul_pos hq (Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (Nat.ne_of_gt (mem_Icc.mp he).1) (Nat.ne_of_gt (mem_Icc.mp hg).1)))
  have hcr : (0:ℝ) < c := by exact_mod_cast hc₀
  have hU2 : (U n)^2 ≤ n := by
    have h : (U n:ℝ)^2 ≤ x^(1/8:ℝ) := by
      refine (pow_le_pow_left₀ (by positivity) (U_bound (n := n)) 2).trans_eq ?_
      rw [← Real.rpow_mul_natCast hx₀.le]
      norm_num
    have h' := h.trans (Real.rpow_le_self_of_one_le hx₁ (by norm_num))
    dsimp [x] at h'
    exact_mod_cast h'
  have hcn : c ≤ n^2 := by
    have hB : e.lcm g ≤ e*g := Nat.le_of_dvd
      (Nat.mul_pos (mem_Icc.mp he).1 (mem_Icc.mp hg).1) (Nat.lcm_dvd_mul _ _)
    have hb' : e*g ≤ (U n)^2 := by rw [pow_two]; exact Nat.mul_le_mul (mem_Icc.mp he).2 (mem_Icc.mp hg).2
    change q*(e.lcm g) ≤ n^2
    rw [pow_two]
    exact Nat.mul_le_mul hqn (hB.trans (hb'.trans hU2))
  have hcn' : (c:ℝ) ≤ x^2 := by
    dsimp only [x]
    exact_mod_cast hcn
  have hlog : (3+2*Real.log c) ≤ 4*L n := by
    have h := Real.log_le_log hcr hcn'
    rw [Real.log_pow] at h
    unfold L
    dsimp [x] at h
    linarith
  have hτc : (c.divisors.card:ℝ) ≤ D*x^(2/65536:ℝ) := by
    apply (hτ c hc₀).trans
    apply mul_le_mul_of_nonneg_left _ hd₀
    rw [show (2/65536:ℝ)=(↑(2:ℕ):ℝ)*(1/65536:ℝ) by norm_num, Real.rpow_natCast_mul hx₀.le]
    exact Real.rpow_le_rpow hcr.le hcn' (by norm_num)
  have hτc2 : (c.divisors.card:ℝ)^2 ≤ D^2*x^(4/65536:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) hτc 2).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast hx₀.le]
    norm_num
  have hL : 0 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  exact (mul_le_mul hlog hτc2 (by positivity) (by positivity)).trans_eq
    (by dsimp only [divisorFactor,x]; ring)

theorem total_loss {D : ℝ} (hD : 1 ≤ D)
    (hτ : ∀ t : ℕ, 0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^(1/65536:ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    (n.divisors.card:ℝ)^3*divisorFactor D n*(1+(harmonic (U n):ℝ))*L n ≤
      lossConstant D*(n:ℝ)^(1/1024:ℝ) := by
  let x := (n:ℝ)
  have hn₀ : 0 < n := by omega
  have hx₀ : 0 < x := by
    dsimp [x]
    exact_mod_cast hn₀
  have hx₁ : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast hn
  have hd₀ : 0 ≤ D := (by norm_num : (0:ℝ) ≤ 1).trans hD
  have hL₀ : 1 ≤ L n := by unfold L; linarith [Real.log_natCast_nonneg n]
  have hL : L n ≤ 4097*x^(1/4096:ℝ) := by
    have h := Real.log_le_rpow_div hx₀.le (by norm_num : (0:ℝ) < 1/4096)
    have h₁ := Real.one_le_rpow hx₁ (by norm_num : (0:ℝ) ≤ 1/4096)
    unfold L
    dsimp only [x] at h h₁ ⊢
    linarith only [h,h₁]
  have hh : 1+(harmonic (U n):ℝ) ≤ 2*L n := by
    have h := (B33DivisorMoment.real_harmonic_mono (U_le hn)).trans (harmonic_le_one_add_log n)
    unfold L at hL₀ ⊢
    linarith only [h,hL₀]
  have hτ3 : (n.divisors.card:ℝ)^3 ≤ D^3*x^(3/65536:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) (hτ n hn₀) 3).trans_eq
    rw [mul_pow,← Real.rpow_mul_natCast hx₀.le]
    norm_num
  have hF : 0 ≤ divisorFactor D n := factor_nonneg D n
  have hH := B33DivisorMoment.real_harmonic_nonneg (U n)
  calc
    _ ≤ (D^3*x^(3/65536:ℝ))*divisorFactor D n*(2*L n)*L n := by gcongr
    _ = 8*D^5*x^(7/65536:ℝ)*(L n)^3 := by
      dsimp only [divisorFactor,x]
      rw [show (7/65536:ℝ)=(3/65536:ℝ)+4/65536 by norm_num,Real.rpow_add (by exact_mod_cast hn₀)]
      ring
    _ ≤ 8*D^5*x^(7/65536:ℝ)*(4097*x^(1/4096:ℝ))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hL 3) (by positivity)
    _ = lossConstant D*x^(55/65536:ℝ) := by
      rw [mul_pow,← Real.rpow_mul_natCast hx₀.le]
      rw [show (55/65536:ℝ)=(7/65536:ℝ)+(1/4096:ℝ)*3 by norm_num,Real.rpow_add hx₀]
      dsimp [lossConstant]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)) (by unfold lossConstant; positivity)

end
end B33ScaleLoss

end

section

namespace B33ActualSmoothingEdge

open Finset Real B33ZeroAssembly B33RawPointBudget B33ZeroWindow
open scoped Classical
noncomputable section

private theorem marker_not_dvd {m n : ℕ} (hm : 1 < m) (h : m.Coprime n) :
    ¬ (m:ℤ) ∣ (n:ℤ) := by
  intro hd
  have hdn : m ∣ n := by exact_mod_cast hd
  have hdm := Nat.dvd_gcd (dvd_refl m) hdn
  rw [h.gcd_eq_one] at hdm
  have : m = 1 := Nat.dvd_one.mp hdm
  omega

private theorem coordinates_ne_zero {n p q : ℕ} {a b k : ℤ} (hp : 1 < p) (hq : 1 < q)
    (hpN : p.Coprime n) (hqN : q.Coprime n) (h : (p:ℤ)*a+q*b=n) :
    a ≠ 0 ∧ b ≠ 0 ∧ a+q*k ≠ 0 ∧ b-p*k ≠ 0 := by
  have hq' := marker_not_dvd hq hqN
  have hp' := marker_not_dvd hp hpN
  have hshift : (p:ℤ)*(a+q*k)+q*(b-p*k)=n := by linear_combination h
  refine ⟨?_,?_,?_,?_⟩
  · intro ha
    exact hq' ⟨b,by simpa [ha] using h.symm⟩
  · intro hb
    exact hp' ⟨a,by simpa [hb] using h.symm⟩
  · intro ha
    exact hq' ⟨b-p*k,by simpa [ha] using hshift.symm⟩
  · intro hb
    exact hp' ⟨a+q*k,by simpa [hb] using hshift.symm⟩

private theorem coordinates_le {n p q k : ℕ} {a b : ℤ}
    (hn : 8 ≤ n) (hpn : p ≤ n) (hqn : q ≤ n) (hkn : k ≤ n) (hq : 0 < q)
    (ha : 0 ≤ a) (ha' : a ≤ 5*(n:ℤ)) (h : (p:ℤ)*a+q*b=n) :
    a.natAbs ≤ n^3 ∧ b.natAbs ≤ n^3 ∧ (a+q*(k:ℤ)).natAbs ≤ n^3 ∧
      (b-p*(k:ℤ)).natAbs ≤ n^3 := by
  let x := (n:ℤ)
  have hx : 0 ≤ x := by positivity
  have hx₈ : 8 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hp₀ : (0:ℤ) ≤ p := by positivity
  have hq₁ : (1:ℤ) ≤ q := by exact_mod_cast hq
  have hp' : (p:ℤ) ≤ x := by dsimp [x]; exact_mod_cast hpn
  have hq' : (q:ℤ) ≤ x := by dsimp [x]; exact_mod_cast hqn
  have hk' : (k:ℤ) ≤ x := by dsimp [x]; exact_mod_cast hkn
  have hk₀ : (0:ℤ) ≤ k := by positivity
  have hpka : (p:ℤ)*a ≤ x*(5*x) := mul_le_mul hp' ha' ha hx
  have hpk : (p:ℤ)*k ≤ x*x := mul_le_mul hp' hk' hk₀ hx
  have hqk : (q:ℤ)*k ≤ x*x := mul_le_mul hq' hk' hk₀ hx
  have hba : |b| ≤ x+5*x^2 := by
    calc
      |b| ≤ (q:ℤ)*|b| := le_mul_of_one_le_left (abs_nonneg _) hq₁
      _ = |(q:ℤ)*b| := by rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ q by positivity)]
      _ ≤ x+(p:ℤ)*a := by
        rw [show (q:ℤ)*b=x-(p:ℤ)*a by dsimp [x]; linarith]
        simpa only [abs_of_nonneg hx,abs_of_nonneg (mul_nonneg hp₀ ha)] using abs_sub x ((p:ℤ)*a)
      _ ≤ _ := by nlinarith only [hpka]
  have hbig : 8*x^2 ≤ x^3 := by
    have h := mul_le_mul_of_nonneg_right hx₈ (sq_nonneg x)
    nlinarith only [h]
  have hxq : x ≤ x^2 := by nlinarith [mul_nonneg hx (show 0 ≤ x-1 by omega)]
  have cap (z : ℤ) (hz : |z| ≤ x^3) : z.natAbs ≤ n^3 := by
    rw [←Int.natCast_natAbs] at hz
    dsimp only [x] at hz
    exact_mod_cast hz
  refine ⟨cap a ?_,cap b ?_,cap (a+q*(k:ℤ)) ?_,cap (b-p*(k:ℤ)) ?_⟩
  · rw [abs_of_nonneg ha]
    nlinarith only [ha',hxq,hbig,sq_nonneg x]
  · nlinarith only [hba,hxq,hbig,sq_nonneg x]
  · rw [abs_of_nonneg (by positivity)]
    nlinarith only [ha',hqk,hxq,hbig,sq_nonneg x]
  · have htri := abs_sub b ((p:ℤ)*k)
    rw [abs_of_nonneg (by positivity : 0 ≤ (p:ℤ)*k)] at htri
    nlinarith only [htri,hba,hpk,hxq,hbig,sq_nonneg x]

def pointCap (D : ℝ) (n : ℕ) : ℝ := D^4*(n:ℝ)^(12/65536:ℝ)

theorem pointCap_nonneg (D : ℝ) (n : ℕ) : 0 ≤ pointCap D n := by unfold pointCap; positivity

theorem pointWith_bound (cut : ℕ → ℕ → ℕ → ℕ → Prop) {n p q k U : ℕ} {a : ℤ}
    (hn : 8 ≤ n) (hp : 1 < p) (hq : 1 < q) (hpN : p.Coprime n) (hqN : q.Coprime n)
    (hpn : p ≤ n) (hqn : q ≤ n) (hkn : k ≤ n) (ha : 0 ≤ a) (ha' : a ≤ 5*(n:ℤ))
    {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 ≤ δ)
    (hτ : ∀ t : ℕ,0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^δ) :
    ‖pointWith cut n p q U k a‖ ≤ D^4*(n:ℝ)^(12*δ) := by
  by_cases hrow : ∃ b : ℤ,(p:ℤ)*a+q*b=n
  · obtain ⟨b,hb⟩ := hrow
    have hq₀ : 0 < q := by omega
    obtain ⟨ha₀,hb₀,hc₀,hd₀⟩ := coordinates_ne_zero hp hq hpN hqN (k := (k:ℤ)) hb
    obtain ⟨hA,hB,hC,hD'⟩ := coordinates_le hn hpn hqn hkn hq₀ ha ha' hb
    let E := D*(n:ℝ)^(3*δ)
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have ht (v : ℤ) (hv : v ≠ 0) (hv₁ : v.natAbs ≤ n^3) :
        (v.natAbs.divisors.card:ℝ) ≤ E := by
      have hV : 0 < v.natAbs := Nat.pos_of_ne_zero (fun hh => hv (Int.natAbs_eq_zero.mp hh))
      have hVR : (v.natAbs:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast hv₁
      have hnR : (0:ℝ) ≤ n := by positivity
      apply (hτ _ hV).trans
      dsimp [E]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [show 3*δ=(↑(3:ℕ):ℝ)*δ by norm_num,Real.rpow_natCast_mul hnR]
      exact Real.rpow_le_rpow (by positivity) hVR hδ
    apply (pointWith_norm cut hq₀ hb ha₀ hb₀ hc₀ hd₀).trans
    calc
      _ ≤ E*E*E*E := by
        gcongr
        · exact ht b hb₀ hB
        · exact ht _ hc₀ hC
        · exact ht _ hd₀ hD'
        · exact ht a ha₀ hA
      _ = _ := by
        calc
          _ = E^4 := by ring
          _ = _ := by
            unfold E
            rw [mul_pow,←Real.rpow_mul_natCast (by positivity)]
            congr 2
            push_cast
            ring
  · rw [pointWith_off_row cut hrow,norm_zero]
    positivity

theorem rowBox_eq (n lo hi p q : ℕ) :
    rowBox n lo hi (p,q) = Ico (B33MovingRow.lower n q lo hi p:ℤ) (B33MovingRow.upper n q lo hi p:ℤ) := by
  ext a
  simp only [rowBox,mem_image,mem_Ico]
  constructor
  · rintro ⟨b,⟨hl,hh⟩,rfl⟩
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hh⟩
  · intro ha
    have ha₀ : 0 ≤ a := (show (0:ℤ) ≤ B33MovingRow.lower n q lo hi p by positivity).trans ha.1
    have he := Int.toNat_of_nonneg ha₀
    exact ⟨a.toNat,⟨by exact_mod_cast (show (B33MovingRow.lower n q lo hi p:ℤ) ≤ a.toNat by
        rw [he]; exact ha.1),
      by exact_mod_cast (show (a.toNat:ℤ) < B33MovingRow.upper n q lo hi p by
        rw [he]; exact ha.2)⟩,he⟩

def rawRow (n lo hi p q U G k : ℕ) : ℂ :=
  ∑ a ∈ rowBox n lo hi (p,q), signedPoint n p q U G k a

theorem rawRow_error {n lo hi p q U G k W : ℕ}
    (hn : 8 ≤ n) (hp : 1 < p) (hq : 1 < q) (hpN : p.Coprime n) (hqN : q.Coprime n)
    (hpq : p.Coprime q) (hpn : p ≤ n) (hqn : q ≤ n) (hkn : k ≤ n) (hhi : hi ≤ n)
    (hW : 0 < W) (hWn : W ≤ n)
    {D : ℝ} (hD : 1 ≤ D)
    (hτ : ∀ t : ℕ,0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^(1/65536:ℝ)) :
    ‖signedSmoothed n p q U G k (rowBox n lo hi (p,q)) W 3-rawRow n lo hi p q U G k‖ ≤
      2*(3*(W:ℝ)/q+1)*pointCap D n := by
  unfold rawRow
  rw [signedSmoothed_average,rowBox_eq]
  let l := (B33MovingRow.lower n q lo hi p:ℤ)
  let h := (B33MovingRow.upper n q lo hi p:ℤ)
  let r := Nat.gcdA p q*(n:ℤ)
  by_cases hle : l ≤ h
  · apply B33SmoothingEdges.average_error _ (r := r) hle hW 3 (by omega : 0 < q)
      (pointCap_nonneg D n) (fun _ ha => signedPoint_supported hpq ha)
    intro a ha
    have ha₀ : 0 ≤ a := (show 0 ≤ l by positivity).trans (mem_Ico.mp ha).1
    have hH : h ≤ (hi:ℤ)+1 := by
      dsimp only [h]
      exact_mod_cast (show B33MovingRow.upper n q lo hi p ≤ hi+1 by
        unfold B33MovingRow.upper; exact min_le_left _ _)
    have hhi' : (hi:ℤ) ≤ n := by exact_mod_cast hhi
    have hWn' : (W:ℤ) ≤ n := by exact_mod_cast hWn
    have hn' : (8:ℤ) ≤ n := by exact_mod_cast hn
    have h := pointWith_bound (B33ZeroCompatibility.closeTags G) (U := U) hn hp hq hpN hqN hpn hqn hkn ha₀
      (by have he := (mem_Ico.mp ha).2; omega) hD (by norm_num : (0:ℝ) ≤ 1/65536) hτ
    simpa only [signedPoint,pointCap,show 12*(1/65536:ℝ)=12/65536 by norm_num] using h
  · have he : Ico l h = ∅ := Ico_eq_empty_of_le (le_of_not_ge hle)
    change ‖(∑ t : Fin 3 → Fin W,∑ a ∈ Ico l h,_)/(W:ℂ)^3 - ∑ a ∈ Ico l h,_‖ ≤ _
    rw [he]
    simp only [sum_empty,sum_const_zero,zero_div,sub_zero,norm_zero]
    have := pointCap_nonneg D n
    positivity

end
end B33ActualSmoothingEdge

end

section

namespace B33LargeTagRow

open Finset ArithmeticFunction Real B33ZeroAssembly B33TaggedRowTransform B33ZeroCompatibility
open B33ZeroWindow B33LargeTagCount B33LargeTagLocalization B33ActualSmoothingEdge
open scoped Classical
noncomputable section

def largePoint (N k a : ℤ) (p q U G : ℕ) : ℂ :=
  pointWith (fun d e f g => ¬ closeTags G d e f g) N p q U k a

def largeRow (n lo hi p q U G k : ℕ) : ℂ :=
  ∑ a ∈ rowBox n lo hi (p,q), largePoint n k a p q U G

private theorem no_divide {q n : ℕ} (hq : 1 < q) (hqN : q.Coprime n) : ¬ (q:ℤ) ∣ (n:ℤ) := by
  intro hd
  have hd' : q ∣ n := by exact_mod_cast hd
  have hh := Nat.dvd_gcd (dvd_refl q) hd'
  rw [hqN.gcd_eq_one] at hh
  have := Nat.dvd_one.mp hh
  omega

private theorem targets_ne {n p q k : ℕ} (hq : 1 < q) (hqN : q.Coprime n) :
    (n:ℤ)-(p:ℤ)*q*k ≠ 0 ∧ (n:ℤ)+(p:ℤ)*q*k ≠ 0 := by
  constructor
  · intro h
    exact no_divide hq hqN ⟨(p:ℤ)*k,by linear_combination h⟩
  · intro h
    exact no_divide hq hqN ⟨-(p:ℤ)*k,by linear_combination h⟩

private theorem targets_size {n p q k : ℕ} (hn : 8 ≤ n) (hp : p ≤ n) (hq : q ≤ n) (hk : k ≤ n) :
    ((n:ℤ)-(p:ℤ)*q*k).natAbs ≤ n^4 ∧ ((n:ℤ)+(p:ℤ)*q*k).natAbs ≤ n^4 := by
  have hnR : (8:ℤ) ≤ n := by exact_mod_cast hn
  have hmul : (p:ℤ)*q*k ≤ (n:ℤ)^3 := by
    exact_mod_cast (show p*q*k ≤ n^3 from by rw [pow_succ,pow_two]; gcongr)
  have hmul₀ : (0:ℤ) ≤ (p:ℤ)*q*k := by positivity
  have hn₀ : (0:ℤ) ≤ n := by positivity
  have hn3 : (n:ℤ) ≤ (n:ℤ)^3 := by
    calc
      (n:ℤ) = (n:ℤ)*1 := by ring
      _ ≤ (n:ℤ)*(n:ℤ)^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by omega)) hn₀
      _ = _ := by ring
  have hn4 : 2*(n:ℤ)^3 ≤ (n:ℤ)^4 := by
    calc
      _ ≤ (n:ℤ)*(n:ℤ)^3 := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      _ = _ := by ring
  have h (z : ℤ) (hz : |z| ≤ (n:ℤ)^4) : z.natAbs ≤ n^4 := by
    rw [←Int.natCast_natAbs] at hz
    exact_mod_cast hz
  have hminus := abs_sub (n:ℤ) ((p:ℤ)*q*k)
  rw [abs_of_nonneg hn₀,abs_of_nonneg hmul₀] at hminus
  have hplus : (0:ℤ) ≤ (n:ℤ)+(p:ℤ)*q*k := by positivity
  exact ⟨h _ (by linarith only [hminus,hn3,hn4,hmul]),
    h _ (by rw [abs_of_nonneg hplus]; linarith only [hn3,hn4,hmul])⟩

private theorem candidate_budget {n p q k G : ℕ} (hn : 8 ≤ n) (hp : p ≤ n) (hq : q ≤ n)
    (hk : k ≤ n) (hk₀ : 0 < k) (hq₁ : 1 < q) (hqN : q.Coprime n)
    {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 ≤ δ)
    (hτ : ∀ t : ℕ,0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^δ) :
    ((candidates n k p q G).card:ℝ) ≤ 4*D*(n:ℝ)^(4*δ) := by
  obtain ⟨hminus,hplus⟩ := targets_ne (p := p) (k := k) hq₁ hqN
  obtain ⟨hm,hp'⟩ := targets_size hn hp hq hk
  have hn₀ : (0:ℤ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk₁ : (0:ℤ) < k := by exact_mod_cast hk₀
  have hn₄ : n ≤ n^4 := by
    calc
      n = n*1 := by simp
      _ ≤ n*n^3 := Nat.mul_le_mul_left _ (one_le_pow₀ (by omega))
      _ = _ := by ring
  have root (v : ℤ) (hv : v ≠ 0) (hsize : v.natAbs ≤ n^4) :
      (v.natAbs.divisors.card:ℝ) ≤ D*(n:ℝ)^(4*δ) := by
    have hpos : 0 < v.natAbs := Nat.pos_of_ne_zero (fun h => hv (Int.natAbs_eq_zero.mp h))
    have hr : (v.natAbs:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast hsize
    apply (hτ _ hpos).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [show 4*δ=(↑(4:ℕ):ℝ)*δ by norm_num,Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hr hδ
  have hdom := candidates_card (n:ℤ) (k:ℤ) p q G
  have hdomR : ((candidates n k p q G).card:ℝ) ≤
      ((k:ℤ).natAbs.divisors.card:ℝ)+(n:ℤ).natAbs.divisors.card+
        ((n:ℤ)-(p:ℤ)*q*k).natAbs.divisors.card+((n:ℤ)+(p:ℤ)*q*k).natAbs.divisors.card := by
    exact_mod_cast hdom
  have h₁ := root (k:ℤ) hk₁.ne' (by simpa only [Int.natAbs_natCast] using hk.trans hn₄)
  have h₂ := root (n:ℤ) hn₀.ne' (by simpa only [Int.natAbs_natCast] using hn₄)
  have h₃ := root _ hminus hm
  have h₄ := root _ hplus hp'
  linarith only [hdomR,h₁,h₂,h₃,h₄]

private theorem largePoint_vanish {n p q U G k T : ℕ} {a : ℤ} (ha : a ∈ Ico (0:ℤ) (0+(T:ℤ)))
    (hn : 0 < n) (hq : 1 < q) (hqN : q.Coprime n) (hqd : ∀ j,0 < j → j ≤ U → q.Coprime j)
    (hpN : p.Coprime n) (hk : 0 < k) (hs : a ∉ covered n k 0 p q G T) :
    largePoint n k a p q U G = 0 := by
  obtain ⟨hm,hp⟩ := targets_ne (p := p) (k := k) hq hqN
  have hn' : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k:ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold largePoint pointWith
  refine sum_eq_zero fun e _ => sum_eq_zero fun f hf => sum_eq_zero fun g _ => sum_eq_zero fun d hd => ?_
  split_ifs with h
  · obtain ⟨hbad,b,hrow,ht⟩ := h
    have hpN' : p.Coprime (n:ℤ).natAbs := by simpa only [Int.natAbs_natCast] using hpN
    obtain ⟨s,hGs,hline,hsd⟩ := large_tag_support hpN' hqd (mem_Icc.mp hd).1 (mem_Icc.mp hf).1
      (mem_Icc.mp hd).2 (mem_Icc.mp hf).2 hrow ht hbad
    exact (hs (mem_biUnion.mpr ⟨s,mem_candidates hGs hk' hn' hm hp hsd,
      mem_filter.mpr ⟨ha,b,hrow,hline⟩⟩)).elim
  · rfl

private theorem rowBox_subset {n lo hi p q P : ℕ} (hP : 0 < P) (hPp : P ≤ p) :
    rowBox n lo hi (p,q) ⊆ Ico (0:ℤ) (0+((n/P+1:ℕ):ℤ)) := by
  rw [rowBox_eq]
  intro a ha
  apply mem_Ico.mpr
  have hdiv : n/p ≤ n/P := Nat.div_le_div_left hPp hP
  have hu : B33MovingRow.upper n q lo hi p ≤ n/P+1 := by
    unfold B33MovingRow.upper
    exact (min_le_right _ _).trans (Nat.add_le_add_right
      ((Nat.div_le_div_right (Nat.sub_le _ _)).trans hdiv) _)
  have huR : (B33MovingRow.upper n q lo hi p:ℤ) ≤ (n/P+1:ℕ) := by exact_mod_cast hu
  exact ⟨(by positivity : (0:ℤ) ≤ B33MovingRow.lower n q lo hi p).trans (mem_Ico.mp ha).1,
    by simpa only [zero_add] using (mem_Ico.mp ha).2.trans_le huR⟩

set_option maxHeartbeats 800000 in
theorem largeRow_bound {n lo hi p q U G k P : ℕ}
    (hn : 8 ≤ n) (hp : 1 < p) (hq : q.Prime) (hpN : p.Coprime n) (hqN : q.Coprime n)
    (hpq : p.Coprime q) (hqu : U < q) (hpn : p ≤ n) (hqn : q ≤ n) (hkn : k ≤ n) (hk : 0 < k)
    (hhi : hi ≤ n) (hG : 0 < G) (hP : 0 < P) (hPp : P ≤ p)
    {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 ≤ δ)
    (hτ : ∀ t : ℕ,0 < t → (t.divisors.card:ℝ) ≤ D*(t:ℝ)^δ) :
    ‖largeRow n lo hi p q U G k‖ ≤
      (16*D^5)*(n:ℝ)^(16*δ)*((((n/P+1:ℕ):ℝ))/((q:ℝ)*G)+1) := by
  let T := n/P+1
  let A := rowBox n lo hi (p,q)
  let B := covered n k 0 p q G T
  let F := A.filter (fun a => a ∈ B)
  let M := D^4*(n:ℝ)^(12*δ)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hqd (j : ℕ) (hj₀ : 0 < j) (hj : j ≤ U) : q.Coprime j := hq.coprime_iff_not_dvd.mpr (fun hd => by
    have hqj := Nat.le_of_dvd hj₀ hd
    omega)
  have hv (a : ℤ) (ha : a ∈ A) (hb : a ∉ F) : largePoint n k a p q U G = 0 :=
    largePoint_vanish (rowBox_subset hP hPp ha) (by omega) hq.one_lt hqN hqd hpN hk
      (fun h => hb (mem_filter.mpr ⟨ha,h⟩))
  have he : (∑ a ∈ F,largePoint n k a p q U G) = largeRow n lo hi p q U G k :=
    sum_subset (filter_subset _ _) hv
  have hw (a : ℤ) (ha : a ∈ F) : ‖largePoint n k a p q U G‖ ≤ M := by
    have ha' : a ∈ rowBox n lo hi (p,q) := (mem_filter.mp ha).1
    rw [rowBox_eq] at ha'
    have ha₀ : 0 ≤ a := (by positivity : (0:ℤ) ≤ B33MovingRow.lower n q lo hi p).trans (mem_Ico.mp ha').1
    have ha₁ := (mem_Ico.mp ha').2
    have hm : (B33MovingRow.upper n q lo hi p:ℤ) ≤ (hi:ℤ)+1 := by
      exact_mod_cast (show B33MovingRow.upper n q lo hi p ≤ hi+1 from min_le_left _ _)
    have hhiR : (hi:ℤ) ≤ n := by exact_mod_cast hhi
    exact pointWith_bound _ hn hp hq.one_lt hpN hqN hpn hqn hkn ha₀ (by omega) hD hδ hτ
  have hF : (F.card:ℝ) ≤ B.card := by exact_mod_cast card_le_card (fun _ ha => (mem_filter.mp ha).2)
  have hcount := covered_card (n:ℤ) (k:ℤ) 0 p q G T hq.pos hG hpq
  have hd := candidate_budget (G := G) hn hpn hqn hkn hk hq.one_lt hqN hD hδ hτ
  let R := (T:ℝ)/((q:ℝ)*G)+1
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  rw [←he]
  calc
    _ ≤ ∑ a ∈ F, ‖largePoint n k a p q U G‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ F,M := sum_le_sum hw
    _ = (F.card:ℝ)*M := by simp
    _ ≤ (4*D*(n:ℝ)^(4*δ))*(4*R)*M :=
      mul_le_mul_of_nonneg_right (hF.trans (hcount.trans (mul_le_mul_of_nonneg_right hd (by positivity)))) hM
    _ = _ := by
      dsimp only [M]
      rw [show 16*δ=4*δ+12*δ by ring,Real.rpow_add (by exact_mod_cast (show 0 < n by omega))]
      dsimp only [R,T]
      ring

end
end B33LargeTagRow

end

section

namespace B33TagModuli

theorem row_moduli {A B q : ℕ} (hA : 0 < A) (hqA : q.Coprime A) :
    let D := A.gcd B
    let C := q*(B/D)
    A=D*(A/D) ∧ q*B=D*C ∧ q*(A.lcm B)=A*C ∧ (A/D).Coprime C := by
  dsimp only
  let D := A.gcd B
  have hD : 0 < D := Nat.gcd_pos_of_pos_left _ hA
  have hdA : D ∣ A := Nat.gcd_dvd_left _ _
  have hdB : D ∣ B := Nat.gcd_dvd_right _ _
  have hDA : D*(A/D) = A := Nat.mul_div_cancel' hdA
  have hDB : D*(B/D) = B := Nat.mul_div_cancel' hdB
  refine ⟨hDA.symm,?_,?_,?_⟩
  · calc
      q*B = q*(D*(B/D)) := by rw [hDB]
      _ = D*(q*(B/D)) := by ring
  · apply Nat.eq_of_mul_eq_mul_left hD
    calc
      D*(q*A.lcm B) = q*(D*A.lcm B) := by ring
      _ = q*(A*B) := by rw [show D*A.lcm B=A*B by exact Nat.gcd_mul_lcm A B]
      _ = q*(A*(D*(B/D))) := by rw [hDB]
      _ = D*(A*(q*(B/D))) := by ring
  · exact (hqA.symm.coprime_dvd_left (Nat.div_dvd_of_dvd hdA)).mul_right
      (Nat.coprime_div_gcd_div_gcd hD)

theorem row_marker_unit {p q B N : ℕ} {a β : ℤ} (hpN : p.Coprime N)
    (hrow : (q:ℤ)*B ∣ (p:ℤ)*a+p*q*β-N) : p.Coprime (q*B) := by
  let g := p.gcd (q*B)
  have hp : g ∣ p := Nat.gcd_dvd_left _ _
  have hq : g ∣ q*B := Nat.gcd_dvd_right _ _
  have hp' : (g:ℤ) ∣ (p:ℤ) := by exact_mod_cast hp
  have hq' : (g:ℤ) ∣ (q:ℤ)*B := by exact_mod_cast hq
  have hn' : (g:ℤ) ∣ (N:ℤ) := by
    have hp'' : (g:ℤ) ∣ (p:ℤ)*(a+q*β) := dvd_mul_of_dvd_left hp' _
    have hn := dvd_sub hp'' (hq'.trans hrow)
    convert hn using 1
    ring
  have hn : g ∣ N := by exact_mod_cast hn'
  exact Nat.dvd_one.mp (hpN.gcd_eq_one ▸ Nat.dvd_gcd hp hn)

theorem lifted_inverse {c C a : ℕ} [NeZero c] (hCc : C ∣ c) (haC : a.Coprime C) :
    ∃ V : ℕ, V.Coprime c ∧ ∃ L : ℤ, (a:ℤ)*V+(C:ℤ)*L=1 := by
  let u := ZMod.unitOfCoprime a haC
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective hCc u⁻¹
  let V := (v:ZMod c).val
  refine ⟨V,ZMod.val_coe_unit_coprime v,?_⟩
  have hv' : (V:ZMod C) = (↑(u⁻¹) : ZMod C) := by
    rw [← hv,ZMod.unitsMap_val]
    rw [← ZMod.natCast_zmod_val (v:ZMod c), ZMod.cast_natCast hCc]
  have h : (a:ZMod C)*(V:ZMod C)=1 := by
    rw [hv', ← ZMod.coe_unitOfCoprime a haC, ← Units.val_mul, mul_inv_cancel]
    rfl
  have hd : (C:ℤ) ∣ (a:ℤ)*V-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one,h,sub_self])
  obtain ⟨L,hL⟩ := hd
  exact ⟨-L, by linear_combination hL⟩

private theorem gcd_lcm_bound {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a.lcm b).gcd (c.lcm d) ∣ ((a.gcd c)*(a.gcd d))*((b.gcd c)*(b.gcd d)) := by
  have hab := Nat.lcm_ne_zero ha hb
  have hcd := Nat.lcm_ne_zero hc hd
  have hac := Nat.gcd_ne_zero_left (n := c) ha
  have had := Nat.gcd_ne_zero_left (n := d) ha
  have hbc := Nat.gcd_ne_zero_left (n := c) hb
  have hbd := Nat.gcd_ne_zero_left (n := d) hb
  apply (Nat.factorization_le_iff_dvd
    (Nat.gcd_ne_zero_left hab) (mul_ne_zero (mul_ne_zero hac had) (mul_ne_zero hbc hbd))).mp
  intro ℓ
  simp only [Nat.factorization_gcd hab hcd, Nat.factorization_lcm ha hb,
    Nat.factorization_lcm hc hd, Nat.factorization_mul (mul_ne_zero hac had) (mul_ne_zero hbc hbd),
    Nat.factorization_mul hac had, Nat.factorization_mul hbc hbd,
    Nat.factorization_gcd ha hc, Nat.factorization_gcd ha hd,
    Nat.factorization_gcd hb hc, Nat.factorization_gcd hb hd,
    Finsupp.inf_apply,Finsupp.sup_apply,Finsupp.add_apply]
  omega

theorem common_period {d e f g G : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hde : d.gcd e ≤ G) (hdf : d.gcd f ≤ G) (hdg : d.gcd g ≤ G)
    (hef : e.gcd f ≤ G) (heg : e.gcd g ≤ G) (hfg : f.gcd g ≤ G) :
    let c₀ := (d.lcm e).gcd (f.lcm g)
    let D := (d.lcm f).gcd (e.lcm g)
    c₀.lcm D ≤ G^6 := by
  dsimp only
  let c₀ := (d.lcm e).gcd (f.lcm g)
  let D := (d.lcm f).gcd (e.lcm g)
  let E := ((d.gcd e)*(d.gcd f))*(((d.gcd g)*(e.gcd f))*((e.gcd g)*(f.gcd g)))
  have hE : 0 < E := by
    dsimp [E]
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hd.bot_lt) (Nat.gcd_pos_of_pos_left _ hd.bot_lt))
      (Nat.mul_pos
        (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hd.bot_lt) (Nat.gcd_pos_of_pos_left _ he.bot_lt))
        (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ he.bot_lt) (Nat.gcd_pos_of_pos_left _ hf.bot_lt)))
  have h₀ : c₀ ∣ E := (gcd_lcm_bound hd he hf hg).trans
    ⟨(d.gcd e)*(f.gcd g),by dsimp [E]; ring⟩
  have hD : D ∣ E := (gcd_lcm_bound hd hf he hg).trans
    ⟨(d.gcd f)*(e.gcd g),by dsimp [E]; rw [Nat.gcd_comm f e]; ring⟩
  apply (Nat.le_of_dvd hE (Nat.lcm_dvd h₀ hD)).trans
  exact (Nat.mul_le_mul (Nat.mul_le_mul hde hdf)
    (Nat.mul_le_mul (Nat.mul_le_mul hdg hef) (Nat.mul_le_mul heg hfg))).trans_eq (by ring)

theorem reduced_shift_period {f g c₀ C G : ℕ} (hc : 0 < c₀) (hC : 0 < C)
    (hc₁ : c₀ ∣ f.lcm g) (hc₂ : c₀ ∣ C) (hfg : f.gcd g ≤ G) :
    let r := f.lcm g/c₀
    let t := r.gcd (C/c₀)
    f*g ≤ G*C*(r/t) := by
  dsimp only
  let r := f.lcm g/c₀
  let t := r.gcd (C/c₀)
  have hr : c₀*r=f.lcm g := Nat.mul_div_cancel' hc₁
  have ht : t*(r/t)=r := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have htC : c₀*t ≤ C := by
    rw [← Nat.mul_div_cancel' hc₂]
    exact Nat.mul_le_mul_left _ (Nat.gcd_le_right _ (Nat.div_pos
      (Nat.le_of_dvd hC hc₂) hc))
  calc
    f*g = f.gcd g*(f.lcm g) := (Nat.gcd_mul_lcm f g).symm
    _ = (f.gcd g)*(c₀*(t*(r/t))) := by rw [ht,hr]
    _ = (f.gcd g)*(c₀*t)*(r/t) := by ring
    _ ≤ G*C*(r/t) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hfg htC)

theorem shift_moduli {m₀ m₁ : ℕ} (hm₀ : 0 < m₀) :
    let c₀ := m₀.gcd m₁
    let r := m₁/c₀
    m₀=c₀*(m₀/c₀) ∧ m₁=c₀*r ∧ m₀*r=m₀.lcm m₁ ∧ (m₀/c₀).Coprime r := by
  dsimp only
  let c₀ := m₀.gcd m₁
  have hc₀ : 0 < c₀ := Nat.gcd_pos_of_pos_left _ hm₀
  have h₀ : c₀*(m₀/c₀)=m₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₁ : c₀*(m₁/c₀)=m₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨h₀.symm,h₁.symm,Nat.eq_of_mul_eq_mul_left hc₀ ?_, Nat.coprime_div_gcd_div_gcd hc₀⟩
  calc
    _ = m₀*(c₀*(m₁/c₀)) := by ring
    _ = m₀*m₁ := by rw [h₁]
    _ = c₀*m₀.lcm m₁ := (Nat.gcd_mul_lcm m₀ m₁).symm

end B33TagModuli

end

section

namespace B33BalancedCompletion

open Finset ZMod B33WeilCompletion
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem interval_gate {c : ℕ} [NeZero c] (a b : ZMod c) (h A : ℤ) (P : ℕ) :
    ‖∑ j ∈ range P, if a*((A:ZMod c)+(j:ZMod c))=b then
      reciprocalPhase c h ((A:ZMod c)+(j:ZMod c)) else 0‖ ≤
      (1+(P:ℝ)/c) *
        ((3+2*Real.log c)*(c.divisors.card:ℝ)*Real.sqrt (c.gcd h.natAbs)*Real.sqrt c) := by
  let f := fun j : ℕ => if a*((A:ZMod c)+(j:ZMod c))=b then
    reciprocalPhase c h ((A:ZMod c)+(j:ZMod c)) else 0
  let K := (3+2*Real.log c)*(c.divisors.card:ℝ)*Real.sqrt (c.gcd h.natAbs)*Real.sqrt c
  have hK : 0 ≤ K := by
    dsimp [K]
    have hlog := Real.log_natCast_nonneg c
    positivity
  have hf : ∀ j, f (j+c) = f j := by
    intro j
    simp [f,Nat.cast_add]
  change ‖∑ j ∈ range P,f j‖ ≤ (1+(P:ℝ)/c)*K
  rw [B33MovingWindow.periodic_prefix c P f hf]
  calc
    _ ≤ ‖((P/c : ℕ):ℂ)*(∑ j ∈ range c,f j)‖ + ‖∑ j ∈ range (P % c),f j‖ := norm_add_le _ _
    _ ≤ ((P/c : ℕ):ℝ)*K + K := by
      apply add_le_add
      · rw [norm_mul,Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (incomplete_linear_gate a b h A c le_rfl) (by positivity)
      · exact incomplete_linear_gate a b h A (P % c) (Nat.mod_lt _ (NeZero.pos c)).le
    _ ≤ _ := by
      rw [add_mul,one_mul,add_comm]
      exact add_le_add_right (mul_le_mul_of_nonneg_right Nat.cast_div_le hK) K

theorem full_period_bound {P Q B G d : ℝ} (hP : 0 ≤ P) (hQ : 0 < Q)
    (hB : 0 < B) (hG : 0 ≤ G) (hd : d ≤ G*B) :
    (P/(Q*B))*Real.sqrt d*Real.sqrt (Q*B) ≤ P/Real.sqrt Q*Real.sqrt G := by
  apply le_trans (show (P/(Q*B))*Real.sqrt d*Real.sqrt (Q*B) ≤
      (P/(Q*B))*Real.sqrt (G*B)*Real.sqrt (Q*B) by gcongr)
  rw [Real.sqrt_mul hG,Real.sqrt_mul hQ.le]
  have hQs := Real.sq_sqrt hQ.le
  have hBs := Real.sq_sqrt hB.le
  have hQsr : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  apply le_of_eq
  field_simp [hQ.ne',hB.ne',hQsr.ne']
  rw [hQs,hBs]
  ring

theorem reciprocal_gcd_bound {q B N h : ℕ} (hqB : 0 < q*B)
    (hqN : q.Coprime N) :
    (q*B).gcd (h*N) ≤ (q*B).gcd h * B := by
  apply (Nat.le_of_dvd _ (gcd_mul_dvd_mul_gcd (q*B) h N)).trans
  · change (q*B).gcd h * (q*B).gcd N ≤ (q*B).gcd h * B
    have hBN : (q*B).gcd N = B.gcd N := by
      rw [Nat.mul_comm q B, Nat.gcd_mul_left_left_of_gcd_eq_one hqN]
    have hB : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at hqB)
    rw [hBN]
    exact Nat.mul_le_mul_left _ (Nat.gcd_le_left N hB)
  · exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hqB) (Nat.gcd_pos_of_pos_left _ hqB)

end B33BalancedCompletion

end

section

namespace B33ShortFrequency
open Finset ZMod AddChar
open scoped ComplexConjugate
noncomputable section

private theorem ortho {r : ℕ} [NeZero r] (z : ZMod r) :
    ∑ h : ZMod r,stdAddChar (z*h) = if z=0 then (r:ℂ) else 0 := by
  split_ifs with he
  · simp [he,ZMod.card]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar r he)

def wave {r : ℕ} [NeZero r] (S : Finset ℕ) (c : ℕ → ℂ) (u : (ZMod r)ˣ) (h : ZMod r) : ℂ :=
  ∑ k ∈ S,c k*stdAddChar (((k:ZMod r)*(u:ZMod r))*h)

theorem complete_energy {r : ℕ} [NeZero r] (S : Finset ℕ) (c : ℕ → ℂ) (u : (ZMod r)ˣ)
    (hS : ∀ k ∈ S,k < r) :
    (∑ h : ZMod r, ‖wave S c u h‖^2) = r*∑ k ∈ S, ‖c k‖^2 := by
  have inj (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) :
      (i:ZMod r)*(u:ZMod r)-(j:ZMod r)*(u:ZMod r)=0 ↔ i=j := by
    constructor
    · intro h
      have he := u.isUnit.mul_right_cancel (sub_eq_zero.mp h)
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (hS _ hi),Nat.mod_eq_of_lt (hS _ hj)] using
        congrArg ZMod.val he
    · rintro rfl; simp
  have hpair (h : ZMod r) (i j : ℕ) :
      (c i*stdAddChar (((i:ZMod r)*(u:ZMod r))*h)) * conj (c j*stdAddChar (((j:ZMod r)*(u:ZMod r))*h)) =
      (c i*conj (c j))*stdAddChar (((i:ZMod r)*(u:ZMod r)-(j:ZMod r)*(u:ZMod r))*h) := by
    rw [map_mul (starRingEnd ℂ),← AddChar.map_neg_eq_conj,sub_mul,sub_eq_add_neg,map_add_eq_mul]
    ring
  have hc : (∑ h : ZMod r,wave S c u h*conj (wave S c u h)) =
      (r:ℂ)*∑ i ∈ S,c i*conj (c i) := by
    unfold wave
    simp_rw [map_sum,sum_mul_sum,hpair]
    rw [sum_comm]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    simp_rw [←mul_sum,ortho]
    rw [sum_eq_single i]
    · simp; ring
    · intro j hj hne
      rw [if_neg (fun h => hne ((inj i j hi hj).mp h).symm),mul_zero]
    · exact fun hh => False.elim (hh hi)
  simpa only [Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_mul,
    Complex.ofReal_inj] using hc

theorem triangular_energy {r J : ℕ} [NeZero r] (hJ : J ≤ r) (u : (ZMod r)ˣ) :
    (∑ h : ZMod r, ‖wave (range J) (fun k => ((J-k:ℕ):ℂ)) u h‖^2) ≤ (r:ℝ)*J^3 := by
  rw [complete_energy _ _ _ (fun _ h => (mem_range.mp h).trans_le hJ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
  calc
    _ ≤ ∑ _k ∈ range J,(J:ℝ)^2 := by
      apply sum_le_sum
      intro k hk
      simp only [Complex.norm_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le J k) 2
    _ = _ := by simp [pow_succ,mul_comm]

end
end B33ShortFrequency

end

section

namespace B33TagCompletion

open Finset ZMod B33TagFrequency B33ShortFrequency
open B13InnerLowNearAndEndpointSavingProof.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem linear_row_gate {c D : ℕ} [NeZero c] (hD : D ∣ c) (N p s : ℤ) :
    (D:ℤ) ∣ N-p*s ↔
      (((c/D:ℕ):ZMod c)*(s:ZMod c))*(p:ZMod c)=((c/D:ℕ):ZMod c)*(N:ZMod c) := by
  rw [← B33WeilCompletion.lifted_congruence hD (N-p*s),Int.cast_sub,Int.cast_mul,
    mul_sub,sub_eq_zero]
  rw [mul_comm (p:ZMod c) (s:ZMod c), ←mul_assoc]
  exact eq_comm

theorem reduced_shift_wave {D r b : ℕ} [NeZero (D*r)] [NeZero r]
    (hb : b.Coprime r) (u V W : ℤ) (hV : u*V+((D*r:ℕ):ℤ)*W=1)
    (S : Finset ℕ) (w : ℕ → ℂ) :
    ∃ v : (ZMod r)ˣ, ∀ h : ℕ,
      (∑ t ∈ S,w t*phase (D*r) ((h:ℤ)*V*((D:ℤ)*b)*t)) =
        wave S w v (h:ZMod r) := by
  classical
  have hv : IsCoprime V (r:ℤ) := by
    refine ⟨u,(D:ℤ)*W,?_⟩
    push_cast at hV
    linear_combination hV
  have hu : IsUnit ((V:ZMod r)*(b:ZMod r)) :=
    ((ZMod.isUnit_intCast_iff_isCoprime V r).mpr hv.symm).mul ((ZMod.isUnit_iff_coprime b r).mpr hb)
  refine ⟨hu.unit,?_⟩
  intro h
  unfold wave
  apply sum_congr rfl
  intro t _
  rw [show (h:ℤ)*V*((D:ℤ)*b)*t=(D:ℤ)*((h:ℤ)*V*b*t) by ring,
    phase_scale, phase, hu.unit_spec]
  apply congrArg (fun x : ZMod r => w t*stdAddChar x)
  push_cast
  ring

theorem gated_interval {c D V : ℕ} [NeZero c] (hD : D ∣ c) (hV : V.Coprime c)
    (N s h A : ℤ) (P : ℕ) :
    ‖∑ j ∈ range P,if (D:ℤ) ∣ N-(A+j)*s then
        reciprocalPhase c (-h*N*V) ((A:ZMod c)+(j:ZMod c)) else 0‖ ≤
      (1+(P:ℝ)/c)*
        ((3+2*Real.log c)*(c.divisors.card:ℝ)*Real.sqrt (c.gcd (h*N).natAbs)*Real.sqrt c) := by
  have hG : c.gcd (-h*N*(V:ℤ)).natAbs=c.gcd (h*N).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_neg,
      ← Int.natAbs_mul, Nat.gcd_mul_left_right_of_gcd_eq_one hV.symm]
  simp_rw [linear_row_gate hD,Int.cast_add,Int.cast_natCast]
  rw [← hG]
  exact B33BalancedCompletion.interval_gate
    ((((c/D:ℕ):ZMod c)*(s:ZMod c))) (((c/D:ℕ):ZMod c)*(N:ZMod c)) (-h*N*V) A P

theorem smoothed_gated_interval {c m D V W k : ℕ} [NeZero c] [NeZero m]
    (hD : D ∣ c) (hV : V.Coprime c) (hW : 0 < W) (hk : 0 < k) (hkm : k < m)
    (N s h A : ℤ) (P : ℕ) (lo hi : ℕ → ℕ) (hlo : Antitone lo) (hhi : Antitone hi) :
    let w := fun p => ∑ a ∈ Ico (lo p) (hi p), stdAddChar ((a:ZMod m)*(k:ZMod m))
    let row := fun j : ℕ => if (D:ℤ) ∣ N-(A+j)*s then
      reciprocalPhase c (-h*N*V) ((A:ZMod c)+(j:ZMod c)) else 0
    let B := (1+(P:ℝ)/c)*
      ((3+2*Real.log c)*(c.divisors.card:ℝ)*Real.sqrt (c.gcd (h*N).natAbs)*Real.sqrt c)
    ‖∑ p ∈ range P,B33WindowSmoothing.uniform m W (k:ZMod m)^3*w p*row p‖ ≤
      (min 1 ((m:ℝ)/(2 * min (k:ℝ) ((m:ℝ)-k) * W)))^3 *
        (B*(((hi (P-1)-lo (P-1):ℕ):ℝ) +
          (((lo 0:ℝ)-lo (P-1))+((max (lo 0) (hi 0):ℝ)-max (lo (P-1)) (hi (P-1)))))) := by
  dsimp only
  apply B33WindowSmoothing.smoothed_moving_weight hW hk hkm 3 P _ lo hi hlo hhi
  intro j hj
  apply (gated_interval hD hV N s h A j).trans
  apply mul_le_mul_of_nonneg_right
  · have hjR : (j:ℝ) ≤ (P:ℝ) := by exact_mod_cast hj
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hjR (Nat.cast_nonneg c))
  · have := Real.log_natCast_nonneg c
    positivity

end B33TagCompletion

end
